// sdclean.cpp - wipes SafeDisc / unSafedisc leftovers from an unwrapped PE file
//
// build: g++ -O2 -std=c++17 sdclean.cpp -o sdclean
//        cl /EHsc /O2 sdclean.cpp
// usage: sdclean <in.exe> <out.exe> [reference.exe|.icd]
//
// Without a reference it:
//   - zeroes the 2B AD marker right before the "PE" signature
//   - zeroes the header slack after the section table (SafeDisc "BoG_" signature,
//     unSafedisc credit string); a bound import table there is kept
//   - removes SafeDisc's text after the resources ("property of their respective
//     owners", UTF-16, cut short in older versions): .rsrc's VirtualSize goes back to
//     the resource directory's size, which SafeDisc left alone
//   - removes "GetSysteminfo" (13 bytes, no NUL) from the end of the imports' section
//     and takes the 13 bytes off its VirtualSize
//   - removes the string length function (24 bytes) from the end of the code section
//     and takes the 24 bytes off its VirtualSize
//   - zeroes section padding (raw data past VirtualSize)
//   - resets import descriptor timestamps of 0xAD2B0000 to 0
//   - restores "KeRNeL32.dll" (any case) to "KERNEL32.dll"
// With a reference (the original .icd works) it also copies the PE timestamp and
// the section names from it.

#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cctype>
#include <vector>
#include <fstream>
#include <iterator>

typedef std::vector<uint8_t> Buf;

static bool readFile(const char* path, Buf& out)
{
    std::ifstream f(path, std::ios::binary);
    if (!f) return false;
    out.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
    return true;
}

static bool writeFile(const char* path, const Buf& b)
{
    std::ofstream f(path, std::ios::binary);
    f.write((const char*)b.data(), (std::streamsize)b.size());
    return (bool)f;
}

static uint16_t rd16(const Buf& b, size_t o)
{
    return o + 2 <= b.size() ? (uint16_t)(b[o] | b[o + 1] << 8) : 0;
}

static uint32_t rd32(const Buf& b, size_t o)
{
    return o + 4 <= b.size() ? b[o] | b[o + 1] << 8 | b[o + 2] << 16 | (uint32_t)b[o + 3] << 24 : 0;
}

static void wr32(Buf& b, size_t o, uint32_t v)
{
    for (int i = 0; i < 4; i++) b[o + i] = (uint8_t)(v >> (8 * i));
}

// zero [from, to), return how many bytes were non-zero
static int zeroRange(Buf& b, size_t from, size_t to)
{
    int n = 0;
    if (to > b.size()) to = b.size();
    for (size_t i = from; i < to; i++)
        if (b[i]) { b[i] = 0; n++; }
    return n;
}

// case-insensitive compare of a NUL-terminated string in the file
static bool ieq(const uint8_t* p, const char* s)
{
    for (; *s; p++, s++)
        if (tolower(*p) != tolower((unsigned char)*s)) return false;
    return *p == 0;
}

// mov ecx, [esp+4] / ... / sub eax, ecx / dec eax / ret: SafeDisc puts it behind the linked code
static const uint8_t sdStrlen[24] = {
    0x8B, 0x4C, 0x24, 0x04, 0x8A, 0x11, 0x8D, 0x41, 0x01, 0x84, 0xD2, 0x74,
    0x07, 0x8A, 0x10, 0x40, 0x84, 0xD2, 0x75, 0xF9, 0x2B, 0xC1, 0x48, 0xC3
};

struct Section { size_t hdrOff; uint32_t vsize, va, rawSize, rawPtr; };

struct PE
{
    size_t peOff = 0, fileHdr = 0, optHdr = 0, secTable = 0, dirs = 0;
    uint32_t sizeOfHeaders = 0, numDirs = 0;
    std::vector<Section> secs;

    bool parse(const Buf& b)
    {
        if (b.size() < 0x40 || b[0] != 'M' || b[1] != 'Z') return false;
        peOff = rd32(b, 0x3C);
        if (peOff + 24 > b.size() || memcmp(&b[peOff], "PE\0\0", 4) != 0) return false;
        fileHdr = peOff + 4;
        optHdr = fileHdr + 20;
        uint16_t nsec = rd16(b, fileHdr + 2);
        uint16_t optSize = rd16(b, fileHdr + 16);
        uint16_t magic = rd16(b, optHdr);
        bool pe64 = magic == 0x20B;
        if (magic != 0x10B && !pe64) return false;
        sizeOfHeaders = rd32(b, optHdr + 60);
        numDirs = rd32(b, optHdr + (pe64 ? 108 : 92));
        dirs = optHdr + (pe64 ? 112 : 96);
        secTable = optHdr + optSize;
        if (secTable + nsec * 40 > b.size()) return false;
        for (int i = 0; i < nsec; i++) {
            size_t s = secTable + i * 40;
            secs.push_back({ s, rd32(b, s + 8), rd32(b, s + 12), rd32(b, s + 16), rd32(b, s + 20) });
        }
        return true;
    }

    // end of the image as the linker computes SizeOfImage
    uint32_t imageEnd(const Buf& b) const
    {
        uint32_t align = rd32(b, optHdr + 32), end = 0;
        if (!align) return 0;
        for (const Section& s : secs) {
            uint32_t e = s.va + ((s.vsize ? s.vsize : s.rawSize) + align - 1) / align * align;
            if (e > end) end = e;
        }
        return end;
    }

    uint32_t dirRva(const Buf& b, uint32_t i) const { return i < numDirs ? rd32(b, dirs + i * 8) : 0; }
    uint32_t dirSize(const Buf& b, uint32_t i) const { return i < numDirs ? rd32(b, dirs + i * 8 + 4) : 0; }

    // RVA -> file offset, 0 if it isn't backed by raw data
    size_t toOff(uint32_t rva) const
    {
        if (!rva) return 0;
        if (rva < sizeOfHeaders) return rva;
        for (const Section& s : secs)
            if (rva >= s.va && rva < s.va + s.rawSize) return s.rawPtr + (size_t)(rva - s.va);
        return 0;
    }
};

int main(int argc, char** argv)
{
    if (argc < 3) {
        printf("usage: %s <in.exe> <out.exe> [reference.exe|.icd]\n", argv[0]);
        return 1;
    }

    Buf b;
    PE pe;
    if (!readFile(argv[1], b) || !pe.parse(b)) {
        printf("can't read/parse %s\n", argv[1]);
        return 1;
    }
    const Buf orig = b;

    // 1. 2B AD marker right before the "PE" signature
    if (pe.peOff >= 2 && b[pe.peOff - 2] == 0x2B && b[pe.peOff - 1] == 0xAD) {
        b[pe.peOff - 2] = b[pe.peOff - 1] = 0;
        printf("zeroed 2B AD marker before PE header\n");
    }

    // 2. header slack between the section table and the first section's data
    {
        size_t from = pe.secTable + pe.secs.size() * 40, to = pe.sizeOfHeaders;
        for (const Section& s : pe.secs)
            if (s.rawPtr && s.rawPtr < to) to = s.rawPtr;
        uint32_t bRva = pe.dirRva(b, 11), bSize = pe.dirSize(b, 11);   // bound imports
        int n = 0;
        if (bRva && bRva >= from && bRva < to) {
            n += zeroRange(b, from, bRva);
            n += zeroRange(b, (size_t)bRva + bSize, to);
        } else {
            n = zeroRange(b, from, to);
        }
        if (n) printf("zeroed %d bytes of header slack\n", n);
    }

    // 3. SafeDisc's additions at the end of .rsrc, of the imports' section and of the code
    //    section, all counted in VirtualSize; the linker sets .rsrc's VirtualSize to the
    //    resource directory's size
    {
        uint32_t oldEnd = pe.imageEnd(b);
        uint32_t rRva = pe.dirRva(b, 2), rSize = pe.dirSize(b, 2), iRva = pe.dirRva(b, 1);
        for (Section& s : pe.secs) {
            uint32_t end = s.vsize < s.rawSize ? s.vsize : s.rawSize;
            if (rRva && s.va == rRva && rSize && s.vsize > rSize) {
                int n = zeroRange(b, (size_t)s.rawPtr + rSize, (size_t)s.rawPtr + end);
                printf("zeroed %d bytes of SafeDisc text after the resources, %.8s VirtualSize %X -> %X\n",
                       n, (const char*)&b[s.hdrOff], s.vsize, rSize);
                s.vsize = rSize;
                wr32(b, s.hdrOff + 8, s.vsize);
            } else if (iRva >= s.va && iRva < s.va + end && end >= 13 && end == s.vsize
                       && memcmp(&b[s.rawPtr + end - 13], "GetSysteminfo", 13) == 0) {
                zeroRange(b, (size_t)s.rawPtr + end - 13, (size_t)s.rawPtr + end);
                printf("zeroed \"GetSysteminfo\" at the end of %.8s, VirtualSize %X -> %X\n",
                       (const char*)&b[s.hdrOff], s.vsize, s.vsize - 13);
                s.vsize -= 13;
                wr32(b, s.hdrOff + 8, s.vsize);
            } else if ((rd32(b, s.hdrOff + 36) & 0x20) && end >= sizeof(sdStrlen) && end == s.vsize
                       && memcmp(&b[s.rawPtr + end - sizeof(sdStrlen)], sdStrlen, sizeof(sdStrlen)) == 0) {
                zeroRange(b, (size_t)s.rawPtr + end - sizeof(sdStrlen), (size_t)s.rawPtr + end);
                printf("zeroed the string length function at the end of %.8s, VirtualSize %X -> %X\n",
                       (const char*)&b[s.hdrOff], s.vsize, s.vsize - (uint32_t)sizeof(sdStrlen));
                s.vsize -= (uint32_t)sizeof(sdStrlen);
                wr32(b, s.hdrOff + 8, s.vsize);
            }
        }
        uint32_t newEnd = pe.imageEnd(b);
        if (newEnd != oldEnd && rd32(b, pe.optHdr + 56) == oldEnd) {
            printf("SizeOfImage %X -> %X\n", oldEnd, newEnd);
            wr32(b, pe.optHdr + 56, newEnd);
        }
    }

    // 4. section padding (raw data past VirtualSize)
    for (const Section& s : pe.secs) {
        if (!s.vsize || s.vsize >= s.rawSize) continue;
        int n = zeroRange(b, (size_t)s.rawPtr + s.vsize, (size_t)s.rawPtr + s.rawSize);
        if (n) printf("zeroed %d padding bytes at end of %.8s\n", n, (const char*)&b[s.hdrOff]);
    }

    // 5. import descriptors
    if (size_t imp = pe.toOff(pe.dirRva(b, 1))) {
        int nTs = 0;
        for (size_t d = imp; d + 20 <= b.size(); d += 20) {
            uint32_t oft = rd32(b, d), name = rd32(b, d + 12), ft = rd32(b, d + 16);
            if (!oft && !name && !ft) break;
            if (rd32(b, d + 4) == 0xAD2B0000) { wr32(b, d + 4, 0); nTs++; }
            size_t n = pe.toOff(name);
            if (n && n + 13 <= b.size() && ieq(&b[n], "kernel32.dll") && memcmp(&b[n], "KERNEL32.dll", 12) != 0) {
                memcpy(&b[n], "KERNEL32.dll", 12);
                printf("fixed DLL name -> KERNEL32.dll\n");
            }
        }
        if (nTs) printf("reset %d import timestamps (0xAD2B0000 -> 0)\n", nTs);
    }

    // 6. optional reference: PE timestamp + section names
    if (argc > 3) {
        Buf r;
        PE rp;
        if (!readFile(argv[3], r) || !rp.parse(r)) {
            printf("can't read/parse reference %s\n", argv[3]);
            return 1;
        }
        uint32_t ts = rd32(r, rp.fileHdr + 4), cur = rd32(b, pe.fileHdr + 4);
        if (ts != cur) {
            printf("PE timestamp %08X -> %08X\n", cur, ts);
            wr32(b, pe.fileHdr + 4, ts);
        }
        if (rp.secs.size() != pe.secs.size()) {
            printf("reference has a different section count, names not copied\n");
        } else {
            for (size_t i = 0; i < pe.secs.size(); i++) {
                uint8_t* dst = &b[pe.secs[i].hdrOff];
                const uint8_t* src = &r[rp.secs[i].hdrOff];
                if (rp.secs[i].va != pe.secs[i].va) {
                    printf("section %d address differs from reference, name kept\n", (int)i);
                } else if (memcmp(dst, src, 8) != 0) {
                    printf("section name %.8s -> %.8s\n", (const char*)dst, (const char*)src);
                    memcpy(dst, src, 8);
                }
            }
        }
    }

    size_t changed = 0;
    for (size_t i = 0; i < b.size(); i++) changed += b[i] != orig[i];
    if (!writeFile(argv[2], b)) {
        printf("can't write %s\n", argv[2]);
        return 1;
    }
    printf("%d bytes changed, written to %s\n", (int)changed, argv[2]);
    return 0;
}
