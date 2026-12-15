// count distinct 64-bit hashes over all files in /tmp/hash (two passes: bucket by top byte, sort+unique)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <dirent.h>
static int cmp(const void *a, const void *b) { uint64_t x = *(uint64_t *)a, y = *(uint64_t *)b; return x < y ? -1 : x > y; }
int main() {
  FILE *bk[256]; char fn[256];
  for (int i = 0; i < 256; i++) { snprintf(fn, sizeof fn, "/tmp/hbk/%d.bin", i); bk[i] = fopen(fn, "wb"); }
  DIR *d = opendir("/tmp/hash"); struct dirent *e; uint64_t total = 0; static uint64_t buf[1 << 16];
  while ((e = readdir(d))) {
    if (e->d_name[0] == '.') continue;
    snprintf(fn, sizeof fn, "/tmp/hash/%s", e->d_name); FILE *f = fopen(fn, "rb"); size_t n;
    while ((n = fread(buf, 8, 1 << 16, f)) > 0) { for (size_t i = 0; i < n; i++) fwrite(&buf[i], 8, 1, bk[buf[i] >> 56]); total += n; }
    fclose(f);
  }
  for (int i = 0; i < 256; i++) fclose(bk[i]);
  uint64_t uniq = 0;
  for (int i = 0; i < 256; i++) {
    snprintf(fn, sizeof fn, "/tmp/hbk/%d.bin", i); FILE *f = fopen(fn, "rb"); fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    uint64_t n = sz / 8; uint64_t *a = malloc(sz + 8); fread(a, 8, n, f); fclose(f); qsort(a, n, 8, cmp);
    for (uint64_t j = 0; j < n; j++) if (j == 0 || a[j] != a[j - 1]) uniq++;
    free(a); remove(fn);
  }
  printf("total %llu distinct %llu ratio %.3f\n", (unsigned long long)total, (unsigned long long)uniq, (double)total / uniq);
  return 0;
}
