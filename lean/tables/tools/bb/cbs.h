// cbs.h - state-dependent class bound for W (frontier upper bound).
// For a state with posterior numerators w_s = 2^{e_s} and r games left:
//   V(state,r) <= (1/K) sum_sigma 3^r R(c(sigma), r),  c_z(sigma) = w(z lifted to top of sigma),
//   R(c,r) = max over testing policies E[max_z c_z 2^{phi_z}] (sigma-top has phi = 0).
// e(s_z(sigma)) = e(sigma) - A_z, A_z = sum_{y above z in sigma} d_yz.
// c normalised by c_max (all c are powers of 2): k_z = e_max - e_z. sigma-top weight capped at 2^{-2r}
// (raising it only increases R). Candidates with c_z 2^r <= c_0 can never exceed the sigma-top: dropped.
// R scaled: Rt = 4^r 3^r R(normalised) integer, computed by DP over phi vectors (with a no-op action).
typedef struct { uint8_t key[16]; u128 val; uint8_t used; } RTE;
static TLS RTE *RT; static TLS u64 RTCAP, RTCNT;
static TLS int RK0, RNM, RKZ[10], RR;        // current type
static u128 rdp(int *phi, int rl) {          // phi of relevant candidates, rl tests left
  if (rl == 0) {
    int best = 2 * RR - RK0;
    for (int i = 0; i < RNM; i++) { int x = 2 * RR - RKZ[i] + phi[i]; if (x > best) best = x; }
    return best >= 0 ? ((u128)1 << best) : 0;
  }
  u128 b = 3 * rdp(phi, rl - 1);
  for (int i = 0; i < RNM; i++) {
    if (i > 0 && RKZ[i] == RKZ[i - 1] && phi[i] == phi[i - 1]) continue;   // symmetric candidates
    phi[i]++; u128 v = rdp(phi, rl - 1); phi[i] -= 2; v += 2 * rdp(phi, rl - 1); phi[i]++;
    if (v > b) b = v;
  }
  return b;
}
static u128 rtype(int r, int k0, int m, int *kz) {   // kz sorted ascending
  uint8_t key[16] = {0}; key[0] = r; key[1] = k0; key[2] = m; for (int i = 0; i < m; i++) key[3 + i] = kz[i];
  if (!RT) { RTCAP = 1 << 16; RT = calloc(RTCAP, sizeof(RTE)); }
  u64 h = 1469598103934665603ULL; for (int i = 0; i < 16; i++) { h ^= key[i]; h *= 1099511628211ULL; }
  u64 i = h & (RTCAP - 1);
  while (RT[i].used) { if (!memcmp(RT[i].key, key, 16)) return RT[i].val; i = (i + 1) & (RTCAP - 1); }
  RR = r; RK0 = k0; RNM = m; for (int j = 0; j < m; j++) RKZ[j] = kz[j];
  int phi[10] = {0};
  u128 v = rdp(phi, r);
  if ((RTCNT + 1) * 2 > RTCAP) {   // grow
    RTE *old = RT; u64 oc = RTCAP; RTCAP *= 2; RT = calloc(RTCAP, sizeof(RTE)); RTCNT = 0;
    for (u64 j = 0; j < oc; j++) if (old[j].used) {
      u64 hh = 1469598103934665603ULL; for (int q = 0; q < 16; q++) { hh ^= old[j].key[q]; hh *= 1099511628211ULL; }
      u64 a = hh & (RTCAP - 1); while (RT[a].used) a = (a + 1) & (RTCAP - 1); RT[a] = old[j]; RTCNT++;
    }
    free(old);
    i = h & (RTCAP - 1); while (RT[i].used) i = (i + 1) & (RTCAP - 1);
  }
  memcpy(RT[i].key, key, 16); RT[i].val = v; RT[i].used = 1; RTCNT++;
  return v;
}
static TLS int CBM[10][10];
static TLS u128 CBSUM; static TLS int CBT, CBR;
static TLS int ORD[10], USED;
static void cbs_rec(int pos, int *A) {   // A[z] for placed players (accumulated as more are placed above? no: placed top-down)
  if (pos == K) {
    int S = 0; for (int z = 0; z < K; z++) S += A[z];
    int es = (CBT + S) / 2;   // e(sigma)
    int e[10], emax = -1000000, top = ORD[0];
    for (int z = 0; z < K; z++) { e[z] = es - A[z]; if (e[z] > emax) emax = e[z]; }
    int r = CBR, k0 = emax - e[top]; if (k0 > 2 * r) k0 = 2 * r;
    int e0 = emax - k0;   // possibly raised sigma-top exponent
    int kz[10], m = 0;
    for (int z = 0; z < K; z++) if (z != top && e[z] + r > e0) kz[m++] = emax - e[z];
    for (int a = 1; a < m; a++) { int x = kz[a], b = a - 1; while (b >= 0 && kz[b] > x) { kz[b + 1] = kz[b]; b--; } kz[b + 1] = x; }
    u128 R = rtype(r, k0, m, kz);
    // contribution 2^{emax} R ; emax may be large: shift
    CBSUM += R << emax;
    return;
  }
  for (int z = 0; z < K; z++) if (!(USED >> z & 1)) {
    int a = 0; for (int q = 0; q < pos; q++) a += CBM[ORD[q]][z];   // sum_{y above z} d_yz
    A[z] = a; ORD[pos] = z; USED |= 1 << z;
    cbs_rec(pos + 1, A);
    USED &= ~(1 << z);
  }
}
// returns floor( sum_sigma 2^{emax} Rt / (K 4^r) ), an upper bound on V(state, r) in leaf-sum units
static u128 cbs(const int8_t *d, int t, int r) {
  tomat(d, CBM);
  CBSUM = 0; CBT = t; CBR = r; USED = 0;
  int A[10] = {0};
  cbs_rec(0, A);
  u128 den = (u128)K << (2 * r);
  return CBSUM / den;
}
