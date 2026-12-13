import NoisyKernel

/-!
# Fixed-width certificate format (untrusted parser; agent P4)

One state per `1 + K(K-1)/2` bytes: byte 0 = `48 + r`, then `48 + 32 + d_p` for the pairs
`i < j` in lexicographic order (`d_p` = net wins of `i` over `j`).
-/

namespace NoisyTournament.Impl

/-- Parse a fixed-width certificate. -/
def parseCertFixed (K : Nat) (s : String) : List (Nat × St) := Id.run do
  let bs := s.toUTF8
  let NP := K * (K - 1) / 2
  let w := NP + 1
  let n := bs.size / w
  let mut out : Array (Nat × St) := Array.mkEmpty n
  for q in [0:n] do
    let base := q * w
    let r := (bs[base]!).toNat - 48
    let mut a : St := Array.replicate (K * K) 0
    let mut p := 0
    for i in [0:K] do
      for j in [i+1:K] do
        let v : Int := Int.ofNat (bs[base + 1 + p]!).toNat - 80
        a := (a.set! (i * K + j) v).set! (j * K + i) (-v)
        p := p + 1
    out := out.push (r, a)
  return out.toList

end NoisyTournament.Impl
