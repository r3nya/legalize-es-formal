import LegalizeEs.Parser

namespace LegalizeEs.SpecAnchor

private def kConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padSha256 (bytes : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := bytes.size.toUInt64 * 8
  let mut padded := bytes.push 0x80
  while (padded.size % 64) != 56 do
    padded := padded.push 0x00
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push ((bitLen >>> shift.toUInt64).toUInt8)
  return padded

private def readBE32 (bytes : ByteArray) (offset : Nat) : UInt32 :=
  let b0 := (bytes.get! offset).toUInt32
  let b1 := (bytes.get! (offset + 1)).toUInt32
  let b2 := (bytes.get! (offset + 2)).toUInt32
  let b3 := (bytes.get! (offset + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def hexNibble (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

private def u32ToHex (w : UInt32) : String :=
  let chars := (List.range 8).map fun i =>
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    hexNibble (((w >>> shift) &&& 0xF).toNat)
  String.ofList chars

-- FIPS 180-4 SHA-256 over UTF-8 bytes in pure Lean.
def sha256Hex (input : String) : String := Id.run do
  let padded := padSha256 input.toUTF8
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  for blockIdx in [0:numBlocks] do
    let base := blockIdx * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for t in [0:16] do
      w := w.set! t (readBE32 padded (base + t * 4))
    for t in [16:64] do
      let s0 := rotr w[t - 15]! 7 ^^^ rotr w[t - 15]! 18 ^^^ (w[t - 15]! >>> 3)
      let s1 := rotr w[t - 2]! 17 ^^^ rotr w[t - 2]! 19 ^^^ (w[t - 2]! >>> 10)
      w := w.set! t (w[t - 16]! + s0 + w[t - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for t in [0:64] do
      let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + kConstants[t]! + w[t]!
      let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
    u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

theorem sha256_empty :
    sha256Hex "" = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" := by
  native_decide

theorem sha256_abc :
    sha256Hex "abc" = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" := by
  native_decide

-- Cryptographic link between a formal Lean spec module and an article inside a BOE Markdown file.
structure SpecAnchor where
  specName : String
  actId : String
  articleId : String
  expectedSha : String
  deriving Repr, BEq, DecidableEq

inductive AnchorStatus where
  | ok (anchor : SpecAnchor)
  | stale (anchor : SpecAnchor) (actualSha : String)
  | error (anchor : SpecAnchor) (msg : String)
  deriving Repr, BEq

def computeArticleAnchorSha (repoRoot : System.FilePath) (boeId articleId : String) : IO (Except String String) := do
  match ← Parser.resolveBoeFile repoRoot boeId with
  | none => return .error s!"BOE file not found: {boeId}"
  | some path =>
    let content ← IO.FS.readFile path
    match Parser.extractArticleBodyNormalized content articleId with
    | .error err => return .error err
    | .ok body => return .ok (sha256Hex body)

def verifyAnchor (repoRoot : System.FilePath) (anchor : SpecAnchor) : IO AnchorStatus := do
  match ← computeArticleAnchorSha repoRoot anchor.actId anchor.articleId with
  | .error msg => return .error anchor msg
  | .ok actual =>
    if actual == anchor.expectedSha then return .ok anchor
    else return .stale anchor actual

end LegalizeEs.SpecAnchor
