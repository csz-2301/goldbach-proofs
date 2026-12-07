import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M10S3WheelLarge30P01

noncomputable section

namespace T784G4.Const

open Finset

def wheel : ℕ := 7420738134810
def M : ℕ := 4587520
def R : ℕ := 32768
def Q : ℕ := 2 ^ 96
def Q56 : ℕ := 2 ^ 56
def B : ℕ := 2 ^ 30
def qSplit : ℕ := 16
def L : ℕ := 6

def r0 : ℕ := 519
def off : ℕ := r0 * R
def nRows : ℕ := 2400
def lenB : ℕ := nRows * R
def nAnchors : ℕ := 4224
def maxBinWidth : ℕ := 235

def W1 : ℕ := 12
def W_s1 : ℕ := 36
def W_s2 : ℕ := 48
def W_s4 : ℕ := 60

def L1 : ℕ := 800 * R
def L3rem : ℕ := 234 * R
def L2 : ℕ := 353 * R
def L4rem2 : ℕ := 352 * R
def L5rem2 : ℕ := 92 * R
def L4 : ℕ := 135 * R
def L7rem4 : ℕ := 5 * R
def L8_4 : ℕ := 10 * R

def jMin : ℕ := 126757856
def jMax : ℕ := 137321032
def gStep : ℕ := 1
def nGrid : ℕ := (jMax - jMin) / gStep
def DMax : ℕ := 9314

def commonScale : ℕ := 840
def deltaBits : ℕ := 60
def deltaBias : ℕ := 2 ^ 59
def streamBlk : ℕ := 65536
def nStreamBlks : ℕ := (nGrid + streamBlk - 1) / streamBlk
def tileMaxK : ℕ := 1024

def eps1 : ℝ := (2049 : ℝ) / 65536
def alpha37 : ℝ := (477757440 : ℝ) / 3212440751
def err37 : ℝ := (3464 : ℝ) / 25

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b
def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * b ^ i
def conv (f g : ℕ → ℕ) (i : ℕ) : ℕ := ∑ v ∈ antidiagonal i, f v.1 * g v.2

def hat2 (f : ℕ → ℕ) (c : ℕ) : ℕ :=
  (if c = 0 then 0 else f (2 * c - 1)) + 2 * f (2 * c) + f (2 * c + 1)

def hat4 (f : ℕ → ℕ) (c : ℕ) : ℕ := hat2 (hat2 f) c

end T784G4.Const

end
