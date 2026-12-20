module

public import Mathlib

@[expose] public section

noncomputable section

namespace Novikov

def tc : ℕ → ℕ
  | 0 => 0
  | n + 1 => (2 * n + 1).choose (n + 1)

variable {A : Type*} [NormedRing A]

def hT (y : A) : A := ∑' n, tc n • y ^ n

def idemFix (a : A) : A := a + (a + a - 1) * hT (a - a * a)

end Novikov
