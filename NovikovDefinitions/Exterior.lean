module

public import Mathlib

@[expose] public section

open scoped BigOperators

noncomputable section

namespace Novikov

structure Gr (A : Type*) where
  coeff : Finset ℤ → A

namespace Gr
variable {A : Type*}

instance : CoeFun (Gr A) fun _ => Finset ℤ → A := ⟨coeff⟩

def inv (J K : Finset ℤ) : ℕ := ((J ×ˢ K).filter fun p => p.2 < p.1).card

variable [Ring A]

instance : Mul (Gr A) where
  mul f g := ⟨fun I => ∑ J ∈ I.powerset, (-1 : ℤ) ^ inv J (I \ J) • (f J * g (I \ J))⟩

instance : One (Gr A) where
  one := ⟨fun I => if I = ∅ then 1 else 0⟩

def twoForm (M : ℤ → ℤ → A) : Gr A :=
  ⟨fun I => ∑ i ∈ I, ∑ j ∈ I, if i < j ∧ I = {i, j} then M i j else 0⟩

end Gr

end Novikov

namespace Novikov
open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def HilbertSchmidtNormLE (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (k : ℕ) (e : Fin k → E),
    (∀ p q, p ≠ q → ⟪e p, e q⟫ = 0) → (∀ p, ⟪e p, e p⟫ ≤ 1) →
    ∑ p, ∑ r, B (e p) (e r) ^ 2 ≤ C ^ 2

noncomputable def exteriorProduct {d : ℕ} (B : Fin d → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (X : ℤ → E) : Gr ℝ :=
  (List.ofFn fun a => Gr.twoForm (fun i j => B a (X i) (X j))).prod

end Novikov
