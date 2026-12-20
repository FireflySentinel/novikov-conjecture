module

public import NovikovDefinitions.Exterior

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Novikov.Gr

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : WithTop ℕ∞}

def pd (i : ℤ) (f : (ℤ → ℝ) → E) (v : ℤ → ℝ) : E :=
  deriv (fun t => f (Function.update v i t)) (v i)

def CD (n : WithTop ℕ∞) (f : (ℤ → ℝ) → E) : Prop :=
  ∀ (S : Finset ℤ) (v : ℤ → ℝ), ContDiff ℝ n fun x : S → ℝ => f (Function.updateFinset v S x)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {n : WithTop ℕ∞}

def GCD (n : WithTop ℕ∞) (f : (ℤ → ℝ) → Gr A) : Prop := ∀ I, CD n fun v => f v I

end Novikov.Gr

namespace Novikov.PathCalculus

abbrev LocalForm := (ℤ → ℝ) → Gr ℝ

abbrev ChartFamily (G : Type*) := (n : ℕ) → (Fin (n+1) → G) → LocalForm

def chartSmooth {G : Type*} (f : ChartFamily G) : Prop := ∀ n labels, Gr.GCD ∞ (f n labels)

def chartAxes (n : ℕ) : Finset ℤ := Finset.Ico 0 (n : ℤ)

end Novikov.PathCalculus
