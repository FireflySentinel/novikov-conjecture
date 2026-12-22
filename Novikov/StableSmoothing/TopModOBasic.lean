module

public import Novikov.TopologicalPontryagin

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace Novikov.StableSmoothing

def orthogonalGerms (d : ℕ) (n : SimplexCategory) :
    Subgroup (FiberGerm (SimplexWeight n) (Fin d → ℝ)) :=
  ((FiberGerm.fromFiberHomeomorphism (SimplexWeight n) (Fin d → ℝ)).comp
    (orthogonalFiberHomeomorphismGroup (SimplexWeight n) d).subtype).range

def germRestrict {d : ℕ} {m n : SimplexCategory} (f : m ⟶ n) :
    FiberGerm (SimplexWeight n) (Fin d → ℝ) →* FiberGerm (SimplexWeight m) (Fin d → ℝ) :=
  FiberGerm.changeBase (simplexWeightsMap f)

def TopModOSphere (d k : ℕ) :=
  {g : FiberGerm (SimplexWeight ⦋k⦌) (Fin d → ℝ) //
    ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k → germRestrict f g ∈ orthogonalGerms d ⦋m⦌}

def TopModOHomotopic {d k : ℕ} (x y : TopModOSphere d k) : Prop :=
  ∃ w : FiberGerm (SimplexWeight ⦋k+1⦌) (Fin d → ℝ),
    (∀ i : Fin (k+2), i.val < k → germRestrict (SimplexCategory.δ i) w ∈ orthogonalGerms d ⦋k⦌) ∧
    x.val⁻¹ * germRestrict (SimplexCategory.δ (Fin.last k).castSucc) w ∈ orthogonalGerms d ⦋k⦌ ∧
    y.val⁻¹ * germRestrict (SimplexCategory.δ (Fin.last (k+1))) w ∈ orthogonalGerms d ⦋k⦌

def TopModORel (k : ℕ) (a b : Σ d, TopModOSphere d k) : Prop :=
  (∃ h : a.1 = b.1, TopModOHomotopic (h ▸ a.2) b.2) ∨
    ∃ h : b.1 = a.1 + 1, (h ▸ b.2 : TopModOSphere (a.1+1) k).val = FiberGerm.realStabilize a.1 a.2.val

def TopModOHomotopyGroup (k : ℕ) := Quot (TopModORel k)

end Novikov.StableSmoothing
