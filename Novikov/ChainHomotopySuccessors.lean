module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Classical

namespace Novikov

universe u

variable {C D : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def chainHomotopyComponents (h : ∀ n, C.X n ⟶ D.X (n+1)) (i j : ℕ) : C.X i ⟶ D.X j :=
  if e : i+1=j then e ▸ h i else 0

@[simp] lemma chainHomotopyComponents_succ (h : ∀ n, C.X n ⟶ D.X (n+1)) (i : ℕ) : chainHomotopyComponents h i (i+1) = h i := by simp [chainHomotopyComponents]

set_option backward.isDefEq.respectTransparency false in
def chainHomotopyFromSuccessors (f g : C ⟶ D) (h : ∀ n, C.X n ⟶ D.X (n+1))
    (h0 : ∀ x : C.X 0, D.d 1 0 (h 0 x) = f.f 0 x - g.f 0 x)
    (hs : ∀ n (x : C.X (n+1)), D.d (n+2) (n+1) (h (n+1) x) + h n (C.d (n+1) n x) = f.f (n+1) x - g.f (n+1) x) : Homotopy f g where
  hom := chainHomotopyComponents h
  zero i j hij := by unfold chainHomotopyComponents; exact dite_eq_right (by exact fun h => hij h)
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq_zero _ _ (by simp),prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp),chainHomotopyComponents_succ,zero_add]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change f.f 0 x = D.d 1 0 (h 0 x) + g.f 0 x
      rw [h0,sub_add_cancel]
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n by simp),prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+2) (n+1) by simp),chainHomotopyComponents_succ,chainHomotopyComponents_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change f.f (n+1) x = h n (C.d (n+1) n x) + D.d (n+2) (n+1) (h (n+1) x) + g.f (n+1) x
      rw [add_comm (h n (C.d (n+1) n x)),hs,sub_add_cancel]

end Novikov
