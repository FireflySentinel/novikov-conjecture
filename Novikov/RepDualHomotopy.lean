module

public import Novikov.RepGroupDual

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex Representation

namespace Novikov

universe u

variable {G : Type u} [Group G]

@[simp] theorem repGroupDualMap_add {P Q : Rep.{u} ℚ G} (f g : P ⟶ Q) :
    repGroupDualMap (f+g)=repGroupDualMap f+repGroupDualMap g := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  exact Preadditive.add_comp _ _ _ f g φ

set_option backward.isDefEq.respectTransparency false in
def repSignedDualHomotopy {C D : ChainComplex (Rep.{u} ℚ G) ℕ} {f g : C ⟶ D} (h : Homotopy f g) :
    Homotopy (repSignedDualMap f) (repSignedDualMap g) where
  hom p q := (-1:ℚ)^p • repGroupDualMap (h.hom q p)
  zero p q hpq := by
    have hh : ¬(ComplexShape.down ℕ).Rel p q := by intro h; exact hpq h
    rw [h.zero _ _ hh,repGroupDualMap_zero,smul_zero]
  comm p := by
    rw [Homotopy.dNext_cochainComplex,repSignedDualMap_f,repSignedDualMap_f,repSignedDual_d]
    cases p with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex,add_zero]
      have h0 := h.comm 0
      rw [dNext_nat C D 0,C.shape 0 0 (by decide),zero_comp,zero_add,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by rfl)] at h0
      have h1 : ((-1:ℚ)^1)*(-1)^1=1 := by norm_num
      change repGroupDualMap (f.f 0) =
        ((-1:ℚ)^1 • repGroupDualMap (D.d 1 0)) ≫
          ((-1:ℚ)^1 • repGroupDualMap (h.hom 0 1)) + repGroupDualMap (g.f 0)
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,h1,one_smul,
        ←repGroupDualMap_comp,←repGroupDualMap_add,h0]
    | succ p =>
      rw [Homotopy.prevD_succ_cochainComplex,repSignedDual_d]
      have hh := h.comm (p+1)
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (p+1) p by rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (p+2) (p+1) by rfl)] at hh
      have h1 (j : ℕ) : ((-1:ℚ)^j)*(-1)^j=1 := by rw [←mul_pow]; norm_num
      change repGroupDualMap (f.f (p+1)) =
        ((-1:ℚ)^(p+2) • repGroupDualMap (D.d (p+2) (p+1))) ≫
          ((-1:ℚ)^(p+2) • repGroupDualMap (h.hom (p+1) (p+2))) +
        ((-1:ℚ)^(p+1) • repGroupDualMap (h.hom p (p+1))) ≫
          ((-1:ℚ)^(p+1) • repGroupDualMap (C.d (p+1) p)) +
        repGroupDualMap (g.f (p+1))
      rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,h1,one_smul,
        CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,smul_smul,h1,one_smul,
        ←repGroupDualMap_comp,←repGroupDualMap_comp,←repGroupDualMap_add,←repGroupDualMap_add,hh]
      congr 1
      abel

def repSignedDualHomotopyEquiv {C D : ChainComplex (Rep.{u} ℚ G) ℕ} (e : HomotopyEquiv C D) :
    HomotopyEquiv (repSignedDual D) (repSignedDual C) where
  hom := repSignedDualMap e.hom
  inv := repSignedDualMap e.inv
  homotopyHomInvId := by
    rw [←repSignedDualMap_comp,←repSignedDualMap_id]
    exact repSignedDualHomotopy e.homotopyInvHomId
  homotopyInvHomId := by
    rw [←repSignedDualMap_comp,←repSignedDualMap_id]
    exact repSignedDualHomotopy e.homotopyHomInvId

end Novikov
