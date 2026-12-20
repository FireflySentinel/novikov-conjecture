module

public import Novikov.SurgeryRelativeConeDiagram
public import Novikov.SurgeryNondegenerate

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  (d : AdditiveAdjoint C) (p : SymmetricPoincarePair d 1)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {t : ℤ} (ht : 1 < t) (hTop : ∀ j, t < j → IsZero (p.chain.X j))
  (hX : ∀ j : ℤ, j ≠ 0 → IsZero (p.boundaryChain.X j))

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgerySeed_transpose_quotient (j : ℤ)
    (g : (chainConcentrated (p.chain.X t) t).X (1-j) ⟶ p.chain.X (1-j))
    (hg : g≫(chainTopProjection p.chain t hTop).f (1-j)=𝟙 _) :
    let a := relativeTopInteriorMap d p ht hTop hX
    projectiveAdjoint d (fstX a (j+1) j rfl)≫
      pairingTranspose d (relativeSurgerySeed d p ht hTop hX j g)≫
        (relativeSurgeryQuotient d p ht hTop hX).f (1-j) =
      orientationSign (1-j) • eqToHom
        (projectiveDualObj_dual d ((chainConcentrated (p.chain.X t) t).X (1-j))) := by
  let a := relativeTopInteriorMap d p ht hTop hX
  let l := inlX a j (j+1) rfl
  let r := fstX a (j+1) j rfl
  let u := g≫inrX a (1-j)
  have hl : l≫r=𝟙 _ := inlX_fstX a j (j+1) _
  change projectiveAdjoint d r≫
    pairingTranspose d (orientationSign (1-j) •
      (projectiveAdjoint d (inrX a (1-j))≫projectiveAdjoint d g≫l))≫
      (relativeSurgeryQuotient d p ht hTop hX).f (1-j) = _
  rw [← Category.assoc (projectiveAdjoint d (inrX a (1-j))),← projectiveAdjoint_comp,
    pairingTranspose_zsmul,pairingTranspose_comp,pairingTranspose_projectiveAdjoint]
  change projectiveAdjoint d r≫
    (orientationSign (1-j) • (projectiveAdjoint d l≫eqToHom (projectiveDualObj_dual d _)≫u))≫_ = _
  rw [zsmul_comp,comp_zsmul]
  have hr : projectiveAdjoint d r≫projectiveAdjoint d l=𝟙 _ :=
    (projectiveAdjoint_comp d l r).symm.trans ((congrArg (projectiveAdjoint d) hl).trans (projectiveAdjoint_id d _))
  let e := eqToHom (projectiveDualObj_dual d ((chainConcentrated (p.chain.X t) t).X (1-j)))
  change orientationSign (1-j) •
    (projectiveAdjoint d r≫(projectiveAdjoint d l≫e≫u)≫(relativeSurgeryQuotient d p ht hTop hX).f (1-j)) =
      orientationSign (1-j) • e
  have hu : u≫(relativeSurgeryQuotient d p ht hTop hX).f (1-j)=𝟙 _ := by
    change (g≫inrX a (1-j))≫_=_
    rw [Category.assoc,relativeSurgeryQuotient_inr,hg]
  have hresult : (projectiveAdjoint d r≫(projectiveAdjoint d l≫e≫u)≫
      (relativeSurgeryQuotient d p ht hTop hX).f (1-j))=e := by
    calc
      _ = (projectiveAdjoint d r≫projectiveAdjoint d l)≫
        e≫(u≫(relativeSurgeryQuotient d p ht hTop hX).f (1-j)) := by
        simp only [Category.assoc]
      _ = _ := by rw [hr,hu,Category.comp_id,Category.id_comp]
  exact congrArg (orientationSign (1-j) • ·) hresult

set_option backward.isDefEq.respectTransparency false in
theorem relativeSurgerySeed_quotient (j : ℤ)
    (g : (chainConcentrated (p.chain.X t) t).X (1-j) ⟶ p.chain.X (1-j))
    (hg : g≫(chainTopProjection p.chain t hTop).f (1-j)=𝟙 _) :
    let a := relativeTopInteriorMap d p ht hTop hX
    projectiveAdjoint d ((relativeSurgeryQuotient d p ht hTop hX).f (1-j))≫
      relativeSurgerySeed d p ht hTop hX j g≫(coneShiftProjection a).f (j+1) =
        orientationSign (1-j) •
          eqToHom (congrArg (relativeTopDual d p t).X (show j=(j+1)-1 by omega)) := by
  let a := relativeTopInteriorMap d p ht hTop hX
  have hrel : (ComplexShape.down ℤ).Rel (j+1) ((j+1)-1) := by change j+1-1+1=j+1; omega
  change projectiveAdjoint d ((relativeSurgeryQuotient d p ht hTop hX).f (1-j))≫
    (orientationSign (1-j) • (projectiveAdjoint d (inrX a (1-j))≫projectiveAdjoint d g≫
      inlX a j (j+1) rfl))≫fstX a (j+1) ((j+1)-1) hrel = _
  have hleft : projectiveAdjoint d ((relativeSurgeryQuotient d p ht hTop hX).f (1-j))≫
      projectiveAdjoint d (inrX a (1-j))≫projectiveAdjoint d g = 𝟙 _ := by
    have hright : (g≫inrX a (1-j))≫(relativeSurgeryQuotient d p ht hTop hX).f (1-j)=𝟙 _ := by
      rw [Category.assoc]
      dsimp only [a]
      rw [relativeSurgeryQuotient_inr,hg]
    rw [← projectiveAdjoint_comp,← projectiveAdjoint_comp,hright,projectiveAdjoint_id]
  have hright : inlX a j (j+1) rfl≫fstX a (j+1) ((j+1)-1) hrel =
      eqToHom (congrArg (relativeTopDual d p t).X (show j=(j+1)-1 by omega)) := by
    have haux (i : ℤ) (hi : (ComplexShape.down ℤ).Rel (j+1) i) (e : j=i) :
        inlX a j (j+1) rfl≫fstX a (j+1) i hi =
          eqToHom (congrArg (relativeTopDual d p t).X e) := by
      subst i
      exact inlX_fstX a j (j+1) rfl
    exact haux _ hrel (by omega)
  rw [zsmul_comp,comp_zsmul]
  congr 1
  calc
    _ = (projectiveAdjoint d ((relativeSurgeryQuotient d p ht hTop hX).f (1-j))≫
      projectiveAdjoint d (inrX a (1-j))≫projectiveAdjoint d g)≫
      (inlX a j (j+1) rfl≫fstX a (j+1) ((j+1)-1) hrel) := by simp only [Category.assoc]
    _ = _ := by rw [hleft,Category.id_comp,hright]

end Novikov.AdditiveAdjoint
