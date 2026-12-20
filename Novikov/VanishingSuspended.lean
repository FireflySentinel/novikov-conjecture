module

public import Novikov.VanishingDegreeZero
public import Novikov.SuspensionProduct
public import Novikov.KKC0Witt

@[expose] public section

noncomputable section

open Bost
open scoped ZeroAtInfty

namespace Bost.CrossedProduct

variable {G A B : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [α.PreservesStar] [β.PreservesStar]

def starCoefficientEquiv (e : A ≃⋆ₐ[ℂ] B) (hn : ∀ a, ‖e a‖=‖a‖)
    (he : ∀ g a, e (α g a)=β g (e a)) : CrossedProduct α ≃⋆ₐ[ℂ] CrossedProduct β := by
  let f := mapStarCoefficients e.toNonUnitalStarAlgHom (fun a=>(hn a).le) he
  have hn' (b : B) : ‖e.symm b‖≤‖b‖ := by
    simpa only [e.apply_symm_apply] using (hn (e.symm b)).ge
  have he' (g : G) (b : B) : e.symm (β g b)=α g (e.symm b) := by
    apply e.injective
    change e (e.symm (β g b))=e (α g (e.symm b))
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  let f' := mapStarCoefficients e.symm.toNonUnitalStarAlgHom hn' he'
  refine
    { f with
      invFun := f'
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    apply CrossedProduct.ext
    intro g
    exact e.symm_apply_apply (a g)
  · intro b
    apply CrossedProduct.ext
    intro g
    exact e.apply_symm_apply (b g)

end Bost.CrossedProduct

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

section Product

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]

def coefficientC0ProductEquiv :
    CrossedProduct (KK.c0Action (X:=X×Y) α) ≃⋆ₐ[ℂ]
      CrossedProduct (KK.c0Action (X:=X) (KK.c0Action (X:=Y) α)) :=
  CrossedProduct.starCoefficientEquiv c0ProductEquiv c0ProductEquiv_norm (by
    intro g a
    ext x y
    change c0ProductEquiv (KK.coefficientC0 α g a) x y=α g (c0ProductEquiv a x y)
    simp only [c0ProductEquiv_apply,KK.coefficientC0_apply])

def crossedC0SuspensionProduct :
    ReducedRationalWitt (onePointVanishing X (CrossedProduct (KK.c0Action (X:=Y) α))) ≃+
    ReducedRationalWitt (onePointVanishing (X×Y) (CrossedProduct α)) :=
  (reducedRationalWittEquiv onePointVanishingEquivC0).trans
    ((KK.crossedC0ReducedWittEquiv (Y:=X) (KK.c0Action (X:=Y) α)).symm.trans
      ((reducedRationalWittEquiv (coefficientC0ProductEquiv (X:=X) (Y:=Y) α)).symm.trans
        ((KK.crossedC0ReducedWittEquiv (Y:=X×Y) α).trans
          (reducedRationalWittEquiv onePointVanishingEquivC0).symm)))

end Product

def euclideanProductHomeomorph (n m : ℕ) :
    (Fin (n+m)→ℝ) ≃ₜ (Fin n→ℝ)×(Fin m→ℝ) :=
  (Homeomorph.piCongrLeft (Y:=fun _=>ℝ) finSumFinEquiv).symm.trans Homeomorph.sumArrowHomeomorphProdArrow

theorem vanishing_euclidean_suspensions_from_fg_transfer
    (hT : ∀ (m : ℕ) (K : Subgroup G), K.FG →
      ∀ b : HermitianForm (CutAlgebra ((KK.c0Action (X:=Fin m→ℝ) α).restrict K.subtype)),
        HermitianTransfer b)
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype)))))
    (m : ℕ) :
    Subsingleton (ReducedRationalWitt (onePointVanishing (Fin m→ℝ) (CrossedProduct α))) := by
  let β := KK.c0Action (X:=Fin m→ℝ) α
  let : Subsingleton (ReducedRationalWitt (CrossedProduct β)) :=
    vanishing_degree_zero_from_fg_transfer (α:=β) (hT m) (by
      intro n H hH
      let αH := α.restrict H.subtype
      let : Subsingleton (ReducedRationalWitt
          (onePointVanishing (Fin (n+m)→ℝ) (CrossedProduct αH))) := hFinite (n+m) H hH
      let e := (crossedC0SuspensionProduct (X:=Fin n→ℝ) (Y:=Fin m→ℝ) αH).trans
        (reducedRationalWittEquiv (onePointVanishingCongr (E:=CrossedProduct αH)
          (euclideanProductHomeomorph n m)))
      exact e.injective.subsingleton)
  exact ((reducedRationalWittEquiv onePointVanishingEquivC0).trans
    (KK.crossedC0ReducedWittEquiv (Y:=Fin m→ℝ) α).symm).injective.subsingleton

end Novikov.Cut
