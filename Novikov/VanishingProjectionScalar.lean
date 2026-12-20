module

public import Novikov.VanishingSectionForm
public import Novikov.VanishingSectionWitt
public import Novikov.VanishingScalarCoefficient

@[expose] public section

noncomputable section

open Bost WithLp Matrix
open scoped Classical Matrix TensorProduct

namespace Novikov.Cut

variable {G A X Y ι : Type*} [Group G] [MulAction G X] [TopologicalSpace Y]
  [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

set_option backward.isDefEq.respectTransparency false

variable (x : Y → ι → X) (Z : Set Y)

def matchingSectionScalarMap : matchingSectionAlgebra α x Z →⋆ₙ+* matchingSectionAlgebra α x Z :=
  NonUnitalStarRingHom.ofClass ((matchingScalarLift α x Z).comp (matchingScalarPart α x Z))

theorem sectionMatrixMap_scalar (a : matchingSectionAlgebra α x Z) :
    sectionMatrixMap (matchingSectionAlgebra α x Z) (matchingSectionScalarMap α x Z a) =
      (sectionMatrixMap (matchingSectionAlgebra α x Z) a).map (sectionScalarCoefficientMap α) := by
  apply Matrix.ext
  intro i j
  apply ContinuousMap.ext
  intro y
  rfl

variable (p J : Matrix ι ι C(Y,CutAlgebra α))
  (hpS : sectionMatrix p ∈ matchingSectionAlgebra α x Z)
  (hJS : sectionMatrix J ∈ matchingSectionAlgebra α x Z)
  (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)

theorem flatten_comp_map {S R κ : Type*} [Ring S] [StarRing S] [Ring R] [StarRing R]
    [Fintype κ] [DecidableEq κ] (a : HermitianFormData S Unit) (f : S →⋆ₙ+* Matrix κ κ R)
    (g : S →⋆ₙ+* S) (h : R →⋆ₙ+* R) (he : ∀ x, f (g x)=(f x).map h) :
    ((a.map (f.comp g)).flatten.reindex (Equiv.uniqueProd κ Unit)) =
      (((a.map f).flatten.reindex (Equiv.uniqueProd κ Unit)).map h) := by
  apply HermitianFormData.ext'
  · apply Matrix.ext
    intro i j
    exact congrFun (congrFun (he (a.projection () ())) i) j
  · apply Matrix.ext
    intro i j
    exact congrFun (congrFun (he (a.gram () ())) i) j
  · apply Matrix.ext
    intro i j
    exact congrFun (congrFun (he (a.inverse () ())) i) j

theorem sectionScalarForm_flatten :
    ((((sectionProjectionForm (matchingSectionAlgebra α x Z) p J hpS hJS hp hJ hJJ hpJ).map
      ((sectionMatrixMap (matchingSectionAlgebra α x Z)).comp (matchingSectionScalarMap α x Z))).flatten).reindex
      (Equiv.uniqueProd ι Unit)) =
      (HermitianFormData.projectionForm p J hp hJ hJJ hpJ).map (sectionScalarCoefficientMap α) := by
  let S := matchingSectionAlgebra α x Z
  let a := sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ
  let f : S →⋆ₙ+* Matrix ι ι C(Y,CutAlgebra α) := sectionMatrixMap S
  let g : S →⋆ₙ+* S := matchingSectionScalarMap α x Z
  let h : C(Y,CutAlgebra α) →⋆ₙ+* C(Y,CutAlgebra α) := sectionScalarCoefficientMap α
  have h₁ := flatten_comp_map a f g h (sectionMatrixMap_scalar α x Z)
  have h₂ := sectionProjectionForm_flatten S p J hpS hJS hp hJ hJJ hpJ
  exact h₁.trans (congrArg (fun b => b.map h) h₂)


theorem flatten_tmul_comp_eq {S R κ : Type*} [Ring S] [StarRing S] [Ring R] [StarRing R]
    [Fintype κ] [DecidableEq κ]
    (a : HermitianFormData S Unit) (b b' : HermitianFormData R κ)
    (f : S →⋆ₙ+* Matrix κ κ R) (g : S →⋆ₙ+* S)
    (h₁ : ((a.map f).flatten.reindex (Equiv.uniqueProd κ Unit))=b)
    (h₂ : ((a.map (f.comp g)).flatten.reindex (Equiv.uniqueProd κ Unit))=b')
    (h : (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData a=RationalWitt.map g ((1 : ℚ) ⊗ₜ[ℤ] Witt.ofData a)) :
    (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData b=(1 : ℚ) ⊗ₜ[ℤ] Witt.ofData b' := by
  let F : RationalWitt (Matrix κ κ R) →ₗ[ℤ] RationalWitt R :=
    TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (Witt.flatten _ _).toIntLinearMap
  have he := congrArg (fun v => F (RationalWitt.map f v)) h
  dsimp only [F] at he
  simp only [RationalWitt.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,AddMonoidHom.coe_toIntLinearMap] at he
  have ha : Witt.flatten _ _ (Witt.map f (Witt.ofData a))=Witt.ofData b := by
    rw [Witt.map_ofData,Witt.flatten_ofData,← Witt.ofData_reindex _ (Equiv.uniqueProd κ Unit)]
    exact congrArg Witt.ofData h₁
  have hb : Witt.flatten _ _ (Witt.map f (Witt.map g (Witt.ofData a)))=Witt.ofData b' := by
    rw [← AddMonoidHom.comp_apply (Witt.map f) (Witt.map g),← Witt.map_comp g f,
      Witt.map_ofData,Witt.flatten_ofData,← Witt.ofData_reindex _ (Equiv.uniqueProd κ Unit)]
    exact congrArg Witt.ofData h₂
  rwa [ha,hb] at he

include hpS hJS in
theorem matchingProjectionClass_eq_scalar_of_vanishing [Nonempty Y] [Nonempty ι]
    (hIdeal : Subsingleton (ReducedRationalWitt (matchingSectionIdeal α x Z))) :
    (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ) =
      (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData ((HermitianFormData.projectionForm p J hp hJ hJJ hpJ).map
        (sectionScalarCoefficientMap α)) := by
  let S := matchingSectionAlgebra α x Z
  let a := sectionProjectionForm S p J hpS hJS hp hJ hJJ hpJ
  let b := HermitianFormData.projectionForm p J hp hJ hJJ hpJ
  let f := sectionMatrixMap S
  let g := matchingSectionScalarMap α x Z
  let h : C(Y,CutAlgebra α) →⋆ₙ+* C(Y,CutAlgebra α) := sectionScalarCoefficientMap α
  let w : RationalWitt S := (1 : ℚ) ⊗ₜ[ℤ] Witt.ofData a
  have hw := matchingWitt_eq_scalar_of_vanishing α x Z hIdeal w
  have hw' : w = RationalWitt.map g w := by
    have he : g = (NonUnitalStarRingHom.ofClass (matchingScalarLift α x Z)).comp
        (NonUnitalStarRingHom.ofClass (matchingScalarPart α x Z)) := rfl
    rw [he,RationalWitt.map_comp (NonUnitalStarRingHom.ofClass (matchingScalarPart α x Z))
      (NonUnitalStarRingHom.ofClass (matchingScalarLift α x Z)),LinearMap.comp_apply]
    exact hw
  exact flatten_tmul_comp_eq a b (b.map h) f g
    (sectionProjectionForm_flatten S p J hpS hJS hp hJ hJJ hpJ)
    (sectionScalarForm_flatten α x Z p J hpS hJS hp hJ hJJ hpJ) hw'

end Novikov.Cut
