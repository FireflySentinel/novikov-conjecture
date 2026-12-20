module

public import Novikov.SignedIntersectionSum
public import Novikov.DisjointCoverCohomology

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped Classical Topology

namespace Novikov

variable {k : ℕ} (M M₁ M₂ : ClosedOrientedManifold.{0} (4*k))
variable (U V : Set M.space) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ) (hdisj : Disjoint U V)
variable (e₁ : M₁.space ≃ₜ U) (e₂ : M₂.space ≃ₜ V)

abbrev disjointComponentInclusion (M' : ClosedOrientedManifold.{0} (4*k)) (A : Set M.space) (e : M'.space ≃ₜ A) : M'.space ⟶ M.space :=
  TopCat.ofHom (e : ContinuousMap M'.space A) ≫ singularSubspaceIncl A

set_option backward.isDefEq.respectTransparency false in
def signedCoverCohomologyEquiv (n : ℕ) : rationalCohomology M.space n ≃ₗ[ℚ] (rationalCohomology M₁.space n × rationalCohomology M₂.space n) :=
  (disjointCoverCohomologyEquiv U V hU hV hcov hdisj n).trans
    ((rationalCohomologyEquivOfHomotopy (X := M₁.space) (Y := TopCat.of U) e₁.toHomotopyEquiv n).prodCongr
      (rationalCohomologyEquivOfHomotopy (X := M₂.space) (Y := TopCat.of V) e₂.toHomotopyEquiv n))

set_option backward.isDefEq.respectTransparency false in
lemma signedCoverCohomologyEquiv_apply (n : ℕ) (a : rationalCohomology M.space n) :
    signedCoverCohomologyEquiv M M₁ M₂ U V hU hV hcov hdisj e₁ e₂ n a =
      (rationalCohomologyMap (disjointComponentInclusion M M₁ U e₁) n a,rationalCohomologyMap (disjointComponentInclusion M M₂ V e₂) n a) := by
  rw [signedCoverCohomologyEquiv,LinearEquiv.trans_apply,disjointCoverCohomologyEquiv_apply,LinearEquiv.prodCongr_apply]
  simp only [rationalCohomologyEquivOfHomotopy_apply]
  apply Prod.ext <;> ext x
  · simp only [disjointComponentInclusion,rationalCohomologyMap_apply,rationalHomologyMap_comp,LinearMap.comp_apply]
    rfl
  · simp only [disjointComponentInclusion,rationalCohomologyMap_apply,rationalHomologyMap_comp,LinearMap.comp_apply]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem signedCoverIntersectionForm
    (hfund : M.rationalFundamentalClass = rationalHomologyMap (disjointComponentInclusion M M₁ U e₁) (4*k) M₁.rationalFundamentalClass -
      rationalHomologyMap (disjointComponentInclusion M M₂ V e₂) (4*k) M₂.rationalFundamentalClass)
    (a b : rationalCohomology M.space (2*k)) :
    signedProductForm (rationalIntersectionForm M₁ (2*k) (by omega)) (rationalIntersectionForm M₂ (2*k) (by omega))
      (signedCoverCohomologyEquiv M M₁ M₂ U V hU hV hcov hdisj e₁ e₂ (2*k) a) (signedCoverCohomologyEquiv M M₁ M₂ U V hU hV hcov hdisj e₁ e₂ (2*k) b) =
    rationalIntersectionForm M (2*k) (by omega) a b := by
  rw [signedCoverCohomologyEquiv_apply,signedCoverCohomologyEquiv_apply,signedProductForm_apply]
  change rationalCupProduct M₁.space (2*k) (2*k) (4*k) (by omega)
    (rationalCohomologyMap (disjointComponentInclusion M M₁ U e₁) (2*k) a)
    (rationalCohomologyMap (disjointComponentInclusion M M₁ U e₁) (2*k) b) M₁.rationalFundamentalClass -
      rationalCupProduct M₂.space (2*k) (2*k) (4*k) (by omega)
    (rationalCohomologyMap (disjointComponentInclusion M M₂ V e₂) (2*k) a)
    (rationalCohomologyMap (disjointComponentInclusion M M₂ V e₂) (2*k) b) M₂.rationalFundamentalClass =
      rationalCupProduct M.space (2*k) (2*k) (4*k) (by omega) a b M.rationalFundamentalClass
  rw [←rationalCupProduct_pullback,←rationalCupProduct_pullback,rationalCohomologyMap_apply,rationalCohomologyMap_apply,hfund,map_sub]

include hU hV hcov hdisj in
set_option backward.isDefEq.respectTransparency false in
theorem ordinarySignature_signedCover
    (hfund : M.rationalFundamentalClass = rationalHomologyMap (disjointComponentInclusion M M₁ U e₁) (4*k) M₁.rationalFundamentalClass -
      rationalHomologyMap (disjointComponentInclusion M M₂ V e₂) (4*k) M₂.rationalFundamentalClass) :
    ordinarySignature M = ordinarySignature M₁ - ordinarySignature M₂ := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  let := M₁.rationalCohomology_finiteDimensional (2*k)
  let := M₂.rationalCohomology_finiteDimensional (2*k)
  let B := rationalIntersectionForm M (2*k) (by omega)
  let B₁ := rationalIntersectionForm M₁ (2*k) (by omega)
  let B₂ := rationalIntersectionForm M₂ (2*k) (by omega)
  let b := Module.finBasis ℚ (rationalCohomology M.space (2*k))
  let b₁ := Module.finBasis ℚ (rationalCohomology M₁.space (2*k))
  let b₂ := Module.finBasis ℚ (rationalCohomology M₂.space (2*k))
  let E := signedCoverCohomologyEquiv M M₁ M₂ U V hU hV hcov hdisj e₁ e₂ (2*k)
  have hB : B.Nondegenerate := rationalIntersectionForm_nondegenerate M (2*k) (by omega)
  have hB₁ : B₁.Nondegenerate := rationalIntersectionForm_nondegenerate M₁ (2*k) (by omega)
  have hB₂ : B₂.Nondegenerate := rationalIntersectionForm_nondegenerate M₂ (2*k) (by omega)
  have hS : B.IsSymm := rationalIntersectionForm_symmetric M
  have hS₁ : B₁.IsSymm := rationalIntersectionForm_symmetric M₁
  have hS₂ : B₂.IsSymm := rationalIntersectionForm_symmetric M₂
  let a := hermitianDataOfBilinForm B b hB hS
  let a₁ := hermitianDataOfBilinForm B₁ b₁ hB₁ hS₁
  let a₂ := hermitianDataOfBilinForm B₂ b₂ hB₂ hS₂
  have H := Witt.ofData_isometry _ _ (hermitianDataOfBilinForm_isometry B (signedProductForm B₁ B₂) b (b₁.prod b₂) hB
    (signedProductForm_nondegenerate B₁ B₂ hB₁ hB₂) hS (signedProductForm_symmetric B₁ B₂ hS₁ hS₂) E
    (signedCoverIntersectionForm M M₁ M₂ U V hU hV hcov hdisj e₁ e₂ hfund))
  rw [Witt.ofData_isometry _ _ (signedProductForm_isometry B₁ B₂ b₁ b₂ hB₁ hB₂ hS₁ hS₂),Witt.ofData_sum] at H
  change Witt.ofData a = Witt.ofData a₁ + Witt.ofData a₂.negative at H
  change complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData a)) =
    complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData a₁)) - complexWittSignature (Witt.map rationalComplexStarHom (Witt.ofData a₂))
  rw [H,map_add,witt_map_negative_rationalComplex,map_add,map_neg,sub_eq_add_neg]

end Novikov
