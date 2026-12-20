module

public import Novikov.CompactDualityOpenCovers
public import Novikov.CompactSupportAbsoluteCap
public import Novikov.CupNaturality
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

set_option backward.isDefEq.respectTransparency false in
theorem chartedSpace_hasCompactDuality (d : ℕ) (X : TopCat.{0}) [T2Space X] [ChartedSpace (Fin d → ℝ) X] : HasCompactDuality X d := by
  let P (U : Set X) := IsOpen U ∧ ∃ x : X, U ⊆ (chartAt (Fin d → ℝ) x).source
  have hP (U : Set X) (hU : P U) : IsOpen U ∧ HasCompactDuality (TopCat.of U) d := by
    obtain ⟨hU,x,hx⟩ := hU
    let e := chartAt (Fin d → ℝ) x
    let V := e '' U
    have hV : IsOpen V := e.isOpen_image_of_subset_source hU hx
    let he : U ≃ₜ V := e.homeomorphOfImageSubsetSource hx rfl
    exact ⟨hU,hasCompactDuality_homeomorph he.symm (hasCompactDuality_euclidean_open d V hV)⟩
  have hInter (U V : Set X) (hU : P U) (hV : P V) : P (U∩V) := by
    obtain ⟨hU,x,hx⟩ := hU
    exact ⟨hU.inter hV.1,x,Set.inter_subset_left.trans hx⟩
  let U : X → Set X := fun x => (chartAt (Fin d → ℝ) x).source
  have hU (x : X) : P (U x) := ⟨(chartAt (Fin d → ℝ) x).open_source,x,Set.Subset.rfl⟩
  have hc : (⋃ x, U x) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩
  have hd := hasCompactDuality_openUnion d P hP hInter U hU
  rw [hc] at hd
  exact hasCompactDuality_homeomorph (Homeomorph.Set.univ X) hd

attribute [local instance] ClosedOrientedManifold.hausdorff ClosedOrientedManifold.compact

set_option backward.isDefEq.respectTransparency false in
theorem ClosedOrientedManifold.compactPoincareDuality {d : ℕ} (M : ClosedOrientedManifold.{0} d) :
    CompactDuality M.compactRationalOrientation := by
  let := M.charts
  exact chartedSpace_hasCompactDuality d M.space M.compactRationalOrientation M.compactRationalOrientation_nonzero

set_option backward.isDefEq.respectTransparency false in
theorem ClosedOrientedManifold.rationalPoincareDuality {d : ℕ} (M : ClosedOrientedManifold.{0} d) (p q : ℕ) (h : p+q=d) :
    Function.Bijective (fun a : rationalCohomology M.space q => rationalCapProduct M.space p q d h a M.rationalFundamentalClass) := by
  let e := compactlySupportedCohomologyEquiv M.space q
  have he (a : compactlySupportedCohomology M.space q) :
      compactSupportCap M.compactRationalOrientation p q h a = rationalCapProduct M.space p q d h (e a) M.rationalFundamentalClass :=
    compactSupportCap_of_absolute p q d h M.rationalFundamentalClass a
  have hdual := M.compactPoincareDuality.1 p q h
  have hf : (fun a : rationalCohomology M.space q => rationalCapProduct M.space p q d h a M.rationalFundamentalClass) =
    (compactSupportCap M.compactRationalOrientation p q h) ∘ e.symm := by
      funext a
      rw [Function.comp_apply,he,e.apply_symm_apply]
  rw [hf]
  exact hdual.comp e.symm.bijective

def ClosedOrientedManifold.rationalPoincareDualityEquiv {d : ℕ} (M : ClosedOrientedManifold.{0} d) (p q : ℕ) (h : p+q=d) :
    rationalCohomology M.space q ≃ₗ[ℚ] rationalHomology M.space p :=
  (compactlySupportedCohomologyEquiv M.space q).symm.trans
    (LinearEquiv.ofBijective (compactSupportCap M.compactRationalOrientation p q h) (M.compactPoincareDuality.1 p q h))

set_option backward.isDefEq.respectTransparency false in
theorem ClosedOrientedManifold.rationalPoincareDualityEquiv_apply {d : ℕ} (M : ClosedOrientedManifold.{0} d) (p q : ℕ) (h : p+q=d)
    (a : rationalCohomology M.space q) :
    M.rationalPoincareDualityEquiv p q h a = rationalCapProduct M.space p q d h a M.rationalFundamentalClass := by
  change compactSupportCap M.compactRationalOrientation p q h ((compactlySupportedCohomologyEquiv M.space q).symm a) = _
  unfold ClosedOrientedManifold.compactRationalOrientation
  rw [compactSupportCap_of_absolute p q d h M.rationalFundamentalClass]
  rw [LinearEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
theorem ClosedOrientedManifold.rationalHomology_finiteDimensional {d : ℕ} (M : ClosedOrientedManifold.{0} d) (p : ℕ) :
    FiniteDimensional ℚ (rationalHomology M.space p) := by
  by_cases hp : p ≤ d
  · let q := d-p
    let ePQ := M.rationalPoincareDualityEquiv p q (by dsimp [q]; omega)
    let eQP := M.rationalPoincareDualityEquiv q p (by dsimp [q]; omega)
    rw [FiniteDimensional,←Module.rank_lt_aleph0_iff]
    by_contra! h
    have hpq := rank_lt_rank_dual (K := ℚ) (V := rationalHomology M.space p) h
    change Module.rank ℚ (rationalHomology M.space p) < Module.rank ℚ (rationalCohomology M.space p) at hpq
    rw [eQP.rank_eq] at hpq
    have hq := h.trans hpq.le
    have hqp := rank_lt_rank_dual (K := ℚ) (V := rationalHomology M.space q) hq
    change Module.rank ℚ (rationalHomology M.space q) < Module.rank ℚ (rationalCohomology M.space q) at hqp
    rw [ePQ.rank_eq] at hqp
    exact (lt_irrefl _) (hpq.trans hqp)
  · let := M.compactPoincareDuality.2.1 p (by omega)
    infer_instance

theorem ClosedOrientedManifold.rationalCohomology_finiteDimensional {d : ℕ} (M : ClosedOrientedManifold.{0} d) (p : ℕ) :
    FiniteDimensional ℚ (rationalCohomology M.space p) := by
  let := M.rationalHomology_finiteDimensional p
  infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem rationalIntersectionForm_nondegenerate {d : ℕ} (M : ClosedOrientedManifold.{0} d) (m : ℕ) (h : m+m=d) :
    (rationalIntersectionForm M m h).Nondegenerate := by
  let e := M.rationalPoincareDualityEquiv m m h
  have he (a b : rationalCohomology M.space m) : rationalIntersectionForm M m h a b = a (e b) := by
    rw [M.rationalPoincareDualityEquiv_apply]
    exact (rationalCapProduct_pairing M.space m m d h b a M.rationalFundamentalClass).symm
  constructor
  · intro a ha
    apply LinearMap.ext
    intro x
    obtain ⟨b,rfl⟩ := e.surjective x
    rw [←he]
    exact ha b
  · intro b hb
    apply e.injective
    rw [map_zero]
    apply (Module.eval_apply_injective ℚ)
    apply LinearMap.ext
    intro a
    change a (e b) = a 0
    rw [←he,map_zero]
    exact hb a

end Novikov
