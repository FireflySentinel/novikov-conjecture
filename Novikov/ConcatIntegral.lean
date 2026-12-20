module

public import Novikov.RawProductExpansion
public import Novikov.TimeProductIntegration
public import Novikov.RegularTimes
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost MeasureTheory Set Function Filter IntegratedWords
open scoped ENNReal Classical

variable {X J D : Type*} [MeasurableSpace X] [Countable J] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {μ : Measure X} (f : J→X→D)

omit [NormedSpace ℝ D] in
theorem ae_summable_norm_of_integral_norm (hi : ∀ j, Integrable (f j) μ) (hs : Summable (fun j => ∫ x, ‖f j x‖ ∂μ)) :
    ∀ᵐ x ∂μ, Summable (fun j => ‖f j x‖) := by
  apply summable_norm_of_tsum_eLpNorm_ne_top (p:=1) le_rfl
  have h (j : J) : eLpNorm (f j) 1 μ = ‖∫ x, ‖f j x‖ ∂μ‖ₑ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hi j).aestronglyMeasurable]
    change (∫⁻ x, (‖f j x‖₊ : ℝ≥0∞) ∂μ) = _
    rw [lintegral_coe_eq_integral _ (hi j).norm,← ofReal_norm,Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rfl
  simp_rw [h]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hs.abs

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost MeasureTheory Set Filter IntegratedWords
open scoped ENNReal Classical

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {α : IsometricAction ℂ G A} {l r : RawSeries}
  (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1) (p : CrossedProduct α) (hp : p*p=p)
  (x y : ChartTestValue G) (h : G) {f : WordPoint G l × WordPoint G r → A}

local notation "C" => R.connection τ

include hp in
theorem productWordFiberIntegral_of_expansion (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r)))
    (z : ProductWordIndex l r)
    (hval :
      let m := z.2.1.val.1
      let n := z.2.1.val.2
      let q := (l m).get z.2.2.1
      let q' := (r n).get z.2.2.2
      ∀ u∈orthant (m+n), RegularTimes (frontTimes (m:=m) (n:=n) u) ∧ RegularTimes (backTimes (m:=m) (n:=n) u) →
        ∀ g : (Fin (m+1)→G)×(Fin (n+1)→G), productWordFiberValue f z g (frontTimes u,backTimes u) =
          ((q.multiplier (frontTimes u)*q'.multiplier (backTimes u):ℝ):ℂ) •
          expandedProductCoefficient q q' u C α p x y h g) :
    productWordFiberIntegral f z = evaluateIntegratedWord C α p
      (concatWord ((l z.2.1.val.1).get z.2.2.1) ((r z.2.1.val.2).get z.2.2.2)) x y h := by
  let m := z.2.1.val.1
  let n := z.2.1.val.2
  let q := (l m).get z.2.2.1
  let q' := (r n).get z.2.2.2
  let e := splitTimesEquiv m n
  let μ₁ : Measure (Times m) := volume.restrict (orthant m)
  let μ₂ : Measure (Times n) := volume.restrict (orthant n)
  let ν : Measure (Times (m+n)) := volume.restrict (orthant (m+n))
  let f₁ (g : (Fin (m+1)→G)×(Fin (n+1)→G)) (t : Times m×Times n) := productWordFiberValue f z g t
  have hfi (g) : Integrable (f₁ g) (μ₁.prod μ₂) := productWordFiberValue_integrable hf z g
  have hfs : Summable (fun g => ∫ t, ‖f₁ g t‖ ∂μ₁.prod μ₂) := (productWordFiber_norm_summable hf).sigma_factor z
  have hsum := ae_summable_norm_of_integral_norm f₁ hfi hfs
  have hreg : ∀ᵐ t ∂μ₁.prod μ₂, RegularTimes t.1 ∧ RegularTimes t.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (regularTimes_ae m)).and (Measure.quasiMeasurePreserving_snd.ae (regularTimes_ae n))
  have he : MeasurePreserving e ν (μ₁.prod μ₂) := splitTimesEquiv_measurePreserving m n
  change (∫ t, ∑' g, f₁ g t ∂μ₁.prod μ₂) = evaluateIntegratedWord C α p
    (concatWord q q') x y h
  rw [← he.integral_comp' (fun t => ∑' g, f₁ g t)]
  unfold evaluateIntegratedWord
  apply MeasureTheory.integral_congr_ae
  filter_upwards [he.quasiMeasurePreserving.ae hsum,he.quasiMeasurePreserving.ae hreg,ae_restrict_mem (orthant_measurable (m+n))] with u hsu hru hu
  have hreg' : RegularTimes (frontTimes u) ∧ RegularTimes (backTimes u) := by simpa [e] using hru
  have hsu' : Summable (fun g => ‖f₁ g (frontTimes u,backTimes u)‖) := by simpa [e] using hsu
  change (∑' g, f₁ g (frontTimes u,backTimes u)) =
    ((q.multiplier (frontTimes u)*q'.multiplier (backTimes u):ℝ):ℂ) •
      ∑' g, evaluateTerm C α p (concatWord q q') u g x y h
  let c : ℂ := ((q.multiplier (frontTimes u)*q'.multiplier (backTimes u):ℝ):ℂ)
  let gF := expandedProductCoefficient q q' u C α p x y h
  have hval' (g) : f₁ g (frontTimes u,backTimes u) = c • gF g := hval u hu hreg' g
  simp_rw [hval']
  by_cases hc : c=0
  · simp [hc,c]
  · have hs' : Summable gF := by
      have H := hsu'.of_norm.const_smul c⁻¹
      simpa only [hval',smul_smul,inv_mul_cancel₀ hc,one_smul] using H
    rw [hs'.tsum_const_smul]
    change c • (∑' g, expandedProductCoefficient q q' u C α p x y h g) = _
    exact congrArg (fun B => c • B) (concatWord_tsum_product q q' u R τ α p hp x y h hs').symm

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Bost MeasureTheory Set Function Filter IntegratedWords
open scoped ENNReal Classical

variable {G D : Type*} [Group G] [NormedRing D] [NormedAlgebra ℂ D] [CompleteSpace D]
    (C : ChartConnection G) (α : IsometricAction ℂ G D) (p : CrossedProduct α)
    (l r : RawSeries) (x y : ChartTestValue G) (h : G)

omit [CompleteSpace D] in
theorem evaluateIntegratedWord_cast {m n : ℕ} (q : IntegratedWord m) (he : m=n) :
    evaluateIntegratedWord C α p (q.cast he) x y h = evaluateIntegratedWord C α p q x y h := by
  subst n
  rfl

omit [CompleteSpace D] in
theorem evaluateSeries_mulRaw_eq :
    evaluateSeries C α p (mulRaw l r) x y h =
      ∑' k, ∑ z : Finset.HasAntidiagonal.antidiagonal k,
        ∑ j : Fin (l z.val.1).length, ∑ j' : Fin (r z.val.2).length,
          evaluateIntegratedWord C α p (concatWord ((l z.val.1).get j) ((r z.val.2).get j')) x y h := by
  unfold evaluateSeries
  apply tsum_congr
  intro k
  unfold mulRaw
  let L := (Finset.HasAntidiagonal.antidiagonal k)
  let f (z : ℕ × ℕ) := ∑ j : Fin (l z.1).length, ∑ j' : Fin (r z.2).length,
    evaluateIntegratedWord C α p (concatWord ((l z.1).get j) ((r z.2).get j')) x y h
  change ((L.toList.attach.flatMap fun z => (l z.val.1).flatMap fun q => (r z.val.2).map fun q' =>
    (concatWord q q').cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp z.2))).map
      (fun q => evaluateIntegratedWord C α p q x y h)).sum = _
  rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  have hz (z : {p // p∈L.toList}) : (((l z.val.1).flatMap fun q => (r z.val.2).map fun q' =>
    (concatWord q q').cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp z.2))).map
      (fun q => evaluateIntegratedWord C α p q x y h)).sum = f z.val := by
    rw [List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
    unfold f
    rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [List.map_map]
    rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
    refine Finset.sum_congr rfl fun j' _ => ?_
    exact evaluateIntegratedWord_cast C α p x y h _ _
  have hp (z : {p // p∈L.toList}) : (List.sum ∘ fun a => List.map (fun q => evaluateIntegratedWord C α p q x y h)
    (List.flatMap (fun q => List.map (fun q' => (concatWord q q').cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp a.2))) (r a.val.2)) (l a.val.1))) z = f z.val := hz z
  rw [show (List.sum ∘ fun a => List.map (fun q => evaluateIntegratedWord C α p q x y h)
    (List.flatMap (fun q => List.map (fun q' => (concatWord q q').cast (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp a.2))) (r a.val.2)) (l a.val.1))) =
      (fun z : {p // p∈L.toList} => f z.val) from funext hp]
  rw [List.attach_map_val (f:=f),← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  exact (Finset.sum_attach L f).symm

end Novikov.PathCalculus
