module

public import Novikov.RowSeparation

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus
open scoped ContDiff

def bumpPrimitive (ab : RationalTestInterval) (v : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..v, smoothIntervalBump ab.val.1 ab.val.2 t

theorem bumpPrimitive_hasDerivAt (ab : RationalTestInterval) (v : ℝ) :
    HasDerivAt (bumpPrimitive ab) (smoothIntervalBump ab.val.1 ab.val.2 v) v :=
  ((smoothIntervalBump_contDiff _ _).continuous.integral_hasStrictDerivAt _ _).hasDerivAt

theorem bumpPrimitive_contDiff (ab : RationalTestInterval) : ContDiff ℝ ∞ (bumpPrimitive ab) := by
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun v => (bumpPrimitive_hasDerivAt _ _).differentiableAt,
    (by rw [funext fun v => (bumpPrimitive_hasDerivAt ab v).deriv]; exact smoothIntervalBump_contDiff _ _)⟩

theorem bumpPrimitive_eq_integral (ab : RationalTestInterval) (v : ℝ) (hv : v ≤ 0) :
    bumpPrimitive ab v = ∫ t in Ico (-1 : ℝ) 0,
      (Iio v).indicator (smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ)) t := by
  let ξ := smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ)
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  by_cases h : -1 ≤ v
  · have he : Iio v ∩ Ico (-1 : ℝ) 0 = Ico (-1 : ℝ) v := by
      ext t; simp only [mem_inter_iff,mem_Iio,mem_Ico]
      constructor
      · exact fun ht => ⟨ht.2.1,ht.1⟩
      · exact fun ht => ⟨ht.2,ht.1,ht.2.trans_le hv⟩
    rw [he,integral_Ico_eq_integral_Ioc,bumpPrimitive,intervalIntegral.integral_of_le h]
  · have hv' : v < -1 := lt_of_not_ge h
    have he : Iio v ∩ Ico (-1 : ℝ) 0 = ∅ := by
      ext t
      simp only [mem_inter_iff,mem_Iio,mem_Ico,mem_empty_iff_false,iff_false]
      intro ht
      linarith [ht.1,ht.2.1]
    rw [he,bumpPrimitive,intervalIntegral.integral_of_ge hv'.le]
    simp only [Measure.restrict_empty,integral_zero_measure]
    apply neg_eq_zero.mpr
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    apply smoothIntervalBump_zero
    have ha : (-1 : ℝ) < ab.val.1 := by exact_mod_cast ab.property.1
    intro h
    linarith [h.1,ht.2]

def labelValue {G : Type*} (g x : G) : ℝ := by
  classical exact if x=g then 1 else 0

def bumpChart {G : Type*} {n : ℕ} (labels : Fin (n+1) → G) (g : G)
    (ab : RationalTestInterval) (v : ℤ → ℝ) : ℝ :=
  labelValue g (labels (Fin.last n)) * bumpPrimitive ab 0 +
    ∑ i : Fin n, (labelValue g (labels i.castSucc) - labelValue g (labels i.succ)) *
      bumpPrimitive ab (v (i.val : ℤ))

theorem bumpChart_smooth {G : Type*} {n : ℕ} (labels : Fin (n+1) → G) (g : G)
    (ab : RationalTestInterval) : Gr.CD ∞ (bumpChart labels g ab) := by
  unfold bumpChart
  apply Gr.CD.add (Gr.CD.const _)
  apply Gr.CD.sum
  intro i _
  exact (Gr.CD.const _).mul (Gr.CD.comp (bumpPrimitive_contDiff ab) (Gr.CD.coord _))

theorem bumpChart_pd {G : Type*} {n : ℕ} (labels : Fin (n+1) → G) (g : G)
    (ab : RationalTestInterval) (v : Fin n → ℝ) (j : Fin n) :
    Gr.pd (j.val : ℤ) (bumpChart labels g ab) (cutCoordinates v) =
      cutDifferential labels g ab v j := by
  classical
  let w := cutCoordinates v
  let F (i : Fin n) (u : ℤ → ℝ) :=
    (labelValue g (labels i.castSucc) - labelValue g (labels i.succ)) *
      bumpPrimitive ab (u (i.val : ℤ))
  have hf (i : Fin n) : Gr.CD 1 (F i) :=
    (Gr.CD.const _).mul (Gr.CD.comp ((bumpPrimitive_contDiff _).of_le (by simp)) (Gr.CD.coord _))
  have he : bumpChart labels g ab =
      fun u => labelValue g (labels (Fin.last n)) * bumpPrimitive ab 0 + ∑ i : Fin n, F i u := rfl
  rw [he, Gr.pd_add (Gr.CD.const _) (Gr.CD.sum fun i _ => hf i), Gr.pd_const,zero_add,
    Gr.pd_sum (fun i _ => hf i)]
  have hpd (i : Fin n) : Gr.pd (j.val : ℤ) (F i) w =
      if i=j then (labelValue g (labels j.castSucc)-labelValue g (labels j.succ)) *
        smoothIntervalBump ab.val.1 ab.val.2 (v j) else 0 := by
    unfold F
    rw [Gr.pd_mul (Gr.CD.const _) (Gr.CD.comp ((bumpPrimitive_contDiff _).of_le (by simp)) (Gr.CD.coord _)),
      Gr.pd_const,zero_mul,zero_add,Gr.pd_comp (fun x => (bumpPrimitive_hasDerivAt ab x).differentiableAt)
        (Gr.CD.coord _)]
    rw [Gr.pd_coord]
    by_cases h : i=j
    · subst i
      simp [cutCoordinates,w,(bumpPrimitive_hasDerivAt ab _).deriv]
    · have h' : (i.val:ℤ) ≠ (j.val:ℤ) := by exact_mod_cast fun he => h (Fin.ext he)
      simp [h,h']
  change ∑ i : Fin n, Gr.pd (j.val : ℤ) (F i) w = _
  simp_rw [hpd]
  simp [cutDifferential,labelValue,mul_comm]

end Novikov.Sampling

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus

theorem cutIndex_indicator_sum {G : Type*} {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (v : Fin n → ℝ) (hv : Monotone v) (t : ℝ) :
    labelValue g (labels (Chart.cutIndex v t)) = labelValue g (labels (Fin.last n)) +
      ∑ i : Fin n, if t < v i then
        labelValue g (labels i.castSucc) - labelValue g (labels i.succ) else 0 := by
  classical
  let k := Chart.cutIndex v t
  let a (m : ℕ) : ℝ := if h : m < n+1 then labelValue g (labels ⟨m,h⟩) else 0
  have hk (i : Fin n) : i.val < k.val ↔ v i ≤ t :=
    Fin.lt_card_filter_univ_iff_apply_of_imp (fun i => v i ≤ t) (fun i j h hi => (hv h).trans hi)
  have he (i : Fin n) : t < v i ↔ k.val ≤ i.val := by rw [← not_le,← hk,not_lt]
  have hA (i : Fin n) : labelValue g (labels i.castSucc) = a i.val := by
    simp [a]
    congr 2
  have hB (i : Fin n) : labelValue g (labels i.succ) = a (i.val+1) := by
    simp [a]
    congr 2
  have ha (i : Fin (n+1)) : a i.val = labelValue g (labels i) := by
    unfold a
    rw [dite_eq_left i.isLt]
  change labelValue g (labels k) = labelValue g (labels (Fin.last n)) + _
  rw [← ha k, ← ha (Fin.last n)]
  change a k.val = a n + _
  simp_rw [he,hA,hB]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if k.val ≤ i then a i-a (i+1) else 0)]
  have hsum : ∑ i ∈ Finset.range n, (if k.val ≤ i then a i-a (i+1) else 0) =
      ∑ i ∈ Finset.Ico k.val n, (a i-a (i+1)) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp [Finset.mem_Ico,and_comm]
  rw [hsum,Finset.sum_Ico_eq_sub _ (show k.val ≤ n by omega)]
  simp only [Finset.sum_range_sub']
  ring

theorem bumpChart_eq_pathTest {G : Type*} {n : ℕ} (c : Chart G n)
    (g : G) (ab : RationalTestInterval) :
    bumpChart c.labels g ab (cutCoordinates c.cuts) = pathTest c.path g ab := by
  classical
  let ξ := smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ)
  let μ : Measure ℝ := volume.restrict (Ico (-1 : ℝ) 0)
  let a (i : Fin n) := labelValue g (c.labels i.castSucc) - labelValue g (c.labels i.succ)
  have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ico]⟩
  have hξ : Integrable ξ μ :=
    Integrable.of_bound ((smoothIntervalBump_contDiff _ _).continuous.measurable.aestronglyMeasurable)
      1 (ae_of_all _ fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (smoothIntervalBump_nonneg _ _ _)]; exact smoothIntervalBump_le_one _ _ _)
  have hI (i : Fin n) : Integrable (fun t => a i * (Iio (c.cuts i)).indicator ξ t) μ :=
    (hξ.indicator measurableSet_Iio).const_mul _
  have h0 : bumpPrimitive ab 0 = ∫ t, ξ t ∂μ := by
    rw [bumpPrimitive,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 0)]
    exact integral_Ico_eq_integral_Ioc.symm
  have hcut (i : Fin n) : cutCoordinates c.cuts (i.val:ℤ) = c.cuts i := by
    have hp : (0 : ℤ) ≤ i.val ∧ (i.val : ℤ).toNat < n := by simp
    simp [cutCoordinates,hp]
  unfold bumpChart
  simp_rw [hcut, bumpPrimitive_eq_integral ab _ (c.nonpos _)]
  change labelValue g (c.labels (Fin.last n)) * _ + ∑ i : Fin n, a i * _ = _
  rw [h0,← integral_const_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => hI i),← integral_add (hξ.const_mul _) (integrable_finsetSum _ (fun i _ => hI i))]
  rw [← chartPathTest_eq_pathTest c g ab,chartPathTest]
  apply integral_congr_ae
  filter_upwards with t
  rw [chartTestIntegrand]
  change labelValue g (c.labels (Fin.last n)) * ξ t +
      ∑ i : Fin n, a i * (Iio (c.cuts i)).indicator ξ t =
    ξ t * labelValue g (c.labels (Chart.cutIndex c.cuts t))
  rw [cutIndex_indicator_sum c.labels g c.cuts c.ordered, mul_add,Finset.mul_sum]
  rw [mul_comm (ξ t)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : t < c.cuts i <;> simp [a,h,Set.indicator, mul_comm]

end Novikov.Sampling

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus
open scoped ContDiff

theorem bumpPrimitive_iterated_bound (ab : RationalTestInterval) (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : ℝ, v ≤ 0 → |iteratedDeriv j (bumpPrimitive ab) v| ≤ C := by
  cases j with
  | zero =>
      refine ⟨1,le_rfl,fun v hv => ?_⟩
      rw [iteratedDeriv_zero,bumpPrimitive_eq_integral _ _ hv,← Real.norm_eq_abs]
      let μ : Measure ℝ := volume.restrict (Ico (-1:ℝ) 0)
      have : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ico]⟩
      have hb : ∀ t : ℝ, ‖(Iio v).indicator
          (smoothIntervalBump (ab.val.1 : ℝ) (ab.val.2 : ℝ)) t‖ ≤ 1 := by
        intro t
        by_cases h : t ∈ Iio v
        · rw [Set.indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (smoothIntervalBump_nonneg _ _ _)]
          exact smoothIntervalBump_le_one _ _ _
        · simp [Set.indicator_of_notMem h]
      have h := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hb)
      simpa [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ico] using h
  | succ j =>
      have hderiv : deriv (bumpPrimitive ab) = smoothIntervalBump ab.val.1 ab.val.2 :=
        funext fun v => (bumpPrimitive_hasDerivAt _ _).deriv
      rw [iteratedDeriv_succ',hderiv]
      let f := iteratedDeriv j (smoothIntervalBump ab.val.1 ab.val.2)
      have hcomp : HasCompactSupport f := by
        dsimp [f]
        induction j with
        | zero => simpa using smoothIntervalBump_hasCompactSupport (ab.val.1 : ℝ) (ab.val.2 : ℝ)
        | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
      have hc : Continuous f := (by
        change Continuous (iteratedDeriv j (smoothIntervalBump ab.val.1 ab.val.2))
        rw [iteratedDeriv_eq_iterate]
        exact (ContDiff.iterate_deriv j (smoothIntervalBump_contDiff _ _)).continuous)
      by_cases hne : (tsupport f).Nonempty
      · obtain ⟨x,hx,hmax⟩ := hcomp.exists_isMaxOn hne hc.abs.continuousOn
        refine ⟨max 1 |f x|,le_max_left _ _,fun v _ => ?_⟩
        by_cases hv : v ∈ tsupport f
        · exact (hmax hv).trans (le_max_right _ _)
        · simp [f,show f v=0 from image_eq_zero_of_notMem_tsupport hv]
      · refine ⟨1,le_rfl,fun v _ => ?_⟩
        change |f v| ≤ 1
        rw [image_eq_zero_of_notMem_tsupport (fun hv => hne ⟨v,hv⟩)]
        norm_num

theorem formCoordinateDerivs_const (l : List ℤ) (c : ℝ) :
    formCoordinateDerivs l (fun _ => c) = fun _ => if l=[] then c else 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [formCoordinateDerivs,ih]; funext v; simp [Gr.pd_const]

theorem formCoordinateDerivs_sum {ι : Type*} (s : Finset ι) (l : List ℤ)
    (F : ι → (ℤ → ℝ) → ℝ) (hF : ∀ i, Gr.CD ∞ (F i)) :
    formCoordinateDerivs l (fun v => ∑ i ∈ s, F i v) =
      fun v => ∑ i ∈ s, formCoordinateDerivs l (F i) v := by
  have hsmooth (i : ι) (l : List ℤ) : Gr.CD ∞ (formCoordinateDerivs l (F i)) := by
    induction l with
    | nil => exact hF i
    | cons j l ih => exact ih.pd (by simp) _
  induction l with
  | nil => rfl
  | cons j l ih =>
      simp only [formCoordinateDerivs,ih]
      funext v
      exact Gr.pd_sum (fun i hi => (hsmooth i l).of_le (by simp)) j v

theorem formCoordinateDerivs_add (l : List ℤ) (f g : (ℤ → ℝ) → ℝ)
    (hf : Gr.CD ∞ f) (hg : Gr.CD ∞ g) :
    formCoordinateDerivs l (fun v => f v+g v) =
      fun v => formCoordinateDerivs l f v + formCoordinateDerivs l g v := by
  have h (f : (ℤ → ℝ) → ℝ) (hf : Gr.CD ∞ f) (l : List ℤ) :
      Gr.CD ∞ (formCoordinateDerivs l f) := by
    induction l with
    | nil => exact hf
    | cons j l ih => exact ih.pd (by simp) _
  induction l with
  | nil => rfl
  | cons j l ih =>
      simp only [formCoordinateDerivs,ih]
      funext v
      exact Gr.pd_add ((h f hf l).of_le (by simp)) ((h g hg l).of_le (by simp)) j v

theorem formCoordinateDerivs_one (ab : RationalTestInterval) (c : ℝ) (i : ℤ) (l : List ℤ) :
    formCoordinateDerivs l (fun v => c * bumpPrimitive ab (v i)) =
      fun v => if ∀ j ∈ l, j=i then c * iteratedDeriv l.length (bumpPrimitive ab) (v i) else 0 := by
  classical
  induction l with
  | nil => simp [formCoordinateDerivs]
  | cons j l ih =>
      simp only [formCoordinateDerivs,ih]
      by_cases hl : ∀ k ∈ l, k=i
      · have he : (fun v : ℤ → ℝ => if ∀ k ∈ l, k=i then c * iteratedDeriv l.length (bumpPrimitive ab) (v i) else 0) =
          (fun v => c * iteratedDeriv l.length (bumpPrimitive ab) (v i)) := funext fun _ => ite_eq_left hl
        rw [he]
        have hd : ContDiff ℝ ∞ (iteratedDeriv l.length (bumpPrimitive ab)) := by
          rw [iteratedDeriv_eq_iterate]
          exact ContDiff.iterate_deriv _ (bumpPrimitive_contDiff ab)
        funext v
        rw [Gr.pd_mul (Gr.CD.const _) (Gr.CD.comp (hd.of_le (by simp)) (Gr.CD.coord _)),
          Gr.pd_const,zero_mul,zero_add, Gr.pd_comp (hd.differentiable (by simp)) (Gr.CD.coord _),
          Gr.pd_coord]
        by_cases h : j=i
        · subst j
          have hh : ∀ x ∈ i::l, x=i := by
            intro x hx
            rcases List.mem_cons.mp hx with hx | hx
            · exact hx
            · exact hl x hx
          rw [ite_eq_left hh]
          simp [iteratedDeriv_succ]
        · have hh : ¬ ∀ x ∈ j::l, x=i := fun hh => h (hh j (List.mem_cons_self))
          rw [ite_eq_right hh]
          simp [Ne.symm h]
      · simp [hl,List.mem_cons,forall_eq_or_imp]
        funext v
        exact Gr.pd_const _ _ _

theorem bumpChart_coordinateBound {G : Type*} (g : G) (ab : RationalTestInterval) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (labels : Fin (n+1) → G) (v : Fin n → ℝ),
      validCutCoordinates v → ∀ l : List ℤ, l.length=j →
        |formCoordinateDerivs l (bumpChart labels g ab) (cutCoordinates v)| ≤ C^(n+1) := by
  obtain ⟨C,hC,hcb⟩ := bumpPrimitive_iterated_bound ab j
  refine ⟨2*C,by positivity,?_⟩
  intro n labels v hv l hl
  let a (i : Fin n) := labelValue g (labels i.castSucc)-labelValue g (labels i.succ)
  let F (i : Fin n) (w : ℤ → ℝ) := a i * bumpPrimitive ab (w (i.val:ℤ))
  have hF (i : Fin n) : Gr.CD ∞ (F i) :=
    (Gr.CD.const _).mul (Gr.CD.comp (bumpPrimitive_contDiff _) (Gr.CD.coord _))
  have hsum : Gr.CD ∞ (fun w => ∑ i : Fin n, F i w) := Gr.CD.sum fun i _ => hF i
  change |formCoordinateDerivs l (fun w => labelValue g (labels (Fin.last n))*bumpPrimitive ab 0 +
    ∑ i : Fin n, F i w) (cutCoordinates v)| ≤ _
  rw [formCoordinateDerivs_add l _ _ (Gr.CD.const _) hsum, formCoordinateDerivs_const,
    formCoordinateDerivs_sum Finset.univ l F hF]
  have h0 : |(if l=[] then labelValue g (labels (Fin.last n))*bumpPrimitive ab 0 else 0)| ≤ C := by
    split_ifs with h
    · have hj : j=0 := by simp [h] at hl; exact hl.symm
      have h1 := hcb 0 le_rfl
      subst j
      rw [hj,iteratedDeriv_zero] at h1
      have hlabel : |labelValue g (labels (Fin.last n))| ≤ 1 := by unfold labelValue; split <;> simp
      rw [abs_mul]
      exact (mul_le_mul hlabel h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_zero]; linarith
  have hI (i : Fin n) : |formCoordinateDerivs l (F i) (cutCoordinates v)| ≤ C := by
    unfold F
    rw [formCoordinateDerivs_one]
    split_ifs
    · have hcoord : cutCoordinates v (i.val:ℤ) = v i := by simp [cutCoordinates]
      change |a i * iteratedDeriv l.length (bumpPrimitive ab) (cutCoordinates v (i.val:ℤ))| ≤ C
      rw [hcoord,hl,abs_mul]
      have h1 : |a i| ≤ 1 := by
        classical
        unfold a labelValue
        split <;> split <;> norm_num
      exact (mul_le_mul h1 (hcb _ (hv.2 i)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_zero]; linarith
  calc
    _ ≤ C + ∑ i : Fin n, C := by
      refine (abs_add_le _ _).trans (add_le_add h0 ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hI i)
    _ = (n+1)*C := by simp; ring
    _ ≤ (2*C)^(n+1) := by
      have hN : (n+1 : ℝ) ≤ (2:ℝ)^(n+1) := by
        exact_mod_cast (show n+1 ≤ 2^(n+1) from (Nat.lt_pow_self (by decide : 1 < 2)).le)
      rw [mul_pow]
      exact mul_le_mul hN (le_self_pow₀ hC (by omega)) (by linarith) (by positivity)

end Novikov.Sampling

namespace Novikov.Sampling

open Set MeasureTheory
open Novikov.PathCalculus
open scoped ContDiff

variable {G : Type*} [Group G]

def scalarBumpFamily (g : G) (ab : RationalTestInterval) : ChartFamily G :=
  fun _n labels v => Gr.scalar (bumpChart labels g ab v)

theorem evaluateDifferentialForm_scalar {n k : ℕ} (c : ℝ)
    (vectors : Fin k → (Fin n → ℝ)) :
    evaluateDifferentialForm (Gr.scalar c) vectors = if k=0 then c else 0 := by
  classical
  by_cases h : k=0
  · subst k
    simp only [evaluateDifferentialForm,Gr.scalar_apply,Finset.card_eq_zero,ite_true]
    rw [Finset.sum_eq_single ∅]
    · simp only [ite_true,dite_true]
      change c * (Matrix.of (fun i j : Fin 0 => cutCoordinates (vectors j) ((∅ : Finset ℤ).orderEmbOfFin rfl i))).det = c
      rw [Matrix.det_isEmpty,mul_one]
    · intro I _ hI
      simp [hI]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro I _
    by_cases hI : I = ∅
    · subst I
      simp [Ne.symm h]
    · simp [Gr.scalar_apply,hI]

omit [Group G] in
theorem pathTest_eq_of_eq_on_support (x y : Path G) (g : G) (ab : RationalTestInterval)
    (h : ∀ (t : UnitTime), (ab.val.1 : ℝ) < (t:ℝ) → (t:ℝ) < (ab.val.2:ℝ) →
      x.value t = y.value t) : pathTest x g ab = pathTest y g ab := by
  unfold pathTest
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  by_cases hinside : (ab.val.1 : ℝ) < t ∧ t < (ab.val.2 : ℝ)
  · have he := h ⟨t,ht⟩ hinside.1 hinside.2
    unfold pathLabelIndicator
    have ht' : -1 ≤ t ∧ t < 0 := ht
    rw [dite_eq_left ht',dite_eq_left ht']
    rw [show x.value ⟨t,ht'⟩ = y.value ⟨t,ht'⟩ from he]
  · rw [smoothIntervalBump_zero _ _ _ hinside,zero_mul,zero_mul]

omit [Group G] in
theorem scalarBumpFamily_compatible (g : G) (ab : RationalTestInterval) (a b : ℝ)
    (ha : a ≤ ab.val.1) (hb : (ab.val.2:ℝ) ≤ b) :
    chartCompatibleOn a b (scalarBumpFamily g ab) := by
  intro r p q U hU hvalid he z hz k vectors
  unfold ChartPlot.pullbackValue scalarBumpFamily
  rw [evaluateDifferentialForm_scalar,evaluateDifferentialForm_scalar]
  have h1 := bumpChart_eq_pathTest (cutsToChart p.labels (p.cutMap z) (hvalid z hz).1) g ab
  have h2 := bumpChart_eq_pathTest (cutsToChart q.labels (q.cutMap z) (hvalid z hz).2) g ab
  change bumpChart p.labels g ab (cutCoordinates (p.cutMap z)) =
    pathTest (p.valueAt z (hvalid z hz).1) g ab at h1
  change bumpChart q.labels g ab (cutCoordinates (q.cutMap z)) =
    pathTest (q.valueAt z (hvalid z hz).2) g ab at h2
  rw [h1,h2]
  have h := pathTest_eq_of_eq_on_support _ _ g ab (fun t ht hu =>
    he z hz (hvalid z hz).1 (hvalid z hz).2 t (ha.trans ht.le) (hu.trans_le hb))
  rw [h]

theorem scalarBumpFamily_zeroFace (g : G) (ab : RationalTestInterval) :
    ChartConnection.ZeroFaceCompatible (scalarBumpFamily g ab) := by
  classical
  intro n labels
  funext v
  ext I
  simp only [scalarBumpFamily,evalAtTime,horizontal,Gr.omitAxis_apply,Gr.scalar_apply]
  by_cases hI : I = ∅
  · subst I
    simp only [Finset.notMem_empty,ite_false,ite_true]
    unfold bumpChart
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,Fin.succ_last]
    have he : ∀ i : Fin n, Function.update v (n:ℤ) 0 (i.val:ℤ) = v (i.val:ℤ) := by
      intro i
      exact Function.update_of_ne (show (i.val:ℤ) ≠ n by exact_mod_cast i.isLt.ne) _ _
    simp_rw [he]
    rw [Function.update_self]
    have hs (i : Fin n) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    simp_rw [hs,Fin.snoc_castSucc]
    ring
  · by_cases h : (n:ℤ) ∈ I <;> simp [h,hI]

def scalarBumpTest (g : G) (ab : RationalTestInterval) : TestForm G where
  charts := scalarBumpFamily g ab
  smooth := fun _ labels => Gr.GCD.scalar (bumpChart_smooth labels g ab)
  finiteAxes := by
    classical
    intro n labels v I hi
    have hI : I ≠ ∅ := fun h => hi (by rw [h]; exact Finset.empty_subset _)
    simp [scalarBumpFamily,Gr.scalar_apply,hI]
  finiteDependence := by
    intro n labels v w h
    have hcoord (i : Fin n) : v (i.val:ℤ) = w (i.val:ℤ) := by
      apply h
      rw [chartAxes,Finset.mem_Ico]
      omega
    simp [scalarBumpFamily,bumpChart,hcoord]
  degree := ⟨0,by
    intro n labels v I h
    have hI := Finset.card_pos.mp h
    simp [scalarBumpFamily,Gr.scalar_apply,hI.ne_empty]⟩
  compatible := scalarBumpFamily_compatible g ab (-1) 0
    (by exact_mod_cast ab.property.1.le) (by exact_mod_cast ab.property.2.2.le)
  leftLocal := by
    have ha : (-1:ℝ) < ab.val.1 := by exact_mod_cast ab.property.1
    have hb : (ab.val.1:ℝ) < ab.val.2 := by exact_mod_cast ab.property.2.1
    have hc : (ab.val.2:ℝ) < 0 := by exact_mod_cast ab.property.2.2
    refine ⟨((ab.val.1:ℝ)+1)/2,by linarith,by linarith,
      scalarBumpFamily_compatible g ab _ _ (by linarith) hc.le⟩
  coordinateBound := by
    intro j
    obtain ⟨C,hC,h⟩ := bumpChart_coordinateBound g ab j
    refine ⟨C,hC,fun n labels v hv I l hl => ?_⟩
    by_cases hI : I=∅
    · subst I
      simpa [scalarBumpFamily,Gr.scalar_apply] using h n labels v hv l hl
    · simp only [scalarBumpFamily,Gr.scalar_apply,hI,ite_false,formCoordinateDerivs_const]
      split <;> simp <;> positivity

theorem scalarBumpTest_eval (i : RowIndex G) (g : G) (ab : RationalTestInterval) :
    i.eval (scalarBumpTest g ab).charts =
      if i.monomial = ∅ then pathTest i.path g ab else 0 := by
  classical
  simp [RowIndex.eval,scalarBumpTest,scalarBumpFamily,Gr.scalar_apply,
    ← bumpChart_eq_pathTest i.chart g ab,RowIndex.path]

end Novikov.Sampling
