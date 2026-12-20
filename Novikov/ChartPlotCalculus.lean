module

public import Novikov.RowDifferential
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function Filter
open scoped ContDiff Topology BigOperators Classical

variable {G : Type*} [Group G]

def chartMinorForm {n k : ℕ} (I : Finset ℤ) (hI : I.card = k) :
    (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun v i => cutCoordinates v (I.orderEmbOfFin hI i)
      map_add' := by
        intro v w
        funext i
        by_cases h : 0 ≤ I.orderEmbOfFin hI i ∧ (I.orderEmbOfFin hI i).toNat < n <;>
          simp [cutCoordinates,h]
      map_smul' := by
        intro a v
        funext i
        by_cases h : 0 ≤ I.orderEmbOfFin hI i ∧ (I.orderEmbOfFin hI i).toNat < n <;>
          simp [cutCoordinates,h] }
  refine { Matrix.detRowAlternating.compLinearMap L with cont := ?_ }
  change Continuous (fun v : Fin k → Fin n → ℝ =>
    Matrix.det (fun i j => cutCoordinates (v i) (I.orderEmbOfFin hI j)))
  apply Continuous.matrix_det
  apply continuous_pi fun i => continuous_pi fun j => ?_
  simp only [cutCoordinates]
  split
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const

theorem chartMinorForm_apply {n k : ℕ} (I : Finset ℤ) (hI : I.card = k) (v : Fin k → Fin n → ℝ) :
    chartMinorForm I hI v = Matrix.det (fun i j => cutCoordinates (v j) (I.orderEmbOfFin hI i)) := by
  exact (Matrix.det_transpose (Matrix.of fun i j => cutCoordinates (v i) (I.orderEmbOfFin hI j))).symm

def chartAlternatingForm {n : ℕ} (k : ℕ) (f : Gr ℝ) : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  ∑ I ∈ (chartAxes n).powerset, if h : I.card = k then f I • chartMinorForm I h else 0

theorem chartAlternatingForm_apply {n k : ℕ} (f : Gr ℝ) (v : Fin k → Fin n → ℝ) :
    chartAlternatingForm k f v = evaluateDifferentialForm f v := by
  simp only [chartAlternatingForm,evaluateDifferentialForm,ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro I hi
  split <;> simp [chartMinorForm_apply]

theorem chartAlternatingForm_smooth {n k : ℕ} {F : LocalForm} (hF : Gr.GCD ∞ F) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ => chartAlternatingForm (n:=n) k (F (cutCoordinates z))) := by
  unfold chartAlternatingForm
  apply ContDiff.sum
  intro I _
  split
  · exact (CD_cutCoordinates (hF I)).smul contDiff_const
  · exact contDiff_const

theorem fderiv_cutCoordinates_axis {n : ℕ} {f : (ℤ→ℝ)→ℝ} (hf : Gr.CD ∞ f)
    (v : Fin n→ℝ) (i : Fin n) :
    fderiv ℝ (fun w : Fin n→ℝ => f (cutCoordinates w)) v (Pi.single i 1) =
      Gr.pd (i.val:ℤ) f (cutCoordinates v) := by
  have hd := (CD_cutCoordinates hf).differentiable (by simp) v
  have h : HasFDerivAt (fun w : Fin n→ℝ => f (cutCoordinates w))
      (fderiv ℝ (fun w : Fin n→ℝ => f (cutCoordinates w)) v) (update v i (v i)) := by
    rw [update_eq_self]
    exact hd.hasFDerivAt
  have H := h.comp_hasDerivAt (v i) (_root_.hasDerivAt_update v i (v i))
  rw [← H.deriv,Gr.pd,cutCoordinates_axis]
  simp only [cutCoordinates_update,Function.comp_def]

private theorem sorted_axis_ext {n k : ℕ} {F H : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ (I : Finset (Fin n)) (hI : I.card = k),
      F (fun i => Pi.single (I.orderEmbOfFin hI i) 1) = H (fun i => Pi.single (I.orderEmbOfFin hI i) 1)) :
    F = H := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ (Fin n)).ext_alternating
  intro v hv
  let I := Finset.univ.image v
  have hI : I.card = k := by simp [I,Finset.card_image_of_injective _ hv]
  let e : Fin k ≃ I := Equiv.ofBijective (fun i => ⟨v i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun _ _ h => hv (congrArg Subtype.val h),fun x => by
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin k) := e.trans (I.orderIsoOfFin hI).symm.toEquiv
  have hσ (i : Fin k) : I.orderEmbOfFin hI (σ i) = v i := by
    change ((I.orderIsoOfFin hI) ((I.orderIsoOfFin hI).symm (e i))).val = v i
    rw [OrderIso.apply_symm_apply]
    rfl
  have he : (fun i => Pi.basisFun ℝ (Fin n) (v i)) =
      (fun i => Pi.single (I.orderEmbOfFin hI i) (1:ℝ)) ∘ σ := by
    funext i
    simp [Function.comp_apply,hσ]
  rw [he,AlternatingMap.map_perm,AlternatingMap.map_perm]
  exact congrArg (Equiv.Perm.sign σ • ·) (h I hI)

private theorem axisVectors_eq_single {n : ℕ} (I : Finset (Fin n)) (i : Fin I.card) :
    axisVectors I i = Pi.single (I.orderEmbOfFin rfl i) 1 := by
  ext j
  simp [axisVectors,Pi.single_apply]

private theorem sortedAxis_erase {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k+1)
    (i : Fin (k+1)) :
    (fun j => I.orderEmbOfFin hI (i.succAbove j)) =
      (I.erase (I.orderEmbOfFin hI i)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (I.orderEmbOfFin_mem hI i),hI]; omega) := by
  apply Finset.orderEmbOfFin_unique
  · intro j
    exact Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i j ((I.orderEmbOfFin hI).injective h),
      I.orderEmbOfFin_mem hI _⟩
  · exact (I.orderEmbOfFin hI).strictMono.comp (Fin.strictMono_succAbove i)

private theorem sortedAxis_rank {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k)
    (i : Fin k) :
    ((axesMonomial I).filter (· < ((I.orderEmbOfFin hI i).val:ℤ))).card = i.val := by
  let f : Fin k ↪ ℤ := (I.orderEmbOfFin hI).toEmbedding.trans (axisIndex n)
  have hf (j : Fin k) : f j = ((I.orderEmbOfFin hI j).val:ℤ) := rfl
  have H : ((axesMonomial I).filter (· < ((I.orderEmbOfFin hI i).val:ℤ))) = (Finset.Iio i).map f := by
    ext x
    simp only [axesMonomial,Finset.mem_filter,Finset.mem_map,Finset.mem_Iio,hf]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hji⟩
      obtain ⟨j',hjj⟩ := (I.orderIsoOfFin hI).surjective ⟨j,hj⟩
      have he : I.orderEmbOfFin hI j' = j := congrArg Subtype.val hjj
      refine ⟨j',?_,by rw [he]; rfl⟩
      apply (I.orderEmbOfFin hI).strictMono.lt_iff_lt.mp
      rw [he]
      change (j.val:ℤ) < ((I.orderEmbOfFin hI i).val:ℤ) at hji
      exact_mod_cast hji
    · rintro ⟨j,hj,rfl⟩
      refine ⟨⟨I.orderEmbOfFin hI j,I.orderEmbOfFin_mem hI j,rfl⟩,?_⟩
      exact_mod_cast (I.orderEmbOfFin hI).strictMono hj
  rw [H,Finset.card_map,Fin.card_Iio]

private theorem chartAlternatingForm_axis {n k : ℕ} (f : Gr ℝ) (I : Finset (Fin n)) (hI : I.card = k) :
    chartAlternatingForm k f (fun i => Pi.single (I.orderEmbOfFin hI i) 1) = f (axesMonomial I) := by
  subst k
  rw [chartAlternatingForm_apply,← evaluate_axisVectors_id I f]
  congr 1
  exact funext fun i => (axisVectors_eq_single I i).symm

private theorem chartAlternatingForm_axis_remove {n k : ℕ} (f : Gr ℝ) (I : Finset (Fin n))
    (hI : I.card = k+1) (i : Fin (k+1)) :
    chartAlternatingForm (n:=n) k f (i.removeNth (α:=fun _ => Fin n→ℝ)
      (fun j => Pi.single (I.orderEmbOfFin hI j) 1)) =
      f ((axesMonomial I).erase ((I.orderEmbOfFin hI i).val:ℤ)) := by
  change chartAlternatingForm k f (fun j => Pi.single (I.orderEmbOfFin hI (i.succAbove j)) 1) = _
  simp_rw [congrFun (sortedAxis_erase I hI i)]
  rw [chartAlternatingForm_axis,axesMonomial,Finset.map_erase]
  rfl

private theorem sum_monomial_indices {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) (f : ℤ→ℝ) :
    ∑ i ∈ axesMonomial I, f i = ∑ j : Fin k, f ((I.orderEmbOfFin hI j).val:ℤ) := by
  rw [axesMonomial,Finset.sum_map]
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ I hI]
  exact Finset.sum_image fun _ _ _ _ h => (I.orderEmbOfFin hI).injective h

theorem chartAlternatingForm_extDeriv {n k : ℕ} {F : LocalForm} (hF : Gr.GCD ∞ F) (v : Fin n→ℝ) :
    extDeriv (fun z : Fin n→ℝ => chartAlternatingForm (n:=n) k (F (cutCoordinates z))) v =
      chartAlternatingForm (n:=n) (k+1) (Gr.d F (cutCoordinates v)) := by
  apply sorted_axis_ext
  intro I hI
  rw [extDeriv_apply ((chartAlternatingForm_smooth (n:=n) (k:=k) hF).differentiable (by simp) v),
    chartAlternatingForm_axis,Gr.d_apply,sum_monomial_indices I hI]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [chartAlternatingForm_axis_remove]
  rw [fderiv_cutCoordinates_axis (hF _),sortedAxis_rank I hI i]

def ChartPlot.pullbackForm {r : ℕ} (p : ChartPlot G r) (f : ChartFamily G) (k : ℕ)
    (z : Fin r→ℝ) : (Fin r→ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (chartAlternatingForm k (f p.cuts p.labels (cutCoordinates (p.cutMap z)))).compContinuousLinearMap
    (fderiv ℝ p.cutMap z)

omit [Group G] in
theorem ChartPlot.pullbackForm_apply {r k : ℕ} (p : ChartPlot G r) (f : ChartFamily G)
    (z : Fin r→ℝ) (v : Fin k→Fin r→ℝ) :
    p.pullbackForm f k z v = p.pullbackValue f z v :=
  chartAlternatingForm_apply _ _

omit [Group G] in
theorem ChartPlot.pullbackForm_extDeriv {r k : ℕ} (p : ChartPlot G r) {f : ChartFamily G}
    (hf : chartSmooth f) (z : Fin r→ℝ) :
    extDeriv (p.pullbackForm f k) z =
      p.pullbackForm (fun n labels => Gr.d (f n labels)) (k+1) z := by
  let F (w : Fin p.cuts→ℝ) := chartAlternatingForm (n:=p.cuts) k (f p.cuts p.labels (cutCoordinates w))
  have hF : DifferentiableAt ℝ F (p.cutMap z) :=
    (chartAlternatingForm_smooth (hf p.cuts p.labels)).differentiable (by simp) (p.cutMap z)
  have h := extDeriv_pullback (f:=p.cutMap) hF p.smooth.contDiffAt (by simp)
  rw [show p.pullbackForm f k = fun w => (F (p.cutMap w)).compContinuousLinearMap
    (fderiv ℝ p.cutMap w) by rfl,h]
  rw [show extDeriv F (p.cutMap z) =
    chartAlternatingForm (n:=p.cuts) (k+1) (Gr.d (f p.cuts p.labels) (cutCoordinates (p.cutMap z)))
    from chartAlternatingForm_extDeriv (hf p.cuts p.labels) (p.cutMap z)]
  rfl

omit [Group G] in
theorem chartCompatibleOn_exteriorDerivative {a b : ℝ} {f : ChartFamily G}
    (hf : chartCompatibleOn a b f) (hs : chartSmooth f) :
    chartCompatibleOn a b (fun n labels => Gr.d (f n labels)) := by
  intro r p q U hU hv he z hz k vectors
  cases k with
  | zero =>
    simp [ChartPlot.pullbackValue,evaluateDifferentialForm,Gr.d_apply]
  | succ k =>
    have h : p.pullbackForm f k =ᶠ[𝓝 z] q.pullbackForm f k := by
      filter_upwards [hU.mem_nhds hz] with w hw
      ext v
      simpa only [ChartPlot.pullbackForm_apply] using hf r p q U hU hv he w hw k v
    have H := h.extDeriv_eq
    rw [p.pullbackForm_extDeriv hs,q.pullbackForm_extDeriv hs] at H
    simpa only [ChartPlot.pullbackForm_apply] using
      congrArg (fun F : (Fin r→ℝ) [⋀^Fin (k+1)]→L[ℝ] ℝ => F vectors) H

def chartLinearForm (n : ℕ) (c : ℤ→ℝ) : (Fin n→ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, c (i.val:ℤ) • ContinuousLinearMap.proj i

theorem chartLinearForm_axis {n : ℕ} (c : ℤ→ℝ) (i : Fin n) :
    chartLinearForm n c (Pi.single i 1) = c (i.val:ℤ) := by
  simp [chartLinearForm,Pi.single_apply,eq_comm]

theorem chartAlternatingForm_oneForm {n : ℕ} (c : ℤ→ℝ) :
    chartAlternatingForm (n:=n) 1 (Gr.oneForm c) =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin n→ℝ) ℝ (0:Fin 1) (chartLinearForm n c) := by
  apply sorted_axis_ext
  intro I hI
  rw [chartAlternatingForm_axis]
  have h : axesMonomial I = {((I.orderEmbOfFin hI 0).val:ℤ)} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp (show x ∈ I.map (axisIndex n) from hx)
      obtain ⟨j,hj⟩ := (I.orderIsoOfFin hI).surjective ⟨i,hi⟩
      have he : j=0 := Subsingleton.elim _ _
      rw [he] at hj
      exact Finset.mem_singleton.mpr (congrArg (fun i : I => (i.val.val:ℤ)) hj).symm
    · simp [axesMonomial,hI]
  rw [h,Gr.oneForm_singleton]
  exact (chartLinearForm_axis c _).symm

theorem chartAlternatingForm_oneForm_mul {n k : ℕ} (c : ℤ→ℝ) (f : Gr ℝ) :
    chartAlternatingForm (n:=n) (k+1) (Gr.oneForm c * f) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((chartLinearForm n c).smulRight (chartAlternatingForm k f)) := by
  apply sorted_axis_ext
  intro I hI
  rw [chartAlternatingForm_axis,Gr.oneForm_mul_apply,sum_monomial_indices I hI,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sortedAxis_rank I hI i,ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
    chartLinearForm_axis,chartAlternatingForm_axis_remove]
  simp only [zsmul_eq_mul,smul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem evaluateDifferentialForm_add {n k : ℕ} (f h : Gr ℝ) (v : Fin k→Fin n →ℝ) :
    evaluateDifferentialForm (f+h) v = evaluateDifferentialForm f v + evaluateDifferentialForm h v := by
  rw [← chartAlternatingForm_apply,← chartAlternatingForm_apply,← chartAlternatingForm_apply]
  simp only [chartAlternatingForm,ContinuousAlternatingMap.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  split <;> simp [add_smul]

theorem evaluateDifferentialForm_oneForm_mul {n k : ℕ} (c : ℤ→ℝ) (f : Gr ℝ)
    (v : Fin (k+1)→Fin n→ℝ) :
    evaluateDifferentialForm (Gr.oneForm c * f) v =
      ∑ i : Fin (k+1), (-1:ℝ)^i.val *
        (evaluateDifferentialForm (Gr.oneForm c) (fun _ : Fin 1 => v i) *
          evaluateDifferentialForm f (i.removeNth v)) := by
  rw [← chartAlternatingForm_apply,chartAlternatingForm_oneForm_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← chartAlternatingForm_apply (Gr.oneForm c),chartAlternatingForm_oneForm,
    ← chartAlternatingForm_apply]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,zsmul_eq_mul,smul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]

omit [Group G] in
theorem chartCompatibleOn_add {a b : ℝ} {f g : ChartFamily G}
    (hf : chartCompatibleOn a b f) (hg : chartCompatibleOn a b g) :
    chartCompatibleOn a b (f+g) := by
  intro r p q U hU hv he z hz k vectors
  unfold ChartPlot.pullbackValue
  simp only [Pi.add_apply,evaluateDifferentialForm_add]
  exact congrArg₂ (·+·) (hf r p q U hU hv he z hz k vectors) (hg r p q U hU hv he z hz k vectors)

omit [Group G] in
theorem chartCompatibleOn_mul_oneForm {a b : ℝ} {f : ChartFamily G}
    {c : ∀ n, (Fin (n+1)→G)→(ℤ→ℝ)→ℤ→ℝ}
    (hc : chartCompatibleOn a b (fun n labels v => Gr.oneForm (c n labels v)))
    (hf : chartCompatibleOn a b f) :
    chartCompatibleOn a b (fun n labels v => Gr.oneForm (c n labels v) * f n labels v) := by
  intro r p q U hU hv he z hz k vectors
  cases k with
  | zero => simp [ChartPlot.pullbackValue,evaluateDifferentialForm,Gr.oneForm_mul_apply]
  | succ k =>
    unfold ChartPlot.pullbackValue
    rw [evaluateDifferentialForm_oneForm_mul,evaluateDifferentialForm_oneForm_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact congrArg₂ (·*·) (hc r p q U hU hv he z hz 1 (fun _ => vectors i))
      (hf r p q U hU hv he z hz k (i.removeNth vectors))

omit [Group G] in
theorem chartCompatibleOn_weaken_window {f : ChartFamily G} {a b a' b' : ℝ}
    (hf : chartCompatibleOn a b f) (ha : a' ≤ a) (hb : b ≤ b') :
    chartCompatibleOn a' b' f := by
  intro r p q U hU hv he z hz k vectors
  exact hf r p q U hU hv (fun w hw hp hq x hx hy => he w hw hp hq x (ha.trans hx) (hy.trans_le hb)) z hz k vectors

theorem chartCompatibleOn_covariant {a b : ℝ} {f : ChartFamily G} (C : ChartConnection G)
    (hc : chartCompatibleOn a b C.form) (hf : chartCompatibleOn a b f) (hs : chartSmooth f) :
    chartCompatibleOn a b (C.D f) :=
  chartCompatibleOn_add (chartCompatibleOn_exteriorDerivative hf hs) (chartCompatibleOn_mul_oneForm hc hf)

theorem chartAlternatingForm_ins {n k : ℕ} (j : Fin n) (f : Gr ℝ) :
    chartAlternatingForm (n:=n) k (Gr.ins (j.val:ℤ) f) =
      (chartAlternatingForm (k+1) f).curryLeft (Pi.single j 1) := by
  apply sorted_axis_ext
  intro I hI
  rw [chartAlternatingForm_axis,Gr.ins_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
  have hJ : (j.val:ℤ) ∈ axesMonomial I ↔ j ∈ I := by
    change axisIndex n j ∈ I.map (axisIndex n) ↔ j ∈ I
    simp
  by_cases hj : j ∈ I
  · rw [ite_eq_left (hJ.mpr hj)]
    obtain ⟨i,hi⟩ := (I.orderIsoOfFin hI).surjective ⟨j,hj⟩
    have he : I.orderEmbOfFin hI i = j := congrArg Subtype.val hi
    symm
    apply (chartAlternatingForm (k+1) f).map_eq_zero_of_eq _ (i:=0) (j:=i.succ)
    · simp [he]
    · exact (Fin.succ_ne_zero i).symm
  · rw [ite_eq_right (fun hm => hj (hJ.mp hm))]
    let J := insert j I
    have hc : J.card = k+1 := (Finset.card_insert_of_notMem hj).trans (congrArg (·+1) hI)
    obtain ⟨i,hi⟩ := (J.orderIsoOfFin hc).surjective ⟨j,Finset.mem_insert_self _ _⟩
    have he : J.orderEmbOfFin hc i = j := congrArg Subtype.val hi
    let v : Fin (k+1)→Fin n→ℝ := fun l => Pi.single (J.orderEmbOfFin hc l) 1
    have hdel : J.erase (J.orderEmbOfFin hc i) = I := by
      rw [he,Finset.erase_insert hj]
    have hr : (fun l => J.orderEmbOfFin hc (i.succAbove l)) = I.orderEmbOfFin hI := by
      apply Finset.orderEmbOfFin_unique
      · intro l
        rw [← hdel]
        exact Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne i l ((J.orderEmbOfFin hc).injective h),
          J.orderEmbOfFin_mem hc _⟩
      · exact (J.orderEmbOfFin hc).strictMono.comp (Fin.strictMono_succAbove i)
    have htail : i.removeNth v = fun l => Pi.single (I.orderEmbOfFin hI l) 1 := by
      funext l
      simp only [Fin.removeNth_apply,v]
      rw [congrFun hr l]
    change _ = chartAlternatingForm (k+1) f (Fin.cons (Pi.single j 1) _)
    have hperm := (chartAlternatingForm (k+1) f).toAlternatingMap.map_perm v i.cycleRange.symm
    rw [ContinuousAlternatingMap.coe_toAlternatingMap] at hperm
    rw [← htail,show Pi.single j (1:ℝ)=v i by simp [v,he],
      Fin.cons_removeNth_eq_comp_cycleRange_symm,hperm,
      Equiv.Perm.sign_symm,Fin.sign_cycleRange,chartAlternatingForm_axis]
    have hmap : axesMonomial J = insert (j.val:ℤ) (axesMonomial I) := by
      simp only [axesMonomial,J,Finset.map_insert]
      rfl
    have hsign : ((insert (j.val:ℤ) (axesMonomial I)).filter (· < (j.val:ℤ))).card = i.val := by
      simpa only [hmap,he] using sortedAxis_rank J hc i
    rw [hmap,hsign]
    simp [Units.smul_def,zsmul_eq_mul]

theorem chartAlternatingForm_sum {n k : ℕ} {ι : Type*} (s : Finset ι) (f : ι→Gr ℝ) :
    chartAlternatingForm (n:=n) k (∑ i ∈ s, f i) = ∑ i ∈ s, chartAlternatingForm k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chartAlternatingForm]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [← ih]
    ext v
    simp [chartAlternatingForm_apply,evaluateDifferentialForm_add]

theorem chartAlternatingForm_smul {n k : ℕ} (a : ℝ) (f : Gr ℝ) :
    chartAlternatingForm (n:=n) k (a • f) = a • chartAlternatingForm k f := by
  simp only [chartAlternatingForm,Gr.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  split <;> simp [mul_smul]

theorem chartAlternatingForm_interior {n k : ℕ} (f : Gr ℝ) :
    chartAlternatingForm (n:=n) k (Gr.interior (chartAxes n) f) =
      (chartAlternatingForm (k+1) f).curryLeft (fun _ => 1) := by
  rw [Gr.interior_apply,chartAlternatingForm_sum,axes_range,
    Finset.sum_image (fun _ _ _ _ h => Fin.ext (by exact_mod_cast h))]
  simp_rw [chartAlternatingForm_ins]
  rw [← map_sum]
  congr 1
  funext j
  simp [Pi.single_apply]

def appendZeroLinear (n : ℕ) : (Fin n→ℝ) →L[ℝ] (Fin (n+1)→ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases 0 fun i => ContinuousLinearMap.proj i)

theorem appendZeroLinear_apply {n : ℕ} (w : Fin n→ℝ) :
    appendZeroLinear n w = Fin.snoc w 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [appendZeroLinear]
  · simp [appendZeroLinear]

theorem chartAlternatingForm_horizontal {n k : ℕ} (f : Gr ℝ) :
    chartAlternatingForm (n:=n) k f =
      (chartAlternatingForm (n:=n+1) k f).compContinuousLinearMap (appendZeroLinear n) := by
  apply sorted_axis_ext
  intro I hI
  let J := I.map Fin.castSuccEmb
  have hJ : J.card=k := (Finset.card_map _).trans hI
  have hJmap : axesMonomial J = axesMonomial I := by
    simp [axesMonomial,J,Finset.map_map]
    rfl
  have he : (fun i => (I.orderEmbOfFin hI i).castSucc) = J.orderEmbOfFin hJ := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      exact Finset.mem_map.mpr ⟨_,I.orderEmbOfFin_mem _ _,rfl⟩
    · exact Fin.strictMono_castSucc.comp (I.orderEmbOfFin hI).strictMono
  rw [chartAlternatingForm_axis,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have H (i : Fin k) : appendZeroLinear n (Pi.single (I.orderEmbOfFin hI i) 1) =
      Pi.single (J.orderEmbOfFin hJ i) 1 := by
    rw [appendZeroLinear_apply,← congrFun he i]
    funext j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · simp
    · simp [Pi.single_apply]
  change _ = chartAlternatingForm (n:=n+1) k f
    (fun i => appendZeroLinear n (Pi.single (I.orderEmbOfFin hI i) 1))
  rw [funext H]
  rw [chartAlternatingForm_axis,hJmap]

theorem chartAlternatingForm_omit_new_axis {n k : ℕ} (f : Gr ℝ) :
    chartAlternatingForm (n:=n) k (Gr.omitAxis (n:ℤ) f) = chartAlternatingForm k f := by
  apply sorted_axis_ext
  intro I hI
  rw [chartAlternatingForm_axis,chartAlternatingForm_axis,Gr.omitAxis_apply,ite_eq_right]
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp (show (n:ℤ) ∈ I.map (axisIndex n) from h)
  change (j.val:ℤ) = (n:ℤ) at hj
  omega

end Novikov.PathCalculus
