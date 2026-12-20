module

public import Novikov.ChartFacePullback

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Set
open scoped ContDiff Topology

variable {n : ℕ}

def duplicateIndex (j : Fin n) (i : Fin (n+1)) : Fin n :=
  ⟨if i.val ≤ j.val then i.val else i.val-1,by split_ifs <;> omega⟩

def duplicateCuts (j : Fin n) (v : Fin n→ℝ) : Fin (n+1)→ℝ := v ∘ duplicateIndex j

def duplicateLabels {G : Type*} (j : Fin n) (labels : Fin (n+1)→G) (g : G) : Fin (n+2)→G :=
  j.succ.castSucc.insertNth g labels

def duplicateReidx (j : Fin n) : Gr.Reidx := Gr.Reidx.degen ((j:ℤ)+1)

theorem duplicateIndex_mono (j : Fin n) : Monotone (duplicateIndex j) := by
  intro i k hik
  change (duplicateIndex j i).val ≤ (duplicateIndex j k).val
  simp only [duplicateIndex,Fin.val_mk]
  split_ifs <;> omega

theorem duplicateIndex_reidx (j : Fin n) (i : Fin (n+1)) :
    ((duplicateIndex j i).val:ℤ) = duplicateReidx j i.val := by
  simp only [duplicateIndex,Fin.val_mk,duplicateReidx,Gr.Reidx.degen_apply]
  split_ifs <;> omega

theorem duplicateReidx_axes (j : Fin n) : (chartAxes (n+1)).image (duplicateReidx j) ⊆ chartAxes n := by
  rintro i hi
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
  have h := Finset.mem_Ico.mp hk
  simp only [chartAxes,Finset.mem_Ico]
  unfold duplicateReidx
  rw [Gr.Reidx.degen_apply]
  split_ifs <;> omega

theorem duplicateIndex_succ (j : Fin n) : duplicateIndex j j.succ = j := by
  apply Fin.ext
  simp [duplicateIndex]

theorem duplicateIndex_succAbove (j i : Fin n) : duplicateIndex j (j.succ.succAbove i) = i := by
  apply Fin.ext
  by_cases h : i ≤ j
  · rw [Fin.succAbove_succ_of_le _ _ h]
    simp [duplicateIndex,show i.val ≤ j.val from h]
  · rw [Fin.succAbove_succ_of_lt _ _ (lt_of_not_ge h)]
    simp [duplicateIndex,show ¬ i.val+1 ≤ j.val by omega]

theorem duplicateCuts_insertNth (j : Fin n) (v : Fin n→ℝ) :
    duplicateCuts j v = j.succ.insertNth (v j) v := by
  funext i
  by_cases hi : i=j.succ
  · subst i; simp [duplicateCuts,duplicateIndex_succ]
  · obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [duplicateCuts,duplicateIndex_succAbove]

theorem duplicateCuts_valid (j : Fin n) {v : Fin n→ℝ} (hv : validCutCoordinates v) :
    validCutCoordinates (duplicateCuts j v) :=
  ⟨hv.1.comp (duplicateIndex_mono j),fun _i => hv.2 _⟩

theorem duplicateCuts_filter_count (j : Fin n) (v : Fin n→ℝ) (t : ℝ) :
    (Finset.univ.filter fun i => duplicateCuts j v i ≤ t).card =
      (Finset.univ.filter fun i => v i ≤ t).card + (if v j ≤ t then 1 else 0) := by
  classical
  rw [duplicateCuts_insertNth,Fin.univ_succAbove n j.succ,Finset.cons_eq_insert]
  rw [Finset.filter_insert,Finset.filter_map]
  by_cases h : v j ≤ t
  · simp only [Fin.insertNth_apply_same,h,ite_true]
    rw [Finset.card_insert_of_notMem]
    · simp [Function.comp_def]
    · simp
  · simp [h,Function.comp_def]

theorem cutIndex_dup_le (j : Fin n) {v : Fin n→ℝ} (hv : Monotone v) {t : ℝ} (ht : t < v j) :
    (Chart.cutIndex v t).val ≤ j.val := by
  change (Finset.univ.filter fun i => v i ≤ t).card ≤ j.val
  rw [← Fin.card_Iio j]
  apply Finset.card_le_card
  intro i hi
  have hv' := (Finset.mem_filter.mp hi).2
  simp only [Finset.mem_Iio]
  by_contra! h
  exact (not_le_of_gt ht) ((hv h).trans hv')

theorem cutIndex_dup_ge (j : Fin n) {v : Fin n→ℝ} (hv : Monotone v) {t : ℝ} (ht : v j ≤ t) :
    j.val+1 ≤ (Chart.cutIndex v t).val := by
  change j.val+1 ≤ (Finset.univ.filter fun i => v i ≤ t).card
  rw [← Fin.card_Iic j]
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hv (Finset.mem_Iic.mp hi)).trans ht⟩

theorem cutIndex_duplicate (j : Fin n) {v : Fin n→ℝ} (hv : Monotone v) (t : ℝ) :
    Chart.cutIndex (duplicateCuts j v) t = (j.succ.castSucc).succAbove (Chart.cutIndex v t) := by
  apply Fin.ext
  by_cases h : v j ≤ t
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change j.val+1 ≤ (Chart.cutIndex v t).val; exact cutIndex_dup_ge j hv h)]
    change (Finset.univ.filter fun i => duplicateCuts j v i ≤ t).card =
      (Finset.univ.filter fun i => v i ≤ t).card+1
    simp [duplicateCuts_filter_count,h]
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change (Chart.cutIndex v t).val < j.val+1; have := cutIndex_dup_le j hv (lt_of_not_ge h); omega)]
    change (Finset.univ.filter fun i => duplicateCuts j v i ≤ t).card =
      (Finset.univ.filter fun i => v i ≤ t).card
    simp [duplicateCuts_filter_count,h]

variable {G : Type*}

def duplicatePlot (j : Fin n) (labels : Fin (n+1)→G) (g : G) : ChartPlot G n :=
  ⟨n+1,duplicateLabels j labels g,duplicateCuts j,
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin n=>ℝ) (duplicateIndex j i)⟩

def identityPlot (labels : Fin (n+1)→G) : ChartPlot G n := ⟨n,labels,id,contDiff_id⟩

theorem duplicatePlot_fderiv (j : Fin n) (labels : Fin (n+1)→G) (g : G) (v w : Fin n→ℝ) :
    fderiv ℝ (duplicatePlot j labels g).cutMap v w = duplicateCuts j w := by
  let L : (Fin n→ℝ) →L[ℝ] (Fin (n+1)→ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (duplicateIndex j i)
  exact DFunLike.congr_fun L.hasFDerivAt.fderiv w

theorem identityPlot_fderiv (labels : Fin (n+1)→G) (v w : Fin n→ℝ) :
    fderiv ℝ (identityPlot labels).cutMap v w = w := by
  change fderiv ℝ id v w = w
  rw [fderiv_id]
  rfl

theorem duplicatePlot_same_path (j : Fin n) (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ)
    (hv : (identityPlot labels).validAt v) (hd : (duplicatePlot j labels g).validAt v) (t : UnitTime) :
    ((duplicatePlot j labels g).valueAt v hd).value t = ((identityPlot labels).valueAt v hv).value t := by
  change duplicateLabels j labels g (Chart.cutIndex (duplicateCuts j v) t) = labels (Chart.cutIndex v t)
  have hv' : Monotone v := hv.1
  rw [cutIndex_duplicate j hv']
  simp [duplicateLabels]

theorem regularRegion_open (n : ℕ) : IsOpen {w : Fin n→ℝ | StrictMono w ∧ ∀ i, w i < 0} := by
  have h : {w : Fin n→ℝ | StrictMono w ∧ ∀ i, w i < 0} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i<j), {w | w i < w j}) ∩
      (⋂ i : Fin n, {w | w i < 0}) := by
    ext w
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨fun _ _ hij => h.1 hij,h.2⟩,fun h => ⟨fun i j hij => h.1 i j hij,h.2⟩⟩
  rw [h]
  refine IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply _) continuous_const

theorem evaluateAxes_congr_vectors {k : ℕ} (S : Finset ℤ) (f : Gr ℝ) (v w : Fin k→ℤ→ℝ)
    (h : ∀ j i, i ∈ S → v j i = w j i) : evaluateAxes S f v = evaluateAxes S f w := by
  unfold evaluateAxes
  apply Finset.sum_congr rfl
  intro I hI
  congr 1
  unfold axisMinor
  split_ifs with hi
  · congr 1
    ext i j
    apply h
    exact Finset.mem_powerset.mp hI (I.orderEmbOfFin_mem hi i)
  · rfl

theorem duplicatePlot_coeff_regular (j : Fin n) (f : ChartFamily G) (hf : chartFiniteAxes f)
    {a b : ℝ} (hc : chartCompatibleOn a b f) (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ)
    (hv : StrictMono v) (hn : ∀ i, v i < 0) :
    Gr.push (duplicateReidx j) (f (n+1) (duplicateLabels j labels g) (cutCoordinates (duplicateCuts j v))) =
      f n labels (cutCoordinates v) := by
  let S := {w : Fin n→ℝ | StrictMono w ∧ ∀ i, w i < 0}
  have hcompat := hc n (duplicatePlot j labels g) (identityPlot labels) S (regularRegion_open n)
    (fun w hw => ⟨duplicateCuts_valid j ⟨hw.1.monotone,fun i => (hw.2 i).le⟩,
      ⟨hw.1.monotone,fun i => (hw.2 i).le⟩⟩)
    (fun w hw hp hq t _ _ => duplicatePlot_same_path j labels g w hq hp t) v ⟨hv,hn⟩
  let F := f (n+1) (duplicateLabels j labels g) (cutCoordinates (duplicateCuts j v))
  let H := f n labels (cutCoordinates v)
  have hF : supportedOn (chartAxes (n+1)) F := hf (n+1) _ _ 
  have hH : supportedOn (chartAxes n) H := hf n _ _
  ext I
  by_cases hI : I ⊆ chartAxes n
  · let B : Fin I.card→Fin n→ℝ := fun r i => axisBasis I r i.val
    have he := hcompat I.card B
    simp only [ChartPlot.pullbackValue,duplicatePlot_fderiv,identityPlot_fderiv] at he
    change evaluateDifferentialForm F (fun r => duplicateCuts j (B r)) = evaluateDifferentialForm H B at he
    rw [show evaluateDifferentialForm H B = H I from evaluateDifferentialForm_basis H I hI] at he
    rw [← evaluateAxes_basis (chartAxes n) I hI (Gr.push (duplicateReidx j) F),
      evaluateAxes_push (duplicateReidx j) (chartAxes (n+1)) (chartAxes n) (duplicateReidx_axes j) F hF,
      ← he,evaluateDifferentialForm_eq_axes]
    apply evaluateAxes_congr_vectors
    intro r i hi
    have hi' : 0 ≤ i ∧ i.toNat < n+1 := by have h := Finset.mem_Ico.mp hi; omega
    rw [show i=((i.toNat:ℕ):ℤ) from (Int.toNat_of_nonneg hi'.1).symm,← duplicateIndex_reidx j ⟨i.toNat,hi'.2⟩]
    simp [cutCoordinates,B,duplicateCuts,hi'.2,max_eq_left hi'.1,not_lt_of_ge hi'.1]
  · rw [push_supportedOn (duplicateReidx j) (chartAxes (n+1)) (chartAxes n) (duplicateReidx_axes j) F hF I hI,
      hf n labels _ I hI]


def ambientRegularRegion (n : ℕ) : Set (ℤ→ℝ) :=
  {v | StrictMono (fun i : Fin n => v i.val) ∧ ∀ i : Fin n, v i.val < 0}

theorem ambientRegularRegion_update_eventually {v : ℤ→ℝ} (hv : v ∈ ambientRegularRegion n) (i : ℤ) :
    ∀ᶠ t in 𝓝 (v i), Function.update v i t ∈ ambientRegularRegion n := by
  classical
  have hc : Continuous (fun t : ℝ => (fun j : Fin n => Function.update v i t j.val)) := by
    apply continuous_pi
    intro j
    by_cases h : (j.val:ℤ)=i
    · simp only [h,Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne h]; exact continuous_const
  exact ((regularRegion_open n).preimage hc).mem_nhds (by simpa [ambientRegularRegion,Function.update_eq_self] using hv)

theorem ambientRegularRegion_closed_eq (F H : (ℤ→ℝ)→ℝ) (hF : Gr.CD ∞ F) (hH : Gr.CD ∞ H)
    (heq : ∀ v ∈ ambientRegularRegion n, F v = H v) (w : Fin n→ℝ) (hw : validCutCoordinates w) :
    F (cutCoordinates w) = H (cutCoordinates w) := by
  cases n with
  | zero => exact heq _ ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n =>
    apply ambientLastRegion_closed_eq (n:=n) (w (Fin.last n)-1) F H hF hH
    · intro v hv
      exact heq v ⟨hv.1,hv.2.1⟩
    · exact hw
    · linarith

theorem duplicatePlot_ambient_regular (j : Fin n) (f : ChartFamily G) (hf : chartFiniteAxes f)
    (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f)
    (labels : Fin (n+1)→G) (g : G) (v : ℤ→ℝ) (hv : v ∈ ambientRegularRegion n) :
    Gr.pull (duplicateReidx j) (f (n+1) (duplicateLabels j labels g)) v = f n labels v := by
  let w : Fin n→ℝ := fun i => v i.val
  have hs : f (n+1) (duplicateLabels j labels g) (v ∘ duplicateReidx j) =
      f (n+1) (duplicateLabels j labels g) (cutCoordinates (duplicateCuts j w)) := by
    apply hd
    intro i hi
    have h : 0 ≤ i ∧ i.toNat < n+1 := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [cutCoordinates,dite_eq_left h,duplicateCuts,Function.comp_apply,w]
    rw [duplicateIndex_reidx j,Int.toNat_of_nonneg h.1]
  have ht : f n labels (cutCoordinates w) = f n labels v := by
    apply hd
    intro i hi
    have h : 0 ≤ i ∧ i.toNat < n := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [cutCoordinates,dite_eq_left h,w,Int.toNat_of_nonneg h.1]
  rw [Gr.pull,hs,← ht]
  exact duplicatePlot_coeff_regular j f hf hc labels g w hv.1 hv.2

theorem duplicatePlot_coeff (j : Fin n) (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f)
    (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) :
    Gr.push (duplicateReidx j) (f (n+1) (duplicateLabels j labels g) (cutCoordinates (duplicateCuts j v))) =
      f n labels (cutCoordinates v) := by
  have h : Gr.pull (duplicateReidx j) (f (n+1) (duplicateLabels j labels g)) (cutCoordinates v) =
      f n labels (cutCoordinates v) := by
    ext I
    refine ambientRegularRegion_closed_eq (fun w => Gr.pull (duplicateReidx j) (f (n+1) (duplicateLabels j labels g)) w I)
      (fun w => f n labels w I) ?_ ?_ ?_ v hv
    · exact ((hs (n+1) (duplicateLabels j labels g)).pull (duplicateReidx j)) I
    · exact hs n labels I
    · intro v hv
      exact congrArg (fun F : Gr ℝ => F I) (duplicatePlot_ambient_regular j f hf hd hc labels g v hv)
  have he : f (n+1) (duplicateLabels j labels g) (cutCoordinates v ∘ duplicateReidx j) =
      f (n+1) (duplicateLabels j labels g) (cutCoordinates (duplicateCuts j v)) := by
    apply hd
    intro i hi
    have hi' : 0 ≤ i ∧ i.toNat < n+1 := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [Function.comp_apply,cutCoordinates,dite_eq_left hi',duplicateCuts]
    have he := duplicateIndex_reidx j ⟨i.toNat,hi'.2⟩
    rw [Int.toNat_of_nonneg hi'.1] at he
    rw [← he]
    have hj : 0 ≤ ((duplicateIndex j ⟨i.toNat,hi'.2⟩).val:ℤ) ∧
        (((duplicateIndex j ⟨i.toNat,hi'.2⟩).val:ℤ).toNat < n) := by simp
    simp [hj,Int.toNat_natCast]
  rw [Gr.pull,he] at h
  exact h

theorem duplicatePlot_d_ambient_regular (j : Fin n) (f : ChartFamily G) (hs : chartSmooth f)
    (hf : chartFiniteAxes f) (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f)
    (labels : Fin (n+1)→G) (g : G) (v : ℤ→ℝ) (hv : v ∈ ambientRegularRegion n) :
    Gr.pull (duplicateReidx j) (Gr.d (f (n+1) (duplicateLabels j labels g))) v = Gr.d (f n labels) v := by
  rw [← Gr.d_pull ((hs (n+1) (duplicateLabels j labels g)).of_le (by simp))]
  ext I
  simp only [Gr.d_apply]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  unfold Gr.pd
  have he : (fun t => Gr.pull (duplicateReidx j) (f (n+1) (duplicateLabels j labels g))
      (Function.update v i t) (I.erase i)) =ᶠ[𝓝 (v i)]
        (fun t => f n labels (Function.update v i t) (I.erase i)) := by
    filter_upwards [ambientRegularRegion_update_eventually hv i] with t ht
    exact congrArg (fun F : Gr ℝ => F (I.erase i))
      (duplicatePlot_ambient_regular j f hf hd hc labels g _ ht)
  exact he.deriv_eq

theorem duplicatePlot_d_coeff (j : Fin n) (f : ChartFamily G) (hs : chartSmooth f) (hf : chartFiniteAxes f)
    (hd : chartFiniteDependence f) {a b : ℝ} (hc : chartCompatibleOn a b f)
    (labels : Fin (n+1)→G) (g : G) (v : Fin n→ℝ) (hv : validCutCoordinates v) :
    Gr.push (duplicateReidx j) (Gr.d (f (n+1) (duplicateLabels j labels g)) (cutCoordinates (duplicateCuts j v))) =
      Gr.d (f n labels) (cutCoordinates v) := by
  have h : Gr.pull (duplicateReidx j) (Gr.d (f (n+1) (duplicateLabels j labels g))) (cutCoordinates v) =
      Gr.d (f n labels) (cutCoordinates v) := by
    ext I
    refine ambientRegularRegion_closed_eq
      (fun w => Gr.pull (duplicateReidx j) (Gr.d (f (n+1) (duplicateLabels j labels g))) w I)
      (fun w => Gr.d (f n labels) w I) ?_ ?_ ?_ v hv
    · exact (((hs (n+1) (duplicateLabels j labels g)).d (by simp)).pull (duplicateReidx j)) I
    · exact ((hs n labels).d (by simp)) I
    · intro v hv
      exact congrArg (fun F : Gr ℝ => F I) (duplicatePlot_d_ambient_regular j f hs hf hd hc labels g v hv)
  have he : Gr.d (f (n+1) (duplicateLabels j labels g)) (cutCoordinates v ∘ duplicateReidx j) =
      Gr.d (f (n+1) (duplicateLabels j labels g)) (cutCoordinates (duplicateCuts j v)) := by
    apply chartFiniteDependence_d hd
    intro i hi
    have hi' : 0 ≤ i ∧ i.toNat < n+1 := by have hp := Finset.mem_Ico.mp hi; omega
    simp only [Function.comp_apply,cutCoordinates,dite_eq_left hi',duplicateCuts]
    have he := duplicateIndex_reidx j ⟨i.toNat,hi'.2⟩
    rw [Int.toNat_of_nonneg hi'.1] at he
    rw [← he]
    have hj : 0 ≤ ((duplicateIndex j ⟨i.toNat,hi'.2⟩).val:ℤ) ∧
        (((duplicateIndex j ⟨i.toNat,hi'.2⟩).val:ℤ).toNat < n) := by simp
    simp [hj,Int.toNat_natCast]
  rw [Gr.pull,he] at h
  exact h

end Novikov.PathCalculus
