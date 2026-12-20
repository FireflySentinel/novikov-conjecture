module

public import Novikov.TimeIntegration

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus Set Filter MeasureTheory
open scoped Topology BigOperators Interval

def eraseInterval : OperatorWord → ℕ → OperatorWord
  | [], _ => []
  | q::w, i => if q.kind.intervalCount = 1 then
      match i with
      | 0 => w
      | j+1 => q::eraseInterval w j
    else q::eraseInterval w i

theorem eraseInterval_count (w : OperatorWord) (i : ℕ) (hi : i < wordIntervals w) :
    wordIntervals (eraseInterval w i)+1 = wordIntervals w := by
  induction w generalizing i with
  | nil => simp [wordIntervals] at hi
  | cons q w ih =>
    by_cases h : q.kind.intervalCount=1
    · cases i with
      | zero => simp [eraseInterval,wordIntervals,h]; omega
      | succ i =>
        have hi' : i < wordIntervals w := by
          change i+1 < q.kind.intervalCount + wordIntervals w at hi
          omega
        have h' := ih i hi'
        simp [eraseInterval,wordIntervals,h] at *; omega
    · have hz : q.kind.intervalCount=0 := by rcases q with ⟨k,s⟩; cases k <;> simp [OperatorKind.intervalCount] at *
      have hi' : i < wordIntervals w := by simpa [wordIntervals,hz] using hi
      have h' := ih i hi'
      simp [eraseInterval,wordIntervals,hz] at *; omega

theorem eraseInterval_bounds (w : OperatorWord) (i : ℕ) (hi : i < wordIntervals w) :
    wordWeight (eraseInterval w i) ≤ wordWeight w ∧ wordExceptions (eraseInterval w i) ≤ wordExceptions w := by
  induction w generalizing i with
  | nil => simp [wordIntervals] at hi
  | cons q w ih =>
    by_cases h : q.kind.intervalCount=1
    · cases i with
      | zero => simp [eraseInterval,wordWeight,wordExceptions,h]
      | succ i =>
        have hi' : i < wordIntervals w := by
          change i+1 < q.kind.intervalCount + wordIntervals w at hi
          omega
        have h' := ih i hi'
        simp [eraseInterval,wordWeight,wordExceptions,h] at *; omega
    · have hz : q.kind.intervalCount=0 := by rcases q with ⟨k,s⟩; cases k <;> simp [OperatorKind.intervalCount] at *
      have hi' : i < wordIntervals w := by simpa [wordIntervals,hz] using hi
      have h' := ih i hi'
      simp [eraseInterval,wordWeight,wordExceptions,hz] at *; omega

def faceWord {n : ℕ} (q : IntegratedWord (n+1)) (i : Fin (n+1)) : IntegratedWord n where
  word := eraseInterval q.word i.val
  length_eq := by
    have h := eraseInterval_count q.word i.val (by rw [q.length_eq]; exact i.isLt)
    rw [q.length_eq] at h
    omega
  multiplier := fun v => q.multiplier (i.insertNth 0 v)

theorem faceWord_bound {n c : ℕ} (q : IntegratedWord (n+1)) (i : Fin (n+1)) (h : SyntaxBound c q.word) :
    SyntaxBound (c+1) (faceWord q i).word := by
  obtain ⟨hW,hE⟩ := eraseInterval_bounds q.word i.val (by rw [q.length_eq]; exact i.isLt)
  obtain ⟨hce,hcw⟩ := h
  have hI := eraseInterval_count q.word i.val (by rw [q.length_eq]; exact i.isLt)
  exact ⟨by dsimp [faceWord]; omega,by dsimp [faceWord]; omega⟩

theorem faceMap_smooth {n : ℕ} (i : Fin (n+1)) : ContDiff ℝ (⊤:ℕ∞) (fun v : Times n => (i.insertNth (0:ℝ) v : Times (n+1))) := by
  apply contDiff_pi.mpr
  intro j
  refine i.succAboveCases ?_ (fun j => ?_) j
  · simpa using (contDiff_const : ContDiff ℝ (⊤:ℕ∞) (fun _ : Times n => (0:ℝ)))
  · simpa using (contDiff_apply ℝ (fun _ : Fin n => ℝ) j)

theorem faceMap_orthant {n : ℕ} (i : Fin (n+1)) (v : Times n) (hv : v ∈ orthant n) : i.insertNth (0:ℝ) v ∈ orthant (n+1) := by
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp
  · simpa using hv k

theorem coordDerivs_face {n : ℕ} (i : Fin (n+1)) (f : Times (n+1)→ℝ) (l : List (Fin n)) (v : Times n) :
    coordDerivs l (fun v => f (i.insertNth 0 v)) v = coordDerivs (l.map i.succAbove) f (i.insertNth 0 v) := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    simp only [coordDerivs,coordDeriv,List.map_cons]
    simp_rw [ih,Fin.insertNth_update,Fin.insertNth_apply_succAbove]

def boundaryRaw (s : RawSeries) (L : (n : ℕ) → IntegratedWord (n+1) → List (Fin (n+1))) : RawSeries := fun n =>
  (s (n+1)).flatMap fun q => (L n q).map (faceWord q)

theorem boundaryRaw_admissible (s : RawSeries) (hs : IsAdmissible s)
    (L : (n : ℕ) → IntegratedWord (n+1) → List (Fin (n+1))) (K : ℕ)
    (hL : ∀ n q, q ∈ s (n+1) → (L n q).length ≤ K) : IsAdmissible (boundaryRaw s L) := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := hs
  let B := fun j => max 1 (C j)
  let M := fun j => (max 1 (K:ℝ)) * (B j)^2
  have hB (j : ℕ) : 1 ≤ B j := le_max_left _ _
  have hB' (j : ℕ) : C j ≤ B j := le_max_right _ _
  have hM (j : ℕ) : B j ^2 ≤ M j := by dsimp [M]; have := le_max_left (1:ℝ) (K:ℝ); nlinarith [sq_nonneg (B j)]
  have hpow (j n : ℕ) : C j^(n+2) ≤ M j^(n+1) := by
    calc _ ≤ B j^(n+2) := pow_le_pow_left₀ (hC j) (hB' j) _
      _ ≤ B j^(2*(n+1)) := pow_le_pow_right₀ (hB j) (by omega)
      _ = (B j^2)^(n+1) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hM j) _
  refine ⟨T,c+1,M,hT,fun _ => by dsimp [M]; positivity,?_,?_⟩
  · intro n j
    unfold boundaryRaw
    have hc := List_flatMap_bound (s (n+1)) (fun q => (L n q).map (faceWord q)) K (by intro q hq; simpa using hL n q hq)
    calc _ ≤ ((s (n+1)).length:ℝ)*K := by exact_mod_cast hc
      _ ≤ B j^(n+2)*(max 1 (K:ℝ)) := mul_le_mul ((hcount (n+1) j).trans (pow_le_pow_left₀ (hC j) (hB' j) _)) (le_max_right _ _) (by positivity) (by positivity)
      _ ≤ M j^(n+1) := by
        unfold M
        rw [mul_pow,← pow_mul]
        rw [mul_comm]
        have hK : max 1 (K:ℝ) ≤ (max 1 (K:ℝ))^(n+1) := by simpa using pow_le_pow_right₀ (le_max_left (1:ℝ) (K:ℝ)) (show 1 ≤ n+1 by omega)
        exact mul_le_mul hK (pow_le_pow_right₀ (hB j) (by omega)) (by positivity) (by positivity)
  · intro n q hq
    obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hshape,hsmooth,hsup,hbound⟩ := hword _ r hr
    refine ⟨faceWord_bound _ _ hshape,?_,?_,?_⟩
    · change ContDiffOn ℝ (⊤:ℕ∞) (fun v => r.multiplier (i.insertNth 0 v)) (orthant n)
      exact hsmooth.comp (faceMap_smooth i).contDiffOn (fun v hv => faceMap_orthant i v hv)
    · intro v hv ht
      apply hsup _ (faceMap_orthant i v hv)
      simpa [totalTime_insert] using ht
    · intro J v hv
      change |coordDerivs J (fun v => r.multiplier (i.insertNth 0 v)) v| ≤ _
      rw [coordDerivs_face]
      have hh := hbound (J.map i.succAbove) (i.insertNth 0 v) (faceMap_orthant i v hv)
      rw [List.length_map] at hh
      exact hh.trans (hpow J.length n)


theorem intervalSides_eraseInterval (w : OperatorWord) (i : ℕ) :
    intervalSides (eraseInterval w i) = (intervalSides w).eraseIdx i := by
  induction w generalizing i with
  | nil => simp [intervalSides,eraseInterval]
  | cons q w ih =>
    by_cases h : q.kind.intervalCount = 1
    · cases i <;> simp [eraseInterval,intervalSides,h,ih]
    · simp [eraseInterval,intervalSides,h,ih]

theorem faceWord_intervalSide {n : ℕ} (q : IntegratedWord (n+1)) (i : Fin (n+1)) (j : Fin n) :
    (faceWord q i).intervalSide j = q.intervalSide (i.succAbove j) := by
  unfold IntegratedWord.intervalSide
  simp only [faceWord,intervalSides_eraseInterval]
  by_cases h : j.val < i.val
  · rw [List.getElem_eraseIdx_of_lt _ h]
    congr 1
    exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt i j h).symm
  · rw [List.getElem_eraseIdx_of_ge _ (by omega : i.val ≤ j.val)]
    congr 1
    exact congrArg Fin.val (Fin.succAbove_of_le_castSucc i j (by exact Nat.le_of_not_gt h)).symm

theorem faceWord_sideTime {n : ℕ} (q : IntegratedWord (n+1)) (i : Fin (n+1)) (s : Side) (v : Times n) :
    sideTime (faceWord q i) s v = sideTime q s (i.insertNth 0 v) := by
  unfold sideTime
  rw [i.sum_univ_succAbove]
  simp [faceWord_intervalSide]

theorem boundaryRaw_preserve_sideSupport (s : RawSeries) (ξ : Side) (T : ℝ) (h : HasSideSupport s ξ T)
    (L : (n : ℕ) → IntegratedWord (n+1) → List (Fin (n+1))) : HasSideSupport (boundaryRaw s L) ξ T := by
  intro n q hq u hu ht
  obtain ⟨r,hr,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  rw [faceWord_sideTime] at ht
  exact h _ r hr (i.insertNth 0 u) (faceMap_orthant i u hu) ht

section GeneralIBP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem halfLine_integration_by_parts (φ : ℝ→ℝ) (f : ℝ→E) (B : ℝ) (hB : 0 < B)
    (hφ : ContDiffOn ℝ 1 φ (Ici 0)) (hf : ContDiff ℝ 1 f)
    (hφB : φ B=0) (hφtail : ∀ t, B < t → φ t = 0)
    (hdφtail : ∀ t, B < t → derivWithin φ (Ici 0) t = 0) :
    (∫ t in Ici (0:ℝ), φ t • deriv f t) =
      -(φ 0 • f 0) - ∫ t in Ici (0:ℝ), derivWithin φ (Ici 0) t • f t := by
  have hL : (∫ t in Ici (0:ℝ), φ t • deriv f t) = ∫ t in (0:ℝ)..B, φ t • deriv f t := by
    rw [intervalIntegral.integral_of_le hB.le,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht; have h : B<t := lt_of_not_ge (fun hb => ht.2 ⟨ht.1,hb⟩)
    rw [hφtail t h,zero_smul]
  have hR : (∫ t in Ici (0:ℝ), derivWithin φ (Ici 0) t • f t) = ∫ t in (0:ℝ)..B, derivWithin φ (Ici 0) t • f t := by
    rw [intervalIntegral.integral_of_le hB.le,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro t ht; have h : B<t := lt_of_not_ge (fun hb => ht.2 ⟨ht.1,hb⟩)
    rw [hdφtail t h,zero_smul]
  rw [hL,hR]
  have hsub : [[(0:ℝ),B]] ⊆ Ici 0 := by rw [uIcc_of_le hB.le]; exact Icc_subset_Ici_self
  have huniq : UniqueDiffOn ℝ (Ici (0:ℝ)) := fun t ht => (uniqueDiffWithinAt_Ici t).mono (Ici_subset_Ici.mpr ht)
  have hu (t : ℝ) (ht : t ∈ [[(0:ℝ),B]]) : HasDerivWithinAt φ (derivWithin φ (Ici 0) t) [[(0:ℝ),B]] t :=
    ((hφ.differentiableOn (by simp) t (hsub ht)).hasDerivWithinAt).mono hsub
  have hv (t : ℝ) (ht : t ∈ [[(0:ℝ),B]]) : HasDerivWithinAt f (deriv f t) [[(0:ℝ),B]] t :=
    ((hf.differentiable (by simp) t).hasDerivAt).hasDerivWithinAt
  have hdu : ContinuousOn (derivWithin φ (Ici 0)) [[(0:ℝ),B]] := (hφ.continuousOn_derivWithin huniq (by simp)).mono hsub
  have hdv : ContinuousOn (deriv f) [[(0:ℝ),B]] := (hf.continuous_deriv (by simp)).continuousOn
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt hu hv (hdu.intervalIntegrable) (hdv.intervalIntegrable),hφB,zero_smul,zero_sub]

theorem multiplier_slice_derivative {n : ℕ} (i : Fin (n+1)) (φ : Times (n+1)→ℝ) (v : Times n) (t : ℝ) :
    derivWithin (fun t => φ (i.insertNth t v)) (Ici 0) t = coordDeriv i φ (i.insertNth t v) := by
  unfold coordDeriv
  simp_rw [Fin.update_insertNth,Fin.insertNth_apply_same]

theorem multiplier_multidim_integration_by_parts {n : ℕ} (i : Fin (n+1)) (φ : Times (n+1)→ℝ) (f : Times (n+1)→E)
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (orthant (n+1))) (hf : ContDiff ℝ 1 f) (T : ℝ)
    (hsup : ∀ u ∈ orthant (n+1), T < totalTime u → φ u = 0)
    (hL : IntegrableOn (fun u => φ u • slicePartial i f u) (orthant (n+1)))
    (hR : IntegrableOn (fun u => coordDeriv i φ u • f u) (orthant (n+1)))
    (hFace : IntegrableOn (fun v => φ (i.insertNth 0 v) • f (i.insertNth 0 v)) (orthant n)) :
    (∫ u in orthant (n+1), φ u • slicePartial i f u) =
      -(∫ v in orthant n, φ (i.insertNth 0 v) • f (i.insertNth 0 v)) - ∫ u in orthant (n+1), coordDeriv i φ u • f u := by
  rw [integral_orthant_slice i _ hL,integral_orthant_slice i _ hR]
  have hInner : IntegrableOn (fun v => ∫ t in Ici (0:ℝ), coordDeriv i φ (i.insertNth t v) • f (i.insertNth t v)) (orthant n) := by
    let e : ℝ × Times n ≃ᵐ Times (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ).restrict (Ici 0)) i).symm (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)
    rw [← orthant_measure n,← orthant_measure (n+1)] at he
    exact (he.integrable_comp_of_integrable hR).integral_prod_right
  have hFaceNeg : IntegrableOn (fun v => -(φ (i.insertNth 0 v) • f (i.insertNth 0 v))) (orthant n) := hFace.neg
  rw [← integral_neg,← integral_sub hFaceNeg hInner]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (orthant_measurable n)] with v hv
  have hv' : 0 ≤ totalTime v := Finset.sum_nonneg (fun j _ => hv j)
  have horth (t : ℝ) (ht : 0 ≤ t) : i.insertNth t v ∈ orthant (n+1) := by
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simpa using ht
    · simpa using hv k
  have hsmoothF : ContDiff ℝ 1 (fun t => f (i.insertNth t v)) := hf.comp ((insertNth_smooth i v).of_le (by simp))
  have hsmoothφ : ContDiffOn ℝ 1 (fun t => φ (i.insertNth t v)) (Ici 0) :=
    (hφ.of_le (by simp)).comp ((insertNth_smooth i v).of_le (by simp)).contDiffOn horth
  let B := max 1 (T+1)
  have hB : 0 < B := (zero_lt_one' ℝ).trans_le (le_max_left _ _)
  have hTB : T < B := by dsimp [B]; linarith [le_max_right (1:ℝ) (T+1)]
  simp_rw [slicePartial_insert,← multiplier_slice_derivative]
  apply halfLine_integration_by_parts _ _ B hB hsmoothφ hsmoothF
  · apply hsup _ (horth B hB.le); rw [totalTime_insert]; linarith
  · intro t ht; apply hsup _ (horth t (hB.trans ht).le); rw [totalTime_insert]; linarith
  · intro t ht; rw [multiplier_slice_derivative]; apply coordDeriv_support φ T hsup i _ (horth t (hB.trans ht).le); rw [totalTime_insert]; linarith

end GeneralIBP

end Novikov.IntegratedWords
