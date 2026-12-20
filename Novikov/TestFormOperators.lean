module

public import Novikov.ChartFaceDifferential
public import Novikov.PathDegree
public import Novikov.PathAugmentedDerivativeBound
public import Novikov.PathCovariantBounds
public import Novikov.ChartPlotMotion
public import Novikov.PathTestParity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal BigOperators

variable {G : Type*} [Group G]

private theorem exponential_coefficient_envelope (A B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
    A * B^(n+1) ≤ (max 1 A * B)^(n+1) := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((le_max_right 1 A).trans (le_self_pow₀ (le_max_left 1 A) (by omega))) (pow_nonneg hB _)

private theorem cut_count_le_two_pow (n : ℕ) : ((n+1:ℕ):ℝ) ≤ 2^(n+1) := by
  exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le

theorem chartCoefficientBound_differential (R : RegularPathConnection G)
    (τ : Set.Icc (0:ℝ) 1) (f : TestForm G) :
    chartCoefficientBound ((R.connection τ).D f.charts) := by
  intro j
  obtain ⟨B,hB,hθ⟩ := regular_connectionDerivs_le R (j+1)
  obtain ⟨C,hC,hf⟩ := chartCoefficientBound_le f.coordinateBound (j+1)
  let A : ℝ := 1+2^j*B
  let E : ℝ := max 1 A*(2*C)
  refine ⟨E,by unfold E; positivity,?_⟩
  intro n labels v hv I l hl
  let F := (R.connection τ).D f.charts
  have hFin : FiniteChartFamily F := FiniteChartFamily.differential R τ _ ⟨f.finiteAxes,f.finiteDependence⟩
  rw [← localDerivs_coeff]
  by_cases hI : I ⊆ chartAxes n
  · by_cases haxes : ∀ i∈l, i ∈ chartAxes n
    · have h := covariant_iterate_derivative_bound ((R.connection τ).form n labels) (f.charts n labels)
        (Gr.GCD.oneForm ((R.connection τ).smooth n labels)) (f.smooth n labels)
        (chartAxes n) (j+1) (cutCoordinates v) B (C^(n+1)) hB (by positivity)
        (fun r hr _ J _ => hθ τ n labels v hv J r hr)
        (fun r hr _ J _ => by rw [localDerivs_coeff]; exact hf n labels v hv J r hr)
        1 l (by omega) haxes I hI
      have h' : |localDerivs l (F n labels) (cutCoordinates v) I| ≤
          ((n:ℝ)+2^(n+j+1)*B)*C^(n+1) := by
        simpa [F,ChartConnection.D,chartAxes_card,Nat.add_assoc] using h
      have hN : (n:ℝ) ≤ 2^(n+1) := by
        have h := cut_count_le_two_pow n
        push_cast at h
        linarith
      refine h'.trans ?_
      calc
        _ ≤ (2^(n+1)+2^(n+1)*2^j*B)*C^(n+1) := by
          rw [show n+j+1=(n+1)+j by omega,pow_add]
          gcongr
        _ = A*(2*C)^(n+1) := by unfold A; rw [mul_pow]; ring
        _ ≤ E^(n+1) := exponential_coefficient_envelope A (2*C) (by positivity) n
    · push Not at haxes
      obtain ⟨i,hi,hn⟩ := haxes
      rw [localDerivs_zero_outside hFin.2 n labels l ⟨i,hi,hn⟩]
      simp only [Pi.zero_apply,Gr.zero_apply,abs_zero]
      unfold E
      positivity
  · rw [localDerivs_finiteAxes hFin.1 n labels l (cutCoordinates v) I hI]
    simp only [abs_zero]
    unfold E
    positivity

private theorem formCoordinateDerivs_fixed_cut (j : ℤ) (u : ℝ) (l : List ℤ)
    (hl : ∀ i∈l, i ≠ j) (f : (ℤ→ℝ)→ℝ) (v : ℤ→ℝ) :
    formCoordinateDerivs l (fun w => f (update w j u)) v =
      formCoordinateDerivs l f (update v j u) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self)
    have h := funext (ih (fun k hk => hl k (List.mem_cons_of_mem i hk)))
    simp only [formCoordinateDerivs,h,Gr.pd,update_comm hi,update_of_ne hi]

theorem chartCoefficientBound_singleLetter (R : RegularPathConnection G)
    (τ : Set.Icc (0:ℝ) 1) (f : TestForm G) (a : SingleLetter G) :
    chartCoefficientBound (applySingleWord (R.connection τ) [a] f.charts) := by
  intro s
  let u : ℝ≥0 := match a with | .interval _ u => u | _ => 0
  obtain ⟨C,D,hC,hD,h⟩ := regular_singleWord_augmentedDerivative_bound R f (u:ℝ) u.coe_nonneg s
  let l := [a]
  let m := intervalNumber l
  let k := traceFactorWeight l
  let e := 4*s+1
  let A : ℝ := 2^(s+2*m) * (1+(l.length:ℝ))^s * (1+(m:ℝ))^e *
    D^(l.length+k) * (1+(k:ℝ))^((3/4:ℝ)*k) * C^m
  let E : ℝ := max 1 A * (2^(1+e)*C)
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨E,hE,?_⟩
  intro n labels v hv I r hr
  let F := applySingleWord (R.connection τ) l f.charts
  have hf : FiniteChartFamily F := FiniteChartFamily.singleWord R τ _ _ ⟨f.finiteAxes,f.finiteDependence⟩
  by_cases hI : I ⊆ chartAxes n
  · by_cases hrS : ∀ i∈r, i ∈ chartAxes n
    · let p : TraceChart G := ⟨n,labels⟩
      let w := update (cutCoordinates v) (n:ℤ) (u:ℝ)
      let Q := wordTimeCoordinateForm (R.connection τ) p l f.charts
      have hm : m ≤ 1 := by cases a <;> simp [m,l,intervalNumber]
      have hshear : cumulativeShears (n:ℤ) m = [] := by
        have he : m=0 ∨ m=1 := by omega
        rcases he with h₀ | h₁
        · rw [h₀]; rfl
        · rw [h₁]; rfl
      have hord : ∀ i j : ℤ, 0 ≤ i → i ≤ j → j < (n:ℤ) → w i ≤ w j := by
        intro i j hi hij hj
        let i' : Fin n := ⟨i.toNat,by omega⟩
        let j' : Fin n := ⟨j.toNat,by omega⟩
        have hei : i = (i'.val:ℤ) := by dsimp [i']; omega
        have hej : j = (j'.val:ℤ) := by dsimp [j']; omega
        simpa [w,update_of_ne (show i ≠ (n:ℤ) by omega),update_of_ne (show j ≠ (n:ℤ) by omega),
          hei,hej,cutCoordinates_axis,show (i'.val:ℤ) ≠ (n:ℤ) by omega,show (j'.val:ℤ) ≠ (n:ℤ) by omega]
          using hv.1 (show i' ≤ j' by change i.toNat ≤ j.toNat; omega)
      have hnonpos : ∀ i : ℤ, 0 ≤ i → i < (n:ℤ) → w i ≤ 0 := by
        intro i hi hn
        let i' : Fin n := ⟨i.toNat,by omega⟩
        have hei : i = (i'.val:ℤ) := by dsimp [i']; omega
        simpa [w,hei,cutCoordinates_axis,update_of_ne (show (i'.val:ℤ) ≠ (n:ℤ) by omega)] using hv.2 i'
      have hwtime (i : ℤ) (hi : (n:ℤ) ≤ i) (hi' : i < ((n+m:ℕ):ℤ)) : w i = (u:ℝ) := by
        have he : i=(n:ℤ) := by omega
        simp [w,he]
      have hw : absoluteChronological n m w :=
        ⟨hord,hnonpos,fun i hi hj => hwtime i hi hj ▸ u.coe_nonneg,
          fun i j hi hij hj => by rw [hwtime i hi (hij.trans_lt hj),hwtime j (hi.trans hij) hj]⟩
      have hwT : AbsoluteTimeLimit n m w (u:ℝ) := fun i hi hj => (hwtime i hi hj).le
      have hQ (z : ℤ→ℝ) : Q (update z (n:ℤ) (u:ℝ)) I = F n labels z I := by
        have htime (i : ℤ) (hi : (n:ℤ) ≤ i) (hj : i < ((n+m:ℕ):ℤ)) :
            0 ≤ update z (n:ℤ) (u:ℝ) i := by
          rw [show i=(n:ℤ) by omega,update_self]
          exact u.coe_nonneg
        rw [show Q (update z (n:ℤ) (u:ℝ)) I =
          wordTimeCoordinateForm (R.connection τ) p l f.charts (update z (n:ℤ) (u:ℝ)) I by rfl,
          wordTimeCoordinateForm_actual R τ p l f.charts _ htime]
        cases a with
        | translate g =>
          change f.charts n (fun i => g⁻¹*labels i) (update z (n:ℤ) (u:ℝ)) I =
            f.charts n (fun i => g⁻¹*labels i) z I
          apply congrArg (fun H : Gr ℝ => H I)
          apply f.finiteDependence
          intro i hi
          rw [update_of_ne (show i ≠ (n:ℤ) by have := Finset.mem_Ico.mp hi; omega)]
        | curvature =>
          change F n labels (update z (n:ℤ) (u:ℝ)) I = F n labels z I
          apply congrArg (fun H : Gr ℝ => H I)
          apply hf.2 n labels
          intro i hi
          rw [update_of_ne (show i ≠ (n:ℤ) by have := Finset.mem_Ico.mp hi; omega)]
        | interval k t =>
          have hu : Real.toNNReal (u:ℝ)=t := by simp [u]
          simp only [p,l,replaceWordTimes,update_self,hu]
          apply congrArg (fun H : Gr ℝ => H I)
          apply hf.2 n labels
          intro i hi
          rw [update_of_ne (show i ≠ (n:ℤ) by have := Finset.mem_Ico.mp hi; omega)]
      change |formCoordinateDerivs r (fun z => F n labels z I) (cutCoordinates v)| ≤ _
      rw [← funext hQ,formCoordinateDerivs_fixed_cut (n:ℤ) (u:ℝ) r (fun i hi h => by
        have := Finset.mem_Ico.mp (hrS i hi); omega) (fun w => Q w I),← localDerivs_coeff]
      have H := h τ p l w (by simpa [p,m,hshear,shearCoordinates] using hw)
        (by simpa [p,m,hshear,shearCoordinates] using hwT) I hI r (by omega)
      have hn : (1+((n+m:ℕ):ℝ))^e ≤ ((1+(m:ℝ))*2^(n+1))^e := by
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        have hnm : 1+(n:ℝ)+m ≤ (1+(m:ℝ))*(n+1) := by
          nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (Nat.cast_nonneg (α:=ℝ) n)]
        have h₂ := cut_count_le_two_pow n
        push_cast at h₂
        simpa only [add_assoc] using hnm.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
      refine H.trans ?_
      calc
        _ ≤ 2^(s+(n+1)+2*m)*(1+(l.length:ℝ))^s*((1+(m:ℝ))*2^(n+1))^e*
            D^(l.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k)*C^(n+m+1) := by
          change 2^(s+n+2*m)*(1+(l.length:ℝ))^s*(1+((n+m:ℕ):ℝ))^e*
            D^(l.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k)*C^(n+m+1) ≤ _
          have hpow : (2:ℝ)^(s+n+2*m) ≤ 2^(s+(n+1)+2*m) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
        _ = A*(2^(1+e)*C)^(n+1) := by
          unfold A
          rw [show s+(n+1)+2*m=(s+2*m)+(n+1) by omega,pow_add (2:ℝ) (s+2*m) (n+1),
            show n+m+1=m+(n+1) by omega,pow_add C m (n+1),
            mul_pow (1+(m:ℝ)) (2^(n+1)) e,← pow_mul (2:ℝ) (n+1) e,
            mul_pow (2^(1+e)) C (n+1),← pow_mul (2:ℝ) (1+e) (n+1),
            show (1+e)*(n+1)=(n+1)+(n+1)*e by ring,pow_add (2:ℝ) (n+1) ((n+1)*e)]
          ring
        _ ≤ E^(n+1) := exponential_coefficient_envelope A _ (by positivity) n
    · push Not at hrS
      obtain ⟨i,hi,hn⟩ := hrS
      rw [← localDerivs_coeff,localDerivs_zero_outside hf.2 n labels r ⟨i,hi,hn⟩]
      simpa using pow_nonneg hE (n+1)
  · rw [← localDerivs_coeff,localDerivs_finiteAxes hf.1 n labels r (cutCoordinates v) I hI,abs_zero]
    exact pow_nonneg hE _

namespace GrDegreeBound

def Holds (d : ℕ) (f : Gr ℝ) : Prop := ∀ I : Finset ℤ, d < I.card → f I = 0

namespace Holds

theorem mono {d e : ℕ} {f : Gr ℝ} (hf : Holds d f) (h : d ≤ e) : Holds e f :=
  fun I hi => hf I (h.trans_lt hi)

theorem of_formDegree {d : ℕ} {f : Gr ℝ} (hf : FormDegree d f) : Holds d f :=
  fun I hi => hf I (by exact_mod_cast hi.ne')

theorem add {d : ℕ} {f g : Gr ℝ} (hf : Holds d f) (hg : Holds d g) : Holds d (f+g) := by
  intro I hi
  simp [hf I hi,hg I hi]

theorem neg {d : ℕ} {f : Gr ℝ} (hf : Holds d f) : Holds d (-f) := by
  intro I hi
  simp [hf I hi]

theorem smul {d : ℕ} {f : Gr ℝ} (hf : Holds d f) (a : ℝ) : Holds d (a • f) := by
  intro I hi
  simp [hf I hi]

theorem mul {d e : ℕ} {f g : Gr ℝ} (hf : Holds d f) (hg : Holds e g) : Holds (d+e) (f*g) := by
  intro I hi
  rw [Gr.mul_apply]
  apply Finset.sum_eq_zero
  intro J hJ
  by_cases hj : d < J.card
  · simp [hf J hj]
  · have hsub := Finset.mem_powerset.mp hJ
    have hcard := Finset.card_sdiff_of_subset hsub
    have hle := Finset.card_le_card hsub
    simp [hg (I\J) (by omega)]

theorem omitAxis {d : ℕ} {f : Gr ℝ} (hf : Holds d f) (i : ℤ) : Holds d (Gr.omitAxis i f) := by
  intro I hi
  simp [Gr.omitAxis_apply,hf I hi]

theorem ins {d : ℕ} {f : Gr ℝ} (hf : Holds d f) (i : ℤ) : Holds (d-1) (Gr.ins i f) := by
  intro I hi
  by_cases him : i ∈ I
  · simp [Gr.ins_apply,him]
  · have hins := Finset.card_insert_of_notMem him
    simp [Gr.ins_apply,him,hf (insert i I) (by omega)]

theorem interior {d : ℕ} {f : Gr ℝ} (hf : Holds d f) (S : Finset ℤ) :
    Holds (d-1) (Gr.interior S f) := by
  intro I hi
  rw [Gr.interior_apply,Gr.sum_apply]
  exact Finset.sum_eq_zero fun i _ => hf.ins i I hi

theorem exteriorDerivative {d : ℕ} {f : LocalForm} (hf : ∀ v, Holds d (f v)) (v : ℤ→ℝ) :
    Holds (d+1) (Gr.d f v) := by
  intro I hi
  rw [Gr.d_apply]
  apply Finset.sum_eq_zero
  intro i him
  have hcard := Finset.card_erase_of_mem him
  have hz : (fun w => f w (I.erase i)) = fun _ => 0 := funext fun w => hf w _ (by omega)
  rw [hz,Gr.pd_const,smul_zero]

theorem motion {d : ℕ} {f : LocalForm} (hf : ∀ v, Holds d (f v)) (S : Finset ℤ) (j : ℤ)
    (v : ℤ→ℝ) : Holds (d+1) (motionPullback S j f v) := by
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply]
  apply ((hf _).omitAxis j |>.mono (Nat.le_succ _)).add
  have hdv : Holds 1 (Gr.dv j) := of_formDegree (FormDegree.dv j)
  have h := hdv.mul (((hf (moveCuts S j v)).interior (insert j S)).neg.omitAxis j)
  exact h.mono (by omega)

theorem weighted {d : ℕ} {f : LocalForm} (hf : ∀ v, Holds d (f v)) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ→ℝ)→ℤ→ℝ) (v : ℤ→ℝ) : Holds (d+1) (weightedPullback S j c f v) :=
  (motion hf S j v).smul _

end Holds
end GrDegreeBound

theorem chartDegreeBound_applyTimed (C : ChartConnection G) (a : TimedOperator)
    {f : ChartFamily G} {d : ℕ} (hf : chartDegreeBound f d) :
    chartDegreeBound (applyTimed C a f) (d+2) := by
  intro n labels v
  have h (w : ℤ→ℝ) : GrDegreeBound.Holds d (f n labels w) := hf n labels w
  cases a with
  | differential s =>
    change GrDegreeBound.Holds (d+2) (Gr.d (f n labels) v + C.form n labels v * f n labels v)
    have ht : GrDegreeBound.Holds 1 (C.form n labels v) :=
      GrDegreeBound.Holds.of_formDegree (FormDegree.oneForm (C.coeff n labels v))
    exact ((GrDegreeBound.Holds.exteriorDerivative h v).add ((ht.mul (h v)).mono (by omega))).mono (by omega)
  | curvature s =>
    change GrDegreeBound.Holds (d+2) (Gr.d (C.form n labels) v * f n labels v)
    have ht : GrDegreeBound.Holds 2 (Gr.d (C.form n labels) v) :=
      GrDegreeBound.Holds.of_formDegree (FormDegree.d (fun w => FormDegree.oneForm (C.coeff n labels w)) v)
    exact (ht.mul (h v)).mono (by omega)
  | interval k s u =>
    let c := C.coeff (n+1) (Fin.snoc labels 1)
    let w := update v (n:ℤ) (u:ℝ)
    have H := GrDegreeBound.Holds.weighted (fun v => hf (n+1) (Fin.snoc labels 1) v) (chartAxes n) (n:ℤ) c w
    have hΩ := GrDegreeBound.Holds.of_formDegree (FormDegree.oneForm (fun i => if i=(n:ℤ) then 0 else
      timeIntegral (n:ℤ) (fun z => Gr.pd (n:ℤ) (fun y => pulledConnectionCoeff (chartAxes n) (n:ℤ) c y i) z -
        Gr.pd i (fun y => pulledConnectionCoeff (chartAxes n) (n:ℤ) c y (n:ℤ)) z) w))
    change GrDegreeBound.Holds 1 (curvatureIntegral (n:ℤ) (pulledConnectionCoeff (chartAxes n) (n:ℤ) c) w) at hΩ
    cases k with
    | H => exact (H.ins (n:ℤ)).mono (by omega)
    | K => exact (H.omitAxis (n:ℤ)).mono (by omega)
    | Y => exact (hΩ.mul (H.ins (n:ℤ))).neg.mono (by omega)
    | L => exact (hΩ.mul (H.omitAxis (n:ℤ))).mono (by omega)

theorem chartCompatibleOn_translation {a b : ℝ} {f : ChartFamily G} (hf : chartCompatibleOn a b f) (g : G) :
    chartCompatibleOn a b (translationOperator g f) := by
  intro r p q U hU hv he z hz k vectors
  let translate (p : ChartPlot G r) : ChartPlot G r := {p with labels := fun i => g⁻¹ * p.labels i}
  exact hf r (translate p) (translate q) U hU hv (fun v hv hp hq t ha hb => by
    change ((cutsToChart p.labels (p.cutMap v) hp).translate g⁻¹).path.value t =
      ((cutsToChart q.labels (q.cutMap v) hq).translate g⁻¹).path.value t
    rw [Chart.translate_path,Chart.translate_path]
    exact congrArg (g⁻¹ * ·) (he v hv hp hq t ha hb)) z hz k vectors

def TestForm.translate (f : TestForm G) (g : G) : TestForm G where
  charts := translationOperator g f.charts
  smooth := fun n labels => f.smooth n (fun i => g⁻¹ * labels i)
  finiteAxes := fun n labels => f.finiteAxes n (fun i => g⁻¹ * labels i)
  finiteDependence := fun n labels => f.finiteDependence n (fun i => g⁻¹ * labels i)
  degree := by
    obtain ⟨d,hd⟩ := f.degree
    exact ⟨d,fun n labels => hd n (fun i => g⁻¹ * labels i)⟩
  compatible := chartCompatibleOn_translation f.compatible g
  leftLocal := by
    obtain ⟨e,he,he',h⟩ := f.leftLocal
    exact ⟨e,he,he',chartCompatibleOn_translation h g⟩
  coordinateBound := by
    intro j
    obtain ⟨C,hC,h⟩ := f.coordinateBound j
    exact ⟨C,hC,fun n labels => h n (fun i => g⁻¹ * labels i)⟩

theorem chartCompatibleOn_applyTimed {a : ℝ} (C : ChartConnection G) (l : TimedOperator)
    {f : ChartFamily G} (hc : chartCompatibleOn a 0 C.form)
    (hf : chartCompatibleOn a 0 f) (hs : chartSmooth f) :
    chartCompatibleOn a 0 (Novikov.PathCalculus.applyTimed C l f) := by
  cases l with
  | differential s => exact chartCompatibleOn_covariant C hc hf hs
  | curvature s =>
    rw [show Novikov.PathCalculus.applyTimed C (.curvature s) f = C.O f from rfl,← C.D_square f hs]
    exact chartCompatibleOn_covariant C hc (chartCompatibleOn_covariant C hc hf hs) (C.D_smooth f hs)
  | interval k s u =>
    cases k with
    | H => exact chartCompatibleOn_weightedH C hc hf hs u
    | Y => exact chartCompatibleOn_weightedY C hc hf hs u
    | K => exact chartCompatibleOn_weightedK C hc hf hs u
    | L => exact chartCompatibleOn_weightedL C hc hf hs u

theorem chartCoefficientBound_applyTimed (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : TimedOperator) (f : TestForm G) :
    chartCoefficientBound (Novikov.PathCalculus.applyTimed (R.connection τ) a f.charts) := by
  cases a with
  | differential s => exact chartCoefficientBound_differential R τ f
  | curvature s => exact chartCoefficientBound_singleLetter R τ f .curvature
  | interval k s u =>
    have h := chartCoefficientBound_singleLetter R τ f (.interval k u)
    cases k <;> exact h

def TestForm.applyTimed (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : TimedOperator) (f : TestForm G) : TestForm G where
  charts := Novikov.PathCalculus.applyTimed (R.connection τ) a f.charts
  smooth := applyTimed_smooth (R.connection τ) a f.charts f.smooth
  finiteAxes := (FiniteChartFamily.timed R τ ⟨f.finiteAxes,f.finiteDependence⟩ a).1
  finiteDependence := (FiniteChartFamily.timed R τ ⟨f.finiteAxes,f.finiteDependence⟩ a).2
  degree := by
    obtain ⟨d,hd⟩ := f.degree
    exact ⟨d+2,chartDegreeBound_applyTimed (R.connection τ) a hd⟩
  compatible := by
    obtain ⟨a₀,b,ha,_,hb,hθ⟩ := R.interiorSupport
    exact chartCompatibleOn_applyTimed (R.connection τ) a
      (chartCompatibleOn_weaken_window (hθ τ) ha.le hb.le) f.compatible f.smooth
  leftLocal := by
    obtain ⟨e,he,he',hf⟩ := f.leftLocal
    obtain ⟨a₀,b,ha,_,hb,hθ⟩ := R.interiorSupport
    let ε := min e (a₀+1)
    have hε : 0 < ε := lt_min he (by linarith)
    have hε₁ : ε < 1 := (min_le_left _ _).trans_lt he'
    have hεf : -1+ε ≤ -1+e := by linarith [show ε ≤ e from min_le_left _ _]
    have hεθ : -1+ε ≤ a₀ := by linarith [min_le_right e (a₀+1)]
    exact ⟨ε,hε,hε₁,chartCompatibleOn_applyTimed (R.connection τ) a
      (chartCompatibleOn_weaken_window (hθ τ) hεθ hb.le)
      (chartCompatibleOn_weaken_window hf hεf le_rfl) f.smooth⟩
  coordinateBound := chartCoefficientBound_applyTimed R τ a f

def TestForm.applyFirstOp (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (f : TestForm G) : TestForm G :=
  match a with
  | .translation g => f.translate g
  | .letter t => if t.side = .x then TestForm.applyTimed R τ t f else if t.odd then f.parity else f

def TestForm.applySecondOp (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (f : TestForm G) : TestForm G :=
  match a with
  | .translation g => f.translate g⁻¹
  | .letter t => if t.side = .y then TestForm.applyTimed R τ t f else f

@[simp] theorem TestForm.applyFirstOp_charts (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (f : TestForm G) :
    (f.applyFirstOp R τ a).charts = applyFirst (R.connection τ) a f.charts := by
  cases a with
  | translation g => rfl
  | letter t =>
    by_cases h : t.side = .x
    · simp only [TestForm.applyFirstOp,applyFirst,ite_eq_left h]
      rfl
    · cases e : t.odd <;> simp only [TestForm.applyFirstOp,applyFirst,ite_eq_right h,e,
        Bool.false_eq_true,ite_false,ite_true] <;> rfl

@[simp] theorem TestForm.applySecondOp_charts (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (a : ExpandedOperator G) (f : TestForm G) :
    (f.applySecondOp R τ a).charts = applySecond (R.connection τ) a f.charts := by
  cases a with
  | translation g => rfl
  | letter t =>
    by_cases h : t.side = .y
    · simp only [TestForm.applySecondOp,applySecond,ite_eq_left h]
      rfl
    · simp only [TestForm.applySecondOp,applySecond,ite_eq_right h]
      rfl

def TestForm.evaluateFirstWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : List (ExpandedOperator G)) (f : TestForm G) : TestForm G :=
  w.foldr (TestForm.applyFirstOp R τ) f

def TestForm.evaluateSecondWord (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : List (ExpandedOperator G)) (f : TestForm G) : TestForm G :=
  w.foldl (fun F a => TestForm.applySecondOp R τ a F) f

@[simp] theorem TestForm.evaluateFirstWord_charts (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : List (ExpandedOperator G)) (f : TestForm G) :
    (f.evaluateFirstWord R τ w).charts = evaluateFirst (R.connection τ) w f.charts := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (TestForm.applyFirstOp R τ a (TestForm.evaluateFirstWord R τ w f)).charts =
      applyFirst (R.connection τ) a (evaluateFirst (R.connection τ) w f.charts)
    rw [TestForm.applyFirstOp_charts,ih]

@[simp] theorem TestForm.evaluateSecondWord_charts (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (w : List (ExpandedOperator G)) (f : TestForm G) :
    (f.evaluateSecondWord R τ w).charts = evaluateSecond (R.connection τ) w f.charts := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    change (TestForm.evaluateSecondWord R τ w (TestForm.applySecondOp R τ a f)).charts =
      evaluateSecond (R.connection τ) w (applySecond (R.connection τ) a f.charts)
    rw [ih,TestForm.applySecondOp_charts]

end Novikov.PathCalculus
