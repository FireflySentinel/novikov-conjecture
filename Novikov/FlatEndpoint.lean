module

public import Novikov.FlatEvaluation
public import Novikov.FlatConnection
public import Novikov.FlatSamplingActual
public import Novikov.SlotEvaluation
public import Novikov.TimeIntegration
public import Novikov.ProjectionWords
public import Novikov.CrossedProduct.Involution
public import Novikov.PathIntegratedAlgebra
public import Novikov.ChartFaceDifferential
public import Novikov.DefectProducts
public import Novikov.ActualProjection

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function Set Filter MeasureTheory
open scoped BigOperators ContDiff NNReal Topology

variable {G : Type*} [Group G]

def flatConstantEval (f : TestForm G) (g : G) : ℝ :=
  f.charts 0 (fun _=>g) (cutCoordinates (Fin.elim0 : Fin 0→ℝ)) ∅

theorem cutIndex_last_of_all_le {n : ℕ} (v : Fin n→ℝ) (t : ℝ) (h : ∀ i,v i ≤ t) :
    Chart.cutIndex v t=Fin.last n := by
  apply Fin.ext
  simp [Chart.cutIndex,h]

theorem flatConstantEval_far_strict (f : TestForm G) {n : ℕ} (labels : Fin (n+1)→G)
    (v : Fin n→ℝ) (hv : StrictMono v) (hfar : ∀ i,v i < -1) :
    f.charts n labels (cutCoordinates v)=Gr.scalar (flatConstantEval f (labels (Fin.last n))) := by
  let e : Fin 0 ↪o Fin n := OrderEmbedding.ofStrictMono Fin.elim0 (fun i=>i.elim0)
  let p := Chart.affinePlot labels (Chart.identityEmbedding n)
  let q := Chart.affinePlot (fun _ : Fin (0+1)=>labels (Fin.last n)) e
  have hreg : Chart.Regular v := ⟨hv,fun i=>⟨(hfar i).trans (by norm_num),(hfar i).ne⟩⟩
  have h := f.compatible n p q (Chart.chamber v) (Chart.chamber_open _)
    (fun w hw=>⟨Chart.affinePlot_valid _ _ ⟨hw.1.monotone,fun i=>(hw.2 i).1.le⟩,
      Chart.affinePlot_valid _ _ ⟨hw.1.monotone,fun i=>(hw.2 i).1.le⟩⟩)
    (by
      intro w hw hp hq t _ _
      change labels (Chart.cutIndex w t) = labels (Fin.last n)
      rw [cutIndex_last_of_all_le w t (fun i=>le_trans (lt_of_lt_of_le (by simpa [hfar i] using (hw.2 i).2) t.property.1).le le_rfl)])
    v hreg.mem_chamber
  ext I
  by_cases hI : I⊆chartAxes n
  · have hi := Finset.mem_powerset.mpr hI
    rw [axes_powerset] at hi
    obtain ⟨J,_,rfl⟩ := Finset.mem_image.mp hi
    have he := h J.card (axisVectors J)
    simp only [p,q,ChartPlot.pullbackValue,Chart.affinePlot_fderiv] at he
    change evaluateDifferentialForm (f.charts n labels (cutCoordinates v)) (axisVectors J) =
      evaluateDifferentialForm (f.charts 0 (fun _=>labels (Fin.last n)) (cutCoordinates (v ∘ e)))
        (fun j=>axisVectors J j ∘ e) at he
    rw [evaluate_axisVectors_id,evaluate_axisVectors] at he
    rw [he]
    have h0 : (v ∘ e : Fin 0→ℝ)=Fin.elim0 := Subsingleton.elim _ _
    rw [h0]
    have hd : (default : Finset (Fin 0))=∅ := Subsingleton.elim _ _
    by_cases hJ : J=∅ <;> simp [flatConstantEval,Gr.scalar_apply,axesMonomial,hd,hJ,Ne.symm]
  · rw [f.finiteAxes _ _ _ _ hI,Gr.scalar_apply,ite_eq_right (by intro h; subst I; simp at hI)]

theorem flatConstantEval_far (f : TestForm G) {n : ℕ} (labels : Fin (n+1)→G)
    (v : Fin n→ℝ) (hv : Monotone v) (hfar : ∀ i,v i ≤ -1) :
    f.charts n labels (cutCoordinates v)=Gr.scalar (flatConstantEval f (labels (Fin.last n))) := by
  ext I
  let v' (t : ℝ) (i : Fin n) := v i+t*((i.val:ℝ)-n)
  have hv' (t : ℝ) (ht : 0 < t) : StrictMono (v' t) := by
    intro i j hij
    have h : (i.val:ℝ) < j.val := by exact_mod_cast hij
    unfold v'
    nlinarith [hv hij.le, mul_pos ht (sub_pos.mpr h)]
  have hfar' (t : ℝ) (ht : 0 < t) (i : Fin n) : v' t i < -1 := by
    have hi : (i.val:ℝ) < n := by exact_mod_cast i.isLt
    unfold v'
    nlinarith [hfar i,mul_neg_of_pos_of_neg ht (sub_neg.mpr hi)]
  let F := fun t=>f.charts n labels (cutCoordinates (v' t)) I
  have hc : Continuous F := (CD_cutCoordinates (f.smooth n labels I)).continuous.comp
    (continuous_pi fun _=>continuous_const.add (continuous_id.mul continuous_const))
  let a := Gr.scalar (flatConstantEval f (labels (Fin.last n))) I
  have he : F =ᶠ[𝓝[>] 0] fun _=>a := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrArg (fun z : Gr ℝ=>z I) (flatConstantEval_far_strict f labels (v' t) (hv' t ht) (hfar' t ht))
  have ht : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (F 0)) := hc.continuousAt.continuousWithinAt
  have hconst : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 a) := tendsto_const_nhds.congr' he.symm
  have hd := tendsto_nhds_unique ht hconst
  have h0 : v' 0=v := by funext i; simp [v']
  simpa only [F,a,h0] using hd

theorem moveCuts_cutCoordinates_append {n : ℕ} (v : Fin n→ℝ) (u : ℝ) :
    moveCuts (chartAxes n) n (update (cutCoordinates v) (n:ℤ) u) =
      cutCoordinates (Fin.snoc (fun i=>v i-u) (-u)) := by
  funext i
  by_cases hi : i=(n:ℤ)
  · subst i
    simp only [moveCuts,ite_true,update_self]
    have h := cutCoordinates_axis (Fin.snoc (fun i=>v i-u) (-u)) (Fin.last n)
    simpa using h.symm
  · rw [moveCuts,ite_eq_right hi]
    by_cases hs : i∈chartAxes n
    · have hs' := Finset.mem_Ico.mp hs
      let k : Fin n := ⟨i.toNat,by omega⟩
      have hk : (k.val:ℤ)=i := by dsimp [k]; omega
      rw [ite_eq_left hs,update_of_ne hi,update_self,←hk,cutCoordinates_axis]
      have he := cutCoordinates_axis (Fin.snoc (fun i=>v i-u) (-u)) k.castSucc
      simpa using he.symm
    · rw [ite_eq_right hs,update_of_ne hi]
      unfold cutCoordinates
      have hh : ¬ (0 ≤ i ∧ i < (n:ℤ)) := by simpa [chartAxes] using hs
      rw [dite_eq_right (show ¬ (0 ≤ i ∧ i.toNat < n) by omega),
          dite_eq_right (show ¬ (0 ≤ i ∧ i.toNat < n+1) by omega)]

theorem ChartConnection.K_flat_translated_constant (C : ChartConnection G) (hC : FlatChart C)
    (u : ℝ≥0) (hu : 1 ≤ (u:ℝ)) (f : TestForm G) (g : G) {n : ℕ}
    (labels : Fin (n+1)→G) (v : Fin n→ℝ) (hv : validCutCoordinates v) :
    C.K u (translationOperator g f.charts) n labels (cutCoordinates v)=Gr.scalar (flatConstantEval f g⁻¹) := by
  let z : Fin (n+1) → ℝ := Fin.snoc (fun i=>v i-(u:ℝ)) (-(u:ℝ))
  have hz : Monotone z := by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => simpa [z] using hv.2 i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
      | cast i => simpa [z] using hv.1 (by simpa using hij : i ≤ j)
  have hfar (i : Fin (n+1)) : z i ≤ -1 := by
    induction i using Fin.lastCases with
    | last => simp [z]; linarith
    | cast i => simp [z]; linarith [hv.2 i]
  let b : Fin (n+2)→G := fun i=>g⁻¹*Fin.snoc (α := fun _=>G) labels 1 i
  have hF := flatConstantEval_far f b z hz hfar
  rw [show b (Fin.last (n+1))=g⁻¹ by simp [b]] at hF
  have hc : C.coeff (n+1) (Fin.snoc labels 1)=fun _ _=>0 := by funext w i; exact hC _ _ _ _
  have hweight (w : ℤ→ℝ) : transportWeight n (pulledConnectionCoeff (chartAxes n) n (fun _ _=>0)) w=1 := by
    simp [transportWeight,logarithmicTransport,pulledConnectionCoeff,timeIntegral]
  unfold ChartConnection.K evalAtTime weightedK weightedPullback
  rw [hc]
  change Gr.omitAxis n (transportWeight n (pulledConnectionCoeff (chartAxes n) n (fun _ _=>0)) _ • _) = _
  rw [hweight,one_smul]
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply,moveCuts_cutCoordinates_append]
  change Gr.omitAxis n (Gr.omitAxis n (f.charts (n+1) b (cutCoordinates z))+
    Gr.dv n * Gr.omitAxis n (-Gr.interior (insert (n:ℤ) (chartAxes n))
      (f.charts (n+1) b (cutCoordinates z))))=_
  rw [hF]
  ext I
  by_cases hI : (n:ℤ)∈I
  · have h := Finset.ne_empty_of_mem hI
    simp [Gr.omitAxis_apply,hI,Gr.scalar_apply,h]
  · simp [Gr.omitAxis_apply,hI,Gr.dv_mul_apply,Gr.interior_apply,Gr.scalar_apply]

theorem ChartConnection.K_flat_constant (C : ChartConnection G) (hC : FlatChart C)
    (u : ℝ≥0) (hu : 1 ≤ (u:ℝ)) (f : TestForm G) {n : ℕ}
    (labels : Fin (n+1)→G) (v : Fin n→ℝ) (hv : validCutCoordinates v) :
    C.K u f.charts n labels (cutCoordinates v)=Gr.scalar (flatConstantEval f 1) := by
  simpa using C.K_flat_translated_constant hC u hu f 1 labels v hv

def ChartConstantValue (f : ChartFamily G) (c : ℝ) : Prop :=
  ∀ n labels (v : Fin n→ℝ), validCutCoordinates v → f n labels (cutCoordinates v)=Gr.scalar c

theorem ChartConstantValue.translation {f : ChartFamily G} {c : ℝ}
    (hf : ChartConstantValue f c) (g : G) : ChartConstantValue (translationOperator g f) c :=
  fun n labels v hv=>hf n (fun i=>g⁻¹*labels i) v hv

theorem ChartConnection.D_flat (C : ChartConnection G) (hC : FlatChart C) (f : ChartFamily G) :
    C.D f=fun n labels=>Gr.d (f n labels) := by
  funext n labels w
  have h : C.coeff n labels w=fun _=>0 := funext (hC n labels w)
  simp [ChartConnection.D,covariant,ChartConnection.form,h]

theorem ChartConnection.L_flat (C : ChartConnection G) (hC : FlatChart C) (u : ℝ≥0)
    (f : ChartFamily G) : C.L u f=0 := by
  funext n labels w
  have h : C.coeff (n+1) (Fin.snoc labels 1)=fun _ _=>0 := by
    funext w i
    exact hC _ _ _ _
  simp [ChartConnection.L,evalAtTime,weightedL,h,curvatureIntegral,pulledConnectionCoeff,Gr.pd_const,timeIntegral]

theorem ChartConstantValue.differential (C : ChartConnection G) (hC : FlatChart C)
    {f : ChartFamily G} {c : ℝ} (hf : ChartConstantValue f c)
    (hdep : chartFiniteDependence f) (hsm : chartSmooth f) : ValidChartEqual (C.D f) 0 := by
  let g : ChartFamily G := fun _ _ _=>Gr.scalar c
  have h : ValidChartEqual f g := hf
  have hd : C.D g=0 := by rw [C.D_flat hC]; funext n labels w; simp [g,Gr.d_const]
  rw [←hd]
  exact h.D C hdep (fun _ _ _ _ _=>rfl) hsm (fun _ _=>Gr.GCD.const _)

theorem flat_DK_translated_zero (R : RegularPathConnection G) (u : ℝ≥0) (hu : 1≤(u:ℝ))
    (f : TestForm G) (g k : G) :
    let C := R.connection ⟨0,by norm_num⟩
    ValidChartEqual (C.D (translationOperator k (C.K u (translationOperator g f.charts)))) 0 := by
  let τ : Set.Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  let C := R.connection τ
  have hC : FlatChart C := R.flat
  have h0 : ChartConstantValue (C.K u (translationOperator g f.charts)) (flatConstantEval f g⁻¹) :=
    fun _ labels v hv=>C.K_flat_translated_constant hC u hu f g labels v hv
  have hf : FiniteChartFamily f.charts := ⟨f.finiteAxes,f.finiteDependence⟩
  have hg : FiniteChartFamily (C.K u (translationOperator g f.charts)) :=
    (hf.translation _ g).interval R τ _ .K u
  exact (h0.translation k).differential C hC ((hg.translation _ k).2)
    (fun n labels=>C.K_smooth u _ (fun i b=>f.smooth i _) n _)

theorem flat_KD_translated_zero (R : RegularPathConnection G) (u : ℝ≥0) (hu : 1≤(u:ℝ))
    (f : TestForm G) (g : G) :
    let C := R.connection ⟨0,by norm_num⟩
    ValidChartEqual (C.K u (C.D (translationOperator g f.charts))) 0 := by
  let τ : Set.Icc (0:ℝ) 1 := ⟨0,by norm_num⟩
  let C := R.connection τ
  have hC : FlatChart C := R.flat
  have hh := C.DK_commutator u (translationOperator g f.charts) (fun n labels=>f.smooth n _)
  rw [C.L_flat hC,neg_zero,sub_eq_zero] at hh
  change ValidChartEqual (C.K u (C.D (translationOperator g f.charts))) 0
  rw [←hh]
  simpa only [translationOperator_one] using flat_DK_translated_zero R u hu f g 1

theorem ChartConnection.K_chartConstantValue (C : ChartConnection G) (hC : FlatChart C)
    (u : ℝ≥0) {f : ChartFamily G} {c : ℝ} (hf : ChartConstantValue f c) :
    ChartConstantValue (C.K u f) c := by
  intro n labels v hv
  let z := Fin.snoc (α := fun _=>ℝ) (fun i : Fin n=>v i-(u:ℝ)) (-(u:ℝ))
  have hz : validCutCoordinates z := by
    constructor
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => rfl
        | cast i => simpa [z] using hv.2 i
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
        | cast i => simpa [z] using hv.1 (by simpa using hij : i≤j)
    · intro i
      have hu : 0≤(u:ℝ) := u.2
      induction i using Fin.lastCases with
      | last => simp [z]
      | cast i => simpa [z] using sub_nonpos.mpr ((hv.2 i).trans hu)
  have hc : C.coeff (n+1) (Fin.snoc labels 1)=fun _ _=>0 := by
    funext w i
    exact hC _ _ _ _
  have hw (w : ℤ→ℝ) : transportWeight n (pulledConnectionCoeff (chartAxes n) n (fun _ _=>0)) w=1 := by
    simp [transportWeight,logarithmicTransport,pulledConnectionCoeff,timeIntegral]
  unfold ChartConnection.K evalAtTime weightedK weightedPullback
  rw [hc]
  change Gr.omitAxis n (transportWeight n (pulledConnectionCoeff (chartAxes n) n (fun _ _=>0)) _ • _) = _
  rw [hw,one_smul]
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply,moveCuts_cutCoordinates_append]
  change Gr.omitAxis n (Gr.omitAxis n (f (n+1) (Fin.snoc labels 1) (cutCoordinates z))+
    Gr.dv n * Gr.omitAxis n (-Gr.interior (insert (n:ℤ) (chartAxes n))
      (f (n+1) (Fin.snoc labels 1) (cutCoordinates z))))=_
  rw [hf _ _ _ hz]
  ext I
  by_cases hI : (n:ℤ)∈I
  · simp [Gr.omitAxis_apply,hI,Gr.scalar_apply,Finset.ne_empty_of_mem hI]
  · simp [Gr.omitAxis_apply,hI,Gr.dv_mul_apply,Gr.interior_apply,Gr.scalar_apply]

def flatEvalLeft (x : ChartTestValue G) (g : G) : ℝ :=
  if x.monomial=∅ then flatConstantEval x.form g else 0

theorem flatEvalLeft_eq_ofPath {H : Type*} [SeminormedGroup H] (x : ChartTestValue H) (g : H) :
    flatEvalLeft x g = if x.monomial=∅ then (constantRow g).eval x.form.charts else 0 := by
  classical
  unfold flatEvalLeft flatConstantEval
  split_ifs
  · rfl
  · rfl

theorem flatEvalLeft_bounded (x : ChartTestValue G) : ∃ M : ℝ, 0≤M ∧ ∀ g, ‖flatEvalLeft x g‖≤M := by
  obtain ⟨M,hM,h⟩ := x.form.coordinateBound 0
  refine ⟨M,hM,fun g=>?_⟩
  unfold flatEvalLeft
  split_ifs
  · simpa [flatConstantEval,Real.norm_eq_abs,formCoordinateDerivs] using
      h 0 (fun _=>g) Fin.elim0 ⟨fun i=>i.elim0,fun i=>i.elim0⟩ ∅ [] rfl
  · simpa using hM

open Novikov.IntegratedWords Novikov.Formal

def flatRemainderScalar (s : Side) (a b : G) (x y : ChartTestValue G) : ℝ :=
  match s with
  | .x => flatEvalLeft x b⁻¹ * y.evaluate (translationOperator (a*b)⁻¹ y.form.charts)
  | .y => x.evaluate (translationOperator (a*b) x.form.charts) * flatEvalLeft y a

theorem wordScalar_flatRemainder (C : ChartConnection G) (hC : FlatChart C) (s : Side)
    (u : Times 1) (hu : 1 ≤ u 0) (g : Fin 2→G) (x y : ChartTestValue G) :
    wordScalar C [⟨.K,s⟩] u g x y=flatRemainderScalar s (g 0) (g 1) x y := by
  let t := Real.toNNReal (u 0)
  have ht : 1 ≤ (t:ℝ) := by simpa [t,Real.toNNReal_of_nonneg (zero_le_one.trans hu)] using hu
  have hword : expandWord (timeAssignment [⟨.K,s⟩] u) g =
      [.translation (g 0),.letter (.interval .K s t),.translation (g 1)] := by
    simp [expandWord,timeAssignment,timeAssignmentAux,expandWordAux,t]
  unfold wordScalar
  rw [hword]
  cases s
  · change x.evaluate (translationOperator (g 0) (C.K t (translationOperator (g 1) x.form.charts))) *
      y.evaluate (translationOperator (g 1)⁻¹ (translationOperator (g 0)⁻¹ y.form.charts)) = _
    rw [translationOperator_mul,←mul_inv_rev]
    unfold flatRemainderScalar flatEvalLeft
    have hf := C.K_flat_translated_constant hC t ht x.form (g 1) (fun i=>(g 0)⁻¹*x.labels i) x.v x.valid
    change (C.K t (translationOperator (g 1) x.form.charts) x.n (fun i=>(g 0)⁻¹*x.labels i) (cutCoordinates x.v)) x.monomial * _=_
    rw [hf,Gr.scalar_apply]
  · change x.evaluate (translationOperator (g 0) (translationOperator (g 1) x.form.charts)) *
      y.evaluate (translationOperator (g 1)⁻¹ (C.K t (translationOperator (g 0)⁻¹ y.form.charts))) = _
    rw [translationOperator_mul]
    unfold flatRemainderScalar flatEvalLeft
    have hf := C.K_flat_translated_constant hC t ht y.form (g 0)⁻¹
      (fun i=>((g 1)⁻¹)⁻¹*y.labels i) y.v y.valid
    change _*(C.K t (translationOperator (g 0)⁻¹ y.form.charts) y.n
      (fun i=>((g 1)⁻¹)⁻¹*y.labels i) (cutCoordinates y.v)) y.monomial=_
    rw [hf,Gr.scalar_apply,inv_inv]

theorem integral_neg_cutoff_derivative : (∫ t in Ici (0:ℝ), -deriv cutoff t)=1 := by
  have h := cutoff_integration_by_parts_Ici (fun _ : ℝ=>(1:ℝ)) contDiff_const 0 le_rfl
  simp [smul_eq_mul] at h
  rw [integral_neg]
  have hcut : cutoff 0=1 := cutoff_one (by norm_num)
  linarith

theorem totalTime_one (u : Times 1) : totalTime u=u 0 := by
  unfold totalTime
  exact Fin.sum_univ_one u


theorem integral_orthant_one_eq (F : ℝ→ℝ) :
    (∫ u in orthant 1, F (u 0))=∫ t in Ici (0:ℝ),F t := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hμ : (volume : Measure (Times 1)).restrict (orthant 1) =
      Measure.pi (fun _ : Fin 1 => μ) := orthant_measure 1
  have he : MeasurePreserving e ((volume : Measure (Times 1)).restrict (orthant 1)) μ :=
    hμ.symm ▸ measurePreserving_funUnique μ (Fin 1)
  have h := he.integral_comp' F
  simpa only [e,Function.comp_apply,MeasurableEquiv.funUnique_apply,
    Subsingleton.elim (default : Fin 1) (0 : Fin 1)] using h

def flatRemainderTerm (s : Side) : IntegratedWord 1 :=
  ⟨[⟨.K,s⟩],rfl,fun u=>-deriv cutoff (totalTime u)⟩

theorem flatRemainderTerm_integral (C : ChartConnection G) (hC : FlatChart C) (s : Side)
    (g : Fin 2→G) (x y : ChartTestValue G) :
    (∫ u in orthant 1, (flatRemainderTerm s).multiplier u * wordScalar C [⟨.K,s⟩] u g x y)=
      flatRemainderScalar s (g 0) (g 1) x y := by
  have h : ∀ u : Times 1, (flatRemainderTerm s).multiplier u * wordScalar C [⟨.K,s⟩] u g x y =
      (-deriv cutoff (u 0))*flatRemainderScalar s (g 0) (g 1) x y := by
    intro u
    simp only [flatRemainderTerm,totalTime_one]
    by_cases hu : 1 ≤ u 0
    · rw [wordScalar_flatRemainder C hC s u hu]
    · have h := cutoff_deriv_zero_of_lt (lt_of_not_ge hu |>.trans (by norm_num))
      rw [h,neg_zero,zero_mul,zero_mul]
  simp_rw [h]
  rw [integral_orthant_one_eq (fun t=>-deriv cutoff t * flatRemainderScalar s (g 0) (g 1) x y),
    integral_mul_const,integral_neg_cutoff_derivative,one_mul]

def flatRemainderProductTerm : IntegratedWord 2 :=
  concatWord (flatRemainderTerm .y) (flatRemainderTerm .x)

theorem wordScalar_flatRemainderProduct (C : ChartConnection G) (hC : FlatChart C)
    (u : Times 2) (hu₀ : 1 ≤ u 0) (hu₁ : 1 ≤ u 1) (g : Fin 3→G)
    (x y : ChartTestValue G) :
    wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩] u g x y=flatEvalLeft x (g 2)⁻¹ * flatEvalLeft y (g 0) := by
  let t₀ := Real.toNNReal (u 0)
  let t₁ := Real.toNNReal (u 1)
  have ht₀ : 1 ≤ (t₀:ℝ) := by simpa [t₀,Real.toNNReal_of_nonneg (zero_le_one.trans hu₀)] using hu₀
  have ht₁ : 1 ≤ (t₁:ℝ) := by simpa [t₁,Real.toNNReal_of_nonneg (zero_le_one.trans hu₁)] using hu₁
  have hword : expandWord (timeAssignment [⟨.K,.y⟩,⟨.K,.x⟩] u) g =
      [.translation (g 0),.letter (.interval .K .y t₀),.translation (g 1),
        .letter (.interval .K .x t₁),.translation (g 2)] := by
    simp [expandWord,timeAssignment,timeAssignmentAux,expandWordAux,t₀,t₁]
  unfold wordScalar
  rw [hword]
  change x.evaluate (translationOperator (g 0) (translationOperator (g 1)
      (C.K t₁ (translationOperator (g 2) x.form.charts)))) *
    y.evaluate (translationOperator (g 2)⁻¹ (translationOperator (g 1)⁻¹
      (C.K t₀ (translationOperator (g 0)⁻¹ y.form.charts))))=_
  rw [translationOperator_mul,translationOperator_mul]
  unfold flatEvalLeft
  have hx := C.K_flat_translated_constant hC t₁ ht₁ x.form (g 2)
    (fun i=>(g 0*g 1)⁻¹*x.labels i) x.v x.valid
  have hy := C.K_flat_translated_constant hC t₀ ht₀ y.form (g 0)⁻¹
    (fun i=>((g 2)⁻¹*(g 1)⁻¹)⁻¹*y.labels i) y.v y.valid
  change (C.K t₁ (translationOperator (g 2) x.form.charts) x.n
      (fun i=>(g 0*g 1)⁻¹*x.labels i) (cutCoordinates x.v)) x.monomial *
    (C.K t₀ (translationOperator (g 0)⁻¹ y.form.charts) y.n
      (fun i=>((g 2)⁻¹*(g 1)⁻¹)⁻¹*y.labels i) (cutCoordinates y.v)) y.monomial=_
  rw [hx,hy,Gr.scalar_apply,Gr.scalar_apply,inv_inv]

theorem integral_orthant_two_mul (f h : ℝ→ℝ) :
    (∫ u in orthant 2, f (u 0)*h (u 1)) =
      (∫ t in Ici (0:ℝ),f t)*(∫ t in Ici (0:ℝ),h t) := by
  let μ : Measure ℝ := volume.restrict (Ici 0)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2=>ℝ) (0:Fin 2)
  have hμ₁ : (volume : Measure (Times 1)).restrict (orthant 1) =
      Measure.pi (fun _ : Fin 1 => μ) := orthant_measure 1
  have hμ₂ : (volume : Measure (Times 2)).restrict (orthant 2) =
      Measure.pi (fun _ : Fin 2 => μ) := orthant_measure 2
  have he : MeasurePreserving e ((volume : Measure (Times 2)).restrict (orthant 2))
      (μ.prod ((volume : Measure (Times 1)).restrict (orthant 1))) :=
    hμ₂.symm ▸ hμ₁.symm ▸ measurePreserving_piFinSuccAbove (fun _ : Fin 2=>μ) (0:Fin 2)
  have hh := he.integral_comp' (fun z : ℝ×Times 1=>f z.1*h (z.2 0))
  have hform : (fun z : Times 2=>f (e z).1*h ((e z).2 0))=fun z=>f (z 0)*h (z 1) := by
    funext z
    rfl
  change (∫ z in orthant 2, f (e z).1*h ((e z).2 0))=
    ∫ z, f z.1*h (z.2 0) ∂(μ.prod (volume.restrict (orthant 1))) at hh
  rw [←hform,hh,integral_prod_mul f (fun z : Times 1=>h (z 0)),integral_orthant_one_eq]

theorem flatRemainderProductTerm_multiplier (u : Times 2) :
    flatRemainderProductTerm.multiplier u=(-deriv cutoff (u 0))*(-deriv cutoff (u 1)) := by
  simp only [flatRemainderProductTerm,concatWord,flatRemainderTerm,totalTime_one]
  rfl

theorem flatRemainderProductTerm_integral (C : ChartConnection G) (hC : FlatChart C)
    (g : Fin 3→G) (x y : ChartTestValue G) :
    (∫ u in orthant 2, flatRemainderProductTerm.multiplier u *
      wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩] u g x y)=flatEvalLeft x (g 2)⁻¹ * flatEvalLeft y (g 0) := by
  have h (u : Times 2) : flatRemainderProductTerm.multiplier u *
      wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩] u g x y=
      ((-deriv cutoff (u 0))*(-deriv cutoff (u 1)))*(flatEvalLeft x (g 2)⁻¹ * flatEvalLeft y (g 0)) := by
    rw [flatRemainderProductTerm_multiplier]
    by_cases hu₀ : 1 ≤ u 0
    · by_cases hu₁ : 1 ≤ u 1
      · rw [wordScalar_flatRemainderProduct C hC u hu₀ hu₁]
      · have h := cutoff_deriv_zero_of_lt (lt_of_not_ge hu₁ |>.trans (by norm_num))
        simp [h]
    · have h := cutoff_deriv_zero_of_lt (lt_of_not_ge hu₀ |>.trans (by norm_num))
      simp [h]
  simp_rw [h]
  rw [integral_mul_const,integral_orthant_two_mul (fun t=>-deriv cutoff t) (fun t=>-deriv cutoff t),
    integral_neg_cutoff_derivative,one_mul,one_mul]

def flatRemainderSquareTerm : IntegratedWord 4 :=
  concatWord flatRemainderProductTerm flatRemainderProductTerm

theorem flatRemainderSquareTerm_multiplier (u : Times 4) :
    flatRemainderSquareTerm.multiplier u=∏ i : Fin 4, -deriv cutoff (u i) := by
  simp only [flatRemainderSquareTerm,concatWord,flatRemainderProductTerm_multiplier,Fin.prod_univ_succ,
    Fin.prod_univ_zero,frontTimes,backTimes]
  change (-deriv cutoff (u 0))*(-deriv cutoff (u 1))*
    ((-deriv cutoff (u 2))*(-deriv cutoff (u 3))) =
    (-deriv cutoff (u 0))*((-deriv cutoff (u 1))*
      ((-deriv cutoff (u 2))*((-deriv cutoff (u 3))*1)))
  ring

theorem integral_orthant_neg_cutoff_prod (k : ℕ) :
    (∫ u in orthant k, ∏ i : Fin k, -deriv cutoff (u i))=1 := by
  rw [orthant_measure]
  calc
    _ = (∫ s in Ici (0:ℝ), -deriv cutoff s) ^ Fintype.card (Fin k) :=
      integral_fintype_prod_eq_pow (μ := (volume : Measure ℝ).restrict (Ici 0))
        (fun s : ℝ=>-deriv cutoff s)
    _ = 1 := by rw [integral_neg_cutoff_derivative,one_pow]

theorem wordScalar_flatRemainderSquare (C : ChartConnection G) (hC : FlatChart C)
    (u : Times 4) (hu : ∀ i, 1≤u i) (g : Fin 5→G) (x y : ChartTestValue G) :
    wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩,⟨.K,.y⟩,⟨.K,.x⟩] u g x y=
      flatEvalLeft x (g 4)⁻¹ * flatEvalLeft y (g 0) := by
  let t (i : Fin 4) := Real.toNNReal (u i)
  have ht (i : Fin 4) : 1 ≤ (t i:ℝ) := by
    simpa [t,Real.toNNReal_of_nonneg (zero_le_one.trans (hu i))] using hu i
  have hword : expandWord (timeAssignment [⟨.K,.y⟩,⟨.K,.x⟩,⟨.K,.y⟩,⟨.K,.x⟩] u) g =
      [.translation (g 0),.letter (.interval .K .y (t 0)),.translation (g 1),
        .letter (.interval .K .x (t 1)),.translation (g 2),.letter (.interval .K .y (t 2)),
        .translation (g 3),.letter (.interval .K .x (t 3)),.translation (g 4)] := by
    simp [expandWord,timeAssignment,timeAssignmentAux,expandWordAux,t]
  unfold wordScalar
  rw [hword]
  let Fx := C.K (t 3) (translationOperator (g 4) x.form.charts)
  let Fy := C.K (t 0) (translationOperator (g 0)⁻¹ y.form.charts)
  have hx : ChartConstantValue Fx (flatConstantEval x.form (g 4)⁻¹) :=
    fun _ labels v hv=>C.K_flat_translated_constant hC _ (ht 3) _ _ labels v hv
  have hy : ChartConstantValue Fy (flatConstantEval y.form (g 0)) := by
    intro n labels v hv
    simpa only [inv_inv] using C.K_flat_translated_constant hC _ (ht 0) y.form (g 0)⁻¹ labels v hv
  have hx' := ((C.K_chartConstantValue hC (t 1) ((hx.translation (g 3)).translation (g 2))).translation
    (g 1)).translation (g 0)
  have hy' := ((C.K_chartConstantValue hC (t 2) ((hy.translation (g 1)⁻¹).translation (g 2)⁻¹)).translation
    (g 3)⁻¹).translation (g 4)⁻¹
  change x.evaluate (translationOperator (g 0) (translationOperator (g 1)
      (C.K (t 1) (translationOperator (g 2) (translationOperator (g 3) Fx))))) *
    y.evaluate (translationOperator (g 4)⁻¹ (translationOperator (g 3)⁻¹
      (C.K (t 2) (translationOperator (g 2)⁻¹ (translationOperator (g 1)⁻¹ Fy))))) = _
  unfold ChartTestValue.evaluate
  rw [hx' _ _ _ x.valid,hy' _ _ _ y.valid]
  rfl

theorem flatRemainderSquareTerm_integral (C : ChartConnection G) (hC : FlatChart C)
    (g : Fin 5→G) (x y : ChartTestValue G) :
    (∫ u in orthant 4, flatRemainderSquareTerm.multiplier u *
      wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩,⟨.K,.y⟩,⟨.K,.x⟩] u g x y)=
      flatEvalLeft x (g 4)⁻¹*flatEvalLeft y (g 0) := by
  have h (u : Times 4) : flatRemainderSquareTerm.multiplier u *
      wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩,⟨.K,.y⟩,⟨.K,.x⟩] u g x y=
      (∏ i : Fin 4,-deriv cutoff (u i))*(flatEvalLeft x (g 4)⁻¹*flatEvalLeft y (g 0)) := by
    rw [flatRemainderSquareTerm_multiplier]
    by_cases hu : ∀ i,1≤u i
    · rw [wordScalar_flatRemainderSquare C hC u hu]
    · push Not at hu
      obtain ⟨i,hi⟩ := hu
      have hz : (-deriv cutoff (u i))=0 := by
        rw [cutoff_deriv_zero_of_lt (hi.trans (by norm_num)),neg_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,zero_mul,zero_mul]
  simp_rw [h]
  rw [integral_mul_const,integral_orthant_neg_cutoff_prod,one_mul]


section Coefficients

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem wordFiber_flatRemainder (C : ChartConnection G) (hC : FlatChart C)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : Side)
    (g : Fin 2→G) (x y : ChartTestValue G) (h : G) :
    wordFiber C α p (flatRemainderTerm s) g x y h =
      (flatRemainderScalar s (g 0) (g 1) x y : ℂ) •
        coefficientAt α p [g 0,g 1] h := by
  rw [wordFiber_eq,show List.ofFn g=[g 0,g 1] by simp [List.ofFn_succ]]
  change ((↑(∫ u in orthant 1, (flatRemainderTerm s).multiplier u * wordScalar C [⟨.K,s⟩] u g x y) : ℂ) • _)=_
  rw [flatRemainderTerm_integral C hC]

theorem wordFiber_flatRemainderProduct (C : ChartConnection G) (hC : FlatChart C)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (g : Fin 3→G) (x y : ChartTestValue G) (h : G) :
    wordFiber C α p flatRemainderProductTerm g x y h =
      ((flatEvalLeft x (g 2)⁻¹ * flatEvalLeft y (g 0) : ℝ) : ℂ) •
        coefficientAt α p [g 0,g 1,g 2] h := by
  rw [wordFiber_eq,show List.ofFn g=[g 0,g 1,g 2] by simp [List.ofFn_succ]]
  change ((↑(∫ u in orthant 2, flatRemainderProductTerm.multiplier u *
    wordScalar C [⟨.K,.y⟩,⟨.K,.x⟩] u g x y) : ℂ) • _)=_
  rw [flatRemainderProductTerm_integral C hC]

theorem remainderSideRaw_one (s : Side) : remainderSideRaw s 1=[flatRemainderTerm s] := by
  simp [remainderSideRaw,intervalCutoffRaw,flatRemainderTerm,iteratedDeriv_one]

theorem remainderSideRaw_other (s : Side) {m : ℕ} (hm : m≠1) :
    remainderSideRaw s m=[] := by
  simp [remainderSideRaw,intervalCutoffRaw,hm]

private theorem flatMap_eq_oneBranch {ι β : Type*} {L : List ι} {i : ι}
    (hn : L.Nodup) (hi : i∈L) (f : ι→List β)
    (hf : ∀ j∈L,j≠i→f j=[]) : L.flatMap f=f i := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    have hnod := List.nodup_cons.mp hn
    by_cases h : j=i
    · subst j
      rw [List.flatMap_cons,List.flatMap_eq_nil_iff.mpr (fun j hj=>
        hf j (List.mem_cons_of_mem _ hj) (fun he=>hnod.1 (he ▸ hj))),List.append_nil]
    · have hi' : i∈L := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      rw [List.flatMap_cons,hf j (by simp) h,List.nil_append]
      exact ih hnod.2 hi' fun k hk=>hf k (List.mem_cons_of_mem _ hk)

theorem mulRaw_singleSupport {a b : RawSeries} {j k : ℕ}
    (q : IntegratedWord j) (r : IntegratedWord k)
    (ha : a j=[q]) (hb : b k=[r])
    (ha' : ∀ i≠j,a i=[]) (hb' : ∀ i≠k,b i=[]) :
    mulRaw a b (j+k)=[concatWord q r] ∧ ∀ m≠j+k,mulRaw a b m=[] := by
  constructor
  · unfold mulRaw
    let L := (Finset.HasAntidiagonal.antidiagonal (j+k)).toList
    let z : {p // p ∈ L} := ⟨(j,k),Finset.mem_toList.mpr (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)⟩
    rw [flatMap_eq_oneBranch (List.nodup_attach.mpr (Finset.nodup_toList _)) (List.mem_attach L z)]
    · simp [z,ha,hb,IntegratedWord.cast]
    · intro i _ hi
      have hn : i.1.1≠j ∨ i.1.2≠k := by
        by_contra! hh
        exact hi (Subtype.ext (Prod.ext hh.1 hh.2))
      rcases hn with hn|hn <;> simp [ha',hb',hn]
  · intro m hm
    unfold mulRaw
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    have hn : i.1.1≠j ∨ i.1.2≠k := by
      by_contra! hh
      apply hm
      simpa only [hh.1,hh.2] using
        (Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_toList.mp i.2)).symm
    rcases hn with hn|hn <;> simp [ha',hb',hn]

theorem remainderRaw_singleSupport : remainderRaw 2=[flatRemainderProductTerm] ∧
    ∀ m≠2,remainderRaw m=[] :=
  mulRaw_singleSupport _ _ (remainderSideRaw_one .y) (remainderSideRaw_one .x)
    (fun _ h=>remainderSideRaw_other .y h) (fun _ h=>remainderSideRaw_other .x h)

theorem remainderSquareRaw_singleSupport :
    mulRaw remainderRaw remainderRaw 4=[flatRemainderSquareTerm] ∧
      ∀ m≠4,mulRaw remainderRaw remainderRaw m=[] :=
  mulRaw_singleSupport _ _ remainderRaw_singleSupport.1 remainderRaw_singleSupport.1
    remainderRaw_singleSupport.2 remainderRaw_singleSupport.2

omit [CompleteSpace A] in
theorem evaluateRemainderSideRaw (C : ChartConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : Side)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p (remainderSideRaw s) x y h =
      evaluateIntegratedWord C α p (flatRemainderTerm s) x y h := by
  unfold evaluateSeries
  rw [tsum_eq_single 1]
  · simp [remainderSideRaw_one]
  · intro m hm
    simp [remainderSideRaw_other s hm]

omit [CompleteSpace A] in
theorem evaluateRemainderRaw (C : ChartConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p remainderRaw x y h =
      evaluateIntegratedWord C α p flatRemainderProductTerm x y h := by
  unfold evaluateSeries
  rw [tsum_eq_single 2]
  · simp [remainderRaw_singleSupport.1]
  · intro m hm
    simp [remainderRaw_singleSupport.2 m hm]


def flatParameter : Set.Icc (0:ℝ) 1 := ⟨0,by norm_num⟩

section Countable

variable [Countable G]

theorem evaluateFlatRemainderTerm (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (s : Side)
    (x y : ChartTestValue G) (h : G) :
    evaluateIntegratedWord (R.connection flatParameter) α p (flatRemainderTerm s) x y h =
      ∑' ab : G×G,(flatRemainderScalar s ab.1 ab.2 x y : ℂ) •
        coefficientAt α p [ab.1,ab.2] h := by
  have hC : FlatChart (R.connection flatParameter) := R.flat
  have hrew := (wordFiber_noDifferential_summable R flatParameter α p (flatRemainderTerm s)
    x y h (by simp [flatRemainderTerm,noDifferentialWord]) 7 (by norm_num)
    (by
      simp only [flatRemainderTerm,totalTime_one]
      exact (((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_apply 0)).neg).continuousOn)
    (by intro u _ hu; simp [flatRemainderTerm,cutoff_deriv_zero_of_gt hu])).2
  rw [hrew]
  simp_rw [wordFiber_flatRemainder _ hC]
  let e : (Fin 2→G) ≃ (G×G) :=
    { toFun := fun g=>(g 0,g 1)
      invFun := fun g=> ![g.1,g.2]
      left_inv := by intro g; funext i; fin_cases i <;> rfl
      right_inv := by intro g; rfl }
  exact e.tsum_eq (fun ab : G×G=>(flatRemainderScalar s ab.1 ab.2 x y : ℂ) • coefficientAt α p [ab.1,ab.2] h)

theorem evaluateFlatRemainderProduct (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p remainderRaw x y h =
      ∑' abc : (G×G)×G, ((flatEvalLeft x abc.2⁻¹ * flatEvalLeft y abc.1.1 : ℝ) : ℂ) •
        coefficientAt α p [abc.1.1,abc.1.2,abc.2] h := by
  have hC : FlatChart (R.connection flatParameter) := R.flat
  have hrew := (wordFiber_noDifferential_summable R flatParameter α p flatRemainderProductTerm
    x y h (by simp [flatRemainderProductTerm,concatWord,flatRemainderTerm,noDifferentialWord]) 14
    (by norm_num)
    (by
      rw [show flatRemainderProductTerm.multiplier = fun u=>(-deriv cutoff (u 0))*(-deriv cutoff (u 1))
        from funext flatRemainderProductTerm_multiplier]
      exact ((((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_apply 0)).neg).mul
        (((cutoff_smooth.continuous_deriv (by simp)).comp (continuous_apply 1)).neg)).continuousOn)
    (by
      intro u _ hu
      rw [flatRemainderProductTerm_multiplier]
      rw [totalTime,Fin.sum_univ_two] at hu
      have hn : 7<u 0 ∨ 7<u 1 := by
        by_contra! hn
        linarith [hn.1,hn.2]
      rcases hn with hn|hn <;> simp [cutoff_deriv_zero_of_gt hn])).2
  rw [evaluateRemainderRaw,hrew]
  simp_rw [wordFiber_flatRemainderProduct _ hC]
  let e : (Fin 3→G) ≃ ((G×G)×G) :=
    { toFun := fun g=>((g 0,g 1),g 2)
      invFun := fun g=> ![g.1.1,g.1.2,g.2]
      left_inv := by intro g; funext i; fin_cases i <;> rfl
      right_inv := by intro g; rfl }
  exact e.tsum_eq (fun abc : (G×G)×G=>
    ((flatEvalLeft x abc.2⁻¹ * flatEvalLeft y abc.1.1 : ℝ) : ℂ) •
      coefficientAt α p [abc.1.1,abc.1.2,abc.2] h)

end Countable

def flatProjectionAtom (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (g : G) : Bost.CrossedProduct α := Bost.CrossedProduct.single g (p g)

theorem flatProjectionAtom_summable (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) :
    Summable fun g=>‖flatProjectionAtom α p g‖ := by
  simpa [flatProjectionAtom] using p.summable_norm

omit [CompleteSpace A] in
theorem flatProjectionAtom_prod (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l : List G) : (l.map (flatProjectionAtom α p)).prod =
      Bost.CrossedProduct.single (groupCoefficient α p l).1 (groupCoefficient α p l).2 := by
  induction l with
  | nil => simp [groupCoefficient,Bost.CrossedProduct.one_def]
  | cons g l ih =>
    have h := groupCoefficient_append α p [g] l
    rw [groupCoefficient_single] at h
    change groupCoefficient α p (g::l)=_ at h
    rw [List.map_cons,List.prod_cons,ih,flatProjectionAtom,Bost.CrossedProduct.single_mul_single,h]

omit [CompleteSpace A] in
theorem flatProjectionAtom_prod_apply (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (l : List G) (h : G) : ((l.map (flatProjectionAtom α p)).prod) h=coefficientAt α p l h := by
  classical
  rw [flatProjectionAtom_prod,coefficientAt]
  by_cases hh : (groupCoefficient α p l).1=h
  · simp [hh]
  · simp [hh,Bost.CrossedProduct.single_apply_of_ne (Ne.symm hh)]

theorem flatProjectionCoefficient_sum (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (hp : p*p=p) :
    (∑' g : G, p*flatProjectionAtom α p g⁻¹)=p := by
  have h := FlatConnection.flatCoefficient_sum (flatProjectionAtom α p)
    (flatProjectionAtom_summable α p)
  have he : (∑' g, flatProjectionAtom α p g)=p := p.hasSum_single.tsum_eq
  simp only [he,FlatConnection.flatCoefficient] at h
  exact h hp

theorem flatProjectionCoefficient_left (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (hp : p*p=p) (g : G) :
    p*(p*flatProjectionAtom α p g⁻¹)=p*flatProjectionAtom α p g⁻¹ := by
  rw [←mul_assoc,hp]

theorem flatProjectionTriple_summable (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) :
    Summable fun z : (G×G)×G=>
      ((flatEvalLeft x z.1.2⁻¹ * flatEvalLeft y z.1.1 : ℝ) : ℂ) •
        (flatProjectionAtom α p z.1.1 * flatProjectionAtom α p z.2 * flatProjectionAtom α p z.1.2) := by
  obtain ⟨M,hM,hx⟩ := flatEvalLeft_bounded x
  obtain ⟨N,hN,hy⟩ := flatEvalLeft_bounded y
  let a := flatProjectionAtom α p
  have ha := flatProjectionAtom_summable α p
  have hpair := ha.mul_of_nonneg ha (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  have htriple := hpair.mul_of_nonneg ha (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _=>norm_nonneg _)
  have hm : Summable fun z : (G×G)×G=> (M*N)*(‖a z.1.1‖*‖a z.1.2‖*‖a z.2‖) :=
    htriple.mul_left (M*N)
  refine hm.of_norm_bounded fun z=>?_
  rw [norm_smul,Complex.norm_real,norm_mul]
  refine mul_le_mul (mul_le_mul (hx _) (hy _) (norm_nonneg _) hM)
    ?_ (norm_nonneg _) (mul_nonneg hM hN)
  calc
    _ ≤ ‖a z.1.1‖*‖a z.2‖*‖a z.1.2‖ := norm_mul_le_of_le (norm_mul_le _ _) le_rfl
    _ = ‖a z.1.1‖*‖a z.1.2‖*‖a z.2‖ := by ring

theorem flatProjectionTriple_group (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) :
    (∑' z : (G×G)×G, ((flatEvalLeft x z.1.2⁻¹ * flatEvalLeft y z.1.1 : ℝ) : ℂ) •
        (flatProjectionAtom α p z.1.1 * flatProjectionAtom α p z.2 * flatProjectionAtom α p z.1.2)) =
      ∑' z : G×G, ((flatEvalLeft x z.2⁻¹ * flatEvalLeft y z.1 : ℝ) : ℂ) •
        (flatProjectionAtom α p z.1 * p * flatProjectionAtom α p z.2) := by
  let a := flatProjectionAtom α p
  have ha : Summable a := p.hasSum_single.summable
  have hsum : (∑' g,a g)=p := p.hasSum_single.tsum_eq
  rw [(flatProjectionTriple_summable α p x y).tsum_prod]
  apply tsum_congr
  intro z
  change (∑' g : G, ((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1 : ℝ):ℂ) •
    (a z.1*a g*a z.2))=((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1 : ℝ):ℂ) •
      (a z.1*p*a z.2)
  rw [((ha.mul_left (a z.1)).mul_right (a z.2)).tsum_const_smul,
    (ha.mul_left (a z.1)).tsum_mul_right,ha.tsum_mul_left,hsum]

private def finHeadTail (G : Type*) (n : ℕ) : (Fin (n+1)→G) ≃ G×(Fin n→G) where
  toFun g := (g 0,Fin.tail g)
  invFun z := Fin.cons z.1 z.2
  left_inv := Fin.cons_self_tail
  right_inv z := by simp

omit [Group G] in
theorem norm_listOfFn_prod_summable {B : Type*} [NormedRing B] (a : G→B)
    (ha : Summable (fun g=>‖a g‖)) (k : ℕ) :
    Summable fun g : Fin k→G=>‖(List.ofFn fun i=>a (g i)).prod‖ := by
  induction k with
  | zero => exact (hasSum_fintype _).summable
  | succ k ih =>
    have hs := ha.mul_norm ih
    have he := (finHeadTail G k).summable_iff.mpr hs
    simpa only [Function.comp_def,finHeadTail,Equiv.coe_fn_mk,List.ofFn_succ,List.prod_cons,Fin.tail] using he

omit [Group G] in
theorem listOfFn_prod_tsum {B : Type*} [NormedRing B] [CompleteSpace B] (a : G→B)
    (ha : Summable (fun g=>‖a g‖)) (k : ℕ) :
    (∑' g : Fin k→G,(List.ofFn fun i=>a (g i)).prod)=(∑' g,a g)^k := by
  induction k with
  | zero => simp [List.ofFn_zero]
  | succ k ih =>
    calc
      _ = ∑' z : G×(Fin k→G),a z.1*(List.ofFn fun i=>a (z.2 i)).prod := by
        simpa only [finHeadTail,Equiv.coe_fn_mk,List.ofFn_succ,List.prod_cons,Fin.tail] using
          (finHeadTail G k).tsum_eq (fun z=>a z.1*(List.ofFn fun i=>a (z.2 i)).prod)
      _ = (∑' g,a g)*(∑' g : Fin k→G,(List.ofFn fun i=>a (g i)).prod) :=
        (tsum_mul_tsum_of_summable_norm ha (norm_listOfFn_prod_summable a ha k)).symm
      _ = _ := by rw [ih,pow_succ']

theorem flatProjectionGroup_summable (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (k : ℕ) :
    Summable fun z : (G×G)×(Fin k→G)=>
      ((flatEvalLeft x z.1.2⁻¹*flatEvalLeft y z.1.1 : ℝ):ℂ) •
        (flatProjectionAtom α p z.1.1*(List.ofFn fun i=>flatProjectionAtom α p (z.2 i)).prod*
          flatProjectionAtom α p z.1.2) := by
  obtain ⟨M,hM,hx⟩ := flatEvalLeft_bounded x
  obtain ⟨N,hN,hy⟩ := flatEvalLeft_bounded y
  let a := flatProjectionAtom α p
  let b (g : Fin k→G) := (List.ofFn fun i=>a (g i)).prod
  have ha := flatProjectionAtom_summable α p
  have hb : Summable fun g=>‖b g‖ := norm_listOfFn_prod_summable a ha k
  have hpair := ha.mul_of_nonneg ha (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
  have htriple := hpair.mul_of_nonneg hb (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _=>norm_nonneg _)
  have hm : Summable fun z : (G×G)×(Fin k→G)=> (M*N)*(‖a z.1.1‖*‖a z.1.2‖*‖b z.2‖) :=
    htriple.mul_left (M*N)
  refine hm.of_norm_bounded fun z=>?_
  rw [norm_smul,Complex.norm_real,norm_mul]
  refine mul_le_mul (mul_le_mul (hx _) (hy _) (norm_nonneg _) hM)
    ?_ (norm_nonneg _) (mul_nonneg hM hN)
  calc
    _ ≤ ‖a z.1.1‖*‖b z.2‖*‖a z.1.2‖ := norm_mul_le_of_le (norm_mul_le _ _) le_rfl
    _ = ‖a z.1.1‖*‖a z.1.2‖*‖b z.2‖ := by ring

theorem flatProjectionGroup_tsum (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (k : ℕ) :
    (∑' z : (G×G)×(Fin k→G), ((flatEvalLeft x z.1.2⁻¹*flatEvalLeft y z.1.1 : ℝ):ℂ) •
        (flatProjectionAtom α p z.1.1*(List.ofFn fun i=>flatProjectionAtom α p (z.2 i)).prod*
          flatProjectionAtom α p z.1.2)) =
      ∑' z : G×G, ((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1 : ℝ):ℂ) •
        (flatProjectionAtom α p z.1*p^k*flatProjectionAtom α p z.2) := by
  let a := flatProjectionAtom α p
  let b (g : Fin k→G) := (List.ofFn fun i=>a (g i)).prod
  have ha := flatProjectionAtom_summable α p
  have hb : Summable b := (norm_listOfFn_prod_summable a ha k).of_norm
  have hsum : (∑' g,b g)=p^k := (listOfFn_prod_tsum a ha k).trans
    (congrArg (fun r : Bost.CrossedProduct α=>r^k) p.hasSum_single.tsum_eq)
  rw [(flatProjectionGroup_summable α p x y k).tsum_prod]
  apply tsum_congr
  intro z
  change (∑' g : Fin k→G, ((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1 : ℝ):ℂ) •
    (a z.1*b g*a z.2))=((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1 : ℝ):ℂ) •
      (a z.1*p^k*a z.2)
  rw [((hb.mul_left (a z.1)).mul_right (a z.2)).tsum_const_smul,
    (hb.mul_left (a z.1)).tsum_mul_right,hb.tsum_mul_left,hsum]

variable [Countable G] in
theorem evaluateFlatRemainderSquare_group (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (mulRaw remainderRaw remainderRaw) x y h =
      (∑' z : G×G, ((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1 : ℝ):ℂ) •
        (flatProjectionAtom α p z.1*p^3*flatProjectionAtom α p z.2)) h := by
  have heval : evaluateSeries (R.connection flatParameter) α p (mulRaw remainderRaw remainderRaw) x y h =
      evaluateIntegratedWord (R.connection flatParameter) α p flatRemainderSquareTerm x y h := by
    unfold evaluateSeries
    rw [tsum_eq_single 4]
    · simp [remainderSquareRaw_singleSupport.1]
    · intro m hm
      simp [remainderSquareRaw_singleSupport.2 m hm]
  have hs : ∀ u∈orthant 4,28<totalTime u→flatRemainderSquareTerm.multiplier u=0 := by
    intro u _ hu
    rw [flatRemainderSquareTerm_multiplier]
    have hi : ∃ i,7<u i := by
      by_contra! hi
      have hsum : totalTime u≤∑ _ : Fin 4,(7:ℝ) := Finset.sum_le_sum fun i _=>hi i
      norm_num at hsum
      exact (not_le_of_gt hu) hsum
    obtain ⟨i,hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [cutoff_deriv_zero_of_gt hi,neg_zero])
  have hcont : Continuous flatRemainderSquareTerm.multiplier := by
    rw [show flatRemainderSquareTerm.multiplier = fun u=>∏ i : Fin 4,-deriv cutoff (u i)
      from funext flatRemainderSquareTerm_multiplier]
    exact continuous_finsetProd _ (fun i _=>((cutoff_smooth.continuous_deriv (by simp)).comp
      (continuous_apply i)).neg)
  have hf : ∀ g : Fin 5→G, wordFiber (R.connection flatParameter) α p flatRemainderSquareTerm g x y h =
      ((flatEvalLeft x (g 4)⁻¹*flatEvalLeft y (g 0) : ℝ):ℂ) •
        coefficientAt α p (List.ofFn g) h := by
    intro g
    rw [wordFiber_eq]
    change ((↑(∫ u in orthant 4, flatRemainderSquareTerm.multiplier u *
      wordScalar (R.connection flatParameter) [⟨.K,.y⟩,⟨.K,.x⟩,⟨.K,.y⟩,⟨.K,.x⟩] u g x y) : ℂ) • _)=_
    have hC : FlatChart (R.connection flatParameter) := R.flat
    rw [flatRemainderSquareTerm_integral _ hC]
  have hrew := (wordFiber_noDifferential_summable R flatParameter α p flatRemainderSquareTerm
    x y h (by simp [flatRemainderSquareTerm,flatRemainderProductTerm,concatWord,
      flatRemainderTerm,noDifferentialWord]) 28 (by norm_num) hcont.continuousOn hs).2
  rw [heval,hrew,←flatProjectionGroup_tsum α p x y 3]
  let a := flatProjectionAtom α p
  let F (z : (G×G)×(Fin 3→G)) := ((flatEvalLeft x z.1.2⁻¹*flatEvalLeft y z.1.1 : ℝ):ℂ) •
    (a z.1.1*(List.ofFn fun i=>a (z.2 i)).prod*a z.1.2)
  let e : (Fin 5→G) ≃ (G×G)×(Fin 3→G) :=
    { toFun := fun g=>((g 0,g 4),![g 1,g 2,g 3])
      invFun := fun z=>![z.1.1,z.2 0,z.2 1,z.2 2,z.1.2]
      left_inv := by intro g; funext i; fin_cases i <;> rfl
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · funext i
          fin_cases i <;> rfl }
  change _=(∑' z,F z) h
  rw [show (∑' z,F z) h=∑' z,F z h from
    (flatProjectionGroup_summable α p x y 3).map_tsum (Bost.CrossedProduct.eval h)
      (Bost.CrossedProduct.eval h).continuous,←e.tsum_eq (fun z=>F z h)]
  apply tsum_congr
  intro g
  rw [hf,←flatProjectionAtom_prod_apply]
  change ((flatEvalLeft x (g 4)⁻¹*flatEvalLeft y (g 0) : ℝ):ℂ) •
      ((List.ofFn g).map a).prod h =
    ((flatEvalLeft x (g 4)⁻¹*flatEvalLeft y (g 0) : ℝ):ℂ) •
      (a (g 0)*(List.ofFn fun i : Fin 3=>a (![g 1,g 2,g 3] i)).prod*a (g 4)) h
  simp only [List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Matrix.cons_val_zero,Matrix.cons_val_succ,mul_one,mul_assoc]
  rfl

variable [Countable G] in
theorem evaluateFlatRemainderProduct_group (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p remainderRaw x y h =
      (∑' z : G×G, ((flatEvalLeft x z.2⁻¹ * flatEvalLeft y z.1 : ℝ) : ℂ) •
        (flatProjectionAtom α p z.1 * p * flatProjectionAtom α p z.2)) h := by
  let a := flatProjectionAtom α p
  let F (z : (G×G)×G) := ((flatEvalLeft x z.1.2⁻¹ * flatEvalLeft y z.1.1 : ℝ) : ℂ) •
    (a z.1.1*a z.2*a z.1.2)
  let e : (G×G)×G ≃ (G×G)×G :=
    ⟨fun z=>((z.1.1,z.2),z.1.2),fun z=>((z.1.1,z.2),z.1.2),fun _=>rfl,fun _=>rfl⟩
  rw [evaluateFlatRemainderProduct,←flatProjectionTriple_group]
  change _=(∑' z,F z) h
  rw [show (∑' z,F z) h=∑' z,F z h from
    (flatProjectionTriple_summable α p x y).map_tsum (Bost.CrossedProduct.eval h)
      (Bost.CrossedProduct.eval h).continuous]
  rw [←e.tsum_eq (fun z=>F z h)]
  apply tsum_congr
  intro z
  change ((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1.1 : ℝ):ℂ) •
      coefficientAt α p [z.1.1,z.1.2,z.2] h =
    ((flatEvalLeft x z.2⁻¹*flatEvalLeft y z.1.1 : ℝ):ℂ) • (a z.1.1*a z.1.2*a z.2) h
  have he := flatProjectionAtom_prod_apply α p [z.1.1,z.1.2,z.2] h
  simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←mul_assoc,a] using
    congrArg (fun w : A=>((flatEvalLeft x z.2⁻¹ * flatEvalLeft y z.1.1 : ℝ) : ℂ) • w) he.symm

section Star

variable [StarRing A] [CStarRing A]

theorem flatProjectionAtom_star (α : Bost.IsometricAction ℂ G A) [α.PreservesStar]
    (p : Bost.CrossedProduct α) (hp : star p=p) (g : G) :
    star (flatProjectionAtom α p g)=flatProjectionAtom α p g⁻¹ := by
  have h := congrArg (fun a : Bost.CrossedProduct α=>a g⁻¹) hp
  simp only [Bost.CrossedProduct.star_apply,inv_inv] at h
  change Bost.CrossedProduct.involution α (Bost.CrossedProduct.single g (p g)) = _
  rw [Bost.CrossedProduct.involution_single,h]
  rfl

variable [Countable G] in
theorem evaluateFlatRemainderProduct_coefficients (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) [α.PreservesStar] (p : Bost.CrossedProduct α)
    (hp : p*p=p) (hps : star p=p) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p remainderRaw x y h =
      (∑' z : G×G, ((flatEvalLeft x z.1 * flatEvalLeft y z.2 : ℝ) : ℂ) •
        (star (p*flatProjectionAtom α p z.2⁻¹)*(p*flatProjectionAtom α p z.1⁻¹))) h := by
  rw [evaluateFlatRemainderProduct_group]
  congr 1
  let e : G×G ≃ G×G := ⟨fun z=>(z.2,z.1⁻¹),fun z=>(z.2⁻¹,z.1),
    fun _=>by simp,fun _=>by simp⟩
  rw [←e.tsum_eq]
  apply tsum_congr
  intro z
  change ((flatEvalLeft x (z.1⁻¹)⁻¹*flatEvalLeft y z.2 : ℝ):ℂ) •
      (flatProjectionAtom α p z.2*p*flatProjectionAtom α p z.1⁻¹)=
    ((flatEvalLeft x z.1*flatEvalLeft y z.2 : ℝ):ℂ) •
      (star (p*flatProjectionAtom α p z.2⁻¹)*(p*flatProjectionAtom α p z.1⁻¹))
  rw [star_mul,flatProjectionAtom_star α p hps,hps,inv_inv,inv_inv]
  congr 1
  calc
    _ = flatProjectionAtom α p z.2*(p*p)*flatProjectionAtom α p z.1⁻¹ := by rw [hp]
    _ = _ := by simp [mul_assoc]

theorem flatProjectionAtom_sharp (α : Bost.IsometricAction ℂ G A) [α.PreservesStar]
    (J : A) (hJ : ∀ g,α g J=J) (p : Bost.CrossedProduct α)
    (hp : Sampling.sharp (Bost.CrossedProduct.single 1 J) p=p) (g : G) :
    Sampling.sharp (Bost.CrossedProduct.single 1 J) (flatProjectionAtom α p g)=
      flatProjectionAtom α p g⁻¹ := by
  let j : Bost.CrossedProduct α := Bost.CrossedProduct.single 1 J
  have h := congrArg (fun a : Bost.CrossedProduct α=>a g⁻¹) hp
  change (j*star p*j) g⁻¹=p g⁻¹ at h
  simp only [j,Bost.CrossedProduct.mul_single_apply,inv_one,mul_one,Bost.CrossedProduct.single_mul_apply,
    one_mul,α.one_apply,Bost.CrossedProduct.star_apply,inv_inv,hJ] at h
  change Bost.CrossedProduct.single 1 J *
    Bost.CrossedProduct.involution α (Bost.CrossedProduct.single g (p g)) *
    Bost.CrossedProduct.single 1 J = _
  rw [Bost.CrossedProduct.involution_single,Bost.CrossedProduct.single_mul_single,one_mul,α.one_apply,
    Bost.CrossedProduct.single_mul_single,mul_one,hJ,h]
  rfl

variable [Countable G] in
theorem evaluateFlatRemainderProduct_sharp_coefficients (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) [α.PreservesStar] (J : A) (hJ : J*J=1) (hfix : ∀ g,α g J=J)
    (p : Bost.CrossedProduct α) (hp : p*p=p) (hps : Sampling.sharp (Bost.CrossedProduct.single 1 J) p=p)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p remainderRaw x y h =
      (∑' z : G×G, ((flatEvalLeft x z.1 * flatEvalLeft y z.2 : ℝ) : ℂ) •
        (Sampling.sharp (Bost.CrossedProduct.single 1 J) (p*flatProjectionAtom α p z.2⁻¹)*
          (p*flatProjectionAtom α p z.1⁻¹))) h := by
  let j : Bost.CrossedProduct α := Bost.CrossedProduct.single 1 J
  have hj : j*j=1 := by
    unfold j
    rw [Bost.CrossedProduct.single_mul_single,one_mul,α.one_apply,hJ,Bost.CrossedProduct.one_def]
  have hm (a b : Bost.CrossedProduct α) : Sampling.sharp j (a*b)=Sampling.sharp j b*Sampling.sharp j a := by
    simp only [Sampling.sharp,star_mul]
    calc
      _ = j*(star b*(j*j)*star a)*j := by rw [hj,mul_one]
      _ = _ := by simp [mul_assoc]
  rw [evaluateFlatRemainderProduct_group]
  congr 1
  let e : G×G ≃ G×G := ⟨fun z=>(z.2,z.1⁻¹),fun z=>(z.2⁻¹,z.1),
    fun _=>by simp,fun _=>by simp⟩
  rw [←e.tsum_eq]
  apply tsum_congr
  intro z
  change ((flatEvalLeft x (z.1⁻¹)⁻¹*flatEvalLeft y z.2 : ℝ):ℂ) •
      (flatProjectionAtom α p z.2*p*flatProjectionAtom α p z.1⁻¹)=
    ((flatEvalLeft x z.1*flatEvalLeft y z.2 : ℝ):ℂ) •
      (Sampling.sharp j (p*flatProjectionAtom α p z.2⁻¹)*(p*flatProjectionAtom α p z.1⁻¹))
  have ha : Sampling.sharp j (flatProjectionAtom α p z.2⁻¹)=flatProjectionAtom α p (z.2⁻¹)⁻¹ :=
    flatProjectionAtom_sharp α J hfix p hps z.2⁻¹
  have hps' : Sampling.sharp j p=p := hps
  rw [hm,ha,hps',inv_inv,inv_inv]
  congr 1
  calc
    _ = flatProjectionAtom α p z.2*(p*p)*flatProjectionAtom α p z.1⁻¹ := by rw [hp]
    _ = _ := by simp [mul_assoc]

end Star

variable [Countable G] in
theorem evaluateFlatRemainderSide (R : RegularPathConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (s : Side) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (remainderSideRaw s) x y h =
      ∑' ab : G×G,(flatRemainderScalar s ab.1 ab.2 x y : ℂ) •
        (flatProjectionAtom α p ab.1*flatProjectionAtom α p ab.2) h := by
  rw [evaluateRemainderSideRaw,evaluateFlatRemainderTerm]
  apply tsum_congr
  intro ab
  have he := flatProjectionAtom_prod_apply α p [ab.1,ab.2] h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at he
  rw [he]

variable [Countable G] in
theorem evaluateFlatRemainder_zero_of_nonzero_degree (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (x y : ChartTestValue G) (h : G) (hm : x.monomial≠∅ ∨ y.monomial≠∅) :
    evaluateSeries (R.connection flatParameter) α p remainderRaw x y h=0 := by
  rw [evaluateFlatRemainderProduct]
  rcases hm with hm|hm <;> simp [flatEvalLeft,hm]

variable [Countable G] in
theorem evaluateFlatRemainder_idempotent (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (mulRaw remainderRaw remainderRaw) x y h =
      evaluateSeries (R.connection flatParameter) α p remainderRaw x y h := by
  rw [evaluateFlatRemainderSquare_group,evaluateFlatRemainderProduct_group]
  rw [show p^3=p by rw [pow_succ,pow_two,hp,hp]]

def flatHomotopyTerm (s : Side) : IntegratedWord 1 :=
  ⟨[⟨.H,s⟩],rfl,fun u=>-cutoff (totalTime u)⟩

def flatIdentityTerm : IntegratedWord 0 := ⟨[],rfl,fun _=>1⟩

private theorem flatWord_eq {m : ℕ} {q r : IntegratedWord m}
    (hw : q.word=r.word) (hm : q.multiplier=r.multiplier) : q=r := by
  cases q
  cases r
  cases hw
  cases hm
  rfl

omit [CompleteSpace A] in
theorem evaluateSeries_singleSupport (C : ChartConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) {m : ℕ} (a : RawSeries) (q : IntegratedWord m)
    (ha : a m=[q]) (ha' : ∀ j≠m,a j=[]) (x y : ChartTestValue G) (h : G) :
    evaluateSeries C α p a x y h=evaluateIntegratedWord C α p q x y h := by
  unfold evaluateSeries
  rw [tsum_eq_single m]
  · simp [ha]
  · intro j hj
    simp [ha' j hj]

theorem homotopySideRaw_singleSupport (s : Side) :
    homotopySideRaw s 1=[flatHomotopyTerm s] ∧ ∀ m≠1,homotopySideRaw s m=[] := by
  constructor
  · simp [homotopySideRaw,intervalCutoffRaw,flatHomotopyTerm]
  · intro m hm
    simp [homotopySideRaw,intervalCutoffRaw,hm]

theorem flatHomotopyTerm_coordDeriv (s : Side) (i : Fin 1) (u : Times 1) (hu : u∈orthant 1) :
    coordDeriv i (flatHomotopyTerm s).multiplier u=(flatRemainderTerm s).multiplier u := by
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  simp only [coordDeriv,flatHomotopyTerm,totalTime_one,Function.update_self,flatRemainderTerm]
  exact ((cutoff_smooth.differentiable (by simp) (u 0)).hasDerivAt.neg.hasDerivWithinAt).derivWithin
    ((uniqueDiffWithinAt_Ici (u 0)).mono (Ici_subset_Ici.mpr (hu 0)))

variable [Countable G] in
theorem evaluateFlatRemainder_contraction (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (hp : p*p=p)
    (s : Side) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (endpointRaw (homotopySideRaw s) s true) x y h +
      evaluateSeries (R.connection flatParameter) α p (endpointRaw (homotopySideRaw s) s false) x y h =
    evaluateSeries (R.connection flatParameter) α p oneRaw x y h -
      evaluateSeries (R.connection flatParameter) α p (remainderSideRaw s) x y h := by
  let C := R.connection flatParameter
  have hC : FlatChart C := R.flat
  let a : WordSlot := ⟨[],⟨.H,s⟩,[],1⟩
  let φ := (flatHomotopyTerm s).multiplier
  let i := intervalPosition a.leftWord a.rightWord a.letter rfl (rfl : wordIntervals [⟨.H,s⟩]=1)
  let Y : IntegratedWord 1 := ⟨[⟨.Y,s⟩],rfl,φ⟩
  let K : IntegratedWord 1 := ⟨[⟨.K,s⟩],rfl,coordDeriv i φ⟩
  let E : IntegratedWord 0 := ⟨[],rfl,fun v=>φ (i.insertNth 0 v)⟩
  have hφ : ContDiffOn ℝ ∞ φ (orthant 1) := by
    change ContDiffOn ℝ ∞ (fun u : Times 1=>-cutoff (totalTime u)) (orthant 1)
    simp only [totalTime_one]
    exact ((cutoff_smooth.comp (contDiff_apply ℝ (fun _ : Fin 1=>ℝ) 0)).neg.of_le (by simp)).contDiffOn
  have hSup : ∀ u∈orthant 1,7<totalTime u→φ u=0 := by
    intro u _ hu
    simp [φ,flatHomotopyTerm,cutoff_zero hu.le]
  have heval (l : Bool) : evaluateSeries C α p (endpointRaw (homotopySideRaw s) s l) x y h =
      evaluateIntegratedWord C α p (endpointWord (flatHomotopyTerm s) s l) x y h :=
    evaluateSeries_singleSupport C α p _ _
      (by simp [endpointRaw,(homotopySideRaw_singleSupport s).1])
      (by intro m hm; simp [endpointRaw,(homotopySideRaw_singleSupport s).2 m hm]) x y h
  have hP : evaluateSeries C α p oneRaw x y h=evaluateIntegratedWord C α p flatIdentityTerm x y h :=
    evaluateSeries_singleSupport C α p _ _ (by simp [oneRaw,flatIdentityTerm])
      (by intro m hm; simp [oneRaw,hm]) x y h
  have hE' : evaluateIntegratedWord C α p E x y h=-evaluateIntegratedWord C α p flatIdentityTerm x y h := by
    have hr : E={flatIdentityTerm with multiplier := fun _=>-1} := by
      refine flatWord_eq (by rfl) ?_
      funext v
      have hi : i=0 := Fin.eq_zero i
      have hcut : cutoff 0=1 := cutoff_one (by norm_num)
      simp [E,φ,flatHomotopyTerm,totalTime_one,hi,hcut]
    rw [hr]
    simp [evaluateIntegratedWord,flatIdentityTerm,neg_smul,integral_neg]
    rfl
  have hK : evaluateIntegratedWord C α p K x y h=
      evaluateIntegratedWord C α p (flatRemainderTerm s) x y h := by
    unfold evaluateIntegratedWord
    apply setIntegral_congr_fun (orthant_measurable 1)
    intro u hu
    have hm := flatHomotopyTerm_coordDeriv s i u hu
    change (↑(coordDeriv i φ u) : ℂ) • _ = (↑((flatRemainderTerm s).multiplier u) : ℂ) • _
    rw [hm]
    rfl
  have hY : evaluateIntegratedWord C α p Y x y h=0 :=
    evaluateIntegratedWord_flat_bad C hC α p Y ⟨⟨.Y,s⟩,by simp [Y],Or.inl rfl⟩ x y h
  have H := integratedSlotBracket_H R flatParameter α p hp a (ha := rfl) (hlen := rfl)
    φ 7 (by norm_num) hφ hSup x y h
  change evaluateIntegratedWord C α p (endpointWord (flatHomotopyTerm s) s true) x y h -
      (-1:ℝ) • evaluateIntegratedWord C α p (endpointWord (flatHomotopyTerm s) s false) x y h =
    evaluateIntegratedWord C α p Y x y h-evaluateIntegratedWord C α p E x y h-
      evaluateIntegratedWord C α p K x y h at H
  rw [hY,hE',hK,zero_sub,neg_neg,neg_one_smul,sub_neg_eq_add] at H
  change evaluateSeries C α p _ x y h+evaluateSeries C α p _ x y h=
    evaluateSeries C α p oneRaw x y h-evaluateSeries C α p _ x y h
  rw [heval,heval,hP,evaluateRemainderSideRaw]
  exact H

theorem wordScalar_flatRemainder_differential (R : RegularPathConnection G)
    (s : Side) (l : Bool) (u : Times 2) (hu₀ : 1≤u 0) (hu₁ : 1≤u 1) (g : Fin 3→G)
    (x y : ChartTestValue G) :
    wordScalar (R.connection flatParameter) (endpointWord flatRemainderProductTerm s l).word u g x y=0 := by
  let C := R.connection flatParameter
  let t₀ := Real.toNNReal (u 0)
  let t₁ := Real.toNNReal (u 1)
  have ht₀ : 1≤(t₀:ℝ) := by simpa [t₀,Real.toNNReal_of_nonneg (zero_le_one.trans hu₀)] using hu₀
  have ht₁ : 1≤(t₁:ℝ) := by simpa [t₁,Real.toNNReal_of_nonneg (zero_le_one.trans hu₁)] using hu₁
  let mid : List (ExpandedOperator G) := [.letter (.interval .K .y t₀),.translation (g 1),
    .letter (.interval .K .x t₁),.translation (g 2)]
  have hleft : expandWord (timeAssignment (endpointWord flatRemainderProductTerm s true).word u) g =
      .translation (g 0) :: .letter (.differential s) :: mid := by
    simp [endpointWord,flatRemainderProductTerm,flatRemainderTerm,concatWord,expandWord,timeAssignment,
      timeAssignmentAux,expandWordAux,t₀,t₁,mid]
  have hright : expandWord (timeAssignment (endpointWord flatRemainderProductTerm s false).word u) g =
      .translation (g 0) :: (mid++[.letter (.differential s)]) := by
    simp [endpointWord,flatRemainderProductTerm,flatRemainderTerm,concatWord,expandWord,timeAssignment,
      timeAssignmentAux,expandWordAux,t₀,t₁,mid]
  unfold wordScalar
  cases l
  · rw [hright]
    cases s
    · have hzero : ValidChartEqual (C.K t₁ (C.D (translationOperator (g 2) x.form.charts))) 0 :=
        flat_KD_translated_zero R t₁ ht₁ x.form (g 2)
      have h' := (hzero.translation (g 1)).translation (g 0) x.n x.labels x.v x.valid
      have hx : evaluateFirst C (.translation (g 0) :: (mid++[.letter (.differential .x)])) x.form.charts =
          translationOperator (g 0) (translationOperator (g 1) (C.K t₁ (C.D (translationOperator (g 2) x.form.charts)))) := by
        change translationOperator (g 0) (translationOperator (g 1)
          (C.K t₁ (translationOperator (g 2) (C.D x.form.charts)))) = _
        rw [translation_D_chart R flatParameter]
      change x.evaluate (evaluateFirst C (.translation (g 0) :: (mid++[.letter (.differential .x)]))
        x.form.charts) * _ = 0
      rw [hx]
      unfold ChartTestValue.evaluate
      rw [h']
      simp [translationOperator]
    · have hzero : ValidChartEqual (C.D (translationOperator ((g 2)⁻¹*(g 1)⁻¹)
        (C.K t₀ (translationOperator (g 0)⁻¹ y.form.charts)))) 0 :=
        flat_DK_translated_zero R t₀ ht₀ y.form (g 0)⁻¹ ((g 2)⁻¹*(g 1)⁻¹)
      have hy : evaluateSecond C (.translation (g 0) :: (mid++[.letter (.differential .y)])) y.form.charts =
          C.D (translationOperator ((g 2)⁻¹*(g 1)⁻¹) (C.K t₀ (translationOperator (g 0)⁻¹ y.form.charts))) := by
        change C.D (translationOperator (g 2)⁻¹ (translationOperator (g 1)⁻¹
          (C.K t₀ (translationOperator (g 0)⁻¹ y.form.charts)))) = _
        rw [translationOperator_mul]
      change _ * y.evaluate (evaluateSecond C (.translation (g 0) :: (mid++[.letter (.differential .y)]))
        y.form.charts) = 0
      rw [hy]
      unfold ChartTestValue.evaluate
      rw [hzero _ _ _ y.valid]
      simp
  · rw [hleft]
    cases s
    · have hzero : ValidChartEqual (C.D (translationOperator (g 1)
        (C.K t₁ (translationOperator (g 2) x.form.charts)))) 0 :=
        flat_DK_translated_zero R t₁ ht₁ x.form (g 2) (g 1)
      have h' := hzero.translation (g 0) x.n x.labels x.v x.valid
      change x.evaluate (translationOperator (g 0) (C.D (translationOperator (g 1)
        (C.K t₁ (translationOperator (g 2) x.form.charts))))) * _ = 0
      unfold ChartTestValue.evaluate
      rw [h']
      simp [translationOperator]
    · have hzero : ValidChartEqual (C.K t₀ (C.D (translationOperator (g 0)⁻¹ y.form.charts))) 0 :=
        flat_KD_translated_zero R t₀ ht₀ y.form (g 0)⁻¹
      have h' := (hzero.translation (g 1)⁻¹).translation (g 2)⁻¹ y.n y.labels y.v y.valid
      change _ * y.evaluate (translationOperator (g 2)⁻¹ (translationOperator (g 1)⁻¹
        (C.K t₀ (C.D (translationOperator (g 0)⁻¹ y.form.charts))))) = 0
      unfold ChartTestValue.evaluate
      rw [h']
      simp [translationOperator]

omit [CompleteSpace A] in
theorem evaluateFlatRemainder_differential_zero (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : Side) (l : Bool) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (endpointRaw remainderRaw s l) x y h = 0 := by
  rw [evaluateSeries_singleSupport _ _ _ _ (endpointWord flatRemainderProductTerm s l)
    (by simp [endpointRaw,remainderRaw_singleSupport.1])
    (by intro m hm; simp [endpointRaw,remainderRaw_singleSupport.2 m hm])]
  unfold evaluateIntegratedWord
  have hz (u : Times 2) : ((↑((endpointWord flatRemainderProductTerm s l).multiplier u) : ℂ) •
      ∑' g, evaluateTerm (R.connection flatParameter) α p (endpointWord flatRemainderProductTerm s l) u g x y h)=0 := by
    by_cases hu₀ : 1≤u 0
    · by_cases hu₁ : 1≤u 1
      · have hz' (g : Fin 3→G) :
            evaluateTerm (R.connection flatParameter) α p (endpointWord flatRemainderProductTerm s l) u g x y h=0 := by
          change (↑(wordScalar (R.connection flatParameter) (endpointWord flatRemainderProductTerm s l).word u g x y):ℂ) • _=0
          rw [wordScalar_flatRemainder_differential R s l u hu₀ hu₁,Complex.ofReal_zero,zero_smul]
        simp [hz']
      · simp [endpointWord,flatRemainderProductTerm_multiplier,
          cutoff_deriv_zero_of_lt ((lt_of_not_ge hu₁).trans (by norm_num))]
    · simp [endpointWord,flatRemainderProductTerm_multiplier,
        cutoff_deriv_zero_of_lt ((lt_of_not_ge hu₀).trans (by norm_num))]
  simp_rw [hz,integral_zero]

omit [CompleteSpace A] in
theorem evaluateFlatRemainder_sideDifferential_zero (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s : Side) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (mulRaw (sideDifferentialRaw s) remainderRaw) x y h=0 ∧
    evaluateSeries (R.connection flatParameter) α p (mulRaw remainderRaw (sideDifferentialRaw s)) x y h=0 := by
  rw [endpointRaw_leftMul,endpointRaw_rightMul]
  exact ⟨evaluateFlatRemainder_differential_zero R α p s true x y h,
    evaluateFlatRemainder_differential_zero R α p s false x y h⟩

variable [Countable G] in
theorem evaluateFlatHomotopy_cross_contraction (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (s t : Side) (hst : t≠s) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (mulRaw (sideDifferentialRaw t) (homotopySideRaw s)) x y h +
      evaluateSeries (R.connection flatParameter) α p (mulRaw (homotopySideRaw s) (sideDifferentialRaw t)) x y h = 0 := by
  rw [endpointRaw_leftMul,endpointRaw_rightMul]
  let C := R.connection flatParameter
  let a : WordSlot := ⟨[],⟨.H,s⟩,[],1⟩
  let φ := (flatHomotopyTerm s).multiplier
  have hφ : ContinuousOn φ (orthant 1) := by
    change ContinuousOn (fun u : Times 1=>-cutoff (totalTime u)) (orthant 1)
    simp only [totalTime_one]
    exact ((cutoff_smooth.continuous.comp (continuous_apply 0)).neg).continuousOn
  have hSup : ∀ u∈orthant 1,7<totalTime u→φ u=0 := by
    intro u _ hu
    simp [φ,flatHomotopyTerm,cutoff_zero hu.le]
  have heval (l : Bool) : evaluateSeries C α p (endpointRaw (homotopySideRaw s) t l) x y h =
      evaluateIntegratedWord C α p (endpointWord (flatHomotopyTerm s) t l) x y h :=
    evaluateSeries_singleSupport C α p _ _
      (by simp [endpointRaw,(homotopySideRaw_singleSupport s).1])
      (by intro m hm; simp [endpointRaw,(homotopySideRaw_singleSupport s).2 m hm]) x y h
  have H := integratedSlotBracket_zero R flatParameter α p t a (hlen := rfl)
    φ 7 (by norm_num) hφ hSup x y h (Or.inr hst)
  change evaluateIntegratedWord C α p (endpointWord (flatHomotopyTerm s) t true) x y h -
      (-1:ℝ) • evaluateIntegratedWord C α p (endpointWord (flatHomotopyTerm s) t false) x y h=0 at H
  rw [neg_one_smul,sub_neg_eq_add] at H
  change evaluateSeries C α p _ x y h+evaluateSeries C α p _ x y h=0
  rw [heval,heval]
  exact H

theorem evaluateFlatDifferential_square (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p (mulRaw differentialRaw differentialRaw) x y h=0 := by
  rw [←differentialSquareRaw_eq,evaluate_differentialSquareRaw]
  have hC : FlatChart (R.connection flatParameter) := R.flat
  unfold evaluateSeries
  have hz (m : ℕ) (q : IntegratedWord m) (hq : q∈curvatureRaw m) :
      evaluateIntegratedWord (R.connection flatParameter) α p q x y h=0 := by
    apply evaluateIntegratedWord_flat_bad _ hC
    by_cases hm : m=0
    · subst m
      simp only [curvatureRaw,zeroTimeRaw,dite_true,List.map_cons,List.map_nil,List.mem_cons,
        List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl
      · exact ⟨⟨.O,.x⟩,by simp [curvatureLetters],Or.inr rfl⟩
      · exact ⟨⟨.O,.y⟩,by simp [curvatureLetters],Or.inr rfl⟩
    · simp [curvatureRaw,zeroTimeRaw,hm] at hq
  have he (m : ℕ) : (List.map (fun q => evaluateIntegratedWord (R.connection flatParameter) α p q x y h)
      (curvatureRaw m)).sum=0 := by
    rw [show List.map (fun q => evaluateIntegratedWord (R.connection flatParameter) α p q x y h)
      (curvatureRaw m)=List.map (fun _=>0) (curvatureRaw m) from List.map_congr_left (fun q hq=>hz m q hq)]
    simp
  simp_rw [he,tsum_zero]

theorem flatHomotopyRaw_eq : flatHomotopyRaw=
    smulRaw (1/2) (sumRaw (homotopySideRaw .x) (homotopySideRaw .y)) := by
  funext m
  by_cases hm : m=1
  · subst m
    rw [smulRaw,sumRaw,(homotopySideRaw_singleSupport .x).1,(homotopySideRaw_singleSupport .y).1]
    simp [flatHomotopyRaw,flatHomotopyTerm]
  · rw [smulRaw,sumRaw,(homotopySideRaw_singleSupport .x).2 m hm,(homotopySideRaw_singleSupport .y).2 m hm]
    simp [flatHomotopyRaw,hm]

local instance instRealFlatEndpointAlgebra : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem evaluateFlatAk_average (R : RegularPathConnection G)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p Ak.1 x y h =
      (1/2:ℝ) • (evaluateSeries (R.connection flatParameter) α p (homotopySideRaw .x) x y h+
        evaluateSeries (R.connection flatParameter) α p (homotopySideRaw .y) x y h) := by
  have hC : FlatChart (R.connection flatParameter) := R.flat
  rw [evaluateAk_flat_homotopy _ hC,flatHomotopyRaw_eq,evaluateSeries_smulRaw]
  exact congrArg ((1/2:ℝ) • ·) (evaluateSeries_add R flatParameter α p
    (projectionSideHomotopy .x) (projectionSideHomotopy .y) x y h)

theorem flatEvalLeft_parity (x : ChartTestValue G) (g : G) : flatEvalLeft x.parity g=flatEvalLeft x g := by
  simp [flatEvalLeft,ChartTestValue.parity,flatConstantEval,TestForm.parity,parityOperator_def,Gr.bar_apply]

variable [Countable G] in
theorem evaluateFlatRemainder_parity_left (R : RegularPathConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (s : Side) (x y : ChartTestValue G) (h : G) :
    parityProbeSign s x y • evaluateSeries (R.connection flatParameter) α p remainderRaw x y h =
      evaluateSeries (R.connection flatParameter) α p remainderRaw x y h := by
  by_cases hx : x.monomial=∅
  · by_cases hy : y.monomial=∅
    · cases s <;> simp [parityProbeSign,hx,hy]
    · rw [evaluateFlatRemainder_zero_of_nonzero_degree R α p x y h (Or.inr hy),smul_zero]
  · rw [evaluateFlatRemainder_zero_of_nonzero_degree R α p x y h (Or.inl hx),smul_zero]

variable [Countable G] in
theorem evaluateFlatRemainder_parity_right (R : RegularPathConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (s : Side) (x y : ChartTestValue G) (h : G) :
    evaluateSeries (R.connection flatParameter) α p remainderRaw
      (parityProbeLeft s x) (parityProbeRight s y) h =
      evaluateSeries (R.connection flatParameter) α p remainderRaw x y h := by
  rw [evaluateFlatRemainderProduct,evaluateFlatRemainderProduct]
  cases s <;> simp [parityProbeLeft,parityProbeRight,flatEvalLeft_parity]

variable [Countable G] in
theorem projectionQ_flat_endpoint (R : RegularPathConnection G) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (hp : p*p=p) (hc : TestMulCongruence R flatParameter α p) :
    letI := operatorRing hc
    let F := ofSeries R flatParameter α p
    F projectionQ*F projectionQ=1-F projectionRemainder ∧ F projectionQ*F projectionRemainder=0 := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let F := ofSeries R flatParameter α p
  let sideD (s : Side) : AdmissibleSeries := ⟨sideDifferentialRaw s,zeroTimeRaw_admissible _⟩
  let d : AdmissibleSeries := ⟨differentialRaw,zeroTimeRaw_admissible _⟩
  let h (s : Side) := projectionSideHomotopy s
  let r (s : Side) := (projectionSideRemainder s).1
  have hC : FlatChart (R.connection flatParameter) := R.flat
  have hAW : F AW=0 := by
    apply Subtype.ext
    funext x y g
    exact evaluateAW_flat _ hC α p x y g
  have hd₁ : F projectionDifferential=F d+F AW := by
    exact ofSeries_add R flatParameter α p d AW
  have hd : F projectionDifferential=F d := by rw [hd₁,hAW,add_zero]
  have hds : F d=F (sideD .x)+F (sideD .y) := by
    have he : d=(sideD .x).add (sideD .y) := Subtype.ext differentialRaw_eq
    rw [he]
    exact ofSeries_add R flatParameter α p _ _
  have hdd : F d*F d=0 := by
    rw [←ofSeries_mul hc]
    apply Subtype.ext
    funext x y g
    exact evaluateFlatDifferential_square R α p x y g
  have hAk : F Ak=(1/2:ℝ) • (F (h .x)+F (h .y)) := by
    apply Subtype.ext
    funext x y g
    exact evaluateFlatAk_average R α p x y g
  have hr : F projectionRemainder=F (r .y)*F (r .x) := by
    change F ((r .y).mul (r .x))=F (r .y)*F (r .x)
    exact ofSeries_mul hc (r .y) (r .x)
  have hrr : F projectionRemainder*F projectionRemainder=F projectionRemainder := by
    rw [←ofSeries_mul hc]
    apply Subtype.ext
    funext x y g
    exact evaluateFlatRemainder_idempotent R α p hp x y g
  have hside (s : Side) : F (sideD s)*F projectionRemainder=0 ∧
      F projectionRemainder*F (sideD s)=0 := by
    rw [←ofSeries_mul hc,←ofSeries_mul hc]
    constructor <;> apply Subtype.ext <;> funext x y g
    · exact (evaluateFlatRemainder_sideDifferential_zero R α p s x y g).1
    · exact (evaluateFlatRemainder_sideDifferential_zero R α p s x y g).2
  have hdr : F d*F projectionRemainder=0 := by rw [hds,add_mul,(hside .x).1,(hside .y).1,zero_add]
  have hrd : F projectionRemainder*F d=0 := by rw [hds,mul_add,(hside .x).2,(hside .y).2,zero_add]
  have hsame (s : Side) : F (sideD s)*F (h s)+F (h s)*F (sideD s)=1-F (r s) := by
    rw [←ofSeries_mul hc,←ofSeries_mul hc]
    apply Subtype.ext
    funext x y g
    change evaluateSeries (R.connection flatParameter) α p (mulRaw (sideDifferentialRaw s) (homotopySideRaw s)) x y g+
      evaluateSeries (R.connection flatParameter) α p (mulRaw (homotopySideRaw s) (sideDifferentialRaw s)) x y g =
      evaluateSeries (R.connection flatParameter) α p oneRaw x y g-
        evaluateSeries (R.connection flatParameter) α p (remainderSideRaw s) x y g
    rw [endpointRaw_leftMul,endpointRaw_rightMul]
    exact evaluateFlatRemainder_contraction R α p hp s x y g
  have hcross (s t : Side) (hst : t≠s) : F (sideD t)*F (h s)+F (h s)*F (sideD t)=0 := by
    rw [←ofSeries_mul hc,←ofSeries_mul hc]
    apply Subtype.ext
    funext x y g
    exact evaluateFlatHomotopy_cross_contraction R α p s t hst x y g
  have hcx : F d*F (h .x)+F (h .x)*F d=1-F (r .x) := by
    rw [hds,add_mul,mul_add]
    calc
      _ = (F (sideD .x)*F (h .x)+F (h .x)*F (sideD .x))+
        (F (sideD .y)*F (h .x)+F (h .x)*F (sideD .y)) := by abel
      _ = _ := by rw [hsame,hcross .x .y (by decide),add_zero]
  have hcy : F d*F (h .y)+F (h .y)*F d=1-F (r .y) := by
    rw [hds,add_mul,mul_add]
    calc
      _ = (F (sideD .y)*F (h .y)+F (h .y)*F (sideD .y))+
        (F (sideD .x)*F (h .y)+F (h .y)*F (sideD .x)) := by abel
      _ = _ := by rw [hsame,hcross .y .x (by decide),add_zero]
  have H := FlatConnection.flatContraction (1 : OperatorAlgebra R flatParameter α p) (F d)
    (F (r .x)) (F (r .y)) (F (h .x)) (F (h .y)) (one_mul _) hdd (one_mul _) (mul_one _)
    (one_mul _) (mul_one _) (one_mul _) (mul_one _) hcx hcy
    (hr ▸ hrr) (hr ▸ hdr) (hr ▸ hrd)
  have hq : F projectionQ=FlatConnection.QAtFlat 1 (F d) (F (r .x)) (F (r .y)) (F (h .x)) (F (h .y)) := by
    have H := projectionQ_formula hc
    change F projectionQ=Novikov.correctedQ 1 (F projectionDifferential) (F Ak)
      (F (h .x)) (F (h .y)) (F (r .x)) (F (r .y)) at H
    rw [H,hd,hAk,Novikov.correctedQ_flat]
  change F projectionQ*F projectionQ=1-F projectionRemainder ∧ F projectionQ*F projectionRemainder=0
  rw [hq,hr]
  exact H.2.2.2

end Coefficients

end Novikov.PathCalculus
end
