module

public import NovikovDefinitions.KernelEstimates

public import NovikovDefinitions.OperatorWords

public import Novikov.PathExtract
public import Novikov.PathEvaluation
public import Novikov.PathTests

@[expose] public section

noncomputable section

open scoped NNReal

namespace Novikov.PathCalculus

open Gr Function MeasureTheory

variable {G : Type*} [Group G]

def AxisIndependent (k : ℤ) (f : (ℤ → ℝ) → ℝ) : Prop := ∀ v t, f (update v k t) = f v

private theorem pd_axis_independent (k i : ℤ) {f : (ℤ → ℝ) → ℝ} (h : AxisIndependent k f) :
    AxisIndependent k (Gr.pd i f) := by
  intro v t
  by_cases hi : i=k
  · subst i
    have hzero (w : ℤ → ℝ) : Gr.pd k f w = 0 := by
      unfold Gr.pd
      rw [show (fun r => f (update w k r)) = fun _ : ℝ => f w from funext (h w), deriv_const]
    rw [hzero,hzero]
  · unfold Gr.pd
    simp only [Function.update_of_ne hi]
    have he (r : ℝ) : f (update (update v k t) i r) = f (update v i r) := by
      rw [Function.update_comm (Ne.symm hi),h]
    simp_rw [he]

private theorem pd_axis_zero (k : ℤ) {f : (ℤ → ℝ) → ℝ} (h : AxisIndependent k f) (v : ℤ → ℝ) : Gr.pd k f v = 0 := by
  unfold Gr.pd
  rw [show (fun r => f (update v k r)) = fun _ : ℝ => f v from funext (h v),deriv_const]

private theorem integral_axis_independent {j k : ℤ} (hjk : j≠k) {f : (ℤ → ℝ) → ℝ} (h : AxisIndependent k f) :
    AxisIndependent k (timeIntegral j f) := by
  intro v t
  unfold timeIntegral
  simp only [Function.update_of_ne hjk]
  congr 1
  funext r
  rw [Function.update_comm (Ne.symm hjk),h]

private theorem freeAxis_scalar (k : ℤ) {f : (ℤ → ℝ) → ℝ} (h : AxisIndependent k f) :
    FreeAxis k (fun v => Gr.scalar (f v)) := by
  refine ⟨?_,fun v t => congrArg Gr.scalar (h v t)⟩
  intro v
  ext I
  by_cases hi : k ∈ I
  · simp [horizontal,Gr.omitAxis_apply,Gr.scalar_apply,hi,show I ≠ ∅ from Finset.ne_empty_of_mem hi]
  · simp [horizontal,Gr.omitAxis_apply,hi]

private theorem freeAxis_oneForm (k : ℤ) {c : (ℤ → ℝ) → ℤ → ℝ}
    (hz : ∀ v,c v k=0) (h : ∀ i, AxisIndependent k (fun v => c v i)) :
    FreeAxis k (fun v => Gr.oneForm (c v)) := by
  refine ⟨?_,?_⟩
  · intro v
    unfold horizontal
    rw [omitAxis_oneForm]
    congr 1; funext i
    by_cases hi : i=k
    · subst i; simp [hz]
    · simp [hi]
  · intro v t
    change Gr.oneForm (c (update v k t)) = Gr.oneForm (c v)
    rw [show c (update v k t) = c v from funext fun i => h i v t]

private theorem freeAxis_mul {k : ℤ} {f g : LocalForm} (hf : FreeAxis k f) (hg : FreeAxis k g) : FreeAxis k (f*g) := by
  refine ⟨?_,?_⟩
  · intro v; change Gr.omitAxis k (f v*g v) = _
    rw [Gr.omitAxis_mul,show Gr.omitAxis k (f v)=f v from hf.1 v,show Gr.omitAxis k (g v)=g v from hg.1 v]
    rfl
  · intro v t; change f (update v k t)*g (update v k t)=f v*g v
    rw [hf.2 v t,hg.2 v t]

private theorem above_axis_not_mem (n : ℕ) (k : ℤ) (h : (n : ℤ) < k) : k ∉ chartAxes (n+1) := by
  simp [chartAxes]
  omega

def FiniteConnection (C : ChartConnection G) : Prop :=
    chartFiniteAxes C.form ∧ chartFiniteDependence C.form

private theorem finiteConnection_axis_zero (C : ChartConnection G) (hc : FiniteConnection C)
    (n : ℕ) (b : Fin (n+1)→G) (k : ℤ) (hk : k ∉ chartAxes n) (v : ℤ → ℝ) : C.coeff n b v k = 0 := by
  have h := hc.1 n b v {k} (by simpa using hk)
  simpa [ChartConnection.form] using h

private theorem finiteConnection_axis_independent (C : ChartConnection G) (hc : FiniteConnection C)
    (n : ℕ) (b : Fin (n+1)→G) (k : ℤ) (hk : k ∉ chartAxes n) (i : ℤ) : AxisIndependent k (fun v => C.coeff n b v i) := by
  intro v t
  have h := hc.2 n b (update v k t) v (fun j hj => update_of_ne (fun (e : j=k) => hk (by simpa [e] using hj)) _ _)
  simpa [ChartConnection.form] using congrArg (fun f:Gr ℝ => f {i}) h

private theorem pulledCoeff_axis_independent (S : Finset ℤ) {j k : ℤ} (hjk : k≠j) (hk : k ∉ S)
    (c : (ℤ → ℝ) → ℤ → ℝ) (hc : ∀ i, AxisIndependent k (fun v => c v i)) (i : ℤ) :
    AxisIndependent k (fun v => pulledConnectionCoeff S j c v i) := by
  intro v t
  unfold pulledConnectionCoeff
  dsimp only
  rw [moveCuts_comm_update S hjk hk]
  have he (a : ℤ) : c (update (moveCuts S j v) k t) a = c (moveCuts S j v) a := hc a _ _
  simp_rw [he]

private theorem curvatureIntegral_axis_free {j k : ℤ} (hjk : k≠j) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hz : ∀ v,c v k=0) (hc : ∀ i, AxisIndependent k (fun v => c v i)) : FreeAxis k (curvatureIntegral j c) := by
  unfold curvatureIntegral
  apply freeAxis_oneForm
  · intro v
    simp [hjk, hz, Gr.pd_const, pd_axis_zero k (hc j), timeIntegral]
  · intro i
    by_cases hi : i=j
    · subst i; exact fun v t => by simp
    · simp only [hi,ite_false]
      apply integral_axis_independent (Ne.symm hjk)
      intro v t
      dsimp only
      rw [pd_axis_independent k j (hc i), pd_axis_independent k i (hc j)]

private theorem transportWeight_axis_free {j k : ℤ} (hjk : k≠j) (c : (ℤ → ℝ) → ℤ → ℝ)
    (hc : AxisIndependent k (fun v => c v j)) : FreeAxis k (fun v => Gr.scalar (transportWeight j c v)) := by
  apply freeAxis_scalar
  intro v t
  unfold transportWeight logarithmicTransport
  rw [integral_axis_independent (Ne.symm hjk) hc v t]

theorem weightedBody_future_free (C : ChartConnection G) (hC : FiniteConnection C)
    (n : ℕ) (b : Fin (n+1)→G) (kind : IntervalKind) (k : ℤ) (hk : (n:ℤ) < k) :
    (weightedBody (chartAxes n) (n:ℤ) (C.coeff (n+1) (Fin.snoc b 1)) kind).free k := by
  let c := C.coeff (n+1) (Fin.snoc b 1)
  let h := pulledConnectionCoeff (chartAxes n) (n:ℤ) c
  have hnot : k ∉ chartAxes (n+1) := above_axis_not_mem n k hk
  have hS : k ∉ chartAxes n := by simp [chartAxes]; omega
  have hkn : k≠(n:ℤ) := by omega
  have hz : ∀ v, h v k = 0 := by
    intro v; simp [h,pulledConnectionCoeff,hkn,c,finiteConnection_axis_zero C hC _ _ _ hnot]
  have hi : ∀ i, AxisIndependent k (fun v => h v i) :=
    pulledCoeff_axis_independent (chartAxes n) hkn hS c (fun i => finiteConnection_axis_independent C hC _ _ _ hnot i)
  have hr := transportWeight_axis_free hkn h (hi _)
  have hy := curvatureIntegral_axis_free hkn h hz hi
  cases kind <;> exact ⟨hkn,hS,by first | exact hr | exact freeAxis_mul hy hr⟩

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open Gr Function
open scoped NNReal

variable {G : Type*} [Group G]

private theorem freeAxis_d (k : ℤ) {f : LocalForm} (hf : Gr.GCD 1 f) (h : FreeAxis k f) : FreeAxis k (Gr.d f) := by
  have hi : (fun w => Gr.ins k (f w)) = (0 : LocalForm) := by
    funext w
    have hh := h.1 w
    change Gr.omitAxis k (f w) = f w at hh
    rw [← hh]; exact Gr.ins_omitAxis _ _
  have hp (I : Finset ℤ) : AxisIndependent k (fun w => f w I) := fun w t => congrArg (fun a : Gr ℝ => a I) (h.2 w t)
  have hpd (w : ℤ → ℝ) : Gr.gpd k f w = 0 := by ext I; exact pd_axis_zero k (hp I) w
  refine ⟨?_,?_⟩
  · intro w
    have hh := Gr.cartan hf {k} w
    simp only [Gr.interior_apply,Finset.sum_singleton,hi,hpd,show (0:LocalForm)=fun _=>0 from rfl,Gr.d_const,add_zero] at hh
    have ht := Gr.dv_mul_ins k (Gr.d f w)
    rw [hh,mul_zero] at ht
    change Gr.omitAxis k (Gr.d f w) = Gr.d f w
    exact (sub_eq_zero.mp ht.symm).symm
  · intro w t
    ext I
    simp only [Gr.d_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_axis_independent k i (hp (I.erase i)) w t]

theorem curvatureBody_future_free (C : ChartConnection G) (hC : FiniteConnection C)
    (n : ℕ) (b : Fin (n+1)→G) (k : ℤ) (hk : (n:ℤ) ≤ k) :
    (WordBody.multiplication (Gr.d (C.form n b))).free k := by
  have hk' : k ∉ chartAxes n := by simp [chartAxes]; omega
  have h := freeAxis_oneForm k (finiteConnection_axis_zero C hC n b k hk')
    (finiteConnection_axis_independent C hC n b k hk')
  exact freeAxis_d k (Gr.GCD.oneForm (fun i => (C.smooth n b i).of_le (by simp))) h

structure TraceChart (G : Type*) where
  n : ℕ
  labels : Fin (n+1) → G



def TraceChart.next (p : TraceChart G) : SingleLetter G → TraceChart G
  | .translate g => ⟨p.n,fun i => g⁻¹*p.labels i⟩
  | .interval _ _ => ⟨p.n+1,Fin.snoc p.labels 1⟩
  | .curvature => p

def TraceChart.compileStep (C : ChartConnection G) (p : TraceChart G) : SingleLetter G → Option WordStep
  | .translate _ => none
  | .interval kind u => some (weightedStep (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) kind u)
  | .curvature => some ⟨.multiplication (Gr.d (C.form p.n p.labels)),none⟩

def compileTrace (C : ChartConnection G) (p : TraceChart G) : List (SingleLetter G) → List WordStep
  | [] => []
  | a::l => (p.compileStep C a).toList ++ compileTrace C (p.next a) l

def terminalTrace (p : TraceChart G) (l : List (SingleLetter G)) : TraceChart G := l.foldl TraceChart.next p





private theorem compiled_single_identity (C : ChartConnection G) (p : TraceChart G) (a : SingleLetter G)
    (f : ChartFamily G) : applySingle C a f p.n p.labels = wordStepApply (p.compileStep C a).toList (f (p.next a).n (p.next a).labels) := by
  cases a with
  | translate g => rfl
  | curvature => rfl
  | interval k u =>
    cases k <;> funext v
    · simpa [applySingle,TraceChart.compileStep,TraceChart.next,wordStepApply,ChartConnection.H,evalAtTime] using
        (weightedStep_apply (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) .H u (f (p.n+1) (Fin.snoc p.labels 1)) v).symm
    · simpa [applySingle,TraceChart.compileStep,TraceChart.next,wordStepApply,ChartConnection.Y,evalAtTime] using
        (weightedStep_apply (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) .Y u (f (p.n+1) (Fin.snoc p.labels 1)) v).symm
    · simpa [applySingle,TraceChart.compileStep,TraceChart.next,wordStepApply,ChartConnection.K,evalAtTime] using
        (weightedStep_apply (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) .K u (f (p.n+1) (Fin.snoc p.labels 1)) v).symm
    · simpa [applySingle,TraceChart.compileStep,TraceChart.next,wordStepApply,ChartConnection.L,evalAtTime] using
        (weightedStep_apply (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) .L u (f (p.n+1) (Fin.snoc p.labels 1)) v).symm

theorem compileTrace_identity (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) (f : ChartFamily G) :
    applySingleWord C l f p.n p.labels = wordStepApply (compileTrace C p l) (f (terminalTrace p l).n (terminalTrace p l).labels) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    change applySingle C a (applySingleWord C l f) p.n p.labels = _
    rw [compiled_single_identity, ih (p.next a)]
    simp [compileTrace,wordStepApply,terminalTrace]

private theorem compileTrace_axis_bound (C : ChartConnection G) (p : TraceChart G) (l : List (SingleLetter G)) :
    ∀ r ∈ compileTrace C p l, ∀ e, r.extraction = some e → (p.n : ℤ) ≤ e.axis := by
  induction l generalizing p with
  | nil => simp [compileTrace]
  | cons a l ih =>
    intro r hr e he
    simp only [compileTrace,List.mem_append] at hr
    rcases hr with hr | hr
    · cases a with
      | translate g => simp [TraceChart.compileStep] at hr
      | curvature => simp [TraceChart.compileStep] at hr; subst r; simp at he
      | interval k u =>
        simp [TraceChart.compileStep] at hr; subst r
        have h := Option.some.inj he
        simpa [weightedStep] using (le_of_eq (congrArg AxisExtraction.axis h))
    · have hh := ih (p.next a) r hr e he
      have hs : (p.n : ℤ) ≤ (p.next a).n := by cases a <;> simp [TraceChart.next]
      exact hs.trans hh

theorem compileTrace_ordered (C : ChartConnection G) (hC : FiniteConnection C) (p : TraceChart G) (l : List (SingleLetter G)) :
    OrderedStepAxes (compileTrace C p l) := by
  induction l generalizing p with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    cases a with
    | translate g => exact ih _
    | curvature =>
      change List.Pairwise _ (⟨WordBody.multiplication (Gr.d (C.form p.n p.labels)),none⟩ :: compileTrace C p l)
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih _⟩
      intro r hr e he
      exact curvatureBody_future_free C hC p.n p.labels e.axis (compileTrace_axis_bound C p l r hr e he)
    | interval k u =>
      change List.Pairwise _ (weightedStep (chartAxes p.n) p.n (C.coeff (p.n+1) (Fin.snoc p.labels 1)) k u ::
        compileTrace C (p.next (.interval k u)) l)
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih _⟩
      intro r hr e he
      have hb := compileTrace_axis_bound C (p.next (.interval k u)) l r hr e he
      change ((p.n+1:ℕ):ℤ) ≤ e.axis at hb
      exact weightedBody_future_free C hC p.n p.labels k e.axis (by omega)

theorem compileTrace_product_formula (C : ChartConnection G) (hC : FiniteConnection C) (p : TraceChart G)
    (l : List (SingleLetter G)) (f : ChartFamily G) :
    applySingleWord C l f p.n p.labels =
      let steps := compileTrace C p l
      let bodies := deferredBodies steps
      extractList (wordExtractions steps) ((bodyFactors bodies).prod *
        bodyPullbackList bodies (f (terminalTrace p l).n (terminalTrace p l).labels)) := by
  rw [compileTrace_identity, defer_extractions _ (compileTrace_ordered C hC p l), bodyList_product]

end Novikov.PathCalculus
