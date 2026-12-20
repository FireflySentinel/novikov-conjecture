module

public import Novikov.RowKernel

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function FullChart
open scoped BigOperators

def FormDegree (k : ℤ) (f : Gr ℝ) : Prop := ∀ I : Finset ℤ, (I.card:ℤ) ≠ k → f I = 0

namespace FormDegree

theorem add {k : ℤ} {f g : Gr ℝ} (hf : FormDegree k f) (hg : FormDegree k g) : FormDegree k (f+g) := by
  intro I hi
  simp [hf I hi,hg I hi]

theorem neg {k : ℤ} {f : Gr ℝ} (hf : FormDegree k f) : FormDegree k (-f) := by
  intro I hi; simp [hf I hi]

theorem smul {k : ℤ} {f : Gr ℝ} (hf : FormDegree k f) (r : ℝ) : FormDegree k (r • f) := by
  intro I hi; simp [hf I hi]

theorem bar {k : ℤ} {f : Gr ℝ} (hf : FormDegree k f) : FormDegree k (Gr.bar f) := by
  intro I hi; simp [Gr.bar_apply,hf I hi]

theorem scalar (a : ℝ) : FormDegree 0 (Gr.scalar a) := by
  intro I hi
  rw [Gr.scalar_apply,ite_eq_right (fun he => hi (by simp [he]))]

theorem dv (i : ℤ) : FormDegree 1 (Gr.dv i) := by
  intro I hi
  rw [Gr.dv_apply,ite_eq_right (fun he => hi (by simp [he]))]

theorem oneForm (c : ℤ → ℝ) : FormDegree 1 (Gr.oneForm c) := by
  intro I hi
  exact Gr.oneForm_of_card_ne _ (fun h => hi (by simp [h]))

theorem mul {k l : ℤ} {f g : Gr ℝ} (hf : FormDegree k f) (hg : FormDegree l g) :
    FormDegree (k+l) (f*g) := by
  intro I hi
  rw [Gr.mul_apply]
  apply Finset.sum_eq_zero
  intro J hj
  have hsub := Finset.mem_powerset.mp hj
  have hcard : (I\J).card = I.card-J.card := Finset.card_sdiff_of_subset hsub
  by_cases hJ : (J.card:ℤ)=k
  · have hK : ((I\J).card:ℤ) ≠ l := by
      intro he
      apply hi
      have : J.card≤I.card := Finset.card_le_card hsub
      omega
    simp [hg _ hK]
  · simp [hf _ hJ]

theorem omitAxis {k : ℤ} {f : Gr ℝ} (hf : FormDegree k f) (j : ℤ) : FormDegree k (Gr.omitAxis j f) := by
  intro I hi
  simp [Gr.omitAxis_apply,hf I hi]

theorem ins {k : ℤ} {f : Gr ℝ} (hf : FormDegree k f) (j : ℤ) : FormDegree (k-1) (Gr.ins j f) := by
  intro I hi
  by_cases h : j ∈ I
  · simp [Gr.ins_apply,h]
  · have hc : ((insert j I).card : ℤ) ≠ k := by
      rw [Finset.card_insert_of_notMem h]
      omega
    simp [Gr.ins_apply,h,hf _ hc]

theorem interior {k : ℤ} {f : Gr ℝ} (hf : FormDegree k f) (S : Finset ℤ) : FormDegree (k-1) (Gr.interior S f) := by
  intro I hi
  rw [Gr.interior_apply,Gr.sum_apply]
  exact Finset.sum_eq_zero fun j _ => hf.ins j I hi

theorem d {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (v : ℤ → ℝ) :
    FormDegree (k+1) (Gr.d f v) := by
  intro I hi
  rw [Gr.d_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have h : ((I.erase j).card : ℤ) ≠ k := by
    rw [Finset.card_erase_of_mem hj]
    have := Finset.card_pos.mpr ⟨j,hj⟩
    omega
  have hz : (fun w => f w (I.erase j)) = fun _ => 0 := funext fun w => hf w _ h
  rw [hz,Gr.pd_const,smul_zero]

theorem motion {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (S : Finset ℤ) (j : ℤ) (v : ℤ → ℝ) :
    FormDegree k (motionPullback S j f v) := by
  unfold motionPullback motionHorizontal motionVertical horizontal
  simp only [Function.comp_apply]
  refine (hf _ |>.omitAxis j).add ?_
  have h := (FormDegree.dv j).mul (((hf (moveCuts S j v)).interior (insert j S)).neg.omitAxis j)
  simpa only [show 1+(k-1)=k by omega] using h

theorem weightedPullback {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ → ℝ)→ℤ→ℝ) (v : ℤ → ℝ) :
    FormDegree k (Novikov.PathCalculus.weightedPullback S j c f v) :=
  (FormDegree.motion hf S j v).smul _

theorem weightedH {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ → ℝ)→ℤ→ℝ) (v : ℤ → ℝ) :
    FormDegree (k-1) (Novikov.PathCalculus.weightedH S j c f v) :=
  (FormDegree.weightedPullback hf S j c v).ins j

theorem weightedK {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ → ℝ)→ℤ→ℝ) (v : ℤ → ℝ) :
    FormDegree k (Novikov.PathCalculus.weightedK S j c f v) :=
  (FormDegree.weightedPullback hf S j c v).omitAxis j

theorem weightedY {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ → ℝ)→ℤ→ℝ) (v : ℤ → ℝ) :
    FormDegree k (Novikov.PathCalculus.weightedY S j c f v) := by
  have hy : FormDegree 1 (curvatureIntegral j (pulledConnectionCoeff S j c) v) := FormDegree.oneForm _
  have h := ((hy.mul (FormDegree.weightedH hf S j c v))).neg
  change FormDegree k (-(curvatureIntegral j (pulledConnectionCoeff S j c) v * Novikov.PathCalculus.weightedH S j c f v))
  simpa only [show 1+(k-1)=k by omega] using h

theorem weightedL {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ → ℝ)→ℤ→ℝ) (v : ℤ → ℝ) :
    FormDegree (k+1) (Novikov.PathCalculus.weightedL S j c f v) := by
  have hy : FormDegree 1 (curvatureIntegral j (pulledConnectionCoeff S j c) v) := FormDegree.oneForm _
  have h := hy.mul (FormDegree.weightedK hf S j c v)
  change FormDegree (k+1) (curvatureIntegral j (pulledConnectionCoeff S j c) v * Novikov.PathCalculus.weightedK S j c f v)
  simpa only [add_comm 1 k] using h

end FormDegree

variable {G : Type*} [Group G]

def ChartDegree (k : ℤ) (f : ChartFamily G) : Prop := ∀ n labels v, FormDegree k (f n labels v)

def SingleLetter.degreeChange : SingleLetter G → ℤ
  | .translate _ => 0
  | .interval .H _ => -1
  | .interval .Y _ => 0
  | .interval .K _ => 0
  | .interval .L _ => 1
  | .curvature => 2

theorem chartDegree_single (C : ChartConnection G) (a : SingleLetter G) {k : ℤ}
    {f : ChartFamily G} (hf : ChartDegree k f) :
    ChartDegree (k + a.degreeChange) (applySingle C a f) := by
  intro n labels v
  cases a with
  | translate g => simpa [SingleLetter.degreeChange,applySingle] using hf n (fun i => g⁻¹*labels i) v
  | curvature =>
    have h := (FormDegree.d (fun w => FormDegree.oneForm (C.coeff n labels w)) v).mul (hf n labels v)
    change FormDegree (k+2) (Gr.d (fun w => Gr.oneForm (C.coeff n labels w)) v * f n labels v)
    simpa [add_comm] using h
  | interval knd u =>
    cases knd
    · simpa [SingleLetter.degreeChange,applySingle,ChartConnection.H,evalAtTime,sub_eq_add_neg] using
        FormDegree.weightedH (hf (n+1) (Fin.snoc labels 1)) (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (update v n u)
    · simpa [SingleLetter.degreeChange,applySingle,ChartConnection.Y,evalAtTime] using
        FormDegree.weightedY (hf (n+1) (Fin.snoc labels 1)) (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (update v n u)
    · simpa [SingleLetter.degreeChange,applySingle,ChartConnection.K,evalAtTime] using
        FormDegree.weightedK (hf (n+1) (Fin.snoc labels 1)) (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (update v n u)
    · simpa [SingleLetter.degreeChange,applySingle,ChartConnection.L,evalAtTime] using
        FormDegree.weightedL (hf (n+1) (Fin.snoc labels 1)) (chartAxes n) n (C.coeff (n+1) (Fin.snoc labels 1)) (update v n u)

def degreeChange (l : List (SingleLetter G)) : ℤ := (l.map SingleLetter.degreeChange).sum

theorem chartDegree_word (C : ChartConnection G) (l : List (SingleLetter G)) {k : ℤ}
    {f : ChartFamily G} (hf : ChartDegree k f) :
    ChartDegree (k+degreeChange l) (applySingleWord C l f) := by
  induction l with
  | nil => simpa [degreeChange,applySingleWord]
  | cons a l ih =>
    have h := chartDegree_single C a ih
    simpa [degreeChange,applySingleWord,add_assoc,add_left_comm,add_comm] using h

theorem chartDegree_D (C : ChartConnection G) {k : ℤ} {f : ChartFamily G} (hf : ChartDegree k f) :
    ChartDegree (k+1) (C.D f) := by
  intro n labels v
  have h := (FormDegree.oneForm (C.coeff n labels v)).mul (hf n labels v)
  change FormDegree (k+1) (Gr.d (f n labels) v + Gr.oneForm (C.coeff n labels v) * f n labels v)
  exact (FormDegree.d (hf n labels) v).add (by simpa [add_comm] using h)

theorem chartDegree_iterateD (C : ChartConnection G) {k : ℤ} {f : ChartFamily G} (hf : ChartDegree k f) (m : ℕ) :
    ChartDegree (k+m) (C.D^[m] f) := by
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simpa [Nat.cast_add,add_assoc] using chartDegree_D C ih

omit [Group G] in
theorem chartDegree_parity {k : ℤ} {f : ChartFamily G} (hf : ChartDegree k f) :
    ChartDegree k (parityOperator f) := fun n labels v => (hf n labels v).bar

theorem SmoothedWord.rowCoefficient_degree (w : SmoothedWord G) (C : ChartConnection G) (i : RowIndex G)
    (J : w.Monomial) (hw : w.valid) (h : w.rowCoefficient C i J ≠ 0) :
    (i.monomial.card : ℤ) = (J.card:ℤ) + degreeChange w.letters + w.outer := by
  have hr := terminal_regular i.strict w.letters hw.1 (by linarith [w.time]) hw.2
  have hb : ChartDegree J.card (w.basisInput i J) := by
    intro n labels v I hi
    unfold SmoothedWord.basisInput constantForm
    have hh (p : Path G) (he : (i.full.terminal w.letters).2.path=p)
        (K : Finset (Fin p.jumps.card)) (hI : (I.card:ℤ) ≠ K.card) :
        (i.full.terminal w.letters).liftedBasis p K I = 0 := by
      subst p
      rw [liftedBasis_eq _ hr]
      unfold basisMonomial axesMonomial
      apply ite_eq_right
      intro h
      apply hI
      rw [h,Finset.card_map,Finset.card_map]
    exact hh w.path (w.terminal_eq i) J hi
  have hw' := chartDegree_iterateD C (chartDegree_word C w.letters hb) w.outer
  by_contra hdeg
  have hz := hw' i.1.1 i.chart.labels (cutCoordinates i.chart.cuts) i.monomial hdeg
  apply h
  unfold SmoothedWord.rowCoefficient SmoothedWord.outputColumn RowIndex.eval
  rw [hz,mul_zero]

end Novikov.PathCalculus
