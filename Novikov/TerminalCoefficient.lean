module

public import Novikov.CoordinateVariation

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} [Group G] {n : ℕ}

theorem basisMonomial_bound (J : Finset (Fin n)) (I : Finset ℤ) :
    |basisMonomial J I| ≤ 1 := by
  simp only [basisMonomial,Gr.mk_apply]
  split <;> simp

theorem basisMonomial_supported (J : Finset (Fin n)) :
    supportedOn (chartAxes n) (basisMonomial J) := by
  intro I hI
  have h : I ≠ axesMonomial J := by
    rintro rfl
    apply hI
    rw [← Finset.mem_powerset,axes_powerset]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simp [basisMonomial,h]

theorem basisMonomial_interior_bound (J : Finset (Fin n)) (S I : Finset ℤ) :
    |Gr.interior S (basisMonomial J) I| ≤ 1 := by
  rw [Gr.interior_apply,Gr.sum_apply]
  by_cases h : ∃ j ∈ S, j ∉ I ∧ insert j I = axesMonomial J
  · obtain ⟨j,hj,hj',he⟩ := h
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp [Gr.ins_apply,hj',he,basisMonomial,zsmul_eq_mul,abs_pow]
    intro i _ hij
    by_cases hi : i ∈ I
    · simp [Gr.ins_apply,hi]
    have hne : insert i I ≠ axesMonomial J := by
      intro h'
      have hmem : i ∈ insert j I := by rw [he,← h']; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hmem).elim hij hi
    simp [Gr.ins_apply,hi,basisMonomial,hne]
  rw [Finset.sum_eq_zero]
  · simp
  intro i hi
  by_cases hi' : i ∈ I
  · simp [Gr.ins_apply,hi']
  have hne : insert i I ≠ axesMonomial J := fun e => h ⟨i,hi,hi',e⟩
  simp [Gr.ins_apply,hi',basisMonomial,hne]

omit [Group G] in
theorem FullChart.liftedBasis_motion_bound (c : FullChart G) (hc : Chart.Regular c.2.cuts)
    (p : Path G) (hp : c.2.path = p) (J : Finset (Fin p.jumps.card))
    (n m : ℕ) (h : c.1 = n+m) (I : Finset ℤ) :
    |absoluteMotionHom n m (c.liftedBasis p J) I| ≤ 2 := by
  subst p
  rw [FullChart.liftedBasis_eq c hc]
  let K := J.map (c.2.survivor hc).toEmbedding
  have hs : supportedOn (chartAxes (n+m)) (basisMonomial K) := by
    rw [← h]
    exact basisMonomial_supported K
  exact (absoluteMotionHom_coeff_bound_all n m _ hs 1 1 zero_le_one zero_le_one
    (basisMonomial_bound K) (basisMonomial_interior_bound K _) I).trans (by norm_num)

theorem FullChart.terminal_dimension (p : FullChart G) (l : List (SingleLetter G)) :
    (p.terminal l).1 = p.1+intervalNumber l := by
  have h := congrArg TraceChart.n (p.terminalTrace_eq l)
  exact h.symm.trans (TraceChart.terminalTrace_count ⟨p.1,p.2.labels⟩ l)

theorem SmoothedWord.basisInput_absolute (w : SmoothedWord G) (i : RowIndex G)
    (J : w.Monomial) (hw : w.valid) (C : ChartConnection G) (v : ℤ → ℝ) (I : Finset ℤ) :
    let p : TraceChart G := ⟨i.full.1,i.full.2.labels⟩
    let q := terminalTrace p w.letters
    |absoluteTimeForm p.n (intervalNumber w.letters)
      (bodyPullbackList (deferredBodies (compileTrace C p w.letters))
        (w.basisInput i J q.n q.labels)) v I| ≤ 2 := by
  intro p q
  rw [absoluteTimeForm_terminal]
  have hr := FullChart.terminal_regular i.strict w.letters hw.1 (by linarith [w.time]) hw.2
  exact FullChart.liftedBasis_motion_bound _ hr _ (w.terminal_eq i) J _ _
    (i.full.terminal_dimension w.letters) I

end Novikov.PathCalculus
