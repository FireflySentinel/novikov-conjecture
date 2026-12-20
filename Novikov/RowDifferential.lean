module

public import Novikov.TerminalBasis
public import Novikov.PathLinear

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped ContDiff Topology
open Function Filter Gr

variable {G : Type*} [Group G] {n : ℕ}

theorem cutCoordinates_update (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    cutCoordinates (update v i t) = update (cutCoordinates v) (i.val:ℤ) t := by
  funext j
  by_cases h : j = (i.val:ℤ)
  · subst j
    rw [cutCoordinates_axis,update_self,update_self]
  rw [update_of_ne h]
  unfold cutCoordinates
  split
  · rename_i hj
    rw [update_of_ne (show (⟨j.toNat,hj.2⟩ : Fin n) ≠ i by
      intro he
      have hh := congrArg Fin.val he
      change j.toNat = i.val at hh
      omega)]
  · rfl

theorem CD_cutCoordinates {f : (ℤ → ℝ) → ℝ} (hf : Gr.CD ∞ f) :
    ContDiff ℝ ∞ fun v : Fin n → ℝ => f (cutCoordinates v) := by
  apply hf.contDiff_comp (chartAxes n) 0
  · intro v i hi
    rw [chartAxes, Finset.mem_Ico] at hi
    rw [cutCoordinates,dite_eq_right (show ¬ (0 ≤ i ∧ i.toNat < n) by omega)]
    rfl
  · intro i hi
    rw [chartAxes, Finset.mem_Ico] at hi
    simp only [cutCoordinates,dite_eq_left (show 0 ≤ i ∧ i.toNat < n by omega)]
    exact contDiff_apply ℝ (fun _ : Fin n => ℝ) _

def onChart (b : Fin (n+1) → G) (f g : ChartFamily G) : Prop :=
  ∀ v : OpenCuts n, ∀ I ⊆ chartAxes n,
    f n b (cutCoordinates v.val) I = g n b (cutCoordinates v.val) I

omit [Group G] in
theorem onChart.pd_eq {b : Fin (n+1) → G} {f g : ChartFamily G} (h : onChart b f g)
    (v : OpenCuts n) (I : Finset ℤ) (hI : I ⊆ chartAxes n) (i : ℤ) (hi : i ∈ chartAxes n) :
    pd i (fun w => f n b w I) (cutCoordinates v.val) =
    pd i (fun w => g n b w I) (cutCoordinates v.val) := by
  rw [axes_range] at hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  unfold pd
  rw [cutCoordinates_axis]
  have ht : Continuous (fun t : ℝ => update v.val j t) := continuous_const.update j continuous_id
  have hu : ∀ᶠ t : ℝ in 𝓝 (v.val j), Chart.Interior (update v.val j t) := by
    apply ht.continuousAt.eventually
    exact (openCuts_open n).mem_nhds (by simp only [update_eq_self]; exact v.property)
  apply EventuallyEq.deriv_eq
  filter_upwards [hu] with t ht
  simpa only [cutCoordinates_update] using h ⟨update v.val j t,ht⟩ I hI

theorem onChart.covariant {b : Fin (n+1) → G} {f g : ChartFamily G} (h : onChart b f g)
    (C : ChartConnection G) : onChart b (C.D f) (C.D g) := by
  intro v I hI
  simp only [ChartConnection.D,PathCalculus.covariant,Gr.add_apply,Gr.d_apply,Gr.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [h.pd_eq v (I.erase i) ((Finset.erase_subset _ _).trans hI) i (hI hi)]
  · refine Finset.sum_congr rfl fun J _ => ?_
    rw [h v (I \ J) (Finset.sdiff_subset.trans hI)]

theorem onChart.iterate {b : Fin (n+1) → G} {f g : ChartFamily G} (h : onChart b f g)
    (C : ChartConnection G) (r : ℕ) : onChart b (C.D^[r] f) (C.D^[r] g) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ih.covariant C

theorem smooth_single_word (C : ChartConnection G) (l : List (SingleLetter G))
    {f : ChartFamily G} (hf : chartSmooth f) : chartSmooth (applySingleWord C l f) := by
  induction l with
  | nil => exact hf
  | cons a l ih =>
    change chartSmooth (applySingle C a (applySingleWord C l f))
    cases a with
    | translate g => exact fun n b => ih n _
    | curvature => exact C.O_smooth _ ih
    | interval k u =>
      cases k with
      | H => exact C.H_smooth _ _ ih
      | K => exact C.K_smooth _ _ ih
      | Y => exact C.Y_smooth _ _ ih
      | L => exact C.L_smooth _ _ ih

theorem iterate_D_smooth (C : ChartConnection G) {f : ChartFamily G} (hf : chartSmooth f)
    (r : ℕ) : chartSmooth (C.D^[r] f) := by
  induction r with
  | zero => exact hf
  | succ r ih => rw [iterate_succ_apply']; exact C.D_smooth _ ih

theorem d_constant_smul (a : ℝ) (f : LocalForm) (hf : Gr.GCD 1 f) (v : ℤ → ℝ) :
    Gr.d (fun w => a • f w) v = a • Gr.d f v := by
  ext I
  simp only [Gr.d_apply,Gr.smul_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Gr.pd_smul (Gr.CD.const _) (hf _), Gr.pd_const, zero_smul,add_zero]
  exact smul_comm _ _ _

variable {ι : Type*} [Fintype ι]

def combineCharts (a : ι → ℝ) (f : ι → ChartFamily G) : ChartFamily G :=
  fun n b w => ∑ j, a j • f j n b w

theorem D_combineCharts (C : ChartConnection G) (a : ι → ℝ) (f : ι → ChartFamily G)
    (hf : ∀ j, chartSmooth (f j)) :
    C.D (combineCharts a f) = combineCharts a (fun j => C.D (f j)) := by
  funext n b w
  have h (j : ι) : Gr.GCD 1 (f j n b) := (hf j n b).of_le (by simp)
  simp only [ChartConnection.D,combineCharts,covariant]
  change Gr.d (fun v => ∑ j, a j • f j n b v) w + _ = _
  rw [Gr.d_sum (f := fun j w => a j • f j n b w)
    (fun j _ => Gr.GCD.smul (Gr.CD.const (a j)) (h j)), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [d_constant_smul _ _ (h _),smul_add,mul_smul_comm]

theorem iterate_D_combineCharts (C : ChartConnection G) (a : ι → ℝ) (f : ι → ChartFamily G)
    (hf : ∀ j, chartSmooth (f j)) (r : ℕ) :
    C.D^[r] (combineCharts a f) = combineCharts a (fun j => C.D^[r] (f j)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterate_succ_apply',ih,D_combineCharts C a _ (fun j => iterate_D_smooth C (hf j) r)]
    simp only [iterate_succ_apply']

end Novikov.PathCalculus
