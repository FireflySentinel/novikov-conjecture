module

public import Novikov.PathSampling
public import Novikov.WordKernel

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open scoped NNReal

variable {G : Type*} [SeminormedGroup G] {n k : ℕ}

def tailVariation (b : Fin (n+1) → G) (i : Fin (n+1)) : ℝ :=
  Fin.reverseInduction (motive := fun _ => ℝ) (dist (b (Fin.last n)) 1)
    (fun j v => dist (b j.castSucc) (b j.succ) + v) i

@[simp] theorem tailVariation_last (b : Fin (n+1) → G) :
    tailVariation b (Fin.last n) = dist (b (Fin.last n)) 1 := by
  simp [tailVariation]

theorem tailVariation_cast (b : Fin (n+1) → G) (i : Fin n) :
    tailVariation b i.castSucc = dist (b i.castSucc) (b i.succ) + tailVariation b i.succ := by
  simp [tailVariation]

theorem tailVariation_zero (b : Fin (n+1) → G) :
    tailVariation b 0 = labelsVariation dist b := by
  have e := (Fin.sum_univ_succ (tailVariation b)).symm.trans (Fin.sum_univ_castSucc (tailVariation b))
  simp only [tailVariation_last, tailVariation_cast, Finset.sum_add_distrib] at e
  unfold labelsVariation
  linarith

theorem tailVariation_le (b : Fin (n+1) → G) (i j : Fin (n+1)) (h : i ≤ j) :
    dist (b i) (b j) + tailVariation b j ≤ tailVariation b i := by
  induction i using Fin.reverseInduction with
  | last =>
    have he := le_antisymm h (Fin.le_last j)
    rw [he,dist_self,zero_add]
  | cast i ih =>
    rcases h.eq_or_lt with he|hlt
    · rw [he,dist_self,zero_add]
    · have hi := ih (show i.succ ≤ j from hlt)
      rw [tailVariation_cast]
      linarith [dist_triangle (b i.castSucc) (b i.succ) (b j)]

theorem dist_one_le_tailVariation (b : Fin (n+1) → G) (i : Fin (n+1)) :
    dist (b i) 1 ≤ tailVariation b i := by
  have h := tailVariation_le b i (Fin.last n) (Fin.le_last i)
  rw [tailVariation_last] at h
  exact (dist_triangle _ _ _).trans h

theorem labelsVariation_mono (b : Fin (n+1) → G) (φ : Fin (k+1) → Fin (n+1))
    (hφ : Monotone φ) :
    labelsVariation dist (b ∘ φ) ≤ labelsVariation dist b := by
  have h (i : Fin (k+1)) : tailVariation (b ∘ φ) i ≤ tailVariation b (φ i) := by
    induction i using Fin.reverseInduction with
    | last =>
      rw [tailVariation_last]
      exact dist_one_le_tailVariation b _
    | cast i ih =>
      rw [tailVariation_cast]
      exact (add_le_add le_rfl ih).trans (tailVariation_le b _ _ (hφ (Fin.castSucc_le_succ i)))
  rw [← tailVariation_zero, ← tailVariation_zero]
  exact (h 0).trans ((le_add_of_nonneg_left dist_nonneg).trans
    (tailVariation_le b 0 (φ 0) (Fin.zero_le _)))

theorem Chart.cutIndex_monotone (v : Fin n → ℝ) : Monotone (cutIndex v) := by
  intro s t h
  change (Finset.univ.filter fun i => v i ≤ s).card ≤ (Finset.univ.filter fun i => v i ≤ t).card
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun i _ => (·.trans h)))

theorem pathVariation_le (c : Chart G n) :
    pathVariation dist c.path ≤ labelsVariation dist c.labels := by
  let p := c.path
  let t : Fin (p.jumps.card+1) → ℝ := Fin.cases (-1) (fun i => p.jumps.orderEmbOfFin rfl i)
  have ht : Monotone t := by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j =>
        simpa only [t,Fin.cases_zero,Fin.cases_succ] using
          (p.jump_bounds (p.jumps.orderEmbOfFin_mem rfl j)).1.le
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (Nat.not_succ_le_zero i.val h).elim
      | succ j =>
        simp only [t,Fin.cases_succ]
        exact (p.jumps.orderEmbOfFin rfl).monotone (Fin.succ_le_succ_iff.mp h)
  let φ := (Chart.cutIndex c.cuts) ∘ t
  have he : (Chart.canonical c.path).labels = c.labels ∘ φ := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  rw [pathVariation,he]
  exact labelsVariation_mono _ _ ((Chart.cutIndex_monotone _).comp ht)

theorem labelsVariation_append (c : Chart G n) (u : ℝ≥0) :
    labelsVariation dist (c.append 1 u).labels = labelsVariation dist c.labels := by
  unfold labelsVariation
  rw [Fin.sum_univ_castSucc]
  simp [Chart.append,← Fin.castSucc_succ]

theorem labelsVariation_translate (c : Chart G n) (g : G) :
    labelsVariation dist (c.translate g).labels ≤ labelsVariation dist c.labels + ‖g‖ := by
  simp only [labelsVariation,Chart.translate,dist_mul_left,dist_one_right]
  rw [add_assoc,add_comm ‖c.labels (Fin.last n)‖]
  exact add_le_add le_rfl (norm_mul_le' _ _)

def SingleLetter.cost : SingleLetter G → ℝ
  | .translate g => ‖g‖
  | _ => 0

theorem FullChart.variation_next (c : FullChart G) (a : SingleLetter G) :
    labelsVariation dist (c.next a).2.labels ≤ labelsVariation dist c.2.labels + a.cost := by
  cases a with
  | curvature => simp [next,SingleLetter.cost]
  | interval k u => simp [next,SingleLetter.cost,labelsVariation_append]
  | translate g =>
    simpa [next,SingleLetter.cost,norm_inv'] using labelsVariation_translate c.2 g⁻¹

theorem FullChart.variation_terminal (c : FullChart G) (l : List (SingleLetter G)) :
    labelsVariation dist (c.terminal l).2.labels ≤
      labelsVariation dist c.2.labels + (l.map SingleLetter.cost).sum := by
  induction l generalizing c with
  | nil => simp [terminal]
  | cons a l ih =>
    rw [terminal_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact (ih (c.next a)).trans (add_le_add (c.variation_next a) le_rfl)

theorem SmoothedWord.pathVariation_le (w : SmoothedWord G) :
    pathVariation dist w.path ≤ (w.letters.map SingleLetter.cost).sum := by
  have h : labelsVariation dist (standardChart G).2.labels = 0 := by
    simp [labelsVariation,standardChart]
  exact (PathCalculus.pathVariation_le _).trans
    (((standardChart G).variation_terminal w.letters).trans_eq (by rw [h,zero_add]))

end Novikov.PathCalculus
