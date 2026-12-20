module

public import Novikov.PositionMeasurable
public import Novikov.PairWordBound

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords
open scoped Classical ENNReal

variable {G : Type*} [Group G] [Countable G] {m : ℕ} (w : SmoothedWord G)
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (i : RowIndex G)

theorem rowMass_expansion (h : w.path.jumps.card ≤ m) :
    (w.weightedRows C weight i).variation univ =
      ∑ I ∈ (chartAxes m).powerset, ‖monomialTerm C i w I (fun k => weight k / weight i)‖ₑ := by
  rw [w.weightedRows_mass_eq]
  refine Finset.sum_of_injOn (fun J => (w.output J).monomial) ?_ ?_ ?_ ?_
  · intro J _ K _ hJK
    exact w.output_injective (RowIndex.ext ((w.output_path J).trans (w.output_path K).symm) hJK)
  · intro J _
    apply Finset.mem_powerset.mpr
    apply (w.output J).monomial_axes.trans
    have hn : (w.output J).1.1 ≤ m := by rw [← RowIndex.card_jumps,w.output_path]; exact h
    exact Finset.Ico_subset_Ico le_rfl (by exact_mod_cast hn)
  · intro I _ hn
    have hI : ∀ J, (w.output J).monomial ≠ I :=
      fun J he => hn ⟨J,Finset.mem_univ _,he⟩
    simp [monomialTerm,hI]
  · intro J _
    rw [monomialTerm_eq _ _ _ _ _ J rfl,SmoothedWord.weightedRowCoefficient,mul_div_assoc]

def sideMass (q : IntegratedWord m) (g : Fin (m+1) → G) (t : Side) (u : Times m) : ℝ≥0∞ :=
  if h : longTimes q u then
    ((kernelSide q u g h.1 h.2 t).weightedRows C weight i).variation univ else 0

theorem sideMass_aemeasurable (q : IntegratedWord m) (g : Fin (m+1) → G) (t : Side)
    (hC : Invariant C) (hq : NormalWord q.word) (hw : Measurable weight) :
    AEMeasurable (sideMass C weight i q g t) (volume.restrict (orthant m)) := by
  have he : sideMass C weight i q g t = fun u =>
      ∑ I ∈ (chartAxes m).powerset, ‖monomialAt q g t C i I (fun k => weight k / weight i) u‖ₑ := by
    funext u
    by_cases h : longTimes q u
    · simp only [sideMass,monomialAt,dite_eq_left h]
      exact rowMass_expansion _ _ _ _ (kernelSide_jumps g h.1 h.2 t)
    · simp [sideMass,monomialAt,h]
  rw [he]
  exact Finset.aemeasurable_fun_sum _ fun I _ =>
    (monomialAt_aemeasurable q g t C i hC hq I _ (hw.div_const _)).enorm

end Novikov.PathCalculus
