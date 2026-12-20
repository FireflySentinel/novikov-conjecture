module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.RetainedSample
public import Novikov.Displacement

@[expose] public section

noncomputable section

open Bost MeasureTheory Filter
open scoped Matrix.Norms.Operator Classical

namespace Novikov.Cut

variable {G A d X : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {m : ℕ}

namespace SampleSummand

variable (F : SampleSummand α X d) (s : SamplePosition X G m) (r : ℝ)

def inCells : Prop :=
  (∀ i j, EntrySupported {F.g} (F.a i j)) ∧
  (∀ i j, F.L i j ≠ 0 → |s.q j - F.q₁| < 0.01 ∧
    (0.72 < F.q₁ → dist2 F.π₁ (translate F.g (s.μ j)) ≤ r / 4)) ∧
  (∀ i j, F.R i j ≠ 0 → |s.q j - F.q₂| < 0.01 ∧
    (0.72 < F.q₂ → dist2 F.π₂ (s.μ j) ≤ r / 4))

def leftBad (i : X) : Prop := s.bad r i F.q₁ F.π₁

def rightBad (i : X) : Prop :=
  min (s.q i) F.q₂ ≤ 0.72 ∨ r/2 < dist2 (translate F.g (s.μ i)) F.π₂

variable [Fintype d] [Fintype X]

def weight := ‖F.L‖ * ‖F.R‖ * blockNorm F.a

def leftWeight := ‖filterRows (fun i _ => F.leftBad s r i) F.L‖ * ‖F.R‖ * blockNorm F.a

def rightWeight := ‖F.L‖ * ‖filterRows (fun i _ => F.rightBad s r i) F.R‖ * blockNorm F.a

theorem value_bound : domNorm F.value ≤ Fintype.card d * F.weight := by
  apply (Sampling.domNorm_pairedTensor_le _ _ _).trans
  refine (mul_le_mul_of_nonneg_left (op_le_blockNorm F.a)
    (mul_nonneg (norm_nonneg F.L) (norm_nonneg F.R))).trans_eq ?_
  unfold weight
  ring

theorem discard_bound (hF : F.inCells s r) :
    domNorm (discardCLM (s.keep r) F.value) ≤
      Fintype.card d * (F.leftWeight s r + F.rightWeight s r) := by
  have hL (i j : X) (h : F.L i j ≠ 0) (h' : ¬s.keepOne r i j F.g) : F.leftBad s r i :=
    s.bad_of_not_keep (hF.2.1 i j h).1 (hF.2.1 i j h).2 h'
  have hR (i j : X) (h : F.R i j ≠ 0) (h' : ¬s.keepOne r j i F.g) : F.rightBad s r i :=
    s.bad_second_of_not_keep (hF.2.2 i j h).1 (hF.2.2 i j h).2 h'
  apply (s.discard_tensor_le r F.g F.L F.R F.a hF.1 _ _ hL hR).trans
  have h := op_le_blockNorm F.a
  unfold leftWeight rightWeight
  rw [mul_add (Fintype.card d : ℝ)]
  apply add_le_add
  · rw [mul_left_comm (Fintype.card d : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · rw [mul_left_comm (Fintype.card d : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

end SampleSummand

variable [Fintype d] [Fintype X]
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

local notation "T" => TransferMatrix α X d

attribute [local instance] transferMatrixNorm transferMatrixENorm transferMatrixComplete

theorem sampled_integral_bound {f : Ω → T} {b : Ω → ℝ}
    (hf : Integrable f ν) (hb : Integrable b ν) (h : ∀ᵐ u ∂ν, domNorm (f u) ≤ b u) :
    domNorm (∫ u, f u ∂ν) ≤ ∫ u, b u ∂ν := by
  have hi : Integrable (fun u => domNorm (f u)) ν := by
    rw [← memLp_one_iff_integrable] at hf ⊢
    exact domNorm_lipschitz.comp_memLp domNorm_zero hf
  exact (Sampling.domNorm_integral_le hf).trans (integral_mono_ae hi hb h)

theorem integral_value_bound {F : Ω → SampleSummand α X d}
    (hf : Integrable (fun u => (F u).value) ν)
    (hb : Integrable (fun u => (F u).weight) ν) :
    domNorm (∫ u, (F u).value ∂ν) ≤ Fintype.card d * ∫ u, (F u).weight ∂ν := by
  rw [← integral_const_mul]
  exact sampled_integral_bound hf (hb.const_mul _) (Eventually.of_forall fun u => (F u).value_bound)

theorem integral_discard_bound (s : SamplePosition X G m) (r : ℝ)
    {F : Ω → SampleSummand α X d} (hc : ∀ᵐ u ∂ν, (F u).inCells s r)
    (hf : Integrable (fun u => (F u).value) ν)
    (hl : Integrable (fun u => (F u).leftWeight s r) ν)
    (hr : Integrable (fun u => (F u).rightWeight s r) ν) :
    domNorm (discardCLM (s.keep r) (∫ u, (F u).value ∂ν)) ≤
      Fintype.card d * ((∫ u, (F u).leftWeight s r ∂ν) + (∫ u, (F u).rightWeight s r ∂ν)) := by
  let D : T →L[ℝ] T := discardCLM (s.keep r)
  change domNorm (D (∫ u, (F u).value ∂ν)) ≤ _
  refine le_trans (le_of_eq (congrArg domNorm (D.integral_comp_comm hf).symm)) ?_
  rw [← integral_add hl hr, ← integral_const_mul]
  exact sampled_integral_bound (D.integrable_comp hf) ((hl.add hr).const_mul _)
    (hc.mono fun u hu => (F u).discard_bound s r hu)

variable [DecidableEq d]

theorem cutoff_integral_bound (s : SamplePosition X G m) (r : ℝ)
    {F : Ω → SampleSummand α X d} (hc : ∀ᵐ u ∂ν, (F u).inCells s r)
    (hf : Integrable (fun u => (F u).value) ν)
    (hl : Integrable (fun u => (F u).leftWeight s r) ν)
    (hr : Integrable (fun u => (F u).rightWeight s r) ν) (E₀ : T)
    {x : ℝ} (hsize : 2 * (Fintype.card d : ℝ) ≤ Real.exp x)
    (hl' : (∫ u, (F u).leftWeight s r ∂ν) ≤ Real.exp (-100*x))
    (hr' : (∫ u, (F u).rightWeight s r ∂ν) ≤ Real.exp (-100*x)) :
    let v := E₀ + ∫ u, (F u).value ∂ν
    domNorm (s.cutoff r v E₀ - v) ≤ Real.exp (-99*x) := by
  dsimp only [SamplePosition.cutoff]
  rw [add_sub_cancel_left, add_sub_add_left_eq_sub, domNorm_sub_rev, ← discardCLM_apply]
  refine (integral_discard_bound s r hc hf hl hr).trans ?_
  calc
    _ ≤ Fintype.card d * (Real.exp (-100*x) + Real.exp (-100*x)) := by gcongr
    _ = 2 * (Fintype.card d : ℝ) * Real.exp (-100*x) := by ring
    _ ≤ Real.exp x * Real.exp (-100*x) := mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Novikov.Cut
