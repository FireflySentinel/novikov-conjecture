module

public import NovikovDefinitions.HermitianTransfer

public import Novikov.Keep
public import Novikov.CutoffPath

@[expose] public section

noncomputable section

open Filter Bost WithLp
open scoped Matrix Matrix.Norms.Operator Topology

namespace Novikov.Cut

universe u v

variable {G : Type u} {A : Type v} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

variable [α.PreservesStar]

variable {m : ℕ} {X : Type u} [Fintype X] [DecidableEq X]

def assembleStage (s : SamplePosition X G m) (deg : X → ZMod 2)
    (v E₀ : TransferMatrix α X d) (n : ℕ) : TransferStage α d where
  X := X
  degree := deg
  μ := s.μ
  w := idemTrunc (truncDegree n) (s.cutoff (radius n) v E₀)
  E₀ := E₀

theorem assembleStage_estimate (s : SamplePosition X G m) (deg : X → ZMod 2)
    (v E₀ : TransferMatrix α X d) (n : ℕ) (x : ℝ)
    (Jc : Matrix d d ℂ) (hJ : Jcᴴ = Jc) (hJJ : Jc * Jc = 1) (b : HermitianForm (CutAlgebra α))
    (hm : 0 < m) (hx : 0 ≤ x) (hc : 2048 ≤ Real.exp x)
    (hsize : (Fintype.card d : ℝ)^2 ≤ Real.exp x)
    (hv : domNorm v + 1 ≤ Real.exp (2*x))
    (hd : domNorm (v - v * v) ≤ Real.exp (-99*x))
    (hu : domNorm (s.cutoff (radius n) v E₀ - v) ≤ Real.exp (-99*x))
    (hvo : star v * transferPairing α deg Jc = transferPairing α deg Jc * v)
    (hE : E₀ * E₀ = E₀) (hEo : star E₀ * transferPairing α deg Jc = transferPairing α deg Jc * E₀)
    (hEs : isScalar E₀)
    (hEp : Propagates s.positions 0 (Matrix.compRingEquiv _ _ _ E₀))
    (hvd : 4 * domNorm (v - v * v) < 1)
    (hclass : correctedClass v (transferPairing α deg Jc) hvd (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) hvo -
      blockClass E₀ (transferPairing α deg Jc) hE (transferPairing_star deg hJ)
        (transferPairing_sq deg hJJ) hEo = 2 • Witt.of b) :
    let S := assembleStage s deg v E₀ n
    S.hasClass Jc m b ∧ S.prop ≤ finalRadius m n ∧ S.norm ≤ Real.exp (4*x) ∧
    S.error ≤ Real.exp (-(83 + 89 * truncDegree n) * x) := by
  let u := s.cutoff (radius n) v E₀
  let J := transferPairing α deg Jc
  have hj : star J = J := transferPairing_star deg hJ
  have hjj : J * J = 1 := transferPairing_sq deg hJJ
  have huO : star u * J = J * u := s.cutoff_orthogonal deg Jc hvo hEo _
  obtain ⟨hu₁, hu₂⟩ := cutoff_scale_bounds hx hc hv hd hu
  have hud : 4 * domNorm (u-u*u) < 1 := cutoff_small_defect hx hc (domNorm_nonneg _) hu₂
  obtain ⟨hn, he, hdw, hfix⟩ := trunc_at_scale hx hc hsize hu₁ hu₂ (truncDegree n)
  refine ⟨?_, s.cutoff_trunc_propagation hm n hEp, hn, he⟩
  refine ⟨s.μ_card hm, hEs, le_antisymm ((propagation_le_iff le_rfl).mpr hEp)
    (propagation_nonneg _ _), star_idemTrunc_intertwine huO (truncDegree n),
    idemFix_mul_self_of_domNorm hdw, hE, hEo, hj, hjj,
    block_idemFix_adjoint (star_idemTrunc_intertwine huO (truncDegree n)), ?_⟩
  have h₁ := truncated_class hj hjj huO hud hdw hfix
  have h₂ := cutoff_class hx hc hv hd hu hj hjj hvo huO hvd hud
  have hclass' := (congrArg (fun c => c - blockClass E₀ J hE hj hjj hEo) (h₁.trans h₂)).trans hclass
  rw [correctedClass_eq_blockClass] at hclass'
  exact hclass'

theorem transfer_of_stage_estimates (b : HermitianForm (CutAlgebra α))
    (Jc : Matrix d d ℂ) (hJ : Jcᴴ = Jc) (hJJ : Jc * Jc = 1)
    (m : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ S : TransferStage α d,
      S.hasClass Jc m b ∧ S.prop ≤ finalRadius m n ∧ S.norm ≤ Real.exp (4 * (γ*n)) ∧
        S.error ≤ Real.exp (-(83 + 89 * truncDegree n) * (γ*n))) :
    HermitianTransfer b := by
  classical
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.1 h
  choose S hS using hn₀
  let f : ℕ → TransferStage α d := fun n => S (max n₀ n) (le_max_left _ _)
  have hf : ∀ᶠ n in atTop, (f n).hasClass Jc m b ∧
      (f n).prop ≤ finalRadius m n ∧ (f n).norm ≤ Real.exp (4 * (γ*n)) ∧
      (f n).error ≤ Real.exp (-(83+89 * truncDegree n)*(γ*n)) := by
    filter_upwards [eventually_ge_atTop n₀] with n hn
    unfold f
    simp only [max_eq_right hn]
    exact hS n hn
  refine ⟨d, inferInstance, inferInstance, Jc, hJ, hJJ, m, f, hf.mono (fun _ hn => hn.1),
    ?_, ⟨4*γ, ?_⟩, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (finalRadius_tendsto m)
      (Eventually.of_forall fun n => propagation_nonneg _ _) (hf.mono fun _ hn => hn.2.1)
  · exact hf.mono fun n hn => by rw [mul_assoc]; exact hn.2.2.1
  · intro c _
    apply littleO_of_exponential_bounds _ c
    intro M
    filter_upwards [hf, control_rate hγ M] with n hn hM
    have hp : 0 ≤ (f n).error := pairNorm_nonneg _
    rw [Real.norm_of_nonneg hp]
    refine hn.2.2.2.trans (Real.exp_le_exp.mpr ?_)
    rw [← mul_assoc, neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le_neg hM) (Nat.cast_nonneg n)

end Novikov.Cut
