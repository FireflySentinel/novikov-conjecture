module

public import Novikov.WallSurgery.Odd.FingerFlatFiber

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

variable {c : ℝ} (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')

theorem sheetX_scaled (u : S) (w : F₂) :
    sheetX f i a ℓ σ x1 z1 (c • initCoords k u.1, 3 + c * lastCoord k u.1, (20 : ℝ) • w) =
      a⁻¹ • f i (capSphere' false (σ • ballSquash ((20 : ℝ) • w) +
        (fingerTime (3 + c * lastCoord k u.1) / 3) • z1),
        ℓ (flatShift σ x1 c u, flatTime c u)) := by
  unfold sheetX chartTube chartShift flatShift flatTime
  rfl

include D

theorem exists_small_scale : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧
    ∀ u : S, ‖ℓ (flatShift σ x1 c u, flatTime c u)‖ < r := by
  have cN : Continuous fun p : ℝ × S => ℓ (flatShift σ x1 p.1 p.2, flatTime p.1 p.2) :=
    ℓ.continuous.comp ((continuous_flatShift σ x1).prodMk continuous_flatTime)
  have N0 (u : S) : ℓ (flatShift σ x1 0 u, flatTime 0 u) = 0 := by
    rw [flatShift_zero, flatTime_zero]
    exact map_zero ℓ
  have small : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ u ∈ (univ : Set S),
      ‖ℓ (flatShift σ x1 c u, flatTime c u)‖ < r := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    refine cN.norm.continuousAt.eventually_lt_const ?_
    change ‖ℓ (flatShift σ x1 0 u, flatTime 0 u)‖ < r
    rw [N0, norm_zero]
    exact D.germ.pos
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 small
  refine ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ) (by norm_num), min_le_right _ _,
    fun u => h ?_ u (mem_univ u)⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hδ) (by norm_num))]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

theorem scaled_notMem_fingerCut (c0 : 0 < c) (c4 : c ≤ 1 / 4) (u : S) :
    chartBase (f i) ℓ σ x1 z1 (c • initCoords k u.1, 3 + c * lastCoord k u.1, (20 : ℝ) • e') ∉
      fingerCut f H i ℓ σ x1 z1 := by
  rintro (h | ⟨v', hv', h⟩)
  · rcases (chartBase_mem_coreUnion D _).1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · change 3 + c * lastCoord k u.1 = 0 at h1
      have := abs_le.1 ((lastCoord_le_norm u.1).trans (mem_sphere_zero_iff_norm.1 u.2).le)
      nlinarith [this.1]
    · change c • initCoords k u.1 = 0 at h1
      change 3 + c * lastCoord k u.1 = 3 at h2
      have h3 : c * lastCoord k u.1 = 0 := by linarith
      exact initCoords_lastCoord_ne u ((smul_eq_zero.1 h1).resolve_left c0.ne')
        ((mul_eq_zero.1 h3).resolve_left c0.ne')
  · have hv := (isOpenEmbedding_chartBase D.source D.offset.σpos).injective h
    rw [hv] at hv'
    have h3 : ‖(20 : ℝ) • e'‖ ≤ 10 := hv'.2.2
    rw [norm_smul, D.unit, mul_one, Real.norm_of_nonneg (by norm_num)] at h3
    norm_num at h3

end Setting

end Novikov.WallSurgery.Odd
