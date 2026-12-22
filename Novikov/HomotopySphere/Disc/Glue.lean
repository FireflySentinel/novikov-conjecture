module

public import Novikov.HomotopySphere.PuncturedGluing
public import Novikov.HomotopySphere.SumDefinition
public import Novikov.HomotopySphere.Framed.SumLemma.Neck

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)
open Framed.SumLemma (inversion norm_inversion inversion_ne_zero inversion_inversion)

variable {n : ℕ}

open Classical in
def ballFlip (z : openUnitBall n) : openUnitBall n :=
  if h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 then
    ⟨inversion (z : EuclideanSpace ℝ (Fin n)), by
      have hz := mem_ball_zero_iff.1 z.2
      refine mem_ball_zero_iff.2 ?_
      rw [norm_inversion h hz.le]
      exact sub_lt_self 1 (norm_pos_iff.2 h)⟩
  else z

theorem coe_ballFlip {z : openUnitBall n} (h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    (ballFlip z : EuclideanSpace ℝ (Fin n)) = inversion (z : EuclideanSpace ℝ (Fin n)) := by
  simp only [ballFlip, dite_eq_left h]

theorem norm_ballFlip {z : openUnitBall n} (h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    ‖(ballFlip z : EuclideanSpace ℝ (Fin n))‖ = 1 - ‖(z : EuclideanSpace ℝ (Fin n))‖ := by
  rw [coe_ballFlip h, norm_inversion h (mem_ball_zero_iff.1 z.2).le]

theorem ballFlip_ne_zero {z : openUnitBall n} (h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    (ballFlip z : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  rw [coe_ballFlip h]
  exact inversion_ne_zero h (mem_ball_zero_iff.1 z.2)

theorem ballFlip_ballFlip {z : openUnitBall n} (h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    ballFlip (ballFlip z) = z := by
  refine Subtype.ext ?_
  rw [coe_ballFlip (ballFlip_ne_zero h), coe_ballFlip h,
    inversion_inversion h (mem_ball_zero_iff.1 z.2)]

theorem contMDiffAt_ballFlip {z : openUnitBall n} (h : (z : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ ballFlip z := by
  refine contMDiffAt_opens ?_
  have hd : ContDiffAt ℝ ∞ (inversion (n := n)) (z : EuclideanSpace ℝ (Fin n)) := by
    have hnorm := contDiffAt_norm ℝ (n := ∞) h
    exact ((contDiffAt_const.sub hnorm).div hnorm (norm_ne_zero_iff.2 h)).smul contDiffAt_id
  have h₁ : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (fun y : openUnitBall n =>
      inversion (y : EuclideanSpace ℝ (Fin n))) z :=
    hd.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  refine h₁.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ y : openUnitBall n in 𝓝 z, (y : EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    continuous_subtype_val.continuousAt.eventually_ne h
  filter_upwards [hne] with y hy using coe_ballFlip hy

theorem small_of_secondCountable (X : Type*) [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  have := hBc.to_subtype
  refine small_of_injective (β := Set B) (f := fun x => {b : B | x ∈ (b : Set X)})
    fun x y h => ?_
  by_contra hxy
  obtain ⟨U, hU, hxU, hyU⟩ := hB.exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set X) from hxy) isOpen_compl_singleton
  have h' := Set.ext_iff.mp h ⟨U, hU⟩
  exact hyU (h'.mp hxU) rfl

structure Gluing (M₁ M₂ : CompactManifold.{u} (closedModel n)) (d₁ : openUnitBall n → M₁)
    (d₂ : openUnitBall n → M₂) where
  total : CompactManifold.{u} (closedModel n)
  old₁ : CompactManifold.puncture M₁ (d₁ (ballCenter n)) → total
  old₂ : CompactManifold.puncture M₂ (d₂ (ballCenter n)) → total
  old₁_isSmoothOpenEmbedding : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₁
  old₂_isSmoothOpenEmbedding : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₂
  covers : range old₁ ∪ range old₂ = univ
  old_eq_old : ∀ a b, old₁ a = old₂ b ↔
    ∃ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧ d₁ z = a ∧ d₂ (ballFlip z) = b

theorem nonempty_gluing [NeZero n] (M₁ M₂ : CompactManifold.{u} (closedModel n))
    (d₁ : openUnitBall n → M₁) (d₂ : openUnitBall n → M₂)
    (h₁ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁)
    (h₂ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₂) :
    Nonempty (Gluing M₁ M₂ d₁ d₂) := by
  have hne : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 ↔ z ≠ ballCenter n :=
    fun z => not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hball : ∀ r < (1 : ℝ),
      IsCompact {z : openUnitBall n | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ r} := by
    intro r hr
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    have e : Subtype.val '' {z : openUnitBall n | ‖(z : EuclideanSpace ℝ (Fin n))‖ ≤ r} =
        closedBall 0 r := by
      refine Subset.antisymm ?_ fun v hv => ⟨⟨v, mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hv).trans_lt hr)⟩, mem_closedBall_zero_iff.1 hv, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      exact mem_closedBall_zero_iff.2 hz
    rw [e]
    exact isCompact_closedBall 0 r
  have hz₀ : ∃ z : openUnitBall n, z ≠ ballCenter n := by
    refine ⟨⟨EuclideanSpace.single 0 (1 / 2), mem_ball_zero_iff.2 ?_⟩, fun h => ?_⟩
    · rw [PiLp.norm_single]
      norm_num
    · have h' := congrArg (fun z : openUnitBall n => (z : EuclideanSpace ℝ (Fin n)) 0) h
      simp [ballCenter] at h'
  obtain ⟨W, o₁, o₂, ho₁, ho₂, hc, he⟩ := exists_puncturedGluing M₁ M₂ d₁ d₂ h₁ h₂ (ballCenter n)
    ballFlip (fun z => ‖(z : EuclideanSpace ℝ (Fin n))‖)
    (continuous_norm.comp continuous_subtype_val) (fun _ => norm_nonneg _)
    (fun _ => norm_eq_zero.trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩) hball
    (fun h => (hne _).1 (ballFlip_ne_zero ((hne _).2 h)))
    (fun h => ballFlip_ballFlip ((hne _).2 h)) (fun _ h => norm_ballFlip ((hne _).2 h))
    (fun _ h => contMDiffAt_ballFlip ((hne _).2 h)) hz₀
  exact ⟨{
    total := W
    old₁ := o₁
    old₂ := o₂
    old₁_isSmoothOpenEmbedding := ho₁
    old₂_isSmoothOpenEmbedding := ho₂
    covers := hc
    old_eq_old := fun a b => (he a b).trans
      (exists_congr fun _ => and_congr_left' (hne _).symm) }⟩

end Novikov.HomotopySphere
