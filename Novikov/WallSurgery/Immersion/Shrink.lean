module

public import Novikov.WallSurgery.Immersion.Tube
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {d m : ℕ}

local notation "𝔼₁" => EuclideanSpace ℝ (Fin d)

local notation "F₁" => EuclideanSpace ℝ (Fin (m + 1))

local notation "S" => HandleSphere (d + 1)

local notation "𝕀" => tubeModel (d + 1) m

theorem isOpenEmbedding_capShrink {κ : ℝ} (hκ : κ ≠ 0) :
    IsOpenEmbedding (capShrink (d := d) (m := m) κ 1) := by
  have h : capShrink (d := d) (m := m) κ 1 =
      Prod.map id (Homeomorph.smulOfNeZero κ hκ ∘ OpenPartialHomeomorph.univUnitBall) := by
    funext p
    refine Prod.ext rfl ?_
    change capRadial κ 1 p.2 = κ • ((√(1 + ‖p.2‖ ^ 2))⁻¹ • p.2)
    rw [capRadial, sub_self, zero_add, one_mul, mul_smul]
  rw [h]
  exact IsOpenEmbedding.id.prodMap ((Homeomorph.smulOfNeZero κ hκ).isOpenEmbedding.comp
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl))

theorem contMDiff_capShrink_time (κ : ℝ) : ContMDiff ((𝓡∂ 1).prod 𝕀) 𝕀 ∞
    fun q : unitInterval × (S × F₁) => capShrink (d := d) (m := m) κ (q.1 : ℝ) q.2 := by
  have h : ContDiff ℝ ∞ fun w : ℝ × F₁ => capRadial κ w.1 w.2 := by
    have hs : ContDiff ℝ ∞ fun w : ℝ × F₁ => √(1 + ‖w.2‖ ^ 2) :=
      (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).sqrt fun w => by
        change 1 + ‖w.2‖ ^ 2 ≠ 0
        positivity
    exact ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (contDiff_const.mul
      (hs.inv fun w => by positivity)))).smul contDiff_snd
  have h1 : ContMDiff ((𝓡∂ 1).prod 𝕀) 𝓘(ℝ, ℝ) ∞ fun q : unitInterval × (S × F₁) => (q.1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡∂ 1).prod 𝕀) 𝓘(ℝ, F₁) ∞ fun q : unitInterval × (S × F₁) => q.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  exact (contMDiff_fst.comp contMDiff_snd).prodMk (h.contMDiff.comp (h1.prodMk_space h2))

theorem bijective_mfderiv_capShrink {κ τ : ℝ} (hκ : 0 < κ) (hτ : τ ∈ unitInterval)
    (p : S × F₁) : Bijective (mfderiv 𝕀 𝕀 (capShrink (d := d) (m := m) κ τ) p) := by
  have h : ∀ v : 𝔼₁ × F₁, (show 𝔼₁ × F₁ from mfderiv 𝕀 𝕀 (capShrink (d := d) (m := m) κ τ) p v) =
      (v.1, capRadialDeriv κ τ p.2 v.2) := fun v =>
    congrArg (fun q : TangentBundle 𝕀 (S × F₁) => (show 𝔼₁ × F₁ from q.snd))
      (tangentMap_capShrink (d := d) (m := m) κ τ ⟨p, v⟩)
  set D : 𝔼₁ × F₁ →ₗ[ℝ] 𝔼₁ × F₁ :=
    (mfderiv 𝕀 𝕀 (capShrink (d := d) (m := m) κ τ) p).toLinearMap with hD
  have hi : Injective D := fun a b hab => by
    have e := (h a).symm.trans (hab.trans (h b))
    exact Prod.ext (congrArg Prod.fst e :)
      (injective_capRadialDeriv hκ hτ p.2 (congrArg Prod.snd e :))
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

end Novikov.WallSurgery
