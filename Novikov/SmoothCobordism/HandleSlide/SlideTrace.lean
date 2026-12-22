module

public import Novikov.SmoothCobordism.Rearrange.Isotopy
public import Novikov.SmoothCobordism.Level.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Level

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_field_of_isotopy_trace (ξ : f.GradientLikeField) {a b : ℝ} (L : f.Level a)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc a b)
    (F : Isotopy L.manifold L.manifold)
    (hF : F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) L.manifold)
      (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) L.manifold))
    (h0 : F.slice 0 = Homeomorph.refl L.manifold)
    (hsupp : F.support ⊆ (manifoldModel (k + 1)).interior L.manifold) :
    ∃ (η : f.GradientLikeField) (τ : ℝ → unitInterval), EqOn (fun x => (η.toFun x :
          (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) (f ⁻¹' Ioo a b)ᶜ ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧
      (∀ p ∈ f.criticalPoints, a < f p →
        L.incl ⁻¹' η.leftHandSet p = F.slice 1 '' (L.incl ⁻¹' ξ.leftHandSet p)) ∧
      (∀ p ∈ f.criticalPoints, f p < a →
        L.incl ⁻¹' η.rightHandSet p = L.incl ⁻¹' ξ.rightHandSet p) ∧
      Continuous τ ∧ τ 0 = 0 ∧ τ (b - a) = 1 ∧
      ∀ y : L.manifold, ∀ s ∈ Icc 0 (b - a), L.incl y ∈ Level.hitSet η (a + s) ∧
        L.incl ((F.slice (τ s)).symm y) ∈ Level.hitSet ξ (a + s) ∧
        Level.hitPoint η (a + s) (L.incl y) =
          Level.hitPoint ξ (a + s) (L.incl ((F.slice (τ s)).symm y)) := by
  obtain ⟨η, h1, h2, h3, h4, τ, hτ, hτ0, hτ1, htr⟩ :=
    ξ.exists_field_of_isotopy_flow L ha hab hb hreg F hF h0 hsupp
  refine ⟨η, τ, h1, h2, h3, h4, hτ, hτ0, hτ1, fun y s hs => ?_⟩
  obtain ⟨t₁, t₂, e, hv⟩ := htr y s hs
  have hlv (z : L.manifold) : f (L.incl z) = a := by
    have h : L.incl z ∈ f.toFun ⁻¹' {a} := L.range_eq ▸ mem_range_self z
    exact h
  have hmem (z : L.manifold) : f (L.incl z) ∈ Ioo (0 : ℝ) 1 ∧ L.incl z ∉ f.criticalPoints := by
    rw [hlv]
    exact ⟨⟨ha, hab.trans hb⟩, fun h => hreg _ h ((hlv z).symm ▸ ⟨le_rfl, hab.le⟩)⟩
  have hη : L.incl y ∈ Level.hitSet η (a + s) := ⟨(hmem y).1, (hmem y).2, t₁, hv⟩
  have hv' : f (Rearrange.flow ξ t₂ (L.incl ((F.slice (τ s)).symm y))) = a + s := by
    rw [← e]
    exact hv
  have hξ : L.incl ((F.slice (τ s)).symm y) ∈ Level.hitSet ξ (a + s) :=
    ⟨(hmem _).1, (hmem _).2, t₂, hv'⟩
  refine ⟨hη, hξ, ?_⟩
  change Rearrange.flow η (Level.hitTime η (a + s) (L.incl y)) (L.incl y) =
    Rearrange.flow ξ (Level.hitTime ξ (a + s) (L.incl ((F.slice (τ s)).symm y)))
      (L.incl ((F.slice (τ s)).symm y))
  rw [Level.hitTime_eq hη hv, Level.hitTime_eq hξ hv', e]

end Novikov.SmoothCobordism.HandleSlide
