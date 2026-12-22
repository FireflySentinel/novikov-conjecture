module

public import Novikov.WallSurgery.Normal.ImmersionFrameMono

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel CompactManifold HandleSphere)

section Mono

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {k q m s : ℕ}
  {V : CompactManifold.{u} (manifoldModel (k + 1))} {φ : C(V, X)}

theorem homotopic_monoOfCore (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (j : ℕ) (b : C(I × HandleSphere q, InteriorPart V))
    (e : C(I × HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(I × HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf : ∀ w, IsFibreFrame (ξ.proj (φ (interiorVal (b w)))) (e w) (p w))
    (M : C(I × HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM : ∀ w, Bijective (M w))
    (b₀ b₁ : C(HandleSphere q, InteriorPart V))
    (e₀ e₁ : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p₀ p₁ : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf₀ : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b₀ z)))) (e₀ z) (p₀ z))
    (hf₁ : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b₁ z)))) (e₁ z) (p₁ z))
    (M₀ M₁ : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM₀ : ∀ z, Bijective (M₀ z))
    (hM₁ : ∀ z, Bijective (M₁ z))
    (h₀ : ∀ z, b (0, z) = b₀ z ∧ e (0, z) = e₀ z ∧ M (0, z) = M₀ z)
    (h₁ : ∀ z, b (1, z) = b₁ z ∧ e (1, z) = e₁ z ∧ M (1, z) = M₁ z) :
    (monoOfCore F j b₀ e₀ p₀ hf₀ M₀ hM₀).Homotopic (monoOfCore F j b₁ e₁ p₁ hf₁ M₁ hM₁) := by
  set bt : unitInterval → C(HandleSphere q, InteriorPart V) := fun t =>
    b.comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩ with hbt
  set et : unitInterval → C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) := fun t =>
    e.comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩ with het
  set pt : unitInterval → C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)) := fun t =>
    p.comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩ with hpt
  set Mt : unitInterval → C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j) := fun t =>
    M.comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩ with hMt
  set K : unitInterval → BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j) :=
    fun t => monoOfCore F j (bt t) (et t) (pt t) (fun z => hf (t, z)) (Mt t) fun z => hM (t, z)
    with hK
  have hKv : ∀ t w, (K t).toFun w = coreValue F (b (t, w.1.proj.1)) (e (t, w.1.proj.1))
      (M (t, w.1.proj.1)) w.1.proj.1 w.1.2 w.2 := fun t w => by
    rw [hK]
    exact monoOfCore_toFun F j (bt t) (et t) (pt t) _ (Mt t) _ w
  refine ⟨⟨K, ?_, ?_, ?_⟩⟩
  · have h1 : Continuous fun w : unitInterval × (TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin (coreDim ξ.rank s j) → ℝ)) =>
        (w.1, w.2.1.proj.1) :=
      continuous_fst.prodMk (continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp
        (continuous_fst.comp continuous_snd)))
    have h2 := continuous_coreValue F (b.continuous.comp h1) (e.continuous.comp h1)
      (p := fun w => p (w.1, w.2.1.proj.1)) (fun w => hf _) (M.continuous.comp h1)
      (t := fun w => w.2.1) (continuous_fst.comp continuous_snd) (c := fun w => w.2.2)
      (continuous_snd.comp continuous_snd)
    exact h2.congr fun w => (hKv w.1 w.2).symm
  · refine BundleMonomorphism.ext_toFun fun w => ?_
    rw [hKv, monoOfCore_toFun, (h₀ _).1, (h₀ _).2.1, (h₀ _).2.2]
  · refine BundleMonomorphism.ext_toFun fun w => ?_
    rw [hKv, monoOfCore_toFun, (h₁ _).1, (h₁ _).2.1, (h₁ _).2.2]

end Mono

end Novikov.WallSurgery.Normal
