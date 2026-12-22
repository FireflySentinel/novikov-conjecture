module

public import Novikov.WallSurgery.Normal.ImmersionFrameBasic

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

theorem continuous_coreValue (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    {j : ℕ} {Z : Type*} [TopologicalSpace Z] {b : Z → InteriorPart V} (hb : Continuous b)
    {e : Z → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} (he : Continuous e)
    {p : Z → (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (hf : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b z)))) (e z) (p z))
    {M : Z → CoreMap (k + 1) q m ξ.rank s j} (hM : Continuous M)
    {t : Z → TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))}
    (ht : Continuous t) {c : Z → Fin (coreDim ξ.rank s j) → ℝ} (hc : Continuous c) :
    Continuous fun z => coreValue F (b z) (e z) (M z) (t z).proj.1 (t z).2 (c z) := by
  have hsplit : Continuous fun z => equivTangentBundleProd (𝓡 (q - 1)) (HandleSphere q)
      (𝓡 (m + 1)) (EuclideanSpace ℝ (Fin (m + 1))) (t z) :=
    (contMDiff_equivTangentBundleProd (n := 0)).continuous.comp ht
  have h1 : Continuous fun z => sphereEquiv (t z).proj.1
      ((show EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)) from (t z).2).1,
        (coreCoords ξ.rank s j (c z)).1) :=
    continuous_sphereEquiv hsplit.fst ((coreCoords ξ.rank s j).continuous.comp hc).fst
  have h2 : Continuous fun z => (show EuclideanSpace ℝ (Fin (q - 1)) ×
      EuclideanSpace ℝ (Fin (m + 1)) from (t z).2).2 :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).continuous).comp
      hsplit.snd
  have hin : Continuous fun z => coreInput ξ.rank s j (t z).proj.1 ((t z).2, c z) :=
    (h1.prodMk h2).prodMk ((coreCoords ξ.rank s j).continuous.comp hc).snd
  have hy : Continuous fun z => M z (coreInput ξ.rank s j (t z).proj.1 ((t z).2, c z)) :=
    hM.clm_apply hin
  have hsolve := continuous_solve_tangent (J := closedModel (k + 1)) (N := InteriorPart V)
    (C := (Fin ξ.rank → ℝ) × (Fin s → ℝ))
    (W := (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) hb
    (fun z => frameOp F (b z) (e z)) (fun z => bijective_frameOp F (b z) (hf z)) (by
      have h3 : Continuous fun w : {w : Z × TangentBundle (closedModel (k + 1)) (InteriorPart V) ×
          (Fin ξ.rank → ℝ) × (Fin s → ℝ) // w.2.1.proj = b w.1} =>
          F.toFun (tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal
              w.1.2.1).proj
            ((tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal w.1.2.1).2,
              e w.1.1 w.1.2.2.1, w.1.2.2.2) := by
        have h4 : Continuous fun w : {w : Z × TangentBundle (closedModel (k + 1))
            (InteriorPart V) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) // w.2.1.proj = b w.1} =>
            (tangentMap (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal w.1.2.1,
              e w.1.1 w.1.2.2.1, w.1.2.2.2) :=
          ((contMDiff_interiorVal.continuous_tangentMap (by simp)).comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
            (((he.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
              (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
                continuous_subtype_val)))).prodMk
              (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
                continuous_subtype_val))))
        exact F.continuous.comp h4
      refine h3.congr fun w => ?_
      obtain ⟨⟨z, ⟨x, v⟩, η, c'⟩, hw⟩ := w
      change x = b z at hw
      subst hw
      rfl)
    (y := id) continuous_id
    (w := fun z => ((M z (coreInput ξ.rank s j (t z).proj.1 ((t z).2, c z))).1,
      (M z (coreInput ξ.rank s j (t z).proj.1 ((t z).2, c z))).2.1,
      (M z (coreInput ξ.rank s j (t z).proj.1 ((t z).2, c z))).2.2.1))
    (hy.fst.prodMk (hy.snd.fst.prodMk hy.snd.snd.fst))
    (fun z => (coreSolution F (b z) (e z) (M z) (t z).proj.1 (t z).2 (c z)).1)
    (fun z => (coreSolution F (b z) (e z) (M z) (t z).proj.1 (t z).2 (c z)).2)
    fun z => frameOp_coreSolution F (b z) (hf z) (M z) _ _ _
  exact hsolve.1.prodMk ((coreCoords ξ.rank s j).symm.continuous.comp
    (hy.snd.snd.snd.fst.prodMk (hsolve.2.fst.prodMk (hsolve.2.snd.prodMk hy.snd.snd.snd.snd))))

end Mono

end Novikov.WallSurgery.Normal
