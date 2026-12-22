module

public import Novikov.WallSurgery.Normal.ImmersionFrameHomotopy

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

theorem monoOfCore_toFun_tangentMap
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s) (j : ℕ)
    {g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → InteriorPart V}
    (hg : IsSmoothImmersion (tubeModel q m) (closedModel (k + 1)) g)
    (b : C(HandleSphere q, InteriorPart V)) (hb : ∀ z, b z = g (z, 0))
    (e : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b z)))) (e z) (p z))
    (M : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM : ∀ z, Bijective (M z))
    (hMg : ∀ z, M z = tubeCore F (e z) (interiorVal ∘ g) z j)
    (w : TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin (coreDim ξ.rank s j) → ℝ)) :
    (monoOfCore F j b e p hf M hM).toFun w =
      (tangentMap (tubeModel q m) (closedModel (k + 1)) g ⟨(w.1.proj.1, 0), w.1.2⟩, w.2) := by
  obtain ⟨⟨x, Y⟩, c⟩ := w
  rw [monoOfCore_toFun]
  change coreValue F (b x.1) (e x.1) (M x.1) x.1 Y c =
    (tangentMap (tubeModel q m) (closedModel (k + 1)) g ⟨(x.1, 0), Y⟩, c)
  set z := x.1 with hz
  set u : Fin (k + 1) → ℝ :=
    mfderiv (tubeModel q m) (closedModel (k + 1)) g (z, 0) Y with hu
  have hD : mfderiv (tubeModel q m) (manifoldModel (k + 1)) (interiorVal ∘ g) (z, 0) Y =
      mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal (g (z, 0)) u := by
    have h1 := mfderiv_comp (z, (0 : EuclideanSpace ℝ (Fin (m + 1))))
      (contMDiff_interiorVal.mdifferentiableAt (by simp))
      (hg.contMDiff.mdifferentiableAt (x := (z, 0)) (by simp))
    exact DFunLike.congr_fun h1 Y
  have hy : M z (coreInput ξ.rank s j z (Y, c)) =
      ((frameOp F (b z) (e z) (u, (coreCoords ξ.rank s j c).2.1,
          (coreCoords ξ.rank s j c).2.2.1)).1,
        (frameOp F (b z) (e z) (u, (coreCoords ξ.rank s j c).2.1,
          (coreCoords ξ.rank s j c).2.2.1)).2.1,
        (frameOp F (b z) (e z) (u, (coreCoords ξ.rank s j c).2.1,
          (coreCoords ξ.rank s j c).2.2.1)).2.2,
        (coreCoords ξ.rank s j c).1, (coreCoords ξ.rank s j c).2.2.2) := by
    change M z ((sphereEquiv z (Y.1, (coreCoords ξ.rank s j c).1), Y.2),
      (coreCoords ξ.rank s j c).2) = _
    rw [hMg]
    refine (tubeCore_apply F (e z) (interiorVal ∘ g) z j _ _ _ _).trans ?_
    have h1 : tubeNormal (interiorVal ∘ g) z (sphereEquiv z (Y.1, (coreCoords ξ.rank s j c).1),
        Y.2) = ((mfderiv (tubeModel q m) (manifoldModel (k + 1)) (interiorVal ∘ g) (z, 0) Y :),
          (coreCoords ξ.rank s j c).1) := by
      rw [tubeNormal_apply]
      dsimp only
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [h1, hD]
    dsimp only
    rw [frameOp_apply, hb z]
    rfl
  have hsol : coreSolution F (b z) (e z) (M z) z Y c =
      (u, (coreCoords ξ.rank s j c).2.1, (coreCoords ξ.rank s j c).2.2.1) := by
    refine (bijective_frameOp F (b z) (hf z)).injective ?_
    exact (frameOp_coreSolution F (b z) (hf z) (M z) z Y c).trans
      (congrArg (fun y => (y.1, y.2.1, y.2.2.1)) hy)
  have h1 : (coreCoords ξ.rank s j).symm ((coreCoords ξ.rank s j c).1,
      (coreCoords ξ.rank s j c).2.1, (coreCoords ξ.rank s j c).2.2.1,
      (coreCoords ξ.rank s j c).2.2.2) = c :=
    (coreCoords ξ.rank s j).symm_apply_apply c
  simp only [coreValue, hsol, hy, h1]
  rw [hb z]
  rfl

theorem homotopic_stabilize_differential_monoOfCore
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s) (j : ℕ)
    {g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → InteriorPart V}
    (hg : IsSmoothImmersion (tubeModel q m) (closedModel (k + 1)) g)
    (b : C(HandleSphere q, InteriorPart V)) (hb : ∀ z, b z = g (z, 0))
    (e : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b z)))) (e z) (p z))
    (M : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM : ∀ z, Bijective (M z))
    (hMg : ∀ z, M z = tubeCore F (e z) (interiorVal ∘ g) z j) :
    (hg.differential.stabilize (coreDim ξ.rank s j) (Nat.zero_le _)).Homotopic
      (monoOfCore F j b e p hf M hM) := by
  set N := coreDim ξ.rank s j with hN
  have hval := monoOfCore_toFun_tangentMap F j hg b hb e p hf M hM hMg
  set sc : unitInterval → ℝ := fun t => 1 - (t : ℝ) with hsc
  set K : unitInterval → BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) N := fun t =>
    { base := fun x => g (x.1, sc t • x.2)
      toFun := fun w => (tangentMap (tubeModel q m) (closedModel (k + 1)) g
        ⟨(w.1.proj.1, sc t • w.1.proj.2), w.1.2⟩, w.2)
      continuous_toFun := by
        have hsplit : Continuous fun w : TangentBundle (tubeModel q m)
            (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ) =>
            equivTangentBundleProd (𝓡 (q - 1)) (HandleSphere q) (𝓡 (m + 1))
              (EuclideanSpace ℝ (Fin (m + 1))) w.1 :=
          (contMDiff_equivTangentBundleProd (n := 0)).continuous.comp continuous_fst
        have h2 := (tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).continuous.comp hsplit.snd
        have h3 := continuous_tubeTangent (q := q) (m := m)
          (v := fun w : (TangentBundle (tubeModel q m)
          (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ)) => w.1.2.1) (x := fun w : (TangentBundle (tubeModel q m)
          (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ)) => sc t • w.1.proj.2)
          (e := fun w : (TangentBundle (tubeModel q m)
          (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ)) => w.1.2.2) hsplit.fst
          (h2.fst.const_smul (sc t)) h2.snd
        exact ((hg.contMDiff.continuous_tangentMap (by simp)).comp h3).prodMk continuous_snd
      linear := fun x => by
        let D : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →ₗ[ℝ]
            (Fin (k + 1) → ℝ) :=
          (mfderiv (tubeModel q m) (closedModel (k + 1)) g (x.1, sc t • x.2)).toLinearMap
        exact ⟨D.prodMap LinearMap.id,
          Prod.map_injective.2 ⟨hg.injective_mfderiv _, injective_id⟩, fun _ _ => rfl⟩ } with hK
  refine ⟨⟨K, ?_, ?_, ?_⟩⟩
  · have hsplit : Continuous fun w : unitInterval × (TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ)) =>
        equivTangentBundleProd (𝓡 (q - 1)) (HandleSphere q) (𝓡 (m + 1))
          (EuclideanSpace ℝ (Fin (m + 1))) w.2.1 :=
      (contMDiff_equivTangentBundleProd (n := 0)).continuous.comp
        (continuous_fst.comp continuous_snd)
    have h2 := (tangentBundleModelSpaceHomeomorph (𝓡 (m + 1))).continuous.comp hsplit.snd
    have hs : Continuous fun w : unitInterval × (TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ)) => sc w.1 :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have h3 := continuous_tubeTangent (q := q) (m := m)
      (v := fun w : (unitInterval × (TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ))) => w.2.1.2.1) (x := fun w : (unitInterval × (TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ))) => sc w.1 • w.2.1.proj.2)
      (e := fun w : (unitInterval × (TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin N → ℝ))) => w.2.1.2.2) hsplit.fst
      (hs.smul h2.fst) h2.snd
    exact ((hg.contMDiff.continuous_tangentMap (by simp)).comp h3).prodMk
      (continuous_snd.comp continuous_snd)
  · refine BundleMonomorphism.ext_toFun fun w => ?_
    obtain ⟨⟨x, Y⟩, c⟩ := w
    have h1 : sc 0 = 1 := by simp [hsc]
    change (tangentMap (tubeModel q m) (closedModel (k + 1)) g ⟨(x.1, sc 0 • x.2), Y⟩, c) = _
    rw [h1, one_smul]
    refine Prod.ext rfl (funext fun i => ?_)
    simp [BundleMonomorphism.stabilize, IsSmoothImmersion.differential]
  · refine BundleMonomorphism.ext_toFun fun w => ?_
    rw [hval]
    have h1 : sc 1 = 0 := by simp [hsc]
    change (tangentMap (tubeModel q m) (closedModel (k + 1)) g
      ⟨(w.1.proj.1, sc 1 • w.1.proj.2), w.1.2⟩, w.2) = _
    rw [h1, zero_smul]

end Mono

end Novikov.WallSurgery.Normal
