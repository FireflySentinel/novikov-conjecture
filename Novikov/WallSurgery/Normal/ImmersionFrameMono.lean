module

public import Novikov.WallSurgery.Normal.ImmersionFrameContinuity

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

theorem exists_coreLinear (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (b : InteriorPart V) {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (hf : IsFibreFrame (ξ.proj (φ (interiorVal b))) e p) {j : ℕ}
    (M : CoreMap (k + 1) q m ξ.rank s j) (hM : Bijective M) (z : HandleSphere q) :
    ∃ L : ((EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (Fin (coreDim ξ.rank s j) → ℝ)) →ₗ[ℝ]
          (Fin (k + 1) → ℝ) × (Fin (coreDim ξ.rank s j) → ℝ),
      Injective L ∧ ∀ Y c, coreValue F b e M z Y c = (⟨b, (L (Y, c)).1⟩, (L (Y, c)).2) := by
  have hb := bijective_frameOp F b hf
  set T : ((Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) ≃L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
    (LinearEquiv.ofBijective (frameOp F b e).toLinearMap hb).toContinuousLinearEquiv
    with hT
  have hinv : (frameOp F b e).inverse = (T.symm : _ →L[ℝ] _) := by
    have h1 : frameOp F b e = (T : _ →L[ℝ] _) := rfl
    rw [h1, ContinuousLinearMap.inverse_equiv]
  set Y' := M.toLinearMap ∘ₗ coreInput (m := m) ξ.rank s j z with hY'
  set π₁ := (LinearMap.fst ℝ (Fin (k + 1) → ℝ) ((Fin ξ.rank → ℝ) × (Fin s → ℝ) × ℝ ×
    (Fin j → ℝ))) with hπ₁
  set rest := LinearMap.snd ℝ (Fin (k + 1) → ℝ) ((Fin ξ.rank → ℝ) × (Fin s → ℝ) × ℝ ×
    (Fin j → ℝ)) with hrest
  set W := (π₁.prod ((LinearMap.fst ℝ _ _ ∘ₗ rest).prod
    (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ rest))) ∘ₗ Y' with hW
  set X := T.symm.toLinearEquiv.toLinearMap ∘ₗ W with hX
  set O := (coreCoords ξ.rank s j).symm.toLinearEquiv.toLinearMap ∘ₗ
    ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ rest ∘ₗ Y').prod
      ((LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ X).prod
        ((LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ X).prod
          (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ rest ∘ₗ Y'))))
    with hO
  refine ⟨(LinearMap.fst ℝ _ _ ∘ₗ X).prod O, ?_, fun Y c => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    have h3 := (map_eq_zero_iff _ (coreCoords ξ.rank s j).symm.injective).1 h2
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h3
    obtain ⟨h4, h5, h6, h7⟩ := h3
    have h8 : X x = 0 := Prod.ext h1 (Prod.ext h5 h6)
    have h9 : W x = 0 := (map_eq_zero_iff _ T.symm.injective).1 h8
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h9
    obtain ⟨b1, b2, b3⟩ := h9
    have h10 : M (coreInput ξ.rank s j z x) = 0 :=
      Prod.ext b1 (Prod.ext b2 (Prod.ext b3 (Prod.ext h4 h7)))
    have h11 := (map_eq_zero_iff _ hM.injective).1 h10
    exact (map_eq_zero_iff _ (injective_coreInput ξ.rank s j z)).1 h11
  · have h1 : coreSolution F b e M z Y c = X (Y, c) :=
      DFunLike.congr_fun hinv _
    simp only [coreValue, h1]
    rfl

theorem exists_monoOfCore (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (j : ℕ) (b : C(HandleSphere q, InteriorPart V))
    (e : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b z)))) (e z) (p z))
    (M : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM : ∀ z, Bijective (M z)) :
    ∃ K : BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j),
      (∀ z v, K.base (z, v) = b z) ∧
      ∀ (x : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)))
        (Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
        (c : Fin (coreDim ξ.rank s j) → ℝ),
        ∃ (u : Fin (k + 1) → ℝ) (η : Fin ξ.rank → ℝ) (c₁ : Fin s → ℝ),
          K.toFun (⟨x, Y⟩, c) = (⟨b x.1, u⟩, (coreCoords ξ.rank s j).symm
            ((M x.1 ((sphereEquiv x.1 (Y.1, (coreCoords ξ.rank s j c).1), Y.2),
              (coreCoords ξ.rank s j c).2)).2.2.2.1, η, c₁,
              (M x.1 ((sphereEquiv x.1 (Y.1, (coreCoords ξ.rank s j c).1), Y.2),
                (coreCoords ξ.rank s j c).2)).2.2.2.2)) ∧
          F.toFun (interiorVal (b x.1))
              (mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal (b x.1) u,
                e x.1 η, c₁) =
            ((M x.1 ((sphereEquiv x.1 (Y.1, (coreCoords ξ.rank s j c).1), Y.2),
                (coreCoords ξ.rank s j c).2)).1,
              (M x.1 ((sphereEquiv x.1 (Y.1, (coreCoords ξ.rank s j c).1), Y.2),
                (coreCoords ξ.rank s j c).2)).2.1,
              (M x.1 ((sphereEquiv x.1 (Y.1, (coreCoords ξ.rank s j c).1), Y.2),
                (coreCoords ξ.rank s j c).2)).2.2.1) := by
  choose L hL hLv using fun z => exists_coreLinear F (b z) (hf z) (M z) (hM z) z
  have hc : Continuous fun w : TangentBundle (tubeModel q m)
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin (coreDim ξ.rank s j) → ℝ) =>
      coreValue F (b w.1.proj.1) (e w.1.proj.1) (M w.1.proj.1) w.1.proj.1 w.1.2 w.2 := by
    have h1 : Continuous fun w : TangentBundle (tubeModel q m)
        (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) × (Fin (coreDim ξ.rank s j) → ℝ) =>
        w.1.proj.1 :=
      continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp continuous_fst)
    exact continuous_coreValue F (b.continuous.comp h1) (e.continuous.comp h1)
      (p := fun w => p w.1.proj.1) (fun w => hf _) (M.continuous.comp h1) continuous_fst
      continuous_snd
  let K : BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V)
      (coreDim ξ.rank s j) :=
    { base := fun x => b x.1
      toFun := fun w => coreValue F (b w.1.proj.1) (e w.1.proj.1) (M w.1.proj.1) w.1.proj.1
        w.1.2 w.2
      continuous_toFun := hc
      linear := fun x => ⟨L x.1, hL x.1, fun Y c => hLv x.1 Y c⟩ }
  refine ⟨K, fun _ _ => rfl, fun x Y c => ?_⟩
  refine ⟨(coreSolution F (b x.1) (e x.1) (M x.1) x.1 Y c).1,
    (coreSolution F (b x.1) (e x.1) (M x.1) x.1 Y c).2.1,
    (coreSolution F (b x.1) (e x.1) (M x.1) x.1 Y c).2.2, rfl, ?_⟩
  exact frameOp_coreSolution F (b x.1) (hf x.1) (M x.1) x.1 Y c

def monoOfCore (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (j : ℕ) (b : C(HandleSphere q, InteriorPart V))
    (e : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b z)))) (e z) (p z))
    (M : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM : ∀ z, Bijective (M z)) :
    BundleMonomorphism (tubeModel q m) (closedModel (k + 1))
      (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (InteriorPart V) (coreDim ξ.rank s j) :=
  (exists_monoOfCore F j b e p hf M hM).choose

theorem monoOfCore_toFun (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (j : ℕ) (b : C(HandleSphere q, InteriorPart V))
    (e : C(HandleSphere q, (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)))
    (p : C(HandleSphere q, (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)))
    (hf : ∀ z, IsFibreFrame (ξ.proj (φ (interiorVal (b z)))) (e z) (p z))
    (M : C(HandleSphere q, CoreMap (k + 1) q m ξ.rank s j)) (hM : ∀ z, Bijective (M z))
    (w : TangentBundle (tubeModel q m) (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) ×
      (Fin (coreDim ξ.rank s j) → ℝ)) :
    (monoOfCore F j b e p hf M hM).toFun w =
      coreValue F (b w.1.proj.1) (e w.1.proj.1) (M w.1.proj.1) w.1.proj.1 w.1.2 w.2 := by
  obtain ⟨⟨x, Y⟩, c⟩ := w
  obtain ⟨u, η, c₁, h1, h2⟩ := (exists_monoOfCore F j b e p hf M hM).choose_spec.2 x Y c
  have h3 : (u, η, c₁) = coreSolution F (b x.1) (e x.1) (M x.1) x.1 Y c :=
    (bijective_frameOp F (b x.1) (hf x.1)).injective
      (h2.trans (frameOp_coreSolution F (b x.1) (hf x.1) (M x.1) x.1 Y c).symm)
  refine h1.trans ?_
  change _ = coreValue F (b x.1) (e x.1) (M x.1) x.1 Y c
  unfold coreValue
  dsimp only
  rw [← h3]
  rfl

end Mono

end Novikov.WallSurgery.Normal
