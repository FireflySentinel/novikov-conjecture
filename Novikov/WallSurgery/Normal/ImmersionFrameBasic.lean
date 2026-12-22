module

public import Novikov.WallSurgery.Normal.ImmersionCore
public import Novikov.WallSurgery.Normal.ImmersionInterior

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

def coreDim (r s j : ℕ) : ℕ := 1 + r + s + j

def coreCoords (r s j : ℕ) :
    (Fin (coreDim r s j) → ℝ) ≃L[ℝ] ℝ × (Fin r → ℝ) × (Fin s → ℝ) × (Fin j → ℝ) :=
  (((appendStab (1 + r + s) j).symm.trans
    (((appendStab (1 + r) s).symm.trans
      ((appendStab 1 r).symm.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin s → ℝ)))).prodCongr
        (ContinuousLinearEquiv.refl ℝ (Fin j → ℝ)))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ((Fin 1 → ℝ) × (Fin r → ℝ)) (Fin s → ℝ)
      (Fin j → ℝ))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ (Fin 1 → ℝ) (Fin r → ℝ)
      ((Fin s → ℝ) × (Fin j → ℝ))).trans
    ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.refl ℝ ((Fin r → ℝ) × (Fin s → ℝ) × (Fin j → ℝ)))))

def coreInput (r s j : ℕ) (z : HandleSphere q) :
    ((EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) ×
        (Fin (coreDim r s j) → ℝ)) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin r → ℝ) × (Fin s → ℝ) ×
        (Fin j → ℝ) :=
  let C := (coreCoords r s j).toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.snd ℝ _ _
  let T := (sphereEquiv z).toContinuousLinearMap.toLinearMap ∘ₗ
    (LinearMap.fst ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _).prod (LinearMap.fst ℝ _ _ ∘ₗ C)
  (T.prod (LinearMap.snd ℝ _ _ ∘ₗ LinearMap.fst ℝ _ _)).prod (LinearMap.snd ℝ _ _ ∘ₗ C)

theorem coreInput_apply (r s j : ℕ) (z : HandleSphere q)
    (Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
    (c : Fin (coreDim r s j) → ℝ) :
    coreInput r s j z (Y, c) = ((sphereEquiv z (Y.1, (coreCoords r s j c).1), Y.2),
      (coreCoords r s j c).2) := rfl

theorem injective_coreInput (r s j : ℕ) (z : HandleSphere q) :
    Injective (coreInput (m := m) r s j z) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨Y, c⟩ := x
  rw [coreInput_apply] at hx
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  have h4 := (map_eq_zero_iff _ (sphereEquiv z).injective).1 h1
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
  have h7 : coreCoords r s j c = 0 := Prod.ext h6 (Prod.ext h3.1 (Prod.ext h3.2.1 h3.2.2))
  exact Prod.ext (Prod.ext h5 h2) ((map_eq_zero_iff _ (coreCoords r s j).injective).1 h7)

def frameOp (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s) (b : InteriorPart V)
    (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :
    ((Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
  let D : (Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal b
  let Fp : ((Fin (k + 1) → ℝ) × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
    (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) := F.toFun (interiorVal b)
  Fp ∘L (D.prodMap (e.prodMap (ContinuousLinearMap.id ℝ (Fin s → ℝ))))

theorem frameOp_apply (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (b : InteriorPart V) (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (u : Fin (k + 1) → ℝ)
    (η : Fin ξ.rank → ℝ) (c : Fin s → ℝ) :
    frameOp F b e (u, η, c) = F.toFun (interiorVal b)
      (mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal b u, e η, c) := rfl

theorem bijective_frameOp (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (b : InteriorPart V) {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (h : IsFibreFrame (ξ.proj (φ (interiorVal b))) e p) : Bijective (frameOp F b e) := by
  have hPe : ∀ η, ξ.proj (φ (interiorVal b)) (e η) = e η := fun η => by
    rw [← h.right_inv]
    exact congrArg e (DFunLike.congr_fun h.left_inv η)
  have hD := bijective_mfderiv_interiorVal b
  refine ⟨fun x y hxy => ?_, fun t => ?_⟩
  · obtain ⟨u, η, c⟩ := x
    obtain ⟨u', η', c'⟩ := y
    rw [frameOp_apply, frameOp_apply] at hxy
    have h1 := (F.bijOn (interiorVal b)).injOn
      (x₁ := (mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal b u, e η, c))
      (hPe η)
      (x₂ := (mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal b u', e η', c'))
      (hPe η') hxy
    obtain ⟨a1, a2⟩ := Prod.ext_iff.1 h1
    obtain ⟨a3, a4⟩ := Prod.ext_iff.1 a2
    have a5 : η = η' := by
      have := congrArg p a3
      rwa [show p (e η) = η from DFunLike.congr_fun h.left_inv η,
        show p (e η') = η' from DFunLike.congr_fun h.left_inv η'] at this
    exact Prod.ext (hD.injective a1) (Prod.ext a5 a4)
  · obtain ⟨⟨v, w, c⟩, hw, ht⟩ := (F.bijOn (interiorVal b)).surjOn (mem_univ t)
    change ξ.proj (φ (interiorVal b)) w = w at hw
    have h1 : e (p w) = w := by
      rw [← h.right_inv] at hw
      exact hw
    obtain ⟨u, hu⟩ := hD.surjective v
    refine ⟨(u, p w, c), ?_⟩
    change F.toFun (interiorVal b)
      (mfderiv (closedModel (k + 1)) (manifoldModel (k + 1)) interiorVal b u, e (p w), c) = t
    rw [h1, hu]
    exact ht

def coreSolution (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (b : InteriorPart V) (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) {j : ℕ}
    (M : CoreMap (k + 1) q m ξ.rank s j) (z : HandleSphere q)
    (Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
    (c : Fin (coreDim ξ.rank s j) → ℝ) : (Fin (k + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
  let y := M (coreInput ξ.rank s j z (Y, c))
  (frameOp F b e).inverse (y.1, y.2.1, y.2.2.1)

def coreValue (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (b : InteriorPart V) (e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) {j : ℕ}
    (M : CoreMap (k + 1) q m ξ.rank s j) (z : HandleSphere q)
    (Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
    (c : Fin (coreDim ξ.rank s j) → ℝ) :
    TangentBundle (closedModel (k + 1)) (InteriorPart V) × (Fin (coreDim ξ.rank s j) → ℝ) :=
  let y := M (coreInput ξ.rank s j z (Y, c))
  let x := coreSolution F b e M z Y c
  (⟨b, x.1⟩, (coreCoords ξ.rank s j).symm (y.2.2.2.1, x.2.1, x.2.2, y.2.2.2.2))

theorem frameOp_coreSolution (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) s)
    (b : InteriorPart V) {e : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    {p : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ)}
    (h : IsFibreFrame (ξ.proj (φ (interiorVal b))) e p) {j : ℕ}
    (M : CoreMap (k + 1) q m ξ.rank s j) (z : HandleSphere q)
    (Y : EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
    (c : Fin (coreDim ξ.rank s j) → ℝ) :
    frameOp F b e (coreSolution F b e M z Y c) =
      ((M (coreInput ξ.rank s j z (Y, c))).1, (M (coreInput ξ.rank s j z (Y, c))).2.1,
        (M (coreInput ξ.rank s j z (Y, c))).2.2.1) := by
  have hb := bijective_frameOp F b h
  have h1 : (frameOp F b e).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (frameOp F b e).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  exact h1.self_apply_inverse _

end Mono

end Novikov.WallSurgery.Normal
