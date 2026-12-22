module

public import Novikov.HomotopySphere.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall HandleSphere)

def puncturedMap {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : Injective f) (x : X) :
    TopCat.of ({x}ᶜ : Set X) ⟶ TopCat.of ({f x}ᶜ : Set Y) :=
  TopCat.ofHom ⟨fun z => ⟨f z.1, fun h => z.2 (hf h)⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

def injectiveLocalHomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) (hf : Injective f) (x : X)
    (n : ℕ) : localIntegralHomology X x n →ₗ[ℤ] localIntegralHomology Y (f x) n :=
  (HomologicalComplex.homologyMap (cokernel.map
    (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
    (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
    (integralSingularChainFunctor.map (puncturedMap f hf x))
    (integralSingularChainFunctor.map f)
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl)) n).hom

variable {n : ℕ}

def PreservesOrientationAt (M N : OrientedHomotopySphere.{u} n) (U : Opens M.space)
    (f : U → N.space) (hf : IsOpenEmbedding f) (x : U) : Prop :=
  ∃ c : localIntegralHomology (TopCat.of U) x n,
    injectiveLocalHomologyMap (Y := M.space)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective x n c =
      localIntegralHomologyMap M.space x.1 n M.fundamentalClass ∧
    injectiveLocalHomologyMap (X := TopCat.of U) (Y := N.space)
        (TopCat.ofHom ⟨f, hf.continuous⟩) hf.injective x n c =
      localIntegralHomologyMap N.space (f x) n N.fundamentalClass

def puncture (M : OrientedHomotopySphere.{u} n) (p : M.space) : Opens M.space :=
  ⟨{p}ᶜ, isOpen_compl_singleton⟩

def ballCenter (n : ℕ) : openUnitBall n :=
  ⟨0, mem_ball_self one_pos⟩

structure ConnectedSum (M₁ M₂ M : OrientedHomotopySphere.{u} n) where
  disc₁ : openUnitBall n → M₁.space
  disc₂ : openUnitBall n → M₂.space
  disc₁_isSmoothOpenEmbedding : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) disc₁
  disc₂_isSmoothOpenEmbedding : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) disc₂
  old₁ : puncture M₁ (disc₁ (ballCenter n)) → M.space
  old₂ : puncture M₂ (disc₂ (ballCenter n)) → M.space
  old₁_isSmoothOpenEmbedding : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₁
  old₂_isSmoothOpenEmbedding : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₂
  covers : range old₁ ∪ range old₂ = univ
  old_eq_old : ∀ a b, old₁ a = old₂ b ↔
    ∃ (s : HandleSphere n) (t : ℝ) (z w : openUnitBall n), t ∈ Ioo (0 : ℝ) 1 ∧
      (z : EuclideanSpace ℝ (Fin n)) = t • (s : EuclideanSpace ℝ (Fin n)) ∧
      (w : EuclideanSpace ℝ (Fin n)) = (1 - t) • (s : EuclideanSpace ℝ (Fin n)) ∧
      disc₁ z = a ∧ disc₂ w = b
  old₁_preservesOrientation : ∀ x,
    PreservesOrientationAt M₁ M _ old₁ old₁_isSmoothOpenEmbedding.isOpenEmbedding x
  old₂_preservesOrientation : ∀ x,
    PreservesOrientationAt M₂ M _ old₂ old₂_isSmoothOpenEmbedding.isOpenEmbedding x

def OrientedHomotopySphere.toCompactManifold (M : OrientedHomotopySphere.{u} n) :
    CompactManifold.{u} (closedModel n) where
  carrier := M.space

def OrientedHomotopySphere.neg (M : OrientedHomotopySphere.{u} n) :
    OrientedHomotopySphere.{u} n :=
  { M with
    fundamentalClass := -M.fundamentalClass
    localOrientation := fun x => by
      obtain ⟨e, he⟩ := M.localOrientation x
      refine ⟨e.trans (LinearEquiv.neg ℤ), ?_⟩
      rw [map_neg, LinearEquiv.trans_apply, map_neg, he, LinearEquiv.neg_apply, neg_neg] }

def Theta.mk (M : OrientedHomotopySphere.{u} n) : Theta.{u} n :=
  Quotient.mk (hCobordismSetoid n) M

structure OrientedDiffeomorph (M M' : OrientedHomotopySphere.{u} n) where
  toDiffeomorph : M.space ≃ₘ⟮closedModel n, closedModel n⟯ M'.space
  map_fundamentalClass :
    integralHomologyMap (TopCat.ofHom ⟨toDiffeomorph, toDiffeomorph.continuous⟩) n
      M.fundamentalClass = M'.fundamentalClass

def ConnectedSum.symm {M₁ M₂ M : OrientedHomotopySphere.{u} n} (h : ConnectedSum M₁ M₂ M) :
    ConnectedSum M₂ M₁ M where
  disc₁ := h.disc₂
  disc₂ := h.disc₁
  disc₁_isSmoothOpenEmbedding := h.disc₂_isSmoothOpenEmbedding
  disc₂_isSmoothOpenEmbedding := h.disc₁_isSmoothOpenEmbedding
  old₁ := h.old₂
  old₂ := h.old₁
  old₁_isSmoothOpenEmbedding := h.old₂_isSmoothOpenEmbedding
  old₂_isSmoothOpenEmbedding := h.old₁_isSmoothOpenEmbedding
  covers := (union_comm _ _).trans h.covers
  old_eq_old a b := by
    rw [eq_comm, h.old_eq_old]
    have key (s : HandleSphere n) (t : ℝ) (z : openUnitBall n) :
        (z : EuclideanSpace ℝ (Fin n)) = (1 - (1 - t)) • (s : EuclideanSpace ℝ (Fin n)) ↔
          (z : EuclideanSpace ℝ (Fin n)) = t • (s : EuclideanSpace ℝ (Fin n)) := by
      rw [sub_sub_cancel]
    have hIoo (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 1 - t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 ht.2, sub_lt_self 1 ht.1⟩
    constructor
    · rintro ⟨s, t, z, w, ht, hz, hw, ha, hb⟩
      exact ⟨s, 1 - t, w, z, hIoo t ht, hw, (key s t z).2 hz, hb, ha⟩
    · rintro ⟨s, t, z, w, ht, hz, hw, ha, hb⟩
      exact ⟨s, 1 - t, w, z, hIoo t ht, hw, (key s t z).2 hz, hb, ha⟩
  old₁_preservesOrientation := h.old₂_preservesOrientation
  old₂_preservesOrientation := h.old₁_preservesOrientation

end Novikov.HomotopySphere
