module

public import Novikov.SmoothCobordism.Whitney.Statements
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open Slide Whitney

theorem crossing_congr {X : Type*} [TopologicalSpace X] {x a₁ a₂ b₁ b₂ d : X} (δ₁ : Path x a₁)
    (γ₁ : Path a₁ b₁) (δ₂ : Path x a₂) (γ₂ : Path a₂ b₂) (h : b₁ = b₂) (T₁ : Path b₁ d)
    (T₂ : Path b₂ d) (ε : Path d x) (hT : ∀ t, T₁ t = T₂ t)
    (hh : Path.Homotopic.Quotient.mk (δ₁.trans γ₁) =
      Path.Homotopic.Quotient.mk ((δ₂.trans γ₂).cast rfl h)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ₁.trans (γ₁.trans (T₁.trans ε)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (δ₂.trans (γ₂.trans (T₂.trans ε)))) := by
  subst h
  have e' : T₁ = T₂ := Path.ext (funext hT)
  subst e'
  have hh' : Path.Homotopic.Quotient.mk (δ₁.trans γ₁) =
      Path.Homotopic.Quotient.mk (δ₂.trans γ₂) := hh
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc] at hh' ⊢
  rw [hh']

theorem finite_crossings {k q s : ℕ} {L : Type*} [TopologicalSpace L] [T2Space L]
    [SecondCountableTopology L] [ChartedSpace (ManifoldHalfSpace (k + 1)) L]
    [IsManifold (manifoldModel (k + 1)) ∞ L] (hk : q + s + 4 = k)
    {S : HandleSphere (q + 3) → L} {T : HandleSphere (s + 4) → L}
    (hS : Manifold.IsSmoothEmbedding (𝓡 (q + 2)) (manifoldModel (k + 1)) ∞ S)
    (hSi : ∀ z, (manifoldModel (k + 1)).IsInteriorPoint (S z))
    (hT : Manifold.IsSmoothEmbedding (𝓡 (s + 3)) (manifoldModel (k + 1)) ∞ T)
    (hTi : ∀ z, (manifoldModel (k + 1)).IsInteriorPoint (T z))
    (htr : IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) S T) :
    {p : HandleSphere (q + 3) × HandleSphere (s + 4) | S p.1 = T p.2}.Finite := by
  let S' : HandleSphere (q + 3) → ManifoldInterior (manifoldModel (k + 1)) L := fun z =>
    ManifoldInterior.mk (S z) (hSi z)
  let T' : HandleSphere (s + 4) → ManifoldInterior (manifoldModel (k + 1)) L := fun z =>
    ManifoldInterior.mk (T z) (hTi z)
  have hS' := isSmoothSheet_of_isSmoothEmbedding
    (ManifoldInterior.isSmoothEmbedding_mk (f := S) hS hSi)
  have hT' := isSmoothSheet_of_isSmoothEmbedding
    (ManifoldInterior.isSmoothEmbedding_mk (f := T) hT hTi)
  have htr' : IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      𝓘(ℝ, Fin (k + 1) → ℝ) S' T' := by
    intro a b hab
    have h := htr a b (congrArg ManifoldInterior.val hab)
    have e₁ := ManifoldInterior.mfderiv_eq_val (I := manifoldModel (k + 1))
      (K := 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))) S' a
    have e₂ := ManifoldInterior.mfderiv_eq_val (I := manifoldModel (k + 1))
      (K := 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))) T' b
    unfold crossingDerivative at h ⊢
    exact (congrArg₂ (fun (X : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] (Fin (k + 1) → ℝ))
      (Y : EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] (Fin (k + 1) → ℝ)) => Surjective (X.coprod Y))
      e₁ e₂).mpr h
  have hfin := finite_intersections (EV := Fin (k + 1) → ℝ) (EM := EuclideanSpace ℝ (Fin (q + 2)))
    (EN := EuclideanSpace ℝ (Fin (s + 3))) (i := S') (j := T') (by
      rw [finrank_fin_fun, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      omega) hS' hT' htr'
  exact hfin.subset fun p hp => ManifoldInterior.val_injective hp

end Novikov.SmoothCobordism.HandleSlide
