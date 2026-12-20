module

public import Novikov.ReducedWittContinuity
public import Novikov.CrossedProduct.CoefficientMap

@[expose] public section

noncomputable section

namespace Novikov

open WithLp Filter
open scoped Topology

variable {A B X : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CompleteSpace B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B] [ContinuousStar B]
  [TopologicalSpace X] [PreconnectedSpace X]

theorem rationalUnitizationWittMap_eq_of_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : ∀ a, Continuous fun t => f t a) (x y : X) :
    RationalWitt.map (unitizationStarMap (f x)) = RationalWitt.map (unitizationStarMap (f y)) := by
  let e : Unitization ℂ B ≃⋆+* BanachUnitization B := (banachUnitizationEquiv (A := B)).symm
  let φ := fun t => e.toNonUnitalStarRingHom.comp (unitizationStarMap (f t))
  have hφ₁ (t : X) : φ t 1 = 1 := by
    change e (Unitization.starMap (f t) 1) = 1
    rw [map_one, map_one]
  have hφ (a : Unitization ℂ A) : Continuous fun t => φ t a := by
    have hf (t : X) : φ t a = WithLp.toLp 1 (Unitization.mk (a.fst, f t a.snd)) := by
      induction a using Unitization.ind with
      | inl_add_inr r b =>
        change WithLp.toLp 1 (Unitization.starMap (f t) (Unitization.inl r + Unitization.inr b)) = _
        rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr, Unitization.algebraMap_eq_inl]
        congr 1
        apply Unitization.ext <;> simp
    have hd (t s : X) : dist (φ t a) (φ s a) = dist (f t a.snd) (f s a.snd) := by
      rw [hf, hf, dist_eq_norm, dist_eq_norm, WithLp.unitization_norm_def]
      change ‖a.fst - a.fst‖ + ‖f t a.snd - f s a.snd‖ = _
      simp
    rw [continuous_iff_continuousAt]
    intro t
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((hc a.snd).continuousAt (x := t)) ε hε] with s hs
    rwa [hd]
  have hW : Witt.map (φ x) = Witt.map (φ y) := Witt.map_eq_of_homotopy φ hφ₁ hφ x y
  have hR : RationalWitt.map (φ x) = RationalWitt.map (φ y) := by
    rw [RationalWitt.map, RationalWitt.map, hW]
  apply LinearMap.ext
  intro a
  have h := DFunLike.congr_fun hR a
  change RationalWitt.map (e.toNonUnitalStarRingHom.comp (unitizationStarMap (f x))) a =
    RationalWitt.map (e.toNonUnitalStarRingHom.comp (unitizationStarMap (f y))) a at h
  rw [RationalWitt.map_comp, RationalWitt.map_comp, LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact (rationalWittEquiv e).injective h

theorem reducedRationalWittMap_eq_of_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : ∀ a, Continuous fun t => f t a) (x y : X) :
    reducedRationalWittMap (f x) = reducedRationalWittMap (f y) :=
  reducedWittMap_eq_of_unitization_map_eq (rationalUnitizationWittMap_eq_of_homotopy f hc x y)

end Novikov

namespace Bost.CrossedProduct

open Novikov

variable {G A B X : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CStarRing B] [StarModule ℂ B]
  [CompleteSpace A] [CompleteSpace B] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} [α.PreservesStar] [β.PreservesStar]
  [TopologicalSpace X] [PreconnectedSpace X]

theorem reducedCrossedWittMap_eq_of_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : Continuous fun z : X × A => f z.1 z.2) (hf : ∀ x a, ‖f x a‖ ≤ ‖a‖)
    (he : ∀ x g a, f x (α g a) = β g (f x a)) (x y : X) :
    reducedRationalWittMap (mapStarCoefficients (f x) (hf x) (he x)) =
      reducedRationalWittMap (mapStarCoefficients (f y) (hf y) (he y)) := by
  apply reducedRationalWittMap_eq_of_homotopy (fun x => mapStarCoefficients (f x) (hf x) (he x)) _ x y
  intro a
  exact (continuous_mapCoefficients_family (fun x => (f x).toNonUnitalAlgHom) hc hf he).comp
    (continuous_id.prodMk continuous_const)

end Bost.CrossedProduct
