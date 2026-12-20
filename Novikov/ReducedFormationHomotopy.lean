module

public import Novikov.LFormationOddHomotopy
public import Novikov.ReducedWittHomotopy

@[expose] public section

noncomputable section

open WithLp Filter
open scoped Topology

namespace Novikov

open ProjectiveLFunctor

variable {A B : Type} {X : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CompleteSpace B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B] [ContinuousStar B]
  [TopologicalSpace X] [PreconnectedSpace X]

set_option backward.isDefEq.respectTransparency false in
theorem reducedProjectiveRationalLMap_one_eq_of_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : ∀ a, Continuous fun t => f t a) (x y : X) :
    reducedProjectiveRationalLMap (f x) 1=reducedProjectiveRationalLMap (f y) 1 := by
  let e : Unitization ℂ B ≃⋆+* BanachUnitization B := (banachUnitizationEquiv (A := B)).symm
  let φ := fun t => e.toNonUnitalStarRingHom.comp (unitizationStarMap (f t))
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
  have hL : ringLMap (φ x) 1=ringLMap (φ y) 1 := ringLMap_one_eq_of_homotopy φ hφ x y
  have hR : rationalRingLMap (φ x) 1=rationalRingLMap (φ y) 1 := by
    rw [rationalRingLMap,rationalRingLMap,hL]
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have h := DFunLike.congr_fun hR a.val
  change rationalRingLMap (e.toNonUnitalStarRingHom.comp (unitizationStarMap (f x))) 1 a.val =
    rationalRingLMap (e.toNonUnitalStarRingHom.comp (unitizationStarMap (f y))) 1 a.val at h
  rw [rationalRingLMap_comp,rationalRingLMap_comp,LinearMap.comp_apply,LinearMap.comp_apply] at h
  have h' := (rationalRingLEquiv e 1).injective h
  change rationalRingLMap (unitizationStarMap (f x)) 1 a.val =
    rationalRingLMap (unitizationStarMap (f y)) 1 a.val at h'
  change rationalProjectiveRingLMap (Unitization.starMap (f x)).toRingHom (map_star (Unitization.starMap (f x))) 1 a.val =
    rationalProjectiveRingLMap (Unitization.starMap (f y)).toRingHom (map_star (Unitization.starMap (f y))) 1 a.val
  rw [← rationalRingLMap_of_unital,← rationalRingLMap_of_unital]
  exact h'

theorem reducedProjectiveRationalLMap_odd_eq_of_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : ∀ a, Continuous fun t => f t a) (x y : X) (k : ℤ) :
    reducedProjectiveRationalLMap (f x) (2*k+1)=reducedProjectiveRationalLMap (f y) (2*k+1) := by
  let M₀ := fun n => reducedProjectiveRationalLMap (f x) n
  let M₁ := fun n => reducedProjectiveRationalLMap (f y) n
  have hstep (n : ℤ) : M₀ n=M₁ n ↔ M₀ (n+2)=M₁ (n+2) := by
    have h₀ := reducedComplexProjectiveLPeriodicity_natural A (f x) n
    have h₁ := reducedComplexProjectiveLPeriodicity_natural A (f y) n
    change (M₀ (n+2)).comp (reducedComplexProjectiveLPeriodicity A n).toLinearMap =
      (reducedComplexProjectiveLPeriodicity B n).toLinearMap.comp (M₀ n) at h₀
    change (M₁ (n+2)).comp (reducedComplexProjectiveLPeriodicity A n).toLinearMap =
      (reducedComplexProjectiveLPeriodicity B n).toLinearMap.comp (M₁ n) at h₁
    constructor
    · intro h
      apply LinearMap.ext
      intro a
      obtain ⟨b,rfl⟩ := (reducedComplexProjectiveLPeriodicity A n).surjective a
      exact (DFunLike.congr_fun h₀ b).trans
        ((congrArg (reducedComplexProjectiveLPeriodicity B n) (DFunLike.congr_fun h b)).trans
          (DFunLike.congr_fun h₁ b).symm)
    · intro h
      apply LinearMap.ext
      intro a
      apply (reducedComplexProjectiveLPeriodicity B n).injective
      exact (DFunLike.congr_fun h₀ a).symm.trans
        ((DFunLike.congr_fun h ((reducedComplexProjectiveLPeriodicity A n) a)).trans
          (DFunLike.congr_fun h₁ a))
  have h (j : ℤ) : M₀ (2*j+1)=M₁ (2*j+1) ↔ M₀ (2*(j+1)+1)=M₁ (2*(j+1)+1) := by
    rw [show 2*(j+1)+1=2*j+1+2 by omega]
    exact hstep _
  change M₀ (2*k+1)=M₁ (2*k+1)
  induction k using Int.induction_on with
  | zero => exact reducedProjectiveRationalLMap_one_eq_of_homotopy f hc x y
  | succ j ih => exact (h j).mp ih
  | pred j ih =>
    have hh := h (-(j : ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.mpr ih

end Novikov
