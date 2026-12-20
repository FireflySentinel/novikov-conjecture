module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.DerivativePuncturedHomotopy
public import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeHomotopy
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalExcision
public import Novikov.PositiveDeterminantPath
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.LocalDerivativeHomology.Cycles

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicTopology
open scoped _root_.Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def linearNormalMap (L : E ≃L[ℝ] F) : TopCat.of E ⟶ TopCat.of F :=
  TopCat.ofHom ⟨L, L.continuous⟩

theorem linearNormalMap_preservesPuncture (L : E ≃L[ℝ] F) :
    Set.MapsTo (linearNormalMap L) ({0}ᶜ : Set E) ({0}ᶜ : Set F) := by
  intro x hx
  change L x ≠ 0
  intro he
  exact hx (L.injective (by simpa only [map_zero] using he))

def linearLocalHomologyMap (L : E ≃L[ℝ] F) (n : ℕ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of E) 0 n ⟶
      LocalHomology.Cycles.localSingularHomology (TopCat.of F) 0 n :=
  LocalHomology.Cycles.relativeSingularHomologyMap (linearNormalMap L)
    (linearNormalMap_preservesPuncture L) n

abbrev ballZero (E : Type) [NormedAddCommGroup E] (r : ℝ) (hr : 0 < r) :
    Metric.ball (0 : E) r := ⟨0, by simpa using hr⟩

def linearBallMap (L : E ≃L[ℝ] F) (r : ℝ) :
    TopCat.of (Metric.ball (0 : E) r) ⟶ TopCat.of F :=
  TopCat.ofHom ⟨fun x => L x.1, L.continuous.comp continuous_subtype_val⟩

def translatedBallMap (f : E → F) (r : ℝ)
    (hc : ContinuousOn f (Metric.ball 0 r)) :
    TopCat.of (Metric.ball (0 : E) r) ⟶ TopCat.of F :=
  TopCat.ofHom ⟨fun x => f x.1 - f 0,
    (hc.domRestrict).sub continuous_const⟩

def derivativeBallHomotopy (f : E → F) (L : E ≃L[ℝ] F) (r : ℝ)
    (hc : ContinuousOn f (Metric.ball 0 r)) :
    TopCat.Homotopy (linearBallMap L r) (translatedBallMap f r hc) where
  toFun z := L z.2.1 + (z.1 : ℝ) • (f z.2.1 - f 0 - L z.2.1)
  continuous_toFun :=
    (L.continuous.comp (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (((hc.domRestrict.comp continuous_snd).sub continuous_const).sub
          (L.continuous.comp (continuous_subtype_val.comp continuous_snd))))
  map_zero_left x := by simp [linearBallMap]
  map_one_left x := by
    change L x.1 + (1 : ℝ) • (f x.1 - f 0 - L x.1) = f x.1 - f 0
    simp

theorem derivativeBallHomotopy_preservesPuncture (f : E → F)
    (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn f (Metric.ball 0 r))
    (he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖) :
    ∀ t : unitInterval, Set.MapsTo
      (fun x => derivativeBallHomotopy f L r hc (t, x))
      ({ballZero E r hr}ᶜ : Set (Metric.ball (0 : E) r)) ({0}ᶜ : Set F) := by
  intro t x hx
  change x ≠ ballZero E r hr at hx
  change L x.1 + (t : ℝ) • ((f x.1 - f 0) - L x.1) ≠ 0
  apply DerivativePuncturedHomotopy.Cycles.straightLine_ne_zero_of_half_norm
  · intro hL
    apply hx
    apply Subtype.ext
    change x.1 = 0
    exact L.injective (by simpa only [map_zero] using hL)
  · apply he
    simpa only [Metric.mem_ball, dist_zero_right] using x.property

theorem linearBallMap_preservesPuncture (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r) :
    Set.MapsTo (linearBallMap L r)
      ({ballZero E r hr}ᶜ : Set (Metric.ball (0 : E) r)) ({0}ᶜ : Set F) := by
  intro x hx
  change x ≠ ballZero E r hr at hx
  change L x.1 ≠ 0
  intro hL
  exact hx (Subtype.ext (L.injective (by simpa only [map_zero] using hL)))

theorem translatedBallMap_preservesPuncture (f : E → F)
    (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn f (Metric.ball 0 r))
    (he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖) :
    Set.MapsTo (translatedBallMap f r hc)
      ({ballZero E r hr}ᶜ : Set (Metric.ball (0 : E) r)) ({0}ᶜ : Set F) :=
  RelativeHomotopy.Cycles.homotopy_end_mapsTo (derivativeBallHomotopy f L r hc)
    (derivativeBallHomotopy_preservesPuncture f L r hr hc he)

def translatedBallLocalHomologyMap (f : E → F)
    (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn f (Metric.ball 0 r))
    (he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖) (n : ℕ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of (Metric.ball (0 : E) r)) (ballZero E r hr) n ⟶
      LocalHomology.Cycles.localSingularHomology (TopCat.of F) 0 n :=
  LocalHomology.Cycles.relativeSingularHomologyMap (translatedBallMap f r hc)
    (translatedBallMap_preservesPuncture f L r hr hc he) n

theorem translatedBallLocalHomologyMap_eq_linear (f : E → F)
    (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn f (Metric.ball 0 r))
    (he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖) (n : ℕ) :
    translatedBallLocalHomologyMap f L r hr hc he n =
      LocalHomology.Cycles.relativeSingularHomologyMap (linearBallMap L r)
        (linearBallMap_preservesPuncture L r hr) n :=
  (RelativeHomotopy.Cycles.relativeSingularHomologyMap_eq_of_homotopy
    (linearBallMap_preservesPuncture L r hr)
    (translatedBallMap_preservesPuncture f L r hr hc he)
    (derivativeBallHomotopy f L r hc)
    (derivativeBallHomotopy_preservesPuncture f L r hr hc he) n).symm

set_option backward.isDefEq.respectTransparency false in

theorem linearBallRelativeMap_factor (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r) :
    LocalExcision.Cycles.localExcisionChainMap (TopCat.of E) (Metric.ball 0 r) 0
        (by simpa using hr) ≫
      LocalHomology.Cycles.relativeSingularChainsMap (linearNormalMap L) (linearNormalMap_preservesPuncture L) =
    LocalHomology.Cycles.relativeSingularChainsMap (linearBallMap L r) (linearBallMap_preservesPuncture L r hr) := by
  unfold LocalExcision.Cycles.localExcisionChainMap
  rw [LocalHomology.Cycles.relativeSingularChainsMap_comp]
  rfl

theorem translatedBallLocalHomologyMap_eq_excision_comp (f : E → F)
    (L : E ≃L[ℝ] F) (r : ℝ) (hr : 0 < r)
    (hc : ContinuousOn f (Metric.ball 0 r))
    (he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖) (n : ℕ) :
    translatedBallLocalHomologyMap f L r hr hc he n =
      (LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of E) (Metric.ball 0 r) 0
        (by simpa using hr) Metric.isOpen_ball n).hom ≫ linearLocalHomologyMap L n := by
  rw [translatedBallLocalHomologyMap_eq_linear, LocalExcision.Cycles.localExcisionHomologyIso_hom]
  change HomologicalComplex.homologyMap _ n =
    HomologicalComplex.homologyMap _ n ≫ HomologicalComplex.homologyMap _ n
  rw [← HomologicalComplex.homologyMap_comp, linearBallRelativeMap_factor]

theorem linearLocalHomologyMap_eq_id {p : ℕ} (L : (Fin p → ℝ) ≃L[ℝ] (Fin p → ℝ))
    (hL : 0 < LinearMap.det (L.toLinearEquiv.toLinearMap)) (n : ℕ) :
    linearLocalHomologyMap L n = 𝟙 _ := by
  let A := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  have hA : 0 < A.det := by
    simpa only [A, LinearMap.det_toMatrix'] using hL
  obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos A hA
  let H : TopCat.Homotopy (𝟙 (TopCat.of (Fin p → ℝ))) (linearNormalMap L) :=
    { toFun := fun z => (γ z.1).mulVec z.2
      continuous_toFun := (γ.continuous.comp continuous_fst).matrix_mulVec continuous_snd
      map_zero_left := fun y => by
        change (γ 0).mulVec y = y
        rw [γ.source, Matrix.one_mulVec]
      map_one_left := fun y => by
        change (γ 1).mulVec y = L y
        rw [γ.target]
        exact LinearMap.toMatrix'_mulVec L.toLinearEquiv.toLinearMap y }
  have hid : Set.MapsTo (𝟙 (TopCat.of (Fin p → ℝ))) ({0}ᶜ : Set (Fin p → ℝ))
      ({0}ᶜ : Set (Fin p → ℝ)) := fun _ h => h
  have hH (t : unitInterval) : Set.MapsTo (fun x => H (t, x)) ({0}ᶜ : Set (Fin p → ℝ))
      ({0}ᶜ : Set (Fin p → ℝ)) :=
    fun x hx h => hx (Matrix.eq_zero_of_mulVec_eq_zero (hγ t) h)
  exact (RelativeHomotopy.Cycles.relativeSingularHomologyMap_eq_of_homotopy hid
    (linearNormalMap_preservesPuncture L) H hH n).symm.trans
      (LocalHomology.Cycles.relativeSingularHomologyMap_id _ _ n)

set_option backward.isDefEq.respectTransparency false in

theorem exists_derivative_localHomology_eq_excision {p : ℕ}
    (f : (Fin p → ℝ) → (Fin p → ℝ))
    (L : (Fin p → ℝ) ≃L[ℝ] (Fin p → ℝ))
    (hL : 0 < LinearMap.det (L.toLinearEquiv.toLinearMap))
    (hf : HasFDerivAt f (L : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) 0)
    {U : Set (Fin p → ℝ)} (hU : U ∈ 𝓝 (0 : Fin p → ℝ)) (hc : ContinuousOn f U) (n : ℕ) :
    ∃ (r : ℝ) (hr : 0 < r) (hc' : ContinuousOn f (Metric.ball 0 r))
      (he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖),
      Metric.ball (0 : Fin p → ℝ) r ⊆ U ∧
      translatedBallLocalHomologyMap f L r hr hc' he n =
        (LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of (Fin p → ℝ)) (Metric.ball 0 r) 0
          (by simpa using hr) Metric.isOpen_ball n).hom := by
  have hmem : U ∩ {x | ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖} ∈
      𝓝 (0 : Fin p → ℝ) :=
    Filter.inter_mem hU (DerivativePuncturedHomotopy.Cycles.eventually_derivative_remainder_small L hf)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hsub : Metric.ball (0 : Fin p → ℝ) r ⊆ U := fun _ hx => (hball hx).1
  have hc' : ContinuousOn f (Metric.ball 0 r) := hc.mono hsub
  have he : ∀ x, ‖x‖ < r → ‖f x - f 0 - L x‖ ≤ (1 / 2 : ℝ) * ‖L x‖ := by
    intro x hx
    exact (hball (by simpa only [Metric.mem_ball, dist_zero_right] using hx)).2
  refine ⟨r, hr, hc', he, hsub, ?_⟩
  rw [translatedBallLocalHomologyMap_eq_excision_comp,
    linearLocalHomologyMap_eq_id L hL n, Category.comp_id]

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.LocalDerivativeHomology.Cycles
