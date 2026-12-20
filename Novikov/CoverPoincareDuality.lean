module

public import Novikov.CoverOrientation
public import Novikov.CoverLocalComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Topology TopologicalSpace
open scoped Classical Simplicial

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} [T2Space X] (f : X ⟶ classifyingSpace G)

theorem liftedCompactClass_nonzero_of_base (n : ℕ) (z : rationalHomology X n) (a : ClassifyingCover f)
    (hz : homologyToSupported X n {classifyingCoverFirst f a} z ≠ 0) :
    liftedCompactClass f n z ({a}:Compacts (classifyingCoverTop f)) ≠ 0 := by
  let q := (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom
  let w := HomologicalComplex.homologyMap q n z
  let i := smallSingularInclusion (coverBaseLocalOpen f a)
  have : QuasiIso i := smallSingularInclusion_quasiIso _ (coverBaseLocalOpen_isOpen f a) (coverBaseLocalOpen_cover f a)
  obtain ⟨v,hv⟩ := (asIso (HomologicalComplex.homologyMap i n)).toLinearEquiv.surjective w
  let j := relativeSmallInclusion (X:=classifyingCoverTop f) ({a}:Set _)ᶜ (coverLocalOpen f a)
  have : QuasiIso j := relativeSmallInclusion_quasiIso _ _ (coverLocalOpen_isOpen f a) (coverLocalOpen_cover f a)
  let l := coverLocalLift f a
  let b := coverCompactRelativeChainMap f ({a}:Set _) isCompact_singleton
  let p := coverLocalProjection f a
  let s := relativeSingularComplexProjection (X:=X) {classifyingCoverFirst f a}ᶜ
  have h₁ : l ≫ j=i ≫ b := coverLocalLift_inclusion f a
  have h₂ : l ≫ p=i ≫ s := coverLocalLift_projection f a
  have h₁' := ConcreteCategory.congr_hom (congrArg (fun t=>HomologicalComplex.homologyMap t n) h₁) v
  have h₂' := ConcreteCategory.congr_hom (congrArg (fun t=>HomologicalComplex.homologyMap t n) h₂) v
  rw [HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_comp] at h₁' h₂'
  change HomologicalComplex.homologyMap j n (HomologicalComplex.homologyMap l n v) =
    HomologicalComplex.homologyMap b n (HomologicalComplex.homologyMap i n v) at h₁'
  change HomologicalComplex.homologyMap p n (HomologicalComplex.homologyMap l n v) =
    HomologicalComplex.homologyMap s n (HomologicalComplex.homologyMap i n v) at h₂'
  change HomologicalComplex.homologyMap i n v=w at hv
  rw [hv] at h₁' h₂'
  intro he
  have hb : HomologicalComplex.homologyMap b n w=0 := by
    exact he
  have hl : HomologicalComplex.homologyMap l n v=0 := by
    apply (asIso (HomologicalComplex.homologyMap j n)).toLinearEquiv.injective
    rw [map_zero]
    exact h₁'.trans hb
  apply hz
  change HomologicalComplex.homologyMap (q ≫ s) n z=0
  rw [HomologicalComplex.homologyMap_comp]
  change HomologicalComplex.homologyMap s n w=0
  exact h₂'.symm.trans (by rw [hl,map_zero])

theorem liftedCompactOrientation_nonzero {n : ℕ} (M : ClosedOrientedManifold.{u} n)
    (f : M.space ⟶ classifyingSpace G) (a : ClassifyingCover f) :
    (liftedCompactOrientation M f).value ({a}:Compacts (classifyingCoverTop f)) ≠ 0 := by
  let _ := M.hausdorff
  exact liftedCompactClass_nonzero_of_base f n M.rationalFundamentalClass a
    (M.compactRationalOrientation_nonzero (classifyingCoverFirst f a))

theorem liftedCompactOrientation_duality {n : ℕ} {G : Type} [Group G]
    (M : ClosedOrientedManifold.{0} n) (f : M.space ⟶ classifyingSpace G) :
    CompactDuality (liftedCompactOrientation M f) := by
  let _ := M.hausdorff
  let _ := M.charts
  let _ := classifyingCover_t2Space f
  let _ := classifyingCover_chartedSpace f n
  exact chartedSpace_hasCompactDuality n (classifyingCoverTop f) (liftedCompactOrientation M f)
    (liftedCompactOrientation_nonzero M f)

end Novikov
