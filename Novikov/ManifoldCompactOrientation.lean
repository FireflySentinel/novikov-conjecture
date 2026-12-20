module

public import Novikov.CompactSupportCapNaturality
public import Novikov.IntegralRationalComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex TopologicalSpace
open scoped Classical Simplicial Topology

namespace Novikov

universe u

attribute [local instance] ClosedOrientedManifold.hausdorff

def ClosedOrientedManifold.compactRationalOrientation {d : ℕ} (M : ClosedOrientedManifold.{u} d) : CompactHomologyClasses M.space d :=
  CompactHomologyClasses.ofAbsolute M.space d M.rationalFundamentalClass

set_option backward.isDefEq.respectTransparency false in
theorem ClosedOrientedManifold.compactRationalOrientation_singleton {d : ℕ} (M : ClosedOrientedManifold.{u} d) (x : M.space) :
    rationalizedFundamentalLocalEquiv M x (M.compactRationalOrientation.value ({x} : Compacts M.space)) = 1 := by
  change rationalizedFundamentalLocalEquiv M x (homologyToSupported M.space d {x} M.rationalFundamentalClass) = 1
  unfold homologyToSupported
  rw [HomologicalComplex.homologyMap_comp,CategoryTheory.comp_apply]
  exact manifoldRationalFundamentalClass_local_orientation M x

theorem ClosedOrientedManifold.compactRationalOrientation_nonzero {d : ℕ} (M : ClosedOrientedManifold.{u} d) (x : M.space) :
    M.compactRationalOrientation.value ({x} : Compacts M.space) ≠ 0 := by
  intro h
  have hor := M.compactRationalOrientation_singleton x
  rw [h,map_zero] at hor
  exact zero_ne_one hor

lemma ambientCompact_singleton {X : TopCat.{u}} (U : Set X) (x : U) : ambientCompact U ({x} : Compacts U) = {(x : X)} :=
  Compacts.map_singleton continuous_subtype_val x

set_option backward.isDefEq.respectTransparency false in
theorem ClosedOrientedManifold.compactRationalOrientation_open_nonzero {d : ℕ} (M : ClosedOrientedManifold.{u} d)
    (U : Set M.space) (hU : IsOpen U) (x : U) :
    (M.compactRationalOrientation.restrict U hU).value ({x} : Compacts U) ≠ 0 := by
  intro h
  have h' := congrArg ((openCompactHomologyIso U hU ({x} : Compacts U) d).toLinearEquiv) h
  change (openCompactHomologyIso U hU ({x} : Compacts U) d).hom
    ((openCompactHomologyIso U hU ({x} : Compacts U) d).inv (M.compactRationalOrientation.value (ambientCompact U {x}))) = _ at h'
  have he : (openCompactHomologyIso U hU ({x} : Compacts U) d).hom
      ((openCompactHomologyIso U hU ({x} : Compacts U) d).inv (M.compactRationalOrientation.value (ambientCompact U {x}))) =
        M.compactRationalOrientation.value (ambientCompact U {x}) :=
    ConcreteCategory.congr_hom (openCompactHomologyIso U hU ({x} : Compacts U) d).inv_hom_id _
  rw [he,map_zero,ambientCompact_singleton] at h'
  exact M.compactRationalOrientation_nonzero (x : M.space) h'

end Novikov
