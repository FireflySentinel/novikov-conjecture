module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.ClosedBallRadial
public import Novikov.RealLocalHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeHomotopy
public import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeHomologyExact
public import OAI.AlgebraicGeometry.CycleClass.Geometric.ContractibleModel

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.ClosedBall.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (E : Type) [NormedAddCommGroup E]

theorem closedBallOutside_mapsTo_point (r : ℝ) (x : E)
    (hx : x ∈ Metric.closedBall (0 : E) r) :
    Set.MapsTo (𝟙 (TopCat.of E)) (ClosedBallRadial.Cycles.OutsideClosedBall E r) ({x}ᶜ : Set E) := by
  intro y hy
  change y ≠ x
  rintro rfl
  exact hy hx

def closedBallPointChainMap (r : ℝ) (x : E)
    (hx : x ∈ Metric.closedBall (0 : E) r) :
    LocalHomology.Cycles.relativeSingularChains (TopCat.of E) (ClosedBallRadial.Cycles.OutsideClosedBall E r) ⟶
      LocalHomology.Cycles.relativeSingularChains (TopCat.of E) ({x}ᶜ : Set E) :=
  LocalHomology.Cycles.relativeSingularChainsMap (𝟙 (TopCat.of E)) (closedBallOutside_mapsTo_point E r x hx)

abbrev closedBallPointHomologyMap (r : ℝ) (x : E)
    (hx : x ∈ Metric.closedBall (0 : E) r) (n : ℕ) :
    LocalHomology.Cycles.relativeSingularHomology (TopCat.of E) (ClosedBallRadial.Cycles.OutsideClosedBall E r) n ⟶
      LocalHomology.Cycles.localSingularHomology (TopCat.of E) x n :=
  HomologicalComplex.homologyMap (closedBallPointChainMap E r x hx) n

variable [NormedSpace ℝ E]

theorem closedBallOriginChainMap_quasiIso (r : ℝ) (hr : 0 ≤ r) :
    QuasiIso (closedBallPointChainMap E r 0 (Metric.mem_closedBall_self hr)) := by
  let φ := RelativeHomologyExact.Cycles.relativeChainSequenceMap (𝟙 (TopCat.of E))
    (closedBallOutside_mapsTo_point E r 0 (Metric.mem_closedBall_self hr))
  apply HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (LocalHomology.Cycles.relativeChainSequence_shortExact (TopCat.of E) (ClosedBallRadial.Cycles.OutsideClosedBall E r))
    (LocalHomology.Cycles.relativeChainSequence_shortExact (TopCat.of E) ({0}ᶜ : Set E))
  · exact (ContractibleModel.Cycles.singularChainsHomotopyEquiv (ModuleCat.of ℤ ℤ)
      (X := TopCat.of (ClosedBallRadial.Cycles.OutsideClosedBall E r)) (Y := TopCat.of (NormalSphere.Cycles.PuncturedNormal E))
      (ClosedBallRadial.Cycles.outsideClosedBallHomotopyEquiv E r hr)).quasiIso_hom
  · change QuasiIso (LocalHomology.Cycles.integralSingularChainFunctor.map (𝟙 (TopCat.of E)))
    rw [CategoryTheory.Functor.map_id]
    infer_instance

def closedBallOriginHomologyIso (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    LocalHomology.Cycles.relativeSingularHomology (TopCat.of E) (ClosedBallRadial.Cycles.OutsideClosedBall E r) n ≅
      LocalHomology.Cycles.localSingularHomology (TopCat.of E) 0 n := by
  have := closedBallOriginChainMap_quasiIso E r hr
  exact isoOfQuasiIsoAt (closedBallPointChainMap E r 0 (Metric.mem_closedBall_self hr)) n

@[simp]
theorem closedBallOriginHomologyIso_hom (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (closedBallOriginHomologyIso E r hr n).hom =
      closedBallPointHomologyMap E r 0 (Metric.mem_closedBall_self hr) n := rfl

def localTranslationHomologyIso (x : E) (n : ℕ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of E) x n ≅
      LocalHomology.Cycles.localSingularHomology (TopCat.of E) 0 n :=
  LocalHomology.Cycles.relativeSingularHomologyIso (Homeomorph.subRight x)
    (by
      intro y
      change y ≠ x ↔ y - x ≠ (0 : E)
      exact ⟨fun h hzero => h (sub_eq_zero.mp hzero),
        fun h heq => h (sub_eq_zero.mpr heq)⟩) n

def coordinateTranslationHomotopy (x : E) :
    TopCat.Homotopy (𝟙 (TopCat.of E)) (TopCat.isoOfHomeo (X := TopCat.of E) (Y := TopCat.of E) (Homeomorph.subRight x)).hom where
  toFun z := z.2 - (z.1 : ℝ) • x
  continuous_toFun := by fun_prop
  map_zero_left y := by simp
  map_one_left y := by simp

theorem coordinateTranslationHomotopy_mapsTo (r : ℝ) (x : E)
    (hx : x ∈ Metric.closedBall (0 : E) r) (t : unitInterval) :
    Set.MapsTo (fun y => coordinateTranslationHomotopy E x (t, y))
      (ClosedBallRadial.Cycles.OutsideClosedBall E r) ({0}ᶜ : Set E) := by
  intro y hy
  change y - (t : ℝ) • x ≠ (0 : E)
  intro hz
  have he : y = (t : ℝ) • x := sub_eq_zero.mp hz
  have hbound : ‖(t : ℝ) • x‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact (mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg x)).trans
      (by simpa only [one_mul] using mem_closedBall_zero_iff.mp hx)
  have hout := ClosedBallRadial.Cycles.outsideClosedBall_norm E r ⟨y, hy⟩
  change r < ‖y‖ at hout
  rw [he] at hout
  exact (not_lt_of_ge hbound) hout

@[reassoc]
theorem closedBallPointHomologyMap_translation (r : ℝ) (hr : 0 ≤ r)
    (x : E) (hx : x ∈ Metric.closedBall (0 : E) r) (n : ℕ) :
    closedBallPointHomologyMap E r x hx n ≫ (localTranslationHomologyIso E x n).hom =
      closedBallPointHomologyMap E r 0 (Metric.mem_closedBall_self hr) n := by
  let htrans : Set.MapsTo (TopCat.isoOfHomeo (X := TopCat.of E) (Y := TopCat.of E) (Homeomorph.subRight x)).hom
      ({x}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro y hy
    change (y : E) - x ≠ (0 : E)
    exact sub_ne_zero.mpr hy
  change LocalHomology.Cycles.relativeSingularHomologyMap (𝟙 (TopCat.of E))
      (closedBallOutside_mapsTo_point E r x hx) n ≫
      LocalHomology.Cycles.relativeSingularHomologyMap (TopCat.isoOfHomeo (X := TopCat.of E) (Y := TopCat.of E) (Homeomorph.subRight x)).hom htrans n = _
  rw [LocalHomology.Cycles.relativeSingularHomologyMap_comp]
  exact (RelativeHomotopy.Cycles.relativeSingularHomologyMap_eq_of_homotopy
    (closedBallOutside_mapsTo_point E r 0 (Metric.mem_closedBall_self hr))
    (fun _ hy => htrans (closedBallOutside_mapsTo_point E r x hx hy))
    (coordinateTranslationHomotopy E x)
    (coordinateTranslationHomotopy_mapsTo E r x hx) n).symm

def realClosedBallTopHomologyIso (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    LocalHomology.Cycles.relativeSingularHomology (TopCat.of (Fin p → ℝ)) (ClosedBallRadial.Cycles.OutsideClosedBall (Fin p → ℝ) r)
      p ≅ ModuleCat.of ℤ ℤ :=
  closedBallOriginHomologyIso (Fin p → ℝ) r hr p ≪≫ RealLocalHomology.Cycles.topIso p

def realClosedBallClass (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    LocalHomology.Cycles.relativeSingularHomology (TopCat.of (Fin p → ℝ)) (ClosedBallRadial.Cycles.OutsideClosedBall (Fin p → ℝ) r)
      p :=
  (realClosedBallTopHomologyIso p r hr).inv 1

theorem realClosedBallClass_origin (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    closedBallPointHomologyMap (Fin p → ℝ) r 0 (Metric.mem_closedBall_self hr) (p)
        (realClosedBallClass p r hr) =
      (RealLocalHomology.Cycles.topIso p).inv 1 := by
  exact ConcreteCategory.congr_hom
    (closedBallOriginHomologyIso (Fin p → ℝ) r hr p).inv_hom_id
    ((RealLocalHomology.Cycles.topIso p).inv 1)

def realCoordinatePointHomologyIso (p : ℕ) (x : Fin p → ℝ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of (Fin p → ℝ)) x p ≅ ModuleCat.of ℤ ℤ :=
  localTranslationHomologyIso (Fin p → ℝ) x p ≪≫ RealLocalHomology.Cycles.topIso p

def realCoordinatePointClass (p : ℕ) (x : Fin p → ℝ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of (Fin p → ℝ)) x p :=
  (realCoordinatePointHomologyIso p x).inv 1

theorem realCoordinatePointClass_to_origin (p : ℕ) (x : Fin p → ℝ) :
    (localTranslationHomologyIso (Fin p → ℝ) x p).hom
        (realCoordinatePointClass p x) =
      (RealLocalHomology.Cycles.topIso p).inv 1 :=
  ConcreteCategory.congr_hom
    (localTranslationHomologyIso (Fin p → ℝ) x p).inv_hom_id
    ((RealLocalHomology.Cycles.topIso p).inv 1)

theorem realClosedBallClass_atPoint (p : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (x : Fin p → ℝ) (hx : x ∈ Metric.closedBall 0 r) :
    closedBallPointHomologyMap (Fin p → ℝ) r x hx (p)
        (realClosedBallClass p r hr) = realCoordinatePointClass p x := by
  apply (ConcreteCategory.bijective_of_isIso
    (localTranslationHomologyIso (Fin p → ℝ) x p).hom).1
  calc
    _ = closedBallPointHomologyMap (Fin p → ℝ) r 0 (Metric.mem_closedBall_self hr) (p)
        (realClosedBallClass p r hr) :=
      ConcreteCategory.congr_hom
        (closedBallPointHomologyMap_translation (Fin p → ℝ) r hr x hx p) _
    _ = (RealLocalHomology.Cycles.topIso p).inv 1 := realClosedBallClass_origin p r hr
    _ = _ := (realCoordinatePointClass_to_origin p x).symm

theorem realClosedBallHomology_isZero (p n : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hn : p < n) :
    IsZero (LocalHomology.Cycles.relativeSingularHomology (TopCat.of (Fin p → ℝ))
      (ClosedBallRadial.Cycles.OutsideClosedBall (Fin p → ℝ) r) n) :=
  (RealLocalHomology.Cycles.isZero_of_lt p n hn).of_iso
    (closedBallOriginHomologyIso (Fin p → ℝ) r hr n)

theorem realClosedBall_isCompact (p : ℕ) (r : ℝ) :
    IsCompact (Metric.closedBall (0 : Fin p → ℝ) r) :=
  isCompact_closedBall 0 r

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.ClosedBall.Cycles
