module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.EventuallySmall
public import OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSubdivisionHomotopy
public import OAI.AlgebraicGeometry.CycleClass.Geometric.BinarySmallInclusion

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSingularQuasiIso.Cycles

noncomputable section

open _root_.CategoryTheory

variable (X : TopCat.{0}) {J : Type} (U : J → Set X)

theorem smallIntegralChainInclusion_quasiIso
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) :
    _root_.QuasiIso (SmallChainImage.Cycles.smallIntegralChainInclusion X U) :=
  EventuallySmall.Cycles.quasiIso_of_eventuallySmall
    (SmallChainImage.Cycles.smallIntegralChainInclusion X U)
    (SmallChainImage.Cycles.smallIntegralChainInclusion_injective X U)
    (SmallSubdivision.Cycles.smallSubdivisionChainMap X U)
    (SubdivisionBoundary.Cycles.subdivisionChainMap X)
    (SmallSubdivision.Cycles.smallSubdivisionChainMap_intertwining X U)
    (SmallSubdivisionHomotopy.Cycles.smallSubdivisionHomotopy X U)
    (SubdivisionHomotopy.Cycles.subdivisionHomotopy X)
    (fun _ c => SmallSubdivision.Cycles.exists_subdivisionChainMap_iterate_small_preimage X U hopen hcover c)

theorem smallIntegralHomologyMap_bijective
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap (SmallChainImage.Cycles.smallIntegralChainInclusion X U) n) := by
  let _ := smallIntegralChainInclusion_quasiIso X U hopen hcover
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

def smallIntegralHomologyIso
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    (SmallChainImage.Cycles.integralSmallSingularChains X U).homology n ≅ (LocalHomology.Cycles.integralSingularChains X).homology n := by
  letI := smallIntegralChainInclusion_quasiIso X U hopen hcover
  exact isoOfQuasiIsoAt (SmallChainImage.Cycles.smallIntegralChainInclusion X U) n

@[simp]
theorem smallIntegralHomologyIso_hom
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    (smallIntegralHomologyIso X U hopen hcover n).hom =
      HomologicalComplex.homologyMap (SmallChainImage.Cycles.smallIntegralChainInclusion X U) n := rfl

@[reassoc (attr := simp)]
theorem smallIntegralHomologyMap_iso_inv
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    HomologicalComplex.homologyMap (SmallChainImage.Cycles.smallIntegralChainInclusion X U) n ≫
      (smallIntegralHomologyIso X U hopen hcover n).inv = 𝟙 _ :=
  (smallIntegralHomologyIso X U hopen hcover n).hom_inv_id

@[reassoc (attr := simp)]
theorem smallIntegralHomologyIso_inv_map
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i) (n : ℕ) :
    (smallIntegralHomologyIso X U hopen hcover n).inv ≫
      HomologicalComplex.homologyMap (SmallChainImage.Cycles.smallIntegralChainInclusion X U) n = 𝟙 _ :=
  (smallIntegralHomologyIso X U hopen hcover n).inv_hom_id

variable (A B : Set X)

theorem binarySmallIntegralChainInclusion_quasiIso
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    _root_.QuasiIso (BinarySmallInclusion.Cycles.binarySmallIntegralChainInclusion X A B) := by
  have hopen : ∀ b : Bool, IsOpen (if b then B else A) := by
    intro b
    cases b
    · exact hA
    · exact hB
  have hcov : ∀ x : X, ∃ b : Bool, x ∈ if b then B else A := by
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  let _ := smallIntegralChainInclusion_quasiIso X
    (fun b : Bool => if b then B else A) hopen hcov
  dsimp only [BinarySmallInclusion.Cycles.binarySmallIntegralChainInclusion]
  infer_instance

def binarySmallIntegralHomologyIso
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    SmallMayerVietoris.Cycles.binarySmallSingularHomology X A B n ≅ (LocalHomology.Cycles.integralSingularChains X).homology n := by
  letI := binarySmallIntegralChainInclusion_quasiIso X A B hA hB hcover
  exact isoOfQuasiIsoAt (BinarySmallInclusion.Cycles.binarySmallIntegralChainInclusion X A B) n

@[simp]
theorem binarySmallIntegralHomologyIso_hom
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : ℕ) :
    (binarySmallIntegralHomologyIso X A B hA hB hcover n).hom =
      HomologicalComplex.homologyMap (BinarySmallInclusion.Cycles.binarySmallIntegralChainInclusion X A B) n := rfl

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSingularQuasiIso.Cycles
