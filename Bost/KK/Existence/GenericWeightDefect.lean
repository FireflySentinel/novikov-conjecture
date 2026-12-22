module

public import Bost.KK.Existence.GenericWeightBase

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C C' I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ' : IsometricAction ℂ G C'}
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (d : KasparovCycle α β) (E₀ : EquivariantHilbertModule γ) (EC₀ : EquivariantHilbertModule γ') [E₀.StronglyContinuous] [d.E.StronglyContinuous]


local notation "M" => d.E.hilbert
local notation "T" => E₀.hilbert
local notation "E" => E₀
local notation "D" => HilbertModule.adjointable (T)
local notation "EC" => EC₀
local notation "DC" => HilbertModule.adjointable (EquivariantHilbertModule.hilbert (EC))
variable (amp₀ : d.E.hilbert.adjointable →⋆ₐ[𝕜] E₀.hilbert.adjointable)
local notation "amp" => amp₀
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)
variable (H : ComplexificationData E₀ EC₀)
local notation "Cplx" => H.toComplex
local notation "Re" => H.toReal

attribute [local instance] genericWeightData_weightsTensorReal
  genericWeightData_weightsSourceReal
  genericWeightData_weightsTensorScalarTower
  genericWeightData_weightsSourceScalarTower
  genericWeightData_weightsComplexReal
  genericWeightData_weightsComplexOrder
  genericWeightData_weightsComplexStarOrder

local notation "φ" => genericComplexAmp d E₀ EC₀ amp₀ H
local notation "σ" => d.E.realConjugation
local notation "τ" => EquivariantHilbertModule.conjugationStarAlgHom (EC)

variable (Q : I → E₀.hilbert.adjointable)
local notation "QC" => fun i => (Cplx) (Q i)


omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [α.StronglyContinuous] [d.E.StronglyContinuous] in
theorem genericRepresentationAdj_continuous : Continuous (repAdj d) := by
  let f : A →ₗ[𝕜] (M).adjointable :=
    { toFun := repAdj d
      map_add' := fun a b => Subtype.ext (map_add d.representation a b)
      map_smul' := fun r a => Subtype.ext (map_smul d.representation r a) }
  exact (f.mkContinuous 1 (fun a => (d.representation_bound a).trans_eq (one_mul _).symm)).continuous

def genericConnectionDefectSet : Set D :=
  (⋃ i, ({Q i*Q i-1,P*Q i+Q i*P} : Set D) ∪ Set.range (fun g : G => (E).translate g (Q i)-Q i) ∪
    Set.range (fun a : A => Q i*(π) a-(π) a*Q i)) ∪ Set.range (fun p : I × I => Q p.1-Q p.2)

end Bost.Analytic.KasparovCycle
