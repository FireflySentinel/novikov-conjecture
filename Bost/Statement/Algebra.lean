module

public import Bost.Statement.IsCStar
public import Bost.LocallyCompact.KasparovHomotopyClasses
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.Analytic.NonUnitalComparison
public import Novikov.CrossedProduct.Involution
public import Bost.Analytic.CovariantRepresentation

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter
open scoped ZeroAtInfty Topology

namespace Bost.Statement

universe u v w

structure GAlgebra (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] where
  carrier : Type u
  [normedRing : NonUnitalNormedRing carrier]
  [starRing : StarRing carrier]
  [cstarRing : CStarRing carrier]
  [normedSpace : NormedSpace 𝕜 carrier]
  [starModule : StarModule 𝕜 carrier]
  [scalarTower : IsScalarTower 𝕜 carrier carrier]
  [smulCommClass : SMulCommClass 𝕜 carrier carrier]
  [complete : CompleteSpace carrier]
  [realSpace : NormedSpace ℝ carrier]
  [realTower : IsScalarTower ℝ 𝕜 carrier]
  [realScalarTower : IsScalarTower ℝ carrier carrier]
  [realSMulCommClass : SMulCommClass ℝ carrier carrier]
  action : IsometricAction 𝕜 G carrier

attribute [instance] GAlgebra.normedRing GAlgebra.starRing GAlgebra.cstarRing
  GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower GAlgebra.smulCommClass
  GAlgebra.complete GAlgebra.realSpace GAlgebra.realTower GAlgebra.realScalarTower
  GAlgebra.realSMulCommClass

namespace GAlgebra

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]

theorem starModule_real (B : GAlgebra.{u} 𝕜 G) : StarModule ℝ B.carrier where
  star_smul r a := by
    rw [star_trivial r, RCLike.real_smul_eq_coe_smul (K := 𝕜),
      RCLike.real_smul_eq_coe_smul (K := 𝕜), star_smul, RCLike.star_def, RCLike.conj_ofReal]

instance (B : GAlgebra.{u} 𝕜 G) : StarModule ℝ B.carrier := starModule_real B

def Admissible (B : GAlgebra.{u} 𝕜 G) : Prop :=
  B.action.PreservesStar ∧ IsCStar 𝕜 B.carrier ∧ TopologicalSpace.SeparableSpace B.carrier

variable [TopologicalSpace G]

abbrev Cycle (B C : GAlgebra.{u} 𝕜 G) : Type (max u v (w + 1)) :=
  Analytic.ContinuousKasparovCycle.{v, 0, u, u, w} B.action C.action

abbrev KK (B C : GAlgebra.{u} 𝕜 G) : Type (max u v (w + 1)) :=
  Analytic.ContinuousKasparovHomotopyClasses.{0, v, u, u, w} B.action C.action

variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

abbrev Crossed (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (B : GAlgebra.{u} 𝕜 G)
    [B.action.StronglyContinuous] : Type (max u v) :=
  LocallyCompact.HaarCrossedProduct B.action μ

end GAlgebra

section Suspension

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

def openCube (m : ℕ) : Set (Fin m → unitInterval) := (Cube.boundary (Fin m))ᶜ

abbrev Susp (m : ℕ) (A : Type u) [NonUnitalNormedRing A] : Type u := C₀(openCube m, A)

def suspensionOn (α : IsometricAction 𝕜 G A) (m : ℕ) (g : G) (f : Susp m A) : Susp m A :=
  ⟨⟨fun x => α g (f x), (α.continuous g).comp f.continuous⟩,
    (show Tendsto (fun a : A => α g a) (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using (α.continuous g).tendsto (0 : A)).comp f.zero_at_infty'⟩

theorem suspensionOn_norm_le (α : IsometricAction 𝕜 G A) (m : ℕ) (g : G) (f : Susp m A) :
    ‖suspensionOn α m g f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x =>
    (α.norm_apply g (f x)).trans_le (f.toBCF.norm_coe_le_norm _)

def suspensionEquiv (α : IsometricAction 𝕜 G A) (m : ℕ) (g : G) : Susp m A ≃+* Susp m A where
  toFun := suspensionOn α m g
  invFun := suspensionOn α m g⁻¹
  left_inv f := ZeroAtInftyContinuousMap.ext fun x => by
    change α g⁻¹ (α g (f x)) = f x
    rw [← α.mul_apply, inv_mul_cancel, α.one_apply]
  right_inv f := ZeroAtInftyContinuousMap.ext fun x => by
    change α g (α g⁻¹ (f x)) = f x
    rw [← α.mul_apply, mul_inv_cancel, α.one_apply]
  map_add' f h := ZeroAtInftyContinuousMap.ext fun x => map_add (α g) (f x) (h x)
  map_mul' f h := ZeroAtInftyContinuousMap.ext fun x => map_mul (α g) (f x) (h x)

def suspensionAction (α : IsometricAction 𝕜 G A) (m : ℕ) : IsometricAction 𝕜 G (Susp m A) where
  toMonoidHom :=
    { toFun := suspensionEquiv α m
      map_one' := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
        change α 1 (f x) = f x
        rw [α.one_apply]
      map_mul' g h := RingEquiv.ext fun f => ZeroAtInftyContinuousMap.ext fun x => by
        change α (g * h) (f x) = α g (α h (f x))
        rw [α.mul_apply] }
  smul_toMonoidHom g r f := ZeroAtInftyContinuousMap.ext fun x => α.map_smul g r (f x)
  norm_toMonoidHom g f := by
    apply le_antisymm (suspensionOn_norm_le α m g f)
    have h := suspensionOn_norm_le α m g⁻¹ (suspensionOn α m g f)
    exact (congrArg norm ((suspensionEquiv α m g).left_inv f)).symm.le.trans h

end Suspension

end Bost.Statement
