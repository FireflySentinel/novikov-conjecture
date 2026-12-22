module

public import Novikov.WallSurgery.Even.Defs
public import Novikov.ComplexProjectiveSmoothAtlas
public import Novikov.IntegralRelativeCrossProduct

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere CompactManifold closedModel cobordismModel
  RelativeCobordism IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel Orientation DegreeOneData
  IsPoincarePair sphereClass sphereSign FramingExtendsIn twistRelations IsOrientationChain
  identityNormalMap IsFramingOrientation)

universe u v

section Tube

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k r s : ℕ} {ξ : ProjectionBundle Y}

abbrev FramedTube (U : UniversalCover π Y) (φ : C(M, Y)) (k : ℕ) :=
  C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Cover U φ)

def basePoint (k : ℕ) : HandleSphere (k + 1) :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

def meridian (k : ℕ) :
    C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨fun z => (basePoint k, z.1), by fun_prop⟩

def parallel (k : ℕ) :
    C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨fun z => (z, (basePoint k).1), by fun_prop⟩

def coreSphere (k : ℕ) :
    C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨fun z => (z, 0), by fun_prop⟩

def sphereImage {Z : Type*} [TopologicalSpace Z] (g : C(HandleSphere (k + 1), Z)) :
    Homology ℤ Z k :=
  (inducedMap ℤ g).homologyMap k (sphereClass k)

def tubeSplit (k : ℕ) : (Fin (k + (k + 1)) → ℝ) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) where
  toFun v := (WithLp.toLp 2 fun i => v (Fin.castAdd (k + 1) i),
    WithLp.toLp 2 fun i => v (Fin.natAdd k i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tubeSign (o : Orientation J w U φ) (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E)
    (f : FramedTube U φ k) (a : HandleSphere (k + 1)) : ℤ :=
  let D : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E :=
    mfderiv (tubeModel (k + 1) k) J (fun p => (f p).1.1) (a, 0)
  o.sign (f (a, 0)) * sphereSign k a *
    (SignType.sign (LinearMap.det (tubeSplit k ∘ₗ
      e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D.toLinearMap)) : ℤ)

structure IsFramedTube (F : StableFraming J (ξ.pullback φ) s) (o : Orientation J w U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E) (f : FramedTube U φ k) : Prop where
  isSmoothOpenEmbedding : IsSmoothOpenEmbedding (tubeModel (k + 1) k) J fun p => (f p).1.1
  isInteriorPoint : ∀ p, J.IsInteriorPoint (f p).1.1
  framed : ∃ β : SphereDatum φ (k + 1), (∀ z, β.sphere z = (f (z, 0)).1.1) ∧
    FramingExtendsIn F (fun p => (f p).1.1) β.disc
  tubeSign_eq : ∀ a, tubeSign o e f a = 1

def coreUnion {ι : Type*} (f : ι → FramedTube U φ k) : Set M :=
  ⋃ i, range fun a => (f i (a, 0)).1.1

def coreComplementMap {ι : Type*} (f : ι → FramedTube U φ k) : C(↥(coreUnion f)ᶜ, Y) :=
  φ.comp ⟨Subtype.val, continuous_subtype_val⟩

def LiesOver {ι : Type*} (f : ι → FramedTube U φ k) (i : ι)
    (c : C(HandleSphere (k + 1), HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))))
    (g : C(HandleSphere (k + 1), Cover U (coreComplementMap f))) : Prop :=
  ∀ z, (g z).1.1.1 = (f i (c z)).1.1 ∧ (g z).1.2 = (f i (c z)).1.2

def HasMatrix (F : StableFraming J (ξ.pullback φ) s) (o : Orientation J w U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E) (A : SU w k r) : Prop :=
  ∃ f : Fin r → FramedTube U φ k, (∀ i, IsFramedTube F o e (f i)) ∧
    Pairwise (fun i j => Disjoint (range fun p => (f i p).1.1) (range fun p => (f j p).1.1)) ∧
    surgeryKernel w U φ k = Submodule.span (OrientedGroupRing w)ᵐᵒᵖ
      (range fun i => sphereImage ((f i).comp (coreSphere k))) ∧
    ∃ m p : Fin r → C(HandleSphere (k + 1), Cover U (coreComplementMap f)),
      (∀ i, LiesOver f i (meridian k) (m i)) ∧ (∀ i, LiesOver f i (parallel k) (p i)) ∧
      ∀ x : Fin r ⊕ Fin r → OrientedGroupRing w,
        ((∑ i, op (x (.inl i)) • (sphereImage (m i) :
            Homology ℤ (Cover U (coreComplementMap f)) k)) +
          ∑ i, op (x (.inr i)) • (sphereImage (p i) :
            Homology ℤ (Cover U (coreComplementMap f)) k)) = 0 ↔
          ∃ y : Fin r → OrientedGroupRing w, x = Matrix.mulVec (blockMatrix A.1) (Sum.elim y 0)

end Tube

def oddCoordinates (k : ℕ) : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] (Fin (2 * k + 1) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ
    (finCongr (show 2 * k + 1 = k + (k + 1) by omega))).toContinuousLinearEquiv

section NormalMaps

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]

structure DegreeOneNormalMap (w : π →* ℤˣ) (U : UniversalCover π Y) (A : Set Y)
    (ξ : ProjectionBundle Y) (k : ℕ) (z : Chains ℤ U.space (2 * k + 1))
    extends NormalMap.{u} ξ (2 * k + 1) where
  degreeOne : DegreeOneData (manifoldModel (2 * k + 1)) w U A toNormalMap.map (2 * k)
    (ContinuousLinearEquiv.refl ℝ _) z
  isFramingOrientation : IsFramingOrientation U toNormalMap.framing degreeOne.orientation

variable {w : π →* ℤˣ} {U : UniversalCover π Y} {A : Set Y} {ξ : ProjectionBundle Y} {k r : ℕ}
  {z : Chains ℤ U.space (2 * k + 1)}

def DegreeOneNormalMap.HasMatrix (P : DegreeOneNormalMap.{u} w U A ξ k z) (a : SU w k r) : Prop :=
  Odd.HasMatrix P.framing P.degreeOne.orientation (oddCoordinates k) a

def DegreeOneNormalMap.HasInvariant (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (θ : OddLGroup w k) : Prop :=
  IsConnectedMap k P.map ∧ ∃ (r : ℕ) (a : SU w k r), P.HasMatrix a ∧ θ = OddLGroup.mk a

def DegreeOneNormalMap.HasObstruction (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (θ : OddLGroup w k) : Prop :=
  ∃ Q : DegreeOneNormalMap.{u} w U A ξ k z,
    NormalBordant P.toNormalMap Q.toNormalMap ∧ Q.HasInvariant θ

end NormalMaps

section Theorem65

def cylinderCoordinates (j : ℕ) : (Fin (j + 1 + j + 1 + 1) → ℝ) ≃L[ℝ]
    (Fin (j + 1 + j + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_euclideanSpace_fin])

def cylinderTubeCoordinates (j : ℕ) : (Fin (j + 1 + (j + 1 + 1)) → ℝ) ≃L[ℝ]
    (Fin (j + 1 + j + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (show j + 1 + j + 1 + 1 = j + 1 + (j + 1 + 1) by
    omega))).toContinuousLinearEquiv.trans (cylinderCoordinates j)

variable {π : Type} [Group π]

structure Realisation (w : π →* ℤˣ) (j : ℕ)
    (X : CompactManifold.{u} (manifoldModel (j + 1 + j + 1)))
    (U : UniversalCover π X) (ν : ProjectionBundle X) (s : ℕ)
    (F : StableFraming (manifoldModel (j + 1 + j + 1)) (ν.pullback (ContinuousMap.id X)) s)
    (z : Chains ℤ (Cover U (ContinuousMap.id X)) (j + 1 + j + 1)) where
  upper : NormalMap.{u} ν (j + 1 + j + 1)
  upper_equiv : ∃ h : ContinuousMap.HomotopyEquiv upper.manifold X, ⇑h.toFun = upper.map
  corner : CompactManifold.{u} (closedModel (j + 1 + j))
  cobordism : RelativeCobordism X upper.manifold corner
  bordism : NormalBordism (identityNormalMap X ν s F) upper cobordism
  orientation : Orientation (cobordismModel (j + 1 + j + 1)) w U bordism.map
  chain : Chains ℤ (Cover U bordism.map) (j + 1 + j + 1 + 1)
  isOrientationChain : IsOrientationChain (cobordismModel (j + 1 + j + 1)) orientation
    (cylinderCoordinates j) chain
  lower : C(Cover U (ContinuousMap.id X), Cover U bordism.map)
  lower_base : ∀ x, (lower x).1.1 = cobordism.lower x.1.1
  lower_map : ∀ x, (lower x).1.2 = x.1.2
  boundary_chain : boundary ℤ (j + 1 + j + 1) chain + push ℤ lower (j + 1 + j + 1) z ∈
    supportedIn ℤ (Cover.base U bordism.map ⁻¹' (range cobordism.side ∪ range cobordism.upper))
      (j + 1 + j + 1) ⊔ twistRelations w (j + 1 + j + 1)

variable {w : π →* ℤˣ} {j r : ℕ} {X : CompactManifold.{u} (manifoldModel (j + 1 + j + 1))}
  {U : UniversalCover π X} {ν : ProjectionBundle X} {s : ℕ}
  {F : StableFraming (manifoldModel (j + 1 + j + 1)) (ν.pullback (ContinuousMap.id X)) s}
  {z : Chains ℤ (Cover U (ContinuousMap.id X)) (j + 1 + j + 1)}

def Realisation.HasMatrix (R : Realisation w j X U ν s F z) (a : SU w (j + 1) r) : Prop :=
  Odd.HasMatrix R.bordism.framing R.orientation (cylinderTubeCoordinates j) a

def Realisation.HasInvariant (R : Realisation w j X U ν s F z) (θ : OddLGroup w (j + 1)) :
    Prop :=
  IsConnectedMap (j + 1) R.bordism.map ∧
    ∃ (r : ℕ) (a : SU w (j + 1) r), R.HasMatrix a ∧ θ = OddLGroup.mk a

end Theorem65

abbrev ProjectivePlane : Type := (orientedComplexProjectiveSpace 1).space

instance : T2Space ProjectivePlane := (orientedComplexProjectiveSpace 1).hausdorff

instance : CompactSpace ProjectivePlane := (orientedComplexProjectiveSpace 1).compact

instance : SecondCountableTopology ProjectivePlane :=
  (orientedComplexProjectiveSpace 1).secondCountable

instance : ChartedSpace (Fin 4 → ℝ) ProjectivePlane := (orientedComplexProjectiveSpace 1).charts

instance : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ ProjectivePlane :=
  orientedComplexProjectiveSpace_smooth 1

structure IsComplexFundamentalChain (c : Chains ℤ ProjectivePlane 4) : Prop where
  boundary_eq : boundary ℤ 3 c = 0
  generator : ∀ x, IsLocalGenerator 4 x c
  positive : ∃ φ : Cochain ℤ ProjectivePlane 2,
    coboundary ℤ 2 φ = 0 ∧ 0 < φ (capAt ℤ 2 2 4 rfl φ c)

def IsProjectivePlaneData {η : ProjectionBundle ProjectivePlane} (L : NormalMap.{0} η 4) : Prop :=
  ∃ d : Diffeomorph (manifoldModel 4) 𝓘(ℝ, Fin 4 → ℝ) L.manifold ProjectivePlane ∞,
    ∀ x, d x = L.map x

def externalSum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (ξ : ProjectionBundle X)
    (η : ProjectionBundle Y) : ProjectionBundle (X × Y) where
  amb := ξ.amb + η.amb
  rank := ξ.rank + η.rank
  proj := ⟨fun y => (appendStab ξ.amb η.amb).toContinuousLinearMap.comp
      (((ξ.proj y.1).prodMap (η.proj y.2)).comp
        (appendStab ξ.amb η.amb).symm.toContinuousLinearMap), by
    have h : Continuous fun y : X × Y => (ξ.proj y.1).prodMap (η.proj y.2) :=
      (ContinuousLinearMap.prodMapL ℝ (Fin ξ.amb → ℝ) (Fin ξ.amb → ℝ) (Fin η.amb → ℝ)
        (Fin η.amb → ℝ)).continuous.comp
        ((ξ.proj.continuous.comp continuous_fst).prodMk (η.proj.continuous.comp continuous_snd))
    exact continuous_const.clm_comp (h.clm_comp continuous_const)⟩
  idem y := by
    have h : ((ξ.proj y.1).prodMap (η.proj y.2)).comp ((ξ.proj y.1).prodMap (η.proj y.2)) =
        (ξ.proj y.1).prodMap (η.proj y.2) :=
      ContinuousLinearMap.ext fun a => Prod.ext (DFunLike.congr_fun (ξ.idem y.1) a.1)
        (DFunLike.congr_fun (η.idem y.2) a.2)
    set e := appendStab ξ.amb η.amb
    set P := (ξ.proj y.1).prodMap (η.proj y.2)
    refine ContinuousLinearMap.ext fun v => ?_
    change e (P (e.symm (e (P (e.symm v))))) = e (P (e.symm v))
    rw [e.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun h (e.symm v))
  finrank_range y := by
    set e := appendStab ξ.amb η.amb
    set P := (ξ.proj y.1).toLinearMap with hP
    set Q := (η.proj y.2).toLinearMap with hQ
    have h : LinearMap.range (e.toLinearEquiv.toLinearMap ∘ₗ (P.prodMap Q) ∘ₗ
        e.symm.toLinearEquiv.toLinearMap) =
        ((LinearMap.range P).prod (LinearMap.range Q)).map e.toLinearEquiv.toLinearMap := by
      rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
        (LinearEquiv.range e.symm.toLinearEquiv), LinearMap.range_prodMap]
    let f : ((LinearMap.range P).prod (LinearMap.range Q)) ≃ₗ[ℝ]
        LinearMap.range P × LinearMap.range Q :=
      { toFun := fun a => (⟨a.1.1, a.2.1⟩, ⟨a.1.2, a.2.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun b => ⟨(b.1.1, b.2.1), b.1.2, b.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    change finrank ℝ (LinearMap.range (e.toLinearEquiv.toLinearMap ∘ₗ (P.prodMap Q) ∘ₗ
        e.symm.toLinearEquiv.toLinearMap)) = _
    rw [h, LinearEquiv.finrank_map_eq, f.finrank_eq, finrank_prod, hP, hQ, ξ.finrank_range,
      η.finrank_range]

structure IsProductNormalMap {X : Type} [TopologicalSpace X] {ξ : ProjectionBundle X}
    {η : ProjectionBundle ProjectivePlane} {m m' : ℕ} (hm : m + 4 = m') (P : NormalMap.{0} ξ m)
    (L : NormalMap.{0} η 4) (Q : NormalMap.{0} (externalSum ξ η) m')
    (d : Diffeomorph ((manifoldModel m).prod (manifoldModel 4)) (manifoldModel m')
      (P.manifold × L.manifold) Q.manifold ∞) : Prop where
  map_eq : ∀ x y, Q.map (d (x, y)) = (P.map x, L.map y)
  framing : ∃ F : StableFraming (manifoldModel m') ((externalSum ξ η).pullback Q.map)
      (P.stab + L.stab),
    (∀ (x : P.manifold) (y : L.manifold) (v : Fin m → ℝ) (t : Fin 4 → ℝ)
        (b : Fin (ξ.amb + η.amb) → ℝ) (c : Fin (P.stab + L.stab) → ℝ),
      let a := P.framing.toFun x
        (v, ((appendStab ξ.amb η.amb).symm b).1, ((appendStab P.stab L.stab).symm c).1)
      let a' := L.framing.toFun y
        (t, ((appendStab ξ.amb η.amb).symm b).2, ((appendStab P.stab L.stab).symm c).2)
      F.toFun (d (x, y))
          (mfderiv ((manifoldModel m).prod (manifoldModel 4)) (manifoldModel m') d (x, y)
            (v, t), b, c) =
        (appendStab m 4 (a.1, a'.1) ∘ Fin.cast hm.symm,
          appendStab ξ.rank η.rank (a.2.1, a'.2.1),
          appendStab P.stab L.stab (a.2.2, a'.2.2))) ∧
      Q.framing.StablyHomotopic F

structure IsSameForm {π : Type} [Group π] {w : π →* ℤˣ} {k l : ℕ} (a : SimpleHermitianForm w k)
    (b : SimpleHermitianForm w l) : Prop where
  rank_eq : a.rank = b.rank
  pairing_eq : ∀ x y : Fin b.rank → OrientedGroupRing w,
    b.form.pairing x y = a.form.pairing (x ∘ Fin.cast rank_eq) (y ∘ Fin.cast rank_eq)
  selfInt_eq : ∀ (x : Fin b.rank → OrientedGroupRing w) (ν : OrientedGroupRing w),
    b.form.selfInt x = QuadraticQuotient.mk ν ↔
      a.form.selfInt (x ∘ Fin.cast rank_eq) = QuadraticQuotient.mk ν

section ProductChain

variable {π : Type} [Group π] {Y : Type} [TopologicalSpace Y] {U : UniversalCover π Y}
  {U' : UniversalCover π (Y × ProjectivePlane)}

def productChain (lift : U.space × ProjectivePlane ≃ₜ U'.space) {p m : ℕ} (h : p + 4 = m)
    (z : Chains ℤ U.space p) (c : Chains ℤ ProjectivePlane 4) : Chains ℤ U'.space m :=
  push ℤ (lift : C(U.space × ProjectivePlane, U'.space)) m
    (integralSingularCrossAt (TopCat.of U.space) (TopCat.of ProjectivePlane) m p 4 h z c)

end ProductChain

end Novikov.WallSurgery.Odd
