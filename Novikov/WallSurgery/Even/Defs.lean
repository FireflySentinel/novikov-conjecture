module

public import Novikov.WallSurgery.Normal.Trace
public import Novikov.WallSurgery.LGroup.Functor
public import Novikov.LefschetzDuality.Basic
public import Novikov.SmoothCobordism.Whitney.Defs
public import Mathlib.Data.Sym.Sym2

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Whitney (IsGenericImmersion IsTransverse)
open Novikov.WallSurgery.Normal

universe u v

structure UniversalCover (π : Type) [Group π] (Y : Type v) [TopologicalSpace Y] where
  space : Type v
  [topology : TopologicalSpace space]
  [action : MulAction π space]
  [continuousConstSMul : ContinuousConstSMul π space]
  [simplyConnected : SimplyConnectedSpace space]
  proj : C(space, Y)
  isQuotientCoveringMap : IsQuotientCoveringMap proj π

attribute [instance] UniversalCover.topology UniversalCover.action
  UniversalCover.continuousConstSMul UniversalCover.simplyConnected

section Cover

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]

theorem UniversalCover.proj_smul (U : UniversalCover π Y) (g : π) (x : U.space) :
    U.proj (g • x) = U.proj x :=
  U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit x g)

def Cover (U : UniversalCover π Y) (φ : C(M, Y)) : Type (max u v) :=
  {p : M × U.space // φ p.1 = U.proj p.2}

variable (U : UniversalCover π Y) (φ : C(M, Y))

instance : TopologicalSpace (Cover U φ) :=
  inferInstanceAs (TopologicalSpace {p : M × U.space // φ p.1 = U.proj p.2})

instance : MulAction π (Cover U φ) where
  smul g x := ⟨(x.1.1, g • x.1.2), x.2.trans (U.proj_smul g x.1.2).symm⟩
  one_smul x := Subtype.ext (Prod.ext rfl (one_smul π x.1.2))
  mul_smul g h x := Subtype.ext (Prod.ext rfl (mul_smul g h x.1.2))

instance : ContinuousConstSMul π (Cover U φ) where
  continuous_const_smul g := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_const_smul g).comp (continuous_snd.comp continuous_subtype_val))

def Cover.base : C(Cover U φ, M) :=
  ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩

def Cover.map : C(Cover U φ, U.space) :=
  ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩

end Cover

section Twisted

variable {π : Type} [Group π] (w : π →* ℤˣ) {E : Type*} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

def twistRelations (n : ℕ) : Submodule ℤ (Chains ℤ E n) :=
  Submodule.span ℤ (range fun p : π × Chains ℤ E n =>
    push ℤ (translate π p.1) n p.2 - (w p.1 : ℤ) • p.2)

def IsTwistedCycle (B : Set E) : (n : ℕ) → Chains ℤ E n → Prop
  | 0, _ => True
  | n + 1, z => boundary ℤ n z ∈ supportedIn ℤ B n ⊔ twistRelations w n

def twistedDeckSum (n : ℕ) : MonoidAlgebra ℤ π →ₗ[ℤ] (Chains ℤ E n →ₗ[ℤ] Chains ℤ E n) :=
  (Finsupp.linearCombination ℤ fun g : π => (w g : ℤ) • push ℤ (translate π g⁻¹) n).comp
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

def twistedCap (p q r : ℕ) (h : p + q = r) (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) :
    Chains ℤ E r →ₗ[ℤ] Chains ℤ E p :=
  linearExtend fun σ =>
    twistedDeckSum w p (ψ (generator (σ.comp (backFace q r (by omega)))))
      (generator (σ.comp (frontFace p r (by omega))))

end Twisted

section Poincare

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]

structure IsDualityPair (w : π →* ℤˣ) (U : UniversalCover π Y) (A : Set Y) (n : ℕ)
    (z : Chains ℤ U.space n) : Prop where
  isTwistedCycle : IsTwistedCycle w (U.proj ⁻¹' A) n z
  vanishing : ∀ p, n < p → Subsingleton (Homology ℤ U.space p) ∧
    Subsingleton (Relative.Homology ℤ (U.proj ⁻¹' A) p) ∧
    Subsingleton (EquivariantCohomology ℤ π (∅ : Set U.space) p) ∧
    Subsingleton (EquivariantCohomology ℤ π (U.proj ⁻¹' A) p)
  absolute : ∀ (p q : ℕ) (h : p + q = n),
    ∃ D : EquivariantCohomology ℤ π (∅ : Set U.space) q ≃ₗ[ℤ]
        Relative.Homology ℤ (U.proj ⁻¹' A) p,
      ∀ ψ : equivariantCocycles ℤ π (∅ : Set U.space) q,
        ∃ hc : (supportedComplex ℤ (U.proj ⁻¹' A)).projection.f p (twistedCap w p q n h ψ.1 z) ∈
            (Relative.complex ℤ (U.proj ⁻¹' A)).cycles p,
          D (equivariantClass ℤ π ψ) = (Relative.complex ℤ (U.proj ⁻¹' A)).cycleClass _ hc
  relative : ∀ (p q : ℕ) (h : p + q = n),
    ∃ D : EquivariantCohomology ℤ π (U.proj ⁻¹' A) q ≃ₗ[ℤ] Homology ℤ U.space p,
      ∀ ψ : equivariantCocycles ℤ π (U.proj ⁻¹' A) q,
        ∃ hc : twistedCap w p q n h ψ.1 z ∈ (singularComplex ℤ U.space).cycles p,
          D (equivariantClass ℤ π ψ) = (singularComplex ℤ U.space).cycleClass _ hc

structure PoincareComponent (w : π →* ℤˣ) (U : UniversalCover π Y) (C : Set Y) (n : ℕ) where
  group : Type
  [isGroup : Group group]
  cover : UniversalCover group C
  hom : group →* π
  lift : C(cover.space, U.space)
  proj_lift : ∀ x, U.proj (lift x) = cover.proj x
  lift_smul : ∀ (g : group) x, lift (g • x) = hom g • lift x
  chain : Chains ℤ cover.space n
  isDualityPair : IsDualityPair (w.comp hom) cover ∅ n chain

structure IsPoincarePair (w : π →* ℤˣ) (U : UniversalCover π Y) (A : Set Y) (n : ℕ)
    (z : Chains ℤ U.space (n + 1)) : Prop extends IsDualityPair w U A (n + 1) z where
  boundary_isPoincare : ∃ (ι : Type) (_ : Fintype ι) (C : ι → Set Y)
    (P : ∀ i, PoincareComponent w U (C i) n),
      Pairwise (Disjoint on C) ∧ ⋃ i, C i = A ∧ (∀ i, ∃ O, IsOpen O ∧ C i = A ∩ O) ∧
      ∑ i, push ℤ (P i).lift n (P i).chain - boundary ℤ n z ∈
        LinearMap.range (boundary ℤ n) ⊔ twistRelations w n

end Poincare

section Manifold

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) [ChartedSpace H M]

structure Orientation (w : π →* ℤˣ) (U : UniversalCover π Y) (φ : C(M, Y)) where
  sign : Cover U φ → ℤˣ
  compatible : ∀ x : Cover U φ, ∀ᶠ y in 𝓝 x, (sign y : ℤ) = sign x *
    (SignType.sign (show E →L[ℝ] E from mfderiv J J (chartAt H x.1.1) y.1.1).det : ℤ)
  equivariant : ∀ (g : π) (x : Cover U φ), sign (g • x) = w g * sign x

def simplexCoord (n : ℕ) (a : Simplex n) : Fin n → ℝ :=
  fun i => a.1 i.succ - ((n : ℝ) + 1)⁻¹

variable {w : π →* ℤˣ} {U : UniversalCover π Y} {φ : C(M, Y)}

def IsOrientationChain (o : Orientation J w U φ) {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] E)
    (z : Chains ℤ (Cover U φ) n) : Prop :=
  ∀ x : Cover U φ, J.IsInteriorPoint x.1.1 → ∃ σ : C(Simplex n, Cover U φ),
    (∃ r : ℝ, 0 < r ∧ ∀ a, (σ a).1.1 ∈ (chartAt H x.1.1).source ∧
      extChartAt J x.1.1 (σ a).1.1 = extChartAt J x.1.1 x.1.1 + r • e (simplexCoord n a)) ∧
    (∀ a, simplexCoord n a = 0 → σ a = x) ∧
    ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, (w g : ℤ) • push ℤ (translate π g) n z - (o.sign x : ℤ) • generator σ ∈
        LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ ({x}ᶜ : Set (Cover U φ)) n

structure DegreeOneData (w : π →* ℤˣ) (U : UniversalCover π Y) (A : Set Y) (φ : C(M, Y)) (n : ℕ)
    (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E) (z : Chains ℤ U.space (n + 1)) where
  orientation : Orientation J w U φ
  chain : Chains ℤ (Cover U φ) (n + 1)
  isOrientationChain : IsOrientationChain J orientation e chain
  boundary_chain : boundary ℤ n chain ∈
    supportedIn ℤ (Cover.base U φ ⁻¹' J.boundary M) n ⊔ twistRelations w n
  push_chain : push ℤ (Cover.map U φ) (n + 1) chain - z ∈
    LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ (U.proj ⁻¹' A) (n + 1) ⊔
      twistRelations w (n + 1)
  maps_boundary : MapsTo φ (J.boundary M) A
  boundary_equiv : ∃ h : ContinuousMap.HomotopyEquiv (J.boundary M) A, ∀ x, (h x : Y) = φ x.1

end Manifold

section Kernel

variable {π : Type} [Group π] (w : π →* ℤˣ) {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] (U : UniversalCover π Y) (φ : C(M, Y))

def deckAction (k : ℕ) : π →* Module.End ℤ (Homology ℤ (Cover U φ) k) where
  toFun g := (inducedMap ℤ (translate π g)).homologyMap k
  map_one' := by
    have h : (translate π (1 : π) : C(Cover U φ, Cover U φ)) = ContinuousMap.id _ :=
      ContinuousMap.ext fun x => one_smul π x
    rw [h, inducedMap_id, ChainMap.homologyMap_id]
    rfl
  map_mul' g h := by
    have e : (translate π (g * h) : C(Cover U φ, Cover U φ)) =
        (translate π g).comp (translate π h) :=
      ContinuousMap.ext fun x => mul_smul g h x
    rw [e, inducedMap_comp, ChainMap.homologyMap_comp]
    rfl

def rightActionHom (k : ℕ) :
    OrientedGroupRing w →+* (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ :=
  (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π
    { toFun := fun g => op (deckAction U φ k g⁻¹)
      map_one' := by rw [inv_one, map_one, op_one]
      map_mul' := fun g h => by rw [_root_.mul_inv_rev, map_mul, op_mul] }).toRingHom.comp
    (OrientedGroupRing.toGroupRing (w := w)).toRingHom

def oppositeActionHom (k : ℕ) :
    (OrientedGroupRing w)ᵐᵒᵖ →+* Module.End ℤ (Homology ℤ (Cover U φ) k) where
  toFun a := (rightActionHom w U φ k a.unop).unop
  map_one' := by rw [unop_one, map_one, unop_one]
  map_mul' a b := by rw [unop_mul, map_mul, unop_mul]
  map_zero' := by rw [unop_zero, map_zero, unop_zero]
  map_add' a b := by rw [unop_add, map_add, unop_add]

instance instModuleHomologyCover (k : ℕ) :
    Module (OrientedGroupRing w)ᵐᵒᵖ (Homology ℤ (Cover U φ) k) :=
  Module.compHom _ (oppositeActionHom w U φ k)

theorem homologyMap_map_deckAction (k : ℕ) (g : π) (x : Homology ℤ (Cover U φ) k) :
    (inducedMap ℤ (Cover.map U φ)).homologyMap k (deckAction U φ k g x) =
      (inducedMap ℤ (translate π g)).homologyMap k
        ((inducedMap ℤ (Cover.map U φ)).homologyMap k x) := by
  have e : (Cover.map U φ).comp (translate π g) = (translate π g).comp (Cover.map U φ) := rfl
  change ((inducedMap ℤ (Cover.map U φ)).homologyMap k).comp
      ((inducedMap ℤ (translate π g)).homologyMap k) x =
    ((inducedMap ℤ (translate π g)).homologyMap k).comp
      ((inducedMap ℤ (Cover.map U φ)).homologyMap k) x
  rw [← ChainMap.homologyMap_comp, ← ChainMap.homologyMap_comp, ← inducedMap_comp,
    ← inducedMap_comp, e]

def surgeryKernel (k : ℕ) :
    Submodule (OrientedGroupRing w)ᵐᵒᵖ (Homology ℤ (Cover U φ) k) where
  carrier := {x | (inducedMap ℤ (Cover.map U φ)).homologyMap k x = 0}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := by
    change _ = 0 at hx hy ⊢
    rw [map_add, hx, hy, add_zero]
  smul_mem' a x hx := by
    change _ = 0 at hx
    change (inducedMap ℤ (Cover.map U φ)).homologyMap k (oppositeActionHom w U φ k a x) = 0
    obtain ⟨b, rfl⟩ : ∃ b : MonoidAlgebra ℤ π, a = op (OrientedGroupRing.toGroupRing.symm b) :=
      ⟨OrientedGroupRing.toGroupRing a.unop, rfl⟩
    induction b using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, op_zero, map_zero, LinearMap.zero_apply, map_zero]
    | add b c hb hc =>
      rw [map_add, op_add, map_add, LinearMap.add_apply, map_add, hb, hc, add_zero]
    | single g n =>
      have e : oppositeActionHom w U φ k
          (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n))) =
            n • deckAction U φ k g⁻¹ := by
        change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π _
          (MonoidAlgebra.single g n)).unop = _
        rw [MonoidAlgebra.lift_single]
        rfl
      rw [e]
      change (inducedMap ℤ (Cover.map U φ)).homologyMap k (n • deckAction U φ k g⁻¹ x) = 0
      rw [map_zsmul, homologyMap_map_deckAction, hx, map_zero]
      exact zsmul_zero n

end Kernel

def sphereClass (k : ℕ) : Homology ℤ (HandleSphere (k + 1)) k :=
  Classical.epsilon fun z => ∀ y, ∃ n : ℤ, y = n • z

def sphereSplit (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin k) where
  toFun y := (y 0, WithLp.toLp 2 fun i => y i.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sphereSign (k : ℕ) (a : HandleSphere (k + 1)) : ℤ :=
  let D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) a
  (SignType.sign (LinearMap.det (sphereSplit k ∘ₗ
    (LinearMap.toSpanSingleton ℝ _ (a : EuclideanSpace ℝ (Fin (k + 1)))).coprod D.toLinearMap)) : ℤ)

def blockSplit (k : ℕ) :
    (Fin (k + k) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) where
  toFun v := (WithLp.toLp 2 fun i => v (Fin.castAdd k i), WithLp.toLp 2 fun i => v (Fin.natAdd k i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section Framing

variable {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {ξ : ProjectionBundle Y} {q m s : ℕ} {φ : C(M, Y)}

def FramingExtendsIn (F : StableFraming J (ξ.pullback φ) s)
    (f : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → M)
    (g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)) : Prop :=
  ∃ (j : ℕ) (Φ : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      (((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin (m + 1))) × (Fin ξ.amb → ℝ) ×
        (Fin (s + j) → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ))),
    Continuous Φ ∧ (∀ x h w c, Φ x (h, ξ.proj (g x) w, c) = Φ x (h, w, c)) ∧
      (∀ x, BijOn (Φ x) {p | ξ.proj (g x) p.2.1 = p.2.1} univ) ∧
      ∀ (z : HandleSphere q) (v : EuclideanSpace ℝ (Fin (q - 1))) (r : ℝ)
        (e : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ),
        let y := F.toFun (f (z, 0))
          (mfderiv (Normal.tubeModel q m) J f (z, 0) (v, e), w, fun i => c (Fin.castAdd j i))
        Φ (sphereToBall z)
            (((show EuclideanSpace ℝ (Fin q) from
                mfderiv (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
                  ((↑) : HandleSphere q → EuclideanSpace ℝ (Fin q)) z v) + r • z.1, e), w, c) =
          (y.1, y.2.1, appendStab (s + 1) j
            (Fin.snoc (α := fun _ => ℝ) y.2.2 r, fun i => c (Fin.natAdd s i)))

end Framing

section Immersion

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : π →* ℤˣ} {U : UniversalCover π Y} {φ : C(M, Y)}

abbrev FramedSphere (U : UniversalCover π Y) (φ : C(M, Y)) (j : ℕ) :=
  C(HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)), Cover U φ)

def core {j : ℕ} (f : FramedSphere U φ j) : C(HandleSphere (j + 2), Cover U φ) :=
  f.comp ⟨fun a => (a, 0), continuous_id.prodMk continuous_const⟩

def baseCore {j : ℕ} (f : FramedSphere U φ j) : HandleSphere (j + 2) → M :=
  fun a => (f (a, 0)).1.1

def baseDatum {q : ℕ} (α : SphereDatum (Cover.map U φ) q) : SphereDatum φ q where
  sphere := (Cover.base U φ).comp α.sphere
  disc := U.proj.comp α.disc
  disc_sphere z := by
    change U.proj (α.disc (sphereToBall z)) = φ (α.sphere z).1.1
    rw [α.disc_sphere]
    exact (α.sphere z).2.symm

def Represents {ξ : ProjectionBundle Y} {s j : ℕ} (F : StableFraming J (ξ.pullback φ) s)
    (x : surgeryKernel w U φ (j + 1)) (f : FramedSphere U φ j) : Prop :=
  IsLocalDiffeomorph (Normal.tubeModel (j + 2) j) J ∞ (fun p => (f p).1.1) ∧
    (inducedMap ℤ (core f)).homologyMap (j + 1) (sphereClass (j + 1)) = x.1 ∧
    ∃ α : SphereDatum (Cover.map U φ) (j + 2), (∀ z, α.sphere z = f (z, 0)) ∧
      ∃ β : SphereDatum φ (j + 2), (baseDatum α).Homotopic β ∧
        (∀ z, β.sphere z = (f (z, 0)).1.1) ∧ FramingExtendsIn F (fun p => (f p).1.1) β.disc

def IsGenericSphere (J : ModelWithCorners ℝ E H) [IsManifold J ∞ M] {j : ℕ}
    (f : FramedSphere U φ j) : Prop :=
  IsGenericImmersion (EuclideanSpace ℝ (Fin (j + 1))) J (baseCore f)

def AreTransverse (J : ModelWithCorners ℝ E H) [IsManifold J ∞ M] {j : ℕ}
    (f g : FramedSphere U φ j) : Prop :=
  IsTransverse (EuclideanSpace ℝ (Fin (j + 1))) (EuclideanSpace ℝ (Fin (j + 1))) J
    (baseCore f) (baseCore g)

def crossingSign {j : ℕ} (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedSphere U φ j)
    (a b : HandleSphere (j + 2)) : ℤ :=
  let D₁ : EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] E :=
    mfderiv (𝓡 (j + 2 - 1)) J (baseCore f) a
  let D₂ : EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] E :=
    mfderiv (𝓡 (j + 2 - 1)) J (baseCore g) b
  o.sign (f (a, 0)) * sphereSign (j + 1) a * sphereSign (j + 1) b *
    (SignType.sign (LinearMap.det (blockSplit (j + 1) ∘ₗ
      e.symm.toContinuousLinearMap.toLinearMap ∘ₗ D₁.toLinearMap.coprod D₂.toLinearMap)) : ℤ)

def intersectionSum {j : ℕ} (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedSphere U φ j) :
    OrientedGroupRing w :=
  ∑ᶠ h : π, ∑ᶠ p : HandleSphere (j + 2) × HandleSphere (j + 2),
    ∑ᶠ _ : h • g (p.2, 0) = f (p.1, 0),
      OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single h (crossingSign o e f g p.1 p.2))

def selfIntersectionSum {j : ℕ} (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f : FramedSphere U φ j) :
    QuadraticQuotient w (j + 1) :=
  ∑ᶠ t : Sym2 (HandleSphere (j + 2)), ∑ᶠ _ : ¬t.IsDiag, ∑ᶠ h : π,
    ∑ᶠ _ : h • f (t.out.2, 0) = f (t.out.1, 0),
      QuadraticQuotient.mk (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single h (crossingSign o e f f t.out.1 t.out.2)))

structure IsIntersectionForm {ξ : ProjectionBundle Y} {s j : ℕ}
    (F : StableFraming J (ξ.pullback φ) s) (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E)
    (lam : surgeryKernel w U φ (j + 1) → surgeryKernel w U φ (j + 1) → OrientedGroupRing w)
    (mu : surgeryKernel w U φ (j + 1) → QuadraticQuotient w (j + 1)) : Prop where
  exists_representatives : ∀ x y : surgeryKernel w U φ (j + 1), ∃ f g : FramedSphere U φ j,
    Represents F x f ∧ Represents F y g ∧ IsGenericSphere J f ∧ IsGenericSphere J g ∧ AreTransverse J f g
  pairing_eq : ∀ (x y : surgeryKernel w U φ (j + 1)) (f g : FramedSphere U φ j), Represents F x f → Represents F y g →
    AreTransverse J f g → lam x y = intersectionSum o e f g
  selfInt_eq : ∀ (x : surgeryKernel w U φ (j + 1)) (f : FramedSphere U φ j), Represents F x f → IsGenericSphere J f →
    mu x = selfIntersectionSum o e f
  pairing_add_right : ∀ x y z, lam x (y + z) = lam x y + lam x z
  pairing_smul_right : ∀ x y (a : OrientedGroupRing w), lam x (op a • y) = lam x y * a
  pairing_swap : ∀ x y, lam y x = Wall.sign (j + 1) • star (lam x y)
  pairing_self : ∀ x, lam x x = QuadraticQuotient.symmetrize (mu x)
  selfInt_add : ∀ x y, mu (x + y) = mu x + mu y + QuadraticQuotient.mk (lam x y)
  selfInt_smul : ∀ x (a : OrientedGroupRing w), mu (op a • x) = QuadraticQuotient.conj a (mu x)
  eq_of_pairing_eq : ∀ x y, (∀ z, lam x z = lam y z) → x = y
  exists_pairing_eq : ∀ f : surgeryKernel w U φ (j + 1) →+ OrientedGroupRing w,
    (∀ y (a : OrientedGroupRing w), f (op a • y) = f y * a) → ∃ x, ∀ y, lam x y = f y

def HasObstruction {ξ : ProjectionBundle Y} {s j : ℕ} (F : StableFraming J (ξ.pullback φ) s)
    (o : Orientation J w U φ) (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E)
    (a : SimpleHermitianForm w (j + 1)) : Prop :=
  ∃ lam mu, IsIntersectionForm F o e lam mu ∧
    ∃ (r : ℕ) (b : (Fin a.rank → OrientedGroupRing w) ≃ₗ[(OrientedGroupRing w)ᵐᵒᵖ]
        surgeryKernel w U φ (j + 1) × (Fin r ⊕ Fin r → OrientedGroupRing w)),
      (∀ x y, a.form.pairing x y = lam (b x).1 (b y).1 +
        (HermitianForm.hyperbolic w (j + 1) r).pairing (b x).2 (b y).2) ∧
      ∀ x, a.form.selfInt x = mu (b x).1 +
        (HermitianForm.hyperbolic w (j + 1) r).selfInt (b x).2

end Immersion

section FramingOrientation

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]

def IsNormalFrame (ξ : ProjectionBundle Y) (y : Y)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) : Prop :=
  Injective β ∧ ∀ v, ξ.proj y (β v) = β v

structure BundleOrientation (w : π →* ℤˣ) (U : UniversalCover π Y) (ξ : ProjectionBundle Y) where
  sign : U.space → ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) → ℤˣ
  frame_change : ∀ e β (g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ)),
    IsNormalFrame ξ (U.proj e) β → (sign e (β.comp g.toContinuousLinearMap) : ℤ) =
      sign e β * (SignType.sign (LinearMap.det g.toContinuousLinearMap.toLinearMap) : ℤ)
  isLocallyConstant : IsLocallyConstant
    fun p : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
      IsNormalFrame ξ (U.proj p.1) p.2} => sign p.1.1 p.1.2
  equivariant : ∀ (g : π) e β, IsNormalFrame ξ (U.proj e) β → sign (g • e) β = w g * sign e β

def framingAt {ξ : ProjectionBundle Y} {φ : C(M, Y)} {s : ℕ}
    (F : StableFraming J (ξ.pullback φ) s) (m : M)
    (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) :
    (E × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) →ₗ[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
  (show (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
    F.toFun m).toLinearMap ∘ₗ LinearMap.prodMap LinearMap.id
      (LinearMap.prodMap β.toLinearMap LinearMap.id)

def IsFramingOrientation {w : π →* ℤˣ} (U : UniversalCover π Y) {ξ : ProjectionBundle Y}
    {φ : C(M, Y)} {s : ℕ} (F : StableFraming J (ξ.pullback φ) s) (o : Orientation J w U φ) : Prop :=
  ∃ ε : BundleOrientation w U ξ, ∀ (x : Cover U φ) β, IsNormalFrame ξ (φ x.1.1) β →
    (o.sign x : ℤ) = ε.sign x.1.2 β * (SignType.sign (LinearMap.det (framingAt F x.1.1 β)) : ℤ)

end FramingOrientation

section NormalMaps

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]

structure DegreeOneNormalMap (w : π →* ℤˣ) (U : UniversalCover π Y) (A : Set Y)
    (ξ : ProjectionBundle Y) (j : ℕ) (z : Chains ℤ U.space (j + 1 + j + 1))
    extends NormalMap.{u} ξ (j + 1 + j + 1) where
  degreeOne : DegreeOneData (manifoldModel (j + 1 + j + 1)) w U A toNormalMap.map (j + 1 + j)
    (ContinuousLinearEquiv.refl ℝ _) z
  isFramingOrientation : IsFramingOrientation U toNormalMap.framing degreeOne.orientation

def DegreeOneNormalMap.HasObstruction {w : π →* ℤˣ} {U : UniversalCover π Y} {A : Set Y}
    {ξ : ProjectionBundle Y} {j : ℕ} {z : Chains ℤ U.space (j + 1 + j + 1)}
    (P : DegreeOneNormalMap.{u} w U A ξ j z) (a : SimpleHermitianForm w (j + 1)) : Prop :=
  Even.HasObstruction P.framing P.degreeOne.orientation
    (ContinuousLinearEquiv.refl ℝ (Fin (j + 1 + (j + 1)) → ℝ)) a

def DegreeOneNormalMap.HasSurgeryObstruction {w : π →* ℤˣ} {U : UniversalCover π Y} {A : Set Y}
    {ξ : ProjectionBundle Y} {j : ℕ} {z : Chains ℤ U.space (j + 1 + j + 1)}
    (P : DegreeOneNormalMap.{u} w U A ξ j z) (θ : EvenLGroup w (j + 1)) : Prop :=
  ∃ Q : DegreeOneNormalMap.{u} w U A ξ j z,
    NormalBordant P.toNormalMap Q.toNormalMap ∧ IsConnectedMap (j + 1) Q.map ∧
      ∃ a, Q.HasObstruction a ∧ EvenLGroup.mk a = θ

end NormalMaps

section Realisation

open Novikov.SmoothCobordism (closedModel cobordismModel RelativeCobordism)

variable {π : Type} [Group π]

def identityNormalMap {n : ℕ} (X : CompactManifold.{u} (manifoldModel n))
    (ν : ProjectionBundle X) (s : ℕ)
    (F : StableFraming (manifoldModel n) (ν.pullback (ContinuousMap.id X)) s) :
    NormalMap.{u} ν n where
  manifold := X
  map := ContinuousMap.id X
  stab := s
  framing := F

def cobordismCoordinates (j : ℕ) :
    (Fin (j + j + 1 + 1) → ℝ) ≃L[ℝ] (Fin (j + j + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_euclideanSpace_fin])

def middleCoordinates (j : ℕ) :
    (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] (Fin (j + j + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (show j + j + 1 + 1 = j + 1 + (j + 1) by
    omega))).toContinuousLinearEquiv.trans (cobordismCoordinates j)

structure Realisation (w : π →* ℤˣ) (j : ℕ) (X : CompactManifold.{u} (manifoldModel (j + j + 1)))
    (U : UniversalCover π X) (ν : ProjectionBundle X) (s : ℕ)
    (F : StableFraming (manifoldModel (j + j + 1)) (ν.pullback (ContinuousMap.id X)) s)
    (z : Chains ℤ (Cover U (ContinuousMap.id X)) (j + j + 1)) where
  upper : NormalMap.{u} ν (j + j + 1)
  upper_equiv : ∃ h : ContinuousMap.HomotopyEquiv upper.manifold X, ⇑h.toFun = upper.map
  corner : CompactManifold.{u} (closedModel (j + j))
  cobordism : RelativeCobordism X upper.manifold corner
  bordism : NormalBordism (identityNormalMap X ν s F) upper cobordism
  orientation : Orientation (cobordismModel (j + j + 1)) w U bordism.map
  chain : Chains ℤ (Cover U bordism.map) (j + j + 1 + 1)
  isOrientationChain : IsOrientationChain (cobordismModel (j + j + 1)) orientation
    (cobordismCoordinates j) chain
  lower : C(Cover U (ContinuousMap.id X), Cover U bordism.map)
  lower_base : ∀ x, (lower x).1.1 = cobordism.lower x.1.1
  lower_map : ∀ x, (lower x).1.2 = x.1.2
  boundary_chain : boundary ℤ (j + j + 1) chain + push ℤ lower (j + j + 1) z ∈
    supportedIn ℤ (Cover.base U bordism.map ⁻¹' (range cobordism.side ∪ range cobordism.upper))
      (j + j + 1) ⊔ twistRelations w (j + j + 1)

def Realisation.HasObstruction {w : π →* ℤˣ} {j : ℕ}
    {X : CompactManifold.{u} (manifoldModel (j + j + 1))} {U : UniversalCover π X}
    {ν : ProjectionBundle X} {s : ℕ}
    {F : StableFraming (manifoldModel (j + j + 1)) (ν.pullback (ContinuousMap.id X)) s}
    {z : Chains ℤ (Cover U (ContinuousMap.id X)) (j + j + 1)}
    (R : Realisation w j X U ν s F z) (a : SimpleHermitianForm w (j + 1)) : Prop :=
  Even.HasObstruction R.bordism.framing R.orientation (middleCoordinates j) a

end Realisation

end Novikov.WallSurgery.Even
