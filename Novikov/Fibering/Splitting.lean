module

public import Novikov.Fibering.Statements
public import Novikov.Fibering.NilGroup
public import Novikov.LefschetzDuality.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.Fibering

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))} {f : C(M, Circle)}

structure CircleCover (f : C(M, Circle)) where
  total : Type u
  [topology : TopologicalSpace total]
  group : Type u
  [isGroup : Group group]
  [action : MulAction group total]
  [continuousConstSMul : ContinuousConstSMul group total]
  [simplyConnected : SimplyConnectedSpace total]
  proj : C(total, M)
  isQuotientCoveringMap : IsQuotientCoveringMap proj group
  degree : group →* Multiplicative ℤ
  G : Subgroup group
  [normal : G.Normal]
  mem_G : ∀ γ, γ ∈ G ↔ degree γ = 1
  t : group
  tinv : group
  t_mul_tinv : t * tinv = 1
  degree_t : degree t = Multiplicative.ofAdd 1
  height : C(total, ℝ)
  exp_height : ∀ x, Circle.exp (height x) = f (proj x)
  height_smul : ∀ (γ : group) (x : total),
    height (γ • x) = height x + 2 * Real.pi * (Multiplicative.toAdd (degree γ) : ℤ)

attribute [instance] CircleCover.topology CircleCover.isGroup CircleCover.action
  CircleCover.continuousConstSMul CircleCover.simplyConnected CircleCover.normal

namespace CircleCover

variable (C : CircleCover f)

theorem tinv_eq : C.tinv = C.t⁻¹ := (inv_eq_of_mul_eq_one_right C.t_mul_tinv).symm

theorem degree_tinv : C.degree C.tinv = (Multiplicative.ofAdd 1)⁻¹ := by
  rw [tinv_eq, map_inv, degree_t]

theorem degree_eq_one (g : C.G) : C.degree g = 1 := (C.mem_G g).1 g.2

def conj (γ : C.group) : C.G ≃* C.G := MulAut.conjNormal γ

theorem coe_conj (γ : C.group) (g : C.G) : (C.conj γ g : C.group) = γ * g * γ⁻¹ :=
  MulAut.conjNormal_apply γ g

abbrev Ring := MonoidAlgebra ℤ C.G

def twist (γ : C.group) : C.Ring →+* C.Ring :=
  MonoidAlgebra.mapDomainRingHom ℤ (C.conj γ).toMonoidHom

structure Invariant (A : Set C.total) : Prop where
  mapsTo : ∀ g : C.G, MapsTo (translate C.group (g : C.group)) A A

def chainEnd (A : Set C.total) (γ : C.group) (h : MapsTo (translate C.group γ) A A) (i : ℕ) :
    Relative.Homology ℤ A i →ₗ[ℤ] Relative.Homology ℤ A i :=
  (Relative.inducedMap ℤ A A (translate C.group γ) h).homologyMap i

theorem relative_inducedMap_comp {X : Type*} [TopologicalSpace X] (A : Set X) (p q r : C(X, X))
    (hp : MapsTo p A A) (hq : MapsTo q A A) (hr : MapsTo r A A) (h : r = q.comp p) (i : ℕ) :
    (Relative.inducedMap ℤ A A r hr).homologyMap i =
      (Relative.inducedMap ℤ A A q hq).homologyMap i ∘ₗ
        (Relative.inducedMap ℤ A A p hp).homologyMap i := by
  subst h
  have : Relative.inducedMap ℤ A A (q.comp p) hr =
      (Relative.inducedMap ℤ A A q hq).comp (Relative.inducedMap ℤ A A p hp) := by
    apply ChainMap.ext
    funext n
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact congrArg (Submodule.Quotient.mk) (push_comp ℤ p q n x).symm
  rw [this, ChainMap.homologyMap_comp]

theorem relative_inducedMap_id {X : Type*} [TopologicalSpace X] (A : Set X) (p : C(X, X))
    (hp : MapsTo p A A) (h : p = ContinuousMap.id X) (i : ℕ) :
    (Relative.inducedMap ℤ A A p hp).homologyMap i = LinearMap.id := by
  subst h
  have : Relative.inducedMap ℤ A A (ContinuousMap.id X) hp =
      ChainMap.id (Relative.complex ℤ A) := by
    apply ChainMap.ext
    funext n
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    have : push ℤ (ContinuousMap.id X) n = LinearMap.id := by
      apply hom_ext
      simp
    exact congrArg (Submodule.Quotient.mk) (LinearMap.congr_fun this x)
  rw [this, ChainMap.homologyMap_id]

def representation (A : Set C.total) (hA : C.Invariant A) (i : ℕ) :
    C.G →* Module.End ℤ (Relative.Homology ℤ A i) where
  toFun g := C.chainEnd A g (hA.mapsTo g) i
  map_one' := relative_inducedMap_id A _ _ (ContinuousMap.ext fun x => one_smul C.group x) i
  map_mul' g h :=
    relative_inducedMap_comp A _ _ _ (hA.mapsTo h) (hA.mapsTo g) (hA.mapsTo (g * h))
      (ContinuousMap.ext fun x => mul_smul (g : C.group) (h : C.group) x) i

def H (A : Set C.total) (_ : C.Invariant A) (i : ℕ) : Type u := Relative.Homology ℤ A i

instance (A : Set C.total) (hA : C.Invariant A) (i : ℕ) : AddCommGroup (C.H A hA i) :=
  inferInstanceAs (AddCommGroup (Relative.Homology ℤ A i))

def algebraAction (A : Set C.total) (hA : C.Invariant A) (i : ℕ) :
    C.Ring →ₐ[ℤ] Module.End ℤ (Relative.Homology ℤ A i) :=
  MonoidAlgebra.lift ℤ (Module.End ℤ (Relative.Homology ℤ A i)) C.G (C.representation A hA i)

instance (A : Set C.total) (hA : C.Invariant A) (i : ℕ) : Module C.Ring (C.H A hA i) :=
  show Module C.Ring (Relative.Homology ℤ A i) from
    Module.compHom _ (C.algebraAction A hA i).toRingHom

theorem chainEnd_comp_algebraAction (A : Set C.total) (hA : C.Invariant A) (γ : C.group)
    (h : MapsTo (translate C.group γ) A A) (i : ℕ) (a : C.Ring) :
    C.chainEnd A γ h i ∘ₗ C.algebraAction A hA i a =
      C.algebraAction A hA i (C.twist γ a) ∘ₗ C.chainEnd A γ h i := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero (C.twist γ), map_zero, LinearMap.comp_zero,
      LinearMap.zero_comp]
  | add a b ha hb =>
    rw [map_add, map_add (C.twist γ), map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | single g n =>
    have hcomm : C.chainEnd A γ h i ∘ₗ C.chainEnd A g (hA.mapsTo g) i =
        C.chainEnd A (C.conj γ g : C.group) (hA.mapsTo _) i ∘ₗ C.chainEnd A γ h i := by
      have hγg : MapsTo (translate C.group (γ * g)) A A := fun x hx => by
        have := h (hA.mapsTo g hx)
        change (γ * (g : C.group)) • x ∈ A
        rw [mul_smul]
        exact this
      have h1 := relative_inducedMap_comp A _ _ _ (hA.mapsTo g) h hγg
        (ContinuousMap.ext fun x => mul_smul γ (g : C.group) x) i
      have h2 := relative_inducedMap_comp A _ _ _ h (hA.mapsTo (C.conj γ g)) hγg
        (ContinuousMap.ext fun x => by
          change (γ * (g : C.group)) • x = (C.conj γ g : C.group) • γ • x
          rw [← mul_smul, C.coe_conj, inv_mul_cancel_right]) i
      exact h1.symm.trans h2
    have htw : C.twist γ (MonoidAlgebra.single g n) = MonoidAlgebra.single (C.conj γ g) n := by
      change MonoidAlgebra.mapDomain (C.conj γ).toMonoidHom (MonoidAlgebra.single g n) = _
      rw [MonoidAlgebra.mapDomain_single]
      rfl
    have hsingle (g : C.G) : C.algebraAction A hA i (MonoidAlgebra.single g n) =
        n • C.chainEnd A g (hA.mapsTo g) i := by
      rw [algebraAction, MonoidAlgebra.lift_single]
      rfl
    rw [htw, hsingle, hsingle]
    refine LinearMap.ext fun x => ?_
    change C.chainEnd A γ h i (n • C.chainEnd A g (hA.mapsTo g) i x) =
      n • C.chainEnd A (C.conj γ g : C.group) (hA.mapsTo _) i (C.chainEnd A γ h i x)
    rw [map_zsmul]
    exact congrArg (n • ·) (LinearMap.congr_fun hcomm x)

def shift (A : Set C.total) (hA : C.Invariant A) (γ : C.group)
    (h : MapsTo (translate C.group γ) A A) (i : ℕ) :
    C.H A hA i →ₛₗ[C.twist γ] C.H A hA i where
  toFun := C.chainEnd A γ h i
  map_add' x y := map_add (C.chainEnd A γ h i) x y
  map_smul' a x := LinearMap.congr_fun (C.chainEnd_comp_algebraAction A hA γ h i a) x

end CircleCover

def circleInv : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩

theorem circleInv_comp_circleInv {X : Type*} [TopologicalSpace X] (g : C(X, Circle)) :
    circleInv.comp (circleInv.comp g) = g :=
  ContinuousMap.ext fun x => inv_inv (g x)

@[reducible]
def CircleCover.rev (C : CircleCover f) : CircleCover (circleInv.comp f) where
  total := C.total
  group := C.group
  proj := C.proj
  isQuotientCoveringMap := C.isQuotientCoveringMap
  degree := invMonoidHom.comp C.degree
  G := C.G
  mem_G γ := (C.mem_G γ).trans inv_eq_one.symm
  t := C.tinv
  tinv := C.t
  t_mul_tinv := mul_eq_one_comm.1 C.t_mul_tinv
  degree_t := by
    change (C.degree C.tinv)⁻¹ = _
    rw [C.degree_tinv, inv_inv]
  height := -C.height
  exp_height x := by
    change Circle.exp (-C.height x) = (f (C.proj x))⁻¹
    rw [Circle.exp_neg, C.exp_height]
  height_smul γ x := by
    change -C.height (γ • x) = -C.height x +
      2 * Real.pi * (Multiplicative.toAdd (C.degree γ)⁻¹ : ℤ)
    rw [C.height_smul, toAdd_inv, Int.cast_neg]
    ring

theorem surjective_mfderiv_circleInv (z : Circle) :
    Surjective (mfderiv (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) z) := by
  have hd (w : Circle) : MDifferentiableAt (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) w :=
    (contMDiff_inv (𝓡 1) ∞ (G := Circle)).mdifferentiableAt (by simp)
  have h := mfderiv_comp z⁻¹ (hd (z⁻¹)⁻¹) (hd z⁻¹)
  have hid : (fun w : Circle => w⁻¹) ∘ (fun w : Circle => w⁻¹) = id :=
    funext fun w => inv_inv w
  rw [hid, mfderiv_id, inv_inv] at h
  intro v
  exact ⟨mfderiv (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) z⁻¹ v,
    (DFunLike.congr_fun h v).symm⟩

theorem surjective_mfderiv_circleInv_comp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] (g : N → Circle) (x : N) (hg : MDifferentiableAt I (𝓡 1) g x)
    (h : Surjective (mfderiv I (𝓡 1) g x)) :
    Surjective (mfderiv I (𝓡 1) (fun y => (g y)⁻¹) x) := by
  have hd : MDifferentiableAt (𝓡 1) (𝓡 1) (fun w : Circle => w⁻¹) (g x) :=
    (contMDiff_inv (𝓡 1) ∞ (G := Circle)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp x hd hg
  change Surjective (mfderiv I (𝓡 1) ((fun w : Circle => w⁻¹) ∘ g) x)
  rw [hc]
  exact (surjective_mfderiv_circleInv (g x)).comp h

structure Splitting {B : CompactManifold.{u} (closedModel k)} (β : BoundaryParametrization B M)
    (C : CircleCover f) where
  map : C(M, Circle)
  smooth : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ map
  regular : ∀ x, map x = 1 → Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) map x)
  regular_boundary : ∀ b, map (β b) = 1 →
    Surjective (mfderiv (closedModel k) (𝓡 1) (map ∘ β) b)
  homotopicRel : f.HomotopicRel map ((manifoldModel (k + 1)).boundary M)
  height : C(C.total, ℝ)
  exp_height : ∀ x, Circle.exp (height x) = map (C.proj x)
  height_smul : ∀ (γ : C.group) (x : C.total),
    height (γ • x) = height x + 2 * Real.pi * (Multiplicative.toAdd (C.degree γ) : ℤ)

namespace Splitting

open scoped IsMulCommutative

variable {B : CompactManifold.{u} (closedModel k)} {β : BoundaryParametrization B M}
  {C : CircleCover f} (S : Splitting β C)

def below : Set C.total := {x | S.height x ≤ 0}

def above : Set C.total := {x | 0 ≤ S.height x}

def fibre : Set C.total := {x | S.height x = 0}

theorem height_smul_ker (g : C.G) (x : C.total) : S.height ((g : C.group) • x) = S.height x := by
  rw [S.height_smul, C.degree_eq_one]
  simp

theorem invariant_below : C.Invariant S.below :=
  ⟨fun g x hx => by
    change S.height ((g : C.group) • x) ≤ 0
    rw [S.height_smul_ker]
    exact hx⟩

theorem invariant_above : C.Invariant S.above :=
  ⟨fun g x hx => by
    change 0 ≤ S.height ((g : C.group) • x)
    rw [S.height_smul_ker]
    exact hx⟩

theorem mapsTo_below : MapsTo (translate C.group C.tinv) S.below S.below := fun x hx => by
  change S.height (C.tinv • x) ≤ 0
  rw [S.height_smul, C.degree_tinv]
  have : S.height x ≤ 0 := hx
  have := Real.pi_pos
  simp
  linarith

theorem mapsTo_above : MapsTo (translate C.group C.t) S.above S.above := fun x hx => by
  change 0 ≤ S.height (C.t • x)
  rw [S.height_smul, C.degree_t]
  have : 0 ≤ S.height x := hx
  have := Real.pi_pos
  simp
  linarith

abbrev HBelow (i : ℕ) : Type u := C.H S.below S.invariant_below i

abbrev HAbove (i : ℕ) : Type u := C.H S.above S.invariant_above i

def phi (i : ℕ) : S.HBelow i →ₛₗ[C.twist C.tinv] S.HBelow i :=
  C.shift S.below S.invariant_below C.tinv S.mapsTo_below i

def psi (i : ℕ) : S.HAbove i →ₛₗ[C.twist C.t] S.HAbove i :=
  C.shift S.above S.invariant_above C.t S.mapsTo_above i

structure IsConnected (s : ℕ) : Prop where
  simplyConnected : SimplyConnectedSpace S.fibre
  vanishing : ∀ i ≤ s, Subsingleton (S.HBelow i)

structure IsBiConnected (s : ℕ) : Prop extends S.IsConnected s where
  vanishing_above : ∀ i ≤ k - s, Subsingleton (S.HAbove i)

structure IsPseudoFibre : Prop where
  simplyConnected : SimplyConnectedSpace S.fibre
  vanishing : ∀ i, Subsingleton (S.HBelow i)

def Represents [IsMulCommutative C.G] (s : ℕ) (X : NilObject (R := C.Ring) (C.twist C.tinv)) :
    Prop :=
  ∃ e : S.HBelow (s + 1) ≃ₗ[C.Ring] X.carrier, ∀ x, e (S.phi (s + 1) x) = X.endo (e x)

theorem mdifferentiableAt_boundary (b : B) :
    MDifferentiableAt (closedModel k) (𝓡 1) (S.map ∘ β) b :=
  (S.smooth.comp β.isSmoothEmbedding.contMDiff).mdifferentiableAt (by simp)

def rev : Splitting β C.rev where
  map := circleInv.comp S.map
  smooth := (contMDiff_inv (𝓡 1) ∞ (G := Circle)).comp S.smooth
  regular x hx := surjective_mfderiv_circleInv_comp S.map x
    (S.smooth.mdifferentiableAt (by simp)) (S.regular x (inv_eq_one.1 hx))
  regular_boundary b hb := surjective_mfderiv_circleInv_comp (S.map ∘ β) b
    (S.mdifferentiableAt_boundary b) (S.regular_boundary b (inv_eq_one.1 hb))
  homotopicRel := S.homotopicRel.map fun H => H.compContinuousMap circleInv
  height := -S.height
  exp_height x := by
    change Circle.exp (-S.height x) = (S.map (C.proj x))⁻¹
    have h : Circle.exp (S.height x) = S.map (C.proj x) := S.exp_height x
    rw [Circle.exp_neg, h]
  height_smul γ x := by
    have h : S.height (γ • x) = S.height x +
        2 * Real.pi * (Multiplicative.toAdd (C.degree γ) : ℤ) := S.height_smul γ x
    change -S.height (γ • x) = -S.height x +
      2 * Real.pi * (Multiplicative.toAdd (C.degree γ)⁻¹ : ℤ)
    rw [h, toAdd_inv, Int.cast_neg]
    ring

def unrev (S' : Splitting β C.rev) : Splitting β C where
  map := circleInv.comp S'.map
  smooth := (contMDiff_inv (𝓡 1) ∞ (G := Circle)).comp S'.smooth
  regular x hx := surjective_mfderiv_circleInv_comp S'.map x
    (S'.smooth.mdifferentiableAt (by simp)) (S'.regular x (inv_eq_one.1 hx))
  regular_boundary b hb := surjective_mfderiv_circleInv_comp (S'.map ∘ β) b
    (S'.mdifferentiableAt_boundary b) (S'.regular_boundary b (inv_eq_one.1 hb))
  homotopicRel := by
    have h := S'.homotopicRel.map fun H => H.compContinuousMap circleInv
    rwa [circleInv_comp_circleInv] at h
  height := -S'.height
  exp_height x := by
    change Circle.exp (-S'.height x) = (S'.map (C.proj x))⁻¹
    have h : Circle.exp (S'.height x) = S'.map (C.proj x) := S'.exp_height x
    rw [Circle.exp_neg, h]
  height_smul γ x := by
    have h : S'.height (γ • x) = S'.height x +
        2 * Real.pi * (Multiplicative.toAdd (C.degree γ)⁻¹ : ℤ) := S'.height_smul γ x
    change -S'.height (γ • x) = -S'.height x +
      2 * Real.pi * (Multiplicative.toAdd (C.degree γ) : ℤ)
    rw [h, toAdd_inv, Int.cast_neg]
    ring

theorem rev_below : (S.rev.below : Set C.total) = S.above :=
  Set.ext fun x => show -(S.height x) ≤ 0 ↔ 0 ≤ S.height x from neg_nonpos

theorem rev_above : (S.rev.above : Set C.total) = S.below :=
  Set.ext fun x => show 0 ≤ -(S.height x) ↔ S.height x ≤ 0 from neg_nonneg

theorem rev_fibre : (S.rev.fibre : Set C.total) = S.fibre :=
  Set.ext fun x => show -(S.height x) = 0 ↔ S.height x = 0 from neg_eq_zero

theorem unrev_below (S' : Splitting β C.rev) : (unrev S').below = (S'.above : Set C.total) :=
  Set.ext fun x => show -(S'.height x) ≤ 0 ↔ 0 ≤ S'.height x from neg_nonpos

theorem unrev_above (S' : Splitting β C.rev) : (unrev S').above = (S'.below : Set C.total) :=
  Set.ext fun x => show 0 ≤ -(S'.height x) ↔ S'.height x ≤ 0 from neg_nonneg

theorem unrev_fibre (S' : Splitting β C.rev) : (unrev S').fibre = (S'.fibre : Set C.total) :=
  Set.ext fun x => show -(S'.height x) = 0 ↔ S'.height x = 0 from neg_eq_zero

end Splitting

namespace CircleCover

variable (C : CircleCover f)

def congr {A A' : Set C.total} (h : A = A') (hA : C.Invariant A) (hA' : C.Invariant A') (i : ℕ) :
    C.H A hA i ≃ₗ[C.Ring] C.H A' hA' i := by
  subst h
  exact LinearEquiv.refl _ _

theorem congr_shift {A A' : Set C.total} (h : A = A') (hA : C.Invariant A)
    (hA' : C.Invariant A') (i : ℕ) (γ : C.group) (m : MapsTo (translate C.group γ) A A)
    (m' : MapsTo (translate C.group γ) A' A') (x : C.H A hA i) :
    C.congr h hA hA' i (C.shift A hA γ m i x) = C.shift A' hA' γ m' i (C.congr h hA hA' i x) := by
  subst h
  rfl

end CircleCover

end Novikov.Fibering
