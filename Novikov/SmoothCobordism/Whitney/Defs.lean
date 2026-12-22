module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

variable {EV EM EN : Type*}
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HV : Type*} [TopologicalSpace HV] {J : ModelWithCorners ℝ EV HV}

section Definitions

variable {V M N : Type*} [TopologicalSpace V] [ChartedSpace HV V] [IsManifold J ∞ V]
  [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
  [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]

variable (EM EN J) in
def crossingDerivative (i : M → V) (j : N → V) (x : M) (y : N) : EM × EN →L[ℝ] EV :=
  ContinuousLinearMap.coprod (mfderiv 𝓘(ℝ, EM) J i x : EM →L[ℝ] EV)
    (mfderiv 𝓘(ℝ, EN) J j y : EN →L[ℝ] EV)

variable (EM EN J) in
def IsTransverse (i : M → V) (j : N → V) : Prop :=
  ∀ x y, i x = j y → Surjective (crossingDerivative EM EN J i j x y)

variable (EM M) in
structure ManifoldOrientation where
  sign : M → ℤˣ
  compatible : ∀ x : M, ∀ᶠ y in 𝓝 x,
    (sign y : ℤ) = sign x *
      (SignType.sign (show EM →L[ℝ] EM from
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (chartAt EM x) y).det : ℤ)

variable (EN J) in
structure NormalOrientation (j : N → V) where
  sign : N → ℤˣ
  compatible : ∀ x : N, ∀ᶠ y in 𝓝 x,
    (sign y : ℤ) = sign x *
      (SignType.sign (show EV →L[ℝ] EV from
        mfderiv J J (chartAt HV (j x)) (j y)).det : ℤ) *
      (SignType.sign (show EN →L[ℝ] EN from
        mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) (chartAt EN x) y).det : ℤ)

def intersectionSign (e : (EM × EN) ≃L[ℝ] EV) {j : N → V} (oM : ManifoldOrientation EM M)
    (oN : NormalOrientation EN J j) (i : M → V) (x : M) (y : N) : ℤ :=
  oM.sign x * oN.sign y *
    (SignType.sign (LinearMap.det
      ((crossingDerivative EM EN J i j x y : EM × EN →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] EM × EN))) : ℤ)

variable (EM) in
structure IsEmbeddedArc (γ : ℝ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ γ
  injOn : InjOn γ (Icc 0 1)
  mfderiv_ne : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) γ t ≠ 0

variable (EM J) in
structure IsGenericImmersion (f : M → V) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, EM) J ∞ f
  injective_mfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, EM) J f x)
  transverse : ∀ x y, x ≠ y → f x = f y → Surjective (crossingDerivative EM EM J f f x y)
  isInteriorPoint : ∀ x, J.IsInteriorPoint (f x)
  eq_or_eq_of_apply_eq : ∀ x y z, f x = f y → f y = f z → x = y ∨ y = z ∨ x = z

def doublePoints (f : M → V) : Set (M × M) := {p | p.1 ≠ p.2 ∧ f p.1 = f p.2}

end Definitions

def arcPath {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (hγ : Continuous γ) :
    Path (γ 0) (γ 1) where
  toFun t := γ t
  continuous_toFun := hγ.comp continuous_subtype_val
  source' := rfl
  target' := rfl

def arcLoop {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {i : X → Z} {j : Y → Z} (hi : Continuous i) (hj : Continuous j) {γ : ℝ → X} {γ' : ℝ → Y}
    (hγ : Continuous γ) (hγ' : Continuous γ') (h01 : i (γ 0) = j (γ' 1))
    (h10 : i (γ 1) = j (γ' 0)) : Path (i (γ 0)) (i (γ 0)) :=
  ((arcPath γ hγ).map hi).trans (((arcPath γ' hγ').map hj).cast h10 h01)

def complementInclusion {X : Type*} [TopologicalSpace X] (A : Set X) : C(↥Aᶜ, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def crossingElement {V M N : Type*} [TopologicalSpace V] [TopologicalSpace M] [TopologicalSpace N]
    [PathConnectedSpace M] [PathConnectedSpace N] {i : M → V} {j : N → V} (hi : Continuous i)
    (hj : Continuous j) {v₀ : V} {m₀ : M} {n₀ : N} (δ : Path v₀ (i m₀)) (δ' : Path (j n₀) v₀)
    (x : M) (y : N) (h : i x = j y) : FundamentalGroup V v₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (δ.trans (((PathConnectedSpace.somePath m₀ x).map hi).trans
      ((((PathConnectedSpace.somePath y n₀).map hj).cast h rfl).trans δ'))))

instance pathConnectedSpace_handleSphere (q : ℕ) : PathConnectedSpace (HandleSphere (q + 2)) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.lt_add_left q one_lt_two)
      0 zero_le_one)

end Novikov.SmoothCobordism.Whitney
