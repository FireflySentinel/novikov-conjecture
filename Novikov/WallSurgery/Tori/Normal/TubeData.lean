module

public import Novikov.WallSurgery.Tori.Normal.TubeBasic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

structure TubeData {k n : ℕ} (y : StructureRep k n) (K : ℕ) where
  disc : y.manifold → EuclideanSpace ℝ (Fin k)
  circ : y.manifold → Fin n → ℂ
  fib : y.manifold → Fibre K
  smooth : ContMDiff (manifoldModel (k + n)) 𝓘(ℝ, TubeAmb k n K) ∞
    fun x => ((disc x, circ x), fib x)
  norm_circ : ∀ x i, ‖circ x i‖ = 1
  near : ∀ x, 5 / 8 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ →
    disc x = (y.map x).1 ∧ (∀ i, circ x i = AddCircle.toCircle ((y.map x).2 i)) ∧ fib x = 0
  far : ∀ x, ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ < 5 / 8 → ‖disc x‖ < 5 / 8
  inj : Injective fun x => ((disc x, circ x), fib x)
  imm : ∀ x, Injective ((angleD k K (circ x)).comp
    (mfderiv (manifoldModel (k + n)) 𝓘(ℝ, TubeAmb k n K)
      (fun x => ((disc x, circ x), fib x)) x))
  map : C(y.manifold, Target k n)
  map_eq : ∀ x, map x = (discPoint (disc x), fun i => circleAngle (circ x i) (norm_circ x i))
  homotopic : map.HomotopicRel y.map
    {x | 5 / 8 ≤ ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖}

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K)

def amb (x : y.manifold) : TubeAmb k n K := ((d.disc x, d.circ x), d.fib x)

def deriv (x : y.manifold) : (Fin (k + n) → ℝ) →L[ℝ] TubeLift k n K :=
  (angleD k K (d.circ x)).comp
    (mfderiv (manifoldModel (k + n)) 𝓘(ℝ, TubeAmb k n K) d.amb x)

def push (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (q : y.manifold × Fibre K) :
    (EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K :=
  ((d.disc q.1 + (τ q.1 q.2).1.1,
      (fun i => circleAngle (d.circ q.1 i) (d.norm_circ q.1 i)) + torusMk (τ q.1 q.2).1.2),
    d.fib q.1 + (τ q.1 q.2).2)

def localLift (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (x₀ : y.manifold)
    (θ₀ : Fin n → ℝ) (q : y.manifold × Fibre K) : TubeLift k n K :=
  liftFn k K (d.circ x₀) θ₀ (d.amb q.1) + τ q.1 q.2

def localDomain (x₀ : y.manifold) : Set y.manifold := d.amb ⁻¹' liftDomain k K (d.circ x₀)

theorem isOpen_localDomain (x₀ : y.manifold) : IsOpen (d.localDomain x₀) :=
  (isOpen_liftDomain k K _).preimage d.smooth.continuous

theorem mem_localDomain (x₀ : y.manifold) : x₀ ∈ d.localDomain x₀ :=
  mem_liftDomain_self k K (d.norm_circ x₀) rfl

theorem exists_angle (x₀ : y.manifold) : ∃ θ₀ : Fin n → ℝ,
    ∀ i, (θ₀ i : AddCircle (1 : ℝ)) = circleAngle (d.circ x₀ i) (d.norm_circ x₀ i) := by
  have h : ∀ i, ∃ t : ℝ, (t : AddCircle (1 : ℝ)) =
      circleAngle (d.circ x₀ i) (d.norm_circ x₀ i) := fun i => QuotientAddGroup.mk_surjective _
  choose θ₀ h using h
  exact ⟨θ₀, h⟩

theorem tubeProj_localLift (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (x₀ : y.manifold)
    {θ₀ : Fin n → ℝ}
    (hθ : ∀ i, (θ₀ i : AddCircle (1 : ℝ)) = circleAngle (d.circ x₀ i) (d.norm_circ x₀ i))
    (q : y.manifold × Fibre K) : tubeProj k n K (d.localLift τ x₀ θ₀ q) = d.push τ q := by
  refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) rfl
  change ((θ₀ i + Complex.arg (conj (d.circ x₀ i) * d.circ q.1 i) / (2 * π) +
    (τ q.1 q.2).1.2 i : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.coe_add, ← circleAngle_eq_coe (d.norm_circ x₀ i) (d.norm_circ q.1 i) (hθ i)]
  rfl

theorem contMDiffOn_liftFn_amb (x₀ : y.manifold) (θ₀ : Fin n → ℝ) :
    ContMDiffOn (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K) ∞
      (fun x => liftFn k K (d.circ x₀) θ₀ (d.amb x)) (d.localDomain x₀) :=
  (contDiffOn_liftFn k K _ θ₀).contMDiffOn.comp d.smooth.contMDiffOn Subset.rfl

theorem mfderiv_liftFn_amb (x₀ : y.manifold) (θ₀ : Fin n → ℝ) {x : y.manifold}
    (hx : x ∈ d.localDomain x₀) :
    mfderiv (manifoldModel (k + n)) 𝓘(ℝ, TubeLift k n K)
      (fun x => liftFn k K (d.circ x₀) θ₀ (d.amb x)) x = d.deriv x := by
  have hf : ContDiffAt ℝ ∞ (liftFn k K (d.circ x₀) θ₀) (d.amb x) :=
    (contDiffOn_liftFn k K _ θ₀).contDiffAt ((isOpen_liftDomain k K _).mem_nhds hx)
  have h := mfderiv_comp x (hf.differentiableAt (by simp)).mdifferentiableAt
    (d.smooth.mdifferentiableAt (x := x) (by simp))
  refine h.trans ?_
  rw [mfderiv_eq_fderiv, fderiv_liftFn k K θ₀ (d.norm_circ x₀) hx (d.norm_circ x)]
  rfl

end TubeData

end Novikov.WallSurgery.Tori
