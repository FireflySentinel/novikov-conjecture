module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

section Critical

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

def IsCriticalPoint (f : M → ℝ) (x : M) : Prop :=
  mfderiv I 𝓘(ℝ) f x = 0

def IsNondegenerateCriticalPoint (f : M → ℝ) (x : M) : Prop :=
  IsCriticalPoint I f x ∧
    Injective (fderiv ℝ (fderiv ℝ (writtenInExtChartAt I 𝓘(ℝ) x f)) (extChartAt I x x))

end Critical

def IsTransverseMaps {E₁ H₁ E₂ H₂ E₃ H₃ M₁ M₂ N : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (J : ModelWithCorners ℝ E₃ H₃) [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [TopologicalSpace N] [ChartedSpace H₃ N]
    (a : M₁ → N) (b : M₂ → N) : Prop :=
  ∀ x y, a x = b y →
    LinearMap.range (show E₁ →L[ℝ] E₃ from mfderiv I₁ J a x).toLinearMap ⊔
      LinearMap.range (show E₂ →L[ℝ] E₃ from mfderiv I₂ J b y).toLinearMap = ⊤

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)}

structure MorseFunction (c : RelativeCobordism V V' B) where
  toFun : c.total → ℝ
  contMDiff : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ toFun
  mem_Icc : ∀ x, toFun x ∈ Icc (0 : ℝ) 1
  eq_zero_iff : ∀ x, toFun x = 0 ↔ x ∈ range c.lower
  eq_one_iff : ∀ x, toFun x = 1 ↔ x ∈ range c.upper
  apply_side : ∀ b t, toFun (c.side (b, t)) = t
  isInteriorPoint_of_isCriticalPoint : ∀ x,
    IsCriticalPoint (cobordismModel (k + 1)) toFun x →
      (cobordismModel (k + 1)).IsInteriorPoint x
  isNondegenerate : ∀ x, IsCriticalPoint (cobordismModel (k + 1)) toFun x →
    IsNondegenerateCriticalPoint (cobordismModel (k + 1)) toFun x

instance {c : RelativeCobordism V V' B} : CoeFun c.MorseFunction (fun _ => c.total → ℝ) :=
  ⟨MorseFunction.toFun⟩

namespace MorseFunction

variable {c : RelativeCobordism V V' B}

def criticalPoints (f : c.MorseFunction) : Set c.total :=
  {x | IsCriticalPoint (cobordismModel (k + 1)) f x}

structure CriticalChart (f : c.MorseFunction)
    (ξ : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x) (p : c.total) where
  index : ℕ
  index_le : index ≤ k + 2
  domain : Opens (EuclideanSpace ℝ (Fin index) × EuclideanSpace ℝ (Fin (k + 2 - index)))
  zero_mem : (0 : EuclideanSpace ℝ (Fin index) × EuclideanSpace ℝ (Fin (k + 2 - index))) ∈
    domain
  toFun : domain → c.total
  isSmoothOpenEmbedding : IsSmoothOpenEmbedding
    𝓘(ℝ, EuclideanSpace ℝ (Fin index) × EuclideanSpace ℝ (Fin (k + 2 - index)))
    (cobordismModel (k + 1)) toFun
  apply_zero : toFun ⟨0, zero_mem⟩ = p
  value : ∀ z : domain, f (toFun z) = f p - ‖z.1.1‖ ^ 2 + ‖z.1.2‖ ^ 2
  field : ∀ z : domain,
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin index) × EuclideanSpace ℝ (Fin (k + 2 - index)))
      (cobordismModel (k + 1)) toFun z
      (show TangentSpace
          𝓘(ℝ, EuclideanSpace ℝ (Fin index) × EuclideanSpace ℝ (Fin (k + 2 - index))) z from
        ((-z.1.1, z.1.2) :
          EuclideanSpace ℝ (Fin index) × EuclideanSpace ℝ (Fin (k + 2 - index)))) =
      ξ (toFun z)

structure GradientLikeField (f : c.MorseFunction) where
  toFun : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x
  contMDiff : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
    fun x => (⟨x, toFun x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)
  pos : ∀ x, x ∉ f.criticalPoints →
    (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (toFun x)
  criticalChart : ∀ p ∈ f.criticalPoints, Nonempty (f.CriticalChart toFun p)
  side : ∀ b (t : unitInterval), ∃ v : TangentSpace (𝓡∂ 1) t,
    (show ℝ from mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t v) = 1 ∧
      toFun (c.side (b, t)) =
        mfderiv ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) c.side (b, t)
          (show TangentSpace ((closedModel k).prod (𝓡∂ 1)) (b, t) from
            ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))

namespace GradientLikeField

variable {f : c.MorseFunction}

def index (ξ : f.GradientLikeField) (p : c.total) (hp : p ∈ f.criticalPoints) : ℕ :=
  (Classical.choice (ξ.criticalChart p hp)).index

def leftHandSet (ξ : f.GradientLikeField) (p : c.total) : Set c.total :=
  {x | ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurveOn γ ξ.toFun (Ici 0) ∧
    Tendsto γ atTop (𝓝 p)}

def rightHandSet (ξ : f.GradientLikeField) (p : c.total) : Set c.total :=
  {x | ∃ γ : ℝ → c.total, γ 0 = x ∧ IsMIntegralCurveOn γ ξ.toFun (Iic 0) ∧
    Tendsto γ atBot (𝓝 p)}

end GradientLikeField

structure Level (f : c.MorseFunction) (a : ℝ) where
  manifold : CompactManifold.{u} (manifoldModel (k + 1))
  incl : manifold → c.total
  isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ incl
  range_eq : range incl = f ⁻¹' {a}

end MorseFunction

end RelativeCobordism

end Novikov.SmoothCobordism
