module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Slide.NormalOrientation

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace Slide

open Whitney

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

abbrev Marking.LevelInterior {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) : Type u :=
  ManifoldInterior (manifoldModel (k + 1)) m.level.manifold

def Marking.interiorInclusion {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) : C(m.LevelInterior, c.total) :=
  ⟨m.level.incl ∘ ManifoldInterior.val,
    m.continuous_incl.comp ManifoldInterior.continuous_val⟩

def Marking.sphereInterior {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (a : Fin α) (y : HandleSphere (q + 3)) : m.LevelInterior :=
  ManifoldInterior.mk (m.sphere a y) (m.sphere_interior a (mem_range_self y))

def Marking.beltInterior {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (b : Fin β) (y : HandleSphere (s + 4)) : m.LevelInterior :=
  ManifoldInterior.mk (m.belt b y) (m.belt_interior b (mem_range_self y))

theorem mfderiv_chartAt_manifoldInterior {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (x w : ManifoldInterior I M)
    (hw : w.val ∈ (chartAt H x.val).source) :
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) w) =
      (show E →L[ℝ] E from mfderiv I I (chartAt H x.val) w.val) := by
  have h₁ : MDifferentiableAt I I (chartAt H x.val) w.val :=
    mdifferentiableAt_chartAt_of_mem I hw
  have h₂ := (I.hasMFDerivAt (x := chartAt H x.val w.val)).comp w.val h₁.hasMFDerivAt
  have h₃ := h₂.comp w (ManifoldInterior.contMDiff_val.mdifferentiableAt
    (x := w) (by simp)).hasMFDerivAt
  have e : (chartAt E x : ManifoldInterior I M → E) =
      (I ∘ chartAt H x.val) ∘ ManifoldInterior.val := rfl
  rw [e]
  refine h₃.mfderiv.trans (ContinuousLinearMap.ext fun v => ?_)
  exact congrArg (fun u => (show E →L[ℝ] E from mfderiv I I (chartAt H x.val) w.val) u)
    (DFunLike.congr_fun (ManifoldInterior.mfderiv_val w) v)

def Marking.normalInterior {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (b : Fin β) :
    NormalOrientation (EuclideanSpace ℝ (Fin (s + 3))) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (m.beltInterior b) where
  sign := (m.normal b).sign
  compatible y := by
    have hcont : Continuous (m.belt b) := (m.isSmoothEmbedding_belt b).isEmbedding.continuous
    have h : ∀ᶠ z in 𝓝 y, m.belt b z ∈
        (chartAt (ManifoldHalfSpace (k + 1)) (m.belt b y)).source :=
      hcont.continuousAt.preimage_mem_nhds
        ((chartAt (ManifoldHalfSpace (k + 1)) (m.belt b y)).open_source.mem_nhds
          (mem_chart_source _ _))
    filter_upwards [(m.normal b).compatible y, h] with z hz hsource
    have e := mfderiv_chartAt_manifoldInterior (I := manifoldModel (k + 1))
      (m.beltInterior b y) (m.beltInterior b z) hsource
    exact hz.trans (by rw [e]; rfl)

theorem Marking.crossingDerivative_interior {α β : ℕ} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x)
    (S : HandleSphere (q + 3) → m.LevelInterior) (b : Fin β) (y : HandleSphere (q + 3))
    (z : HandleSphere (s + 4)) :
    crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, Fin (k + 1) → ℝ) S (m.beltInterior b) y z =
      crossingDerivative (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        (manifoldModel (k + 1)) (ManifoldInterior.val ∘ S) (m.belt b) y z := by
  unfold crossingDerivative
  exact congrArg₂ ContinuousLinearMap.coprod
    (ManifoldInterior.mfderiv_eq_val (I := manifoldModel (k + 1)) S y)
    (ManifoldInterior.mfderiv_eq_val (I := manifoldModel (k + 1)) (m.beltInterior b) z)

theorem Marking.isTransverse_interior_iff {α β : ℕ} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x)
    (S : HandleSphere (q + 3) → m.LevelInterior) (b : Fin β) :
    IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, Fin (k + 1) → ℝ) S (m.beltInterior b) ↔
      IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        (manifoldModel (k + 1)) (ManifoldInterior.val ∘ S) (m.belt b) := by
  refine forall_congr' fun y => forall_congr' fun z => ?_
  rw [m.crossingDerivative_interior]
  exact imp_congr ⟨fun h => congrArg ManifoldInterior.val h,
    fun h => ManifoldInterior.val_injective h⟩ Iff.rfl

def Marking.entryWith {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (S : HandleSphere (q + 3) → m.level.manifold) (hS : Continuous S)
    (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (a : Path x (m.level.incl (S m.spherePoint))) (k : Fin β) :
    MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
  ∑ᶠ p : HandleSphere (q + 3) × HandleSphere (s + 4), ∑ᶠ h : S p.1 = m.belt k p.2,
    MonoidAlgebra.single
      (crossingElement (i := m.level.incl ∘ S) (j := m.level.incl ∘ m.belt k)
        (m.continuous_incl.comp hS) (m.continuous_incl_belt k) a (m.arc' k) p.1 p.2
        (congrArg m.level.incl h))⁻¹
      (intersectionSign m.model o (m.normal k) S p.1 p.2)

end Slide

end Novikov.SmoothCobordism
