module

public import Novikov.HomotopySphere.SumDefinition
public import Novikov.HomotopySphere.Framed.Generator
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.HomotopyGroup

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

variable {n k : ℕ}

def IsParallelizable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} (V : CompactManifold.{u} J) : Prop :=
  ∃ Φ : TangentBundle J V ≃ₜ V × E,
    (∀ v, (Φ v).1 = v.proj) ∧ ∀ x : V, IsLinearMap ℝ fun v : E => (Φ ⟨x, v⟩).2

def IsSParallelizable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} (V : CompactManifold.{u} J) : Prop :=
  ∃ Φ : TangentBundle J V × ℝ ≃ₜ V × (E × ℝ),
    (∀ v, (Φ v).1 = v.1.proj) ∧
      ∀ x : V, IsLinearMap ℝ fun v : E × ℝ => (Φ (⟨x, v.1⟩, v.2)).2

def BoundsParallelizable (M : OrientedHomotopySphere.{u} n) : Prop :=
  ∃ V : CompactManifold.{u} (manifoldModel (n + 1)),
    Nonempty (BoundaryParametrization M.toCompactManifold V) ∧ IsParallelizable V

def localGenerator (n : ℕ) :
    localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) (ULift.up 0) n :=
  (exists_localGenerator n).choose

def IsPositiveChart (M : OrientedHomotopySphere.{u} n)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) : Prop :=
  ∀ x : (⟨φ.source, φ.open_source⟩ : Opens M.space),
    ∃ c : localIntegralHomology
        (TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space)) x n,
      injectiveLocalHomologyMap (Y := M.space)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective x n c =
        localIntegralHomologyMap M.space x.1 n M.fundamentalClass ∧
      HEq (injectiveLocalHomologyMap
          (X := TopCat.of (⟨φ.source, φ.open_source⟩ : Opens M.space))
          (Y := TopCat.of (ULift.{u} (Fin n → ℝ)))
          (TopCat.ofHom ⟨fun v => ULift.up (φ v.1 - φ x.1),
            continuous_uliftUp.comp
              ((φ.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
                continuous_const)⟩)
          (fun a b h => Subtype.ext (φ.injOn a.2 b.2
            (sub_left_injective (congrArg ULift.down h)))) x n c)
        (localGenerator.{u} n)

def tubeInChart {M : OrientedHomotopySphere.{u} n}
    (tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ))
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (w : Fin (n + k) → ℝ) : Fin (n + k) → ℝ :=
  tube (φ.symm (fun i => w (Fin.castAdd k i)), fun j => w (Fin.natAdd n j))

structure FramedEmbedding (M : OrientedHomotopySphere.{u} n) (k : ℕ) where
  tube : M.space × (Fin k → ℝ) → (Fin (n + k) → ℝ)
  isSmoothOpenEmbedding : IsSmoothOpenEmbedding ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
    𝓘(ℝ, Fin (n + k) → ℝ) tube
  positive : ∀ x : M.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space,
    x ∈ φ.source ∧ IsPositiveChart M φ ∧
      0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det

theorem continuous_extend_onePoint {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [T2Space Z] {e : X → Y} (he : IsOpenEmbedding e) {g : X → Z}
    (hg : Continuous g) (hp : ∀ K : Set Z, IsCompact K → IsCompact (g ⁻¹' K)) :
    Continuous (extend e (fun x => (g x : OnePoint Z)) fun _ => OnePoint.infty) := by
  refine continuous_def.2 fun s hs => ?_
  set f := extend e (fun x => (g x : OnePoint Z)) fun _ => OnePoint.infty with hf
  have h₁ (x : X) : f (e x) = g x := he.injective.extend_apply _ _ _
  have h₂ (y : Y) (hy : y ∉ range e) : f y = OnePoint.infty := extend_apply' _ _ _ hy
  by_cases hi : OnePoint.infty ∈ s
  · have h : (f ⁻¹' s)ᶜ = e '' (g ⁻¹' ((↑) ⁻¹' s)ᶜ) := by
      ext y
      constructor
      · intro hy
        by_cases hr : y ∈ range e
        · obtain ⟨x, rfl⟩ := hr
          exact ⟨x, by simpa [h₁] using hy, rfl⟩
        · exact absurd (show f y ∈ s by rwa [h₂ y hr]) hy
      · rintro ⟨x, hx, rfl⟩
        simpa [h₁] using hx
    rw [← isClosed_compl_iff, h]
    exact ((hp _ ((OnePoint.isOpen_iff_of_mem hi).1 hs).2).image he.continuous).isClosed
  · have h : f ⁻¹' s = e '' (g ⁻¹' ((↑) ⁻¹' s)) := by
      ext y
      constructor
      · intro hy
        by_cases hr : y ∈ range e
        · obtain ⟨x, rfl⟩ := hr
          exact ⟨x, by simpa [h₁] using hy, rfl⟩
        · exact absurd (show OnePoint.infty ∈ s by rwa [← h₂ y hr]) hi
      · rintro ⟨x, hx, rfl⟩
        simpa [h₁] using hx
    rw [h]
    exact he.isOpenMap _ (((OnePoint.isOpen_iff_of_notMem hi).1 hs).preimage hg)

def cubeEmbedding (m : ℕ) (z : Fin m → ℝ) : Fin m → I :=
  fun i => unitInterval.sigmoid (z i)

theorem isOpenEmbedding_cubeEmbedding (m : ℕ) : IsOpenEmbedding (cubeEmbedding m) :=
  IsOpenEmbedding.piMap fun _ => ⟨isEmbedding_sigmoid, by
    rw [unitInterval.range_sigmoid]
    exact isOpen_Ioo⟩

def pontryaginThomLoop {M : OrientedHomotopySphere.{u} n} (F : FramedEmbedding M k) :
    GenLoop (Fin (n + k)) (OnePoint (Fin k → ℝ)) OnePoint.infty :=
  ⟨⟨extend (cubeEmbedding (n + k) ∘ F.tube) (fun p => (p.2 : OnePoint (Fin k → ℝ))) fun _ => OnePoint.infty,
    continuous_extend_onePoint
      ((isOpenEmbedding_cubeEmbedding _).comp F.isSmoothOpenEmbedding.isOpenEmbedding)
      continuous_snd fun K hK => by
        have h : (Prod.snd : M.space × (Fin k → ℝ) → _) ⁻¹' K = univ ×ˢ K := by
          ext
          simp
        rw [h]
        exact isCompact_univ.prod hK⟩, by
    intro y hy
    change extend (cubeEmbedding (n + k) ∘ F.tube) (fun p => (p.2 : OnePoint (Fin k → ℝ)))
      (fun _ => OnePoint.infty) y = OnePoint.infty
    refine extend_apply' _ _ _ ?_
    rintro ⟨p, rfl⟩
    obtain ⟨i, h | h⟩ := hy
    · have h' : unitInterval.sigmoid (F.tube p i) ∈ range unitInterval.sigmoid := mem_range_self _
      rw [unitInterval.range_sigmoid] at h'
      exact h'.1.ne' h
    · have h' : unitInterval.sigmoid (F.tube p i) ∈ range unitInterval.sigmoid := mem_range_self _
      rw [unitInterval.range_sigmoid] at h'
      exact h'.2.ne h⟩

abbrev StableStem (n : ℕ) : Type :=
  HomotopyGroup.Pi (n + (n + 2)) (OnePoint (Fin (n + 2) → ℝ)) OnePoint.infty

def pontryaginThomSet (M : OrientedHomotopySphere.{u} n) : Set (StableStem n) :=
  range fun F : FramedEmbedding M (n + 2) => Quotient.mk _ (pontryaginThomLoop F)

end Novikov.HomotopySphere
