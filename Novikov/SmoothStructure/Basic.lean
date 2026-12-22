module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov

abbrev ManifoldHalfSpace (m : ℕ) := {v : Fin m → ℝ // ∀ i : Fin m, i.val = 0 → 0 ≤ v i}

def manifoldModel (m : ℕ) : ModelWithCorners ℝ (Fin m → ℝ) (ManifoldHalfSpace m) :=
  ModelWithCorners.ofConvexRange
    { toFun := Subtype.val
      invFun := fun v => ⟨fun i => if i.val = 0 then max (v i) 0 else v i,
        fun i hi => by simp [hi]⟩
      source := univ
      target := {v | ∀ i : Fin m, i.val = 0 → 0 ≤ v i}
      map_source' := fun x _ => x.2
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => Subtype.ext <| funext fun i => by
        dsimp only
        split_ifs with h
        exacts [max_eq_left (x.2 i h), rfl]
      right_inv' := fun v hv => funext fun i => by
        dsimp only
        split_ifs with h
        exacts [max_eq_left (hv i h), rfl] }
    rfl
    (fun _ hu _ hv _ _ ha hb _ i hi =>
      add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi)))
    continuous_subtype_val
    (Continuous.subtype_mk (continuous_pi fun i => by
      split_ifs
      exacts [(continuous_apply i).max continuous_const, continuous_apply i]) _)
    ⟨fun _ => 1, mem_interior.2 ⟨univ.pi fun _ => Ioi 0,
      fun v hv i _ => (show 0 < v i from hv i (mem_univ i)).le,
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi, fun _ _ => zero_lt_one' ℝ⟩⟩

@[ext]
structure DiffStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] where
  atlas : Set (OpenPartialHomeomorph M H)
  cover : ∀ x : M, ∃ e ∈ atlas, x ∈ e.source
  compatible : ∀ e ∈ atlas, ∀ e' ∈ atlas, e.symm.trans e' ∈ contDiffGroupoid ∞ I
  maximal : ∀ e : OpenPartialHomeomorph M H,
    (∀ e' ∈ atlas, e.symm.trans e' ∈ contDiffGroupoid ∞ I) → e ∈ atlas

namespace DiffStructure

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

def ofChartedSpace (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] : DiffStructure I M where
  atlas := IsManifold.maximalAtlas I ∞ M
  cover x := ⟨chartAt H x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source H x⟩
  compatible _ he _ he' := IsManifold.compatible_of_mem_maximalAtlas he he'
  maximal _ h e' he' :=
    have k := h e' (IsManifold.subset_maximalAtlas he')
    ⟨k, by simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using
      (contDiffGroupoid ∞ I).symm k⟩

@[implicit_reducible]
def chartedSpace (σ : DiffStructure I M) : ChartedSpace H M where
  atlas := σ.atlas
  chartAt x := (σ.cover x).choose
  mem_chart_source x := (σ.cover x).choose_spec.2
  chart_mem_atlas x := (σ.cover x).choose_spec.1

theorem isManifold (σ : DiffStructure I M) :
    letI := σ.chartedSpace
    IsManifold I ∞ M :=
  letI := σ.chartedSpace
  haveI : HasGroupoid M (contDiffGroupoid ∞ I) := ⟨fun he he' => σ.compatible _ he _ he'⟩
  IsManifold.mk' I ∞ M

def comap (τ : DiffStructure I N) (f : M → N) (hf : IsOpenEmbedding f) : DiffStructure I M :=
  letI : ChartedSpace H M :=
    { atlas := {e | ∃ (_ : Nonempty M) (e' : OpenPartialHomeomorph N H),
        e' ∈ τ.atlas ∧ e = (hf.toOpenPartialHomeomorph f).trans e'}
      chartAt := fun x => haveI : Nonempty M := ⟨x⟩
        (hf.toOpenPartialHomeomorph f).trans (τ.cover (f x)).choose
      mem_chart_source := fun x => by simpa using (τ.cover (f x)).choose_spec.2
      chart_mem_atlas := fun x => ⟨⟨x⟩, _, (τ.cover (f x)).choose_spec.1, rfl⟩ }
  haveI : HasGroupoid M (contDiffGroupoid ∞ I) := ⟨by
    rintro _ _ ⟨_, e₁, h₁, rfl⟩ ⟨_, e₂, h₂, rfl⟩
    set g := hf.toOpenPartialHomeomorph f with hg
    have hs : IsOpen (e₁.target ∩ e₁.symm ⁻¹' g.target) :=
      e₁.isOpen_inter_preimage_symm g.open_target
    have hr : ∀ y ∈ g.target, f (g.symm y) = y := fun y hy => g.right_inv hy
    refine (contDiffGroupoid ∞ I).mem_of_eqOnSource
      (closedUnderRestriction' (τ.compatible e₁ h₁ e₂ h₂) hs) ⟨?_, fun x hx => ?_⟩
    · ext x
      rw [OpenPartialHomeomorph.restr_source' _ _ hs]
      constructor
      · rintro ⟨⟨hx, hy⟩, -, h⟩
        change f (g.symm (e₁.symm x)) ∈ e₂.source at h
        rw [hr _ hy] at h
        exact ⟨⟨hx, h⟩, hx, hy⟩
      · rintro ⟨⟨hx, h⟩, -, hy⟩
        refine ⟨⟨hx, hy⟩, mem_univ _, ?_⟩
        change f (g.symm (e₁.symm x)) ∈ e₂.source
        rwa [hr _ hy]
    · have hy : e₁.symm x ∈ g.target := hx.1.2
      change e₂ (f (g.symm (e₁.symm x))) = e₂ (e₁.symm x)
      rw [hr _ hy]⟩
  haveI := IsManifold.mk' I ∞ M
  ofChartedSpace I M

def restrict (σ : DiffStructure I M) (U : Opens M) : DiffStructure I U :=
  σ.comap Subtype.val U.isOpen.isOpenEmbedding_subtypeVal

def prod (σ : DiffStructure I M) (τ : DiffStructure J N) : DiffStructure (I.prod J) (M × N) :=
  letI := σ.chartedSpace
  letI := τ.chartedSpace
  haveI := σ.isManifold
  haveI := τ.isManifold
  ofChartedSpace (I.prod J) (M × N)

def euclidean (s : ℕ) : DiffStructure 𝓘(ℝ, Fin s → ℝ) (Fin s → ℝ) :=
  ofChartedSpace _ _

def interval : DiffStructure (𝓡∂ 1) unitInterval :=
  ofChartedSpace _ _

def boundary (σ : DiffStructure I M) : Set M :=
  letI := σ.chartedSpace
  I.boundary M

def AgreeNear (σ σ' : DiffStructure I M) (A : Set M) : Prop :=
  ∃ U : Opens M, A ⊆ U ∧ σ.restrict U = σ'.restrict U

def IsImbedding (σ : DiffStructure I M) (τ : DiffStructure I N) (f : M → N) : Prop :=
  ∃ hf : IsOpenEmbedding f, τ.comap f hf = σ

def IsImbeddingNear (σ : DiffStructure I M) (τ : DiffStructure I N) (f : M → N) (A : Set M) :
    Prop :=
  ∃ U : Opens M, A ⊆ U ∧ (σ.restrict U).IsImbedding τ (f ∘ Subtype.val)

def IsProductAlongNear (Θ : DiffStructure (I.prod J) (M × P)) (τ : DiffStructure J P)
    (A : Set (M × P)) : Prop :=
  ∀ z ∈ A, ∃ (U : Opens M) (V : Opens P) (ρ : DiffStructure I U), z.1 ∈ U ∧ z.2 ∈ V ∧
    Θ.comap (Prod.map Subtype.val Subtype.val)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
      = ρ.prod (τ.restrict V)

def IsSliceOf (σ : DiffStructure I M) (Θ : DiffStructure (I.prod J) (M × P)) (p : P) : Prop :=
  letI := σ.chartedSpace
  letI := Θ.chartedSpace
  ContMDiff I (I.prod J) ∞ (fun x : M => (x, p)) ∧
    ∀ x : M, Injective (mfderiv I (I.prod J) (fun y : M => (y, p)) x)

def HasProductCorners (Θ : DiffStructure (I.prod J) (M × N)) (A : Set M) (B : Set N) : Prop :=
  ∀ e ∈ Θ.atlas, ∀ z ∈ e.source,
    I (e z).1 ∈ frontier (range I) ∧ J (e z).2 ∈ frontier (range J) ↔ z.1 ∈ A ∧ z.2 ∈ B

structure Concordance (σ₀ σ₁ : DiffStructure I M) where
  total : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)
  corners : total.HasProductCorners σ₀.boundary interval.boundary
  slice_zero : σ₀.IsSliceOf total 0
  slice_one : σ₁.IsSliceOf total 1

def Concordant (σ₀ σ₁ : DiffStructure I M) : Prop :=
  Nonempty (Concordance σ₀ σ₁)

namespace Concordance

variable {σ₀ σ₁ : DiffStructure I M}

def IsConditioned (Γ : Concordance σ₀ σ₁) : Prop :=
  Γ.total.IsProductAlongNear interval (univ ×ˢ {0, 1})

def IsRel (Γ : Concordance σ₀ σ₁) (C : Set M) : Prop :=
  Γ.total.AgreeNear (σ₀.prod interval) (C ×ˢ univ)

def support (Γ : Concordance σ₀ σ₁) : Set M :=
  closure {x | ¬ Γ.IsRel {x}}

end Concordance

end DiffStructure

structure Isotopy (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] extends
    (unitInterval × X) ≃ₜ (unitInterval × Y) where
  fst_apply : ∀ z, (toHomeomorph z).1 = z.1

namespace Isotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def slice (F : Isotopy X Y) (t : unitInterval) : X ≃ₜ Y where
  toFun x := (F.toHomeomorph (t, x)).2
  invFun y := (F.toHomeomorph.symm (t, y)).2
  left_inv x := by
    have h : (t, (F.toHomeomorph (t, x)).2) = F.toHomeomorph (t, x) :=
      Prod.ext (F.fst_apply (t, x)).symm rfl
    simp [h]
  right_inv y := by
    have h : (t, (F.toHomeomorph.symm (t, y)).2) = F.toHomeomorph.symm (t, y) :=
      Prod.ext (by simpa using F.fst_apply (F.toHomeomorph.symm (t, y))) rfl
    simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def Fixes (F : Isotopy X Y) (S : Set X) : Prop :=
  ∀ t, EqOn (F.slice t) (F.slice 0) S

def IsRel (F : Isotopy X Y) (S : Set X) : Prop :=
  ∃ U, IsOpen U ∧ S ⊆ U ∧ F.Fixes U

def Respects (F : Isotopy X X) (S : Set X) : Prop :=
  ∀ t, MapsTo (F.slice t) S S

def support (F : Isotopy X Y) : Set X :=
  closure {x | ∃ t, F.slice t x ≠ F.slice 0 x}

def IsConditioned (F : Isotopy X Y) : Prop :=
  ∀ t₀ ∈ ({0, 1} : Set unitInterval), ∀ x, ∀ᶠ z in 𝓝 (t₀, x), F.slice z.1 z.2 = F.slice t₀ z.2

def IsSmooth {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} (F : Isotopy X Y) (σ : DiffStructure I X)
    (τ : DiffStructure I Y) : Prop :=
  (DiffStructure.interval.prod σ).IsImbedding (DiffStructure.interval.prod τ) F.toHomeomorph

end Isotopy

end Novikov
