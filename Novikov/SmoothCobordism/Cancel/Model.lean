module

public import Novikov.SmoothCobordism.Trajectory
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Novikov.SmoothCobordism.Slide.Critical

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

abbrev Model (l m : ℕ) := ℝ × (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))

def modelField {l m : ℕ} (v : ℝ → ℝ) (u : Model l m) : Model l m :=
  (v u.1, -u.2.1, u.2.2)

def segment (l m : ℕ) : Set (Model l m) :=
  (fun s => (s, 0)) '' Icc (0 : ℝ) 1

theorem isCompact_segment (l m : ℕ) : IsCompact (segment l m) :=
  isCompact_Icc.image (continuous_id.prodMk continuous_const)

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

structure Straightening (ξ : f.GradientLikeField) (p q : c.total) (l m : ℕ) (U : Set c.total) where
  speed : ℝ → ℝ
  contDiff_speed : ContDiff ℝ ∞ speed
  speed_neg : ∀ s, s < 0 ∨ 1 < s → speed s < 0
  domain : Set (Model l m)
  isOpen_domain : IsOpen domain
  segment_subset : segment l m ⊆ domain
  toFun : Model l m → c.total
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ toFun domain
  factor : Model l m → ℝ
  contDiffOn_factor : ContDiffOn ℝ ∞ factor domain
  factor_pos : ∀ u ∈ domain, 0 < factor u
  injOn : InjOn toFun domain
  isInvertible : ∀ u ∈ domain,
    (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) toFun u).IsInvertible
  field : ∀ u ∈ domain,
    mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) toFun u (modelField speed u) =
      factor u • ξ.toFun (toFun u)
  apply_zero : toFun 0 = p
  apply_one : toFun (1, 0) = q
  trajectory_eq : ξ.trajectory p q = toFun '' segment l m
  mapsTo : MapsTo toFun domain U

theorem isLocalDiffeomorph_inclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C : Opens E} (h : D ≤ C) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Opens.inclusion h) := by
  intro z
  have : Nonempty D := ⟨z⟩
  have ho : IsOpenEmbedding (Opens.inclusion h) := Opens.isOpenEmbedding_of_le h
  set e := ho.toOpenPartialHomeomorph (Opens.inclusion h) with he
  have h₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc : ContinuousAt e.symm y := e.continuousAt_symm hy
    refine (contMDiffAt_iff_target).mpr ⟨hc, ?_⟩
    have hev : (Subtype.val ∘ e.symm : C → E) =ᶠ[𝓝 y] Subtype.val := by
      filter_upwards [e.open_target.mem_nhds hy] with w hw
      exact congrArg Subtype.val (e.right_inv hw)
    exact (contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq hev
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) D C ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_inclusion h).contMDiffOn
      contMDiffOn_invFun := h₁ }
  exact Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (mem_univ z)

theorem mfderiv_inclusion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C : Opens E} (h : D ≤ C) (z : D) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion h) z = ContinuousLinearMap.id ℝ E := by
  have h₁ := RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val C
    (Opens.inclusion h z)
  have h₂ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Opens.inclusion h) z :=
    ((contMDiff_inclusion (n := ∞) h) z).mdifferentiableAt (by simp)
  have h₃ := (h₁.comp z h₂.hasMFDerivAt).mfderiv
  have h₄ := (RelativeCobordism.MorseFunction.GradientLikeField.hasMFDerivAt_opens_val D z).mfderiv
  exact h₃.symm.trans h₄

theorem restrictChart {X X' : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    {g : c.MorseFunction} {p : c.total} (C : f.CriticalChart X p) {O : Set c.total}
    (hO : IsOpen O) (hp : p ∈ O) (hg : EqOn g f O) (hX : ∀ x ∈ O, X' x = X x) :
    ∃ D : g.CriticalChart X' p, D.index = C.index := by
  set W : Set (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) :=
    Subtype.val '' (C.toFun ⁻¹' O) with hW
  have hWo : IsOpen W := C.domain.isOpen.isOpenMap_subtype_val _
    (hO.preimage C.isSmoothOpenEmbedding.isOpenEmbedding.continuous)
  have hle : (⟨W, hWo⟩ : Opens _) ≤ C.domain := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  set D : Opens (EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) :=
    ⟨W, hWo⟩ with hD
  set i : D → C.domain := Opens.inclusion hle
  have hmem : ∀ z : D, C.toFun (i z) ∈ O := by
    rintro ⟨_, z, hz, rfl⟩
    exact hz
  have hi : IsLocalDiffeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) ∞ i :=
    isLocalDiffeomorph_inclusion hle
  have h0 : (0 : EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) ∈
      D := ⟨⟨0, C.zero_mem⟩, by
    change C.toFun ⟨0, C.zero_mem⟩ ∈ O
    rwa [C.apply_zero], rfl⟩
  refine ⟨{
    index := C.index
    index_le := C.index_le
    domain := D
    zero_mem := h0
    toFun := C.toFun ∘ i
    isSmoothOpenEmbedding := {
      isOpenEmbedding := C.isSmoothOpenEmbedding.isOpenEmbedding.comp
        (Opens.isOpenEmbedding_of_le hle)
      isLocalDiffeomorph := fun z =>
        IsLocalDiffeomorphAt.comp (hf := hi z)
          (hg := C.isSmoothOpenEmbedding.isLocalDiffeomorph (i z)) }
    apply_zero := by
      change C.toFun ⟨0, _⟩ = p
      exact C.apply_zero
    value := fun z => by
      change g (C.toFun (i z)) = g p - _ + _
      rw [hg (hmem z), hg hp]
      exact C.value (i z)
    field := fun z => by
      have h₁ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
          EuclideanSpace ℝ (Fin (k + 2 - C.index))) (cobordismModel (k + 1)) C.toFun (i z) :=
        (C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff (i z)).mdifferentiableAt (by simp)
      have h₂ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
          EuclideanSpace ℝ (Fin (k + 2 - C.index))) 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
          EuclideanSpace ℝ (Fin (k + 2 - C.index))) i z :=
        (hi.contMDiff z).mdifferentiableAt (by simp)
      rw [mfderiv_comp z h₁ h₂]
      have h₃ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
          EuclideanSpace ℝ (Fin (k + 2 - C.index))) 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) ×
          EuclideanSpace ℝ (Fin (k + 2 - C.index))) i z = ContinuousLinearMap.id ℝ _ :=
        mfderiv_inclusion hle z
      rw [h₃]
      change _ = X' (C.toFun (i z))
      rw [hX _ (hmem z)]
      exact C.field (i z) }, rfl⟩

theorem index_eq_of_chart (ξ : f.GradientLikeField) {p : c.total} (C : f.CriticalChart ξ.toFun p)
    (hp : p ∈ f.criticalPoints) : ξ.index p hp = C.index :=
  (RelativeCobordism.MorseFunction.GradientLikeField.CriticalChart.index_eq_index ξ C hp).symm

theorem index_eq_of_eqOn {g : c.MorseFunction} (ξ : f.GradientLikeField)
    (η : g.GradientLikeField) {p : c.total} (hp : p ∈ f.criticalPoints)
    (hp' : p ∈ g.criticalPoints) {O : Set c.total} (hO : IsOpen O) (hpO : p ∈ O)
    (hg : EqOn g f O) (hX : ∀ x ∈ O, η.toFun x = ξ.toFun x) : η.index p hp' = ξ.index p hp := by
  obtain ⟨C⟩ := ξ.criticalChart p hp
  obtain ⟨D, hD⟩ := restrictChart C hO hpO hg hX
  rw [index_eq_of_chart η D hp', index_eq_of_chart ξ C hp, hD]

end Novikov.SmoothCobordism.Cancel
