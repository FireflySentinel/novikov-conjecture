module

public import Novikov.WallSurgery.Odd.TrackShrunk
public import Novikov.WallSurgery.Odd.TrackPush
public import Novikov.WallSurgery.Odd.FingerExist
public import Novikov.HomotopySphere.EvenSurgery.Spheres

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Lift

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {U : UniversalCover π Y} {φ : C(M, Y)}

theorem continuous_coverSnd {X : Type*} [TopologicalSpace X] (f : C(X, Cover U φ)) :
    Continuous fun x => (f x).1.2 :=
  continuous_snd.comp (continuous_subtype_val.comp f.continuous)

theorem cover_eq_of_fst {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (f g : C(X, Cover U φ)) (h : ∀ x, (f x).1.1 = (g x).1.1) (x₀ : X) (h₀ : f x₀ = g x₀)
    (x : X) : f x = g x := by
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have e : (fun x => (f x).1.2) = fun x => (g x).1.2 := by
    refine cov.eq_of_comp_eq (continuous_coverSnd f) (continuous_coverSnd g) (funext fun x => ?_)
      x₀ (by rw [h₀])
    change U.proj (f x).1.2 = U.proj (g x).1.2
    rw [← (f x).2, ← (g x).2, h x]
  exact Subtype.ext (Prod.ext (h x) (congrFun e x))

theorem exists_lift_ambient (B : ℝ × M → M) (hB : Continuous B) (h0 : ∀ y, B (0, y) = y) :
    ∃ L : C(ℝ × Cover U φ, Cover U φ), (∀ μ q, (L (μ, q)).1.1 = B (μ, q.1.1)) ∧
      (∀ q, L (0, q) = q) ∧ ∀ μ q, (∀ μ', B (μ', q.1.1) = q.1.1) → L (μ, q) = q := by
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have hq : Continuous fun a : ℝ × Cover U φ => a.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  let H : C(I × (ℝ × Cover U φ), Y) :=
    ⟨fun a => φ (B ((a.1 : ℝ) * a.2.1, a.2.2.1.1)), φ.continuous.comp (hB.comp
      (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_fst.comp continuous_snd)).prodMk (hq.comp continuous_snd)))⟩
  let f : C(ℝ × Cover U φ, U.space) :=
    ⟨fun a => a.2.1.2, continuous_snd.comp (continuous_subtype_val.comp continuous_snd)⟩
  have hH : ∀ a, H (0, a) = U.proj (f a) := by
    intro a
    change φ (B (((0 : I) : ℝ) * a.1, a.2.1.1)) = U.proj a.2.1.2
    rw [Set.Icc.coe_zero, zero_mul, h0]
    exact a.2.2
  set G := cov.liftHomotopy H f hH with hG
  have hGl : ∀ t a, U.proj (G (t, a)) = H (t, a) := fun t a =>
    congrFun (cov.liftHomotopy_lifts H f hH) (t, a)
  have hG0 : ∀ a, G (0, a) = f a := fun a => cov.liftHomotopy_zero H f hH a
  have hmem : ∀ a : ℝ × Cover U φ, φ (B (a.1, a.2.1.1)) = U.proj (G (1, a)) := by
    intro a
    rw [hGl]
    change _ = φ (B (((1 : I) : ℝ) * a.1, a.2.1.1))
    rw [Set.Icc.coe_one, one_mul]
  have hc : Continuous fun a : ℝ × Cover U φ => (B (a.1, a.2.1.1), G (1, a)) :=
    (hB.comp (continuous_fst.prodMk hq)).prodMk
      (G.continuous.comp (continuous_const.prodMk continuous_id))
  have hconst : ∀ a : ℝ × Cover U φ, (∀ t : I, H (t, a) = U.proj a.2.1.2) →
      G (1, a) = a.2.1.2 := by
    intro a ha
    have e : (fun t : I => G (t, a)) = fun _ => a.2.1.2 := by
      refine cov.eq_of_comp_eq (G.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun t => ?_) 0 (hG0 a)
      change U.proj (G (t, a)) = U.proj a.2.1.2
      rw [hGl, ha]
    exact congrFun e 1
  have hfix : ∀ μ (q : Cover U φ), (∀ t : I, B ((t : ℝ) * μ, q.1.1) = q.1.1) →
      (⟨(B (μ, q.1.1), G (1, (μ, q))), hmem (μ, q)⟩ : Cover U φ) = q := by
    intro μ q h
    have h₁ : B (μ, q.1.1) = q.1.1 := by
      have h₂ := h 1
      rwa [Set.Icc.coe_one, one_mul] at h₂
    refine Subtype.ext (Prod.ext h₁ (hconst (μ, q) fun t => ?_))
    change φ (B ((t : ℝ) * μ, q.1.1)) = U.proj q.1.2
    rw [h t]
    exact q.2
  refine ⟨⟨fun a => ⟨(B (a.1, a.2.1.1), G (1, a)), hmem a⟩, hc.subtype_mk _⟩,
    fun _ _ => rfl, fun q => ?_, fun μ q h => ?_⟩
  · exact hfix 0 q fun t => by rw [mul_zero, h0]
  · exact hfix μ q fun t => h _

end Lift

section Fibre

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

theorem exists_fibre_map (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type}
    [Fintype ι] (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (h : ι → FramedTube U P.map k)
    (hh : P.IsTubeSystem h) (s : ℝ) (hs : IsShrinking K h s) (i : ι) :
    ∃ β : F₁ → F₁, ContDiff ℝ ∞ β ∧ IsLocalDiffeomorph 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) ∞ β ∧
      (∃ sf : F₁ → ℝ, Continuous sf ∧ (∀ v, 0 < sf v) ∧ ∀ v, β v = sf v • v) ∧
      ∀ a v, h i (a, v) = K i (s, (a, β v)) := by
  obtain ⟨sf, hsc, hsp, hsv⟩ := hs i
  set β : F₁ → F₁ := fun v => sf v • v with hβ
  have hhl : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (h i p).1.1 := (hh.framed i).isSmoothOpenEmbedding.isLocalDiffeomorph
  have hjoint : ∀ (a : S) (v : F₁), IsLocalDiffeomorphAt (tubeModel (k + 1) k)
      (tubeModel (k + 1) k) ∞ (fun p : S × F₁ => (p.1, β p.2)) (a, v) := by
    intro a v
    have hKl : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        (fun p => (K i (s, p)).1.1) (a, β v) := hK.isLocalDiffeomorph i s (a, β v)
    have hc : Continuous fun p : S × F₁ => (p.1, β p.2) :=
      continuous_fst.prodMk ((hsc.comp continuous_snd).smul continuous_snd)
    have hev : ∀ᶠ p in 𝓝 (a, v),
        hKl.localInverse ((K i (s, (p.1, β p.2))).1.1) = (p.1, β p.2) :=
      hc.continuousAt.eventually (p := fun q => hKl.localInverse ((K i (s, q)).1.1) = q)
        hKl.localInverse_eventuallyEq_left
    have hhm : ∀ p : S × F₁, (h i p).1.1 = (K i (s, (p.1, β p.2))).1.1 := fun p => by
      rw [hsv p.1 p.2]
    have hsy : IsLocalDiffeomorphAt (manifoldModel (2 * k + 1)) (tubeModel (k + 1) k) ∞
        hKl.localInverse ((h i (a, v)).1.1) := by
      rw [hhm (a, v)]
      exact hKl.localInverse_isLocalDiffeomorphAt
    have hcomp : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
        (hKl.localInverse ∘ fun p => (h i p).1.1) (a, v) :=
      IsLocalDiffeomorphAt.comp (hf := hhl (a, v)) (hg := hsy)
    refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr hcomp ?_
    filter_upwards [hev] with p hp
    change hKl.localInverse ((h i p).1.1) = (p.1, β p.2)
    rw [hhm p]
    exact hp
  have hβs : ContDiff ℝ ∞ β := by
    refine contMDiff_iff_contDiff.1 fun v => ?_
    have h₁ : ContMDiffAt 𝓘(ℝ, F₁) (tubeModel (k + 1) k) ∞
        ((fun p : S × F₁ => (p.1, β p.2)) ∘ fun v : F₁ => (basePoint k, v)) v :=
      (hjoint (basePoint k) v).contMDiffAt.comp v
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact contMDiffAt_snd.comp v h₁
  refine ⟨β, hβs, fun v => ?_, ⟨sf, hsc, hsp, fun _ => rfl⟩, fun a v => hsv a v⟩
  refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
    hβs.contDiffOn (mem_univ v) ?_
  have hb := ((hjoint (basePoint k) v).mfderivToContinuousLinearEquiv (by simp)).injective
  have h₁ : HasMFDerivAt (𝓡 k) (𝓡 k) (id : S → S) (basePoint k, v).1
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) := hasMFDerivAt_id _
  have h₂ : HasMFDerivAt 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) β (basePoint k, v).2 (fderiv ℝ β v) :=
    ((hβs.differentiable (by simp)) v).hasFDerivAt.hasMFDerivAt
  have hd := h₁.prodMap h₂
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  set y : TangentSpace (tubeModel (k + 1) k) (basePoint k, v) :=
    ((0 : EuclideanSpace ℝ (Fin (k + 1 - 1))), x) with hy
  have h₃ : mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k) (Prod.map (id : S → S) β)
      (basePoint k, v) y = 0 := by
    refine (congrArg (fun D => D y) hd.mfderiv).trans (Prod.ext ?_ ?_)
    · exact map_zero (mfderiv (𝓡 k) (𝓡 k) (id : S → S) (basePoint k))
    · exact (congrArg (fun D => D x) h₂.mfderiv).trans hx
  have h₄ : y = 0 := (injective_iff_map_eq_zero _).1 hb _ h₃
  exact congrArg Prod.snd h₄

theorem exists_step
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Fintype ι]
    (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g) (Λ : ι → TubeTrack U P.map k)
    (hΛ : IsTubeTrack Λ) (h0 : ∀ i p, Λ i (0, p) = g i p)
    (hinj : ∀ τ ∈ Icc (0 : ℝ) 1, Injective fun q : ι × S => trackCore Λ q τ) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ (g' : ι → FramedTube U P.map k) (hg' : P.IsTubeSystem g'),
        (∀ i a v, g' i (a, v) = Λ i (1, (a, linShrink 1 r v))) ∧ hg'.relations = hg.relations := by
  have hfree : ∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ crossingTimes Λ := by
    rintro τ hτ ⟨-, p, q, hpq, e⟩
    exact hpq (hinj τ hτ e)
  obtain ⟨κ₀, hκ₀, h⟩ := exists_shrunk_of_track P Λ hΛ g hg h0
    (hfree 1 (right_mem_Icc.2 zero_le_one))
  refine ⟨κ₀, hκ₀, fun r hr hrκ => ?_⟩
  obtain ⟨g', hg', he, hrel⟩ := h 1 r one_pos hr (by rwa [one_mul])
  exact ⟨g', hg', he, hrel hfree⟩

end Fibre

end Novikov.WallSurgery.Odd
