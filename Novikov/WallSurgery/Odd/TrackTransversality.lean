module

public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.TrackGeneral
public import Novikov.WallSurgery.Even.CoverEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_genericTrack_of_isTubeTrack
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Finite ι] (f g : ι → FramedTube U P.map k)
    (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem g)
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K)
    (h0 : ∀ i p, K i (0, p) = f i p) (h1 : ∀ i p, K i (1, p) = g i p) :
    ∃ K' : ι → TubeTrack U P.map k, IsTubeTrack K' ∧ IsGenericTrack K' ∧
      (∀ i p, K' i (0, p) = f i p) ∧ ∀ i p, K' i (1, p) = g i p := by
  have hcov : IsCoveringMap (Cover.base U P.map) :=
    (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
  have hinj : ∀ f : ι → FramedTube U P.map k, P.IsTubeSystem f →
      Injective fun x : ι × HandleSphere (k + 1) => (f x.1 (x.2, 0)).1.1 := by
    intro f hf x y e
    by_cases h : x.1 = y.1
    · obtain ⟨i, a⟩ := x
      obtain ⟨j, b⟩ := y
      dsimp only at h e
      subst h
      have h₁ := (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective e
      exact Prod.ext rfl (congrArg Prod.fst h₁)
    · exact absurd e ((hf.disjoint h).ne_of_mem (mem_range_self (x.2, 0))
        (mem_range_self (y.2, 0)))
  obtain ⟨H, hH0, hHe, hHs, hHd, hfin, huniq, htr⟩ := exists_generic_family (M := P.manifold)
    (fun i q => (K i q).1.1) hK.smooth hK.isLocalDiffeomorph
    (fun x y e => hinj f hf (by
      dsimp only
      rw [← h0, ← h0]
      exact e))
    fun x y e => hinj g hg (by
      dsimp only
      rw [← h1, ← h1]
      exact e)
  have hl : ∀ i q, H i (0, q) = Cover.base U P.map (K i q) := fun i q => hH0 i q
  set Γ := fun i => hcov.liftHomotopy (H i) (K i) (hl i) with hΓdef
  have hΓ : ∀ i y, Cover.base U P.map (Γ i y) = H i y := fun i y =>
    congrFun (hcov.liftHomotopy_lifts (H i) (K i) (hl i)) y
  have hΓ0 : ∀ i q, Γ i (0, q) = K i q := fun i q =>
    hcov.liftHomotopy_zero (H i) (K i) (hl i) q
  let K' : ι → TubeTrack U P.map k := fun i =>
    ⟨fun q => Γ i (1, q), (Γ i).continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hbase : ∀ i q, (K' i q).1.1 = H i (1, q) := fun i q => hΓ i (1, q)
  have hfun : ∀ i, (fun q => (K' i q).1.1) = fun q => H i (1, q) := fun i => funext (hbase i)
  have hend : ∀ i q, q.1 ∉ Ioo (0 : ℝ) 1 → K' i q = K i q := by
    intro i q hq
    have h₁ : (fun s : unitInterval => Γ i (s, q)) = fun _ => K i q := by
      refine hcov.eq_of_comp_eq ((Γ i).continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const (funext fun s => ?_) 0 (hΓ0 i q)
      change Cover.base U P.map (Γ i (s, q)) = Cover.base U P.map (K i q)
      rw [hΓ]
      exact hHe i s q hq
    exact congrFun h₁ 1
  have hcore : ∀ (x : ι × HandleSphere (k + 1)) (t : ℝ),
      trackCore K' x t = H x.1 (1, (t, (x.2, 0))) := fun x t => hbase _ _
  have hderiv : ∀ (x : ι × HandleSphere (k + 1)) (t : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin k)),
      trackDeriv K' x t v = (show Fin (2 * k + 1) → ℝ from
        mfderiv (𝓘(ℝ, ℝ).prod (Normal.tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
          (fun q => H x.1 (1, q)) (t, (x.2, 0)) (v.1, (v.2, 0))) := fun x t v => by
    unfold trackDeriv
    rw [hfun]
    rfl
  have hD : ∀ t p q, IsTrackDoublePoint K' t p q ↔
      p ≠ q ∧ H p.1 (1, (t, (p.2, 0))) = H q.1 (1, (t, (q.2, 0))) := fun t p q => by
    unfold IsTrackDoublePoint
    rw [hcore, hcore]
  refine ⟨K', ⟨fun i => ?_, fun i t => ?_⟩, ⟨?_, fun t ht p q p' q' h h' => ?_,
    fun t ht p q h => ?_⟩, fun i p => ?_, fun i p => ?_⟩
  · rw [hfun]
    exact hHs i
  · rw [show (fun p => (K' i (t, p)).1.1) = fun p => H i (1, (t, p)) from
      funext fun p => hbase i (t, p)]
    exact hHd i t
  · refine hfin.subset fun t ht => ?_
    obtain ⟨ht, p, q, h⟩ := ht
    exact ⟨ht, p, q, (hD t p q).1 h⟩
  · exact huniq t ht p q p' q' ((hD t p q).1 h).1 ((hD t p q).1 h).2 ((hD t p' q').1 h').1
      ((hD t p' q').1 h').2
  · have h₁ := (hD t p q).1 h
    have e : (fun v : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) =>
        trackDeriv K' p t (v.1, v.2.1) - trackDeriv K' q t (v.1, v.2.2)) = fun v =>
        (show Fin (2 * k + 1) → ℝ from
          mfderiv (𝓘(ℝ, ℝ).prod (Normal.tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
            (fun q => H p.1 (1, q)) (t, (p.2, 0)) (v.1, (v.2.1, 0))) -
        (show Fin (2 * k + 1) → ℝ from
          mfderiv (𝓘(ℝ, ℝ).prod (Normal.tubeModel (k + 1) k)) (manifoldModel (2 * k + 1))
            (fun r => H q.1 (1, r)) (t, (q.2, 0)) (v.1, (v.2.2, 0))) := funext fun v => by
      rw [hderiv, hderiv]
    rw [e]
    exact htr t ht p q h₁.1 h₁.2
  · rw [hend i (0, p) (by simp)]
    exact h0 i p
  · rw [hend i (1, p) (by simp)]
    exact h1 i p

end

end Novikov.WallSurgery.Odd
