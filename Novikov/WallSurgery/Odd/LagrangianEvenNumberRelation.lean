module

public import Novikov.WallSurgery.Odd.LagrangianEvenNumberRadial
public import Novikov.WallSurgery.Odd.LagrangianEvenNumberDual

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery (supportedIn_empty_eq_bot)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair sphereClass
  deckAction)
open Novikov.SmoothCobordism

universe u v

section Handles

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] [T2Space Y]
  {U : UniversalCover π Y} {k : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {φ : C(M, Y)} {ξ : ProjectionBundle Y}
  {ι : Type} [Finite ι] {f : ι → FramedTube U φ k} (T : HandleTrace.{u} φ ξ (baseTube f))

def meridianDisc (hk1 : 1 ≤ k) (i : ι) : C(handleDisc k, Cover U T.map) :=
  (handleLift T hk1 i).comp ((ContinuousMap.const _ (baseDisc k)).prodMk (ContinuousMap.id _))

def parallelDisc (hk1 : 1 ≤ k) (i : ι) : C(handleDisc k, Cover U T.map) :=
  (handleLift T hk1 i).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (baseDisc k)))

def handleDiscs (hk1 : 1 ≤ k) : ι ⊕ ι → C(handleDisc k, Cover U T.map) :=
  Sum.elim (meridianDisc T hk1) (parallelDisc T hk1)

def cocoreChain (hk : 2 ≤ k) (hk1 : 1 ≤ k) (i : ι) (h : π) :
    Chains ℤ (Cover U T.map) (k + 1) :=
  push ℤ ((openHandleLift T hk1 i h).comp (handleCore k)) (k + 1) (discFilling k hk)

def handleParallelChain (hk : 2 ≤ k) (hk1 : 1 ≤ k) (i : ι) (h : π) :
    Chains ℤ (Cover U T.map) (k + 1) :=
  push ℤ (translate π h) (k + 1) (push ℤ (parallelDisc T hk1 i) (k + 1) (discFilling k hk))

theorem norm_baseDisc : ‖(baseDisc k : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (basePoint k).2

omit [T2Space Y] [CompactSpace M] [Finite ι] in
theorem handleParallelChain_mem (hk : 2 ≤ k) (hk1 : 1 ≤ k) (i : ι) (h : π) :
    handleParallelChain T hk hk1 i h ∈
      supportedIn ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1) := by
  rw [handleParallelChain, push_comp]
  refine push_range_mem _ (fun v => ?_) _
  exact smul_mem_coverBoundary T h (handleLift_mem T hk1 i (v, baseDisc k) norm_baseDisc)

omit [T2Space Y] [CompactSpace M] [Finite ι] in
theorem cocoreChain_mem (hk : 2 ≤ k) (hk1 : 1 ≤ k) (i : ι) (h : π) :
    cocoreChain T hk hk1 i h ∈ relCycleSub (coverBoundary U (2 * k + 1) T.map) k := by
  refine push_disc_mem k hk _ fun a => ?_
  exact smul_mem_coverBoundary T h
    (handleLift_mem T hk1 i _ (mem_sphere_zero_iff_norm.1 a.2))

omit [T2Space Y] [CompactSpace M] [Finite ι] in
theorem meridian_sub_cocore (hk : 2 ≤ k) (hk1 : 1 ≤ k) (i : ι) (g : π) :
    push ℤ (translate π g) (k + 1)
        (push ℤ (meridianDisc T hk1 i) (k + 1) (discFilling k hk)) - cocoreChain T hk hk1 i g ∈
      LinearMap.range (boundary ℤ (k + 1)) ⊔
        supportedIn ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1) := by
  let H : C(I × handleDisc k, handleDisc k × handleDisc k) :=
    (shrinkDisc.comp ((ContinuousMap.id I).prodMap
      (ContinuousMap.const (handleDisc k) (baseDisc k)))).prodMk ContinuousMap.snd
  let Tm : ContinuousMap.Homotopy ((openHandleLift T hk1 i g).comp (handleCore k))
      ((translate π g).comp (meridianDisc T hk1 i)) :=
    { toContinuousMap := (translate π g).comp ((handleLift T hk1 i).comp H)
      map_zero_left := fun b => by
        change g • handleLift T hk1 i (shrinkDisc (0, baseDisc k), b) =
          g • handleLift T hk1 i (discZero k, b)
        rw [shrinkDisc_zero]
      map_one_left := fun b => by
        change g • handleLift T hk1 i (shrinkDisc (1, baseDisc k), b) =
          g • handleLift T hk1 i (baseDisc k, b)
        rw [shrinkDisc_one] }
  have h := push_sub_mem ℤ Tm (k + 1) (S := coverBoundary U (2 * k + 1) T.map)
    (S₀ := discSphere k)
    (fun t b hb => smul_mem_coverBoundary T g (handleLift_mem T hk1 i _ hb)) (discFilling k hk)
    (fun a e => by
      obtain rfl : k = a := by omega
      change boundary ℤ k (discFilling k hk) ∈ _
      rw [boundary_discFilling, ← range_sphereDisc]
      exact push_range_mem (sphereDisc k) (fun z => mem_range_self z) _)
  rw [cocoreChain, push_comp]
  have := neg_mem h
  rwa [neg_sub] at this

omit [T2Space Y] [CompactSpace M] [Finite ι] in
theorem collarLift_notMem (hk1 : 1 ≤ k) (i : ι) (h : π) (p : Cover U φ) (t : I) :
    collarLift T (p, t) ∉ range (openHandleLift T hk1 i h) := by
  rintro ⟨q, hq⟩
  have h₁ := congrArg (Cover.base U T.map) hq
  rw [base_openHandleLift] at h₁
  exact handle_ne_collar T i q _ _ h₁

omit [T2Space Y] [CompactSpace M] [Finite ι] in
theorem smul_sphere_notMem (hk1 : 1 ≤ k) (i i' : ι) (h g : π) (a : HandleSphere (k + 1))
    (b : handleDisc k) :
    g • handleLift T hk1 i' (sphereDisc k a, b) ∉ range (openHandleLift T hk1 i h) := by
  rw [handleLift_sphere, ← collarLift_smul]
  exact collarLift_notMem T hk1 i h _ 1

theorem exists_cocycle_of_handle (hk : 2 ≤ k) (hk1 : 1 ≤ k)
    (μ : FundamentalFamily (coverBoundary U (2 * k + 1) T.map) (2 * k + 1)) (i : ι) (h : π) :
    ∃ Θ : compactCocycles ℤ (∅ : Set (Cover U T.map)) (k + 1),
      (∀ c ∈ supportedIn ℤ (range (openHandleLift T hk1 i h))ᶜ (k + 1), Θ.1 c = 0) ∧
      (Θ.1 (handleParallelChain T hk hk1 i h) = 1 ∨ Θ.1 (handleParallelChain T hk hk1 i h) = -1) ∧
      ∀ D : CompactCohomology ℤ (∅ : Set (Cover U T.map)) (k + 1) ≃ₗ[ℤ]
          Relative.Homology ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1),
        (∀ (φ : compactCocycles ℤ (∅ : Set (Cover U T.map)) (k + 1)) (K : Set (Cover U T.map))
          (hK : IsCompact K), (∀ c ∈ supportedIn ℤ Kᶜ (k + 1), φ.1 c = 0) →
          ∃ hc : (supportedComplex ℤ (coverBoundary U (2 * k + 1) T.map)).projection.f (k + 1)
              (capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) φ.1
                (intCast ℤ (2 * k + 1 + 1) (μ.chain K hK))) ∈
              (Relative.complex ℤ (coverBoundary U (2 * k + 1) T.map)).cycles (k + 1),
            D (compactClass ℤ φ) =
              (Relative.complex ℤ (coverBoundary U (2 * k + 1) T.map)).cycleClass _ hc) →
        D (compactClass ℤ Θ) = relCl (coverBoundary U (2 * k + 1) T.map) k
          ⟨cocoreChain T hk hk1 i h, cocoreChain_mem T hk hk1 i h⟩ := by
  have : T2Space (Cover U T.map) := t2Space_coverTotal T.map
  obtain ⟨Θ, hΘo, hΘu, K, hK, hΘK, hΘcap⟩ :=
    exists_handleCocycle hk (isCollaredManifold_coverTotal T) μ
      (isOpenEmbedding_openHandleLift T hk1 i h) (openHandleLift_preimage T hk1 i h)
      ((translate π h).comp (parallelDisc T hk1 i)) (fun s hs hs1 b => rfl)
      (fun a ⟨q, hq⟩ => smul_sphere_notMem T hk1 i i h h a (baseDisc k) ⟨q, hq⟩)
  refine ⟨Θ, hΘo, ?_, fun D hD => ?_⟩
  · rw [handleParallelChain, push_comp]
    exact hΘu
  obtain ⟨hc, hDc⟩ := hD Θ K hK hΘK
  refine hDc.trans (relativeClass_eq_of_sub_mem (A := coverBoundary U (2 * k + 1) T.map) hc
    ((Subcomplex.projection_mem_cycles _).2 (cocoreChain_mem T hk hk1 i h)) hΘcap)

omit [T2Space Y] [CompactSpace M] [Finite ι] in
theorem cocycle_apply_discs (hk : 2 ≤ k) (hk1 : 1 ≤ k) (i : ι) (h : π)
    (Θ : LefschetzDuality.Cochain ℤ (Cover U T.map) (k + 1))
    (hΘ : ∀ c ∈ supportedIn ℤ (range (openHandleLift T hk1 i h))ᶜ (k + 1), Θ c = 0)
    [Fintype ι] (s : ι ⊕ ι → π →₀ ℤ) :
    Θ (translateSum s fun t => push ℤ (handleDiscs T hk1 t) (k + 1) (discFilling k hk)) =
      s (.inr i) h⁻¹ * Θ (handleParallelChain T hk hk1 i h) := by
  classical
  have hM : ∀ (i' : ι) (g : π), Θ (push ℤ (translate π g) (k + 1)
      (push ℤ (meridianDisc T hk1 i') (k + 1) (discFilling k hk))) = 0 := by
    intro i' g
    rw [push_comp]
    exact hΘ _ (push_range_mem _ (fun v => smul_sphere_notMem T hk1 i i' h g _ v) _)
  have hP : ∀ (i' : ι) (g : π), ¬(i' = i ∧ g = h) → Θ (handleParallelChain T hk hk1 i' g) = 0 := by
    intro i' g hne
    rw [handleParallelChain, push_comp]
    refine hΘ _ (push_range_mem _ (fun v => ?_) _)
    rintro ⟨q, hq⟩
    change openHandleLift T hk1 i h q = g • handleLift T hk1 i' (v, baseDisc k) at hq
    rcases lt_or_eq_of_le (norm_handleDisc_le k v) with hv | hv
    · have h' : openHandleLift T hk1 i h q =
          openHandleLift T hk1 i' g ⟨(v, baseDisc k), hv⟩ := hq
      obtain ⟨h₁, h₂, -⟩ := openHandleLift_inj T hk1 h'
      exact hne ⟨h₁.symm, h₂.symm⟩
    · have : v ∈ range (sphereDisc k) := by
        rw [range_sphereDisc]
        exact hv
      obtain ⟨a, rfl⟩ := this
      exact smul_sphere_notMem T hk1 i i' h g a _ ⟨q, hq⟩
  unfold translateSum
  rw [map_sum, Fintype.sum_sum_type]
  have h₁ : ∑ i', Θ ((s (.inl i')).sum fun g m => m • push ℤ (translate π g⁻¹) (k + 1)
      (push ℤ (handleDiscs T hk1 (.inl i')) (k + 1) (discFilling k hk))) = 0 := by
    refine Finset.sum_eq_zero fun i' _ => ?_
    rw [map_finsuppSum]
    refine Finset.sum_eq_zero fun g _ => ?_
    dsimp only
    rw [map_zsmul]
    exact (congrArg (s (.inl i') g • ·) (hM i' g⁻¹)).trans (smul_zero _)
  have h₂ : ∑ i', Θ ((s (.inr i')).sum fun g m => m • push ℤ (translate π g⁻¹) (k + 1)
      (push ℤ (handleDiscs T hk1 (.inr i')) (k + 1) (discFilling k hk))) =
        s (.inr i) h⁻¹ * Θ (handleParallelChain T hk hk1 i h) := by
    have key : ∀ (i' : ι) (g : π), Θ (s (.inr i') g • push ℤ (translate π g⁻¹) (k + 1)
        (push ℤ (handleDiscs T hk1 (.inr i')) (k + 1) (discFilling k hk))) =
          s (.inr i') g * Θ (handleParallelChain T hk hk1 i' g⁻¹) := fun i' g => by
      rw [map_zsmul, smul_eq_mul]
      rfl
    have expand : ∀ i', Θ ((s (.inr i')).sum fun g m => m • push ℤ (translate π g⁻¹) (k + 1)
        (push ℤ (handleDiscs T hk1 (.inr i')) (k + 1) (discFilling k hk))) =
          ∑ g ∈ (s (.inr i')).support, s (.inr i') g * Θ (handleParallelChain T hk hk1 i' g⁻¹) := by
      intro i'
      rw [Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun g _ => key i' g
    rw [Finset.sum_congr rfl fun i' _ => expand i', Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single h⁻¹, inv_inv]
      · intro g _ hg
        rw [hP i g⁻¹, mul_zero]
        rintro ⟨-, hgh⟩
        exact hg (by rw [← hgh, inv_inv])
      · intro hn
        rw [Finsupp.notMem_support_iff.1 hn, zero_mul]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [hP i' g⁻¹ (fun h' => hi' h'.1), mul_zero]
    · exact fun hn => absurd (Finset.mem_univ i) hn
  rw [h₁, h₂, zero_add]

end Handles

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Fintype ι]
  [DecidableEq ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

local notation "π" => Multiplicative (Fin d → ℤ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Fintype ι] [DecidableEq ι] in
theorem complementPush_boundary (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (T : HandleTrace.{u} P.map ξ (baseTube f)) (hk1 : 1 ≤ k)
    (q : C(Cover U (offMap P.map (coreUnion f)), Cover U T.map))
    (hq : ∀ (c : Cover U (offMap P.map (coreUnion f))) (p : Cover U P.map),
      c.1.1.1 = p.1.1 → c.1.2 = p.1.2 → p.1.1 ∉ openCoreTubes (baseTube f) →
        q c = collarLift T (p, 1)) (t : ι ⊕ ι) :
    q.comp (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t)) =
      (handleDiscs T hk1 t).comp (sphereDisc k) := by
  refine ContinuousMap.ext fun a => ?_
  have key : ∀ (p : Cover U P.map), p = boundarySpheres f t a →
      p.1.1 ∉ openCoreTubes (baseTube f) →
        q (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t) a) =
          collarLift T (p, 1) := by
    rintro p rfl hn
    exact hq _ _ rfl rfl hn
  have hn : ∀ (i : ι) (s : HandleSphere (k + 1)) (v : EuclideanSpace ℝ (Fin (k + 1))),
      ‖v‖ = 1 → baseTube f i (s, v) ∉ openCoreTubes (baseTube f) := by
    intro i s v hv hm
    obtain ⟨j, b, hb, e⟩ := mem_iUnion.1 hm
    have h := (tube_eq_iff (baseTube f) (fun i =>
      (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding) hf.disjoint e).2
    rw [h] at hb
    exact (mem_ball_zero_iff.1 hb.2).ne hv
  rcases t with i | i
  · refine (key _ rfl (hn i _ _ (mem_sphere_zero_iff_norm.1 a.2))).trans ?_
    exact (handleLift_sphere T hk1 i (basePoint k) (sphereDisc k a)).symm
  · refine (key _ rfl (hn i _ _ (mem_sphere_zero_iff_norm.1 (basePoint k).2))).trans ?_
    exact (handleLift_sphere T hk1 i a (baseDisc k)).symm

omit [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem kernelClass_of_mem_relations (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f)
    (T : HandleTrace.{u} P.map ξ (baseTube f))
    (x : ι ⊕ ι → Λ) (hx : x ∈ hf.relations) :
    ∃ y : Homology ℤ (Cover U T.map) (k + 1),
      (inducedMap ℤ (Cover.map U T.map)).homologyMap (k + 1) y = 0 ∧
        ∀ (μ : FundamentalFamily (coverBoundary U (2 * k + 1) T.map) (2 * k + 1))
          (ψ : compactCocycles ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1))
          (c : (singularComplex ℤ (Cover U T.map)).cycles (k + 1)),
          (singularComplex ℤ (Cover U T.map)).cycleClass c.1 c.2 = y → IsDualClass μ ψ y →
            Even (ψ.1 c.1 - (OrientedGroupRing.toGroupRing
              (∑ i, star (x (.inl i)) * x (.inr i) : Λ)).coeff 1) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have : T2Space (Cover U T.map) := t2Space_coverTotal T.map
  obtain ⟨q, hqs, hqr, hqc⟩ := exists_complementPush P f hf T
  obtain ⟨s, hs⟩ : ∃ s : ι ⊕ ι → π →₀ ℤ,
      s = fun t => (OrientedGroupRing.toGroupRing (x t)).coeff := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := exists_chain_of_relation x
    (fun t => liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t))
    ((mem_relationsOff (C := coreUnion f) (g := boundarySpheres f) (h := hf.boundary_notMem)
      x).1 hx)
  rw [← hs] at hC
  obtain ⟨E, hE⟩ : ∃ E : Chains ℤ (Cover U T.map) (k + 1), E = push ℤ q (k + 1) C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Chains ℤ (Cover U T.map) (k + 1),
      W = translateSum s fun t => push ℤ (handleDiscs T hk1 t) (k + 1) (discFilling k hk) := ⟨_, rfl⟩
  have hEb : boundary ℤ k E = boundary ℤ k W := by
    rw [hE, ← push_boundary, hC, push_translateSum q hqs, hW, boundary_translateSum]
    refine congrArg (translateSum s) (funext fun t => ?_)
    rw [push_comp, complementPush_boundary P f hf T hk1 q hqc t, ← push_boundary,
      boundary_discFilling, push_comp]
  have hy0c : E - W ∈ (singularComplex ℤ (Cover U T.map)).cycles (k + 1) := by
    change boundary ℤ k (E - W) = 0
    rw [map_sub, hEb, sub_self]
  obtain ⟨incl, hincl⟩ : ∃ incl : C(Cover U P.map, Cover U T.map),
      ∀ p, incl p = collarLift T (p, 0) :=
    ⟨(collarLift T).comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)), fun _ => rfl⟩
  have hinclm : (Cover.map U T.map).comp incl = Cover.map U P.map :=
    ContinuousMap.ext fun p => by
      change (incl p).1.2 = p.1.2
      rw [hincl]
      exact collarTrack_zero T p
  have hsurj := surjective_homology_coverMap_odd hk1 hX P (k + 1) k (by omega)
  obtain ⟨m, hm⟩ := hsurj (Homology.map ℤ (Cover.map U T.map) (k + 1)
    ((singularComplex ℤ (Cover U T.map)).cycleClass _ hy0c))
  obtain ⟨mc, hmc, hme⟩ := (singularComplex ℤ (Cover U P.map)).exists_representative (k + 1) m
  have himc : push ℤ incl (k + 1) mc ∈ (singularComplex ℤ (Cover U T.map)).cycles (k + 1) :=
    (inducedMap ℤ incl).maps_cycles hmc
  have hyc : E - W - push ℤ incl (k + 1) mc ∈
      (singularComplex ℤ (Cover U T.map)).cycles (k + 1) := sub_mem hy0c himc
  refine ⟨(singularComplex ℤ (Cover U T.map)).cycleClass _ hyc, ?_, fun μ ψ c hc hdual => ?_⟩
  · have h₂ : Homology.map ℤ incl (k + 1) m =
        (singularComplex ℤ (Cover U T.map)).cycleClass _ himc := by
      rw [← hme]
      exact (inducedMap ℤ incl).homologyMap_cycleClass hmc
    have h₁ : (singularComplex ℤ (Cover U T.map)).cycleClass _ hyc =
        (singularComplex ℤ (Cover U T.map)).cycleClass _ hy0c -
          Homology.map ℤ incl (k + 1) m := by
      rw [h₂]
      exact map_sub ((singularComplex ℤ (Cover U T.map)).boundariesInCycles (k + 1)).mkQ
        ⟨_, hy0c⟩ ⟨_, himc⟩
    change Homology.map ℤ (Cover.map U T.map) (k + 1) _ = 0
    rw [h₁, map_sub, ← hm, sub_eq_zero]
    have h₃ := LinearMap.congr_fun (Homology.map_comp ℤ incl (Cover.map U T.map) (k + 1)) m
    rw [hinclm] at h₃
    exact h₃
  obtain ⟨yc, hyc'⟩ : ∃ yc, yc = E - W - push ℤ incl (k + 1) mc := ⟨_, rfl⟩
  have hycc : yc ∈ (singularComplex ℤ (Cover U T.map)).cycles (k + 1) := hyc' ▸ hyc
  have hcls : (singularComplex ℤ (Cover U T.map)).cycleClass _ hyc =
      (singularComplex ℤ (Cover U T.map)).cycleClass yc hycc := by
    subst hyc'
    rfl
  rw [hcls] at hc hdual
  have hψc : ψ.1 c.1 = ψ.1 yc := by
    obtain ⟨v, hv⟩ := ((singularComplex ℤ (Cover U T.map)).cycleClass_eq_iff c.2 hycc).1 hc
    have h0 : ψ.1 (boundary ℤ (k + 1) v) = 0 :=
      LinearMap.congr_fun (show coboundary ℤ (k + 1) ψ.1 = 0 from LinearMap.mem_ker.1 ψ.2.2) v
    exact sub_eq_zero.1
      (((congrArg ψ.1 hv).trans (map_sub ψ.1 c.1 yc)).symm.trans h0)
  have hEB : E ∈ supportedIn ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1) := by
    rw [hE]
    refine push_range_mem q (fun c => ?_) C
    obtain ⟨p, hp, e⟩ := hqr c
    rw [e]
    exact collarLift_one_mem T p hp
  have hmB : push ℤ incl (k + 1) mc ∈
      supportedIn ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1) := by
    refine push_range_mem incl (fun p => ?_) mc
    rw [hincl]
    exact collarLift_zero_mem T p
  choose Θ hΘo hΘu hΘD using fun (i : ι) (h : π) => exists_cocycle_of_handle T hk hk1 μ i h
  obtain ⟨κ, hκ⟩ : ∃ κ : ι → π → relCycleSub (coverBoundary U (2 * k + 1) T.map) k,
      ∀ i h, (κ i h).1 = cocoreChain T hk hk1 i h :=
    ⟨fun i h => ⟨_, cocoreChain_mem T hk hk1 i h⟩, fun _ _ => rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : relCycleSub (coverBoundary U (2 * k + 1) T.map) k,
      V = ∑ i, (s (.inl i)).sum fun g n => n • κ i g⁻¹ := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : compactCocycles ℤ (∅ : Set (Cover U T.map)) (k + 1),
      Ψ = ∑ i, (s (.inl i)).sum fun g n => n • Θ i g⁻¹ := ⟨_, rfl⟩
  have hVc : V.1 = ∑ i, (s (.inl i)).sum fun g n => n • cocoreChain T hk hk1 i g⁻¹ := by
    rw [hV, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coe_finsupp_zsmul]
    simp only [hκ]
  have hyV : yc + V.1 ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔
      supportedIn ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1) := by
    have hWV : W - V.1 ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔
        supportedIn ℤ (coverBoundary U (2 * k + 1) T.map) (k + 1) := by
      rw [hW, hVc]
      unfold translateSum
      rw [Fintype.sum_sum_type, add_sub_right_comm, ← Finset.sum_sub_distrib]
      refine add_mem (Submodule.sum_mem _ fun i _ => ?_) (Submodule.sum_mem _ fun i _ => ?_)
      · rw [← Finsupp.sum_sub]
        refine Submodule.sum_mem _ fun g _ => ?_
        dsimp only
        rw [← smul_sub]
        exact Submodule.smul_mem _ _ (meridian_sub_cocore T hk hk1 i g⁻¹)
      · refine Submodule.sum_mem _ fun g _ => ?_
        dsimp only
        exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (handleParallelChain_mem T hk hk1 i g⁻¹))
    have e : yc + V.1 = E - push ℤ incl (k + 1) mc - (W - V.1) := by
      rw [hyc']
      abel
    rw [e]
    exact sub_mem (sub_mem (Submodule.mem_sup_right hEB) (Submodule.mem_sup_right hmB)) hWV
  have hψy : ψ.1 yc = -Ψ.1 yc := by
    refine eval_of_dual (isCollaredManifold_coverTotal T) μ ψ yc hycc hdual V hyV Ψ
      fun D hD => ?_
    have h₁ : ∀ i, D (compactClass ℤ ((s (.inl i)).sum fun g n => n • Θ i g⁻¹)) =
        relCl (coverBoundary U (2 * k + 1) T.map) k
          ((s (.inl i)).sum fun g n => n • κ i g⁻¹) := by
      intro i
      refine map_finsupp_zsmul_eq (D.toLinearMap ∘ₗ compactClass ℤ)
        (relCl (coverBoundary U (2 * k + 1) T.map) k) (Θ i) (κ i) (fun h => ?_) _ (·⁻¹)
      have e : κ i h = ⟨cocoreChain T hk hk1 i h, cocoreChain_mem T hk hk1 i h⟩ :=
        Subtype.ext (hκ i h)
      rw [e]
      exact hΘD i h D hD
    rw [hΨ, hV, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => h₁ i
  have hyc0 : ∀ (i : ι) (h : π), (Θ i h).1 yc = -(s (.inr i) h⁻¹ * (Θ i h).1
      (handleParallelChain T hk hk1 i h)) := by
    intro i h
    have hE0 : (Θ i h).1 E = 0 := by
      refine hΘo i h _ ?_
      rw [hE]
      refine push_range_mem q (fun c => ?_) C
      obtain ⟨p, -, e⟩ := hqr c
      rw [e]
      exact collarLift_notMem T hk1 i h p 1
    have hm0 : (Θ i h).1 (push ℤ incl (k + 1) mc) = 0 := by
      refine hΘo i h _ (push_range_mem incl (fun p => ?_) mc)
      rw [hincl]
      exact collarLift_notMem T hk1 i h p 0
    have hW0 := cocycle_apply_discs T hk hk1 i h (Θ i h).1 (hΘo i h) s
    rw [← hW] at hW0
    rw [hyc', map_sub, map_sub, hE0, hm0, hW0, zero_sub, sub_zero]
  have hfinal : ψ.1 c.1 = ∑ i, (s (.inl i)).sum fun g n =>
      n * (s (.inr i) g * (Θ i g⁻¹).1 (handleParallelChain T hk hk1 i g⁻¹)) := by
    rw [hψc, hψy]
    have h : Ψ.1 yc = ∑ i, (s (.inl i)).sum fun g n => n * (Θ i g⁻¹).1 yc := by
      obtain ⟨ev, hev⟩ : ∃ ev : compactCocycles ℤ (∅ : Set (Cover U T.map)) (k + 1) →ₗ[ℤ] ℤ,
          ∀ φ, ev φ = φ.1 yc :=
        ⟨(LinearMap.applyₗ yc).comp
          (compactCocycles ℤ (∅ : Set (Cover U T.map)) (k + 1)).subtype, fun _ => rfl⟩
      rw [← hev, hΨ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun g _ => ?_
      rw [map_zsmul, smul_eq_mul, hev]
    rw [h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hyc0, inv_inv, mul_neg, neg_neg]
  have hcoeff : (OrientedGroupRing.toGroupRing
      (∑ i, star (x (.inl i)) * x (.inr i) : Λ)).coeff 1 =
      ∑ i, (s (.inl i)).sum fun g n => n * s (.inr i) g := by
    rw [map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs]
    exact coeff_star_mul_one _ _
  rw [hfinal, hcoeff, ← Finset.sum_sub_distrib]
  refine Finset.even_sum _ fun i _ => ?_
  rw [← Finsupp.sum_sub]
  refine Finset.even_sum _ fun g _ => ?_
  dsimp only
  rcases hΘu i g⁻¹ with h | h
  · rw [h, mul_one, sub_self]
    exact Even.zero
  · rw [h]
    exact ⟨-(s (.inl i) g * s (.inr i) g), by ring⟩

end Novikov.WallSurgery.Odd
