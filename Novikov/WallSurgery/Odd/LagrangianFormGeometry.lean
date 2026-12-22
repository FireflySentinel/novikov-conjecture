module

public import Novikov.WallSurgery.Odd.LagrangianFormLocal

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Even (UniversalCover Cover sphereSign Orientation)

universe u v

section Exterior

variable {d m : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * (m + 2) + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Finite ι]

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ
  (m + 2) z) (f : ι → FramedTube U P.map (m + 2))

def exteriorRim : Set ((removedTubes P f)ᶜ : Set P.manifold) :=
  Subtype.val ⁻¹' ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold ∪
    ⋃ i, tubeInBase P f i '' (univ ×ˢ sphere 0 1))

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [Finite ι] in
theorem exists_exterior_boundary [Nonempty ι] (hf : P.IsTubeSystem f) [Fintype ι] :
    ∃ (z0 : Chains ℤ ((removedTubes P f)ᶜ : Set P.manifold) (2 * (m + 2) + 1))
      (τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)))
      (e : Chains ℤ P.manifold (2 * (m + 2)))
      (τi : ι → Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2))),
      IsCollaredManifold (2 * (m + 2)) (exteriorRim P f) ∧
      IsFundamentalChain (exteriorRim P f) (2 * (m + 2)) z0 ∧
      IsFundamentalChain (∅ : Set (TubeTorus (m + 2))) (2 * m + 3) τ ∧
      (∀ i, ∃ w, boundary ℤ (2 * (m + 2)) w = τi i - τ) ∧
      e ∈ supportedIn ℤ ((manifoldModel (2 * (m + 2) + 1)).boundary P.manifold) (2 * (m + 2)) ∧
      push ℤ (inclusion ((removedTubes P f)ᶜ : Set P.manifold)) (2 * (m + 2))
          (boundary ℤ (2 * (m + 2)) z0) =
        e + ∑ i, push ℤ ((tubeInBase P f i).comp (torusIncl (m + 2))) (2 * (m + 2)) (τi i) := by
  classical
  have := Novikov.HomotopySphere.small_of_secondCountable P.manifold
  let N := Shrink.{0} P.manifold
  let : TopologicalSpace N := TopologicalSpace.induced (equivShrink P.manifold).symm inferInstance
  let c : N ≃ₜ P.manifold := (equivShrink P.manifold).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space N := c.symm.t2Space
  have : CompactSpace N := c.symm.compactSpace
  set cs : C(P.manifold, N) := (c.symm : C(P.manifold, N)) with hcs
  set bdM := (manifoldModel (2 * (m + 2) + 1)).boundary P.manifold with hbdM
  set g := fun i => tubeInBase P f i with hg
  set g' : ι → C(HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)), N) :=
    fun i => cs.comp (g i) with hg'
  have hemb : ∀ i, IsSmoothOpenEmbedding (tubeModel (m + 2 + 1) (m + 2))
      (manifoldModel (2 * (m + 2) + 1)) (g i) := fun i => (hf.framed i).isSmoothOpenEmbedding
  have hgo' : ∀ i, IsOpenEmbedding (g' i) := fun i =>
    c.symm.isOpenEmbedding.comp (hemb i).isOpenEmbedding
  have hdisj0 : Pairwise (Disjoint on fun i => range (g i)) := fun i j hij => hf.disjoint hij
  have hdisj : Pairwise (Disjoint on fun i => range (g' i)) := fun i j hij => by
    change Disjoint (range (c.symm ∘ g i)) (range (c.symm ∘ g j))
    rw [range_comp, range_comp]
    exact (disjoint_image_iff c.symm.injective).2 (hdisj0 hij)
  have hint : ∀ i p, g i p ∉ bdM := fun i p =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 ((hf.framed i).isInteriorPoint p)
  set D' : Set N := c ⁻¹' bdM with hD'
  have hgD : ∀ i, Disjoint (range (g' i)) D' := fun i => Set.disjoint_left.2 fun y hy hyD => by
    obtain ⟨p, rfl⟩ := hy
    have : c (c.symm (g i p)) ∈ bdM := hyD
    rw [c.apply_symm_apply] at this
    exact hint i p this
  have hcol : IsCollaredManifold (2 * (m + 2)) bdM := by
    obtain ⟨B, ⟨β⟩⟩ := Novikov.WallSurgery.Normal.exists_boundaryManifold P.manifold
    rw [hbdM, ← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  have hY : IsCollaredManifold (2 * (m + 2)) D' := isCollaredManifold_preimage c hcol
  set zM : Chains ℤ P.manifold (2 * (m + 2) + 1) :=
    push ℤ (Novikov.WallSurgery.Even.Cover.base U P.map) (2 * (m + 2) + 1) P.degreeOne.chain
    with hzM
  have hfund : IsFundamentalChain bdM (2 * (m + 2)) zM :=
    isFundamentalChain_base_chain P (by omega)
  set z' : Chains ℤ N (2 * (m + 2) + 1) := push ℤ cs (2 * (m + 2) + 1) zM with hz'
  have himage : c.symm '' bdM = D' := c.toEquiv.symm.image_eq_preimage_symm bdM
  have hz'f : IsFundamentalChain D' (2 * (m + 2)) z' := by
    rw [← himage]
    exact isFundamentalChain_push_homeomorph c.symm hfund
  obtain ⟨hcol', z0', hz0', hloc⟩ := exists_tubeExterior g' hY hz'f hgo' hdisj hgD
  have hmemE : ∀ x : P.manifold, x ∈ (removedTubes P f)ᶜ ↔ c.symm x ∈ tubeExterior g' := by
    intro x
    refine not_congr ?_
    change x ∈ ⋃ i, g i '' (univ ×ˢ ball 0 1) ↔ c.symm x ∈ ⋃ i, g' i '' (univ ×ˢ ball 0 1)
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, c.symm.injective h⟩
  let H : ((removedTubes P f)ᶜ : Set P.manifold) ≃ₜ tubeExterior g' := c.symm.subtype hmemE
  set A' := exteriorBoundary D' g' with hA'
  have hrim : exteriorRim P f = H ⁻¹' A' := by
    ext x
    change x.1 ∈ bdM ∨ x.1 ∈ ⋃ i, g i '' (univ ×ˢ sphere 0 1) ↔
      c (c.symm x.1) ∈ bdM ∨ c.symm x.1 ∈ ⋃ i, g' i '' (univ ×ˢ sphere 0 1)
    rw [c.apply_symm_apply]
    refine or_congr_right ?_
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, congrArg c.symm h⟩
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, c.symm.injective h⟩
  have hcolM : IsCollaredManifold (2 * (m + 2)) (exteriorRim P f) := by
    rw [hrim]
    exact isCollaredManifold_preimage H hcol'
  set z0 := push ℤ (H.symm : C(tubeExterior g', ((removedTubes P f)ᶜ : Set P.manifold)))
    (2 * (m + 2) + 1) z0' with hz0def
  have hz0 : IsFundamentalChain (exteriorRim P f) (2 * (m + 2)) z0 := by
    have h := isFundamentalChain_push_homeomorph H.symm hz0'
    rwa [H.image_symm, ← hrim] at h
  have hA'c : IsClosed A' := hcol'.exists_collar.2
  obtain ⟨edge, hedge⟩ : ∃ edge : Chains ℤ A' (2 * (m + 2)),
      push ℤ (inclusion A') (2 * (m + 2)) edge = boundary ℤ (2 * (m + 2)) z0' := by
    have h := hz0'.boundary_mem
    rw [← range_push_inclusion] at h
    exact h
  have hedge0 : boundary ℤ (2 * m + 3) edge = 0 := by
    apply injective_push ℤ (inclusion A') Subtype.val_injective (2 * m + 3)
    rw [map_zero, push_boundary, show push ℤ (inclusion A') (2 * m + 3 + 1) edge =
      boundary ℤ (2 * m + 3 + 1) z0' from hedge]
    exact (singularComplex ℤ (tubeExterior g')).d_sq (2 * m + 3) z0'
  have hsph : ∀ b : HandleSphere (m + 2 + 1), ‖(b : EuclideanSpace ℝ (Fin (m + 2 + 1)))‖ = 1 :=
    fun b => mem_sphere_zero_iff_norm.1 b.2
  have htE : ∀ (i : ι) (p : TubeTorus (m + 2)), g' i (torusIncl (m + 2) p) ∈ tubeExterior g' := by
    intro i p h
    have h' := (mem_tubeRegion_apply g' (fun j => (hgo' j).injective) hdisj i _).1 h
    exact (mem_ball_zero_iff.1 h').ne (hsph p.2)
  have htA : ∀ (i : ι) (p : TubeTorus (m + 2)),
      (⟨g' i (torusIncl (m + 2) p), htE i p⟩ : tubeExterior g') ∈ A' := by
    intro i p
    refine Or.inr ?_
    exact (mem_tubeRegion_apply g' (fun j => (hgo' j).injective) hdisj i _).2 p.2.2
  let t : ι → C(TubeTorus (m + 2), A') := fun i =>
    ⟨fun p => ⟨⟨g' i (torusIncl (m + 2) p), htE i p⟩, htA i p⟩,
      (((g' i).continuous.comp (torusIncl (m + 2)).continuous).subtype_mk _).subtype_mk _⟩
  have htval : ∀ i p, (t i p).1.1 = g' i (torusIncl (m + 2) p) := fun _ _ => rfl
  have htinj : ∀ i, Injective (t i) := by
    intro i p q h
    have h' : g' i (torusIncl (m + 2) p) = g' i (torusIncl (m + 2) q) :=
      congrArg (fun a : A' => a.1.1) h
    have h'' := (hgo' i).injective h'
    exact Prod.ext
      (congrArg (fun q : HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)) => q.1) h'')
      (Subtype.ext (congrArg
        (fun q : HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)) => q.2) h''))
  have htrange : ∀ i, range (t i) =
      {x : A' | x.1.1 ∈ g' i '' (univ ×ˢ ball 0 2)} := by
    intro i
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨torusIncl (m + 2) p, ⟨mem_univ _, ?_⟩, rfl⟩
      exact mem_ball_zero_iff.2 (by
        change ‖(p.2 : EuclideanSpace ℝ (Fin (m + 2 + 1)))‖ < 2
        rw [hsph]
        norm_num)
    · rintro ⟨⟨s, v⟩, ⟨-, hv⟩, h⟩
      rcases x.2 with hx | hx
      · exact (Set.disjoint_left.1 (hgD i) ⟨(s, v), h⟩ hx).elim
      · obtain ⟨j, ⟨s', v'⟩, ⟨-, hv'⟩, h'⟩ := mem_iUnion.1 hx
        have hij : j = i := by
          by_contra hne
          exact (hdisj hne).le_bot ⟨⟨(s', v'), h'⟩, ⟨(s, v), h⟩⟩
        subst hij
        have e := (hgo' j).injective (h'.trans h.symm)
        have e2 : v' = v :=
          congrArg (fun q : HandleSphere (m + 2 + 1) × EuclideanSpace ℝ (Fin (m + 2 + 1)) => q.2) e
        have hv1 : v ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1 := e2 ▸ hv'
        refine ⟨(s, ⟨v, hv1⟩), Subtype.ext (Subtype.ext ?_)⟩
        exact h
  have htc : ∀ i, IsClosedEmbedding (t i) := fun i =>
    (t i).continuous.isClosedEmbedding (htinj i)
  have hto : ∀ i, IsOpenEmbedding (t i) := fun i => by
    refine ⟨(htc i).isEmbedding, ?_⟩
    rw [htrange]
    exact ((hgo' i).isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  set W : Option ι → Set A' := fun j => j.elim (⋃ i, range (t i))ᶜ fun i => range (t i) with hW
  have hWc : ∀ j, IsClopen (W j) := by
    rintro (_ | i)
    · exact (IsClopen.compl ⟨isClosed_iUnion_of_finite fun i => (htc i).isClosed_range,
        isOpen_iUnion fun i => (hto i).isOpen_range⟩)
    · exact ⟨(htc i).isClosed_range, (hto i).isOpen_range⟩
  have htd : ∀ i j, i ≠ j → Disjoint (range (t i)) (range (t j)) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    have h : g' j (torusIncl (m + 2) q) = g' i (torusIncl (m + 2) p) :=
      congrArg (fun a : A' => a.1.1) hq
    exact (hdisj hij).le_bot ⟨mem_range_self _, ⟨_, h⟩⟩
  have hWd : Pairwise (Disjoint on W) := by
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · exact disjoint_compl_left.mono_right (subset_iUnion (fun i => range (t i)) j)
    · exact disjoint_compl_right.mono_left (subset_iUnion (fun i => range (t i)) i)
    · exact htd i j fun h => hij (h ▸ rfl)
  have hWu : ⋃ j, W j = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ ⋃ i, range (t i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  set cpc : Option ι → Chains ℤ A' (2 * (m + 2)) :=
    fun j => pieceProjection (W j) (2 * (m + 2)) edge with hcpc
  have hsum : ∑ j, cpc j = edge := sum_pieceProjection W hWd hWu _ edge
  have hτex : ∀ i, ∃ τ : Chains ℤ (TubeTorus (m + 2)) (2 * (m + 2)),
      push ℤ (t i) (2 * (m + 2)) τ = cpc (some i) := by
    intro i
    have h : cpc (some i) ∈ supportedIn ℤ (range (t i)) (2 * (m + 2)) :=
      pieceProjection_mem (hWc (some i)) _ edge
    rw [← range_push_inclusion] at h
    obtain ⟨c2, hc2⟩ := h
    let h1 : TubeTorus (m + 2) ≃ₜ range (t i) := (htc i).isEmbedding.toHomeomorph
    refine ⟨push ℤ (h1.symm : C(range (t i), TubeTorus (m + 2))) (2 * (m + 2)) c2, ?_⟩
    have e : (t i).comp (h1.symm : C(range (t i), TubeTorus (m + 2))) = inclusion (range (t i)) :=
      ContinuousMap.ext fun y => congrArg Subtype.val (h1.apply_symm_apply y)
    rw [push_comp, e]
    exact hc2
  choose τi hτi using hτex
  have hτcyc : ∀ i, boundary ℤ (2 * m + 3) (τi i) = 0 := by
    intro i
    apply injective_push ℤ (t i) (htinj i) (2 * m + 3)
    rw [map_zero, push_boundary,
      show push ℤ (t i) (2 * m + 3 + 1) (τi i) = cpc (some i) from hτi i]
    change boundary ℤ (2 * m + 3) (pieceProjection (W (some i)) (2 * m + 3 + 1) edge) = 0
    rw [boundary_pieceProjection (hWc (some i)), hedge0, map_zero]
  have hlocal : ∀ p : TubeTorus (m + 2), ∃ (κ : ℤ) (χ : C(Fin (2 * (m + 2)) → ℝ, TubeTorus (m + 2))),
      κ * κ = 1 ∧ IsOpenEmbedding χ ∧ χ 0 = p ∧
        ∀ i, τi i - κ • germChain χ ∈ pointBoundaries p (2 * m + 3) := by
    intro p
    obtain ⟨κ, χ, hκ, hχ, hχ0, h⟩ := exists_torus_germ hf c z0' hz0' hA'c hloc edge hedge p
    refine ⟨κ, χ, hκ, hχ, hχ0, fun i => h i (t i) (hto i) (htval i) (τi i) ?_⟩
    have hsplit : edge = cpc (some i) + ∑ j ∈ Finset.univ.erase (some i), cpc j := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ _), hsum]
    have e : edge - push ℤ (t i) (2 * m + 3 + 1) (τi i) =
        ∑ j ∈ Finset.univ.erase (some i), cpc j := by
      rw [show push ℤ (t i) (2 * m + 3 + 1) (τi i) = cpc (some i) from hτi i]
      exact sub_eq_iff_eq_add'.2 hsplit
    refine e ▸ Submodule.sum_mem _ fun j hj => ?_
    refine supportedComplex_mono (A := W j) ?_ _ (pieceProjection_mem (hWc j) _ edge)
    exact subset_compl_iff_disjoint_right.2 (hWd (Finset.ne_of_mem_erase hj))
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨z0, τi i0, push ℤ ((c : C(N, P.manifold)).comp
    ((inclusion (tubeExterior g')).comp (inclusion A'))) (2 * (m + 2)) (cpc none), τi,
    hcolM, hz0, ⟨?_, fun p _ => ?_⟩, fun i => ?_, ?_, ?_⟩
  · rw [show boundary ℤ (2 * m + 3) (τi i0) = 0 from hτcyc i0]
    exact zero_mem _
  · obtain ⟨κ, χ, hκ, hχ, hχ0, h⟩ := hlocal p
    have hm : MapsTo χ ({0}ᶜ : Set (Fin (2 * (m + 2)) → ℝ)) ({p}ᶜ : Set (TubeTorus (m + 2))) :=
      fun y hy e => hy (hχ.injective (e.trans hχ0.symm))
    have hχb : boundary ℤ (2 * m + 3) (germChain χ) ∈
        supportedIn ℤ ({p}ᶜ : Set (TubeTorus (m + 2))) (2 * m + 3) := boundary_germChain χ hm
    have hτb : boundary ℤ (2 * m + 3) (τi i0) ∈
        supportedIn ℤ ({p}ᶜ : Set (TubeTorus (m + 2))) (2 * m + 3) := by
      rw [hτcyc i0]
      exact zero_mem _
    have hcls := relativeClass_eq_of_mem_pointBoundaries κ hτb hχb (h i0)
    have hbij := bijective_relativeMap_embedding χ hχ p hχ0 hm
    set E := (LinearEquiv.ofBijective _ hbij).symm.trans
      (RealLocalHomology.Cycles.topEquiv (2 * m + 3 + 1)) with hE
    have hEc : E (chartClass χ p hm) = 1 := by
      have e : (LinearEquiv.ofBijective _ hbij).symm (chartClass χ p hm) =
          localStandardClass (2 * m + 3 + 1) :=
        (LinearEquiv.ofBijective _ hbij).symm_apply_apply _
      refine (congrArg (RealLocalHomology.Cycles.topEquiv (2 * m + 3 + 1)) e).trans ?_
      exact LinearEquiv.apply_symm_apply _ _
    refine ⟨(supportedComplex ℤ ({p}ᶜ : Set (TubeTorus (m + 2)))).projection_mem_cycles.2 hτb,
      E.trans (LinearEquiv.smulOfUnit (R := ℤ) (Units.mkOfMulEqOne κ κ hκ)), ?_⟩
    have hrc : relativeClass (τi i0) hτb = κ • chartClass χ p hm := by
      rw [hcls, ← germClass_eq_relativeClass χ hm]
      rfl
    change κ • E (relativeClass (τi i0) hτb) = 1
    rw [hrc, map_zsmul, hEc, smul_eq_mul, smul_eq_mul, mul_one, hκ]
  · set a0 : HandleSphere (m + 2 + 1) := basePoint (m + 2) with ha0
    set p0 : TubeTorus (m + 2) := (a0, a0) with hp0
    obtain ⟨κ, χ, -, -, -, h⟩ := hlocal p0
    have hd : τi i - τi i0 ∈ pointBoundaries p0 (2 * m + 3) := by
      have e : τi i - τi i0 = (τi i - κ • germChain χ) - (τi i0 - κ • germChain χ) := by abel
      rw [e]
      exact sub_mem (h i) (h i0)
    have hcyc : τi i - τi i0 ∈
        (singularComplex ℤ (TubeTorus (m + 2))).cycles (2 * m + 3 + 1) := by
      change boundary ℤ (2 * m + 3) (τi i - τi i0) = 0
      rw [map_sub, hτcyc, hτcyc, sub_self]
    let := torusChartedSpace (m + 2)
    have := Novikov.HomotopySphere.EvenSurgery.simplyConnectedSpace_prod_sphere m
    have h0 : (singularComplex ℤ (TubeTorus (m + 2))).cycleClass _ hcyc = 0 := by
      refine eq_zero_of_localRestriction_eq_zero (d := 2 * (m + 2)) _ p0 ?_
      have hb : boundary ℤ (2 * m + 3) (τi i - τi i0) ∈
          supportedIn ℤ ({p0}ᶜ : Set (TubeTorus (m + 2))) (2 * m + 3) := by
        rw [show boundary ℤ (2 * m + 3) (τi i - τi i0) = 0 from hcyc]
        exact zero_mem _
      refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
      exact (relativeClass_eq_zero_iff hb).2 hd
    obtain ⟨w, hw⟩ := ((singularComplex ℤ (TubeTorus (m + 2))).cycleClass_eq_zero_iff hcyc).1 h0
    exact ⟨w, hw⟩
  · have h : cpc none ∈ supportedIn ℤ (W none) (2 * (m + 2)) :=
      pieceProjection_mem (hWc none) _ edge
    refine push_supportedIn ℤ _ (A := W none) (fun x hx => ?_) _ h
    change c x.1.1 ∈ bdM
    rcases x.2 with hD | hT
    · exact hD
    · obtain ⟨i, ⟨s, v⟩, ⟨-, hv⟩, e⟩ := mem_iUnion.1 hT
      exact (hx (mem_iUnion.2 ⟨i, (s, ⟨v, hv⟩), Subtype.ext (Subtype.ext e)⟩)).elim
  · set val : C(A', P.manifold) := (c : C(N, P.manifold)).comp
      ((inclusion (tubeExterior g')).comp (inclusion A')) with hval
    have h1 : push ℤ (inclusion ((removedTubes P f)ᶜ : Set P.manifold)) (2 * (m + 2))
        (boundary ℤ (2 * (m + 2)) z0) = push ℤ val (2 * (m + 2)) edge := by
      rw [hz0def, ← push_boundary, ← hedge, push_comp, push_comp]
      exact congrArg (fun F : C(A', P.manifold) => push ℤ F (2 * (m + 2)) edge)
        (ContinuousMap.ext fun _ => rfl)
    rw [h1]
    conv_lhs => rw [← hsum]
    rw [map_sum, Fintype.sum_option]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    have e : val.comp (t i) = (g i).comp (torusIncl (m + 2)) :=
      ContinuousMap.ext fun p => c.apply_symm_apply _
    rw [← hτi i, push_comp, e]

end Exterior

end Novikov.WallSurgery.Odd
