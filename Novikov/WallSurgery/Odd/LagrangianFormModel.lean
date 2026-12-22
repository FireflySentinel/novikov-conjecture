module

public import Novikov.WallSurgery.Odd.LagrangianSetup
public import Novikov.WallSurgery.Odd.LagrangianComplement
public import Novikov.WallSurgery.Odd.LagrangianFormTorus
public import Novikov.WallSurgery.Odd.LagrangianTotal
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Odd.TubeChart
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.BoundaryClass
public import Novikov.HomotopySphere.RelativeFundamentalChain
public import Novikov.StableHomeomorphism.End.Acyclic.Orientation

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

section Transport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem isCollaredManifold_preimage (h : X ≃ₜ Y) {B : Set Y} {n : ℕ}
    (hB : IsCollaredManifold n B) : IsCollaredManifold n (h ⁻¹' B) := by
  obtain ⟨c, hc, h0, ho⟩ := hB.collar
  obtain ⟨csI⟩ := hB.interiorCharts
  obtain ⟨csB⟩ := hB.boundaryCharts
  let eB : (h ⁻¹' B : Set X) ≃ₜ B := h.subtype fun _ => Iff.rfl
  let eI : ((h ⁻¹' B)ᶜ : Set X) ≃ₜ (Bᶜ : Set Y) := h.subtype fun _ => Iff.rfl
  set e := eB.prodCongr (Homeomorph.refl unitInterval) with he
  refine ⟨⟨fun p => h.symm (c (e p)), ?_, fun a => ?_, ?_⟩, ⟨chartedSpaceOfHomeomorph eI⟩,
    ⟨chartedSpaceOfHomeomorph eB⟩⟩
  · exact h.symm.isClosedEmbedding.comp (hc.comp e.isClosedEmbedding)
  · change h.symm (c (eB a, 0)) = a.1
    rw [h0]
    exact h.symm_apply_apply a.1
  · have e1 : (fun p => h.symm (c (e p))) '' {p | (p.2 : ℝ) < 1} =
        h.symm '' (c '' {p | (p.2 : ℝ) < 1}) := by
      rw [image_image]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨e p, hp, rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨e.symm p, hp, ?_⟩
        change h.symm (c (e (e.symm p))) = _
        rw [e.apply_symm_apply]
    rw [e1]
    exact h.symm.isOpenMap _ ho

theorem isFundamentalChain_push_homeomorph (h : X ≃ₜ Y) {B : Set X} {n : ℕ}
    {c : Chains ℤ X (n + 1)} (hc : IsFundamentalChain B n c) :
    IsFundamentalChain (h '' B) n (push ℤ (h : C(X, Y)) (n + 1) c) := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [← push_boundary]
    exact push_supportedIn ℤ (h : C(X, Y)) (mapsTo_image _ _) _ hc.boundary_mem
  · have hx : h.symm y ∉ B := fun hm => hy ⟨_, hm, h.apply_symm_apply y⟩
    have := Novikov.HomotopySphere.EvenSurgery.isLocalGenerator_push_homeomorph h (n + 1) (h.symm y) c
      (hc.isLocalGenerator _ hx)
    rwa [h.apply_symm_apply] at this

theorem mem_pointBoundaries_of_mem_interior {X : Type} [TopologicalSpace X] {S : Set X} {x : S} (hx : x.1 ∈ interior S)
    [T1Space X] {n : ℕ} (c : Chains ℤ S (n + 1))
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set S) n)
    (h : push ℤ (inclusion S) (n + 1) c ∈ pointBoundaries x.1 n) : c ∈ pointBoundaries x n := by
  set V : Set X := interior S with hV
  let jS : C(V, S) := ⟨fun v => ⟨v.1, interior_subset v.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  let jX : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hjS : IsOpenEmbedding jS := by
    refine ⟨IsEmbedding.codRestrict IsEmbedding.subtypeVal _ _, ?_⟩
    have e : range jS = Subtype.val ⁻¹' V := by
      ext s
      exact ⟨fun ⟨v, hv⟩ => hv ▸ v.2, fun hs => ⟨⟨s.1, hs⟩, rfl⟩⟩
    rw [e]
    exact isOpen_interior.preimage continuous_subtype_val
  have hjX : IsOpenEmbedding jX := isOpen_interior.isOpenEmbedding_subtypeVal
  set v : V := ⟨x.1, hx⟩ with hv
  have hmS : MapsTo jS ({v}ᶜ : Set V) ({x}ᶜ : Set S) := fun y hy e =>
    hy (Subtype.ext (congrArg (fun s : S => s.1) e))
  have hmX : MapsTo jX ({v}ᶜ : Set V) ({x.1}ᶜ : Set X) := fun y hy e => hy (Subtype.ext e)
  have hpS : ({v}ᶜ : Set V) = jS ⁻¹' ({x}ᶜ : Set S) := by
    ext y
    refine not_congr ⟨fun hy => ?_, fun hy => ?_⟩
    · rw [mem_singleton_iff.1 hy]
      rfl
    · exact Subtype.ext (congrArg (fun s : S => s.1) hy)
  have hqS := relativeExcision_of_preimage jS hpS hmS isOpen_compl_singleton hjS
    (eq_univ_of_forall fun s => by
      by_cases hs : s = x
      · exact Or.inl ⟨v, hs.symm⟩
      · exact Or.inr hs)
  have hpX : ({v}ᶜ : Set V) = jX ⁻¹' ({x.1}ᶜ : Set X) := by
    ext y
    exact not_congr Subtype.ext_iff
  have hqX := relativeExcision_of_preimage jX hpX hmX isOpen_compl_singleton hjX
    (eq_univ_of_forall fun s => by
      by_cases hs : s = x.1
      · exact Or.inl ⟨v, hs.symm⟩
      · exact Or.inr hs)
  obtain ⟨y, hy⟩ := (hqS (n + 1)).2 (relativeClass c hc)
  have hmi : MapsTo (inclusion S) ({x}ᶜ : Set S) ({x.1}ᶜ : Set X) := fun s hs e =>
    hs (Subtype.ext e)
  have hpc : boundary ℤ n (push ℤ (inclusion S) (n + 1) c) ∈
      supportedIn ℤ ({x.1}ᶜ : Set X) n := by
    rw [← push_boundary]
    exact push_supportedIn ℤ (inclusion S) hmi _ hc
  have h1 : (Relative.inducedMap ℤ ({x}ᶜ : Set S) ({x.1}ᶜ : Set X) (inclusion S) hmi).homologyMap
      (n + 1) (relativeClass c hc) = 0 := by
    refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
    exact (relativeClass_eq_zero_iff hpc).2 h
  have h2 : (Relative.inducedMap ℤ ({v}ᶜ : Set V) ({x.1}ᶜ : Set X) jX hmX).homologyMap
      (n + 1) y = 0 := by
    rw [← hy] at h1
    refine Eq.trans ?_ h1
    exact (relativeInducedMap_comp jS (inclusion S) hmS hmi (n + 1) y).symm
  have h3 : y = 0 := (hqX (n + 1)).1 (h2.trans (map_zero _).symm)
  rw [h3, map_zero] at hy
  exact (relativeClass_eq_zero_iff hc).1 hy.symm

end Transport

section Pieces

variable {X : Type*} [TopologicalSpace X]

open Classical in
def pieceProjection (V : Set X) (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n :=
  linearExtend fun σ => if σ (vertex 0) ∈ V then generator σ else 0

theorem simplex_mem_piece {V : Set X} (hV : IsClopen V) {n : ℕ} (σ : SingularSimplex X n)
    (s t : Simplex n) : σ s ∈ V ↔ σ t ∈ V := by
  have h := hV.preimage σ.continuous
  rcases isClopen_iff.1 h with e | e
  · have hs : s ∉ σ ⁻¹' V := by
      rw [e]
      exact notMem_empty _
    have ht : t ∉ σ ⁻¹' V := by
      rw [e]
      exact notMem_empty _
    exact iff_of_false hs ht
  · have hs : s ∈ σ ⁻¹' V := by
      rw [e]
      exact mem_univ _
    have ht : t ∈ σ ⁻¹' V := by
      rw [e]
      exact mem_univ _
    exact iff_of_true hs ht

open Classical in
theorem pieceProjection_generator (V : Set X) {n : ℕ} (σ : SingularSimplex X n) :
    pieceProjection V n (generator σ) = if σ (vertex 0) ∈ V then generator σ else 0 :=
  linearExtend_generator _ _

theorem boundary_pieceProjection {V : Set X} (hV : IsClopen V) (n : ℕ)
    (c : Chains ℤ X (n + 1)) :
    boundary ℤ n (pieceProjection V (n + 1) c) = pieceProjection V n (boundary ℤ n c) := by
  refine LinearMap.congr_fun (show (boundary ℤ n).comp (pieceProjection V (n + 1)) =
    (pieceProjection V n).comp (boundary ℤ n) from hom_ext fun σ => ?_) c
  have key : ∀ i, (σ.comp (facet i)) (vertex 0) ∈ V ↔ σ (vertex 0) ∈ V := fun i =>
    simplex_mem_piece hV σ _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pieceProjection_generator, boundary_generator,
    map_sum]
  split_ifs with h
  · rw [boundary_generator]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, pieceProjection_generator, ite_eq_left ((key i).2 h)]
  · rw [map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [map_smul, pieceProjection_generator, ite_eq_right (mt (key i).1 h), smul_zero]

theorem pieceProjection_mem {V : Set X} (hV : IsClopen V) (n : ℕ) (c : Chains ℤ X n) :
    pieceProjection V n c ∈ supportedIn ℤ V n := by
  have h : ⊤ ≤ (supportedIn ℤ V n).comap (pieceProjection V n) := by
    intro c _
    induction c using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | single σ m =>
      rw [Submodule.mem_comap, show (Finsupp.single σ m : Chains ℤ X n) = m • generator σ by
        rw [generator, Finsupp.smul_single, smul_eq_mul, mul_one], map_smul,
        pieceProjection_generator]
      refine Submodule.smul_mem _ _ ?_
      split_ifs with h
      · exact generator_mem_supported fun t => (simplex_mem_piece hV σ _ _).1 h
      · exact zero_mem _
  exact h (Submodule.mem_top (x := c))

theorem sum_pieceProjection {J : Type*} [Fintype J] (V : J → Set X)
    (hd : Pairwise (Disjoint on V)) (hc : ⋃ j, V j = univ) (n : ℕ) (c : Chains ℤ X n) :
    ∑ j, pieceProjection (V j) n c = c := by
  classical
  have h : (∑ j, pieceProjection (V j) n) = LinearMap.id := by
    refine hom_ext fun σ => ?_
    obtain ⟨j₀, hj⟩ := mem_iUnion.1 (hc.ge (mem_univ (σ (vertex 0))))
    rw [LinearMap.sum_apply, Finset.sum_eq_single j₀]
    · rw [pieceProjection_generator, ite_eq_left hj, LinearMap.id_apply]
    · intro j _ hne
      rw [pieceProjection_generator, ite_eq_right (Set.disjoint_right.1 (hd hne) hj)]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have := LinearMap.congr_fun h c
  rwa [LinearMap.sum_apply] at this

end Pieces

section Model

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

def shiftChart (a : HandleSphere (k + 1)) : C(F₂, HandleSphere (k + 1)) :=
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  ⟨fun u => (extChartAt (𝓡 k) a).symm (extChartAt (𝓡 k) a a + u), by
    have htgt : (extChartAt (𝓡 k) a).target = univ := by
      rw [extChartAt_target]
      change _ ∩ range (id : F₂ → F₂) = univ
      rw [range_id, inter_univ]
      change (stereographic' k (-a)).target = univ
      exact stereographic'_target _
    refine (continuousOn_extChartAt_symm a).comp_continuous (continuous_const.add continuous_id)
      fun u => ?_
    rw [htgt]
    exact mem_univ _⟩

variable {k}

theorem extChartAt_sphere_target (a : HandleSphere (k + 1)) :
    have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    (extChartAt (𝓡 k) a).target = univ := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (extChartAt (𝓡 k) a).target = univ
  rw [extChartAt_target]
  change _ ∩ range (id : F₂ → F₂) = univ
  rw [range_id, inter_univ]
  change (stereographic' k (-a)).target = univ
  exact stereographic'_target _

theorem shiftChart_zero (a : HandleSphere (k + 1)) : shiftChart k a 0 = a := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  change (extChartAt (𝓡 k) a).symm (extChartAt (𝓡 k) a a + 0) = a
  rw [add_zero]
  exact (extChartAt (𝓡 k) a).left_inv (mem_extChartAt_source a)

theorem isOpenEmbedding_shiftChart (a : HandleSphere (k + 1)) :
    IsOpenEmbedding (shiftChart k a) := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have htgt : (chartAt F₂ a).target = univ := by
    change (stereographic' k (-a)).target = univ
    exact stereographic'_target _
  have h : IsOpenEmbedding (chartAt F₂ a).symm :=
    (chartAt F₂ a).symm.isOpenEmbedding htgt
  exact h.comp (Homeomorph.addLeft (extChartAt (𝓡 k) a a)).isOpenEmbedding

theorem contMDiff_shiftChart (a : HandleSphere (k + 1)) :
    ContMDiff (𝓡 k) (𝓡 k) ∞ (shiftChart k a) := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff (𝓡 k) (𝓡 k) ∞ (extChartAt (𝓡 k) a).symm := by
    rw [← contMDiffOn_univ, ← extChartAt_sphere_target a]
    exact contMDiffOn_extChartAt_symm a
  exact h.comp (contDiff_const.add contDiff_id).contMDiff

theorem bijective_mfderiv_shiftChart (a : HandleSphere (k + 1)) (u : F₂) :
    Bijective (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) u) := by
  have : Fact (finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set σ : F₂ → HandleSphere (k + 1) := ⇑(extChartAt (𝓡 k) a).symm with hσ
  have hσs : ContMDiff (𝓡 k) (𝓡 k) ∞ σ := by
    rw [← contMDiffOn_univ, ← extChartAt_sphere_target a]
    exact contMDiffOn_extChartAt_symm a
  set y : F₂ := extChartAt (𝓡 k) a a + u with hy
  have hinv : (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) σ y).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 k) (x := a) (y := y)
      (by rw [extChartAt_sphere_target a]; exact mem_univ _)
    have e : range (𝓡 k) = univ := (𝓡 k).range_eq_univ
    rw [e, mfderivWithin_univ] at h
    exact h
  have ht : HasMFDerivAt (𝓡 k) (𝓡 k) (fun v : F₂ => extChartAt (𝓡 k) a a + v) u
      (ContinuousLinearMap.id ℝ F₂) :=
    ((hasFDerivAt_id u).const_add _).hasMFDerivAt
  have h := ((hσs.mdifferentiableAt (by simp)).hasMFDerivAt (x := y)).comp u ht
  have e : (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) u) =
      (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) σ y) :=
    h.mfderiv.trans (ContinuousLinearMap.comp_id _)
  obtain ⟨E, hE⟩ := hinv
  exact (congrArg (fun L : F₂ →L[ℝ] F₂ => Bijective L) e).mpr
    ((congrArg (fun L : F₂ →L[ℝ] F₂ => Bijective L) hE).mp E.bijective)

variable (k)

def tubeParam (a : HandleSphere (k + 1)) : C(V, HandleSphere (k + 1) × F₁) :=
  ⟨fun y => (shiftChart k a (splitTube k y).1, (splitTube k y).2),
    ((shiftChart k a).continuous.comp (continuous_fst.comp
      (splitTube k).toContinuousLinearEquiv.continuous)).prodMk
      (continuous_snd.comp (splitTube k).toContinuousLinearEquiv.continuous)⟩

variable {k}

theorem tubeParam_symm (a : HandleSphere (k + 1)) (q : F₂ × F₁) :
    tubeParam k a ((splitTube k).symm q) = (shiftChart k a q.1, q.2) := by
  change (shiftChart k a (splitTube k ((splitTube k).symm q)).1,
    (splitTube k ((splitTube k).symm q)).2) = _
  rw [LinearEquiv.apply_symm_apply]

theorem isOpenEmbedding_tubeParam (a : HandleSphere (k + 1)) : IsOpenEmbedding (tubeParam k a) :=
  ((isOpenEmbedding_shiftChart a).prodMap IsOpenEmbedding.id).comp
    (splitTube k).toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding

theorem contMDiff_tubeParam (a : HandleSphere (k + 1)) :
    ContMDiff 𝓘(ℝ, V) (tubeModel (k + 1) k) ∞ (tubeParam k a) := by
  set Q := (splitTube k).toContinuousLinearEquiv with hQ
  exact ((contMDiff_shiftChart a).comp (contDiff_fst.comp Q.contDiff).contMDiff).prodMk
    (contDiff_snd.comp Q.contDiff).contMDiff

theorem mfderiv_tubeParam (a : HandleSphere (k + 1)) (y h : V) :
    mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) (tubeParam k a) y h =
      ((show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) (splitTube k y).1)
        (splitTube k h).1, (splitTube k h).2) := by
  set Q := (splitTube k).toContinuousLinearEquiv with hQ
  have h₁ : HasMFDerivAt 𝓘(ℝ, V) (𝓡 k) (fun y => shiftChart k a (Q y).1) y
      ((mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) (Q y).1).comp
        ((ContinuousLinearMap.fst ℝ F₂ F₁).comp (Q : V →L[ℝ] F₂ × F₁))) :=
    (((contMDiff_shiftChart a).mdifferentiableAt (by simp)).hasMFDerivAt).comp y
      ((ContinuousLinearMap.fst ℝ F₂ F₁).comp (Q : V →L[ℝ] F₂ × F₁)).hasFDerivAt.hasMFDerivAt
  have h₂ : HasMFDerivAt 𝓘(ℝ, V) (𝓡 (k + 1)) (fun y => (Q y).2) y
      ((ContinuousLinearMap.snd ℝ F₂ F₁).comp (Q : V →L[ℝ] F₂ × F₁)) :=
    ((ContinuousLinearMap.snd ℝ F₂ F₁).comp
      (Q : V →L[ℝ] F₂ × F₁)).hasFDerivAt.hasMFDerivAt
  exact DFunLike.congr_fun (h₁.prodMk h₂).mfderiv h

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M]

theorem isLocalDiffeomorph_comp_tubeParam {g : HandleSphere (k + 1) × F₁ → M}
    (hg : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ g)
    (a : HandleSphere (k + 1)) :
    IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ (g ∘ tubeParam k a) := by
  refine isLocalDiffeomorph_of_bijective_mfderiv (hg.contMDiff.comp (contMDiff_tubeParam a))
    (fun y => ?_) fun y =>
      ((hg (tubeParam k a y)).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hψb : Bijective (mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) (tubeParam k a) y) := by
    have e : ⇑(mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) (tubeParam k a) y) =
        Prod.map (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) (splitTube k y).1)
          id ∘ splitTube k := funext fun h => mfderiv_tubeParam a y h
    change Bijective ⇑(mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) (tubeParam k a) y)
    rw [e]
    exact ((bijective_mfderiv_shiftChart a _).prodMap bijective_id).comp (splitTube k).bijective
  have hgb : Bijective
      (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (tubeParam k a y)) :=
    ((hg (tubeParam k a y)).mfderivToContinuousLinearEquiv (by simp)).bijective
  change Bijective ⇑(mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (g ∘ tubeParam k a) y)
  rw [mfderiv_comp y (hg.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_tubeParam a).mdifferentiableAt (by simp))]
  exact hgb.comp hψb

end Model

section Sign

variable {k : ℕ} {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
  [IsManifold (manifoldModel (2 * k + 1)) ∞ M] {U : UniversalCover π Y} {φ : C(M, Y)}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

def shiftChartSign (a : HandleSphere (k + 1)) : ℤ :=
  (SignType.sign (LinearMap.det
    (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) 0).toLinearMap) : ℤ)

theorem signType_intCast_mul_self {r : ℝ} (hr : r ≠ 0) :
    (SignType.sign r : ℤ) * (SignType.sign r : ℤ) = 1 := by
  rcases hr.lt_or_gt with h | h
  · rw [sign_neg h]
    rfl
  · rw [sign_pos h]
    rfl

theorem shiftChartSign_mul_self (a : HandleSphere (k + 1)) :
    shiftChartSign a * shiftChartSign a = 1 := by
  refine signType_intCast_mul_self ?_
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
    (show F₂ →L[ℝ] F₂ from mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) 0).toLinearMap
    (bijective_mfderiv_shiftChart a 0))).ne_zero

omit [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem sphereSign_mul_self_of_tubeSign (o : Orientation (manifoldModel (2 * k + 1)) w U φ)
    (f : FramedTube U φ k) (a : HandleSphere (k + 1))
    (h : tubeSign o (oddCoordinates k) f a = 1) : sphereSign k a * sphereSign k a = 1 := by
  have h0 : sphereSign k a ≠ 0 := fun h0 => by
    unfold tubeSign at h
    dsimp only at h
    rw [h0, mul_zero, zero_mul] at h
    exact zero_ne_one h
  unfold sphereSign at h0 ⊢
  dsimp only at h0 ⊢
  exact signType_intCast_mul_self (mt (fun e => by rw [e, sign_zero, SignType.coe_zero]) h0)

theorem chartSign_tube (o : Orientation (manifoldModel (2 * k + 1)) w U φ) (f : FramedTube U φ k)
    (hf : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f p).1.1) (a : HandleSphere (k + 1))
    (htube : tubeSign o (oddCoordinates k) f a = 1) (G : C(V, M))
    (hG : ∀ y, G y = (f (tubeParam k a y)).1.1) (y : V) :
    (o.sign (f (tubeParam k a y)) : ℤ) *
        (SignType.sign (LinearMap.det (chartDeriv G y).toLinearMap) : ℤ) =
      sphereSign k a * shiftChartSign a := by
  set g : HandleSphere (k + 1) × F₁ → M := fun p => (f p).1.1 with hg
  have hGe : ⇑G = g ∘ tubeParam k a := funext hG
  have hGd : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G := by
    rw [hGe]
    exact isLocalDiffeomorph_comp_tubeParam hf a
  set lam : C(V, Cover U φ) := f.comp (tubeParam k a) with hlam
  set y0 : V := (splitTube k).symm (0, 0) with hy0
  refine (chartSign_eq hGd lam (fun v => (hG v).symm) o y y0).trans ?_
  have hψ0 : tubeParam k a y0 = (a, 0) := by
    rw [hy0, tubeParam_symm, shiftChart_zero]
  have hQ0 : (splitTube k y0).1 = 0 := by
    rw [hy0, LinearEquiv.apply_symm_apply]
  set S : F₂ →L[ℝ] F₂ := mfderiv (𝓡 k) (𝓡 k) (shiftChart k a) 0 with hS
  set D : F₂ × F₁ →L[ℝ] V :=
    mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (a, 0) with hD
  have hcd : (chartDeriv G y0).toLinearMap =
      D.toLinearMap ∘ₗ S.toLinearMap.prodMap LinearMap.id ∘ₗ (splitTube k).toLinearMap := by
    refine LinearMap.ext fun q => ?_
    change mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G y0 q = _
    rw [hGe, mfderiv_comp y0 (hf.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_tubeParam a).mdifferentiableAt (by simp))]
    change mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g (tubeParam k a y0)
      (mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) (tubeParam k a) y0 q) = _
    rw [mfderiv_tubeParam, hψ0, hQ0]
    rfl
  set TD : F₂ × F₁ →ₗ[ℝ] F₂ × F₁ := (splitTube k).toLinearMap ∘ₗ D.toLinearMap with hTD
  have hdet : LinearMap.det (chartDeriv G y0).toLinearMap =
      LinearMap.det TD * LinearMap.det S.toLinearMap := by
    have e : (splitTube k).conj (chartDeriv G y0).toLinearMap =
        TD ∘ₗ S.toLinearMap.prodMap LinearMap.id := by
      refine LinearMap.ext fun q => ?_
      rw [LinearEquiv.conj_apply_apply, hcd]
      change splitTube k (D (S.toLinearMap.prodMap LinearMap.id
        (splitTube k ((splitTube k).symm q)))) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have h₁ : LinearMap.det ((splitTube k).conj (chartDeriv G y0).toLinearMap) =
        LinearMap.det (chartDeriv G y0).toLinearMap := LinearMap.det_conj _ (splitTube k)
    rw [← h₁, e, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hlam0 : lam y0 = f (a, 0) := congrArg f hψ0
  have htube' : (o.sign (f (a, 0)) : ℤ) * sphereSign k a *
      (SignType.sign (LinearMap.det TD) : ℤ) = 1 := htube
  have hsq := sphereSign_mul_self_of_tubeSign o f a htube
  have hsh : shiftChartSign a = (SignType.sign (LinearMap.det S.toLinearMap) : ℤ) := rfl
  rw [hlam0, hdet, sign_mul, SignType.coe_mul, hsh]
  linear_combination (sphereSign k a * (SignType.sign (LinearMap.det S.toLinearMap) : ℤ)) * htube'
    - ((o.sign (f (a, 0)) : ℤ) * (SignType.sign (LinearMap.det TD) : ℤ) *
      (SignType.sign (LinearMap.det S.toLinearMap) : ℤ)) * hsq

end Sign

section Collar

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

def collarCoordinates (w : HandleSphere (k + 1)) (y : V) : F₂ × F₁ :=
  (WithLp.toLp 2 (torusCoordinates k (Fin.tail y)).1,
    Real.exp (y 0 + 1 / 4) • (sphereGraph w (torusCoordinates k (Fin.tail y)).2).1)

theorem isOpenEmbedding_collarPolar (w : HandleSphere (k + 1)) :
    IsOpenEmbedding fun p : ℝ × (Fin k → ℝ) =>
      Real.exp p.1 • (sphereGraph w p.2 : F₁) := by
  have h1 : IsOpenEmbedding fun t : ℝ => (Real.expOrderIso t : Ioi (0 : ℝ)) :=
    Real.expOrderIso.toHomeomorph.isOpenEmbedding
  have h2 := (homeomorphUnitSphereProd F₁).symm.isOpenEmbedding.comp
    ((isOpenEmbedding_sphereGraph w).prodMap h1)
  have h3 : IsOpen ({0}ᶜ : Set F₁) := isOpen_compl_singleton
  have h4 := (h3.isOpenEmbedding_subtypeVal.comp h2).comp
    (Homeomorph.prodComm ℝ (Fin k → ℝ)).isOpenEmbedding
  convert h4 using 1
  funext p
  rfl

theorem isOpenEmbedding_collarCoordinates (w : HandleSphere (k + 1)) :
    IsOpenEmbedding (collarCoordinates (k := k) w) := by
  let e1 : V ≃ₜ ℝ × (Fin (2 * k) → ℝ) :=
    { toFun := fun y => (y 0, Fin.tail y)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun y => Fin.cons_self_tail y
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_apply 0).prodMk
        (continuous_pi fun i => continuous_apply i.succ)
      continuous_invFun := continuous_pi fun i => Fin.cases
        (motive := fun i => Continuous fun p : ℝ × (Fin (2 * k) → ℝ) =>
          (Fin.cons p.1 p.2 : V) i)
        (by simpa only [Fin.cons_zero] using continuous_fst)
        (fun i => by
          simp only [Fin.cons_succ]
          exact (continuous_apply i).comp (continuous_snd (X := ℝ) (Y := Fin (2 * k) → ℝ))) i }
  let e2 : ℝ × (Fin (2 * k) → ℝ) ≃ₜ ℝ × (Fin k → ℝ) × (Fin k → ℝ) :=
    (Homeomorph.addRight (1 / 4 : ℝ)).prodCongr (torusCoordinates k).toHomeomorph
  let e3 : ℝ × (Fin k → ℝ) × (Fin k → ℝ) ≃ₜ (Fin k → ℝ) × (ℝ × (Fin k → ℝ)) :=
    ((Homeomorph.prodAssoc ℝ (Fin k → ℝ) (Fin k → ℝ)).symm.trans
      ((Homeomorph.prodComm ℝ (Fin k → ℝ)).prodCongr (Homeomorph.refl _))).trans
      (Homeomorph.prodAssoc (Fin k → ℝ) ℝ (Fin k → ℝ))
  exact ((PiLp.homeomorph 2 fun _ : Fin k => ℝ).symm.isOpenEmbedding.prodMap
    (isOpenEmbedding_collarPolar w)).comp
      ((e1.trans e2).trans e3).isOpenEmbedding

theorem hasFDerivAt_sphereGraph_zero (w : HandleSphere (k + 1)) :
    HasFDerivAt (fun u : Fin k → ℝ => (sphereGraph w u : F₁))
      (sphereFrame k w).toLinear.toContinuousLinearMap 0 := by
  set B := (sphereFrame k w).toLinear.toContinuousLinearMap with hB
  have hBw : ∀ u, ⟪w.1, B u⟫ = 0 := (sphereFrame k w).orthogonal
  have hn : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
  have h1 : HasFDerivAt (fun u : Fin k → ℝ => w.1 + B u) B 0 := B.hasFDerivAt.const_add _
  have h2 := h1.norm_sq
  have h3 : (2 : ℕ) • (innerSL ℝ (w.1 + B 0)).comp B = 0 := by
    refine ContinuousLinearMap.ext fun u => ?_
    change (2 : ℕ) • ⟪w.1 + B 0, B u⟫ = 0
    rw [map_zero, add_zero, hBw, smul_zero]
  rw [h3] at h2
  have h4 := h2.sqrt (by
    rw [map_zero, add_zero, hn]
    norm_num)
  rw [smul_zero] at h4
  have h5 : HasFDerivAt (fun u : Fin k → ℝ => ‖w.1 + B u‖) (0 : (Fin k → ℝ) →L[ℝ] ℝ) 0 :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun u => (Real.sqrt_sq (norm_nonneg _)).symm)
  have hne : ‖w.1 + B 0‖ ≠ 0 := by
    rw [map_zero, add_zero, hn]
    exact one_ne_zero
  have h6 := (hasFDerivAt_inv hne).comp 0 h5
  rw [ContinuousLinearMap.comp_zero] at h6
  have h7 := h6.smul h1
  have e : ((fun x : ℝ => x⁻¹) ∘ fun u => ‖w.1 + B u‖) 0 • B +
      (0 : (Fin k → ℝ) →L[ℝ] ℝ).smulRight (w.1 + B 0) = B := by
    refine ContinuousLinearMap.ext fun u => ?_
    change ‖w.1 + B 0‖⁻¹ • B u + (0 : ℝ) • (w.1 + B 0) = B u
    rw [zero_smul, add_zero, map_zero, add_zero, hn, inv_one, one_smul]
  rw [e] at h7
  exact h7

def collarShift (w : HandleSphere (k + 1)) (y : V) : V :=
  (splitTube k).symm (collarCoordinates w y) -
    (splitTube k).symm (0, Real.exp (1 / 4) • w.1)

theorem collarShift_zero (w : HandleSphere (k + 1)) : collarShift (k := k) w 0 = 0 := by
  have h : collarCoordinates (k := k) w 0 = (0, Real.exp (1 / 4) • w.1) := by
    have e : Fin.tail (0 : V) = (0 : Fin (2 * k) → ℝ) := rfl
    unfold collarCoordinates
    rw [e, map_zero, Pi.zero_apply, zero_add]
    refine Prod.ext rfl ?_
    change Real.exp (1 / 4) • (sphereGraph w 0).1 = Real.exp (1 / 4) • w.1
    rw [sphereGraph_zero]
  rw [collarShift, h, sub_self]

theorem exists_hasFDerivAt_collarShift (w : HandleSphere (k + 1)) :
    ∃ L : V →L[ℝ] V, HasFDerivAt (collarShift (k := k) w) L 0 ∧ L.det ≠ 0 := by
  set B := (sphereFrame k w).toLinear.toContinuousLinearMap with hB
  set tl : V →L[ℝ] (Fin (2 * k) → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ with htl
  set c : (Fin (2 * k) → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin k → ℝ) :=
    (torusCoordinates k : (Fin (2 * k) → ℝ) →L[ℝ] (Fin k → ℝ) × (Fin k → ℝ)) with hc
  set u1 : V →L[ℝ] (Fin k → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp (c.comp tl) with hu1
  set u2 : V →L[ℝ] (Fin k → ℝ) := (ContinuousLinearMap.snd ℝ _ _).comp (c.comp tl) with hu2
  set lp : (Fin k → ℝ) →L[ℝ] F₂ :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm :
      (Fin k → ℝ) →L[ℝ] F₂) with hlp
  set p0 : V →L[ℝ] ℝ := ContinuousLinearMap.proj 0 with hp0
  set r : ℝ := Real.exp (1 / 4) with hr
  set D2 : V →L[ℝ] F₁ := r • (B.comp u2) + (r • p0).smulRight w.1 with hD2
  have h1 : HasFDerivAt (fun y : V => lp (u1 y)) (lp.comp u1) 0 := (lp.comp u1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : V => Real.exp (y 0 + 1 / 4)) (r • p0) 0 := by
    have h := (p0.hasFDerivAt (x := (0 : V))).add_const (1 / 4)
    have h' := h.exp
    have e : Real.exp (p0 0 + 1 / 4) = r := by
      rw [map_zero, zero_add]
    rw [e] at h'
    exact h'
  have h3 : HasFDerivAt (fun y : V => (sphereGraph w (u2 y) : F₁)) (B.comp u2) 0 := by
    have h := hasFDerivAt_sphereGraph_zero (k := k) w
    rw [show (0 : Fin k → ℝ) = u2 0 from (map_zero u2).symm] at h
    exact h.comp 0 u2.hasFDerivAt
  have h4 := h2.smul h3
  have h40 : (sphereGraph w (u2 0) : F₁) = w.1 := by
    rw [map_zero, sphereGraph_zero]
  have h41 : Real.exp ((0 : V) 0 + 1 / 4) = r := by
    rw [Pi.zero_apply, zero_add]
  rw [h40, h41] at h4
  have h5 : HasFDerivAt (collarCoordinates (k := k) w) ((lp.comp u1).prod D2) 0 := h1.prodMk h4
  set Qs : (F₂ × F₁) →L[ℝ] V :=
    ((splitTube k).toContinuousLinearEquiv.symm : (F₂ × F₁) →L[ℝ] V) with hQs
  have h6 : HasFDerivAt (collarShift (k := k) w) (Qs.comp ((lp.comp u1).prod D2)) 0 :=
    (Qs.hasFDerivAt.comp 0 h5).sub_const _
  refine ⟨_, h6, ?_⟩
  have hinj : Injective (Qs.comp ((lp.comp u1).prod D2)) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have hy' : (lp.comp u1).prod D2 y = 0 := by
      refine (splitTube k).toContinuousLinearEquiv.symm.injective ?_
      rw [map_zero]
      exact hy
    have e1 : u1 y = 0 := by
      have h : lp (u1 y) = 0 := congrArg Prod.fst hy'
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.injective
        (h.trans (map_zero _).symm)
    have e2 : r • B (u2 y) + (r * y 0) • w.1 = 0 := congrArg Prod.snd hy'
    have hr0 : r ≠ 0 := (Real.exp_pos _).ne'
    have hBw : ⟪w.1, B (u2 y)⟫ = 0 := (sphereFrame k w).orthogonal _
    have hww : ⟪w.1, w.1⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 w.2, one_pow]
    have e3 : y 0 = 0 := by
      have h := congrArg (fun x : F₁ => ⟪w.1, x⟫) e2
      simp only [inner_add_right, real_inner_smul_right, hBw, hww, mul_zero, zero_add, mul_one,
        inner_zero_right] at h
      exact (mul_eq_zero.1 h).resolve_left hr0
    have e4 : u2 y = 0 := by
      rw [e3, mul_zero, zero_smul, add_zero, smul_eq_zero] at e2
      exact (sphereFrame k w).injective ((e2.resolve_left hr0).trans (map_zero _).symm)
    have e5 : Fin.tail y = 0 := by
      refine (torusCoordinates k).injective ?_
      rw [map_zero]
      exact Prod.ext e1 e4
    rw [← Fin.cons_self_tail y, e3, e5]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · rfl
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo
    (Qs.comp ((lp.comp u1).prod D2)).toLinearMap hinj)).ne_zero

end Collar

section Germ

variable {Y : Type v} [TopologicalSpace Y] {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) M] [IsManifold (manifoldModel (n + 1)) ∞ M]
  {π : Type} [Group π] {U : UniversalCover π Y} {φ : C(M, Y)}

theorem push_sub_germChain_mem_of_isOrientationChain
    (o : Orientation (manifoldModel (n + 1)) 1 U φ) (lift : Chains ℤ (Cover U φ) (n + 1))
    (hl : Novikov.WallSurgery.Even.IsOrientationChain (manifoldModel (n + 1)) o
      (ContinuousLinearEquiv.refl ℝ _) lift)
    (hbd : boundary ℤ n (push ℤ (Novikov.WallSurgery.Even.Cover.base U φ) (n + 1) lift) ∈
      supportedIn ℤ ((manifoldModel (n + 1)).boundary M) n)
    {Z : Type} [TopologicalSpace Z] [T2Space Z] (i : Z ≃ₜ M)
    (G : C(Fin (n + 1) → ℝ, M)) (hGo : IsOpenEmbedding G)
    (hG : IsLocalDiffeomorph 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) ∞ G)
    (x : Cover U φ) (y0 : Fin (n + 1) → ℝ) (hx : x.1.1 = G y0) :
    push ℤ (i.symm : C(M, Z)) (n + 1)
          (push ℤ (Novikov.WallSurgery.Even.Cover.base U φ) (n + 1) lift) -
        ((o.sign x : ℤ) *
          (SignType.sign (LinearMap.det (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1))
            G y0 : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).toLinearMap) : ℤ) *
          simplexSign n) •
          germChain ((i.symm : C(M, Z)).comp (G.comp
            (Homeomorph.addLeft y0 : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)))) ∈
      pointBoundaries (i.symm (G y0)) n := by
  set m := G y0 with hm
  set G0 : C(Fin (n + 1) → ℝ, M) :=
    G.comp (Homeomorph.addLeft y0 : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) with hG0
  set L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (manifoldModel (n + 1)) G y0 with hL
  have hmi : (manifoldModel (n + 1)).IsInteriorPoint m :=
    ((hG y0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  obtain ⟨δ, hδ, h, hho, hh, h3⟩ :=
    exists_germ_sub_mem_of_isOrientationChain o lift hl hbd m hmi
  have hsign : o.sign (liftPoint U φ m) = o.sign x := by
    have hb := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U φ
    obtain ⟨g, hg⟩ := hb.apply_eq_iff_mem_orbit.1
      (show Novikov.WallSurgery.Even.Cover.base U φ (liftPoint U φ m) =
        Novikov.WallSurgery.Even.Cover.base U φ x from hx.symm)
    change g • x = liftPoint U φ m at hg
    rw [← hg, o.equivariant, MonoidHom.one_apply, one_mul]
  set j : C(M, Z) := (i.symm : C(M, Z)) with hj
  have h4 := push_mem_pointBoundaries j (x := m) (y := i.symm m)
    (fun q hq => i.symm.injective hq) h3
  rw [map_sub, map_zsmul] at h4
  set kh : C(Fin (n + 1) → ℝ, Z) := j.comp h with hkh
  have hgh : push ℤ j (n + 1) (germChain h) = germChain kh := by
    rw [germChain, germChain, push_comp]
  rw [hgh, hsign] at h4
  have hko : IsOpenEmbedding kh := i.symm.isOpenEmbedding.comp hho
  have hh0 : h 0 = m := by
    refine (extChartAt (manifoldModel (n + 1)) m).injOn ?_ (mem_extChartAt_source m) ?_
    · rw [extChartAt_source]
      exact (hh 0).1
    · rw [(hh 0).2.2, squashChart_zero, map_zero, smul_zero, add_zero]
  have hk0 : kh 0 = i.symm m := congrArg i.symm hh0
  set g : C(Fin (n + 1) → ℝ, Z) := j.comp G0 with hg
  have hgo : IsOpenEmbedding g :=
    i.symm.isOpenEmbedding.comp (hGo.comp (Homeomorph.addLeft y0).isOpenEmbedding)
  have hg0 : g 0 = i.symm m := by
    change i.symm (G (y0 + 0)) = i.symm m
    rw [add_zero]
  have hgm : MapsTo g {0}ᶜ {i.symm m}ᶜ := fun u hu e => hu (hgo.injective (e.trans hg0.symm))
  have hkm : MapsTo kh {0}ᶜ {i.symm m}ᶜ := fun u hu e => hu (hko.injective (e.trans hk0.symm))
  have h0 : i.symm m ∈ (hko.toOpenPartialHomeomorph kh).symm.source := by
    change i.symm m ∈ (hko.toOpenPartialHomeomorph kh).target
    rw [hko.toOpenPartialHomeomorph_target]
    exact ⟨0, hk0⟩
  have hd : HasFDerivAt (fun u => extChartAt (manifoldModel (n + 1)) m (i (g u))) L 0 := by
    have h1 : HasFDerivAt (extChartAt (manifoldModel (n + 1)) m ∘ G) L y0 := by
      have h := ((hG.contMDiff.mdifferentiable (by simp) y0).hasMFDerivAt).2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id,
        hasFDerivWithinAt_univ, id_eq] at h
      exact h
    have h2 : HasFDerivAt (fun u : Fin (n + 1) → ℝ => y0 + u) (ContinuousLinearMap.id ℝ _) 0 :=
      (hasFDerivAt_id _).const_add _
    rw [show y0 = y0 + 0 from (add_zero _).symm] at h1
    have h3 := h1.comp 0 h2
    rw [ContinuousLinearMap.comp_id] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change extChartAt (manifoldModel (n + 1)) m (i (i.symm (G (y0 + u)))) = _
    rw [i.apply_symm_apply]
    rfl
  have hLd : L.det ≠ 0 := by
    have h : Bijective L := ((hG y0).mfderivToContinuousLinearEquiv (by simp)).bijective
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective L.toLinearMap h)).ne_zero
  have hdet : (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)).symm.toContinuousLinearMap.comp L =
      L := ContinuousLinearMap.ext fun _ => rfl
  have h5 := germClass_eq_sign_smul_chart (J := manifoldModel (n + 1)) (n := n)
    ⟨i, i.continuous⟩ m (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) hδ kh hko
    (fun u => by
      change i (i.symm (h u)) ∈ _ ∧ extChartAt (manifoldModel (n + 1)) m (i (i.symm (h u))) = _
      rw [i.apply_symm_apply]
      exact ⟨(hh u).1, (hh u).2.2⟩)
    g hgo (i.symm m) hg0 hgm h0 L hd (hdet ▸ hLd)
  rw [hdet] at h5
  have h6 : germClass kh hkm = relativeEquivChains (TopCat.of Z) ({i.symm m}ᶜ : Set Z) (n + 1)
      (chartLocalClass (n + 1) (hko.toOpenPartialHomeomorph kh).symm (i.symm m) h0) := by
    have key : ∀ (y : Z) (hy : kh 0 = y) (hm : MapsTo kh {0}ᶜ {y}ᶜ)
        (hs : y ∈ (hko.toOpenPartialHomeomorph kh).symm.source),
        germClass kh hm = relativeEquivChains (TopCat.of Z) ({y}ᶜ : Set Z) (n + 1)
          (chartLocalClass (n + 1) (hko.toOpenPartialHomeomorph kh).symm y hs) := by
      intro y hy hm hs
      subst hy
      exact (relativeEquivChains_chartLocalClass (n + 1) kh hko hm hs).symm
    exact key _ hk0 hkm h0
  rw [← h6, germClass_eq_relativeClass, germClass_eq_relativeClass] at h5
  have h7 := mem_pointBoundaries_of_relativeClass_eq _ (boundary_germChain g hgm)
    (boundary_germChain kh hkm) h5
  set s : ℤ := (SignType.sign L.det : ℤ) with hs
  have hss : s * s = 1 := signType_intCast_mul_self hLd
  have hfin : push ℤ j (n + 1)
        (push ℤ (Novikov.WallSurgery.Even.Cover.base U φ) (n + 1) lift) -
      ((o.sign x : ℤ) * s * simplexSign n) • germChain g =
      (push ℤ j (n + 1) (push ℤ (Novikov.WallSurgery.Even.Cover.base U φ) (n + 1) lift) -
        ((o.sign x : ℤ) * simplexSign n) • germChain kh) -
      ((o.sign x : ℤ) * s * simplexSign n) • (germChain g - s • germChain kh) := by
    rw [smul_sub, smul_smul]
    have e : (o.sign x : ℤ) * s * simplexSign n * s = (o.sign x : ℤ) * simplexSign n := by
      linear_combination ((o.sign x : ℤ) * simplexSign n) * hss
    rw [e]
    abel
  change push ℤ j (n + 1) (push ℤ (Novikov.WallSurgery.Even.Cover.base U φ) (n + 1) lift) -
    ((o.sign x : ℤ) * s * simplexSign n) • germChain g ∈ pointBoundaries (i.symm m) n
  rw [hfin]
  exact sub_mem h4 (Submodule.smul_mem _ _ h7)

end Germ

end Novikov.WallSurgery.Odd
