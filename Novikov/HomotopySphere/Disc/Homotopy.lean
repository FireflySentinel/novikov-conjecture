module

public import Novikov.HomotopySphere.Disc.Glue
public import Novikov.HomotopySphere.Disc.Isotopy
public import Novikov.SmoothCobordism.Slide.Sphere
public import OAI.Topology.HomologySphere.HomotopyEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open OAI.Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.Topology.LocalHomology OAI.Topology.HomologySphere
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem exists_ballChart {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin n → ℝ) Y] (p : Y) :
    ∃ f : (Fin n → ℝ) → Y, IsOpenEmbedding f ∧ f 0 = p := by
  set c := chartAt (Fin n → ℝ) p with hc
  have hp : c p ∈ c.target := c.map_source (mem_chart_source _ p)
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 c.open_target (c p) hp
  set e := (OpenPartialHomeomorph.univBall (c p) r).trans c.symm with he
  have hs : e.source = univ := by
    refine eq_univ_of_forall fun v => ?_
    refine ⟨?_, hsub ?_⟩
    · change v ∈ (OpenPartialHomeomorph.univBall (c p) r).source
      rw [OpenPartialHomeomorph.univBall_source]
      trivial
    · change OpenPartialHomeomorph.univBall (c p) r v ∈ ball (c p) r
      rw [← OpenPartialHomeomorph.univBall_target (c p) hr]
      exact (OpenPartialHomeomorph.univBall (c p) r).map_source
        (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  refine ⟨e, e.isOpenEmbedding hs, ?_⟩
  change c.symm (OpenPartialHomeomorph.univBall (c p) r 0) = p
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact c.left_inv (mem_chart_source _ p)

theorem hasCharts_of_chartedSpace {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [TopologicalSpace Y] (e : X ≃ₜ Y) : HasCharts Y n := fun y => by
  obtain ⟨f, hf, h0⟩ := exists_ballChart (n := n) (e.symm y)
  refine ⟨⟨⟨e ∘ f, e.continuous.comp hf.continuous⟩, e.isOpenEmbedding.comp hf⟩, 0, ?_⟩
  change e (f 0) = y
  rw [h0, e.apply_symm_apply]

theorem subsingleton_homology_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ)
    [Subsingleton (Homology ℤ Y k)] : Subsingleton (Homology ℤ X k) :=
  (Homology.quasiIso_of_homotopy_inverse ℤ e.toFun e.invFun e.left_inv e.right_inv
    k).injective.subsingleton

theorem subsingleton_homology_sphere (m k : ℕ) (hk : k + 1 ≠ m + 1) :
    Subsingleton (Homology ℤ (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (k + 1)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set S := sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : S.Nonempty)
  set x : S := ⟨v, hv⟩ with hx
  set f := stereographic' (m + 1) x with hf
  have hc : ContractibleSpace ({x}ᶜ : Set S) := by
    have h : ({x}ᶜ : Set S) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) :=
      ((Homeomorph.setCongr (by rw [show f.source = {x}ᶜ from stereographic'_source ..])).trans
        f.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (show f.target = univ from stereographic'_target ..)).trans
        (Homeomorph.Set.univ _))
    exact h.contractibleSpace
  have charts : HasCharts S (m + 1) := fun y => by
    set g := stereographic' (m + 1) (-y) with hg
    have hy : y ∈ g.source := by
      rw [stereographic'_source]
      exact ne_neg_of_mem_unit_sphere ℝ y
    set i : (Fin (m + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) :=
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toHomeomorph with hi
    set e := i.toOpenPartialHomeomorph.trans g.symm with he
    have hs : e.source = univ := by
      refine eq_univ_of_forall fun w => ⟨trivial, ?_⟩
      change i w ∈ g.target
      rw [stereographic'_target]
      trivial
    refine ⟨⟨⟨e, ?_⟩, e.isOpenEmbedding hs⟩, i.symm (g y), ?_⟩
    · exact (e.isOpenEmbedding hs).continuous
    · change g.symm (i (i.symm (g y))) = y
      rw [i.apply_symm_apply, g.left_inv hy]
  have h₁ := Relative.bijective_projection ℤ ({x}ᶜ : Set S) k
  have h₂ := HomologyWithSupport.subsingleton_off_dimension ℤ charts x (k + 1) hk
  exact h₁.injective.subsingleton

theorem subsingleton_homology_model (M : OrientedHomotopySphere.{u} n) (hn : 1 ≤ n) (k : ℕ)
    (hk : k + 1 ≠ n) : Subsingleton (Homology ℤ (Model M) (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have := subsingleton_homology_sphere m k hk
  exact subsingleton_homology_of_homotopyEquiv
    ((modelHomeomorph M).symm.toHomotopyEquiv.trans e) (k + 1)

theorem simplyConnectedSpace_model (M : OrientedHomotopySphere.{u} n) (hn : 2 ≤ n) :
    SimplyConnectedSpace (Model M) := by
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1)
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  exact ((modelHomeomorph M).symm.toHomotopyEquiv.trans e).simplyConnectedSpace_iff.mpr this

theorem isPathConnected_puncturedBall (hn : 2 ≤ n) :
    IsPathConnected {z : openUnitBall n | (z : EuclideanSpace ℝ (Fin n)) ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  have hS := isPathConnected_sphere hrank (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
  have hI : IsPathConnected (Ioo (0 : ℝ) 1) :=
    (convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num⟩
  have h : IsPathConnected ((fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 • p.1) ''
      (sphere 0 1 ×ˢ Ioo (0 : ℝ) 1)) :=
    (hS.prod hI).image (continuous_snd.smul continuous_fst)
  have e : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 • p.1) '' (sphere 0 1 ×ˢ Ioo (0 : ℝ) 1) =
      Subtype.val '' {z : openUnitBall n | (z : EuclideanSpace ℝ (Fin n)) ≠ 0} := by
    ext v
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      have hs1 : ‖s‖ = 1 := mem_sphere_zero_iff_norm.1 hs
      have hnorm : ‖t • s‖ = t := by
        rw [norm_smul, hs1, mul_one, Real.norm_of_nonneg ht.1.le]
      refine ⟨⟨t • s, mem_ball_zero_iff.2 (hnorm.trans_lt ht.2)⟩, ?_, rfl⟩
      exact norm_pos_iff.1 (ht.1.trans_eq hnorm.symm)
    · rintro ⟨z, hz, rfl⟩
      have hz0 : (z : EuclideanSpace ℝ (Fin n)) ≠ 0 := hz
      have hpos := norm_pos_iff.2 hz0
      refine ⟨(‖(z : EuclideanSpace ℝ (Fin n))‖⁻¹ • (z : EuclideanSpace ℝ (Fin n)),
        ‖(z : EuclideanSpace ℝ (Fin n))‖), ⟨?_, hpos, mem_ball_zero_iff.1 z.2⟩, ?_⟩
      · exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz0)
      · change ‖(z : EuclideanSpace ℝ (Fin n))‖ • ‖(z : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          (z : EuclideanSpace ℝ (Fin n)) = z
        rw [smul_inv_smul₀ hpos.ne']
  rw [e] at h
  exact IsInducing.subtypeVal.isPathConnected_iff.2 h

theorem nonempty_homotopyEquiv_sphere_of_gluing (hn : 5 ≤ n)
    (M₁ M₂ : OrientedHomotopySphere.{u} n) (d₁ : openUnitBall n → M₁.space)
    (d₂ : openUnitBall n → M₂.space)
    (h₁ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁)
    (h₂ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₂)
    (G : Gluing M₁.toCompactManifold M₂.toCompactManifold d₁ d₂) :
    Nonempty (ContinuousMap.HomotopyEquiv G.total
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  set X := G.total.carrier with hX
  have : T2Space X := G.total.hausdorff
  have : SecondCountableTopology X := G.total.secondCountable
  have : Small.{0} X := small_of_secondCountable X
  let : TopologicalSpace (Shrink.{0} X) :=
    TopologicalSpace.induced (equivShrink X).symm G.total.topology
  set eX : X ≃ₜ Shrink.{0} X :=
    (Equiv.toHomeomorphOfIsInducing (equivShrink X).symm ⟨rfl⟩).symm with heX
  have : T2Space (Shrink.{0} X) := eX.t2Space
  have : CompactSpace (Shrink.{0} X) := eX.compactSpace
  have : SecondCountableTopology (Shrink.{0} X) := eX.symm.isInducing.secondCountableTopology
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace (Fin (m + 3) → ℝ) X
  have : LocallyPathConnectedSpace (Shrink.{0} X) := eX.isQuotientMap.locallyPathConnectedSpace
  have side : ∀ (M : OrientedHomotopySphere.{u} (m + 3)) (d : openUnitBall (m + 3) → M.space)
      (hd : IsOpenEmbedding d)
      (old : CompactManifold.puncture M.toCompactManifold (d (ballCenter (m + 3))) → X)
      (hold : IsOpenEmbedding old),
      ∃ (q : Model M)
        (j : ({q}ᶜ : Set (Model M)) → Shrink.{0} X), IsOpenEmbedding j ∧
        q = modelHomeomorph M (d (ballCenter (m + 3))) ∧
        range j = eX '' range old ∧
        (∀ (a : CompactManifold.puncture M.toCompactManifold (d (ballCenter (m + 3))))
          (ha : modelHomeomorph M a.1 ∈ ({q}ᶜ : Set (Model M))),
          j ⟨modelHomeomorph M a.1, ha⟩ = eX (old a)) ∧
        SimplyConnectedSpace (range j) ∧
        (∀ k, Subsingleton (Homology ℤ ({q}ᶜ : Set (Model M)) (k + 1))) := by
    intro M d hd old hold
    let p := d (ballCenter (m + 3))
    let q := modelHomeomorph M p
    set a : ({q}ᶜ : Set (Model M)) ≃ₜ CompactManifold.puncture M.toCompactManifold p :=
      ((modelHomeomorph M).subtype (p := fun x => x ∈ ({p}ᶜ : Set M.space))
        (q := fun y => y ∈ ({q}ᶜ : Set (Model M))) fun x =>
        not_congr ((modelHomeomorph M).injective.eq_iff).symm).symm with ha
    set j : ({q}ᶜ : Set (Model M)) → Shrink.{0} X := eX ∘ old ∘ a with hj
    have hjo : IsOpenEmbedding j := eX.isOpenEmbedding.comp (hold.comp a.isOpenEmbedding)
    have hrange : range j = eX '' range old := by
      rw [hj, range_comp, a.surjective.range_comp old]
    have : SimplyConnectedSpace (Model M) := simplyConnectedSpace_model M (by omega)
    have : SecondCountableTopology (Model M) :=
      (modelHomeomorph M).symm.isInducing.secondCountableTopology
    have : LocallyPathConnectedSpace (Model M) :=
      ChartedSpace.locallyPathConnectedSpace (Fin (m + 3) → ℝ) (Model M)
    obtain ⟨f, hf, hf0⟩ := exists_ballChart (n := m + 3) q
    set s : HomologySphere.EuclideanChart m (Model M) :=
      ⟨f ∘ (DimensionShift.splitCoordinate (m + 2)).symm,
        hf.comp (DimensionShift.splitCoordinate (m + 2)).symm.isOpenEmbedding⟩ with hs
    have hcenter : s.center = q := by
      change f ((DimensionShift.splitCoordinate (m + 2)).symm 0) = q
      have e : (DimensionShift.splitCoordinate (m + 2)).symm 0 = 0 := by
        rw [Homeomorph.symm_apply_eq]
        rfl
      rw [e, hf0]
    have charts : HasCharts (Model M) (m + 2 + 1) :=
      hasCharts_of_chartedSpace (n := m + 3) (Homeomorph.refl (Model M))
    have t : ∀ i, i + 1 ≠ m + 2 + 1 → Subsingleton (Homology ℤ (Model M) (i + 1)) :=
      fun i hi => subsingleton_homology_model M (by omega) i hi
    have hsc := s.simplyConnected_punctured
    have hac := s.acyclic_punctured charts t
    have hpd : s.puncturedDomain = ({q}ᶜ : Set (Model M)) := by
      change ({s.center}ᶜ : Set (Model M)) = {q}ᶜ
      rw [hcenter]
    rw [hpd] at hsc hac
    refine ⟨q, j, hjo, rfl, hrange, fun b hb => ?_, ?_, hac⟩
    · change eX (old (a ⟨modelHomeomorph M b.1, hb⟩)) = eX (old b)
      have e : a ⟨modelHomeomorph M b.1, hb⟩ = b :=
        Subtype.ext ((modelHomeomorph M).symm_apply_apply b.1)
      rw [e]
    · exact hjo.isEmbedding.toHomeomorph.toHomotopyEquiv.symm.simplyConnectedSpace_iff.mpr hsc
  obtain ⟨q₁, j₁, hj₁, hq₁, hr₁, hv₁, hsc₁, hac₁⟩ :=
    side M₁ d₁ h₁.isOpenEmbedding G.old₁ G.old₁_isSmoothOpenEmbedding.isOpenEmbedding
  obtain ⟨q₂, j₂, hj₂, hq₂, hr₂, hv₂, hsc₂, -⟩ :=
    side M₂ d₂ h₂.isOpenEmbedding G.old₂ G.old₂_isSmoothOpenEmbedding.isOpenEmbedding
  have hcover : range j₁ ∪ range j₂ = univ := by
    rw [hr₁, hr₂, ← image_union, G.covers, image_univ, eX.surjective.range_eq]
  have hp₁ : ∀ z : openUnitBall (m + 3), (z : EuclideanSpace ℝ (Fin (m + 3))) ≠ 0 →
      d₁ z ∈ CompactManifold.puncture M₁.toCompactManifold (d₁ (ballCenter (m + 3))) :=
    fun z hz h => hz (congrArg Subtype.val (h₁.isOpenEmbedding.injective h))
  have hp₂ : ∀ z : openUnitBall (m + 3), (z : EuclideanSpace ℝ (Fin (m + 3))) ≠ 0 →
      d₂ z ∈ CompactManifold.puncture M₂.toCompactManifold (d₂ (ballCenter (m + 3))) :=
    fun z hz h => hz (congrArg Subtype.val (h₂.isOpenEmbedding.injective h))
  have hinter : IsPathConnected (range j₁ ∩ range j₂) := by
    set P : Set (openUnitBall (m + 3)) := {z | (z : EuclideanSpace ℝ (Fin (m + 3))) ≠ 0} with hP
    have hPc : PathConnectedSpace P :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_puncturedBall (by omega))
    set c : P → Shrink.{0} X := fun z => eX (G.old₁ ⟨d₁ z.1, hp₁ z.1 z.2⟩) with hc
    have hcc : Continuous c :=
      eX.continuous.comp (G.old₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        ((h₁.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _))
    have e : range c = range j₁ ∩ range j₂ := by
      rw [hr₁, hr₂, ← image_inter eX.injective]
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨_, ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
        exact ⟨⟨d₂ (ballFlip z.1), hp₂ _ (ballFlip_ne_zero z.2)⟩,
          ((G.old_eq_old _ _).2 ⟨z.1, z.2, rfl, rfl⟩).symm⟩
      · rintro ⟨x, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
        obtain ⟨z, hz, hza, -⟩ := (G.old_eq_old a b).1 (ha.trans hb.symm)
        refine ⟨⟨z, hz⟩, ?_⟩
        change eX (G.old₁ ⟨d₁ z, _⟩) = eX x
        rw [← ha]
        exact congrArg (fun w => eX (G.old₁ w)) (Subtype.ext hza)
    rw [← e]
    exact isPathConnected_range hcc
  have hsc : SimplyConnectedSpace (Shrink.{0} X) := by
    have : PathConnectedSpace (range j₁ ∩ range j₂ : Set (Shrink.{0} X)) :=
      isPathConnected_iff_pathConnectedSpace.1 hinter
    exact simplyConnected_union hj₁.isOpen_range hj₂.isOpen_range hcover
  have hH : ∀ k, k + 1 ≠ m + 3 → Subsingleton (Homology ℤ (Shrink.{0} X) (k + 1)) := by
    intro k hk
    set U := range j₁ with hU
    have hU0 : Subsingleton (Homology ℤ U (k + 1)) := by
      have := hac₁ k
      exact subsingleton_homology_of_homotopyEquiv
        hj₁.isEmbedding.toHomeomorph.symm.toHomotopyEquiv (k + 1)
    have hU1 : Subsingleton ((supportedComplex ℤ U).complex.Homology (k + 1)) :=
      (Relative.subspaceEquiv ℤ U (k + 1)).symm.injective.subsingleton
    set D : Set (Model M₂) := range (modelHomeomorph M₂ ∘ d₂) with hD
    have hDo : IsOpenEmbedding (modelHomeomorph M₂ ∘ d₂) :=
      (modelHomeomorph M₂).isOpenEmbedding.comp h₂.isOpenEmbedding
    have : ContractibleSpace (openUnitBall (m + 3)) :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin (m + 3))) 1).contractibleSpace
        ⟨0, mem_ball_self one_pos⟩
    have : ContractibleSpace D := hDo.isEmbedding.toHomeomorph.symm.contractibleSpace
    have hY : Subsingleton (Relative.Homology ℤ D (k + 1)) := by
      have := subsingleton_homology_model M₂ (by omega) k hk
      exact (Relative.bijective_projection ℤ D k).surjective.subsingleton
    have hcov₂ : range (Subtype.val : ({q₂}ᶜ : Set (Model M₂)) → Model M₂) ∪ D = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_cases hy : y = q₂
      · exact Or.inr ⟨ballCenter (m + 3), (hy.trans hq₂).symm⟩
      · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    have ex₂ := Relative.excision ℤ (ContinuousMap.mk
      (Subtype.val : ({q₂}ᶜ : Set (Model M₂)) → Model M₂) continuous_subtype_val)
      (V := D) hDo.isOpen_range isOpen_compl_singleton.isOpenEmbedding_subtypeVal hcov₂
    have hA : Subsingleton (Relative.Homology ℤ
        ((Subtype.val : ({q₂}ᶜ : Set (Model M₂)) → Model M₂) ⁻¹' D) (k + 1)) :=
      (ex₂ (k + 1)).injective.subsingleton
    have hset : j₂ ⁻¹' U =
        (Subtype.val : ({q₂}ᶜ : Set (Model M₂)) → Model M₂) ⁻¹' D := by
      ext y
      set b : CompactManifold.puncture M₂.toCompactManifold (d₂ (ballCenter (m + 3))) :=
        ⟨(modelHomeomorph M₂).symm y.1, fun h => y.2 (mem_singleton_iff.2
          (((modelHomeomorph M₂).apply_symm_apply y.1).symm.trans
            ((congrArg (modelHomeomorph M₂) h).trans hq₂.symm)))⟩ with hb
      have hmb : modelHomeomorph M₂ b.1 = y.1 := (modelHomeomorph M₂).apply_symm_apply _
      have hmb' : modelHomeomorph M₂ b.1 ∈ ({q₂}ᶜ : Set (Model M₂)) := hmb.symm ▸ y.2
      have hjy : j₂ y = eX (G.old₂ b) := by
        rw [← hv₂ b hmb']
        exact congrArg j₂ (Subtype.ext hmb.symm)
      change j₂ y ∈ range j₁ ↔ y.1 ∈ D
      have hr : range j₁ = eX '' range G.old₁ := hr₁
      rw [hjy, hr, eX.injective.mem_set_image]
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨z, hz, -, hzb⟩ := (G.old_eq_old a b).1 ha
        refine ⟨ballFlip z, ?_⟩
        change modelHomeomorph M₂ (d₂ (ballFlip z)) = y.1
        rw [hzb, hmb]
      · rintro ⟨w, hw⟩
        have hwb : d₂ w = b.1 := (modelHomeomorph M₂).injective (hw.trans hmb.symm)
        have hw0 : (w : EuclideanSpace ℝ (Fin (m + 3))) ≠ 0 := fun h => b.2
          (mem_singleton_iff.2 (hwb.symm.trans (congrArg d₂ (Subtype.ext h))))
        refine ⟨⟨d₁ (ballFlip w), hp₁ _ (ballFlip_ne_zero hw0)⟩, (G.old_eq_old _ _).2
          ⟨ballFlip w, ballFlip_ne_zero hw0, rfl, ?_⟩⟩
        rw [ballFlip_ballFlip hw0, hwb]
    have ex₁ := Relative.excision ℤ (ContinuousMap.mk j₂ hj₂.continuous) (V := U)
      hj₁.isOpen_range hj₂ (by rw [union_comm]; exact hcover)
    have hA' : Subsingleton (Relative.Homology ℤ (j₂ ⁻¹' U) (k + 1)) := by
      rw [hset]
      exact hA
    have hXU : Subsingleton (Relative.Homology ℤ U (k + 1)) :=
      (ex₁ (k + 1)).surjective.subsingleton
    refine ⟨fun x y => sub_eq_zero.1 ?_⟩
    have hz : (supportedComplex ℤ U).projection.homologyMap (k + 1) (x - y) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨w, hw⟩ := ((supportedComplex ℤ U).shortExact.exact_middle (k + 1) (x - y)).1 hz
    rw [← hw, Subsingleton.elim w 0, map_zero]
  have charts : HasCharts (Shrink.{0} X) (m + 2 + 1) :=
    hasCharts_of_chartedSpace (n := m + 3) eX
  obtain ⟨e⟩ := HomologySphere.EuclideanChart.nonempty_homotopyEquiv_sphere (d := m) charts hH
  exact ⟨eX.toHomotopyEquiv.trans e⟩

end Novikov.HomotopySphere
