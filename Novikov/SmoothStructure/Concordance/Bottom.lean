module

public import Novikov.SmoothStructure.Concordance.CornerFace
public import Novikov.SmoothStructure.Concordance.CornerLocal
public import Novikov.SmoothStructure.Concordance.FaceStructure
public import Novikov.SmoothStructure.Concordance.Theorem41Interior
public import Novikov.SmoothStructure.Collar.Existence
public import Novikov.SmoothStructure.Collar.LocalUniqueness

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure
open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

theorem exists_end_chart (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (y : M) (s : unitInterval) (hs : s = 0 ∨ s = 1) :
    ∃ e ∈ Θ.atlas, (y, s) ∈ e.source ∧ ∀ p ∈ e.source,
      (spaceCoord n (e.extend (slabModel n) p) = 0 ↔
        p.1 ∈ (manifoldModel (n + 1)).boundary M) ∧
      (timeCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = s) := by
  obtain ⟨t, ts, two⟩ : ∃ t : unitInterval, s ≠ t ∧ ∀ u : unitInterval, (u = 0 ∨ u = 1) →
      u ≠ t → u = s := by
    rcases hs with rfl | rfl
    · refine ⟨1, zero_ne_one, fun u h k => h.resolve_right k⟩
    · refine ⟨0, one_ne_zero, fun u h k => h.resolve_left k⟩
  have far : ∀ p : unitInterval, (s ≠ 0 → p ≠ 0) → (s ≠ 1 → p ≠ 1) → (p = 0 ∨ p = 1) → p = s := by
    intro p h0 h1 h
    rcases hs with rfl | rfl
    · exact h.resolve_right (h1 zero_ne_one)
    · exact h.resolve_left (h0 one_ne_zero)
  have self : s = 0 ∨ s = 1 := hs
  by_cases hy : y ∈ (manifoldModel (n + 1)).boundary M
  · obtain ⟨e, he, ze, h⟩ := exists_corner_chart Θ hc hy s
    refine ⟨e, he, ze, fun p hp => ?_⟩
    obtain ⟨a, b, c, d⟩ := h p hp
    refine ⟨a, b.trans ⟨far p.2 c d, fun k => k ▸ self⟩⟩
  have Ac : IsClosed ((manifoldModel (n + 1)).boundary M) := isClosed_halfSpaceBoundary
  set z : M × unitInterval := (y, s) with hz
  have bd : ∀ (e : OpenPartialHomeomorph (M × unitInterval)
      (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))) (p : M × unitInterval),
      p ∈ e.source → ((p.1 ∈ (manifoldModel (n + 1)).boundary M ∨ p.2 = 0 ∨ p.2 = 1) ↔
        spaceCoord n (e.extend (slabModel n) p) = 0 ∨
          timeCoord n (e.extend (slabModel n) p) = 0) := by
    intro e p hp
    have a : p ∈ (slabModel n).boundary (M × unitInterval)
        ↔ p.1 ∈ (manifoldModel (n + 1)).boundary M ∨ p.2 = 0 ∨ p.2 = 1 := by
      rw [ModelWithCorners.boundary_prod, boundary_Icc]
      constructor
      · rintro (h | h)
        · exact Or.inr h.2
        · exact Or.inl h.1
      · rintro (h | h)
        · exact Or.inr ⟨h, mem_univ _⟩
        · exact Or.inl ⟨mem_univ _, h⟩
    rw [← a, mem_boundary_iff_of_chart hp]
    exact mem_frontier_slab (mem_range_self (e p))
  obtain ⟨a, ha, za⟩ := Θ.cover z
  have nc : ¬(spaceCoord n (a.extend (slabModel n) z) = 0 ∧
      timeCoord n (a.extend (slabModel n) z) = 0) := by
    rintro ⟨h1, h2⟩
    have f1 : manifoldModel (n + 1) (a z).1 ∈ frontier (range (manifoldModel (n + 1))) :=
      (mem_frontier_manifold (a z).1).2 h1
    have f2 : (𝓡∂ 1) (a z).2 ∈ frontier (range (𝓡∂ 1)) := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      exact h2.symm
    exact hy ((hc a ha z za).1 ⟨f1, f2⟩).1
  have one : ∃ e ∈ Θ.atlas, z ∈ e.source ∧ timeCoord n (e.extend (slabModel n) z) = 0 ∧
      0 < spaceCoord n (e.extend (slabModel n) z) := by
    have r := mem_range_self (f := slabModel n) (a z)
    rw [range_slabModel] at r
    rcases (bd a z za).1 (Or.inr self) with h | h
    · have pos : 0 < timeCoord n (a.extend (slabModel n) z) :=
        lt_of_le_of_ne r.2 fun k => nc ⟨h, k.symm⟩
      refine ⟨a.transHomeomorph (swapBase n), swap_mem_atlas Θ ha, za, ?_⟩
      rw [swap_extend, spaceCoord_swap, timeCoord_swap]
      exact ⟨h, pos⟩
    · exact ⟨a, ha, za, h, lt_of_le_of_ne r.1 fun k => nc ⟨k.symm, h⟩⟩
  obtain ⟨e, he, ze, e0, et⟩ := one
  set O : Set (M × unitInterval) := e.source ∩ (e.extend (slabModel n)) ⁻¹'
    {v | 0 < spaceCoord n v} ∩ {p | p.1 ∉ (manifoldModel (n + 1)).boundary M ∧ p.2 ≠ t} with hO
  have Oo : IsOpen O := by
    refine IsOpen.inter ?_ ((Ac.preimage continuous_fst).isOpen_compl.inter
      (isOpen_compl_singleton.preimage continuous_snd))
    have c : ContinuousOn (e.extend (slabModel n)) e.source := by
      have := e.continuousOn_extend (I := slabModel n)
      rwa [e.extend_source] at this
    exact c.isOpen_inter_preimage e.open_source
      (isOpen_lt continuous_const (spaceCoord n).continuous)
  have zO : z ∈ O := ⟨⟨ze, et⟩, hy, ts⟩
  have src : (e.restr O).source = e.source ∩ O := e.restr_source' _ Oo
  refine ⟨e.restr O, restr_mem_atlas Θ he Oo, src ▸ ⟨ze, zO⟩, fun p hp => ?_⟩
  rw [src] at hp
  have sp : 0 < spaceCoord n (e.extend (slabModel n) p) := hp.2.1.2
  have pA : p.1 ∉ (manifoldModel (n + 1)).boundary M := hp.2.2.1
  change (spaceCoord n (e.extend (slabModel n) p) = 0 ↔ _) ∧
    (timeCoord n (e.extend (slabModel n) p) = 0 ↔ _)
  refine ⟨⟨fun h => absurd h sp.ne', fun h => absurd h pA⟩, fun h => ?_, fun h => ?_⟩
  · rcases (bd e p hp.1).2 (Or.inr h) with k | k
    · exact absurd k pA
    · exact two p.2 k hp.2.2.2
  · rcases (bd e p hp.1).1 (Or.inr (h.symm ▸ self)) with k | k
    · exact absurd k sp.ne'
    · exact k

def endFaceData (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (s : unitInterval) (hs : s = 0 ∨ s = 1) :
    FaceData (slabModel n) (manifoldModel (n + 1)) Θ (fun y : M => (y, s)) where
  embedding := isEmbedding_prodMkLeft s
  lam := ContinuousLinearMap.inl ℝ _ _
  mu := ContinuousLinearMap.fst ℝ _ _
  κ := timeCoord n
  left _ := rfl
  into v hv := by
    rw [range_slabModel]
    rw [SmoothCobordism.MorseExistence.range_manifoldModel] at hv
    exact ⟨hv, le_of_eq rfl⟩
  κlam _ := rfl
  onto w _ hw := by
    refine Prod.ext rfl ?_
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact hw.symm
  proj w hw := by
    rw [range_slabModel] at hw
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact hw.1
  adapted y := by
    obtain ⟨e, he, ye, h⟩ := exists_end_chart Θ hc y s hs
    refine ⟨e, he, ye, fun p hp => Iff.trans ?_ (h p hp).2.symm⟩
    exact ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun k => ⟨p.1, Prod.ext rfl k.symm⟩⟩

theorem exists_end_structure (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (s : unitInterval) (hs : s = 0 ∨ s = 1) :
    ∃ α : DiffStructure (manifoldModel (n + 1)) M, α.IsSliceOf Θ s :=
  ⟨(endFaceData Θ hc s hs).structure', (endFaceData Θ hc s hs).smooth_incl,
    (endFaceData Θ hc s hs).injective_mfderiv_incl⟩

omit [MetricSpace M] in
theorem injective_mfderiv_of_injective_comp {E H E' H' E'' H'' X Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace H''] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (σ : DiffStructure I X) (τ : DiffStructure J Y)
    (ρ : DiffStructure K Z) {g : Y → Z} {f : X → Y} (hg : τ.Smooth ρ g) (hf : σ.Smooth τ f)
    (x : X) (h : letI := σ.chartedSpace; letI := ρ.chartedSpace; Injective (mfderiv I K (g ∘ f) x)) :
    letI := σ.chartedSpace
    letI := τ.chartedSpace
    Injective (mfderiv I J f x) := by
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  let _ := ρ.chartedSpace
  have a : MDifferentiableAt I J f x :=
    ContMDiff.mdifferentiableAt (hf : ContMDiff I J ∞ f) (by simp)
  have b : MDifferentiableAt J K g (f x) :=
    ContMDiff.mdifferentiableAt (hg : ContMDiff J K ∞ g) (by simp)
  have q := mfderiv_comp x b a
  intro u v k
  refine h ?_
  rw [q]
  exact congrArg (mfderiv J K g (f x)) k

omit [MetricSpace M] in
theorem smooth_of_injective_inverse {E H X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [TopologicalSpace Y] (σ : DiffStructure I X) (τ : DiffStructure I Y)
    {f : X → Y} {g : Y → X} (hf : σ.Smooth τ f) (hg : Continuous g) (hfg : ∀ y, f (g y) = y)
    (hd : ∀ x, letI := σ.chartedSpace; letI := τ.chartedSpace; Injective (mfderiv I I f x)) :
    τ.Smooth σ g := by
  have := σ.isManifold
  have := τ.isManifold
  let _ := σ.chartedSpace
  let _ := τ.chartedSpace
  have k := contMDiffOn_of_rightInverse (I := I) (J := I) (f := f) (g := g) (s := univ)
    (t := univ) isOpen_univ isOpen_univ (ContMDiff.contMDiffOn (hf : ContMDiff I I ∞ f))
    hg.continuousOn (mapsTo_univ _ _) (fun y _ => hfg y) (fun y _ => hd (g y))
    (fun y _ => LinearMap.surjective_of_injective
      (f := ((show E →L[ℝ] E from mfderiv I I f (g y)) : E →ₗ[ℝ] E)) (hd (g y)))
  exact contMDiffOn_univ.1 k

theorem exists_face_retraction_at (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M) (hσ : σ.IsSliceOf Θ 0) (y : M) :
    ∃ V : Set (M × unitInterval), IsOpen V ∧ (y, 0) ∈ V ∧ ∃ π : M × unitInterval → M,
      Θ.SmoothOn σ π V ∧ (∀ x, (x, (0 : unitInterval)) ∈ V → π (x, 0) = x) ∧
      ∀ p ∈ V, (π p ∈ (manifoldModel (n + 1)).boundary M ↔
        p.1 ∈ (manifoldModel (n + 1)).boundary M) := by
  have : Nonempty M := ⟨y⟩
  set F := endFaceData Θ hc 0 (Or.inl rfl) with hF
  set α := F.structure' with hα
  have αs : σ.Smooth α id := F.smooth_lift hσ.1
  have αι : α.Smooth Θ (fun y : M => (y, (0 : unitInterval))) := F.smooth_incl
  have back : α.Smooth σ id :=
    smooth_of_injective_inverse σ α (f := id) (g := id) αs continuous_id (fun _ => rfl) fun x =>
      injective_mfderiv_of_injective_comp σ α Θ (g := fun y : M => (y, (0 : unitInterval)))
        (f := id) αι αs x (hσ.2 x)
  obtain ⟨e, he, ye, h⟩ := exists_end_chart Θ hc y 0 (Or.inl rfl)
  have ae : F.Adapted e := by
    intro p hp
    refine Iff.trans ?_ (h p hp).2.symm
    exact ⟨fun ⟨x, hx⟩ => hx ▸ rfl, fun k => ⟨p.1, Prod.ext rfl k.symm⟩⟩
  obtain ⟨r, rs, rv, rf⟩ := F.exists_retract he ae
  refine ⟨F.retractDomain e, F.isOpen_retractDomain e, F.mem_retractDomain ae ye, r, ?_, ?_, ?_⟩
  · have q := SmoothOn.trans rs (Smooth.smoothOn back univ) (mapsTo_univ _ _)
    exact q
  · intro x hx
    exact rf x hx.1
  · intro p hp
    have q := rv p hp
    have w : F.lam (F.mu (slabModel n (e p))) ∈ range (slabModel n) := by
      refine F.into _ (F.proj _ (mem_range_self _))
    have qs : (r p, (0 : unitInterval)) ∈ e.source := by
      rw [q]
      exact e.map_target hp.2
    have ev : e.extend (slabModel n) (r p, 0) = F.lam (F.mu (slabModel n (e p))) := by
      change slabModel n (e (r p, 0)) = _
      rw [q, e.right_inv hp.2, (slabModel n).right_inv w]
    have sc : spaceCoord n (e.extend (slabModel n) (r p, 0))
        = spaceCoord n (e.extend (slabModel n) p) := by
      rw [ev]
      rfl
    refine Iff.trans (h _ qs).1.symm ?_
    rw [sc]
    exact (h p hp.1).1

theorem transition_time_derivative {X : Type*} [TopologicalSpace X]
    (Θ : DiffStructure (slabModel n) X)
    {e d : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))}
    (he : e ∈ Θ.atlas) (hd : d ∈ Θ.atlas) {z : X} (hz : z ∈ e.source) (hz' : z ∈ d.source)
    (h0 : timeCoord n (e.extend (slabModel n) z) = 0)
    (h0' : timeCoord n (d.extend (slabModel n) z) = 0)
    (face : ∀ p ∈ e.source, p ∈ d.source → timeCoord n (e.extend (slabModel n) p) = 0 →
      timeCoord n (d.extend (slabModel n) p) = 0) :
    ∃ L : SlabSpace n →L[ℝ] ℝ,
      HasFDerivWithinAt (fun v => timeCoord n (d.extend (slabModel n)
        ((e.extend (slabModel n)).symm v))) L (range (slabModel n)) (e.extend (slabModel n) z) ∧
      0 < L ((timeFace n).axis ()) := by
  have key : (let _ := Θ.chartedSpace; e ∈ IsManifold.maximalAtlas (slabModel n) ∞ X) ∧
      (let _ := Θ.chartedSpace; d ∈ IsManifold.maximalAtlas (slabModel n) ∞ X) := by
    refine ⟨?_, ?_⟩
    · let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas he
    · let _ := Θ.chartedSpace
      have := Θ.isManifold
      exact IsManifold.subset_maximalAtlas hd
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  obtain ⟨me, md⟩ := key
  set K := slabModel n with hK
  set v₀ := e.extend K z with hv₀
  have vr : v₀ ∈ range K := ⟨e z, rfl⟩
  have vz : (e.extend K).symm v₀ = z := e.extend_left_inv hz
  set T : SlabSpace n → SlabSpace n := ⇑(K.extendCoordChange e d) with hT
  set S : Set (SlabSpace n) := (K.extendCoordChange e d).source with hS
  have v0S : v₀ ∈ S := by
    rw [hS, ← OpenPartialHomeomorph.extend_image_source_inter]
    exact mem_image_of_mem _ ⟨hz, hz'⟩
  have mS : S ∈ 𝓝[range K] v₀ := K.extendCoordChange_source_mem_nhdsWithin v0S
  have dT : ContDiffOn ℝ ∞ T S := K.contDiffOn_extendCoordChange me md
  set A := fderivWithin ℝ T S v₀ with hA
  have hTd : HasFDerivWithinAt T A (range K) v₀ :=
    (((dT v₀ v0S).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin mS
  have inv : A.IsInvertible := K.isInvertible_fderivWithin_extendCoordChange (by simp) me md v0S
  have Asur : Surjective A := by
    obtain ⟨Q, hQ⟩ := inv
    rw [← hQ]
    exact Q.surjective
  set κ := timeCoord n with hκ
  set L := κ.comp A with hL
  have hL' : HasFDerivWithinAt (fun v => κ (T v)) L (range K) v₀ :=
    κ.hasFDerivAt.comp_hasFDerivWithinAt v₀ hTd
  have T0 : κ (T v₀) = 0 := by
    change κ (d.extend K ((e.extend K).symm v₀)) = 0
    rw [vz]
    exact h0'
  have sv : 0 ≤ spaceCoord n v₀ := by
    have r := vr
    rw [hK, range_slabModel] at r
    exact r.1
  have line : ∀ w : SlabSpace n, 0 ≤ κ w → (0 ≤ spaceCoord n w) →
      MapsTo (fun t : ℝ => v₀ + t • w) (Ici 0) (range K) := by
    intro w a b t ht
    rw [hK, range_slabModel]
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, smul_eq_mul]
      exact add_nonneg sv (mul_nonneg ht b)
    · change 0 ≤ κ (v₀ + t • w)
      rw [map_add, map_smul, smul_eq_mul, show κ v₀ = 0 from h0, zero_add]
      exact mul_nonneg ht a
  have der : ∀ w : SlabSpace n, 0 ≤ κ w → 0 ≤ spaceCoord n w →
      HasDerivWithinAt (fun t : ℝ => κ (T (v₀ + t • w))) (L w) (Ici 0) 0 := by
    intro w a b
    have l : HasDerivWithinAt (fun t : ℝ => v₀ + t • w) w (Ici 0) 0 := by
      have q := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v₀
      rw [one_smul] at q
      exact q.hasDerivWithinAt
    have b0 : v₀ + (0 : ℝ) • w = v₀ := by rw [zero_smul, add_zero]
    have q : HasFDerivWithinAt (fun v => κ (T v)) L (range K) (v₀ + (0 : ℝ) • w) := by
      rw [b0]
      exact hL'
    have r := q.comp_hasDerivWithinAt (0 : ℝ) l (line w a b)
    exact r
  have tangent0 : ∀ w : SlabSpace n, κ w = 0 → 0 ≤ spaceCoord n w → L w = 0 := by
    intro w a b
    have d1 := der w a.ge b
    have ev : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), κ (T (v₀ + t • w)) = 0 := by
      have b0 : v₀ + (0 : ℝ) • w = v₀ := by rw [zero_smul, add_zero]
      have tn : Tendsto (fun t : ℝ => v₀ + t • w) (𝓝[Ici 0] 0) (𝓝[range K] v₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have k : Continuous fun t : ℝ => v₀ + t • w := by fun_prop
          have := k.tendsto 0
          rw [b0] at this
          exact this.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun t ht => line w a.ge b ht
      have tg : (e.extend K).target ∈ 𝓝[range K] v₀ := e.extend_target_mem_nhdsWithin hz
      have sm : ∀ᶠ v in 𝓝[range K] v₀, (e.extend K).symm v ∈ d.source := by
        have c : ContinuousWithinAt (e.extend K).symm (range K) v₀ :=
          (e.continuousAt_extend_symm (I := K) hz).continuousWithinAt
        exact c.preimage_mem_nhdsWithin (vz.symm ▸ d.open_source.mem_nhds hz')
      filter_upwards [tn.eventually tg, tn.eventually sm, self_mem_nhdsWithin] with t m1 m2 ht
      have p1 : (e.extend K).symm (v₀ + t • w) ∈ e.source := by
        have := (e.extend K).map_target m1
        rwa [e.extend_source] at this
      have p2 : timeCoord n (e.extend K ((e.extend K).symm (v₀ + t • w))) = 0 := by
        rw [(e.extend K).right_inv m1, map_add, map_smul,
          show timeCoord n v₀ = 0 from h0, show timeCoord n w = 0 from a, smul_zero, add_zero]
      exact face _ p1 m2 p2
    have d2 : HasDerivWithinAt (fun t : ℝ => κ (T (v₀ + t • w))) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ev ?_
      rw [zero_smul, add_zero]
      exact T0
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d1 d2
  have tangent : ∀ w : SlabSpace n, κ w = 0 → L w = 0 := by
    intro w a
    rcases le_total 0 (spaceCoord n w) with b | b
    · exact tangent0 w a b
    have k := tangent0 (-w) (by rw [map_neg, a, neg_zero]) (by rw [map_neg]; exact neg_nonneg.2 b)
    rw [map_neg, neg_eq_zero] at k
    exact k
  set a := (timeFace n).axis () with ha
  have a1 : κ a = 1 := (timeFace n).self ()
  have a2 : spaceCoord n a = 0 := by
    change (0 : Fin (n + 1) → ℝ) 0 = 0
    rfl
  have nonneg : 0 ≤ L a := by
    have d1 := der a (a1 ▸ zero_le_one) a2.ge
    refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
      (d1.mono Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have t0 : (0 : ℝ) < t := ht
    rw [slope_def_field, zero_smul, add_zero, T0, sub_zero, sub_zero]
    refine div_nonneg ?_ t0.le
    have m : T (v₀ + t • a) ∈ range K := ⟨_, rfl⟩
    rw [hK, range_slabModel] at m
    exact m.2
  refine ⟨L, hL', lt_of_le_of_ne nonneg fun zero => ?_⟩
  have Lz : L = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    have s := tangent (w - κ w • a) (by rw [map_sub, map_smul, a1, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, ← zero, smul_zero, sub_zero] at s
    exact s
  obtain ⟨u, hu⟩ := Asur a
  have : κ a = 0 := by
    rw [← hu]
    exact congrArg (fun Q : SlabSpace n →L[ℝ] ℝ => Q u) Lz
  rw [a1] at this
  exact one_ne_zero this

theorem exists_interior_coordinates [SigmaCompactSpace M] [Nonempty M]
    (σ : DiffStructure (manifoldModel (n + 1)) M) :
    ∃ (q : ℕ) (W : Set (EuclideanSpace ℝ (Fin q))) (κ : EuclideanSpace ℝ (Fin q) → M)
      (e : M → EuclideanSpace ℝ (Fin q)), IsOpen W ∧
      (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))).SmoothOn σ κ W ∧
      σ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))) e
        ((manifoldModel (n + 1)).boundary M)ᶜ ∧
      (∀ x ∉ (manifoldModel (n + 1)).boundary M, e x ∈ W ∧ κ (e x) = x) ∧
      ∀ v ∈ W, κ v ∉ (manifoldModel (n + 1)).boundary M := by
  classical
  have Ac : IsClosed ((manifoldModel (n + 1)).boundary M) := isClosed_halfSpaceBoundary
  set N : Opens M := ⟨((manifoldModel (n + 1)).boundary M)ᶜ, Ac.isOpen_compl⟩ with hN
  have Nne : Nonempty N := by
    obtain ⟨y⟩ := ‹Nonempty M›
    obtain ⟨x, -, hx⟩ := mem_closure_iff.1 (mem_closure_compl_boundary (n := n) y) univ
      isOpen_univ (mem_univ _)
    exact ⟨⟨x, hx⟩⟩
  have hb : (manifoldModel (n + 1)).boundary N = ∅ := by
    rw [ModelWithCorners.boundary_open]
    exact eq_empty_of_forall_notMem fun x hx => x.2 hx
  set α := σ.restrict N with hα
  have cov : ∀ x : N, ∃ e ∈ α.atlas, x ∈ e.source ∧ e x ∈ (interiorModel n).source := by
    intro x
    obtain ⟨e, he, hx⟩ := α.cover x
    exact ⟨e, he, hx, interior_pos hb hx⟩
  set α' := α.transport (interiorModel n) cov with hα'
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) M
  obtain ⟨q, emb, Wρ, ρr, es, Wo, eW, ρs, ρe⟩ :
      ∃ (q : ℕ) (emb : N → EuclideanSpace ℝ (Fin q)) (Wρ : Set (EuclideanSpace ℝ (Fin q)))
        (ρr : EuclideanSpace ℝ (Fin q) → N),
        α.Smooth (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))) emb ∧
        IsOpen Wρ ∧ range emb ⊆ Wρ ∧
        (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))).SmoothOn α ρr Wρ
        ∧ ∀ x, ρr (emb x) = x := by
    have back := (smooth_transport α (interiorModel n) cov).2
    have forth := (smooth_transport α (interiorModel n) cov).1
    rw [← hα'] at back forth
    let _ : ChartedSpace (Fin (n + 1) → ℝ) N := α'.chartedSpace
    have : IsManifold (SmoothCobordism.closedModel (n + 1)) ∞ N := α'.isManifold
    obtain ⟨q, emb, es, inv⟩ := Collaring.exists_embedding_with_local_inverses (n := n + 1)
      (B := N)
    obtain ⟨Wρ, ρr, Wo, eW, ρs, ρe⟩ := Collaring.exists_retraction_of_local_inverses es inv
    set τ := ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)) with hτ
    have a : α'.Smooth τ emb := by
      refine (smooth_vector_iff α' emb).2 ?_
      exact es
    have b : τ.SmoothOn α' ρr Wρ := by
      refine (smoothOn_iff_restrict τ α' ρr ⟨Wρ, Wo⟩).2 ?_
      have v : (τ.restrict ⟨Wρ, Wo⟩).Smooth τ Subtype.val :=
        τ.smooth_comap Wo.isOpenEmbedding_subtypeVal
      have v' := (smooth_vector_iff (τ.restrict ⟨Wρ, Wo⟩) _).1 v
      let _ := (τ.restrict ⟨Wρ, Wo⟩).chartedSpace
      change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
        (ρr ∘ (Subtype.val : (⟨Wρ, Wo⟩ : Opens _) → _))
      exact ρs.comp_contMDiff v' fun y => y.2
    refine ⟨q, emb, Wρ, ρr, a.comp forth, Wo, eW, ?_, ρe⟩
    have c : α'.SmoothOn α id univ := Smooth.smoothOn back univ
    exact SmoothOn.trans (γ := α) (g := id) b c (mapsTo_univ _ _)
  set e : M → EuclideanSpace ℝ (Fin q) := fun x => if h : x ∈ N then emb ⟨x, h⟩ else 0 with he
  have eN : e ∘ (Subtype.val : N → M) = emb := funext fun x => dite_eq_left x.2
  have val : α.Smooth σ Subtype.val := σ.smooth_comap N.isOpen.isOpenEmbedding_subtypeVal
  refine ⟨q, Wρ, Subtype.val ∘ ρr, e, Wo, ?_, ?_, fun x hx => ?_, fun v _ => (ρr v).2⟩
  · exact SmoothOn.trans ρs (Smooth.smoothOn val univ) (mapsTo_univ _ _)
  · refine (smoothOn_iff_restrict σ _ e N).2 ?_
    rw [eN]
    exact es
  · have k : e x = emb ⟨x, hx⟩ := dite_eq_left hx
    rw [k]
    exact ⟨eW (mem_range_self _), congrArg Subtype.val (ρe _)⟩

theorem contMDiffOn_symm_of_openEmbedding {E H E' H' X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
    [Nonempty X] {c : X → Y} (h : IsSmoothOpenEmbedding I J c) :
    ContMDiffOn J I ∞ (invFun c) (range c) := by
  rintro _ ⟨z, rfl⟩
  have hz := h.isLocalDiffeomorph z
  have s : ContMDiffAt J I ∞ hz.localInverse (c z) := hz.contMDiffAt_localInverse
  refine (s.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hz.localInverse_open_source.mem_nhds hz.localInverse_mem_source] with y hy
  conv_lhs => rw [← hz.localInverse_right_inv hy]
  exact leftInverse_invFun h.isOpenEmbedding.injective _

theorem exists_collar_coordinates_charted [SigmaCompactSpace M] [Nonempty M]
    [IsManifold (manifoldModel (n + 1)) ∞ M] :
    ∃ (q : ℕ) (W : Set (EuclideanSpace ℝ (Fin q)))
      (κ : EuclideanSpace ℝ (Fin q) × Collaring.Time → M) (K : Set M)
      (b : M → EuclideanSpace ℝ (Fin q)) (τ : M → ℝ), IsOpen W ∧ IsOpen K ∧
      (manifoldModel (n + 1)).boundary M ⊆ K ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin q)).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ κ
        (W ×ˢ univ) ∧
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ b K ∧
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ τ K ∧
      (∀ x ∈ K, b x ∈ W ∧ 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ (manifoldModel (n + 1)).boundary M) ∧
        κ (b x, Collaring.atTime (τ x)) = x) ∧
      ∀ v ∈ W, ∀ t, κ (v, t) ∈ (manifoldModel (n + 1)).boundary M ↔ t = 0 := by
  classical
  cases isEmpty_or_nonempty ((manifoldModel (n + 1)).boundary M) with
  | inl h =>
    have e : (manifoldModel (n + 1)).boundary M = ∅ :=
      eq_empty_of_forall_notMem fun x hx => h.false ⟨x, hx⟩
    obtain ⟨y⟩ := ‹Nonempty M›
    refine ⟨0, ∅, fun _ => y, ∅, fun _ => 0, fun _ => 0, isOpen_empty, isOpen_empty, e.subset,
      contMDiffOn_const, contMDiffOn_const, contMDiffOn_const, fun x hx => hx.elim,
      fun v hv => hv.elim⟩
  | inr h =>
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) M
  obtain ⟨q, eB, es, inv⟩ := Collaring.exists_embedding_with_local_inverses (n := n)
    (B := (manifoldModel (n + 1)).boundary M)
  obtain ⟨W, ρ, Wo, eW, ρs, ρe⟩ := Collaring.exists_retraction_of_local_inverses es inv
  obtain ⟨c, cs, c0⟩ := Collaring.exists_boundary_collar (n := n) (M := M)
  have : Nonempty ((manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1) :=
    ⟨(h.some, 0)⟩
  have inj : Injective c := cs.isOpenEmbedding.injective
  have back : ∀ z, invFun c (c z) = z := leftInverse_invFun inj
  have bd : ∀ z, c z ∈ (manifoldModel (n + 1)).boundary M ↔ z.2 = (0 : Collaring.Time) := by
    intro z
    constructor
    · intro k
      have a : c (⟨c z, k⟩, 0) = c z := c0 _
      exact (congrArg Prod.snd (inj a)).symm
    · intro k
      have a : z = (z.1, 0) := Prod.ext rfl k
      rw [a]
      have b : c (z.1, 0) = z.1.1 := c0 _
      rw [b]
      exact z.1.2
  have ic := contMDiffOn_symm_of_openEmbedding cs
  refine ⟨q, W, fun z => c (ρ z.1, z.2), range c, fun x => eB (invFun c x).1,
    fun x => Collaring.time (invFun c x).2, Wo, cs.isOpenEmbedding.isOpen_range,
    fun x hx => ⟨(⟨x, hx⟩, 0), c0 _⟩, ?_, ?_, ?_, ?_, fun v _ t => bd (ρ v, t)⟩
  · have a : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin q)).prod (𝓡∂ 1))
        ((closedModel n).prod (𝓡∂ 1)) ∞
        (fun z : EuclideanSpace ℝ (Fin q) × Collaring.Time => (ρ z.1, z.2)) (W ×ˢ univ) :=
      (ρs.comp contMDiff_fst.contMDiffOn fun z hz => hz.1).prodMk contMDiff_snd.contMDiffOn
    exact (cs.isLocalDiffeomorph.contMDiff.of_le le_rfl).comp_contMDiffOn a
  · exact es.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn ic)
  · exact Collaring.contMDiff_time.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn ic)
  · rintro _ ⟨z, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change eB (invFun c (c z)).1 ∈ W
      rw [back]
      exact eW (mem_range_self _)
    · exact Collaring.time_nonneg _
    · change Collaring.time (invFun c (c z)).2 = 0 ↔ _
      rw [back, bd]
      constructor
      · intro k
        rw [← Collaring.atTime_time z.2, k]
        exact Collaring.atTime_time (0 : Collaring.Time)
      · intro k
        rw [k]
        rfl
    · change c (ρ (eB (invFun c (c z)).1), Collaring.atTime (Collaring.time (invFun c (c z)).2)) = c z
      rw [back, ρe, Collaring.atTime_time]

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem exists_face_extension [SigmaCompactSpace M] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (t : M × unitInterval → Set F) (ht : ∀ p, Convex ℝ (t p))
    (loc : ∀ p, ∃ U : Set (M × unitInterval), IsOpen U ∧ p ∈ U ∧ ∃ g : M × unitInterval → F,
      (letI := Θ.chartedSpace; ContMDiffOn (slabModel n) 𝓘(ℝ, F) ∞ g U) ∧ ∀ q ∈ U, g q ∈ t q) :
    ∃ g : M × unitInterval → F,
      (letI := Θ.chartedSpace; ContMDiff (slabModel n) 𝓘(ℝ, F) ∞ g) ∧ ∀ p, g p ∈ t p := by
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (slabModel n)
    (M := M × unitInterval) (n := (⊤ : ℕ∞)) (F := F) (t := t) ht fun p => by
      obtain ⟨U, Uo, pU, g, gs, gt⟩ := loc p
      exact ⟨U, Uo.mem_nhds pU, g, gs, gt⟩
  exact ⟨g, g.contMDiff, hg⟩

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem exists_collar_coordinates [SigmaCompactSpace M] [Nonempty M]
    (σ : DiffStructure (manifoldModel (n + 1)) M) :
    letI := σ.chartedSpace
    ∃ (q : ℕ) (W : Set (EuclideanSpace ℝ (Fin q)))
      (κ : EuclideanSpace ℝ (Fin q) × Collaring.Time → M) (K : Set M)
      (b : M → EuclideanSpace ℝ (Fin q)) (τ : M → ℝ), IsOpen W ∧ IsOpen K ∧
      σ.boundary ⊆ K ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin q)).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ κ
        (W ×ˢ univ) ∧
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ b K ∧
      ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ τ K ∧
      (∀ x ∈ K, b x ∈ W ∧ 0 ≤ τ x ∧ (τ x = 0 ↔ x ∈ σ.boundary) ∧
        κ (b x, Collaring.atTime (τ x)) = x) ∧
      ∀ v ∈ W, ∀ t, κ (v, t) ∈ σ.boundary ↔ t = 0 := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  exact exists_collar_coordinates_charted (n := n) (M := M)

theorem convex_of_imp {F : Type*} [AddCommGroup F] [Module ℝ F] (P : Prop) {S : Set F}
    (h : Convex ℝ S) : Convex ℝ {v : F | P → v ∈ S} := by
  by_cases p : P
  · have e : {v : F | P → v ∈ S} = S := by
      ext v
      exact ⟨fun k => k p, fun k _ => k⟩
    rw [e]
    exact h
  · have e : {v : F | P → v ∈ S} = univ := eq_univ_of_forall fun v k => (p k).elim
    rw [e]
    exact convex_univ

theorem exists_face_retraction [SigmaCompactSpace M] [Nonempty M]
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M) (hσ : σ.IsSliceOf Θ 0)
    (P : Opens (M × unitInterval)) (eP : Θ.restrict P = (σ.prod interval).restrict P)
    {F : Set (M × unitInterval)} (Fc : IsClosed F) (FP : F ⊆ P) :
    ∃ (G : Set (M × unitInterval)) (r : M × unitInterval → M), IsOpen G ∧
      Θ.SmoothOn σ r G ∧ (∀ p : M × unitInterval, p.2 = 0 ∨ p ∈ F → p ∈ G ∧ r p = p.1) ∧
      ∀ p ∈ G, (r p ∈ (manifoldModel (n + 1)).boundary M ↔
        p.1 ∈ (manifoldModel (n + 1)).boundary M) := by
  classical
  set A : Set M := (manifoldModel (n + 1)).boundary M with hA
  have Ac : IsClosed A := isClosed_halfSpaceBoundary
  have σA : σ.boundary = A := DiffStructure.boundary_eq σ
  obtain ⟨qN, WN, κN, eN, WNo, κNs, eNs, eNp, κNA⟩ := exists_interior_coordinates σ
  obtain ⟨q, W, κ, K, b, τ, Wo, Ko, AK, κs, bs, τs, Kp, κA⟩ := exists_collar_coordinates σ
  rw [σA] at AK
  simp only [σA] at Kp κA
  obtain ⟨O, Oo, AO, OK⟩ := normal_exists_closure_subset Ac Ko AK
  obtain ⟨lam, lams, lamp⟩ : ∃ g : M → ℝ, σ.Smooth Windowblind.lineStructure g ∧
      ∀ x, g x ∈ {v : ℝ | (x ∈ A → v = 1) ∧ (x ∉ O → v = 0)} := by
    refine exists_smooth_forall_mem_convex σ (fun x => ?_) fun x => ?_
    · exact (convex_of_imp _ (convex_singleton (1 : ℝ))).inter
        (convex_of_imp _ (convex_singleton (0 : ℝ)))
    by_cases hx : x ∈ A
    · refine ⟨1, ?_⟩
      filter_upwards [Oo.mem_nhds (AO hx)] with y hy
      exact ⟨fun _ => rfl, fun k => (k hy).elim⟩
    · refine ⟨0, ?_⟩
      filter_upwards [Ac.isOpen_compl.mem_nhds hx] with y hy
      exact ⟨fun k => (hy k).elim, fun _ => rfl⟩
  have lamA : ∀ x ∈ A, lam x = 1 := fun x hx => (lamp x).1 hx
  have lamO : ∀ x, lam x ≠ 0 → x ∈ O := fun x h => by
    by_contra k
    exact h ((lamp x).2 k)
  choose V Vo yV π πs πf πA using exists_face_retraction_at Θ hc σ hσ
  have corner : ∀ y ∈ A, ∀ s : unitInterval, ∃ e ∈ Θ.atlas, (y, s) ∈ e.source ∧
      ∀ p ∈ e.source, (spaceCoord n (e.extend (slabModel n) p) = 0 ↔ p.1 ∈ A) := by
    intro y hy s
    obtain ⟨e, he, ye, h⟩ := exists_corner_chart Θ hc hy s
    exact ⟨e, he, ye, fun p hp => (h p hp).1⟩
  have lc : letI := σ.chartedSpace; ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ lam :=
    (smooth_vector_iff σ lam).1 lams
  have eNm := contMDiffOn_vector_of_smoothOn σ eN Aᶜ Ac.isOpen_compl eNs
  have κNm : letI := σ.chartedSpace
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin qN)) (manifoldModel (n + 1)) ∞ κN WN := by
    exact contMDiffOn_of_vector_smoothOn σ κN WN WNo κNs
  have fstP : Θ.SmoothOn σ Prod.fst P := by
    have a : Θ.SmoothOn (σ.prod interval) id P := smoothOn_id_of_restrict_eq eP
    exact SmoothOn.trans a (Smooth.smoothOn (smooth_fst σ interval) univ) (mapsTo_univ _ _)
  have sect : ∀ p : M × unitInterval, p.2 = 0 ∨ p ∈ F →
      ∃ (U : Set (M × unitInterval)) (ρ : M × unitInterval → M), IsOpen U ∧ p ∈ U ∧ ρ p = p.1 ∧
        Θ.SmoothOn σ ρ U ∧ (∀ q ∈ U, q.2 = 0 ∨ q ∈ F → ρ q = q.1) ∧
        ∀ q ∈ U, (ρ q ∈ A ↔ q.1 ∈ A) := by
    intro p hp
    by_cases h : p ∈ F
    · exact ⟨P, Prod.fst, P.isOpen, FP h, rfl, fstP, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩
    have p0 : p.2 = 0 := hp.resolve_right h
    have pe : p = (p.1, 0) := Prod.ext rfl p0
    have pV : p ∈ V p.1 := pe.symm ▸ yV p.1
    refine ⟨V p.1 ∩ Fᶜ, π p.1, (Vo _).inter Fc.isOpen_compl, ⟨pV, h⟩, ?_,
      (πs p.1).restrictSet inter_subset_left, fun q hq c => ?_, fun q hq => πA p.1 q hq.1⟩
    · conv_lhs => rw [pe]
      exact πf p.1 p.1 (yV p.1)
    · have q0 : q.2 = 0 := c.resolve_right hq.2
      have qe : q = (q.1, 0) := Prod.ext rfl q0
      conv_lhs => rw [qe]
      exact πf p.1 q.1 (qe ▸ hq.1)
  have Tc : IsClosed {q : M × unitInterval | q.2 = 0 ∨ q ∈ F} :=
    (isClosed_eq continuous_snd continuous_const).union Fc
  obtain ⟨s, ss, sp⟩ := exists_face_extension Θ (fun p => {v : ℝ |
      (p.2 = 0 ∨ p ∈ F → p.1 ∈ closure O → v ∈ ({τ p.1} : Set ℝ)) ∧
      (p.1 ∈ A → v ∈ ({0} : Set ℝ)) ∧ (p.1 ∉ A → v ∈ Ioi 0)})
    (fun p => (convex_of_imp _ (convex_of_imp _ (convex_singleton _))).inter
      ((convex_of_imp _ (convex_singleton _)).inter (convex_of_imp _ (convex_Ioi _))))
    (by
      have Ec : IsClosed {q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ q.1 ∈ closure O} :=
        Tc.inter (isClosed_closure.preimage continuous_fst)
      intro p
      let _ := σ.chartedSpace
      let _ := Θ.chartedSpace
      have := Θ.isManifold
      by_cases h1 : (p.2 = 0 ∨ p ∈ F) ∧ p.1 ∈ closure O
      · obtain ⟨U, ρ, Uo, pU, ρp, ρs, ρf, ρA⟩ := sect p h1.1
        have ρm : ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ ρ U := ρs
        refine ⟨U ∩ ρ ⁻¹' K, ρm.continuousOn.isOpen_inter_preimage Uo Ko,
          ⟨pU, show ρ p ∈ K from ρp.symm ▸ OK h1.2⟩, τ ∘ ρ, ?_,
          fun q hq => ⟨fun q0 _ => ?_, fun qA => ?_, fun qA => ?_⟩⟩
        · exact (show ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ τ K from τs).comp
            (ρm.mono inter_subset_left) fun q hq => hq.2
        · change τ (ρ q) = τ q.1
          rw [ρf q hq.1 q0]
        · exact ((Kp _ hq.2).2.2.1).2 ((ρA q hq.1).2 qA)
        · exact lt_of_le_of_ne (Kp _ hq.2).2.1 fun k =>
            qA ((ρA q hq.1).1 ((Kp _ hq.2).2.2.1.1 k.symm))
      by_cases h2 : p.1 ∈ A
      · obtain ⟨e, he, pe, h⟩ := corner p.1 h2 p.2
        refine ⟨e.source ∩ {q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ q.1 ∈ closure O}ᶜ,
          e.open_source.inter Ec.isOpen_compl, ⟨pe, h1⟩,
          fun q => spaceCoord n (e.extend (slabModel n) q), ?_,
          fun q hq => ⟨fun q0 qc => (hq.2 ⟨q0, qc⟩).elim, fun qA => (h q hq.1).2 qA,
            fun qA => ?_⟩⟩
        · have me : e ∈ IsManifold.maximalAtlas (slabModel n) ∞ (M × unitInterval) :=
            IsManifold.subset_maximalAtlas he
          have a : ContMDiffOn (slabModel n) 𝓘(ℝ, SlabSpace n) ∞ (e.extend (slabModel n))
              e.source :=
            (slabModel n).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas me)
          exact ((spaceCoord n).contDiff.contMDiff.comp_contMDiffOn a).mono inter_subset_left
        · have m := mem_range_self (f := slabModel n) (e q)
          rw [range_slabModel] at m
          exact lt_of_le_of_ne m.1 fun k => qA ((h q hq.1).1 k.symm)
      refine ⟨Prod.fst ⁻¹' Aᶜ ∩ {q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ q.1 ∈ closure O}ᶜ,
        (Ac.isOpen_compl.preimage continuous_fst).inter Ec.isOpen_compl, ⟨h2, h1⟩,
        fun _ => 1, contMDiffOn_const, fun q hq => ⟨fun q0 qc => (hq.2 ⟨q0, qc⟩).elim,
          fun qA => (hq.1 qA).elim, fun _ => zero_lt_one' ℝ⟩⟩)
  obtain ⟨vB, vBs, vBp⟩ := exists_face_extension Θ (fun p => {v : EuclideanSpace ℝ (Fin q) |
      p.2 = 0 ∨ p ∈ F → p.1 ∈ closure O → v ∈ ({b p.1} : Set _)})
    (fun p => convex_of_imp _ (convex_of_imp _ (convex_singleton _)))
    (by
      have Ec : IsClosed {q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ q.1 ∈ closure O} :=
        Tc.inter (isClosed_closure.preimage continuous_fst)
      intro p
      let _ := σ.chartedSpace
      let _ := Θ.chartedSpace
      by_cases h1 : (p.2 = 0 ∨ p ∈ F) ∧ p.1 ∈ closure O
      · obtain ⟨U, ρ, Uo, pU, ρp, ρs, ρf, -⟩ := sect p h1.1
        have ρm : ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ ρ U := ρs
        refine ⟨U ∩ ρ ⁻¹' K, ρm.continuousOn.isOpen_inter_preimage Uo Ko,
          ⟨pU, show ρ p ∈ K from ρp.symm ▸ OK h1.2⟩, b ∘ ρ, ?_, fun q hq q0 _ => ?_⟩
        · exact (show ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ b K
            from bs).comp (ρm.mono inter_subset_left) fun q hq => hq.2
        · change b (ρ q) = b q.1
          rw [ρf q hq.1 q0]
      exact ⟨{q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ q.1 ∈ closure O}ᶜ, Ec.isOpen_compl, h1,
        fun _ => 0, contMDiffOn_const, fun q hq q0 qc => (hq ⟨q0, qc⟩).elim⟩)
  obtain ⟨vN, vNs, vNp⟩ := exists_face_extension Θ (fun p => {v : EuclideanSpace ℝ (Fin qN) |
      p.2 = 0 ∨ p ∈ F → lam p.1 ≤ 7 / 8 → v ∈ ({eN p.1} : Set _)})
    (fun p => convex_of_imp _ (convex_of_imp _ (convex_singleton _)))
    (by
      have Ec : IsClosed {q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ lam q.1 ≤ 7 / 8} :=
        Tc.inter (isClosed_le (lams.continuous.comp continuous_fst) continuous_const)
      intro p
      let _ := σ.chartedSpace
      let _ := Θ.chartedSpace
      by_cases h1 : (p.2 = 0 ∨ p ∈ F) ∧ lam p.1 ≤ 7 / 8
      · obtain ⟨U, ρ, Uo, pU, ρp, ρs, ρf, -⟩ := sect p h1.1
        have ρm : ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ ρ U := ρs
        have pA : p.1 ∉ A := fun k => by
          have := h1.2
          rw [lamA _ k] at this
          norm_num at this
        refine ⟨U ∩ ρ ⁻¹' Aᶜ, ρm.continuousOn.isOpen_inter_preimage Uo Ac.isOpen_compl,
          ⟨pU, show ρ p ∈ Aᶜ from ρp.symm ▸ pA⟩, eN ∘ ρ, ?_, fun q hq q0 _ => ?_⟩
        · exact eNm.comp (ρm.mono inter_subset_left) fun q hq => hq.2
        · change eN (ρ q) = eN q.1
          rw [ρf q hq.1 q0]
      exact ⟨{q : M × unitInterval | (q.2 = 0 ∨ q ∈ F) ∧ lam q.1 ≤ 7 / 8}ᶜ, Ec.isOpen_compl, h1,
        fun _ => 0, contMDiffOn_const, fun q hq q0 qc => (hq ⟨q0, qc⟩).elim⟩)
  obtain ⟨χ₀, χs, χp⟩ := exists_face_extension Θ (fun p => {v : ℝ |
      (p.2 = 0 ∨ p ∈ F → v ∈ ({1 - lam p.1} : Set ℝ)) ∧ (p.1 ∈ A → v ∈ ({0} : Set ℝ))})
    (fun p => (convex_of_imp _ (convex_singleton _)).inter (convex_of_imp _ (convex_singleton _)))
    (by
      intro p
      let _ := σ.chartedSpace
      let _ := Θ.chartedSpace
      by_cases h1 : p.2 = 0 ∨ p ∈ F
      · obtain ⟨U, ρ, Uo, pU, -, ρs, ρf, ρA⟩ := sect p h1
        have ρm : ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ ρ U := ρs
        refine ⟨U, Uo, pU, fun q => 1 - lam (ρ q), ?_, fun q hq => ⟨fun q0 => ?_, fun qA => ?_⟩⟩
        · have a : ContMDiffOn (slabModel n) 𝓘(ℝ, ℝ) ∞ (lam ∘ ρ) U := lc.comp_contMDiffOn ρm
          exact contMDiffOn_const.sub a
        · change 1 - lam (ρ q) = 1 - lam q.1
          rw [ρf q hq q0]
        · change 1 - lam (ρ q) = 0
          rw [lamA _ ((ρA q hq).2 qA), sub_self]
      exact ⟨{q : M × unitInterval | q.2 = 0 ∨ q ∈ F}ᶜ, Tc.isOpen_compl, h1,
        fun _ => 0, contMDiffOn_const, fun q hq => ⟨fun q0 => (hq q0).elim, fun _ => rfl⟩⟩)
  let _ := σ.chartedSpace
  let _ := Θ.chartedSpace
  have := σ.isManifold
  have := Θ.isManifold
  set k : ℝ → ℝ := fun v => Real.smoothTransition (2 * v - 1 / 2) with hk
  have kc : ContDiff ℝ ∞ k :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have k0 : ∀ v, k v = 0 ↔ v ≤ 1 / 4 := fun v => by
    change Real.smoothTransition (2 * v - 1 / 2) = 0 ↔ _
    rw [Real.smoothTransition.zero_iff_nonpos]
    constructor <;> intro h <;> linarith
  have k1 : ∀ v, 3 / 4 ≤ v → k v = 1 := fun v h =>
    Real.smoothTransition.one_of_one_le (by linarith)
  set χ : M × unitInterval → ℝ := fun p => k (χ₀ p) with hχ
  have χc : ContMDiff (slabModel n) 𝓘(ℝ, ℝ) ∞ χ := kc.contMDiff.comp χs
  have s0 : ∀ p, 0 ≤ s p := fun p => by
    by_cases h : p.1 ∈ A
    · exact ((sp p).2.1 h).ge
    · exact (show (0 : ℝ) < s p from (sp p).2.2 h).le
  set near : M × unitInterval → M := fun p => κ (vB p, Collaring.atTime (s p)) with hnear
  have nears : ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ near (vB ⁻¹' W) := by
    have a : ContMDiff (slabModel n) (𝓡∂ 1) ∞ fun p => Collaring.atTime (s p) :=
      Collaring.contMDiffOn_atTime.comp_contMDiff ss s0
    exact (show ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin q)).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
      κ (W ×ˢ univ) from κs).comp (vBs.prodMk a).contMDiffOn fun p hp => ⟨hp, mem_univ _⟩
  have nearA : ∀ p, vB p ∈ W → (near p ∈ A ↔ p.1 ∈ A) := by
    intro p hp
    refine (κA _ hp _).trans ⟨fun h => ?_, fun h => ?_⟩
    · by_contra c
      have t : Collaring.time (Collaring.atTime (s p)) = 0 := by
        rw [h]
        rfl
      rw [Collaring.time_atTime_of_nonneg (s0 p)] at t
      exact (show (0 : ℝ) < s p from (sp p).2.2 c).ne' t
    · have z : s p = 0 := (sp p).2.1 h
      rw [z]
      exact Collaring.atTime_time (0 : Collaring.Time)
  set blend : M × unitInterval → EuclideanSpace ℝ (Fin qN) :=
    fun p => (1 - χ p) • eN (near p) + χ p • vN p with hblend
  set r : M × unitInterval → M := fun p => if χ p = 0 then near p else κN (blend p) with hr
  have vc : Continuous vB := vBs.continuous
  have cc : Continuous χ₀ := χs.continuous
  set H : Set (M × unitInterval) := Prod.fst ⁻¹' Aᶜ ∩ ({p | 3 / 4 < χ₀ p} ∪ vB ⁻¹' W) with hH
  have Ho : IsOpen H := (Ac.isOpen_compl.preimage continuous_fst).inter
    ((isOpen_lt continuous_const cc).union (Wo.preimage vc))
  have blends : ContMDiffOn (slabModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin qN)) ∞ blend H := by
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases lt_or_ge (3 / 4) (χ₀ p) with h | h
    · refine vNs.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const cc).mem_nhds h] with x hx
      have e : χ x = 1 := k1 _ (le_of_lt hx)
      change (1 - χ x) • eN (near x) + χ x • vN x = vN x
      rw [e, sub_self, zero_smul, zero_add, one_smul]
    have pW : vB p ∈ W := hp.2.resolve_left (not_lt.2 h)
    have np : near p ∈ Aᶜ := fun c => hp.1 ((nearA p pW).1 c)
    have a : ContMDiffAt (slabModel n) (manifoldModel (n + 1)) ∞ near p :=
      nears.contMDiffAt ((Wo.preimage vc).mem_nhds pW)
    have c : ContMDiffAt (slabModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin qN)) ∞ (eN ∘ near) p :=
      (eNm.contMDiffAt (Ac.isOpen_compl.mem_nhds np)).comp p a
    exact ((contMDiffAt_const.sub χc.contMDiffAt).smul c).add (χc.contMDiffAt.smul vNs.contMDiffAt)
  set G : Set (M × unitInterval) := ({p | 3 / 4 < χ₀ p} ∪ vB ⁻¹' W) ∩
    ({p | χ₀ p < 1 / 4} ∪ (H ∩ blend ⁻¹' WN)) with hG
  have HWo : IsOpen (H ∩ blend ⁻¹' WN) := blends.continuousOn.isOpen_inter_preimage Ho WNo
  have Go : IsOpen G := ((isOpen_lt continuous_const cc).union (Wo.preimage vc)).inter
    ((isOpen_lt cc continuous_const).union HWo)
  have face : ∀ p : M × unitInterval, p.2 = 0 ∨ p ∈ F → p ∈ G ∧ r p = p.1 := by
    intro p hp
    obtain ⟨x, hx⟩ : ∃ x, x = p.1 := ⟨_, rfl⟩
    have cx : χ₀ p = 1 - lam x := hx ▸ (χp p).1 hp
    have nx : lam x ≠ 0 → vB p = b x ∧ x ∈ K ∧ near p = x := by
      intro h
      have xO : x ∈ closure O := subset_closure (lamO x h)
      have v : vB p = b x := by
        rw [hx]
        exact vBp p hp (hx ▸ xO)
      have t : s p = τ x := by
        rw [hx]
        exact (sp p).1 hp (hx ▸ xO)
      refine ⟨v, OK xO, ?_⟩
      change κ (vB p, Collaring.atTime (s p)) = x
      rw [v, t]
      exact (Kp x (OK xO)).2.2.2
    have one : p ∈ {p | 3 / 4 < χ₀ p} ∪ vB ⁻¹' W := by
      rcases lt_or_ge (lam x) (1 / 4) with h | h
      · refine Or.inl ?_
        change 3 / 4 < χ₀ p
        rw [cx]
        linarith
      have l : lam x ≠ 0 := by
        intro c
        rw [c] at h
        norm_num at h
      refine Or.inr ?_
      change vB p ∈ W
      rw [(nx l).1]
      exact (Kp x (nx l).2.1).1
    have far : lam x ≤ 3 / 4 → x ∉ A ∧ blend p = eN x := by
      intro h
      have xA : x ∉ A := fun c => by
        rw [lamA x c] at h
        norm_num at h
      have v : vN p = eN x := by
        rw [hx]
        exact vNp p hp (hx ▸ (show lam x ≤ 7 / 8 by linarith))
      refine ⟨xA, ?_⟩
      change (1 - χ p) • eN (near p) + χ p • vN p = eN x
      rcases lt_or_ge (1 - lam x) (3 / 4) with c | c
      · have l : lam x ≠ 0 := by
          intro d
          rw [d] at c
          norm_num at c
        rw [(nx l).2.2, v, ← add_smul, sub_add_cancel, one_smul]
      · have e : χ p = 1 := k1 _ (cx.symm ▸ c)
        rw [e, v, sub_self, zero_smul, zero_add, one_smul]
    refine ⟨⟨one, ?_⟩, ?_⟩
    · rcases lt_or_ge (3 / 4) (lam x) with h | h
      · refine Or.inl ?_
        change χ₀ p < 1 / 4
        rw [cx]
        linarith
      obtain ⟨xA, e⟩ := far h
      refine Or.inr ⟨⟨show p.1 ∉ A from hx ▸ xA, one⟩, ?_⟩
      change blend p ∈ WN
      rw [e]
      exact (eNp x xA).1
    · rw [← hx]
      change (if χ p = 0 then near p else κN (blend p)) = x
      split_ifs with h
      · have c := (k0 _).1 h
        rw [cx] at c
        have l : lam x ≠ 0 := by
          intro d
          rw [d] at c
          norm_num at c
        exact (nx l).2.2
      · have c : 1 / 4 < χ₀ p := not_le.1 fun c => h ((k0 _).2 c)
        rw [cx] at c
        obtain ⟨xA, e⟩ := far (by linarith)
        rw [e]
        exact (eNp x xA).2
  have χA : ∀ p, p.1 ∈ A → χ₀ p = 0 := fun p h => (χp p).2 h
  have nW : ∀ p ∈ G, χ₀ p ≤ 1 / 4 → vB p ∈ W := fun p hp h =>
    hp.1.resolve_left (not_lt.2 (le_trans h (by norm_num)))
  have big : ∀ p ∈ G, 1 / 4 ≤ χ₀ p → p ∈ H ∩ blend ⁻¹' WN := fun p hp h =>
    hp.2.resolve_left (not_lt.2 h)
  refine ⟨G, r, Go, ?_, face, fun p hp => ?_⟩
  · change ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ r G
    intro p hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases lt_or_ge (χ₀ p) (1 / 4) with h | h
    · have pW := nW p hp h.le
      refine (nears.contMDiffAt ((Wo.preimage vc).mem_nhds pW)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt cc continuous_const).mem_nhds h] with x hx
      have e : χ x = 0 := (k0 _).2 (le_of_lt hx)
      exact ite_eq_left e
    have pH := big p hp h
    have a : ContMDiffAt (slabModel n) (manifoldModel (n + 1)) ∞ (κN ∘ blend) p :=
      ((show ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin qN)) (manifoldModel (n + 1)) ∞ κN WN from
        κNm).contMDiffAt (WNo.mem_nhds pH.2)).comp p (blends.contMDiffAt (Ho.mem_nhds pH.1))
    refine a.congr_of_eventuallyEq ?_
    filter_upwards [HWo.mem_nhds pH] with x hx
    change (if χ x = 0 then near x else κN (blend x)) = κN (blend x)
    split_ifs with e
    · have c := (k0 _).1 e
      have xW : vB x ∈ W := hx.1.2.resolve_left (not_lt.2 (le_trans c (by norm_num)))
      have nx : near x ∉ A := fun d => hx.1.1 ((nearA x xW).1 d)
      have bx : blend x = eN (near x) := by
        change (1 - χ x) • eN (near x) + χ x • vN x = eN (near x)
        rw [e, sub_zero, one_smul, zero_smul, add_zero]
      rw [bx]
      exact (eNp _ nx).2.symm
    · rfl
  · change (if χ p = 0 then near p else κN (blend p)) ∈ A ↔ p.1 ∈ A
    split_ifs with e
    · exact nearA p (nW p hp ((k0 _).1 e))
    · have c : 1 / 4 < χ₀ p := not_le.1 fun c => e ((k0 _).2 c)
      have pH := big p hp c.le
      exact ⟨fun d => (κNA _ pH.2 d).elim, fun d => (pH.1.1 d).elim⟩

theorem contMDiffOn_of_line {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] {I : ModelWithCorners ℝ E H}
    (σ : DiffStructure I X) (f : X → ℝ) (s : Set X) (hs : IsOpen s)
    (h : σ.SmoothOn Windowblind.lineStructure f s) :
    letI := σ.chartedSpace
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f s :=
  contMDiffOn_vector_of_smoothOn σ f s hs h

theorem exists_face_time [SigmaCompactSpace M] (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M)
    (P : Opens (M × unitInterval)) (eP : Θ.restrict P = (σ.prod interval).restrict P)
    {F : Set (M × unitInterval)} (Fc : IsClosed F) (FP : F ⊆ P) :
    ∃ h : M × unitInterval → ℝ,
      (letI := Θ.chartedSpace; ContMDiff (slabModel n) 𝓘(ℝ, ℝ) ∞ h) ∧ (∀ p, 0 ≤ h p) ∧
      (∀ p, h p = 0 ↔ p.2 = 0) ∧ (∀ p ∈ F, h p = (p.2 : ℝ)) ∧
      ∀ y : M, letI := Θ.chartedSpace; mfderiv (slabModel n) 𝓘(ℝ, ℝ) h (y, 0) ≠ 0 := by
  classical
  have tcont : Continuous fun p : M × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  choose E Eat E1 Ef using fun y : M => exists_end_chart Θ hc y 0 (Or.inl rfl)
  let Ob : M ⊕ Bool → Set (M × unitInterval) := Sum.elim (fun y => (E y).source ∩ Fᶜ)
    (fun b => cond b ({p | 0 < (p.2 : ℝ)} ∩ Fᶜ) P)
  let k : M ⊕ Bool → M × unitInterval → ℝ := Sum.elim
    (fun y p => timeCoord n ((E y).extend (slabModel n) p))
    (fun b p => cond b 1 (p.2 : ℝ))
  have Obo : ∀ i, IsOpen (Ob i) := by
    rintro (y | b)
    · exact (E y).open_source.inter Fc.isOpen_compl
    cases b
    · exact P.isOpen
    · exact (isOpen_lt continuous_const tcont).inter Fc.isOpen_compl
  have pos : ∀ p : M × unitInterval, p.2 ≠ 0 → 0 < (p.2 : ℝ) := fun p h =>
    lt_of_le_of_ne p.2.2.1 fun c => h (Subtype.ext c.symm)
  have Obc : univ ⊆ ⋃ i, Ob i := by
    intro p _
    by_cases hp : p ∈ F
    · exact mem_iUnion.2 ⟨.inr false, FP hp⟩
    by_cases h : p.2 = 0
    · have pe : p = (p.1, 0) := Prod.ext rfl h
      refine mem_iUnion.2 ⟨.inl p.1, ?_, hp⟩
      have m := E1 p.1
      rwa [← pe] at m
    exact mem_iUnion.2 ⟨.inr true, pos p h, hp⟩
  have kpos : ∀ i p, p ∈ Ob i → 0 ≤ k i p ∧ (k i p = 0 ↔ p.2 = 0) := by
    rintro (y | b) p hp
    · have m := mem_range_self (f := slabModel n) (E y p)
      rw [range_slabModel] at m
      exact ⟨m.2, (Ef y p hp.1).2⟩
    cases b
    · change 0 ≤ (p.2 : ℝ) ∧ ((p.2 : ℝ) = 0 ↔ p.2 = 0)
      exact ⟨p.2.2.1, ⟨fun h => Subtype.ext h, fun h => by
        rw [h]
        rfl⟩⟩
    · change 0 ≤ (1 : ℝ) ∧ ((1 : ℝ) = 0 ↔ p.2 = 0)
      refine ⟨zero_le_one, ⟨fun h => (one_ne_zero h).elim, fun h => ?_⟩⟩
      have q : 0 < (p.2 : ℝ) := hp.1
      rw [h] at q
      exact absurd q (lt_irrefl _)
  have tP : Θ.SmoothOn Windowblind.lineStructure (fun p => (p.2 : ℝ)) P := by
    have a : Θ.SmoothOn (σ.prod interval) id P := smoothOn_id_of_restrict_eq eP
    have b := smooth_interval_val.comp (smooth_snd σ interval)
    exact SmoothOn.trans (f := id) (g := fun p : M × unitInterval => (p.2 : ℝ)) a
      (Smooth.smoothOn b univ) (mapsTo_univ _ _)
  have tPm := contMDiffOn_of_line Θ (fun p => (p.2 : ℝ)) P P.isOpen tP
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  have ks : ∀ i, ∀ p ∈ Ob i, ContMDiffAt (slabModel n) 𝓘(ℝ, ℝ) ∞ (k i) p := by
    rintro (y | b) p hp
    · have me : E y ∈ IsManifold.maximalAtlas (slabModel n) ∞ (M × unitInterval) :=
        IsManifold.subset_maximalAtlas (Eat y)
      have a : ContMDiffAt (slabModel n) 𝓘(ℝ, SlabSpace n) ∞ ((E y).extend (slabModel n)) p :=
        (slabModel n).contMDiff.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas me hp.1)
      exact ((timeCoord n).contDiff.contMDiff.contMDiffAt).comp p a
    cases b
    · exact tPm.contMDiffAt (P.isOpen.mem_nhds hp)
    · exact contMDiffAt_const
  obtain ⟨σρ, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (slabModel n)
    (M := M × unitInterval) isClosed_univ Ob Obo Obc
  set h : M × unitInterval → ℝ := fun p => ∑ᶠ i, σρ i p • k i p with hh
  have hs : ContMDiff (slabModel n) 𝓘(ℝ, ℝ) ∞ h :=
    σρ.contMDiff_finsum_smul fun i x hx => ks i x (hsub i hx)
  have inOb : ∀ i p, σρ i p ≠ 0 → p ∈ Ob i := fun i p h => hsub i (subset_tsupport _ h)
  have term : ∀ i p, 0 ≤ σρ i p • k i p := by
    intro i p
    by_cases c : σρ i p = 0
    · rw [c, zero_smul]
    exact mul_nonneg (σρ.nonneg i p) (kpos i p (inOb i p c)).1
  have h0 : ∀ p : M × unitInterval, p.2 = 0 → h p = 0 := by
    intro p c
    refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
    by_cases d : σρ i p = 0
    · rw [d, zero_smul]
    rw [(kpos i p (inOb i p d)).2.2 c, smul_zero]
  have hpos : ∀ p : M × unitInterval, p.2 ≠ 0 → 0 < h p := by
    intro p c
    obtain ⟨i, hi⟩ : ∃ i, σρ i p ≠ 0 := by
      by_contra d
      push Not at d
      have := σρ.sum_eq_one (mem_univ p)
      rw [finsum_eq_zero_of_forall_eq_zero d] at this
      exact zero_ne_one this
    have m := kpos i p (inOb i p hi)
    have t : 0 < σρ i p • k i p := mul_pos (lt_of_le_of_ne (σρ.nonneg i p) (Ne.symm hi))
      (lt_of_le_of_ne m.1 fun d => c (m.2.1 d.symm))
    have fin : (support fun j => σρ j p • k j p).Finite :=
      (σρ.locallyFinite.point_finite p).subset fun j hj => left_ne_zero_of_mul hj
    exact lt_of_lt_of_le t (single_le_finsum i fin fun j => term j p)
  have hF : ∀ p ∈ F, h p = (p.2 : ℝ) := by
    intro p hp
    have only : ∀ i, σρ i p ≠ 0 → i = .inr false := by
      intro i hi
      have m := inOb i p hi
      rcases i with y | b
      · exact (m.2 hp).elim
      cases b
      · rfl
      · exact (m.2 hp).elim
    have one : σρ (.inr false) p = 1 := by
      have := σρ.sum_eq_one (mem_univ p)
      rwa [finsum_eq_single _ (Sum.inr false) fun i hi => by
        by_contra c
        exact hi (only i c)] at this
    change ∑ᶠ i, σρ i p • k i p = (p.2 : ℝ)
    rw [finsum_eq_single _ (Sum.inr false) fun i hi => by
      by_cases c : σρ i p = 0
      · rw [c, zero_smul]
      exact (hi (only i c)).elim, one, one_smul]
    rfl
  refine ⟨h, hs, fun p => finsum_nonneg fun i => term i p,
    fun p => ⟨fun c => ?_, h0 p⟩, hF, fun y zero => ?_⟩
  · by_contra d
    exact (hpos p d).ne' c
  set z : M × unitInterval := (y, 0) with hz
  set e := E y with he
  let K := slabModel n
  set v₀ := e.extend K z with hv₀
  have e0 : (e.extend K).symm v₀ = z := e.extend_left_inv (E1 y)
  have me : e ∈ IsManifold.maximalAtlas K ∞ (M × unitInterval) :=
    IsManifold.subset_maximalAtlas (Eat y)
  have vr : v₀ ∈ range K := mem_range_self _
  have tn : Tendsto (e.extend K).symm (𝓝[range K] v₀) (𝓝 z) := by
    have c : ContinuousWithinAt (e.extend K).symm (range K) v₀ :=
      (e.continuousAt_extend_symm (I := K) (E1 y)).continuousWithinAt
    have k := c.tendsto
    rwa [e0] at k
  have a : ContMDiffWithinAt 𝓘(ℝ, SlabSpace n) K ∞ (e.extend K).symm (range K) v₀ := by
    have b := contMDiffOn_extend_symm (I := K) (n := ∞) me
    have m : v₀ ∈ K '' e.target := ⟨e z, e.map_source (E1 y), rfl⟩
    have o : K '' e.target ∈ 𝓝[range K] v₀ := by
      rw [← e.extend_target']
      exact e.extend_target_mem_nhdsWithin (E1 y)
    exact (b v₀ m).mono_of_mem_nhdsWithin o
  have rd : ∀ i, DifferentiableWithinAt ℝ (fun v => σρ i ((e.extend K).symm v))
      (range K) v₀ := by
    intro i
    have c : ContMDiffAt K 𝓘(ℝ, ℝ) ∞ (σρ i) ((e.extend K).symm v₀) :=
      (σρ i).contMDiff.contMDiffAt
    have d := c.comp_contMDiffWithinAt v₀ a
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1 d).differentiableWithinAt (by simp)
  set S := σρ.fintsupport z with hS
  have Si : ∀ i ∈ S, z ∈ Ob i := fun i hi => hsub i ((σρ.mem_fintsupport_iff z i).1 hi)
  have Sn : ∀ᶠ p in 𝓝 z, ∀ i ∉ S, σρ i p = 0 := by
    filter_upwards [σρ.eventually_finsupport_subset z] with p hp i hi
    by_contra c
    exact hi (hp ((σρ.mem_finsupport p).2 c))
  have zero' : ∀ i ∈ S, k i z = 0 := fun i hi => (kpos i z (Si i hi)).2.2 rfl
  have each : ∀ i ∈ S, ∃ L : SlabSpace n →L[ℝ] ℝ,
      HasFDerivWithinAt (fun v => k i ((e.extend K).symm v)) L (range K) v₀ ∧
      0 < L ((timeFace n).axis ()) := by
    intro i hi
    have zi := Si i hi
    rcases i with y' | b
    · exact transition_time_derivative Θ (Eat y) (Eat y') (E1 y) zi.1
        (((Ef y z (E1 y)).2).2 rfl) (((Ef y' z zi.1).2).2 rfl)
        fun p hp hp' c => ((Ef y' p hp').2).2 (((Ef y p hp).2).1 c)
    cases b
    swap
    · exact absurd zi.1 (lt_irrefl (0 : ℝ))
    obtain ⟨a, ha, ya⟩ := σ.cover y
    have left : IccLeftChart (0 : ℝ) 1 ∈ interval.atlas := by
      change _ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ unitInterval
      refine IsManifold.subset_maximalAtlas ?_
      have h := chart_mem_atlas (EuclideanHalfSpace 1) (0 : unitInterval)
      have q : chartAt (EuclideanHalfSpace 1) (0 : unitInterval) = IccLeftChart 0 1 := by
        rw [Icc_chartedSpaceChartAt]
        exact ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
      rwa [q] at h
    set S0 : Set (M × unitInterval) := P ∩ {p | (p.2 : ℝ) < 1 / 2} with hS0
    have So : IsOpen S0 := P.isOpen.inter (isOpen_lt tcont continuous_const)
    set d := (a.prod (IccLeftChart (0 : ℝ) 1)).restr S0 with hd
    have dm : d ∈ (σ.prod interval).atlas :=
      restr_mem_atlas _ (prod_mem_atlas σ interval ha left) So
    have src : d.source = (a.prod (IccLeftChart (0 : ℝ) 1)).source ∩ S0 :=
      OpenPartialHomeomorph.restr_source' _ _ So
    have dΘ : d ∈ Θ.atlas := by
      refine mem_atlas_of_restrict_eq eP dm ?_
      rw [src]
      exact fun p hp => hp.2.1
    have tv : ∀ p ∈ d.source, timeCoord n (d.extend (slabModel n) p) = (p.2 : ℝ) := by
      intro p _
      change (p.2 : ℝ) - 0 = p.2
      exact sub_zero _
    have zd : z ∈ d.source := by
      rw [src]
      refine ⟨⟨ya, ?_⟩, zi, show ((0 : unitInterval) : ℝ) < 1 / 2 by norm_num⟩
      change ((0 : unitInterval) : ℝ) < 1
      norm_num
    obtain ⟨L, Ld, La⟩ := transition_time_derivative Θ (Eat y) dΘ (E1 y) zd
      (((Ef y z (E1 y)).2).2 rfl) (by
        rw [tv z zd]
        rfl)
      fun p hp hp' c => by
        rw [tv p hp', ((Ef y p hp).2).1 c]
        rfl
    refine ⟨L, Ld.congr_of_eventuallyEq ?_ ?_, La⟩
    · filter_upwards [tn.eventually (d.open_source.mem_nhds zd)] with v hv
      exact (tv _ hv).symm
    · change (((e.extend K).symm v₀).2 : ℝ) = timeCoord n (d.extend K ((e.extend K).symm v₀))
      rw [e0]
      exact (tv z zd).symm
  choose! L Ld La using each
  have sumd : HasFDerivWithinAt
      (fun v => ∑ i ∈ S, σρ i ((e.extend K).symm v) • k i ((e.extend K).symm v))
      (∑ i ∈ S, σρ i z • L i) (range K) v₀ := by
    refine HasFDerivWithinAt.fun_sum fun i hi => ?_
    have a' := (rd i).hasFDerivWithinAt
    have b := a'.smul (Ld i hi)
    have c : σρ i ((e.extend K).symm v₀) • L i +
        (fderivWithin ℝ (fun v => σρ i ((e.extend K).symm v)) (range K) v₀).smulRight
          (k i ((e.extend K).symm v₀)) = σρ i z • L i := by
      rw [e0, zero' i hi]
      refine ContinuousLinearMap.ext fun w => ?_
      change σρ i z * L i w + _ * (0 : ℝ) = σρ i z * L i w
      rw [mul_zero, add_zero]
    exact c ▸ b
  have total : ∑ i ∈ S, σρ i z = 1 := by
    have b := σρ.sum_eq_one (mem_univ z)
    have out : ∀ i ∉ S, σρ i z = 0 := fun i hi => Sn.self_of_nhds i hi
    rwa [finsum_eq_sum_of_support_subset _ (show support (fun i => σρ i z) ⊆ ↑S from
      fun i hi => by
        by_contra c
        exact hi (out i c))] at b
  have total' : HasFDerivWithinAt (fun v => h ((e.extend K).symm v))
      (∑ i ∈ S, σρ i z • L i) (range K) v₀ := by
    refine sumd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [tn.eventually Sn] with v hv
      exact finsum_eq_sum_of_support_subset _ (show support
        (fun i => σρ i ((e.extend K).symm v) • k i ((e.extend K).symm v)) ⊆ ↑S from fun i hi => by
        by_contra c
        exact hi (by
          change σρ i ((e.extend K).symm v) • k i ((e.extend K).symm v) = 0
          rw [hv i c, zero_smul]))
    · rw [e0, h0 z rfl]
      exact (Finset.sum_eq_zero fun i hi => by rw [zero' i hi, smul_zero]).symm
  have flat : HasFDerivWithinAt (fun v => h ((e.extend K).symm v))
      (0 : SlabSpace n →L[ℝ] ℝ) (range K) v₀ := by
    have d : HasMFDerivAt K 𝓘(ℝ, ℝ) h ((e.extend K).symm v₀) 0 := by
      rw [e0, ← zero]
      exact (hs.mdifferentiableAt (by simp)).hasMFDerivAt
    have q := d.comp_hasMFDerivWithinAt v₀
      ((a.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)
    rw [ContinuousLinearMap.zero_comp] at q
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 q
  have eqL := (K.uniqueDiffOn v₀ vr).eq total' flat
  have value : 0 < (∑ i ∈ S, σρ i z • L i) ((timeFace n).axis ()) := by
    rw [_root_.sum_apply]
    obtain ⟨i, hi, p⟩ : ∃ i ∈ S, 0 < σρ i z := by
      by_contra c
      push Not at c
      have : ∑ i ∈ S, σρ i z ≤ 0 := Finset.sum_nonpos c
      linarith
    refine Finset.sum_pos' (fun j hj => ?_) ⟨i, hi, ?_⟩
    · change 0 ≤ σρ j z * L j ((timeFace n).axis ())
      exact mul_nonneg (σρ.nonneg _ _) (La j hj).le
    · change 0 < σρ i z * L i ((timeFace n).axis ())
      exact mul_pos p (La i hi)
  rw [eqL] at value
  exact lt_irrefl (0 : ℝ) value

theorem exists_bottom_collar [SigmaCompactSpace M] [Nonempty M]
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M) (hσ : σ.IsSliceOf Θ 0)
    (P : Opens (M × unitInterval)) (eP : Θ.restrict P = (σ.prod interval).restrict P)
    {F : Set (M × unitInterval)} (Fc : IsClosed F) (FP : F ⊆ P) :
    ∃ (f : M × Collaring.Time → M × unitInterval) (U : Set (M × Collaring.Time)), IsOpen U ∧
      (∀ x, (x, (0 : Collaring.Time)) ∈ U) ∧ IsOpenEmbedding (U.domRestrict f) ∧
      (∀ x, f (x, 0) = (x, 0)) ∧ (σ.prod halfline).SmoothOn Θ f U ∧
      IsOpen (f '' U) ∧ (∃ g : M × unitInterval → M × Collaring.Time,
        Θ.SmoothOn (σ.prod halfline) g (f '' U) ∧ ∀ p ∈ U, g (f p) = p) ∧
      ∀ x : M, F ∈ 𝓝 (x, (0 : unitInterval)) → ∀ᶠ p in 𝓝 (x, (0 : Collaring.Time)),
        f p = (p.1, projIcc 0 1 zero_le_one (Collaring.time p.2)) := by
  obtain ⟨G, r, Go, rs, rf, rA⟩ := exists_face_retraction Θ hc σ hσ P eP Fc FP
  have Gf : ∀ y : M, (y, (0 : unitInterval)) ∈ G := fun y => (rf _ (Or.inl rfl)).1
  have r0 : ∀ y : M, r (y, 0) = y := fun y => (rf _ (Or.inl rfl)).2
  obtain ⟨h, hs, hn, hz, hF, hd⟩ := exists_face_time Θ hc σ P eP Fc FP
  set A : Set M := (manifoldModel (n + 1)).boundary M with hA
  set Φ : M × unitInterval → M × Collaring.Time := fun p => (r p, Collaring.atTime (h p)) with hΦ
  set η := σ.prod halfline with hη
  have hs' : Θ.Smooth halfline fun p => Collaring.atTime (h p) := by
    refine smooth_into_charted ?_
    let _ := Θ.chartedSpace
    exact Collaring.contMDiffOn_atTime.comp_contMDiff hs hn
  have Φs : Θ.SmoothOn η Φ G := by
    refine (smoothOn_iff_restrict Θ _ Φ ⟨G, Go⟩).2 ?_
    have a := (smoothOn_iff_restrict Θ σ r ⟨G, Go⟩).1 rs
    have v : (Θ.restrict ⟨G, Go⟩).Smooth Θ Subtype.val :=
      Θ.smooth_comap Go.isOpenEmbedding_subtypeVal
    exact a.prodMk (hs'.comp v)
  set ζ : M → M × unitInterval := fun y => (y, 0) with hζ
  have Φζ : ∀ y, Φ (ζ y) = (y, 0) := by
    intro y
    refine Prod.ext (r0 y) ?_
    change Collaring.atTime (h (ζ y)) = 0
    rw [(hz _).2 rfl]
    exact Collaring.atTime_time (0 : Collaring.Time)
  have tsm : η.Smooth Windowblind.lineStructure fun q => Collaring.time q.2 := by
    have d : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ Collaring.time := Collaring.contMDiff_time
    have e : halfline.Smooth Windowblind.lineStructure Collaring.time := smooth_ofChartedSpace d
    exact e.comp (smooth_snd σ halfline)
  have inj : ∀ y : M, letI := Θ.chartedSpace; letI := η.chartedSpace
      Injective (mfderiv (slabModel n) (slabModel n) Φ (ζ y)) := by
    intro y
    have ζG : ζ y ∈ G := Gf y
    have dh := hd y
    let _ := σ.chartedSpace
    let _ := halfline.chartedSpace
    let _ := Θ.chartedSpace
    let _ := η.chartedSpace
    have := Θ.isManifold
    have := η.isManifold
    have := σ.isManifold
    have := halfline.isManifold
    have rd : ContMDiffAt (slabModel n) (manifoldModel (n + 1)) ∞ r (ζ y) :=
      (show ContMDiffOn (slabModel n) (manifoldModel (n + 1)) ∞ r G from rs).contMDiffAt
        (Go.mem_nhds ζG)
    have Φd : MDifferentiableAt (slabModel n) (slabModel n) Φ (ζ y) :=
      ((show ContMDiffOn (slabModel n) (slabModel n) ∞ Φ G from Φs).contMDiffAt
        (Go.mem_nhds ζG)).mdifferentiableAt (by simp)
    have ζs : ContMDiff (manifoldModel (n + 1)) (slabModel n) ∞ ζ := hσ.1
    have ζd := ζs.mdifferentiableAt (x := y) (by simp)
    have fstd : MDifferentiableAt (slabModel n) (manifoldModel (n + 1)) Prod.fst (Φ (ζ y)) :=
      ContMDiff.mdifferentiableAt (smooth_fst σ halfline : ContMDiff (slabModel n)
        (manifoldModel (n + 1)) ∞ _) (by simp)
    have drz : ∀ a : TangentSpace (slabModel n) (ζ y),
        mfderiv (slabModel n) (slabModel n) Φ (ζ y) a = 0 →
        mfderiv (slabModel n) (manifoldModel (n + 1)) r (ζ y) a = 0 := by
      intro a k
      have q := mfderiv_comp (ζ y) (I := slabModel n) (I' := slabModel n)
        (I'' := manifoldModel (n + 1)) (f := Φ) (g := Prod.fst) fstd Φd
      have e : Prod.fst ∘ Φ = r := rfl
      rw [e] at q
      rw [q]
      change mfderiv (slabModel n) (manifoldModel (n + 1)) Prod.fst (Φ (ζ y))
        (mfderiv (slabModel n) (slabModel n) Φ (ζ y) a) = 0
      rw [k, map_zero]
    have dhz : ∀ a : TangentSpace (slabModel n) (ζ y),
        mfderiv (slabModel n) (slabModel n) Φ (ζ y) a = 0 →
        mfderiv (slabModel n) 𝓘(ℝ, ℝ) h (ζ y) a = 0 := by
      intro a k
      have lc := (smooth_vector_iff η fun q => Collaring.time q.2).1 tsm
      have td : MDifferentiableAt (slabModel n) 𝓘(ℝ, ℝ) (fun q => Collaring.time q.2)
          (Φ (ζ y)) := lc.mdifferentiableAt (by simp)
      have q := mfderiv_comp (ζ y) (I := slabModel n) (I' := slabModel n) (I'' := 𝓘(ℝ, ℝ))
        (f := Φ) (g := fun q => Collaring.time q.2) td Φd
      have e : (fun q : M × Collaring.Time => Collaring.time q.2) ∘ Φ = h :=
        funext fun p => Collaring.time_atTime_of_nonneg (hn p)
      rw [e] at q
      rw [q]
      change mfderiv (slabModel n) 𝓘(ℝ, ℝ) (fun q => Collaring.time q.2) (Φ (ζ y))
        (mfderiv (slabModel n) (slabModel n) Φ (ζ y) a) = 0
      rw [k, map_zero]
    set Dζ : (Fin (n + 1) → ℝ) →L[ℝ] SlabSpace n :=
      mfderiv (manifoldModel (n + 1)) (slabModel n) ζ y with hDζ
    set Dh : SlabSpace n →L[ℝ] ℝ := mfderiv (slabModel n) 𝓘(ℝ, ℝ) h (ζ y) with hDh
    have Dζi : Injective Dζ := hσ.2 y
    have hzero : Dh.comp Dζ = 0 := by
      have q := mfderiv_comp y (I := manifoldModel (n + 1)) (I' := slabModel n)
        (I'' := 𝓘(ℝ, ℝ)) (f := ζ) (g := h) (hs.mdifferentiableAt (by simp)) ζd
      have e : h ∘ ζ = fun _ => (0 : ℝ) := funext fun x => (hz _).2 rfl
      rw [e, mfderiv_const] at q
      exact q.symm
    have le : LinearMap.range (Dζ : (Fin (n + 1) → ℝ) →ₗ[ℝ] SlabSpace n)
        ≤ LinearMap.ker (Dh : SlabSpace n →ₗ[ℝ] ℝ) := by
      rintro _ ⟨b, rfl⟩
      exact congrArg (fun Q : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => Q b) hzero
    have sur : LinearMap.range (Dh : SlabSpace n →ₗ[ℝ] ℝ) = ⊤ := by
      refine LinearMap.range_eq_top.2 (LinearMap.surjective ?_)
      intro c
      exact dh (ContinuousLinearMap.coe_injective c)
    have rk := LinearMap.finrank_range_add_finrank_ker (Dh : SlabSpace n →ₗ[ℝ] ℝ)
    rw [sur, finrank_top, Module.finrank_self] at rk
    have dimS : Module.finrank ℝ (SlabSpace n) = (n + 1) + 1 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    have dimr : Module.finrank ℝ
        (LinearMap.range (Dζ : (Fin (n + 1) → ℝ) →ₗ[ℝ] SlabSpace n)) = n + 1 := by
      rw [LinearMap.finrank_range_of_inj Dζi, Module.finrank_fin_fun]
    have eq : LinearMap.range (Dζ : (Fin (n + 1) → ℝ) →ₗ[ℝ] SlabSpace n)
        = LinearMap.ker (Dh : SlabSpace n →ₗ[ℝ] ℝ) := by
      refine Submodule.eq_of_le_of_finrank_eq le ?_
      omega
    have main : ∀ a : SlabSpace n,
        (show SlabSpace n from mfderiv (slabModel n) (slabModel n) Φ (ζ y) a) = 0 → a = 0 := by
      intro a k
      have ak : a ∈ LinearMap.ker (Dh : SlabSpace n →ₗ[ℝ] ℝ) := dhz a k
      rw [← eq] at ak
      obtain ⟨b, hb⟩ := ak
      have hb' : Dζ b = a := hb
      have q := mfderiv_comp y (I := manifoldModel (n + 1)) (I' := slabModel n)
        (I'' := manifoldModel (n + 1)) (f := ζ) (g := r)
        (rd.mdifferentiableAt (by simp)) ζd
      have e : r ∘ ζ = id := funext fun x => r0 x
      rw [e, mfderiv_id] at q
      have v := congrArg (fun Q : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) => Q b) q
      change b = mfderiv (slabModel n) (manifoldModel (n + 1)) r (ζ y) (Dζ b) at v
      rw [hb'] at v
      have w : b = 0 := v.trans (drz a k)
      rw [← hb', w, map_zero]
    intro u v k
    refine sub_eq_zero.1 (main _ ?_)
    change (mfderiv (slabModel n) (slabModel n) Φ (ζ y)) (u - v) = 0
    rw [map_sub, k, sub_self]
  have loc : ∀ y, ∃ V : Set (M × unitInterval), IsOpen V ∧ ζ y ∈ V ∧
      Θ.SmoothOn η Φ V ∧ InjOn Φ V ∧ (∀ O ⊆ V, IsOpen O → IsOpen (Φ '' O)) ∧
      ∀ z ∈ V, letI := Θ.chartedSpace; letI := η.chartedSpace
        Injective (mfderiv (slabModel n) (slabModel n) Φ z) := by
    intro y
    obtain ⟨e, he, ye, ef⟩ := exists_end_chart Θ hc y 0 (Or.inl rfl)
    obtain ⟨c, cσ, yc⟩ := σ.cover y
    set d := c.prod (OpenPartialHomeomorph.refl Collaring.Time) with hd'
    have rfl_mem : OpenPartialHomeomorph.refl Collaring.Time ∈ halfline.atlas := by
      change _ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ Collaring.Time
      exact IsManifold.subset_maximalAtlas (by simp)
    have dm : d ∈ η.atlas := prod_mem_atlas σ halfline cσ rfl_mem
    have zd : Φ (ζ y) ∈ d.source := by
      rw [Φζ]
      exact ⟨yc, mem_univ _⟩
    obtain ⟨V, Vo, zV, -, Vs, Vi, Vop, Vd⟩ := exists_corner_nhds Θ η Φ Go (Gf y) Φs he ye dm zd
      (fun p hp pG pd => by
        have rc : r p ∈ c.source := pd.1
        have a : spaceCoord n (d.extend (slabModel n) (Φ p)) = (c (r p)).1 0 := rfl
        have b : timeCoord n (d.extend (slabModel n) (Φ p)) = h p :=
          Collaring.time_atTime_of_nonneg (hn p)
        rw [a, b]
        exact ⟨(mem_boundary_iff_coord rc).symm.trans ((rA p pG).trans (ef p hp).1.symm),
          (hz p).trans (ef p hp).2.symm⟩) (inj y)
    exact ⟨V, Vo, zV, Vs, Vi, Vop, Vd⟩
  have ζc : Continuous ζ := continuous_id.prodMk continuous_const
  obtain ⟨f, U, Uo, U0, femb, f0, fs, gs, gf, fU⟩ :=
    exists_collaring_of_retraction Θ η Φ ζ ζc Φζ loc
  refine ⟨f, U, Uo, U0, femb, f0, fs, fU, ⟨Φ, gs, gf⟩, fun x hx => ?_⟩
  set g' : M × Collaring.Time → M × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (Collaring.time p.2)) with hg'
  have gc : Continuous g' := continuous_fst.prodMk (continuous_projIcc.comp
    (Collaring.continuous_time.comp continuous_snd))
  have t0 : Collaring.time (0 : Collaring.Time) = 0 := rfl
  have g0 : g' (x, 0) = (x, 0) := by
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one (Collaring.time (0 : Collaring.Time)) = 0
    rw [t0, projIcc_left]
    rfl
  have t1 : Tendsto g' (𝓝 (x, 0)) (𝓝 (x, 0)) := by
    have k := gc.tendsto (x, 0)
    rwa [g0] at k
  have e1 : ∀ᶠ p in 𝓝 (x, (0 : Collaring.Time)), g' p ∈ F ∧ g' p ∈ f '' U := by
    refine (t1.eventually hx).and (t1.eventually (fU.mem_nhds ?_))
    exact ⟨(x, 0), U0 x, f0 x⟩
  have e2 : ∀ᶠ p in 𝓝 (x, (0 : Collaring.Time)), Collaring.time p.2 < 1 :=
    (Collaring.continuous_time.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
      (by
        change Collaring.time (0 : Collaring.Time) < 1
        rw [t0]
        exact zero_lt_one)
  filter_upwards [e1, e2] with p hp h2
  obtain ⟨q, hq, e⟩ := hp.2
  have t : ((g' p).2 : ℝ) = Collaring.time p.2 := by
    change (projIcc (0 : ℝ) 1 zero_le_one (Collaring.time p.2) : ℝ) = _
    rw [projIcc_of_mem _ ⟨Collaring.time_nonneg _, h2.le⟩]
  have v : Φ (g' p) = p := by
    refine Prod.ext (rf _ (Or.inr hp.1)).2 ?_
    change Collaring.atTime (h (g' p)) = p.2
    rw [hF _ hp.1, t, Collaring.atTime_time]
  have : q = p := by rw [← gf q hq, e, v]
  rw [this] at e
  exact e

theorem exists_bottom_isotopy [SigmaCompactSpace M]
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M) (hσ : σ.IsSliceOf Θ 0)
    (P : Opens (M × unitInterval)) (eP : Θ.restrict P = (σ.prod interval).restrict P)
    {F : Set (M × unitInterval)} (Fc : IsClosed F) (FP : F ⊆ P)
    {C : Set M} (hC : IsClosed C) (CF : ∀ x ∈ C, F ∈ 𝓝 (x, (0 : unitInterval)))
    {D : Set M} (hD : IsClosed D) (ε : C(M × unitInterval, ℝ)) (ε0 : ∀ w, 0 ≤ ε w)
    (εD : ∀ x ∈ D, 0 < ε (x, 0)) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧ h.Fixes (univ ×ˢ {0}) ∧ h.Fixes (C ×ˢ univ) ∧
      (∀ t w, dist (h.slice t w) w ≤ ε w) ∧
      (Θ.comap (h.slice 1) (h.slice 1).isOpenEmbedding).AgreeNear (σ.prod interval)
        (D ×ˢ {0}) := by
  classical
  cases isEmpty_or_nonempty M with
  | inl hM =>
    refine ⟨⟨Homeomorph.refl _, fun _ => rfl⟩, Homeomorph.ext fun _ => rfl,
      fun t z _ => (hM.false z.1).elim, fun t z _ => (hM.false z.1).elim,
      fun t w => (hM.false w.1).elim, ⊥,
      fun z _ => (hM.false z.1).elim, ?_⟩
    have : IsEmpty (⊥ : Opens (M × unitInterval)) := ⟨fun w => w.2⟩
    exact Subsingleton.elim (α := DiffStructure (slabModel n) (⊥ : Opens (M × unitInterval))) _ _
  | inr hM =>
  obtain ⟨f, V, Vo, V0, femb, f0, fs, fo, ⟨g, gs, gf⟩, fF⟩ :=
    exists_bottom_collar Θ hc σ hσ P eP Fc FP
  set i : M → M × unitInterval := fun x => (x, 0) with hi
  set g' : M × Collaring.Time → M × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (Collaring.time p.2)) with hg'
  set back : M × unitInterval → M × Collaring.Time :=
    fun z => (z.1, Collaring.atTime (z.2 : ℝ)) with hback
  have tc : Continuous fun p : M × Collaring.Time => Collaring.time p.2 :=
    Collaring.continuous_time.comp continuous_snd
  set W : Set (M × Collaring.Time) := V ∩ {p | Collaring.time p.2 < 1 / 2} with hW
  have Wo : IsOpen W := Vo.inter (isOpen_lt tc continuous_const)
  have t0 : Collaring.time (0 : Collaring.Time) = 0 := rfl
  have W0 : ∀ x, (x, (0 : Collaring.Time)) ∈ W := fun x => ⟨V0 x, by
    change Collaring.time (0 : Collaring.Time) < 1 / 2
    rw [t0]
    norm_num⟩
  have pv : ∀ u : Collaring.Time, Collaring.time u ≤ 1 →
      (projIcc (0 : ℝ) 1 zero_le_one (Collaring.time u) : ℝ) = Collaring.time u := by
    intro u hu
    rw [projIcc_of_mem _ ⟨Collaring.time_nonneg u, hu⟩]
  have backc : Continuous back := continuous_fst.prodMk (Collaring.continuous_atTime.comp
    (continuous_subtype_val.comp continuous_snd))
  have g'c : Continuous g' := continuous_fst.prodMk (continuous_projIcc.comp tc)
  have bg : ∀ p ∈ W, back (g' p) = p := by
    intro p hp
    have h2 : Collaring.time p.2 < 1 / 2 := hp.2
    refine Prod.ext rfl ?_
    change Collaring.atTime (projIcc (0 : ℝ) 1 zero_le_one (Collaring.time p.2) : ℝ) = p.2
    rw [pv _ (by linarith), Collaring.atTime_time]
  have gb : ∀ z : M × unitInterval, g' (back z) = z := by
    intro z
    refine Prod.ext rfl ?_
    change projIcc (0 : ℝ) 1 zero_le_one (Collaring.time (Collaring.atTime (z.2 : ℝ))) = z.2
    rw [Collaring.time_atTime_of_nonneg z.2.2.1, projIcc_val]
  have g'emb : IsOpenEmbedding (W.domRestrict g') := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (g'c.comp continuous_subtype_val) (fun a b h => Subtype.ext ?_) fun O hO => ?_
    · rw [← bg _ a.2, ← bg _ b.2]
      exact congrArg back h
    · have e : W.domRestrict g' '' O = back ⁻¹' (Subtype.val '' O) := by
        refine Subset.antisymm ?_ fun z hz => ?_
        · rintro _ ⟨p, hp, rfl⟩
          refine ⟨p, hp, ?_⟩
          exact (bg _ p.2).symm
        · obtain ⟨p, hp, e⟩ := hz
          refine ⟨p, hp, ?_⟩
          change g' p.1 = z
          rw [e, gb]
      rw [e]
      exact (Wo.isOpenMap_subtype_val _ hO).preimage backc
  have femb' : IsOpenEmbedding (W.domRestrict f) := by
    have e : W.domRestrict f = V.domRestrict f ∘ Set.inclusion (inter_subset_left : W ⊆ V) := rfl
    rw [e]
    refine femb.comp (Topology.IsOpenEmbedding.inclusion inter_subset_left ?_)
    exact Wo.preimage continuous_subtype_val
  set Z : Set (M × unitInterval) := C ×ˢ univ \ g' '' W with hZ
  have g'o : IsOpen (g' '' W) := by
    have k := g'emb.isOpen_range
    have e : range (W.domRestrict g') = g' '' W := range_domRestrict _ _
    rwa [e] at k
  have Zc : IsClosed Z := (hC.prod isClosed_univ).sdiff g'o
  set ε' : C(M × unitInterval, ℝ) :=
    ⟨fun w => min (ε w) (gauge Zᶜ w), ε.continuous.min continuous_gauge⟩ with hε'
  have ε'0 : ∀ w, 0 ≤ ε' w := fun w => le_min (ε0 w) (gauge_nonneg _)
  have ε'D : ∀ x ∈ D, 0 < ε' (i x) := by
    intro x hx
    refine lt_min (εD x hx) (gauge_pos Zc.isOpen_compl fun k => k.2 ?_)
    refine ⟨(x, 0), W0 x, Prod.ext rfl ?_⟩
    change projIcc (0 : ℝ) 1 zero_le_one (Collaring.time (0 : Collaring.Time)) = 0
    rw [t0, projIcc_left]
    rfl
  obtain ⟨h, h0, hfix, h1, hC', hd, -⟩ :=
    Collaring.exists_isotopy_of_local_collarings (i := i) Wo W0 femb' g'emb f0
      (fun x => by
        refine Prod.ext rfl ?_
        change projIcc (0 : ℝ) 1 zero_le_one (Collaring.time (0 : Collaring.Time)) = 0
        rw [t0, projIcc_left]
        rfl) (C := C) (D := D) hC hD
      (fun x hx => (fF x (CF x hx)).filter_mono nhdsWithin_le_nhds) ε' ε'0 ε'D
  refine ⟨h, h0, fun t z hz => ?_, fun t z hz => ?_, fun t w => (hd t w).trans (min_le_left _ _),
    ?_⟩
  · have z0 : z = i z.1 := Prod.ext rfl hz.2
    rw [z0]
    exact hfix t (mem_range_self _)
  · have e0 : h.slice 0 z = z := by
      rw [h0]
      rfl
    rw [e0]
    by_cases k : z ∈ g' '' W
    · obtain ⟨p, hp, e⟩ := k
      have pC : p.1 ∈ C := by
        have q : p.1 = z.1 := congrArg Prod.fst e
        exact q ▸ hz.1
      rw [← e]
      exact hC' t p hp pC
    · have zZ : z ∈ Z := ⟨hz, k⟩
      have q : ε' z = 0 := le_antisymm ((min_le_right _ _).trans
        (gauge_eq_zero (show z ∈ Zᶜᶜ from (compl_compl Z).symm ▸ zZ)).le) (ε'0 z)
      have r := hd t z
      rw [q] at r
      exact dist_le_zero.1 r
  have rs : interval.Smooth halfline fun s : unitInterval => Collaring.atTime (s : ℝ) := by
    have k : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
        (Collaring.atTime ∘ fun s : unitInterval => (s : ℝ)) :=
      Collaring.contMDiffOn_atTime.comp_contMDiff contMDiff_subtypeVal_Icc fun s => s.2.1
    exact smooth_ofChartedSpace k
  have backs : (σ.prod interval).Smooth (σ.prod halfline) back :=
    (smooth_fst σ interval).prodMk (rs.comp (smooth_snd σ interval))
  set T : Set (M × Collaring.Time) := {p | Collaring.time p.2 < 1} with hT
  have To : IsOpen T := isOpen_lt tc continuous_const
  have flo : IsOpen {u : Collaring.Time | Collaring.time u < 1} :=
    isOpen_lt Collaring.continuous_time continuous_const
  have fl : halfline.SmoothOn interval
      (fun u => projIcc (0 : ℝ) 1 zero_le_one (Collaring.time u))
      {u | Collaring.time u < 1} := by
    have a : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞
        (fun u => projIcc (0 : ℝ) 1 zero_le_one (Collaring.time u))
        {u | Collaring.time u < 1} :=
      contMDiffOn_projIcc.comp Collaring.contMDiff_time.contMDiffOn fun u hu => by
        have h2 : Collaring.time u < 1 := hu
        exact ⟨Collaring.time_nonneg u, h2.le⟩
    exact smoothOn_ofChartedSpace flo a
  have g's : (σ.prod halfline).SmoothOn (σ.prod interval) g' T := by
    refine (smoothOn_iff_restrict _ _ g' ⟨T, To⟩).2 ?_
    have v : ((σ.prod halfline).restrict ⟨T, To⟩).Smooth (σ.prod halfline) Subtype.val :=
      (σ.prod halfline).smooth_comap To.isOpenEmbedding_subtypeVal
    have w : ((σ.prod halfline).restrict ⟨T, To⟩).Smooth interval
        ((fun u => projIcc (0 : ℝ) 1 zero_le_one (Collaring.time u)) ∘
          (Prod.snd ∘ (Subtype.val : (⟨T, To⟩ : Opens (M × Collaring.Time)) → _))) :=
      Smooth.compOn fl flo ((smooth_snd σ halfline).comp v) fun y => y.2
    exact ((smooth_fst σ halfline).comp v).prodMk w
  have near : ∀ x ∈ D, ∃ O : Opens (M × unitInterval), (x, 0) ∈ O ∧
      (Θ.comap (h.slice 1) (h.slice 1).isOpenEmbedding).restrict O
        = (σ.prod interval).restrict O := by
    intro x hx
    have back0 : back (x, 0) = (x, 0) := by
      refine Prod.ext rfl ?_
      exact Collaring.atTime_time (0 : Collaring.Time)
    obtain ⟨Z, Zsub, Zo, Zx⟩ := mem_nhds_iff.1 (inter_mem (h1 x hx) (Wo.mem_nhds (W0 x)))
    set O : Opens (M × unitInterval) := ⟨back ⁻¹' Z, Zo.preimage backc⟩ with hO
    refine ⟨O, show back (x, 0) ∈ Z from back0.symm ▸ Zx, ?_⟩
    have inV : ∀ y ∈ O, back y ∈ V := fun y hy => (Zsub hy).2.1
    have val : ∀ y ∈ O, h.slice 1 y = f (back y) := by
      intro y hy
      have k : h.slice 1 (g' (back y)) = f (back y) := (Zsub hy).1
      rwa [gb y] at k
    refine restrict_comap_homeomorph (h.slice 1) ?_ ?_
    · have a := SmoothOn.trans (Smooth.smoothOn backs O) fs inV
      exact a.of_eqOn val
    · have img : h.slice 1 '' O ⊆ f '' V := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨back y, inV y hy, (val y hy).symm⟩
      have gT : MapsTo g (h.slice 1 '' O) T := by
        rintro _ ⟨y, hy, rfl⟩
        rw [val y hy, gf _ (inV y hy)]
        have k : Collaring.time (back y).2 < 1 / 2 := (Zsub hy).2.2
        exact lt_trans k (by norm_num)
      have a := SmoothOn.trans (gs.restrictSet img) g's gT
      refine a.of_eqOn fun w hw => ?_
      obtain ⟨y, hy, rfl⟩ := hw
      rw [(h.slice 1).symm_apply_apply]
      change y = g' (g (h.slice 1 y))
      rw [val y hy, gf _ (inV y hy), gb y]
  choose O hO eO using near
  refine ⟨⟨⋃ x : D, (O x.1 x.2 : Set (M × unitInterval)),
    isOpen_iUnion fun x => (O x.1 x.2).isOpen⟩, ?_, ?_⟩
  · intro z hz
    have z0 : z = (z.1, 0) := Prod.ext rfl hz.2
    rw [z0]
    exact mem_iUnion.2 ⟨⟨z.1, hz.1⟩, hO z.1 hz.1⟩
  · refine restrict_eq_of_forall fun y hy => ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact ⟨O x.1 x.2, hx, eO x.1 x.2⟩

theorem exists_bottom_isotopy_of_metric (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (σ : DiffStructure (manifoldModel (n + 1)) M) (hσ : σ.IsSliceOf Θ 0)
    (P : Opens (M × unitInterval)) (eP : Θ.restrict P = (σ.prod interval).restrict P)
    {F : Set (M × unitInterval)} (Fc : IsClosed F) (FP : F ⊆ P)
    {C : Set M} (hC : IsClosed C) (CF : ∀ x ∈ C, F ∈ 𝓝 (x, (0 : unitInterval)))
    {D : Set M} (hD : IsClosed D) (ε : C(M × unitInterval, ℝ)) (ε0 : ∀ w, 0 ≤ ε w)
    (εD : ∀ x ∈ D, 0 < ε (x, 0)) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧ h.Fixes (univ ×ˢ {0}) ∧ h.Fixes (C ×ˢ univ) ∧
      (∀ t w, dist (h.slice t w) w ≤ ε w) ∧
      (Θ.comap (h.slice 1) (h.slice 1).isOpenEmbedding).AgreeNear (σ.prod interval)
        (D ×ˢ {0}) := by
  classical
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n + 1)) M
  obtain ⟨Q, N, q, hq, huniq, hsc⟩ := exists_sigmaCompact_partition M
  have v : ∀ a, IsOpenEmbedding (Subtype.val : N a → M) := fun a =>
    (N a).isOpen.isOpenEmbedding_subtypeVal
  have j : ∀ a, IsOpenEmbedding (Prod.map (Subtype.val : N a → M) (id : unitInterval → _)) :=
    fun a => (v a).prodMap IsOpenEmbedding.id
  have piece : ∀ a, ∃ h : Isotopy (N a × unitInterval) (N a × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧ h.Fixes (univ ×ˢ {0}) ∧
      h.Fixes ((Subtype.val ⁻¹' C : Set (N a)) ×ˢ univ) ∧
      (∀ t w, dist (h.slice t w) w ≤ ε (Prod.map Subtype.val id w)) ∧
      ((Θ.comap (Prod.map Subtype.val id) (j a)).comap (h.slice 1)
        (h.slice 1).isOpenEmbedding).AgreeNear ((σ.restrict (N a)).prod interval)
        ((Subtype.val ⁻¹' D : Set (N a)) ×ˢ {0}) := by
    intro a
    have : SigmaCompactSpace (N a) := isSigmaCompact_iff_sigmaCompactSpace.1 (hsc a)
    have jc : Continuous (Prod.map (Subtype.val : N a → M) (id : unitInterval → _)) :=
      (j a).continuous
    have cor : (Θ.comap (Prod.map Subtype.val id) (j a)).HasProductCorners
        ((manifoldModel (n + 1)).boundary (N a)) interval.boundary := by
      rw [ModelWithCorners.boundary_open]
      exact HasProductCorners.comap (k := n) hc (j a) fun _ => rfl
    have sl : (σ.restrict (N a)).IsSliceOf (Θ.comap (Prod.map Subtype.val id) (j a)) 0 :=
      hσ.comap (v a) (j a) fun _ => rfl
    set P' : Opens (N a × unitInterval) := ⟨Prod.map Subtype.val id ⁻¹' P, P.isOpen.preimage jc⟩
    have eP' := restrict_piece eP (N a) P' fun _ h => h
    exact exists_bottom_isotopy (M := N a) _ cor _ sl P' eP'
      (F := Prod.map Subtype.val id ⁻¹' F) (Fc.preimage jc) (preimage_mono FP)
      (C := Subtype.val ⁻¹' C) (hC.preimage continuous_subtype_val)
      (fun x hx => jc.continuousAt.preimage_mem_nhds (CF x.1 hx))
      (D := Subtype.val ⁻¹' D) (hD.preimage continuous_subtype_val)
      ⟨fun w => ε (Prod.map Subtype.val id w), ε.continuous.comp jc⟩ (fun _ => ε0 _)
      (fun x hx => εD x.1 hx)
  choose h h0 hb hC' hd hA using piece
  let G (t : unitInterval) (z : M × unitInterval) : M × unitInterval :=
    Prod.map Subtype.val id ((h (q z.1)).slice t (⟨z.1, hq z.1⟩, z.2))
  let G' (t : unitInterval) (z : M × unitInterval) : M × unitInterval :=
    Prod.map Subtype.val id (((h (q z.1)).slice t).symm (⟨z.1, hq z.1⟩, z.2))
  have key : ∀ a t (w : N a × unitInterval),
      G t (Prod.map Subtype.val id w) = Prod.map Subtype.val id ((h a).slice t w) := by
    intro a t w
    have aux : ∀ b (m : (w.1 : M) ∈ N b), b = a →
        Prod.map Subtype.val id ((h b).slice t (⟨w.1, m⟩, w.2))
          = Prod.map Subtype.val id ((h a).slice t w) := by
      rintro b m rfl
      rfl
    exact aux _ (hq _) (huniq a _ w.1.2)
  have key' : ∀ a t (w : N a × unitInterval),
      G' t (Prod.map Subtype.val id w) = Prod.map Subtype.val id (((h a).slice t).symm w) := by
    intro a t w
    have aux : ∀ b (m : (w.1 : M) ∈ N b), b = a →
        Prod.map Subtype.val id (((h b).slice t).symm (⟨w.1, m⟩, w.2))
          = Prod.map Subtype.val id (((h a).slice t).symm w) := by
      rintro b m rfl
      rfl
    exact aux _ (hq _) (huniq a _ w.1.2)
  have split : ∀ z : M × unitInterval, ∃ a, ∃ w : N a × unitInterval,
      z = Prod.map Subtype.val id w :=
    fun z => ⟨q z.1, (⟨z.1, hq z.1⟩, z.2), rfl⟩
  have cont : ∀ (K : unitInterval → M × unitInterval → M × unitInterval)
      (k : ∀ a, unitInterval → N a × unitInterval → N a × unitInterval),
      (∀ a, Continuous fun p : unitInterval × (N a × unitInterval) => k a p.1 p.2) →
      (∀ a t w, K t (Prod.map Subtype.val id w) = Prod.map Subtype.val id (k a t w)) →
      Continuous fun p : unitInterval × (M × unitInterval) => K p.1 p.2 := by
    intro K k kc e
    refine continuous_iff_continuousAt.2 fun p => ?_
    obtain ⟨t, z⟩ := p
    obtain ⟨a, w, rfl⟩ := split z
    have o : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval)
        (Prod.map (Subtype.val : N a → M) (id : unitInterval → _))) :=
      IsOpenEmbedding.id.prodMap (j a)
    have p' : (t, Prod.map (Subtype.val : N a → M) (id : unitInterval → _) w)
        = Prod.map id (Prod.map Subtype.val id) (t, w) := rfl
    rw [p', ← o.continuousAt_iff]
    have r : ((fun p : unitInterval × (M × unitInterval) => K p.1 p.2)
          ∘ Prod.map id (Prod.map Subtype.val id))
        = fun p => Prod.map Subtype.val id (k a p.1 p.2) := funext fun p => e a p.1 p.2
    rw [r]
    exact ((j a).continuous.comp (kc a)).continuousAt
  have l : ∀ t z, G' t (G t z) = z := by
    intro t z
    obtain ⟨a, w, rfl⟩ := split z
    rw [key, key', Homeomorph.symm_apply_apply]
  have r : ∀ t z, G t (G' t z) = z := by
    intro t z
    obtain ⟨a, w, rfl⟩ := split z
    rw [key', key, Homeomorph.apply_symm_apply]
  have Gc := cont G (fun a t => (h a).slice t)
    (fun a => continuous_snd.comp (h a).toHomeomorph.continuous) key
  have Gc' := cont G' (fun a t => ((h a).slice t).symm)
    (fun a => continuous_snd.comp (h a).toHomeomorph.symm.continuous) key'
  set H := Collaring.isotopyOfInverse G G' l r Gc Gc' with hH
  have Hap : ∀ t z, H.slice t z = G t z := fun _ _ => rfl
  have at0 : ∀ a w, (h a).slice 0 w = w := fun a w => by
    rw [h0]
    rfl
  refine ⟨H, ?_, fun t z hz => ?_, fun t z hz => ?_, fun t z => ?_, ?_⟩
  · refine Homeomorph.ext fun z => ?_
    obtain ⟨a, w, rfl⟩ := split z
    rw [Hap, key, at0]
    rfl
  · obtain ⟨a, w, rfl⟩ := split z
    rw [Hap, Hap, key, key, hb a t (show w ∈ univ ×ˢ {0} from ⟨mem_univ _, hz.2⟩)]
  · obtain ⟨a, w, rfl⟩ := split z
    rw [Hap, Hap, key, key,
      hC' a t (show w ∈ (Subtype.val ⁻¹' C : Set (N a)) ×ˢ univ from ⟨hz.1, mem_univ _⟩)]
  · obtain ⟨a, w, rfl⟩ := split z
    rw [Hap, key]
    exact hd a t w
  choose O hO eO using hA
  have k : ∀ a, IsOpenEmbedding (Prod.map (Subtype.val : N a → M) (id : unitInterval → _)
      ∘ (Subtype.val : O a → N a × unitInterval)) := fun a =>
    (j a).comp (O a).isOpen.isOpenEmbedding_subtypeVal
  refine ⟨⟨⋃ a, Prod.map Subtype.val id '' (O a : Set (N a × unitInterval)),
    isOpen_iUnion fun a => (j a).isOpenMap _ (O a).isOpen⟩, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, w, rfl⟩ := split z
    refine mem_iUnion.2 ⟨a, w, hO a ?_, rfl⟩
    exact ⟨hz.1, hz.2⟩
  refine restrict_eq_of_forall fun y hy => ?_
  obtain ⟨a, ha⟩ := mem_iUnion.1 hy
  refine ⟨⟨Prod.map Subtype.val id '' (O a : Set (N a × unitInterval)),
    (j a).isOpenMap _ (O a).isOpen⟩, ha, ?_⟩
  refine restrict_eq_of_comap_eq (k a) ?_ ?_
  swap
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  have e1 : (Θ.comap (H.slice 1) (H.slice 1).isOpenEmbedding).comap
        (Prod.map Subtype.val id) (j a)
      = (Θ.comap (Prod.map Subtype.val id) (j a)).comap ((h a).slice 1)
        ((h a).slice 1).isOpenEmbedding := by
    rw [comap_comp, comap_comp]
    have f : H.slice 1 ∘ Prod.map Subtype.val id = Prod.map Subtype.val id ∘ (h a).slice 1 :=
      funext fun w => key a 1 w
    simp only [f]
  have e2 : (σ.prod interval).comap (Prod.map Subtype.val id) (j a)
      = (σ.restrict (N a)).prod interval := by
    rw [comap_prod σ interval (v a) IsOpenEmbedding.id, DiffStructure.comap_id]
    rfl
  have w : IsOpenEmbedding (Subtype.val : O a → N a × unitInterval) :=
    (O a).isOpen.isOpenEmbedding_subtypeVal
  have c1 := comap_comp (Θ.comap (H.slice 1) (H.slice 1).isOpenEmbedding) w (j a)
  have c2 := comap_comp (σ.prod interval) w (j a)
  exact c1.symm.trans ((congrArg (fun τ => τ.comap Subtype.val w) e1).trans
    ((eO a).trans ((congrArg (fun τ => τ.comap Subtype.val w) e2.symm).trans c2)))

end Novikov.Concordance
