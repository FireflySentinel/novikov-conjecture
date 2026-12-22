module

public import Novikov.SmoothStructure.Collar.Boundary
public import Novikov.SmoothStructure.Collar.Retraction

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.Collaring

open Novikov.HomotopySphere
open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

variable {n : ℕ}

theorem sigmaCompactSpace_of_connectedSpace {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [ParacompactSpace X] [ConnectedSpace X] :
    SigmaCompactSpace X := by
  have basis : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) := fun x => by
    obtain ⟨U, Uo, xU, Uc⟩ := exists_isOpen_superset_and_isCompact_closure (isCompact_singleton (x := x))
    exact ⟨U, Uo, xU rfl, Uc⟩
  choose U Uo xU Uc using basis
  obtain ⟨V, Vo, Vc, Vlf, VU⟩ := precise_refinement U Uo (eq_univ_of_forall fun x =>
    mem_iUnion.2 ⟨x, xU x⟩)
  have cpt : ∀ a, IsCompact (closure (V a)) := fun a =>
    (Uc a).of_isClosed_subset isClosed_closure (closure_mono (VU a))
  set next : Set X → Set X := fun s => ⋃ a ∈ s, {b | (V b ∩ closure (V a)).Nonempty} with hnext
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨a₀, ha₀⟩ := mem_iUnion.1 (Vc.symm ▸ mem_univ x₀ : x₀ ∈ ⋃ a, V a)
  have fin : ∀ m, (next^[m] {a₀}).Finite := by
    intro m
    induction m with
    | zero => exact finite_singleton _
    | succ m ih =>
      rw [iterate_succ_apply']
      exact ih.biUnion fun a _ => Vlf.finite_nonempty_inter_compact (cpt a)
  set S := ⋃ m, next^[m] {a₀} with hS
  have Sc : S.Countable := countable_iUnion fun m => (fin m).countable
  set Z : Set X := ⋃ a ∈ S, V a with hZ
  have Zo : IsOpen Z := isOpen_biUnion fun a _ => Vo a
  have Zc : IsClosed Z := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨b, hb⟩ := mem_iUnion.1 (Vc.symm ▸ mem_univ x : x ∈ ⋃ a, V a)
    obtain ⟨y, yb, yZ⟩ := mem_closure_iff.1 hx _ (Vo b) hb
    obtain ⟨a, aS, ya⟩ := mem_iUnion₂.1 yZ
    obtain ⟨m, am⟩ := mem_iUnion.1 aS
    refine mem_iUnion₂.2 ⟨b, mem_iUnion.2 ⟨m + 1, ?_⟩, hb⟩
    rw [iterate_succ_apply']
    exact mem_biUnion am ⟨y, yb, subset_closure ya⟩
  have Zu : Z = univ := IsClopen.eq_univ ⟨Zc, Zo⟩
    ⟨x₀, mem_biUnion (mem_iUnion.2 ⟨0, rfl⟩ : a₀ ∈ S) ha₀⟩
  refine SigmaCompactSpace.of_countable ((fun a => closure (V a)) '' S) (Sc.image _)
    (by
      rintro _ ⟨a, -, rfl⟩
      exact cpt a) (eq_univ_of_forall fun x => ?_)
  obtain ⟨a, aS, xa⟩ := mem_iUnion₂.1 (Zu.symm ▸ mem_univ x : x ∈ Z)
  exact ⟨_, ⟨a, aS, rfl⟩, subset_closure xa⟩

theorem isSmoothOpenEmbedding_of_source_eq_univ {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
    [ChartedSpace H' N] (Φ : PartialDiffeomorph I J M N ∞) (h : Φ.source = univ) :
    IsSmoothOpenEmbedding I J Φ := by
  have m : ∀ x, x ∈ Φ.source := fun x => h.symm ▸ mem_univ x
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun O hO => ?_,
    fun x => Φ.isLocalDiffeomorphAt _ _ _ (m x)⟩
  · exact continuousOn_univ.1 (h ▸ Φ.contMDiffOn_toFun.continuousOn)
  · exact fun x y e => Φ.toOpenPartialHomeomorph.injOn (m x) (m y) e
  · exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hO fun x _ => m x

theorem exists_collar_of_isSmoothEmbedding {B M : Type*} [TopologicalSpace B] [T2Space B]
    [SecondCountableTopology B] [Nonempty B] [ChartedSpace (Fin n → ℝ) B]
    [IsManifold (closedModel n) ∞ B] [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    [IsManifold (manifoldModel (n + 1)) ∞ M] {i : B → M}
    (hi : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i)
    (ri : range i = (manifoldModel (n + 1)).boundary M) :
    ∃ E : PartialDiffeomorph ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1))
      (B × EuclideanHalfSpace 1) M ∞, E.source = univ ∧ ∀ x, E (x, 0) = i x := by
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) M
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n + 1)) M
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace (Fin n → ℝ) B
  have hb : range i ⊆ (manifoldModel (n + 1)).boundary M := ri.le
  obtain ⟨f, hf, hf0, hfb, hfd⟩ := exists_boundaryFunction (n := n) (W := M)
  obtain ⟨Ω, r, hΩ, hiΩ, hr, hri⟩ := exists_retraction_near_embedding hi
    (ri ▸ isClosed_manifoldBoundary)
  choose N V Θ hNo hVo hiN hNΩ hΦN hΘV hleft hright hΘs using
    exists_local_collar hi hb hf hf0 hfb hfd hΩ hiΩ hr hri
  set Φ : M → B × EuclideanHalfSpace 1 := fun w => (r w, halfLine (f w) (hf0 w)) with hΦ
  have hhalf : Continuous fun w => halfLine (f w) (hf0 w) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => hf.continuous)).subtype_mk _
  have hΦc : ContinuousOn Φ Ω := hr.continuousOn.prodMk hhalf.continuousOn
  have hΦi : ∀ x, Φ (i x) = (x, halfLine 0 le_rfl) := fun x => by
    refine Prod.ext (hri x) (Subtype.ext ?_)
    change timeCoordinate (f (i x)) = timeCoordinate 0
    rw [hfb _ (hb (mem_range_self x))]
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have : SecondCountableTopology (EuclideanHalfSpace 1) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have : MetrizableSpace (EuclideanHalfSpace 1) :=
    inferInstanceAs (MetrizableSpace {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have : MetrizableSpace B := inferInstance
  let : MetricSpace (B × EuclideanHalfSpace 1) := metrizableSpaceMetric _
  let ξ : B → OpenPartialHomeomorph M (B × EuclideanHalfSpace 1) := fun x =>
    { toFun := Φ
      invFun := Θ x
      source := N x
      target := V x
      map_source' := fun w hw => hΦN x hw
      map_target' := fun v hv => hΘV x hv
      left_inv' := fun w hw => hleft x w hw
      right_inv' := fun v hv => hright x v hv
      open_source := hNo x
      open_target := hVo x
      continuousOn_toFun := hΦc.mono (hNΩ x)
      continuousOn_invFun := (hΘs x).continuousOn }
  have emb : IsEmbedding ((range i).domRestrict Φ) := by
    refine IsEmbedding.of_leftInverse (f := fun p => (⟨i p.1, mem_range_self p.1⟩ : range i))
      (fun a => ?_) ((hi.isEmbedding.continuous.comp continuous_fst).subtype_mk _)
      (continuousOn_iff_continuous_domRestrict.1 (hΦc.mono ?_))
    · obtain ⟨_, x, rfl⟩ := a
      refine Subtype.ext ?_
      change i (Φ (i x)).1 = i x
      rw [hΦi]
    · rintro _ ⟨x, rfl⟩
      exact hiΩ (mem_range_self x)
  obtain ⟨U, hUo, BU, Ue⟩ := exists_isOpenEmbedding_nhds (f := Φ) (A := range i) emb
    fun a ha => by
      obtain ⟨x, rfl⟩ := ha
      exact ⟨ξ x, hiN x, fun _ _ => rfl⟩
  set U' := U ∩ ⋃ x, N x with hU'
  have U'o : IsOpen U' := hUo.inter (isOpen_iUnion hNo)
  have iU : ∀ x, i x ∈ U' := fun x => ⟨BU (mem_range_self x), mem_iUnion.2 ⟨x, hiN x⟩⟩
  have hinjU : InjOn Φ U' := (injOn_iff_injective.2 Ue.injective).mono inter_subset_left
  have hopen : IsOpen (Φ '' U') := by
    have : Φ '' U' = U.domRestrict Φ '' (Subtype.val ⁻¹' U') := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp.1⟩, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1, hp, rfl⟩
    rw [this]
    exact Ue.isOpenMap _ (U'o.preimage continuous_subtype_val)
  have h₂ : Continuous fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _) :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => continuous_id.max continuous_const)).subtype_mk _
  have small : ∀ x₀ : B, ∃ d > (0 : ℝ), ∀ᶠ x in 𝓝 x₀,
      ∀ s : EuclideanHalfSpace 1, s.1 0 < d → (x, s) ∈ Φ '' U' := by
    intro x₀
    have m : (x₀, halfLine 0 le_rfl) ∈ Φ '' U' := ⟨i x₀, iU x₀, hΦi x₀⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hopen.mem_nhds m)
    have h₃ : (fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _)) ⁻¹' v ∈ 𝓝 (0 : ℝ) := by
      refine h₂.continuousAt.preimage_mem_nhds ?_
      have e : halfLine (max (0 : ℝ) 0) (le_max_right _ _) = halfLine 0 le_rfl :=
        Subtype.ext (congrArg timeCoordinate (max_self 0))
      rwa [e]
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 h₃
    refine ⟨d, hd, mem_of_superset hu fun x hx s hs => huv ⟨hx, ?_⟩⟩
    have hs0 : 0 ≤ s.1 0 := s.2
    have h₄ := hball (show s.1 0 ∈ Metric.ball (0 : ℝ) d by
      rwa [mem_ball_zero_iff, Real.norm_of_nonneg hs0])
    have e : halfLine (max (s.1 0) 0) (le_max_right _ _) = s := by
      refine Subtype.ext ?_
      change timeCoordinate (max (s.1 0) 0) = s.1
      rw [max_eq_left hs0, timeCoordinate_apply_zero]
    rwa [mem_preimage, e] at h₄
  have conv : ∀ x : B, Convex ℝ
      {d : ℝ | 0 < d ∧ ∀ s : EuclideanHalfSpace 1, s.1 0 < d → (x, s) ∈ Φ '' U'} := fun x =>
    Set.OrdConnected.convex ⟨fun a ha b hb d hd =>
      ⟨ha.1.trans_le hd.1, fun s hs => hb.2 s (hs.trans_le hd.2)⟩⟩
  obtain ⟨δ, hδ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (closedModel n) conv fun x₀ => by
      obtain ⟨d, hd, h⟩ := small x₀
      exact ⟨d, h.mono fun x hx => ⟨hd, hx⟩⟩
  have δ0 : ∀ x, 0 < δ x := fun x => (hδ x).1
  have hden : ∀ s : EuclideanHalfSpace 1, 0 < 1 + s.1 0 := fun s => by
    have : 0 ≤ s.1 0 := s.2
    linarith
  have σ0 : ∀ v : B × EuclideanHalfSpace 1, 0 ≤ δ v.1 * v.2.1 0 / (1 + v.2.1 0) := fun v =>
    div_nonneg (mul_nonneg (δ0 v.1).le v.2.2) (hden v.2).le
  set σ : B × EuclideanHalfSpace 1 → B × EuclideanHalfSpace 1 := fun v =>
    (v.1, halfLine (δ v.1 * v.2.1 0 / (1 + v.2.1 0)) (σ0 v)) with hσ
  have hσt : ∀ v, (σ v).2.1 0 = δ v.1 * v.2.1 0 / (1 + v.2.1 0) := fun v => rfl
  have hσlt : ∀ v, (σ v).2.1 0 < δ v.1 := fun v => by
    rw [hσt, div_lt_iff₀ (hden v.2)]
    nlinarith [δ0 v.1]
  have hex : ∀ v, ∃ w ∈ U', Φ w = σ v := fun v => (hδ v.1).2 (σ v).2 (hσlt v)
  choose c hcU hcΦ using hex
  set W₀ : Set M := U' ∩ {w | f w < δ (r w)} with hW₀
  have U'Ω : U' ⊆ Ω := fun w hw => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hw.2
    exact hNΩ x hx
  have hW₀o : IsOpen W₀ := by
    have c1 : ContinuousOn (fun w => δ (r w) - f w) U' :=
      (δ.contMDiff.continuous.comp_continuousOn (hr.continuousOn.mono U'Ω)).sub
        hf.continuous.continuousOn
    have e : W₀ = U' ∩ (fun w => δ (r w) - f w) ⁻¹' Ioi 0 := by
      ext w
      simp only [hW₀, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, sub_pos]
    rw [e]
    exact c1.isOpen_inter_preimage U'o isOpen_Ioi
  have hcf : ∀ v, f (c v) = (σ v).2.1 0 := fun v =>
    congrArg (fun q : B × EuclideanHalfSpace 1 => q.2.1 0) (hcΦ v)
  have hcr : ∀ v, r (c v) = v.1 := fun v => congrArg Prod.fst (hcΦ v)
  have hcW : ∀ v, c v ∈ W₀ := fun v => ⟨hcU v, by
    change f (c v) < δ (r (c v))
    rw [hcf, hcr]
    exact hσlt _⟩
  have hden' : ∀ w ∈ W₀, 0 < δ (r w) - f w := fun w hw => sub_pos.2 hw.2
  set back : M → B × EuclideanHalfSpace 1 := fun w =>
    (r w, halfLine (max (f w / (δ (r w) - f w)) 0) (le_max_right _ _)) with hback
  have hbackv : ∀ w ∈ W₀, max (f w / (δ (r w) - f w)) 0 = f w / (δ (r w) - f w) := fun w hw =>
    max_eq_left (div_nonneg (hf0 w) (hden' w hw).le)
  have hleftc : ∀ v, back (c v) = v := fun v => by
    refine Prod.ext (hcr v) (Subtype.ext ?_)
    change timeCoordinate (max (f (c v) / (δ (r (c v)) - f (c v))) 0) = v.2.1
    have h : f (c v) / (δ (r (c v)) - f (c v)) = v.2.1 0 := by
      have h₁ := hden v.2
      have h₂ := hden' _ (hcW v)
      rw [div_eq_iff h₂.ne', hcf, hcr, hσt]
      field_simp
      ring
    rw [hbackv _ (hcW v), h, timeCoordinate_apply_zero]
  have hrightc : ∀ w ∈ W₀, c (back w) = w := fun w hw => by
    refine hinjU (hcU _) hw.1 ?_
    rw [hcΦ]
    refine Prod.ext rfl (Subtype.ext ?_)
    change timeCoordinate (δ (r w) * max (f w / (δ (r w) - f w)) 0
        / (1 + max (f w / (δ (r w) - f w)) 0)) = timeCoordinate (f w)
    have h₂ := hden' w hw
    have d0 := δ0 (r w)
    have h₃ : 1 + f w / (δ (r w) - f w) = δ (r w) / (δ (r w) - f w) := by
      field_simp
      ring
    rw [hbackv w hw, h₃]
    congr 1
    field_simp
  have hcsmooth : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ c := by
    have hσs : ContMDiff ((closedModel n).prod (𝓡∂ 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ σ := by
      have t : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          fun v : B × EuclideanHalfSpace 1 => v.2.1 0 :=
        contMDiff_halfLineCoordinate.comp contMDiff_snd
      have h₁ : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
          fun v : B × EuclideanHalfSpace 1 => δ v.1 * v.2.1 0 / (1 + v.2.1 0) :=
        ((δ.contMDiff.comp contMDiff_fst).mul t).div₀ (contMDiff_const.add t)
          fun v => (hden v.2).ne'
      refine contMDiff_fst.prodMk ?_
      rw [← contMDiffOn_univ]
      exact contMDiff_halfLine (contMDiff_timeCoordinate.comp h₁).contMDiffOn
    intro v
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hcU v).2
    have hv : σ v ∈ V x := hcΦ v ▸ hΦN x hx
    have hcv : Θ x (σ v) = c v := by
      rw [← hcΦ v]
      exact hleft x _ hx
    have h₁ : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
        (fun v' => Θ x (σ v')) v :=
      ((hΘs x).contMDiffAt ((hVo x).mem_nhds hv)).comp v (hσs v)
    refine h₁.congr_of_eventuallyEq ?_
    have h₃ : ∀ᶠ v' in 𝓝 v, σ v' ∈ V x ∩ Θ x ⁻¹' U' := by
      refine hσs.continuous.continuousAt.preimage_mem_nhds
        (((hΘs x).continuousOn.isOpen_inter_preimage (hVo x) U'o).mem_nhds ⟨hv, ?_⟩)
      change Θ x (σ v) ∈ U'
      rw [hcv]
      exact hcU v
    filter_upwards [h₃] with v' hv'
    refine hinjU (hcU v') hv'.2 ?_
    rw [hcΦ]
    exact (hright x _ hv'.1).symm
  have hbacksmooth : ContMDiffOn (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
      back W₀ := by
    have rs : ContMDiffOn (manifoldModel (n + 1)) (closedModel n) ∞ r W₀ :=
      hr.mono fun w hw => U'Ω hw.1
    refine rs.prodMk (contMDiff_halfLine ?_)
    have h₁ : ContMDiffOn (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞
        (fun w => f w / (δ (r w) - f w)) W₀ :=
      hf.contMDiffOn.div₀ ((δ.contMDiff.comp_contMDiffOn rs).sub hf.contMDiffOn)
        fun w hw => (hden' w hw).ne'
    refine (contMDiff_timeCoordinate.comp_contMDiffOn h₁).congr fun w hw => ?_
    change timeCoordinate (max (f w / (δ (r w) - f w)) 0) = timeCoordinate (f w / (δ (r w) - f w))
    rw [hbackv w hw]
  set E : PartialDiffeomorph ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1))
      (B × EuclideanHalfSpace 1) M ∞ :=
    { toFun := c
      invFun := back
      source := univ
      target := W₀
      map_source' := fun v _ => hcW v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hleftc v
      right_inv' := hrightc
      open_source := isOpen_univ
      open_target := hW₀o
      contMDiffOn_toFun := hcsmooth.contMDiffOn
      contMDiffOn_invFun := hbacksmooth } with hE
  refine ⟨E, rfl, fun x => ?_⟩
  refine hinjU (hcU _) (iU x) ?_
  rw [hcΦ, hΦi]
  refine Prod.ext rfl (Subtype.ext ?_)
  change timeCoordinate (δ x * 0 / (1 + 0)) = timeCoordinate 0
  rw [mul_zero, zero_div]

section Component

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
  [IsManifold (manifoldModel (n + 1)) ∞ M] (C : Opens M)

theorem mem_boundary_opens (y : C) :
    y ∈ (manifoldModel (n + 1)).boundary C ↔ (y : M) ∈ (manifoldModel (n + 1)).boundary M := by
  rw [mem_boundary_iff_coordinate (chart_mem_atlas _ y) (mem_chart_source _ y),
    mem_boundary_iff_coordinate (chart_mem_atlas _ (y : M)) (mem_chart_source _ (y : M))]
  rfl

def boundaryInclusion (b : (manifoldModel (n + 1)).boundary C) :
    (manifoldModel (n + 1)).boundary M :=
  ⟨b.1.1, (mem_boundary_opens C b.1).1 b.2⟩

theorem contMDiff_boundaryInclusion :
    ContMDiff (closedModel n) (closedModel n) ∞ (boundaryInclusion (n := n) C) := by
  intro b
  have c : Continuous (boundaryInclusion (n := n) C) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine contMDiffAt_iff.2 ⟨c.continuousAt, ?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel n) b] with u hu
    have h : u ∈ (chartAt (Fin n → ℝ) b).target := by
      simpa only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
        modelWithCornersSelf_coe, range_id, inter_univ] using hu
    exact (chartAt (Fin n → ℝ) b).right_inv h
  · change chartAt (Fin n → ℝ) b ((chartAt (Fin n → ℝ) b).symm (chartAt (Fin n → ℝ) b b)) = _
    rw [(chartAt (Fin n → ℝ) b).left_inv (mem_chart_source _ b)]
    rfl

def boundaryRestriction (b₀ : (manifoldModel (n + 1)).boundary C)
    (b : (manifoldModel (n + 1)).boundary M) : (manifoldModel (n + 1)).boundary C :=
  open Classical in
  if h : (b : M) ∈ C then ⟨⟨b.1, h⟩, (mem_boundary_opens C ⟨b.1, h⟩).2 b.2⟩ else b₀

theorem boundaryInclusion_restriction (b₀ : (manifoldModel (n + 1)).boundary C)
    {b : (manifoldModel (n + 1)).boundary M} (h : (b : M) ∈ C) :
    boundaryInclusion C (boundaryRestriction C b₀ b) = b := by
  classical
  refine Subtype.ext ?_
  change (boundaryRestriction C b₀ b).1.1 = b.1
  rw [boundaryRestriction, dite_eq_left h]

theorem boundaryRestriction_inclusion (b₀ b : (manifoldModel (n + 1)).boundary C) :
    boundaryRestriction C b₀ (boundaryInclusion C b) = b := by
  classical
  have h : (boundaryInclusion C b : M) ∈ C := b.1.2
  rw [boundaryRestriction, dite_eq_left h]
  rfl

theorem contMDiffAt_boundaryRestriction (b₀ : (manifoldModel (n + 1)).boundary C)
    {b : (manifoldModel (n + 1)).boundary M} (h : (b : M) ∈ C) :
    ContMDiffAt (closedModel n) (closedModel n) ∞ (boundaryRestriction C b₀) b := by
  have near : ∀ᶠ b' : (manifoldModel (n + 1)).boundary M in 𝓝 b, (b' : M) ∈ C :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds h)
  have c : ContinuousAt (boundaryRestriction C b₀) b := by
    refine (IsInducing.subtypeVal.comp IsInducing.subtypeVal).continuousAt_iff.2 ?_
    refine continuous_subtype_val.continuousAt.congr (near.mono fun b' h' => ?_)
    exact (congrArg Subtype.val (boundaryInclusion_restriction C b₀ h')).symm
  refine contMDiffAt_iff.2 ⟨c, ?_⟩
  refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
  · have t : ∀ᶠ u in 𝓝 (chartAt (Fin n → ℝ) b b),
        ((chartAt (Fin n → ℝ) b).symm u : M) ∈ C ∧ u ∈ (chartAt (Fin n → ℝ) b).target := by
      have m := mem_chart_source (Fin n → ℝ) b
      refine Filter.Eventually.and ?_
        ((chartAt (Fin n → ℝ) b).open_target.mem_nhds ((chartAt (Fin n → ℝ) b).map_source m))
      have k : Tendsto (chartAt (Fin n → ℝ) b).symm (𝓝 (chartAt (Fin n → ℝ) b b)) (𝓝 b) := by
        have := ((chartAt (Fin n → ℝ) b).continuousAt_symm
          ((chartAt (Fin n → ℝ) b).map_source m)).tendsto
        rwa [(chartAt (Fin n → ℝ) b).left_inv m] at this
      exact k.eventually near
    refine (t.filter_mono nhdsWithin_le_nhds).mono fun u hu => ?_
    change chartAt (Fin n → ℝ) (boundaryRestriction C b₀ b)
      (boundaryRestriction C b₀ ((chartAt (Fin n → ℝ) b).symm u)) = u
    have e : ∀ b' : (manifoldModel (n + 1)).boundary M, (b' : M) ∈ C →
        chartAt (Fin n → ℝ) (boundaryRestriction C b₀ b) (boundaryRestriction C b₀ b') =
          chartAt (Fin n → ℝ) b b' := fun b' h' => by
      have k : chartAt (Fin n → ℝ) (boundaryInclusion C (boundaryRestriction C b₀ b))
          (boundaryInclusion C (boundaryRestriction C b₀ b')) =
          chartAt (Fin n → ℝ) (boundaryRestriction C b₀ b) (boundaryRestriction C b₀ b') := rfl
      rwa [boundaryInclusion_restriction C b₀ h, boundaryInclusion_restriction C b₀ h', eq_comm] at k
    rw [e _ hu.1]
    exact (chartAt (Fin n → ℝ) b).right_inv hu.2
  · have k : chartAt (Fin n → ℝ) (boundaryInclusion C (boundaryRestriction C b₀ b))
        (boundaryInclusion C (boundaryRestriction C b₀ b)) =
        chartAt (Fin n → ℝ) (boundaryRestriction C b₀ b) (boundaryRestriction C b₀ b) := rfl
    rw [boundaryInclusion_restriction C b₀ h] at k
    change chartAt (Fin n → ℝ) (boundaryRestriction C b₀ b)
      (boundaryRestriction C b₀ ((chartAt (Fin n → ℝ) b).symm (chartAt (Fin n → ℝ) b b))) = _
    rw [(chartAt (Fin n → ℝ) b).left_inv (mem_chart_source _ b)]
    exact k.symm

end Component

theorem exists_boundary_collar {M : Type*} [TopologicalSpace M] [MetrizableSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] [IsManifold (manifoldModel (n + 1)) ∞ M] :
    ∃ c : (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1 → M,
      IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c ∧
        ∀ x, c (x, 0) = x := by
  classical
  rcases isEmpty_or_nonempty ((manifoldModel (n + 1)).boundary M) with hB | hB
  · refine ⟨fun v => v.1.1, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_of_const fun a _ => isEmptyElim a) (fun a _ _ => isEmptyElim a) fun s _ => ?_,
      fun v => isEmptyElim v⟩, fun _ => rfl⟩
    rw [eq_empty_of_isEmpty s, image_empty]
    exact isOpen_empty
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n + 1)) M
  have : LocallyPathConnectedSpace (ManifoldHalfSpace (n + 1)) :=
    Convex.locallyPathConnectedSpace (S := {v : Fin (n + 1) → ℝ |
      ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i}) (hS := fun _ hu _ hv _ _ ha hb _ i hi =>
      add_nonneg (mul_nonneg ha (hu i hi)) (mul_nonneg hb (hv i hi)))
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (ManifoldHalfSpace (n + 1)) M
  set C : ConnectedComponents M → Opens M := fun q =>
    ⟨ConnectedComponents.mk ⁻¹' {q},
      (isOpen_discrete {q}).preimage ConnectedComponents.continuous_coe⟩ with hC
  have piece : ∀ q, Nonempty ((manifoldModel (n + 1)).boundary (C q)) →
      ∃ E : PartialDiffeomorph ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1))
        ((manifoldModel (n + 1)).boundary (C q) × EuclideanHalfSpace 1) (C q) ∞,
        E.source = univ ∧ ∀ x, E (x, 0) = x.1 := by
    intro q hq
    have : ConnectedSpace (C q) := by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
      refine isConnected_iff_connectedSpace.1 ?_
      change IsConnected (ConnectedComponents.mk ⁻¹' {(x : ConnectedComponents M)})
      rw [connectedComponents_preimage_singleton]
      exact isConnected_connectedComponent
    have : LocallyCompactSpace (C q) := (C q).isOpen.locallyCompactSpace
    have : MetrizableSpace (C q) := inferInstanceAs (MetrizableSpace (C q : Set M))
    have : ParacompactSpace (C q) := by
      let := TopologicalSpace.metrizableSpaceMetric (C q)
      infer_instance
    have : SigmaCompactSpace (C q) := sigmaCompactSpace_of_connectedSpace
    have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
      (manifoldModel (n + 1)).secondCountableTopology
    have : SecondCountableTopology (C q) :=
      ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) (C q)
    exact exists_collar_of_isSmoothEmbedding boundary_isSmoothEmbedding Subtype.range_coe
  choose E Es E0 using piece
  set cm : M → ConnectedComponents M := ConnectedComponents.mk with hcm
  have ne : ∀ q (b : (manifoldModel (n + 1)).boundary M), (b : M) ∈ C q →
      Nonempty ((manifoldModel (n + 1)).boundary (C q)) := fun q b h =>
    ⟨⟨⟨b.1, h⟩, (mem_boundary_opens (C q) ⟨b.1, h⟩).2 b.2⟩⟩
  set F : ConnectedComponents M → (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1 → M :=
    fun q v => if h : (v.1 : M) ∈ C q then
      (E q (ne q v.1 h) (boundaryRestriction (C q) (ne q v.1 h).some v.1, v.2)).1 else v.1 with hF
  set c : (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1 → M :=
    fun v => F (cm v.1) v with hc
  have cv : ∀ q (hq : Nonempty ((manifoldModel (n + 1)).boundary (C q)))
      (b₀ : (manifoldModel (n + 1)).boundary (C q)) v, (v.1 : M) ∈ C q →
      c v = (E q hq (boundaryRestriction (C q) b₀ v.1, v.2)).1 := by
    intro q hq b₀ v h
    have e : cm v.1 = q := h
    change F (cm v.1) v = _
    have r : boundaryRestriction (C q) (ne q v.1 h).some v.1 =
        boundaryRestriction (C q) b₀ v.1 := by
      unfold boundaryRestriction
      rw [dite_eq_left h, dite_eq_left h]
    rw [e, ← r]
    exact dite_eq_left h
  have m : ∀ q hq v, v ∈ (E q hq).source := fun q hq v => (Es q hq).symm ▸ mem_univ v
  have inC : ∀ v : (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1,
      (v.1 : M) ∈ C (cm v.1) := fun v => rfl
  set G : ConnectedComponents M → M → (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1 :=
    fun q w => if h : w ∈ C q ∧ Nonempty ((manifoldModel (n + 1)).boundary (C q)) then
      (boundaryInclusion (C q) ((E q h.2).symm ⟨w, h.1⟩).1, ((E q h.2).symm ⟨w, h.1⟩).2)
      else (Classical.choice hB, 0) with hG
  set d : M → (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1 :=
    fun w => G (cm w) w with hd
  have dv : ∀ q (hq : Nonempty ((manifoldModel (n + 1)).boundary (C q))) (y : C q),
      d y.1 = (boundaryInclusion (C q) ((E q hq).symm y).1, ((E q hq).symm y).2) := by
    intro q hq y
    have e : cm y.1 = q := y.2
    change G (cm y.1) y.1 = _
    rw [e]
    exact dite_eq_left (show y.1 ∈ C q ∧ Nonempty _ from ⟨y.2, hq⟩)
  set T : Set M := ⋃ q, ⋃ hq, Subtype.val '' (E q hq).target with hT
  have To : IsOpen T := isOpen_iUnion fun q => isOpen_iUnion fun hq =>
    (C q).isOpen.isOpenMap_subtype_val _ (E q hq).open_target
  have dc : ∀ v, d (c v) = v := by
    intro v
    have hq := ne _ v.1 (inC v)
    rw [cv _ hq hq.some v (inC v), dv _ hq]
    have k : (E (cm v.1) hq).symm (E (cm v.1) hq
        (boundaryRestriction (C (cm v.1)) hq.some v.1, v.2)) =
        (boundaryRestriction (C (cm v.1)) hq.some v.1, v.2) :=
      (E (cm v.1) hq).toOpenPartialHomeomorph.left_inv (m _ _ _)
    rw [k]
    exact Prod.ext (boundaryInclusion_restriction _ _ (inC v)) rfl
  have cT : ∀ v, c v ∈ T := by
    intro v
    have hq := ne _ v.1 (inC v)
    rw [cv _ hq hq.some v (inC v)]
    exact mem_iUnion₂.2 ⟨_, hq, mem_image_of_mem _
      ((E (cm v.1) hq).toOpenPartialHomeomorph.map_source (m _ _ _))⟩
  have cd : ∀ w ∈ T, c (d w) = w := by
    intro w hw
    obtain ⟨q, hq, y, hy, rfl⟩ := mem_iUnion₂.1 hw
    rw [dv q hq]
    rw [cv q hq ((E q hq).symm y).1 _ (((E q hq).symm y).1.1.2), boundaryRestriction_inclusion]
    exact congrArg Subtype.val ((E q hq).toOpenPartialHomeomorph.right_inv hy)
  have cs : ContMDiff ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ c := by
    intro v₀
    have h₀ := inC v₀
    have hq := ne _ v₀.1 h₀
    have k : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
        (Prod.map (boundaryRestriction (C (cm v₀.1)) hq.some) id) v₀ :=
      (contMDiffAt_boundaryRestriction _ _ h₀).prodMap contMDiffAt_id
    have e : ContMDiffAt ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
        (E (cm v₀.1) hq) (Prod.map (boundaryRestriction (C (cm v₀.1)) hq.some) id v₀) :=
      (E (cm v₀.1) hq).contMDiffOn_toFun.contMDiffAt
        ((E (cm v₀.1) hq).open_source.mem_nhds (m _ _ _))
    refine (contMDiff_subtype_val.contMDiffAt.comp v₀ (e.comp v₀ k)).congr_of_eventuallyEq ?_
    have near : ∀ᶠ v : (manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1 in 𝓝 v₀,
        (v.1 : M) ∈ C (cm v₀.1) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt.preimage_mem_nhds
        ((C (cm v₀.1)).isOpen.mem_nhds h₀)
    exact near.mono fun v hv => cv _ hq hq.some v hv
  have ds : ContMDiffOn (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ d T := by
    intro w hw
    refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨q, hq, y, hy, rfl⟩ := mem_iUnion₂.1 hw
    have g : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ (G q) y.1 := by
      refine contMDiffAt_subtype_iff.1 ?_
      have a : ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞
          (E q hq).symm y :=
        (E q hq).contMDiffOn_invFun.contMDiffAt ((E q hq).open_target.mem_nhds hy)
      have b := ((contMDiff_boundaryInclusion (n := n) (C q)).prodMap
        (contMDiff_id (I := 𝓡∂ 1) (M := EuclideanHalfSpace 1) (n := ∞))).contMDiffAt
          (x := (E q hq).symm y)
      refine (b.comp y a).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      exact dite_eq_left (show z.1 ∈ C q ∧ Nonempty _ from ⟨z.2, hq⟩)
    refine g.congr_of_eventuallyEq ?_
    filter_upwards [(C q).isOpen.mem_nhds y.2] with w' hw'
    have e : cm w' = q := hw'
    change G (cm w') w' = G q w'
    rw [e]
  set Ψ : PartialDiffeomorph ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1))
      ((manifoldModel (n + 1)).boundary M × EuclideanHalfSpace 1) M ∞ :=
    { toFun := c
      invFun := d
      source := univ
      target := T
      map_source' := fun v _ => cT v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => dc v
      right_inv' := cd
      open_source := isOpen_univ
      open_target := To
      contMDiffOn_toFun := cs.contMDiffOn
      contMDiffOn_invFun := ds } with hΨ
  refine ⟨c, isSmoothOpenEmbedding_of_source_eq_univ Ψ rfl, fun x => ?_⟩
  have h := inC (x, 0)
  have hq := ne _ x h
  rw [cv _ hq hq.some (x, 0) h, E0]
  exact congrArg Subtype.val (boundaryInclusion_restriction _ _ h)

end Novikov.Collaring
