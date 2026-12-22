module

public import Novikov.SmoothStructure.Concordance.BoundaryProduct
public import Novikov.SmoothStructure.Concordance.Theorem41Interior

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov.Concordance

open DiffStructure
open SmoothCobordism (closedModel)

def swapLast (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] :
    (X × Y) × Z ≃ₜ (X × Z) × Y where
  toFun q := ((q.1.1, q.2), q.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {k : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (k + 1 + 1)) M]

theorem isotopy_near_boundary [SigmaCompactSpace M] (hm : 5 ≤ k + 1)
    {σ σ₁ : DiffStructure (manifoldModel (k + 1 + 1)) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (e : M → ℝ) (el : LipschitzWith 1 e) (epos : ∀ x, 0 < e x) :
    ∃ H : Isotopy (M × unitInterval) (M × unitInterval),
      H.slice 0 = Homeomorph.refl _ ∧
      H.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      (∀ t z, (H.slice t z).1 ∈ (manifoldModel (k + 1 + 1)).boundary M
        ↔ z.1 ∈ (manifoldModel (k + 1 + 1)).boundary M) ∧
      H.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (H.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      (∀ t w, dist (H.slice t w) w ≤ e w.1 / 2) ∧
      ∃ (A₁ : Set M) (A₁o : IsOpen A₁),
        (manifoldModel (k + 1 + 1)).boundary M ∩ (C ∪ D) ∪ C ⊆ A₁ ∧
        (Γ.total.comap (H.slice 1) (H.slice 1).isOpenEmbedding).restrict
            ⟨A₁ ×ˢ univ, A₁o.prod isOpen_univ⟩
          = (σ.prod interval).restrict ⟨A₁ ×ˢ univ, A₁o.prod isOpen_univ⟩ := by
  classical
  have bc : IsClosed ((manifoldModel (k + 1 + 1)).boundary M) := isClosed_halfSpaceBoundary
  have : LocallyCompactSpace (ManifoldHalfSpace (k + 1 + 1)) :=
    (manifoldModel (k + 1 + 1)).locallyCompactSpace
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (k + 1 + 1)) M
  have : SigmaCompactSpace ((manifoldModel (k + 1 + 1)).boundary M) :=
    bc.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have bσ : σ.boundary = (manifoldModel (k + 1 + 1)).boundary M := DiffStructure.boundary_eq σ
  have hc : Γ.total.HasProductCorners ((manifoldModel (k + 1 + 1)).boundary M)
      interval.boundary := by
    rw [← bσ]
    exact Γ.corners
  obtain ⟨A, Ao, CA, AU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨A', A'o, CA', A'A⟩ := normal_exists_closure_subset hC Ao CA
  obtain ⟨A'', A''o, CA'', A''A'⟩ := normal_exists_closure_subset hC A'o CA'
  have DA : D \ A' ⊆ V ∩ (closure A'')ᶜ := fun x hx =>
    ⟨hDV ⟨hx.1, fun c => hx.2 (CA' c)⟩, fun c => hx.2 (A''A' c)⟩
  obtain ⟨O', O'o, DO', O'V⟩ := normal_exists_closure_subset (hD.sdiff A'o)
    (hV.inter isClosed_closure.isOpen_compl) DA
  obtain ⟨O₂, O₂o, DO₂, O₂O'⟩ := normal_exists_closure_subset (hD.sdiff A'o) O'o DO'
  obtain ⟨Ec, Eco, DE, EO₂⟩ := normal_exists_closure_subset (hD.sdiff A'o) O₂o DO₂
  have DEA : D ⊆ Ec ∪ A := fun x hx => by
    by_cases h : x ∈ A'
    · exact Or.inr (A'A (subset_closure h))
    · exact Or.inl (DE ⟨hx, h⟩)
  set β := (boundaryFaceData σ).structure' with hβ
  obtain ⟨c₀, c₀o, c₀0, c₀σ⟩ := exists_boundary_product_collar σ
  obtain ⟨W, Wo, BW, Wc⟩ := normal_exists_closure_subset bc c₀o.isOpen_range
    (show (manifoldModel (k + 1 + 1)).boundary M ⊆ range c₀ from
      fun x hx => ⟨(⟨x, hx⟩, 0), c₀0 _⟩)
  set T : Set ((manifoldModel (k + 1 + 1)).boundary M × Collaring.Time) :=
    {p | c₀ p ∈ W ∧ (c₀ p ∈ O' ∨ p.1.1 ∉ closure O₂)} with hT
  have To : IsOpen T := by
    have a : IsOpen (c₀ ⁻¹' W) := Wo.preimage c₀o.continuous
    have b : IsOpen (c₀ ⁻¹' O' ∪ (fun p : (manifoldModel (k + 1 + 1)).boundary M
        × Collaring.Time => p.1.1) ⁻¹' (closure O₂)ᶜ) :=
      (O'o.preimage c₀o.continuous).union
        (isClosed_closure.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst))
    exact a.inter b
  have T0 : ∀ b : (manifoldModel (k + 1 + 1)).boundary M, (b, Collaring.atTime 0) ∈ T := by
    intro b
    have z : Collaring.atTime 0 = 0 := Collaring.atTime_time (0 : Collaring.Time)
    change c₀ (b, Collaring.atTime 0) ∈ W ∧ (c₀ (b, Collaring.atTime 0) ∈ O' ∨ _)
    rw [z, c₀0]
    refine ⟨BW b.2, ?_⟩
    by_cases h : b.1 ∈ closure O₂
    · exact Or.inl (O₂O' h)
    · exact Or.inr h
  obtain ⟨δ, δs, δt⟩ : ∃ δ : (manifoldModel (k + 1 + 1)).boundary M → ℝ,
      β.Smooth Windowblind.lineStructure δ ∧
      ∀ b, δ b ∈ {d : ℝ | 0 < d ∧ ∀ s ∈ Icc 0 d, (b, Collaring.atTime s) ∈ T} := by
    refine exists_smooth_forall_mem_convex β (fun b => ?_) fun b => ?_
    · refine OrdConnected.convex ⟨fun x hx y hy d hd => ⟨hx.1.trans_le hd.1, fun s hs => ?_⟩⟩
      exact hy.2 s ⟨hs.1, hs.2.trans hd.2⟩
    · have c : Continuous fun p : (manifoldModel (k + 1 + 1)).boundary M × ℝ =>
          (p.1, Collaring.atTime p.2) :=
        continuous_fst.prodMk (Collaring.continuous_atTime.comp continuous_snd)
      obtain ⟨u, v, uo, vo, bu, v0, sub⟩ := isOpen_prod_iff.1 (To.preimage c) b 0 (T0 b)
      obtain ⟨r, r0, rv⟩ := Metric.isOpen_iff.1 vo 0 v0
      refine ⟨r / 2, ?_⟩
      filter_upwards [uo.mem_nhds bu] with y hy
      refine ⟨half_pos r0, fun s hs => ?_⟩
      have m : s ∈ v := rv (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        linarith [hs.2])
      exact sub (show (y, s) ∈ u ×ˢ v from ⟨hy, m⟩)
  have δ0 : ∀ b, 0 < δ b := fun b => (δt b).1
  have δc : Continuous δ := δs.continuous
  have δi : β.Smooth Windowblind.lineStructure fun b => (δ b)⁻¹ := by
    refine (smooth_vector_iff β _).2 ?_
    have a := (smooth_vector_iff β _).1 δs
    let _ := β.chartedSpace
    exact a.inv₀ fun b => (δ0 b).ne'
  have scale : ∀ g : (manifoldModel (k + 1 + 1)).boundary M → ℝ,
      β.Smooth Windowblind.lineStructure g → (∀ b, 0 ≤ g b) →
      (β.prod halfline).Smooth (β.prod halfline)
        (fun p => (p.1, Collaring.atTime (g p.1 * Collaring.time p.2))) := by
    intro g gs g0
    refine (smooth_fst β halfline).prodMk ?_
    refine smooth_into_charted ?_
    have a := (smooth_vector_iff (β.prod halfline) _).1 (gs.comp (smooth_fst β halfline))
    have t : halfline.Smooth Windowblind.lineStructure Collaring.time :=
      smooth_ofChartedSpace Collaring.contMDiff_time
    have b := (smooth_vector_iff (β.prod halfline) _).1 (t.comp (smooth_snd β halfline))
    let _ := (β.prod halfline).chartedSpace
    exact Collaring.contMDiffOn_atTime.comp_contMDiff (a.mul b) fun p =>
      mul_nonneg (g0 _) (Collaring.time_nonneg _)
  have back : ∀ (a b : ℝ) (r : Collaring.Time), 0 ≤ a → b * a = 1 →
      Collaring.atTime (b * Collaring.time (Collaring.atTime (a * Collaring.time r))) = r := by
    intro a b r a0 h
    rw [Collaring.time_atTime_of_nonneg (mul_nonneg a0 (Collaring.time_nonneg r)), ← mul_assoc,
      h, one_mul, Collaring.atTime_time]
  set Δ : (manifoldModel (k + 1 + 1)).boundary M × Collaring.Time
      ≃ₜ (manifoldModel (k + 1 + 1)).boundary M × Collaring.Time :=
    { toFun := fun p => (p.1, Collaring.atTime (δ p.1 * Collaring.time p.2))
      invFun := fun p => (p.1, Collaring.atTime ((δ p.1)⁻¹ * Collaring.time p.2))
      left_inv := fun p => Prod.ext rfl
        (back _ _ _ (δ0 _).le (inv_mul_cancel₀ (δ0 _).ne'))
      right_inv := fun p => Prod.ext rfl
        (back _ _ _ (inv_nonneg.2 (δ0 _).le) (mul_inv_cancel₀ (δ0 _).ne'))
      continuous_toFun := continuous_fst.prodMk (Collaring.continuous_atTime.comp
        ((δc.comp continuous_fst).mul (Collaring.continuous_time.comp continuous_snd)))
      continuous_invFun := continuous_fst.prodMk (Collaring.continuous_atTime.comp
        (((δc.comp continuous_fst).inv₀ fun p => (δ0 _).ne').mul
          (Collaring.continuous_time.comp continuous_snd))) } with hΔ
  set c := c₀ ∘ Δ with hcdef
  have co : IsOpenEmbedding c := c₀o.comp Δ.isOpenEmbedding
  have c0 : ∀ b, c (b, 0) = b.1 := fun b => by
    have z : Collaring.atTime (δ b * Collaring.time (0 : Collaring.Time)) = 0 := by
      have t0 : Collaring.time (0 : Collaring.Time) = 0 := rfl
      rw [t0, mul_zero]
      exact Collaring.atTime_time (0 : Collaring.Time)
    change c₀ (b, Collaring.atTime (δ b * Collaring.time (0 : Collaring.Time))) = b.1
    rw [z, c₀0]
  have cσ : σ.comap c co = (β.prod halfline).changeModel (collarEquiv (k + 1)) := by
    have d : (β.prod halfline).comap Δ Δ.isOpenEmbedding = β.prod halfline := by
      cases isEmpty_or_nonempty ((manifoldModel (k + 1 + 1)).boundary M × Collaring.Time) with
      | inl h =>
        refine DiffStructure.ext (Set.ext fun a => iff_of_eq ?_)
        exact congrArg (fun τ => a ∈ DiffStructure.atlas τ) (Subsingleton.elim _ _)
      | inr h =>
      refine comap_eq_of_smooth Δ.isOpenEmbedding (scale δ δs fun b => (δ0 b).le)
        Δ.symm_apply_apply ?_
      exact Smooth.smoothOn (scale _ δi fun b => inv_nonneg.2 (δ0 b).le) _
    refine (comap_comp σ Δ.isOpenEmbedding c₀o).symm.trans ?_
    rw [c₀σ, ← changeModel_comap, d]
  have cs : (β.prod halfline).Smooth σ c := by
    have a : (σ.comap c co).Smooth σ c := σ.smooth_comap co
    rw [cσ] at a
    exact a.comp (smooth_id_changeModel (β.prod halfline) (collarEquiv (k + 1))).1
  have rangec : range c = range c₀ := Δ.surjective.range_comp c₀
  have cT : ∀ b (r : Collaring.Time), Collaring.time r ≤ 1 →
      c (b, r) ∈ W ∧ (c (b, r) ∈ O' ∨ b.1 ∉ closure O₂) := by
    intro b r hr
    exact (δt b).2 (δ b * Collaring.time r) ⟨mul_nonneg (δ0 b).le (Collaring.time_nonneg r),
      mul_le_of_le_one_right (δ0 b).le hr⟩
  have cB : ∀ b r, c (b, r) ∈ (manifoldModel (k + 1 + 1)).boundary M ↔ r = 0 := by
    intro b r
    refine ⟨fun h => ?_, fun h => by rw [h, c0]; exact b.2⟩
    have a : c (⟨_, h⟩, 0) = c (b, r) := c0 _
    exact (congrArg Prod.snd (co.injective a)).symm
  set F := cornerData Γ.total hc with hF
  set γ := F.structure' with hγ
  set β₁ := (boundaryFaceData σ₁).structure' with hβ₁
  set φ := toHalf k with hφ
  set φ2 := prodRefl (toHalf k) (𝓡∂ 1) with hφ2
  have cv : ∀ (τ : DiffStructure (closedModel (k + 1))
      ((manifoldModel (k + 1 + 1)).boundary M)) x, ∃ a ∈ τ.atlas, x ∈ a.source ∧ a x ∈ φ.source :=
    fun τ x => let ⟨a, ha, xa⟩ := τ.cover x; ⟨a, ha, xa, mem_univ _⟩
  have cv2 : ∀ {Y : Type _} [TopologicalSpace Y]
      (τ : DiffStructure ((closedModel (k + 1)).prod (𝓡∂ 1)) Y) x,
      ∃ a ∈ τ.atlas, x ∈ a.source ∧ a x ∈ φ2.source :=
    fun τ x => let ⟨a, ha, xa⟩ := τ.cover x; ⟨a, ha, xa, mem_univ _, mem_univ _⟩
  set σB := β.transport φ (cv β) with hσB
  set σ₁B := β₁.transport φ (cv β₁) with hσ₁B
  set ΓB := γ.transport φ2 (cv2 γ) with hΓB
  have βf : β.Smooth σB id := (smooth_transport β φ (cv β)).1
  have βb : σB.Smooth β id := (smooth_transport β φ (cv β)).2
  have γf : γ.Smooth ΓB id := (smooth_transport γ φ2 (cv2 γ)).1
  have γb : ΓB.Smooth γ id := (smooth_transport γ φ2 (cv2 γ)).2
  have pf : (β.prod interval).Smooth (σB.prod interval) id :=
    (βf.comp (smooth_fst β interval)).prodMk (smooth_snd β interval)
  have pb : (σB.prod interval).Smooth (β.prod interval) id :=
    (βb.comp (smooth_fst σB interval)).prodMk (smooth_snd σB interval)
  have tp : (β.prod interval).transport φ2 (cv2 _) = σB.prod interval := by
    have a := (smooth_transport (β.prod interval) φ2 (cv2 _)).1
    have b := (smooth_transport (β.prod interval) φ2 (cv2 _)).2
    exact eq_of_smooth_id (pf.comp b) (a.comp pb)
  have back2 : ∀ {Y : Type _} [TopologicalSpace Y]
      (f : Y → (manifoldModel (k + 1 + 1)).boundary M × unitInterval) (fo : IsOpenEmbedding f)
      (τ : DiffStructure ((closedModel (k + 1)).prod (𝓡∂ 1)) Y),
      ΓB.comap f fo = τ.transport φ2 (cv2 τ) → γ.comap f fo = τ := by
    intro Y _ f fo τ h
    refine transport_inj φ2 (cv2 _) (cv2 τ) ?_
    rw [← h]
    exact transport_comap γ φ2 (cv2 γ) fo
  have pr : ∀ Rg : Opens ((manifoldModel (k + 1 + 1)).boundary M × unitInterval),
      γ.restrict Rg = (β.prod interval).restrict Rg →
      ΓB.restrict Rg = (σB.prod interval).restrict Rg := by
    intro Rg h
    refine restrict_eq_of_smoothOn ?_ ?_
    · have a : ΓB.SmoothOn γ id Rg := Smooth.smoothOn γb _
      have b := SmoothOn.trans (f := id) (g := id) a (smoothOn_id_of_restrict_eq h)
        (mapsTo_id _)
      exact SmoothOn.trans (f := id) (g := id) b (Smooth.smoothOn pf univ) (mapsTo_univ _ _)
    · have a : (σB.prod interval).SmoothOn (β.prod interval) id Rg := Smooth.smoothOn pb _
      have b := SmoothOn.trans (f := id) (g := id) a (smoothOn_id_of_restrict_eq h.symm)
        (mapsTo_id _)
      exact SmoothOn.trans (f := id) (g := id) b (Smooth.smoothOn γf univ) (mapsTo_univ _ _)
  obtain ⟨P0, P0s, eP0⟩ := hΓ0
  set Q : Opens (M × unitInterval) := P0 ⊔ ⟨U ×ˢ univ, hU.prod isOpen_univ⟩ with hQ
  have eQ : Γ.total.restrict Q = (σ.prod interval).restrict Q := by
    refine restrict_eq_of_forall fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨P0, hy, eP0⟩
    · exact ⟨⟨U ×ˢ univ, hU.prod isOpen_univ⟩, hy, hΓU⟩
  set RQ : Opens ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) :=
    ⟨faceIncl (k + 1) M ⁻¹' Q,
      Q.isOpen.preimage isClosedEmbedding_faceIncl.continuous⟩ with hRQ
  have eγ : γ.restrict RQ = (β.prod interval).restrict RQ :=
    face_restrict_prod Γ.total hc σ Q eQ RQ fun _ h => h
  have eΓB : ΓB.restrict RQ = (σB.prod interval).restrict RQ := pr RQ eγ
  have z0Q : ∀ b : (manifoldModel (k + 1 + 1)).boundary M, (b, (0 : unitInterval)) ∈ RQ :=
    fun b => Or.inl (P0s ⟨mem_univ _, mem_singleton _⟩)
  have bB : σB.boundary = ∅ := transport_boundary β (cv β)
  have corners : ΓB.HasProductCorners σB.boundary interval.boundary := by
    rw [bB]
    refine hasProductCorners_of_charts fun z => ?_
    obtain ⟨a, ha, za⟩ := γ.cover z
    refine ⟨a.trans φ2.toOpenPartialHomeomorph, γ.mem_transport φ2 (cv2 γ) ha,
      ⟨za, mem_univ _, mem_univ _⟩, ⟨fun h => ?_, fun h => h.1.elim⟩⟩
    have z0 := (mem_frontier_manifold (n := k) ((toHalf k).toOpenPartialHomeomorph (a z).1)).1 h.1
    have u : manifoldModel (k + 1) ((manifoldModel (k + 1)).symm
        (Fin.cons (Real.exp ((a z).1 0)) (Fin.tail (a z).1)))
        = Fin.cons (Real.exp ((a z).1 0)) (Fin.tail (a z).1) :=
      (manifoldModel (k + 1)).right_inv (mem_range_manifoldModel.2 (Real.exp_pos _).le)
    have w := congrFun u 0
    rw [Fin.cons_zero] at w
    exact ((Real.exp_pos ((a z).1 0)).ne' (w.symm.trans z0)).elim
  have j1s : β₁.Smooth γ fun x => (x, (1 : unitInterval)) := by
    refine F.smooth_lift ?_
    have a : σ₁.Smooth Γ.total fun x => (x, (1 : unitInterval)) := Γ.slice_one.1
    exact a.comp (boundaryFaceData σ₁).smooth_incl
  have slice1 : σ₁B.IsSliceOf ΓB 1 := by
    have f1 : β₁.Smooth σ₁B id := (smooth_transport β₁ φ (cv β₁)).1
    have b1 : σ₁B.Smooth β₁ id := (smooth_transport β₁ φ (cv β₁)).2
    have s : σ₁B.Smooth ΓB fun x => (x, (1 : unitInterval)) := γf.comp (j1s.comp b1)
    refine ⟨s, fun x => ?_⟩
    have hg : ΓB.Smooth Γ.total (faceIncl (k + 1) M) := F.smooth_incl.comp γb
    have comp : letI := σ₁B.chartedSpace
        letI := Γ.total.chartedSpace
        Injective (mfderiv (manifoldModel (k + 1)) (slabModel (k + 1))
          (faceIncl (k + 1) M ∘ fun x => (x, (1 : unitInterval))) x) → 
        letI := σ₁B.chartedSpace
        letI := ΓB.chartedSpace
        Injective (mfderiv (manifoldModel (k + 1)) ((manifoldModel (k + 1)).prod (𝓡∂ 1))
          (fun x : (manifoldModel (k + 1 + 1)).boundary M => (x, (1 : unitInterval))) x) := by
      intro inj
      let _ := σ₁B.chartedSpace
      let _ := Γ.total.chartedSpace
      let _ := ΓB.chartedSpace
      have q := mfderiv_comp x ((hg.contMDiffAt).mdifferentiableAt (by simp))
        ((s.contMDiffAt).mdifferentiableAt (x := x) (by simp))
      rw [q] at inj
      intro u w h
      refine inj ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
    refine comp ?_
    set vl : (manifoldModel (k + 1 + 1)).boundary M → M := Subtype.val with hvl
    set bid : (manifoldModel (k + 1 + 1)).boundary M → (manifoldModel (k + 1 + 1)).boundary M :=
      id with hbid
    have v : σ₁B.Smooth σ₁ Subtype.val := (boundaryFaceData σ₁).smooth_incl.comp b1
    have sl : σ₁.Smooth Γ.total fun x => (x, (1 : unitInterval)) := Γ.slice_one.1
    have iv : letI := σ₁B.chartedSpace
        letI := σ₁.chartedSpace
        Injective (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1 + 1)) vl x) := by
      have i1 : letI := σ₁B.chartedSpace
          letI := β₁.chartedSpace
          Injective (mfderiv (manifoldModel (k + 1)) (closedModel (k + 1))
            bid x) := by
        let _ := σ₁B.chartedSpace
        let _ := β₁.chartedSpace
        have a : MDifferentiableAt (manifoldModel (k + 1)) (closedModel (k + 1))
            bid x :=
          (b1.contMDiffAt).mdifferentiableAt (by simp)
        have b : MDifferentiableAt (closedModel (k + 1)) (manifoldModel (k + 1))
            bid x :=
          (f1.contMDiffAt).mdifferentiableAt (by simp)
        have q := mfderiv_comp x b a
        rw [show bid ∘ bid = id from rfl, mfderiv_id] at q
        intro u w h
        have q1 := congrArg (fun L => L u) q
        have q2 := congrArg (fun L => L w) q
        exact q1.trans ((congrArg _ h).trans q2.symm)
      have i2 := (boundaryFaceData σ₁).injective_mfderiv_incl x
      have inc : β₁.Smooth σ₁ vl := (boundaryFaceData σ₁).smooth_incl
      let _ := σ₁B.chartedSpace
      let _ := β₁.chartedSpace
      let _ := σ₁.chartedSpace
      have a : MDifferentiableAt (manifoldModel (k + 1)) (closedModel (k + 1))
          bid x :=
        (b1.contMDiffAt).mdifferentiableAt (by simp)
      have b : MDifferentiableAt (closedModel (k + 1)) (manifoldModel (k + 1 + 1)) vl x :=
        (inc.contMDiffAt).mdifferentiableAt (by simp)
      have q := mfderiv_comp x b a
      change Injective (mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1 + 1)) (vl ∘ bid) x)
      rw [q]
      exact i2.comp i1
    have i3 := Γ.slice_one.2 x.1
    let _ := σ₁B.chartedSpace
    let _ := σ₁.chartedSpace
    let _ := Γ.total.chartedSpace
    have a : MDifferentiableAt (manifoldModel (k + 1)) (manifoldModel (k + 1 + 1)) vl x :=
      (v.contMDiffAt).mdifferentiableAt (by simp)
    have b : MDifferentiableAt (manifoldModel (k + 1 + 1)) ((manifoldModel (k + 1 + 1)).prod (𝓡∂ 1))
        (fun x : M => (x, (1 : unitInterval))) x.1 :=
      (sl.contMDiffAt).mdifferentiableAt (by simp)
    have q := mfderiv_comp x b a
    change Injective (mfderiv (manifoldModel (k + 1)) ((manifoldModel (k + 1 + 1)).prod (𝓡∂ 1))
      ((fun x : M => (x, (1 : unitInterval))) ∘ vl) x)
    rw [q]
    exact i3.comp iv
  let ΓBc : σB.Concordance σ₁B :=
    { total := ΓB
      corners := corners
      slice_zero := (isSliceOf_prod σB interval 0).of_restrict_eq eΓB.symm z0Q
      slice_one := slice1 }
  let _ : ChartedSpace (ManifoldHalfSpace (k + 1))
      ((manifoldModel (k + 1 + 1)).boundary M) := σB.chartedSpace
  have hbB : (manifoldModel (k + 1)).boundary ((manifoldModel (k + 1 + 1)).boundary M) = ∅ := bB
  have B0 : ΓBc.total.AgreeNear (σB.prod interval) (univ ×ˢ {0}) :=
    ⟨RQ, fun z hz => by
      have h2 : z.2 = 0 := hz.2
      have e' : z = (z.1, 0) := Prod.ext rfl h2
      rw [e']
      exact z0Q _, eΓB⟩
  have BU : ∀ (S : Set M) (So : IsOpen S), S ⊆ U →
      ΓBc.total.restrict ⟨(Subtype.val ⁻¹' S : Set ((manifoldModel (k + 1 + 1)).boundary M)) ×ˢ univ,
          (So.preimage continuous_subtype_val).prod isOpen_univ⟩
        = (σB.prod interval).restrict ⟨(Subtype.val ⁻¹' S) ×ˢ univ,
          (So.preimage continuous_subtype_val).prod isOpen_univ⟩ := by
    intro S So SU
    exact restrict_eq_of_le eΓB fun z hz => Or.inr ⟨SU hz.1, mem_univ _⟩
  obtain ⟨g, g0, gimb, ⟨Zg, Zgo, subZg, fixZg⟩, gresp, gsurj, -⟩ :=
    isotopy_of_boundaryless_sigmaCompact (M := (manifoldModel (k + 1 + 1)).boundary M) hm hbB ΓBc
      B0 (C := Subtype.val ⁻¹' closure A) (U := Subtype.val ⁻¹' U) (D := univ) (V := univ)
      (isClosed_closure.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val)
      (preimage_mono AU) (BU U hU Subset.rfl) isClosed_univ isOpen_univ (subset_univ _)
      ⟨fun _ => 1, continuous_const⟩ fun _ => one_pos
  set g1 := g.slice 1 with hg1
  obtain ⟨g1o, g1e⟩ : (σB.prod interval).IsImbedding ΓB g1 :=
    isImbedding_of_near_univ (by rwa [union_univ, univ_prod_univ] at gimb)
  have gγ : γ.comap g1 g1.isOpenEmbedding = β.prod interval :=
    back2 g1 g1.isOpenEmbedding _ (g1e.trans tp.symm)
  have gfix : ∀ x : (manifoldModel (k + 1 + 1)).boundary M, g1 (x, 0) = (x, 0) := by
    intro x
    rw [hg1, fixZg 1 (subZg (Or.inl (Or.inr ⟨mem_univ _, mem_singleton _⟩))), g0]
    rfl
  have G0 : ∀ z, (g1 z).2 = 0 ↔ z.2 = 0 := by
    intro z
    constructor
    · intro h
      have a : g1 z = ((g1 z).1, 0) := Prod.ext rfl h
      have b : g1 ((g1 z).1, 0) = g1 z := (gfix _).trans a.symm
      exact (congrArg Prod.snd (g1.injective b)).symm
    · intro h
      have a : z = (z.1, 0) := Prod.ext rfl h
      rw [a, gfix]
  have G1 : ∀ z, (g1 z).2 = 1 ↔ z.2 = 1 := by
    intro z
    constructor
    · intro h
      obtain ⟨w, hw, ew⟩ := gsurj 1 (show g1 z ∈ univ ×ˢ {1} from ⟨mem_univ _, h⟩)
      rw [← g1.injective ew]
      exact hw.2
    · intro h
      exact (gresp 1 ⟨mem_univ _, h⟩).2
  set j : ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time
      → M × unitInterval :=
    Prod.map c id ∘ swapLast _ _ _ with hj
  have jo : IsOpenEmbedding j :=
    (co.prodMap IsOpenEmbedding.id).comp (swapLast _ _ _).isOpenEmbedding
  have jv : ∀ q : ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time,
      j q = (c (q.1.1, q.2), q.1.2) := fun _ => rfl
  have j0 : ∀ z, j (z, 0) = faceIncl (k + 1) M z := fun z => by
    rw [jv, c0]
    rfl
  have jt : ∀ q : ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time,
      (j q).2 = q.1.2 := fun _ => rfl
  have rangej : range j = range c ×ˢ (univ : Set unitInterval) := by
    rw [hj, (swapLast _ _ _).surjective.range_comp, range_prodMap, range_id]
  set η₀ := ((β.prod interval).prod halfline).changeModel (shiftEquiv (k + 1)) with hη₀
  have id0 := smooth_id_changeModel ((β.prod interval).prod halfline) (shiftEquiv (k + 1))
  have pre : (σ.prod interval).comap j jo = η₀ := by
    cases isEmpty_or_nonempty (((manifoldModel (k + 1 + 1)).boundary M × unitInterval)
        × Collaring.Time) with
    | inl h =>
      refine DiffStructure.ext (Set.ext fun a => iff_of_eq ?_)
      exact congrArg (fun τ => a ∈ DiffStructure.atlas τ) (Subsingleton.elim _ _)
    | inr h =>
    have : Nonempty ((manifoldModel (k + 1 + 1)).boundary M × Collaring.Time) :=
      ⟨(h.some.1.1, h.some.2)⟩
    refine comap_eq_of_smooth jo ?_ (leftInverse_invFun jo.injective) ?_
    · have a : ((β.prod interval).prod halfline).Smooth (σ.prod interval) j := by
        have p := smooth_fst (β.prod interval) halfline
        refine Smooth.prodMk (f := fun q : ((manifoldModel (k + 1 + 1)).boundary M × unitInterval)
            × Collaring.Time => c (q.1.1, q.2)) (g := fun q => q.1.2) ?_ ?_
        · exact cs.comp (((smooth_fst β interval).comp p).prodMk
            (smooth_snd (β.prod interval) halfline))
        · exact (smooth_snd β interval).comp p
      exact a.comp id0.2
    · have ci : σ.SmoothOn (β.prod halfline) (invFun c) (range c) := by
        have a := σ.smoothOn_invFun_comap co
        rw [cσ] at a
        exact SmoothOn.trans (f := invFun c) (g := id) a
          (Smooth.smoothOn (smooth_id_changeModel (β.prod halfline) (collarEquiv (k + 1))).2 univ)
          (mapsTo_univ _ _)
      set bk : M × unitInterval → ((manifoldModel (k + 1 + 1)).boundary M × unitInterval)
          × Collaring.Time :=
        fun p => (((invFun c p.1).1, p.2), (invFun c p.1).2) with hbk
      set Rj : Opens (M × unitInterval) := ⟨range j, jo.isOpen_range⟩ with hRj
      have inR : ∀ y ∈ Rj, y.1 ∈ range c := fun y hy => by
        have a : y ∈ range c ×ˢ (univ : Set unitInterval) := rangej ▸ hy
        exact a.1
      have b : (σ.prod interval).SmoothOn ((β.prod interval).prod halfline) bk Rj := by
        refine (smoothOn_iff_restrict _ _ bk Rj).2 ?_
        set τ := (σ.prod interval).restrict Rj with hτ
        have v : τ.Smooth (σ.prod interval) Subtype.val :=
          (σ.prod interval).smooth_comap Rj.isOpen.isOpenEmbedding_subtypeVal
        have a : τ.Smooth (β.prod halfline) fun y => invFun c y.1.1 :=
          Smooth.compOn ci co.isOpen_range ((smooth_fst σ interval).comp v) fun y => inR _ y.2
        exact (((smooth_fst β halfline).comp a).prodMk ((smooth_snd σ interval).comp v)).prodMk
          ((smooth_snd β halfline).comp a)
      have b' := SmoothOn.trans (f := bk) (g := id) b (Smooth.smoothOn id0.1 univ)
        (mapsTo_univ _ _)
      refine b'.of_eqOn fun y hy => ?_
      obtain ⟨q, rfl⟩ := hy
      change invFun j (j q) = bk (j q)
      rw [leftInverse_invFun jo.injective]
      have u : invFun c (c (q.1.1, q.2)) = (q.1.1, q.2) := leftInverse_invFun co.injective _
      change q = (((invFun c (c (q.1.1, q.2))).1, q.1.2), (invFun c (c (q.1.1, q.2))).2)
      rw [u]
  set η := collarStructure Γ.total hc with hη
  set Po : Set (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
    j ⁻¹' Q ∩ (fun q => q.1) ⁻¹' RQ with hPo
  have Poo : IsOpen Po := (Q.isOpen.preimage jo.continuous).inter
    (RQ.isOpen.preimage continuous_fst)
  set P : Opens (M × unitInterval) := ⟨j '' Po, jo.isOpenMap _ Poo⟩ with hP
  have Pj : (P : Set (M × unitInterval)) ⊆ range j := image_subset_range _ _
  have Pe : (Γ.total.comap j jo).restrict ⟨j ⁻¹' P, P.isOpen.preimage jo.continuous⟩
      = η.restrict ⟨j ⁻¹' P, P.isOpen.preimage jo.continuous⟩ := by
    set R : Opens (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
      ⟨j ⁻¹' P, P.isOpen.preimage jo.continuous⟩ with hR
    have inPo : ∀ q ∈ R, q ∈ Po := fun q hq => by
      obtain ⟨q', hq', e'⟩ := hq
      exact jo.injective e' ▸ hq'
    have a : (Γ.total.comap j jo).restrict R = η₀.restrict R := by
      have vo : IsOpenEmbedding (Subtype.val : R → _) := R.isOpen.isOpenEmbedding_subtypeVal
      rw [← pre]
      unfold DiffStructure.restrict
      rw [comap_comp, comap_comp]
      exact comap_eq_of_eq_restrict eQ _ fun q => (inPo q.1 q.2).1
    have b : ((β.prod interval).prod halfline).restrict R = (γ.prod halfline).restrict R :=
      prod_restrict_eq halfline eγ.symm fun q hq => (inPo q hq).2
    rw [a, hη₀, hη]
    unfold collarStructure DiffStructure.restrict
    rw [← changeModel_comap, ← changeModel_comap]
    exact congrArg (fun τ => τ.changeModel (shiftEquiv (k + 1))) b
  set κ : M → ℝ := fun x => gauge (P0 : Set (M × unitInterval)) (x, 0) / 2 with hκ
  have κc : Continuous κ :=
    (continuous_gauge.comp (continuous_id.prodMk continuous_const)).div_const 2
  have κ0 : ∀ x, 0 < κ x := fun x =>
    half_pos (gauge_pos P0.isOpen (P0s ⟨mem_univ _, mem_singleton _⟩))
  have κQ : ∀ (x : M) (t : unitInterval), (t : ℝ) ≤ κ x → (x, t) ∈ Q := by
    intro x t h
    refine Or.inl (mem_of_dist_lt_gauge (x := (x, (0 : unitInterval))) ?_)
    have d : dist (x, (0 : unitInterval)) (x, t) = (t : ℝ) := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      change |(0 : ℝ) - t| = t
      rw [zero_sub, abs_neg, abs_of_nonneg t.2.1]
    rw [d]
    have := κ0 x
    change (t : ℝ) ≤ gauge (P0 : Set (M × unitInterval)) (x, 0) / 2 at h
    change 0 < gauge (P0 : Set (M × unitInterval)) (x, 0) / 2 at this
    linarith
  have s2 : Continuous fun z : (manifoldModel (k + 1 + 1)).boundary M × unitInterval =>
      (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have x1 : Continuous fun z : (manifoldModel (k + 1 + 1)).boundary M × unitInterval =>
      z.1.1 := continuous_subtype_val.comp continuous_fst
  set Cc : Set ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) :=
    {z | z.1.1 ∈ closure A} ∪ {z | (z.2 : ℝ) ≤ κ z.1.1} with hCc
  have Ccc : IsClosed Cc := (isClosed_closure.preimage x1).union (isClosed_le s2 (κc.comp x1))
  have CcQ : ∀ z ∈ Cc, faceIncl (k + 1) M z ∈ Q := by
    rintro z (h | h)
    · exact Or.inr ⟨AU h, mem_univ _⟩
    · exact κQ z.1.1 z.2 h
  have CcP : ∀ z ∈ Cc, faceIncl (k + 1) M z ∈ P := by
    intro z hz
    refine ⟨(z, 0), ⟨?_, CcQ z hz⟩, j0 z⟩
    change j (z, 0) ∈ Q
    rw [j0]
    exact CcQ z hz
  obtain ⟨f, Uf, Ufo, Uf0, f0, ⟨femb, fimb⟩, ftime, fnear⟩ :=
    exists_corner_collar Γ.total hc β g1 gγ G0 G1 j jo j0 jt P Pj Pe Ccc CcP
  set ε : C(M × unitInterval, ℝ) :=
    ⟨fun w => min (e w.1 / 4) (min (gauge O' w.1) (max ((w.2 : ℝ) - κ w.1 / 2) 0)),
      ((el.continuous.comp continuous_fst).div_const 4).min
        ((continuous_gauge.comp continuous_fst).min
          (((continuous_subtype_val.comp continuous_snd).sub
            ((κc.comp continuous_fst).div_const 2)).max continuous_const))⟩ with hε
  have ε0 : ∀ w, 0 ≤ ε w := fun w => le_min (div_nonneg (epos _).le (by norm_num))
    (le_min (gauge_nonneg _) (le_max_right _ _))
  set Dc : Set ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) :=
    {z | z.1.1 ∈ closure Ec ∧ z.1.1 ∉ A ∧ κ z.1.1 ≤ (z.2 : ℝ)} with hDc
  have Dcc : IsClosed Dc := (isClosed_closure.preimage x1).inter
    ((Ao.isClosed_compl.preimage x1).inter (isClosed_le (κc.comp x1) s2))
  have εD : ∀ z ∈ Dc, 0 < ε (faceIncl (k + 1) M z) := by
    intro z hz
    refine lt_min (div_pos (epos _) (by norm_num)) (lt_min
      (gauge_pos O'o (O₂O' (subset_closure (EO₂ hz.1)))) (lt_max_of_lt_left ?_))
    change 0 < (z.2 : ℝ) - κ z.1.1 / 2
    have := κ0 z.1.1
    linarith [hz.2.2]
  obtain ⟨h, h0, hfix, h1, hC', hd, hresp⟩ :=
    Collaring.exists_isotopy_of_local_collarings (i := faceIncl (k + 1) M) (f := f) (g := j)
      Ufo Uf0 femb (jo.comp Ufo.isOpenEmbedding_subtypeVal) f0 j0 (C := Cc) (D := Dc) Ccc Dcc
      (fun x hx => (fnear x hx).filter_mono nhdsWithin_le_nhds) ε ε0 εD
  set Γh := Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding with hΓh
  set N : Set (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
    interior {q | q ∈ Uf ∧ h.slice 1 (j q) = f q} with hN
  have goodN : ∀ z : (manifoldModel (k + 1 + 1)).boundary M × unitInterval,
      z.1.1 ∈ Ec ∪ A → (z, (0 : Collaring.Time)) ∈ N := by
    intro z hz
    rw [hN, mem_interior_iff_mem_nhds]
    have U' : ∀ᶠ q in 𝓝 (z, (0 : Collaring.Time)), q ∈ Uf := Ufo.mem_nhds (Uf0 z)
    by_cases a : z.1.1 ∈ A ∨ (z.2 : ℝ) < κ z.1.1
    · have zC : z ∈ Cc := by
        rcases a with a | a
        exacts [Or.inl (subset_closure a), Or.inr a.le]
      set Oc : Set ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) :=
        {w | w.1.1 ∈ A} ∪ {w | (w.2 : ℝ) < κ w.1.1} with hOc
      have Oco : IsOpen Oc := (Ao.preimage x1).union (isOpen_lt s2 (κc.comp x1))
      have OC : Oc ⊆ Cc := by
        rintro w (w' | w')
        exacts [Or.inl (subset_closure w'),
          Or.inr (le_of_lt (show (w.2 : ℝ) < κ w.1.1 from w'))]
      have zO : z ∈ Oc := a
      filter_upwards [U', continuous_fst.continuousAt.preimage_mem_nhds (Oco.mem_nhds zO),
        fnear z zC] with q qU qC qf
      exact ⟨qU, (hC' 1 q qU (OC qC)).trans qf.symm⟩
    · rw [not_or, not_lt] at a
      have zD : z ∈ Dc := ⟨subset_closure (hz.resolve_right a.1), a.1, a.2⟩
      filter_upwards [U', h1 z zD] with q qU qe
      exact ⟨qU, qe⟩
  set N' : Opens (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
    ⟨N, isOpen_interior⟩ with hN'
  have eN : (Γh.comap j jo).restrict N' = η.restrict N' := by
    have NU : ∀ q ∈ N', q ∈ Uf ∧ h.slice 1 (j q) = f q := fun q hq =>
      interior_subset (s := {q | q ∈ Uf ∧ h.slice 1 (j q) = f q}) hq
    have vo : IsOpenEmbedding (Subtype.val : N' → _) := N'.isOpen.isOpenEmbedding_subtypeVal
    set Uo : Opens (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
      ⟨Uf, Ufo⟩ with hUo
    set inc : N' → Uo := fun q => ⟨q.1, (NU q.1 q.2).1⟩ with hinc
    have io : IsOpenEmbedding inc :=
      IsOpenEmbedding.of_comp inc Uo.isOpen.isOpenEmbedding_subtypeVal vo
    have a := congrArg (fun τ : DiffStructure (slabModel (k + 1)) Uo => τ.comap inc io) fimb
    have e1 : (h.slice 1 ∘ j ∘ (Subtype.val : N' → _)) = (f ∘ Subtype.val) ∘ inc :=
      funext fun q => (NU q.1 q.2).2
    change (Γh.comap j jo).comap Subtype.val vo = η.comap Subtype.val vo
    have b : (Γh.comap j jo).comap Subtype.val vo
        = (Γ.total.comap (f ∘ Subtype.val) femb).comap inc io := by
      rw [hΓh, comap_comp, comap_comp, comap_comp]
      congr 1
    rw [b, a]
    unfold DiffStructure.restrict
    rw [comap_comp]
    rfl
  set Z : Set ((manifoldModel (k + 1 + 1)).boundary M × (manifoldModel (k + 1 + 1)).boundary M) :=
    {p | ∀ r ∈ Icc (0 : ℝ) 1, dist (c (p.2, Collaring.atTime r)) (c (p.1, Collaring.atTime r))
      < e (c (p.1, Collaring.atTime r)) / 8} with hZ
  have cjoint : Continuous fun q : (manifoldModel (k + 1 + 1)).boundary M × ℝ =>
      c (q.1, Collaring.atTime q.2) :=
    co.continuous.comp (continuous_fst.prodMk (Collaring.continuous_atTime.comp continuous_snd))
  have Zo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := p)
      (P := fun p r => dist (c (p.2, Collaring.atTime r)) (c (p.1, Collaring.atTime r))
        < e (c (p.1, Collaring.atTime r)) / 8) fun r hr => ?_
    have a1 : Continuous fun q : ((manifoldModel (k + 1 + 1)).boundary M
        × (manifoldModel (k + 1 + 1)).boundary M) × ℝ => c (q.1.1, Collaring.atTime q.2) :=
      cjoint.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have a2 : Continuous fun q : ((manifoldModel (k + 1 + 1)).boundary M
        × (manifoldModel (k + 1 + 1)).boundary M) × ℝ => c (q.1.2, Collaring.atTime q.2) :=
      cjoint.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (isOpen_lt (a2.dist a1) ((el.continuous.comp a1).div_const 8)).mem_nhds (hp r hr)
  set mn : (manifoldModel (k + 1 + 1)).boundary M → ℝ :=
    fun x => sInf ((fun r => e (c (x, Collaring.atTime r)) / 8) '' Icc (0 : ℝ) 1) with hmn
  have mnc : Continuous mn :=
    isCompact_Icc.continuous_sInf (f := fun x r => e (c (x, Collaring.atTime r)) / 8)
      ((el.continuous.comp cjoint).div_const 8)
  have mnpos : ∀ x, 0 < mn x := fun x => by
    have cr : Continuous fun r => e (c (x, Collaring.atTime r)) / 8 :=
      (el.continuous.comp (cjoint.comp (continuous_const.prodMk continuous_id))).div_const 8
    obtain ⟨r, -, hr⟩ := (isCompact_Icc.image cr).sInf_mem
      ((nonempty_Icc.2 zero_le_one).image _)
    change 0 < sInf _
    rw [← hr]
    exact div_pos (epos _) (by norm_num)
  have mnle : ∀ x (r : ℝ), r ∈ Icc (0 : ℝ) 1 → mn x ≤ e (c (x, Collaring.atTime r)) / 8 := by
    intro x r hr
    have cr : Continuous fun r => e (c (x, Collaring.atTime r)) / 8 :=
      (el.continuous.comp (cjoint.comp (continuous_const.prodMk continuous_id))).div_const 8
    exact csInf_le (isCompact_Icc.image cr).bddBelow (mem_image_of_mem _ hr)
  set εB : (manifoldModel (k + 1 + 1)).boundary M → ℝ := fun x =>
    min (min (gauge Z (x, x)) (max (gauge (Ec ∪ A) x.1) (gauge Dᶜ x.1))) (mn x) with hεB
  have εBc : Continuous εB :=
    ((continuous_gauge.comp (continuous_id.prodMk continuous_id)).min
      ((continuous_gauge.comp continuous_subtype_val).max
        (continuous_gauge.comp continuous_subtype_val))).min mnc
  have εB0 : ∀ x, 0 < εB x := by
    intro x
    refine lt_min (lt_min (gauge_pos Zo fun r _ => ?_) ?_) (mnpos x)
    · rw [dist_self]
      exact div_pos (epos _) (by norm_num)
    by_cases a : x.1 ∈ Ec ∪ A
    · exact lt_max_of_lt_left (gauge_pos (Eco.union Ao) a)
    · exact lt_max_of_lt_right (gauge_pos hD.isOpen_compl fun d => a (DEA d))
  obtain ⟨g', g'0, ⟨Wg, Wgs, w1o, w1e⟩, ⟨Zg', Zg'o, subZg', fixZg'⟩, g'resp, g'surj, g'small⟩ :=
    isotopy_of_boundaryless_sigmaCompact (M := (manifoldModel (k + 1 + 1)).boundary M) hm hbB ΓBc
      B0 (C := Subtype.val ⁻¹' closure A') (U := Subtype.val ⁻¹' A)
      (D := Subtype.val ⁻¹' D) (V := Subtype.val ⁻¹' O₂)
      (isClosed_closure.preimage continuous_subtype_val) (Ao.preimage continuous_subtype_val)
      (preimage_mono A'A) (BU A Ao (subset_closure.trans AU))
      (hD.preimage continuous_subtype_val) (O₂o.preimage continuous_subtype_val)
      (fun x hx => EO₂ (subset_closure (DE ⟨hx.1, fun a => hx.2 (subset_closure a)⟩)))
      ⟨εB, εBc⟩ εB0
  have g'0a : ∀ w, g'.slice 0 w = w := fun w => by
    rw [g'0]
    rfl
  have g'Z : ∀ τ, ∀ w ∈ Zg', g'.slice τ w = w := fun τ w hw => by rw [fixZg' τ hw, g'0a]
  have g'fix : ∀ τ (y : (manifoldModel (k + 1 + 1)).boundary M × unitInterval),
      y.1.1 ∉ O₂ ∨ τ = 0 → g'.slice τ y = y := by
    rintro τ y (a | a)
    · exact g'Z τ y (subZg' (Or.inl (Or.inl ⟨a, mem_univ _⟩)))
    · rw [a, g'0a]
  set lam : Collaring.Time → unitInterval :=
    fun r => projIcc 0 1 zero_le_one (2 - 2 * Collaring.time r) with hlam
  have lamc : Continuous lam := continuous_projIcc.comp
    (continuous_const.sub (continuous_const.mul Collaring.continuous_time))
  have lam1 : ∀ r, Collaring.time r ≤ 1 / 2 → lam r = 1 := fun r hr =>
    projIcc_of_right_le _ (by linarith)
  have lam0 : ∀ r, 1 ≤ Collaring.time r → lam r = 0 := fun r hr =>
    projIcc_of_le_left _ (by linarith)
  set K : unitInterval → ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time
      → ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time :=
    fun t q => (g'.slice (t * lam q.2) q.1, q.2) with hK
  set Ki : unitInterval → ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time
      → ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time :=
    fun t q => ((g'.slice (t * lam q.2)).symm q.1, q.2) with hKi
  have KiK : ∀ t q, Ki t (K t q) = q := fun t q =>
    Prod.ext ((g'.slice (t * lam q.2)).symm_apply_apply _) rfl
  have KKi : ∀ t q, K t (Ki t q) = q := fun t q =>
    Prod.ext ((g'.slice (t * lam q.2)).apply_symm_apply _) rfl
  have mv : ∀ t q, K t q ≠ q → (j q).1 ∈ W ∩ O' ∧ Collaring.time q.2 ≤ 1 := by
    intro t q hq
    have a : q.1.1.1 ∈ O₂ := by
      by_contra n
      exact hq (Prod.ext (g'fix _ _ (Or.inl n)) rfl)
    have b : Collaring.time q.2 ≤ 1 := by
      by_contra n
      refine hq (Prod.ext (g'fix _ _ (Or.inr ?_)) rfl)
      rw [lam0 _ (le_of_lt (not_le.1 n)), mul_zero]
    have d := cT q.1.1 q.2 b
    exact ⟨⟨d.1, d.2.resolve_right fun n => n (subset_closure a)⟩, b⟩
  have fix2 : ∀ t q, (j q).1 ∉ W ∩ O' → K t q = q ∧ Ki t q = q := by
    intro t q hq
    have a : K t q = q := by
      by_contra n
      exact hq (mv t q n).1
    exact ⟨a, by conv_lhs => rw [← a, KiK]⟩
  set ext : (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time →
      ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) →
      M × unitInterval → M × unitInterval :=
    fun κ z => if h : z ∈ range j then j (κ h.choose) else z with hext
  have ein : ∀ κ q, ext κ (j q) = j (κ q) := by
    intro κ q
    have h : j q ∈ range j := ⟨q, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left h]
    exact congrArg (fun a => j (κ a)) (jo.injective h.choose_spec)
  have eout : ∀ κ z, z ∉ range j → ext κ z = z := fun κ z h => dite_eq_right h
  have cover : ∀ z : M × unitInterval, z.1 ∈ closure (W ∩ O') → z ∈ range j := by
    intro z hz
    rw [rangej, rangec]
    exact ⟨Wc (closure_mono inter_subset_left hz), mem_univ _⟩
  have econt : ∀ m : unitInterval
      → (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time)
      → (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time),
      (Continuous fun p : unitInterval
      × (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) =>
      m p.1 p.2) → (∀ t q, (j q).1 ∉ W ∩ O' → m t q = q) →
      Continuous fun p : unitInterval × (M × unitInterval) => ext (m p.1) p.2 := by
    intro m mc mfix
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases a : p.2 ∈ range j
    · obtain ⟨q, hq⟩ := a
      have em : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) j) :=
        IsOpenEmbedding.id.prodMap jo
      have p' : p = Prod.map id j (p.1, q) := Prod.ext rfl hq.symm
      rw [p', ← em.continuousAt_iff]
      have u : ((fun p : unitInterval × (M × unitInterval) => ext (m p.1) p.2) ∘ Prod.map id j)
          = fun p => j (m p.1 p.2) := funext fun p => ein _ _
      rw [u]
      exact (jo.continuous.comp mc).continuousAt
    · have n : p.2.1 ∉ closure (W ∩ O') := fun h => a (cover _ h)
      have ev : ∀ᶠ y : unitInterval × (M × unitInterval) in 𝓝 p, y.2 = ext (m y.1) y.2 := by
        have o : IsOpen {y : unitInterval × (M × unitInterval) | y.2.1 ∉ closure (W ∩ O')} :=
          isClosed_closure.isOpen_compl.preimage (continuous_fst.comp continuous_snd)
        filter_upwards [o.mem_nhds n] with y hy
        by_cases b : y.2 ∈ range j
        · obtain ⟨q, hq⟩ := b
          rw [← hq, ein, mfix]
          rw [hq]
          exact fun h => hy (subset_closure h)
        · rw [eout _ _ b]
      exact continuous_snd.continuousAt.congr ev
  have g'c : Continuous fun p : unitInterval
      × ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) => g'.slice p.1 p.2 :=
    continuous_snd.comp g'.toHomeomorph.continuous
  have g'ci : Continuous fun p : unitInterval
      × ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) => (g'.slice p.1).symm p.2 :=
    continuous_snd.comp g'.toHomeomorph.symm.continuous
  have par : Continuous fun p : unitInterval
      × (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) =>
      (p.1 * lam p.2.2, p.2.1) :=
    (continuous_fst.mul (lamc.comp (continuous_snd.comp continuous_snd))).prodMk
      (continuous_fst.comp continuous_snd)
  have Kc : Continuous fun p : unitInterval
      × (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) =>
      K p.1 p.2 := (g'c.comp par).prodMk (continuous_snd.comp continuous_snd)
  have Kic : Continuous fun p : unitInterval
      × (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) =>
      Ki p.1 p.2 := (g'ci.comp par).prodMk (continuous_snd.comp continuous_snd)
  have einv : ∀ κ κ' : ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time →
      ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time,
      (∀ q, κ' (κ q) = q) → ∀ z, ext κ' (ext κ z) = z := by
    intro κ κ' u z
    by_cases a : z ∈ range j
    · obtain ⟨q, rfl⟩ := a
      rw [ein, ein, u]
    · rw [eout κ z a, eout κ' z a]
  set G : Isotopy (M × unitInterval) (M × unitInterval) :=
    Collaring.isotopyOfInverse (fun t => ext (K t)) (fun t => ext (Ki t))
      (fun t => einv _ _ (KiK t)) (fun t => einv _ _ (KKi t))
      (econt K Kc fun t q h => (fix2 t q h).1) (econt Ki Kic fun t q h => (fix2 t q h).2) with hG
  have Gin : ∀ t q, G.slice t (j q) = j (K t q) := fun t q => ein _ _
  have Gout : ∀ t z, z ∉ range j → G.slice t z = z := fun t z h => eout _ _ h
  have Gfix1 : ∀ t (z : M × unitInterval), z.1 ∉ W ∩ O' → G.slice t z = z := by
    intro t z hz
    by_cases a : z ∈ range j
    · obtain ⟨q, rfl⟩ := a
      rw [Gin, (fix2 t q hz).1]
    · exact Gout t z a
  have Gfix2 : ∀ t q, q.1 ∈ Zg' → G.slice t (j q) = j q := by
    intro t q hq
    rw [Gin]
    exact congrArg j (Prod.ext (g'Z _ _ hq) rfl)
  have G00 : ∀ z, G.slice 0 z = z := by
    intro z
    by_cases a : z ∈ range j
    · obtain ⟨q, rfl⟩ := a
      rw [Gin]
      exact congrArg j (Prod.ext (g'fix _ _ (Or.inr (zero_mul _))) rfl)
    · exact Gout 0 z a
  have Glev : ∀ t (z : M × unitInterval), z.2 = 1 → (G.slice t z).2 = 1 := by
    intro t z hz
    by_cases a : z ∈ range j
    · obtain ⟨q, rfl⟩ := a
      rw [Gin]
      change (g'.slice (t * lam q.2) q.1).2 = 1
      exact (g'resp _ ⟨mem_univ _, hz⟩).2
    · rw [Gout t z a]
      exact hz
  have Gsur : ∀ t (z : M × unitInterval), z.2 = 1 → ∃ w : M × unitInterval,
      w.2 = 1 ∧ G.slice t w = z := by
    intro t z hz
    by_cases a : z ∈ range j
    · obtain ⟨q, rfl⟩ := a
      obtain ⟨y, hy, ey⟩ := g'surj (t * lam q.2)
        (show q.1 ∈ univ ×ˢ {1} from ⟨mem_univ _, hz⟩)
      refine ⟨j (y, q.2), hy.2, ?_⟩
      rw [Gin]
      exact congrArg j (Prod.ext ey rfl)
    · exact ⟨z, hz, Gout t z a⟩
  have Gbd : ∀ t z, (G.slice t z).1 ∈ (manifoldModel (k + 1 + 1)).boundary M
      ↔ z.1 ∈ (manifoldModel (k + 1 + 1)).boundary M := by
    intro t z
    by_cases a : z ∈ range j
    · obtain ⟨q, rfl⟩ := a
      rw [Gin]
      change c ((K t q).1.1, q.2) ∈ _ ↔ c (q.1.1, q.2) ∈ _
      rw [cB, cB]
    · rw [Gout t z a]
  have Gsmall : ∀ t w, dist (G.slice t w) w ≤ e w.1 / 8 := by
    intro t w
    have triv : G.slice t w = w → dist (G.slice t w) w ≤ e w.1 / 8 := fun u => by
      rw [u, dist_self]
      exact (div_pos (epos _) (by norm_num)).le
    by_cases a : w ∈ range j
    swap
    · exact triv (Gout t w a)
    obtain ⟨q, rfl⟩ := a
    by_cases n : K t q = q
    · exact triv (by rw [Gin, n])
    have r1 := (mv t q n).2
    have rr : q.2 = Collaring.atTime (Collaring.time q.2) := (Collaring.atTime_time _).symm
    have tm : Collaring.time q.2 ∈ Icc (0 : ℝ) 1 := ⟨Collaring.time_nonneg _, r1⟩
    set y := q.1 with hy
    set y' := g'.slice (t * lam q.2) y with hy'
    have d : dist y' y < εB y.1 := g'small _ _
    have d1 : dist y'.1 y.1 ≤ dist y' y := le_max_left _ _
    have d2 : dist y'.2 y.2 ≤ dist y' y := le_max_right _ _
    have mz : (y.1, y'.1) ∈ Z := by
      refine mem_of_dist_lt_gauge (x := (y.1, y.1)) ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact d1.trans_lt (d.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    have k1 := mz (Collaring.time q.2) tm
    have k2 := mnle y.1 _ tm
    rw [← rr] at k1 k2
    have k3 : dist y'.2 y.2 < mn y.1 := d2.trans_lt (d.trans_le (min_le_right _ _))
    rw [Gin, Prod.dist_eq]
    refine max_le ?_ ?_
    · exact k1.le
    · exact (k3.le.trans k2)
  set H : Isotopy (M × unitInterval) (M × unitInterval) :=
    ⟨G.toHomeomorph.trans h.toHomeomorph, fun z => by
      rw [Homeomorph.trans_apply, h.fst_apply, G.fst_apply]⟩ with hH
  have hap : ∀ t z, H.slice t z = h.slice t (G.slice t z) := by
    intro t z
    have q : G.toHomeomorph (t, z) = (t, G.slice t z) := Prod.ext (G.fst_apply _) rfl
    change (h.toHomeomorph (G.toHomeomorph (t, z))).2 = _
    rw [q]
    rfl
  have h0a : ∀ w, h.slice 0 w = w := fun w => by
    rw [h0]
    rfl
  have hZ0 : ∀ t w, ε w = 0 → h.slice t w = w := fun t w u => by
    have a := hd t w
    rw [u] at a
    exact dist_le_zero.1 a
  set Zh : Set (M × unitInterval) :=
    {w | w.1 ∉ closure O'} ∪ {w | (w.2 : ℝ) < κ w.1 / 2} with hZh
  have Zho : IsOpen Zh := (isClosed_closure.isOpen_compl.preimage continuous_fst).union
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) ((κc.comp continuous_fst).div_const 2))
  have hZh' : ∀ t, ∀ w ∈ Zh, h.slice t w = w := by
    rintro t w (a | a)
    · refine hZ0 t w (le_antisymm ?_ (ε0 w))
      have u : gauge O' w.1 = 0 := gauge_eq_zero fun m => a (subset_closure m)
      exact (min_le_right _ _).trans ((min_le_left _ _).trans u.le)
    · refine hZ0 t w (le_antisymm ?_ (ε0 w))
      have u : max ((w.2 : ℝ) - κ w.1 / 2) 0 = 0 := max_eq_right (by
        have : (w.2 : ℝ) < κ w.1 / 2 := a
        linarith)
      exact (min_le_right _ _).trans ((min_le_right _ _).trans u.le)
  have hfix' : ∀ t z, h.slice t (faceIncl (k + 1) M z) = faceIncl (k + 1) M z := fun t z => by
    rw [hfix t (mem_range_self z), h0a]
  have hbd : ∀ t w, (h.slice t w).1 ∈ (manifoldModel (k + 1 + 1)).boundary M
      ↔ w.1 ∈ (manifoldModel (k + 1 + 1)).boundary M := by
    intro t w
    constructor
    · intro a
      set y := h.slice t w with hy
      have u : h.slice t y = y := hfix' t (⟨y.1, a⟩, y.2)
      rw [← (h.slice t).injective u]
      exact a
    · intro a
      have u : h.slice t w = w := hfix' t (⟨w.1, a⟩, w.2)
      rw [u]
      exact a
  have hlev : h.Respects (univ ×ˢ {1}) := by
    refine hresp {z | z.2 = 1} (univ ×ˢ {1}) (fun z hz => ?_) fun z _ => ?_
    · exact ⟨fun a => (ftime z hz).2.1 a.2, fun a => ⟨mem_univ _, (ftime z hz).2.2 a⟩⟩
    · exact ⟨fun a => a.2, fun a => ⟨mem_univ _, a⟩⟩
  have hlevc : h.Respects (univ ×ˢ {1})ᶜ := by
    refine hresp {z | z.2 ≠ 1} _ (fun z hz => ?_) fun z _ => ?_
    · exact ⟨fun a b => a ⟨mem_univ _, (ftime z hz).2.2 b⟩,
        fun a b => a ((ftime z hz).2.1 b.2)⟩
    · exact ⟨fun a b => a ⟨mem_univ _, b⟩, fun a b => a b.2⟩
  have dCO : ∀ x ∈ A'', x ∉ closure O' := fun x hx a => (O'V a).2 (subset_closure hx)
  refine ⟨H, Homeomorph.ext fun z => by rw [hap, G00, h0a]; rfl, ?_, fun t z => ?_, ?_, ?_, ?_, ?_⟩
  · set ZG : Set (M × unitInterval) :=
      {z | z.1 ∉ closure (W ∩ O')} ∪ j '' (Prod.fst ⁻¹' Zg') with hZG
    have ZGo : IsOpen ZG := (isClosed_closure.isOpen_compl.preimage continuous_fst).union
      (jo.isOpenMap _ (Zg'o.preimage continuous_fst))
    have GZG : ∀ t, ∀ z ∈ ZG, G.slice t z = z := by
      rintro t z (a | ⟨q, hq, rfl⟩)
      · exact Gfix1 t z fun m => a (subset_closure m)
      · exact Gfix2 t q hq
    have fix : ∀ t, ∀ z ∈ Zh ∩ ZG, H.slice t z = z := fun t z hz => by
      rw [hap, GZG t z hz.2, hZh' t z hz.1]
    refine ⟨Zh ∩ ZG, Zho.inter ZGo, fun z hz => ?_, fun t z hz => by rw [fix t z hz, fix 0 z hz]⟩
    have sub : closure (W ∩ O') ⊆ closure O' := closure_mono inter_subset_right
    rcases hz with (hz | hz) | hz
    · have n : z.1 ∉ closure O' := fun a => hz.1 (O'V a).1
      exact ⟨Or.inl n, Or.inl fun a => n (sub a)⟩
    · have z2 : z.2 = 0 := hz.2
      refine ⟨Or.inr ?_, ?_⟩
      · change (z.2 : ℝ) < κ z.1 / 2
        rw [z2]
        exact half_pos (κ0 _)
      by_cases a : z.1 ∈ closure (W ∩ O')
      · obtain ⟨q, hq⟩ := cover z a
        refine Or.inr ⟨q, subZg' (Or.inl (Or.inr ⟨mem_univ _, ?_⟩)), hq⟩
        exact (jt q).symm.trans ((congrArg Prod.snd hq).trans z2)
      · exact Or.inl a
    · have n : z.1 ∉ closure O' := dCO _ (CA'' hz.1)
      exact ⟨Or.inl n, Or.inl fun a => n (sub a)⟩
  · rw [hap, hbd, Gbd]
  · intro t z hz
    rw [hap]
    exact hlev t ⟨mem_univ _, Glev t z hz.2⟩
  · intro t z hz
    set w := (h.slice t).symm z with hw
    have wz : h.slice t w = z := (h.slice t).apply_symm_apply z
    have w1 : w ∈ (univ ×ˢ {1} : Set (M × unitInterval)) := by
      by_contra n
      exact hlevc t n (wz.symm ▸ hz)
    obtain ⟨v, v1, ev⟩ := Gsur t w w1.2
    exact ⟨v, ⟨mem_univ _, v1⟩, by rw [hap, ev, wz]⟩
  · intro t w
    have a : dist (h.slice t (G.slice t w)) (G.slice t w) ≤ e (G.slice t w).1 / 4 :=
      (hd t _).trans (min_le_left _ _)
    have b := Gsmall t w
    have d : dist (G.slice t w).1 w.1 ≤ dist (G.slice t w) w := le_max_left _ _
    have l := el.dist_le_mul (G.slice t w).1 w.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at l
    have l' := (abs_le.1 l).2
    have tri := dist_triangle (h.slice t (G.slice t w)) (G.slice t w) w
    rw [hap]
    linarith [epos w.1]
  · set H1 := H.slice 1 with hH1
    set Good : Set (M × unitInterval) := {z | ∃ O : Opens (M × unitInterval), z ∈ O ∧
      (Γ.total.comap H1 H1.isOpenEmbedding).restrict O = (σ.prod interval).restrict O} with hGood
    have Goodo : IsOpen Good := by
      refine isOpen_iff_mem_nhds.2 fun z ⟨O, zO, eO⟩ => ?_
      exact mem_of_superset (O.isOpen.mem_nhds zO) fun y hy => ⟨O, hy, eO⟩
    have nearC : ∀ z : M × unitInterval, z.1 ∈ A'' → z ∈ Good := by
      intro z hz
      set O : Opens (M × unitInterval) := ⟨A'' ×ˢ univ, A''o.prod isOpen_univ⟩ with hO
      refine ⟨O, ⟨hz, mem_univ _⟩, ?_⟩
      rw [restrict_comap_of_eqOn Γ.total H1 O fun y hy => by
        have n := dCO _ hy.1
        rw [hH1, hap, Gfix1 1 y fun m => n (subset_closure m.2), hZh' 1 y (Or.inl n)]]
      exact restrict_eq_of_le hΓU fun y hy =>
        ⟨AU (subset_closure (A'A (subset_closure (A''A' (subset_closure hy.1))))), mem_univ _⟩
    have nearD : ∀ z : M × unitInterval,
        z.1 ∈ (manifoldModel (k + 1 + 1)).boundary M → z.1 ∈ D → z ∈ Good := by
      intro z zB zD
      set y : (manifoldModel (k + 1 + 1)).boundary M × unitInterval := (⟨z.1, zB⟩, z.2) with hy
      set P1 : ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time →
          ((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time :=
        Prod.map (g'.slice 1) id with hP1
      set R : Set (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
        {q | q.1 ∈ Wg} ∩ {q | Collaring.time q.2 < 1 / 2} ∩ P1 ⁻¹' N with hR
      have Ro : IsOpen R := ((Wg.isOpen.preimage continuous_fst).inter
        (isOpen_lt (Collaring.continuous_time.comp continuous_snd) continuous_const)).inter
        (isOpen_interior.preimage ((g'.slice 1).continuous.prodMap continuous_id))
      have yR : (y, (0 : Collaring.Time)) ∈ R := by
        refine ⟨⟨Wgs ⟨Or.inr zD, mem_univ _⟩, ?_⟩, goodN (g'.slice 1 y) ?_⟩
        · change (0 : ℝ) < 1 / 2
          norm_num
        have d : dist (g'.slice 1 y) y < εB y.1 := g'small _ _
        have d1 : dist (g'.slice 1 y).1.1 z.1 ≤ dist (g'.slice 1 y) y := le_max_left _ _
        have gz : gauge Dᶜ z.1 = 0 := gauge_eq_zero fun m => m zD
        have le : εB y.1 ≤ gauge (Ec ∪ A) z.1 := by
          refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
          change max (gauge (Ec ∪ A) z.1) (gauge Dᶜ z.1) ≤ _
          rw [gz, max_eq_left (gauge_nonneg _)]
        refine mem_of_dist_lt_gauge (x := z.1) ?_
        rw [dist_comm]
        exact d1.trans_lt (d.trans_le le)
      set RO : Opens (((manifoldModel (k + 1 + 1)).boundary M × unitInterval) × Collaring.Time) :=
        ⟨R, Ro⟩ with hRO
      have vo : IsOpenEmbedding (Subtype.val : RO → _) := RO.isOpen.isOpenEmbedding_subtypeVal
      set O : Opens (M × unitInterval) := ⟨j '' R, jo.isOpenMap _ Ro⟩ with hO
      refine ⟨O, ⟨(y, 0), yR, j0 y⟩, ?_⟩
      have P1o : IsOpenEmbedding P1 :=
        (g'.slice 1).isOpenEmbedding.prodMap IsOpenEmbedding.id
      have key : (Γ.total.comap H1 H1.isOpenEmbedding).comap (j ∘ (Subtype.val : RO → _))
            (jo.comp vo) = (σ.prod interval).comap (j ∘ (Subtype.val : RO → _)) (jo.comp vo) := by
        set inc : RO → N' := fun q => ⟨P1 q.1, q.2.2⟩ with hinc
        have io : IsOpenEmbedding inc :=
          IsOpenEmbedding.of_comp inc N'.isOpen.isOpenEmbedding_subtypeVal (P1o.comp vo)
        have l1 : (Γ.total.comap H1 H1.isOpenEmbedding).comap (j ∘ (Subtype.val : RO → _))
              (jo.comp vo) = η.comap (P1 ∘ (Subtype.val : RO → _)) (P1o.comp vo) := by
          have a := congrArg (fun τ : DiffStructure (slabModel (k + 1)) N' => τ.comap inc io) eN
          have e1 : (H1 ∘ j ∘ (Subtype.val : RO → _))
              = (h.slice 1 ∘ j ∘ (Subtype.val : N' → _)) ∘ inc := by
            funext q
            have t : lam q.1.2 = 1 := lam1 _ (le_of_lt q.2.1.2)
            change H1 (j q.1) = h.slice 1 (j (P1 q.1))
            rw [hH1, hap, Gin]
            change h.slice 1 (j (g'.slice (1 * lam q.1.2) q.1.1, q.1.2)) = _
            rw [t, mul_one]
            rfl
          unfold DiffStructure.restrict at a
          rw [hΓh, comap_comp, comap_comp, comap_comp, comap_comp] at a
          rw [comap_comp]
          simp only [e1]
          exact a
        have wv : IsOpenEmbedding (Subtype.val : Wg → _) := Wg.isOpen.isOpenEmbedding_subtypeVal
        have gW : γ.comap (g'.slice 1 ∘ (Subtype.val : Wg → _)) w1o
            = (β.prod interval).restrict Wg := by
          refine back2 _ w1o _ (w1e.trans ?_)
          unfold DiffStructure.restrict
          rw [← tp]
          exact (transport_comap (β.prod interval) φ2 (cv2 _) wv).symm
        set rho : RO → Wg × Collaring.Time := fun q => (⟨q.1.1, q.2.1.1⟩, q.1.2) with hrho
        have ro : IsOpenEmbedding rho :=
          IsOpenEmbedding.of_comp rho (wv.prodMap IsOpenEmbedding.id) vo
        have l2 : (γ.prod halfline).comap (P1 ∘ (Subtype.val : RO → _)) (P1o.comp vo)
            = ((β.prod interval).prod halfline).comap (Subtype.val : RO → _) vo := by
          have a : (γ.prod halfline).comap (Prod.map (g'.slice 1 ∘ (Subtype.val : Wg → _)) id)
                (w1o.prodMap IsOpenEmbedding.id)
              = ((β.prod interval).prod halfline).comap (Prod.map (Subtype.val : Wg → _) id)
                (wv.prodMap IsOpenEmbedding.id) := by
            rw [comap_prod γ halfline w1o IsOpenEmbedding.id,
              comap_prod (β.prod interval) halfline wv IsOpenEmbedding.id, gW]
            rfl
          have b := congrArg (fun τ : DiffStructure _ (Wg × Collaring.Time) => τ.comap rho ro) a
          simp only [comap_comp] at b
          exact b
        refine l1.trans ?_
        rw [← comap_comp (σ.prod interval) vo jo, pre, hη, hη₀]
        unfold collarStructure
        rw [← changeModel_comap, ← changeModel_comap]
        exact congrArg (fun τ => τ.changeModel (shiftEquiv (k + 1))) l2
      refine restrict_eq_of_comap_eq (jo.comp vo) key fun w hw => ?_
      obtain ⟨q, hq, rfl⟩ := hw
      exact ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨A₁, A₁o, SA, AG⟩ := exists_fixed_tube
      (S := (manifoldModel (k + 1 + 1)).boundary M ∩ (C ∪ D) ∪ C) (Z := Good) Goodo (by
        rintro z ⟨hz | hz, -⟩
        · rcases hz.2 with a | a
          · exact nearC z (CA'' a)
          · exact nearD z hz.1 a
        · exact nearC z (CA'' hz))
    refine ⟨A₁, A₁o, SA, restrict_eq_of_forall fun z hz => ?_⟩
    exact AG hz

end Novikov.Concordance
