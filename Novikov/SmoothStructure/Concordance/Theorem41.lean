module

public import Novikov.SmoothStructure.Concordance.BoundaryStraighten

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov.Concordance

open DiffStructure

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

theorem isotopy_of_sigmaCompact [SigmaCompactSpace M]
    {σ σ₁ : DiffStructure (manifoldModel (n + 1)) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x)
    (hm : 6 ≤ n + 1 ∨ n + 1 = 5 ∧ (manifoldModel (n + 1)).boundary M ⊆ U) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t w, dist (h.slice t w) w < ε w.1 := by
  classical
  have m5 : 5 ≤ n + 1 := by omega
  by_cases hb : (manifoldModel (n + 1)).boundary M ∩ (C ∪ D) ⊆ U
  · exact isotopy_of_boundary_subset m5 Γ hΓ0 hC hU hCU hb hΓU hD hV hDV ε hε
  have m6 : 6 ≤ n + 1 := by
    rcases hm with hm | ⟨-, hm⟩
    · exact hm
    · exact (hb fun x hx => hm hx.1).elim
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, el, e0, eε, epos⟩ := Collaring.exists_lipschitz_minorant ε fun x => (hε x).le
  replace epos : ∀ x, 0 < e x := fun x => epos x (hε x)
  have el2 : LipschitzWith 1 fun x => e x / 2 := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have l := el.dist_le_mul x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at l ⊢
    have a : e x / 2 - e y / 2 = (e x - e y) / 2 := by ring
    rw [a, abs_div, abs_two]
    have := abs_nonneg (e x - e y)
    linarith
  obtain ⟨H1, H10, ⟨Z1, Z1o, subZ1, fixZ1⟩, H1bd, H1resp, H1surj, H1small, A1, A1o, subA1, eA1⟩ :=
    isotopy_near_boundary (k := k) (by omega) Γ hΓ0 hC hU hCU hΓU hD hV hDV
      (fun x => e x / 2) el2 fun x => half_pos (epos x)
  have H1Z : ∀ t, ∀ z ∈ Z1, H1.slice t z = z := by
    intro t z hz
    rw [fixZ1 t hz, H10]
    rfl
  set f := H1.slice 1 with hf
  set Θ := Γ.total.comap f f.isOpenEmbedding with hΘ
  have l1 : ∀ x : M, (f (x, 1)).2 = 1 := fun x => (H1resp 1 ⟨mem_univ _, mem_singleton _⟩).2
  have l1' : ∀ x : M, (f.symm (x, 1)).2 = 1 := by
    intro x
    obtain ⟨w, hw, ew⟩ := H1surj 1 (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    rw [← ew, hf, (H1.slice 1).symm_apply_apply]
    exact hw.2
  let κ : M ≃ₜ M :=
    { toFun := fun x => (f (x, 1)).1
      invFun := fun x => (f.symm (x, 1)).1
      left_inv := fun x => by
        have a : ((f (x, 1)).1, (1 : unitInterval)) = f (x, 1) := Prod.ext rfl (l1 x).symm
        change (f.symm ((f (x, 1)).1, 1)).1 = x
        rw [a, f.symm_apply_apply]
      right_inv := fun x => by
        have a : ((f.symm (x, 1)).1, (1 : unitInterval)) = f.symm (x, 1) :=
          Prod.ext rfl (l1' x).symm
        change (f ((f.symm (x, 1)).1, 1)).1 = x
        rw [a, f.apply_symm_apply]
      continuous_toFun := continuous_fst.comp (f.continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp (f.symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have fκ : ∀ x, f (x, 1) = (κ x, 1) := fun x => Prod.ext rfl (l1 x)
  have z0 : ∀ x : M, (x, (0 : unitInterval)) ∈ Z1 := fun x =>
    subZ1 (Or.inl (Or.inr ⟨mem_univ _, mem_singleton _⟩))
  have f0 : ∀ z, (f z).2 = 0 ↔ z.2 = 0 := by
    intro z
    constructor
    · intro h
      have a : f z = ((f z).1, 0) := Prod.ext rfl h
      have b : f ((f z).1, 0) = f z := (H1Z 1 _ (z0 _)).trans a.symm
      exact (congrArg Prod.snd (f.injective b)).symm
    · intro h
      have a : z = (z.1, 0) := Prod.ext rfl h
      have b : f z = z := by
        conv_lhs => rw [a]
        exact (H1Z 1 _ (z0 _)).trans a.symm
      rw [b]
      exact h
  have f1 : ∀ z, (f z).2 = 1 ↔ z.2 = 1 := by
    intro z
    constructor
    · intro h
      have a : f z = ((f z).1, 1) := Prod.ext rfl h
      have b := l1' (f z).1
      rw [← a, f.symm_apply_apply] at b
      exact b
    · intro h
      have a : z = (z.1, 1) := Prod.ext rfl h
      rw [a]
      exact l1 _
  have bσ : σ.boundary = (manifoldModel (k + 1 + 1)).boundary M := DiffStructure.boundary_eq σ
  have corners : Θ.HasProductCorners σ.boundary interval.boundary := by
    refine hasProductCorners_of_charts fun z => ?_
    obtain ⟨c, hc, hz⟩ := Γ.total.cover (f z)
    have : Nonempty (M × unitInterval) := ⟨z⟩
    set g := f.isOpenEmbedding.toOpenPartialHomeomorph f with hg
    refine ⟨g.trans c, Γ.total.mem_atlas_comap f.isOpenEmbedding hc, ⟨by simp [hg], hz⟩, ?_⟩
    have a : CornerAt (g.trans c) z ↔ CornerAt c (f z) := Iff.rfl
    refine a.trans ((Γ.corners c hc (f z) hz).trans ?_)
    rw [bσ, interval_boundary]
    refine and_congr (H1bd 1 z) ?_
    exact or_congr (f0 z) (f1 z)
  obtain ⟨P0, P0s, eP0⟩ := hΓ0
  set Q0 : Opens (M × unitInterval) := ⟨Z1, Z1o⟩ ⊓ P0 with hQ0
  have eQ0 : Θ.restrict Q0 = (σ.prod interval).restrict Q0 := by
    rw [hΘ, restrict_comap_of_eqOn Γ.total f Q0 fun y hy => H1Z 1 y hy.1]
    exact restrict_eq_of_le eP0 inf_le_right
  have Q00 : ∀ x : M, (x, (0 : unitInterval)) ∈ Q0 := fun x =>
    ⟨z0 x, P0s ⟨mem_univ _, mem_singleton _⟩⟩
  let Γ1 : σ.Concordance (σ₁.comap κ κ.isOpenEmbedding) :=
    { total := Θ
      corners := corners
      slice_zero := (isSliceOf_prod σ interval 0).of_restrict_eq eQ0.symm Q00
      slice_one := Γ.slice_one.comap (f := κ) κ.isOpenEmbedding f.isOpenEmbedding fκ }
  obtain ⟨H2, H20, ⟨W, Ws, g1o, g1e⟩, ⟨Z2, Z2o, subZ2, fixZ2⟩, H2resp, H2surj, H2small⟩ :=
    isotopy_of_boundary_subset (n := k + 1) m5 Γ1
      ⟨Q0, fun z hz => by
        have a : z.2 = 0 := hz.2
        have b : z = (z.1, 0) := Prod.ext rfl a
        rw [b]
        exact Q00 _, eQ0⟩
      (C := C) (U := A1) (D := D) (V := V) hC A1o (fun x hx => subA1 (Or.inr hx))
      (fun x hx => subA1 (Or.inl hx)) eA1 hD hV hDV
      ⟨fun x => e x / 4, el.continuous.div_const 4⟩ fun x => div_pos (epos x) (by norm_num)
  have H2Z : ∀ t, ∀ z ∈ Z2, H2.slice t z = z := by
    intro t z hz
    rw [fixZ2 t hz, H20]
    rfl
  set H : Isotopy (M × unitInterval) (M × unitInterval) :=
    ⟨H2.toHomeomorph.trans H1.toHomeomorph, fun z => by
      rw [Homeomorph.trans_apply, H1.fst_apply, H2.fst_apply]⟩ with hH
  have hap : ∀ t z, H.slice t z = H1.slice t (H2.slice t z) := by
    intro t z
    have q : H2.toHomeomorph (t, z) = (t, H2.slice t z) := Prod.ext (H2.fst_apply _) rfl
    change (H1.toHomeomorph (H2.toHomeomorph (t, z))).2 = _
    rw [q]
    rfl
  refine ⟨H, Homeomorph.ext fun z => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hap, H20, H10]
    rfl
  · have h1o : IsOpenEmbedding (H.slice 1 ∘ (Subtype.val : W → M × unitInterval)) :=
      (H.slice 1).isOpenEmbedding.comp W.isOpen.isOpenEmbedding_subtypeVal
    refine ⟨W, Ws, h1o, ?_⟩
    have a : (H.slice 1 ∘ (Subtype.val : W → M × unitInterval))
        = f ∘ (H2.slice 1 ∘ Subtype.val) := funext fun z => hap 1 z.1
    rw [← g1e]
    change _ = Θ.comap (H2.slice 1 ∘ Subtype.val) g1o
    rw [hΘ, comap_comp]
    simp only [a]
  · refine ⟨Z1 ∩ Z2, Z1o.inter Z2o, fun z hz => ⟨subZ1 hz, subZ2 hz⟩, fun t z hz => ?_⟩
    have fix : ∀ s, H.slice s z = z := fun s => by
      rw [hap, H2Z s z hz.2, H1Z s z hz.1]
    rw [fix t, fix 0]
  · intro t z hz
    rw [hap]
    exact H1resp t (H2resp t hz)
  · intro t z hz
    obtain ⟨w, hw, ew⟩ := H1surj t hz
    obtain ⟨v, hv, ev⟩ := H2surj t hw
    exact ⟨v, hv, by rw [hap, ev, ew]⟩
  · intro t w
    have a : dist (H1.slice t (H2.slice t w)) (H2.slice t w) ≤ e (H2.slice t w).1 / 2 / 2 :=
      H1small t _
    have b : dist (H2.slice t w) w < e w.1 / 4 := H2small t w
    have d : dist (H2.slice t w).1 w.1 ≤ dist (H2.slice t w) w := le_max_left _ _
    have l := el.dist_le_mul (H2.slice t w).1 w.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at l
    have l' := (abs_le.1 l).2
    have tri := dist_triangle (H1.slice t (H2.slice t w)) (H2.slice t w) w
    rw [hap]
    linarith [epos w.1, eε w.1]

theorem isotopy_of_metric {σ σ₁ : DiffStructure (manifoldModel (n + 1)) M}
    (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x)
    (hm : 6 ≤ n + 1 ∨ n + 1 = 5 ∧ (manifoldModel (n + 1)).boundary M ⊆ U) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t w, dist (h.slice t w) w < ε w.1 := by
  classical
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n + 1)) M
  obtain ⟨Q, P, q, mem, uniq, sc⟩ := exists_sigmaCompact_partition M
  have v : ∀ a, IsOpenEmbedding (Subtype.val : P a → M) := fun a =>
    (P a).isOpen.isOpenEmbedding_subtypeVal
  set j : ∀ a, P a × unitInterval → M × unitInterval := fun a => Prod.map Subtype.val id with hj
  have jo : ∀ a, IsOpenEmbedding (j a) := fun a => (v a).prodMap IsOpenEmbedding.id
  have piece : ∀ a, ∃ h : Isotopy (P a × unitInterval) (P a × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      ((σ.restrict (P a)).prod interval).IsImbeddingNear (Γ.total.comap (j a) (jo a))
        (h.slice 1) ((Subtype.val ⁻¹' C ∪ Subtype.val ⁻¹' D) ×ˢ univ) ∧
      h.IsRel ((Subtype.val ⁻¹' V)ᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ (Subtype.val ⁻¹' C) ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t w, dist (h.slice t w) w < ε w.1.1 := by
    intro a
    have : SigmaCompactSpace (P a) := isSigmaCompact_iff_sigmaCompactSpace.1 (sc a)
    have corners : (Γ.total.comap (j a) (jo a)).HasProductCorners (σ.restrict (P a)).boundary
        interval.boundary := by
      have h := HasProductCorners.comap (k := n) Γ.corners (f := Subtype.val) (jo a) fun _ => rfl
      rw [DiffStructure.restrict, boundary_comap]
      exact h
    let Γa : (σ.restrict (P a)).Concordance (σ₁.restrict (P a)) :=
      { total := Γ.total.comap (j a) (jo a)
        corners := corners
        slice_zero := Γ.slice_zero.comap (v a) (jo a) fun _ => rfl
        slice_one := Γ.slice_one.comap (v a) (jo a) fun _ => rfl }
    obtain ⟨P0, P0s, eP0⟩ := hΓ0
    set P0a : Opens (P a × unitInterval) :=
      ⟨j a ⁻¹' P0, P0.isOpen.preimage (jo a).continuous⟩ with hP0a
    exact isotopy_of_sigmaCompact (M := P a) Γa
      ⟨P0a, fun z hz => P0s (show j a z ∈ univ ×ˢ {0} from ⟨mem_univ _, hz.2⟩),
        restrict_piece eP0 (P a) P0a fun _ h => h⟩
      (C := Subtype.val ⁻¹' C) (U := Subtype.val ⁻¹' U) (D := Subtype.val ⁻¹' D)
      (V := Subtype.val ⁻¹' V) (hC.preimage continuous_subtype_val)
      (hU.preimage continuous_subtype_val) (preimage_mono hCU)
      (restrict_piece hΓU (P a) ⟨(Subtype.val ⁻¹' U : Set (P a)) ×ˢ univ,
        (hU.preimage continuous_subtype_val).prod isOpen_univ⟩ fun _ h => h)
      (hD.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
      (fun x hx => hDV hx) ⟨fun x => ε x.1, ε.continuous.comp continuous_subtype_val⟩
      (fun x => hε _) (hm.imp id fun h => ⟨h.1, fun x hx => h.2 hx⟩)
  choose h h0 himb hrel hresp hsurj hsmall using piece
  have inP : ∀ z : M × unitInterval, ∃ w : P (q z.1) × unitInterval, j (q z.1) w = z := fun z =>
    ⟨(⟨z.1, mem z.1⟩, z.2), rfl⟩
  have glue : ∀ k : ∀ a, unitInterval → P a × unitInterval ≃ₜ P a × unitInterval,
      (∀ a, Continuous fun p : unitInterval × (P a × unitInterval) => k a p.1 p.2) →
      ∃ K : unitInterval → M × unitInterval → M × unitInterval,
        (∀ t a w, K t (j a w) = j a (k a t w)) ∧
        Continuous fun p : unitInterval × (M × unitInterval) => K p.1 p.2 := by
    intro k kc
    set K : unitInterval → M × unitInterval → M × unitInterval :=
      fun t z => j (q z.1) (k (q z.1) t (⟨z.1, mem z.1⟩, z.2)) with hK
    have Kin : ∀ t a w, K t (j a w) = j a (k a t w) := by
      intro t a w
      have key : ∀ (b : Q) (hb : (w.1 : M) ∈ P b), b = a →
          j b (k b t (⟨w.1, hb⟩, w.2)) = j a (k a t w) := by
        rintro b hb rfl
        rfl
      exact key _ (mem _) (uniq a _ w.1.2)
    refine ⟨K, Kin, continuous_iff_continuousAt.2 fun p => ?_⟩
    obtain ⟨a, w, hw⟩ : ∃ a w, j a w = p.2 := ⟨_, inP p.2⟩
    have em : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) (j a)) :=
      IsOpenEmbedding.id.prodMap (jo a)
    have e : ((fun p : unitInterval × (M × unitInterval) => K p.1 p.2) ∘ Prod.map id (j a))
        = fun r => j a (k a r.1 r.2) := funext fun r => Kin _ _ _
    have c : ContinuousAt (fun p : unitInterval × (M × unitInterval) => K p.1 p.2)
        (Prod.map id (j a) (p.1, w)) := by
      rw [← em.continuousAt_iff, e]
      exact ((jo a).continuous.comp (kc a)).continuousAt
    have p' : Prod.map id (j a) (p.1, w) = p := Prod.ext rfl hw
    rwa [p'] at c
  have c1 : ∀ a, Continuous fun p : unitInterval × (P a × unitInterval) => (h a).slice p.1 p.2 :=
    fun a => continuous_snd.comp (h a).toHomeomorph.continuous
  have c2 : ∀ a, Continuous fun p : unitInterval × (P a × unitInterval) =>
      ((h a).slice p.1).symm p.2 := fun a => continuous_snd.comp (h a).toHomeomorph.symm.continuous
  obtain ⟨K, Kin, Kc⟩ := glue (fun a t => (h a).slice t) c1
  obtain ⟨Ki, Kiin, Kic⟩ := glue (fun a t => ((h a).slice t).symm) c2
  have cov : ∀ z : M × unitInterval, ∃ a w, j a w = z := fun z => ⟨_, inP z⟩
  have left : ∀ t z, Ki t (K t z) = z := by
    intro t z
    obtain ⟨a, w, rfl⟩ := cov z
    rw [Kin, Kiin, ((h a).slice t).symm_apply_apply]
  have right : ∀ t z, K t (Ki t z) = z := by
    intro t z
    obtain ⟨a, w, rfl⟩ := cov z
    rw [Kiin, Kin, ((h a).slice t).apply_symm_apply]
  set H : Isotopy (M × unitInterval) (M × unitInterval) :=
    Collaring.isotopyOfInverse K Ki left right Kc Kic with hH
  have hap : ∀ t a w, H.slice t (j a w) = j a ((h a).slice t w) := fun t a w => Kin t a w
  refine ⟨H, Homeomorph.ext fun z => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, w, rfl⟩ := cov z
    rw [hap, h0]
    rfl
  · choose W Ws g1o g1e using himb
    set Wt : Opens (M × unitInterval) := ⟨⋃ a, j a '' (W a),
      isOpen_iUnion fun a => (jo a).isOpenMap _ (W a).isOpen⟩ with hWt
    have h1o : IsOpenEmbedding (H.slice 1 ∘ (Subtype.val : Wt → M × unitInterval)) :=
      (H.slice 1).isOpenEmbedding.comp Wt.isOpen.isOpenEmbedding_subtypeVal
    refine ⟨Wt, fun z hz => ?_, h1o, ?_⟩
    · obtain ⟨a, w, rfl⟩ := cov z
      exact mem_iUnion.2 ⟨a, w, Ws a ⟨hz.1, mem_univ _⟩, rfl⟩
    refine (comap_comp Γ.total Wt.isOpen.isOpenEmbedding_subtypeVal
      (H.slice 1).isOpenEmbedding).symm.trans ?_
    change (Γ.total.comap (H.slice 1) (H.slice 1).isOpenEmbedding).restrict Wt
      = (σ.prod interval).restrict Wt
    refine restrict_eq_of_forall fun y hy => ?_
    obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    refine ⟨⟨j a '' (W a), (jo a).isOpenMap _ (W a).isOpen⟩, hy, ?_⟩
    have wo : IsOpenEmbedding (j a ∘ (Subtype.val : W a → P a × unitInterval)) :=
      (jo a).comp (W a).isOpen.isOpenEmbedding_subtypeVal
    have e1 : (H.slice 1 ∘ (j a ∘ (Subtype.val : W a → P a × unitInterval)))
        = j a ∘ ((h a).slice 1 ∘ Subtype.val) := funext fun w => hap 1 a w.1
    have p : (σ.restrict (P a)).prod interval = (σ.prod interval).comap (j a) (jo a) := by
      rw [comap_prod σ interval (v a) IsOpenEmbedding.id, DiffStructure.comap_id]
      rfl
    have key : (Γ.total.comap (H.slice 1) (H.slice 1).isOpenEmbedding).comap _ wo
        = (σ.prod interval).comap _ wo := by
      have r : (σ.prod interval).comap _ wo = ((σ.restrict (P a)).prod interval).restrict (W a) := by
        rw [p, DiffStructure.restrict, comap_comp]
      rw [r, ← g1e a]
      change _ = (Γ.total.comap (j a) (jo a)).comap ((h a).slice 1 ∘ Subtype.val) (g1o a)
      rw [comap_comp, comap_comp]
      simp only [e1]
    refine restrict_eq_of_comap_eq wo key fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨⟨w, hw⟩, rfl⟩
  · choose Z Zo subZ fixZ using hrel
    refine ⟨⋃ a, j a '' Z a, isOpen_iUnion fun a => (jo a).isOpenMap _ (Zo a), fun z hz => ?_,
      fun t z hz => ?_⟩
    · obtain ⟨a, w, rfl⟩ := cov z
      refine mem_iUnion.2 ⟨a, w, subZ a ?_, rfl⟩
      rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl ⟨hz.1, mem_univ _⟩)
      · exact Or.inl (Or.inr ⟨mem_univ _, hz.2⟩)
      · exact Or.inr ⟨hz.1, mem_univ _⟩
    · obtain ⟨a, w, hw, rfl⟩ := mem_iUnion.1 hz
      rw [hap, hap, fixZ a t hw]
  · intro t z hz
    obtain ⟨a, w, rfl⟩ := cov z
    rw [hap]
    exact ⟨mem_univ _, (hresp a t ⟨mem_univ _, hz.2⟩).2⟩
  · intro t z hz
    obtain ⟨a, w, rfl⟩ := cov z
    obtain ⟨u, hu, eu⟩ := hsurj a t (show w ∈ univ ×ˢ {1} from ⟨mem_univ _, hz.2⟩)
    exact ⟨j a u, ⟨mem_univ _, hu.2⟩, by rw [hap, eu]⟩
  · intro t z
    obtain ⟨a, w, rfl⟩ := cov z
    rw [hap]
    exact hsmall a t w

end Novikov.Concordance

namespace Novikov

open DiffStructure

theorem concordance_implies_isotopy_of_product_bottom {m : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] {σ σ' : DiffStructure (manifoldModel m) M}
    (Γ : σ.Concordance σ')
    (hΓ : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M × unitInterval, ℝ≥0∞)) (hε : ∀ x, 0 < ε x)
    (hm : 6 ≤ m ∨ m = 5 ∧ (manifoldModel m).boundary M ⊆ U) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t x, edist (h.slice t x) x < ε x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set f : M → unitInterval → ℝ := fun x t => (min 1 (ε (x, t))).toReal with hf
  have fc : Continuous (uncurry f) := by
    refine ENNReal.continuousOn_toReal.comp_continuous (continuous_const.min ε.continuous)
      fun x => ?_
    exact ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have fpos : ∀ x t, 0 < f x t := fun x t =>
    ENNReal.toReal_pos (lt_min one_pos (hε _)).ne'
      ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  set e : M → ℝ := fun x => sInf (f x '' univ) with he
  have ec : Continuous e := isCompact_univ.continuous_sInf fc
  have row : ∀ x, Continuous (f x) := fun x =>
    fc.comp (continuous_const.prodMk continuous_id)
  have epos : ∀ x, 0 < e x := fun x => by
    obtain ⟨t, -, ht⟩ := (isCompact_univ.image (row x)).sInf_mem (univ_nonempty.image _)
    change 0 < sInf _
    rw [← ht]
    exact fpos x t
  have ele : ∀ x t, e x ≤ f x t := fun x t =>
    csInf_le (isCompact_univ.image (row x)).bddBelow (mem_image_of_mem _ (mem_univ _))
  obtain ⟨h, h0, himb, hrel, hresp, hsurj, hsmall⟩ :=
    Concordance.isotopy_of_metric Γ hΓ hC hU hCU hΓU hD hV hDV ⟨e, ec⟩ epos hm
  refine ⟨h, h0, himb, hrel, hresp, hsurj, fun t x => ?_⟩
  have a : dist (h.slice t x) x < f x.1 x.2 := (hsmall t x).trans_le (ele _ _)
  rw [edist_dist]
  refine ((ENNReal.ofReal_lt_ofReal_iff (fpos _ _)).2 a).trans_le ?_
  change ENNReal.ofReal (min 1 (ε (x.1, x.2))).toReal ≤ ε x
  rw [ENNReal.ofReal_toReal ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne]
  exact min_le_right _ _

end Novikov
