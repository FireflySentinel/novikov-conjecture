module

public import Novikov.SmoothStructure.Concordance.Condition
public import Novikov.SmoothStructure.Concordance.CornerFace

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov.Concordance

open DiffStructure

theorem continuous_extend_open {X Y T : Type*} [MetricSpace X] [MetricSpace Y]
    [TopologicalSpace T] (N : Opens X) (k : T → N × Y → N × Y)
    (kc : Continuous fun p : T × (N × Y) => k p.1 p.2) (ρ : X → ℝ) (ρc : Continuous ρ)
    (ρ0 : ∀ x ∉ N, ρ x = 0)
    (near : ∀ t w, dist (Prod.map Subtype.val id (k t w) : X × Y) (Prod.map Subtype.val id w)
      ≤ ρ w.1.1)
    (K : T → X × Y → X × Y)
    (Kin : ∀ t (w : N × Y), K t (Prod.map Subtype.val id w) = Prod.map Subtype.val id (k t w))
    (Kout : ∀ t (z : X × Y), z.1 ∉ N → K t z = z) :
    Continuous fun p : T × (X × Y) => K p.1 p.2 := by
  have j : IsOpenEmbedding (Prod.map (Subtype.val : N → X) (id : Y → Y)) :=
    N.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have bound : ∀ q : T × (X × Y), dist (K q.1 q.2) q.2 ≤ ρ q.2.1 := by
    rintro ⟨t, x, y⟩
    by_cases hx : x ∈ N
    · have e : (x, y) = Prod.map Subtype.val id ((⟨x, hx⟩ : N), y) := rfl
      rw [e, Kin]
      exact near t _
    · rw [Kout t (x, y) hx, dist_self, ρ0 x hx]
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2.1 ∈ N
  · have e : IsOpenEmbedding (Prod.map (id : T → T)
        (Prod.map (Subtype.val : N → X) (id : Y → Y))) := IsOpenEmbedding.id.prodMap j
    have p' : p = Prod.map id (Prod.map Subtype.val id) (p.1, ((⟨p.2.1, hp⟩ : N), p.2.2)) := rfl
    rw [p', ← e.continuousAt_iff]
    have q : ((fun p : T × (X × Y) => K p.1 p.2) ∘ Prod.map id (Prod.map Subtype.val id))
        = fun p => Prod.map Subtype.val id (k p.1 p.2) := funext fun p => Kin p.1 p.2
    rw [q]
    exact (j.continuous.comp kc).continuousAt
  · have val : K p.1 p.2 = p.2 := Kout p.1 p.2 hp
    change Tendsto (fun q : T × (X × Y) => K q.1 q.2) (𝓝 p) (𝓝 (K p.1 p.2))
    rw [val, tendsto_iff_dist_tendsto_zero]
    have lim : Tendsto (fun q : T × (X × Y) => ρ q.2.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
      have c : Continuous fun q : T × (X × Y) => ρ q.2.1 + dist q.2 p.2 :=
        (ρc.comp (continuous_fst.comp continuous_snd)).add (continuous_snd.dist continuous_const)
      have := c.tendsto p
      rwa [ρ0 _ hp, dist_self, add_zero] at this
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun q => (dist_triangle _ q.2 _).trans (add_le_add (bound q) le_rfl)) lim

theorem exists_extend_isotopy {X Y : Type*} [MetricSpace X] [MetricSpace Y] (N : Opens X)
    (g : Isotopy (N × Y) (N × Y)) (ρ : X → ℝ) (ρl : LipschitzWith 1 ρ)
    (ρ0 : ∀ x ∉ N, ρ x = 0) (ρn : ∀ x, 0 ≤ ρ x)
    (near : ∀ t w, dist (g.slice t w) w ≤ ρ w.1.1 / 2) :
    ∃ G : Isotopy (X × Y) (X × Y),
      (∀ t (w : N × Y), G.slice t (Prod.map Subtype.val id w)
        = Prod.map Subtype.val id (g.slice t w)) ∧
      ∀ t (z : X × Y), z.1 ∉ N → G.slice t z = z := by
  classical
  let ext (k : N × Y ≃ₜ N × Y) (z : X × Y) : X × Y :=
    if h : z.1 ∈ N then Prod.map Subtype.val id (k (⟨z.1, h⟩, z.2)) else z
  have ein : ∀ k (w : N × Y), ext k (Prod.map Subtype.val id w) = Prod.map Subtype.val id (k w) :=
    fun k w => dite_eq_left w.1.2
  have eout : ∀ k (z : X × Y), z.1 ∉ N → ext k z = z := fun k z h => dite_eq_right h
  have inv : ∀ k k' : N × Y ≃ₜ N × Y, (∀ w, k' (k w) = w) → ∀ z, ext k' (ext k z) = z := by
    intro k k' e z
    by_cases h : z.1 ∈ N
    · have q : z = Prod.map Subtype.val id ((⟨z.1, h⟩ : N), z.2) := rfl
      rw [q, ein, ein, e]
    · rw [eout k z h, eout k' z h]
  have c1 : Continuous fun p : unitInterval × (N × Y) => g.slice p.1 p.2 :=
    continuous_snd.comp g.toHomeomorph.continuous
  have c2 : Continuous fun p : unitInterval × (N × Y) => (g.slice p.1).symm p.2 :=
    continuous_snd.comp g.toHomeomorph.symm.continuous
  have n2 : ∀ t w, dist ((g.slice t).symm w) w ≤ ρ w.1.1 := by
    intro t w
    have k := near t ((g.slice t).symm w)
    rw [(g.slice t).apply_symm_apply] at k
    have l := ρl.dist_le_mul ((g.slice t).symm w).1.1 w.1.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at l
    have d : dist ((g.slice t).symm w).1.1 w.1.1 ≤ dist w ((g.slice t).symm w) := by
      rw [dist_comm w]
      exact le_max_left _ _
    have a := (abs_le.1 l).2
    rw [dist_comm]
    linarith
  have Kc : Continuous fun p : unitInterval × (X × Y) => ext (g.slice p.1) p.2 :=
    continuous_extend_open N (fun t => g.slice t) c1 ρ ρl.continuous ρ0
      (fun t w => (near t w).trans (half_le_self (ρn _))) (fun t => ext (g.slice t))
      (fun t => ein _) fun t => eout _
  have Lc : Continuous fun p : unitInterval × (X × Y) => ext (g.slice p.1).symm p.2 :=
    continuous_extend_open N (fun t => (g.slice t).symm) c2 ρ ρl.continuous ρ0 n2
      (fun t => ext (g.slice t).symm) (fun t => ein _) fun t => eout _
  exact ⟨Collaring.isotopyOfInverse (fun t => ext (g.slice t)) (fun t => ext (g.slice t).symm)
    (fun t => inv _ _ (g.slice t).symm_apply_apply)
    (fun t => inv _ _ (g.slice t).apply_symm_apply) Kc Lc, fun t w => ein (g.slice t) w,
    fun t z hz => eout (g.slice t) z hz⟩

theorem restrict_comap_of_eqOn {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    (Θ : DiffStructure I X) (f : X ≃ₜ X) (O : Opens X) (h : ∀ y ∈ O, f y = y) :
    (Θ.comap f f.isOpenEmbedding).restrict O = Θ.restrict O := by
  have e : (f ∘ Subtype.val : O → X) = Subtype.val := funext fun y => h y y.2
  unfold DiffStructure.restrict
  rw [comap_comp]
  simp only [e]

theorem restrict_eq_of_le {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    {α β : DiffStructure I X} {P Q : Opens X} (h : α.restrict P = β.restrict P) (hQ : Q ≤ P) :
    α.restrict Q = β.restrict Q :=
  restrict_eq_of_forall fun _ hy => ⟨P, hQ hy, h⟩

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem restrict_piece {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {σ : DiffStructure I M}
    {Θ : DiffStructure (I.prod (𝓡∂ 1)) (M × unitInterval)} {Q : Opens (M × unitInterval)}
    (e : Θ.restrict Q = (σ.prod interval).restrict Q) (N : Opens M)
    (R : Opens (N × unitInterval))
    (hR : ∀ z ∈ R, (Prod.map Subtype.val id z : M × unitInterval) ∈ Q) :
    (Θ.comap (Prod.map Subtype.val id)
        (N.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)).restrict R
      = ((σ.restrict N).prod interval).restrict R := by
  have v : IsOpenEmbedding (Subtype.val : N → M) := N.isOpen.isOpenEmbedding_subtypeVal
  have p : (σ.restrict N).prod interval
      = (σ.prod interval).comap (Prod.map Subtype.val id) (v.prodMap IsOpenEmbedding.id) := by
    rw [comap_prod σ interval v IsOpenEmbedding.id, DiffStructure.comap_id]
    rfl
  rw [p]
  unfold DiffStructure.restrict
  rw [comap_comp, comap_comp]
  exact comap_eq_of_eq_restrict e _ fun z => hR z z.2

theorem isotopy_of_boundaryless_sigmaCompact [SigmaCompactSpace M] (hm : 5 ≤ n + 1)
    (hb : (manifoldModel (n + 1)).boundary M = ∅)
    {σ σ₁ : DiffStructure (manifoldModel (n + 1)) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t w, dist (h.slice t w) w < ε w.1 := by
  classical
  obtain ⟨e, el, e0, eε, epos⟩ := Collaring.exists_lipschitz_minorant ε fun x => (hε x).le
  replace epos : ∀ x, 0 < e x := fun x => epos x (hε x)
  obtain ⟨f, f0, ffix, ⟨Z, Zo, subZ, fixZ⟩, fsmall, Q1, DQ1, eQ1⟩ :=
    exists_condition_top hb Γ hC hU hCU hΓU hD hV hDV
      ⟨fun x => e x / 4, el.continuous.div_const 4⟩ fun x => div_pos (epos x) (by norm_num)
  have fZ : ∀ t z, z ∈ Z → f.slice t z = z := by
    intro t z hz
    rw [fixZ t hz, f0]
    rfl
  have f1 : ∀ t x, f.slice t (x, 1) = (x, 1) := by
    intro t x
    rw [ffix t (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from ⟨mem_univ _, mem_singleton _⟩), f0]
    rfl
  set Θ := Γ.total.comap (f.slice 1) (f.slice 1).isOpenEmbedding with hΘ
  obtain ⟨P0, P0s, eP0⟩ := hΓ0
  set Q0 : Opens (M × unitInterval) := ⟨Z, Zo⟩ ⊓ P0 with hQ0
  have eQ0 : Θ.restrict Q0 = (σ.prod interval).restrict Q0 := by
    rw [hΘ, restrict_comap_of_eqOn Γ.total (f.slice 1) Q0 fun y hy => fZ 1 y hy.1]
    exact restrict_eq_of_le eP0 inf_le_right
  have zQ0 : ∀ x : M, (x, (0 : unitInterval)) ∈ Q0 := fun x =>
    ⟨subZ (Or.inl (Or.inr ⟨mem_univ _, mem_singleton _⟩)), P0s ⟨mem_univ _, mem_singleton _⟩⟩
  obtain ⟨NC, NCo, CNC, NCZ⟩ := exists_fixed_tube (S := C) Zo fun z hz => subZ (Or.inr hz)
  set U' : Set M := NC ∩ U with hU'
  have U'o : IsOpen U' := NCo.inter hU
  have eU' : Θ.restrict ⟨U' ×ˢ univ, U'o.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U' ×ˢ univ, U'o.prod isOpen_univ⟩ := by
    rw [hΘ, restrict_comap_of_eqOn Γ.total (f.slice 1) ⟨U' ×ˢ univ, U'o.prod isOpen_univ⟩
      fun y hy => fZ 1 y (NCZ ⟨hy.1.1, mem_univ _⟩)]
    exact restrict_eq_of_le hΓU fun y hy => ⟨hy.1.2, mem_univ _⟩
  obtain ⟨A, Ao, CA, AU⟩ := normal_exists_closure_subset hC U'o (subset_inter CNC hCU)
  set P : Set M := (fun x : M => (x, (1 : unitInterval))) ⁻¹' Q1 with hP
  have Po : IsOpen P := Q1.isOpen.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨N, No, DN, NVP⟩ := normal_exists_closure_subset (hD.sdiff Ao) (hV.inter Po)
    (show D \ A ⊆ V ∩ P from fun x hx =>
      ⟨hDV ⟨hx.1, fun k => hx.2 (CA k)⟩, DQ1 ⟨hx.1, rfl⟩⟩)
  set Nop : Opens M := ⟨N, No⟩ with hNop
  have v : IsOpenEmbedding (Subtype.val : Nop → M) := Nop.isOpen.isOpenEmbedding_subtypeVal
  set j : Nop × unitInterval → M × unitInterval := Prod.map Subtype.val id with hj
  have jo : IsOpenEmbedding j := v.prodMap IsOpenEmbedding.id
  set ΘN := Θ.comap j jo with hΘN
  set Q0N : Opens (Nop × unitInterval) :=
    ⟨j ⁻¹' Q0, Q0.isOpen.preimage jo.continuous⟩ with hQ0N
  set Q1N : Opens (Nop × unitInterval) :=
    ⟨j ⁻¹' Q1, Q1.isOpen.preimage jo.continuous⟩ with hQ1N
  have eQ0N : ΘN.restrict Q0N = ((σ.restrict Nop).prod interval).restrict Q0N :=
    restrict_piece eQ0 Nop Q0N fun _ h => h
  have eQ1N : ΘN.restrict Q1N = ((σ₁.restrict Nop).prod interval).restrict Q1N :=
    restrict_piece eQ1 Nop Q1N fun _ h => h
  have z0N : ∀ x : Nop, (x, (0 : unitInterval)) ∈ Q0N := fun x => zQ0 x.1
  have z1N : ∀ x : Nop, (x, (1 : unitInterval)) ∈ Q1N := fun x => (NVP (subset_closure x.2)).2
  have bσ : σ.boundary = ∅ := (DiffStructure.boundary_eq σ).trans hb
  have bN : (σ.restrict Nop).boundary = ∅ := by
    rw [DiffStructure.restrict, boundary_comap, bσ, preimage_empty]
  have corners : ΘN.HasProductCorners (σ.restrict Nop).boundary interval.boundary := by
    have e' : ΘN = Γ.total.comap (f.slice 1 ∘ j) ((f.slice 1).isOpenEmbedding.comp jo) := by
      rw [hΘN, hΘ, comap_comp]
    rw [bN, e']
    refine hasProductCorners_of_charts fun w => ?_
    set F := f.slice 1 ∘ j with hF
    have Fo : IsOpenEmbedding F := (f.slice 1).isOpenEmbedding.comp jo
    obtain ⟨c, hc, hw⟩ := Γ.total.cover (F w)
    have : Nonempty (Nop × unitInterval) := ⟨w⟩
    set g := Fo.toOpenPartialHomeomorph F with hg
    refine ⟨g.trans c, Γ.total.mem_atlas_comap Fo hc, ⟨by simp [hg], hw⟩, ?_⟩
    have k : CornerAt (g.trans c) w ↔ CornerAt c (F w) := Iff.rfl
    have k' := Γ.corners c hc (F w) hw
    rw [bσ] at k'
    exact k.trans (k'.trans ⟨fun h => h.1.elim, fun h => h.1.elim⟩)
  let ΓN : (σ.restrict Nop).Concordance (σ₁.restrict Nop) :=
    { total := ΘN
      corners := corners
      slice_zero := (isSliceOf_prod (σ.restrict Nop) interval 0).of_restrict_eq eQ0N.symm z0N
      slice_one := (isSliceOf_prod (σ₁.restrict Nop) interval 1).of_restrict_eq eQ1N.symm z1N }
  have hbN : (manifoldModel (n + 1)).boundary Nop = ∅ :=
    eq_empty_of_forall_notMem fun y hy => by
      have k : (y : M) ∈ (manifoldModel (n + 1)).boundary M := hy
      rw [hb] at k
      exact k
  set κ : C(M, ℝ) := ⟨fun x => gauge (Q0 : Set (M × unitInterval)) (x, 0),
    continuous_gauge.comp (continuous_id.prodMk continuous_const)⟩ with hκ
  have κ0 : ∀ x, 0 < κ x := fun x => gauge_pos Q0.isOpen (zQ0 x)
  have κQ : ∀ z : M × unitInterval, (z.2 : ℝ) < κ z.1 → z ∈ Q0 := by
    intro z hz
    refine mem_of_dist_lt_gauge (x := (z.1, (0 : unitInterval))) ?_
    have d : dist (z.1, (0 : unitInterval)) z = (z.2 : ℝ) := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      change |(0 : ℝ) - z.2| = z.2
      rw [zero_sub, abs_neg, abs_of_nonneg z.2.2.1]
    rw [d]
    exact hz
  obtain ⟨ρ, ρl, ρn, ρm, ρpos⟩ := Collaring.exists_lipschitz_minorant
    ⟨fun x => min (e x / 8) (gauge N x), (el.continuous.div_const 8).min continuous_gauge⟩
    fun x => le_min (div_nonneg (e0 x) (by norm_num)) (gauge_nonneg x)
  have ρe : ∀ x, ρ x ≤ e x / 8 := fun x => (ρm x).trans (min_le_left _ _)
  have ρ0 : ∀ x ∉ Nop, ρ x = 0 := fun x hx =>
    le_antisymm (((ρm x).trans (min_le_right _ _)).trans (gauge_eq_zero hx).le) (ρn x)
  have ρN : ∀ x : Nop, 0 < ρ x.1 / 2 := fun x =>
    half_pos (ρpos _ (lt_min (div_pos (epos _) (by norm_num)) (gauge_pos No x.2)))
  set CN : Set Nop := Subtype.val ⁻¹' closure A with hCN
  set UN : Set Nop := Subtype.val ⁻¹' U' with hUN
  have UNo : IsOpen UN := U'o.preimage continuous_subtype_val
  have eUN : ΓN.total.restrict ⟨UN ×ˢ univ, UNo.prod isOpen_univ⟩
      = ((σ.restrict Nop).prod interval).restrict ⟨UN ×ˢ univ, UNo.prod isOpen_univ⟩ :=
    restrict_piece eU' Nop _ fun _ h => h
  obtain ⟨g, g0, gimb, ⟨Zg, Zgo, subZg, fixZg⟩, gresp, gsurj, gκ, gsmall⟩ :=
    concordance_isotopy_of_conditioned (M := Nop) hm hbN ΓN
      ⟨Q0N, fun z hz => by
        have h2 : z.2 = 0 := hz.2
        have e' : z = (z.1, 0) := Prod.ext rfl h2
        rw [e']
        exact z0N _, eQ0N⟩
      ⟨Q1N, fun z hz => by
        have h2 : z.2 = 1 := hz.2
        have e' : z = (z.1, 1) := Prod.ext rfl h2
        rw [e']
        exact z1N _, eQ1N⟩
      (C := CN) (U := UN) (isClosed_closure.preimage continuous_subtype_val) UNo
      (preimage_mono AU) eUN ⟨fun x => κ x.1, κ.continuous.comp continuous_subtype_val⟩
      (fun x => κ0 _) ⟨Q0N, fun z hz => κQ (j z) hz, eQ0N⟩
      ⟨fun x => ρ x.1 / 2, (ρl.continuous.comp continuous_subtype_val).div_const 2⟩ ρN
  have g0a : ∀ w, g.slice 0 w = w := fun w => by
    rw [g0]
    rfl
  obtain ⟨G, Gin, Gout⟩ := exists_extend_isotopy Nop g ρ ρl ρ0 ρn fun t w => (gsmall t w).le
  have Gfix : ∀ t (z : M × unitInterval),
      (z.1 ∈ A ∨ z.1 ∉ closure N ∨ (z.2 : ℝ) < min (κ z.1) (1 / 16) / 4) → G.slice t z = z := by
    intro t z hz
    by_cases hx : z.1 ∈ N
    swap
    · exact Gout t z hx
    have q : z = j ((⟨z.1, hx⟩ : Nop), z.2) := rfl
    have key : g.slice t ((⟨z.1, hx⟩ : Nop), z.2) = ((⟨z.1, hx⟩ : Nop), z.2) := by
      rcases hz with hz | hz | hz
      · rw [fixZg t (subZg (Or.inr ⟨subset_closure hz, mem_univ _⟩)), g0a]
      · exact (hz (subset_closure hx)).elim
      · exact gκ t _ hz
    rw [q, Gin, key]
  have Gsmall : ∀ t (z : M × unitInterval), dist (G.slice t z) z ≤ ρ z.1 / 2 := by
    intro t z
    by_cases hx : z.1 ∈ N
    · have q : z = j ((⟨z.1, hx⟩ : Nop), z.2) := rfl
      rw [q, Gin]
      exact (gsmall t _).le
    · rw [Gout t z hx, dist_self]
      exact div_nonneg (ρn _) zero_le_two
  set h : Isotopy (M × unitInterval) (M × unitInterval) :=
    ⟨G.toHomeomorph.trans f.toHomeomorph, fun z => by
      rw [Homeomorph.trans_apply, f.fst_apply, G.fst_apply]⟩ with hh
  have hap : ∀ t z, h.slice t z = f.slice t (G.slice t z) := by
    intro t z
    have q : G.toHomeomorph (t, z) = (t, G.slice t z) := Prod.ext (G.fst_apply _) rfl
    change (f.toHomeomorph (G.toHomeomorph (t, z))).2 = _
    rw [q]
    rfl
  have G0 : ∀ z, G.slice 0 z = z := by
    intro z
    by_cases hx : z.1 ∈ N
    · have q : z = j ((⟨z.1, hx⟩ : Nop), z.2) := rfl
      rw [q, Gin, g0a]
    · exact Gout 0 z hx
  have h0 : h.slice 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun z => ?_
    rw [hap, G0, f0]
  have G1at : ∀ t (x : M), (G.slice t (x, 1)).2 = 1 := by
    intro t x
    by_cases hx : x ∈ N
    · have q : ((x, 1) : M × unitInterval) = j ((⟨x, hx⟩ : Nop), 1) := rfl
      rw [q, Gin]
      exact (gresp t ⟨mem_univ _, mem_singleton _⟩).2
    · rw [Gout t (x, 1) hx]
  have h1at : ∀ t (x : M), h.slice t (x, 1) = G.slice t (x, 1) := by
    intro t x
    have q : G.slice t (x, 1) = ((G.slice t (x, 1)).1, 1) := Prod.ext rfl (G1at t x)
    rw [hap, q, f1]
  refine ⟨h, h0, ?_, ?_, ?_, ?_, ?_⟩
  · set W : Opens (M × unitInterval) :=
      ⟨(A ∪ N) ×ˢ univ, (Ao.union No).prod isOpen_univ⟩ with hW
    have h1o : IsOpenEmbedding (h.slice 1 ∘ (Subtype.val : W → M × unitInterval)) :=
      (h.slice 1).isOpenEmbedding.comp W.isOpen.isOpenEmbedding_subtypeVal
    refine ⟨W, fun z hz => ⟨?_, mem_univ _⟩, h1o, ?_⟩
    · rcases hz.1 with k | k
      · exact Or.inl (CA k)
      · by_cases a : z.1 ∈ A
        · exact Or.inl a
        · exact Or.inr (DN ⟨k, a⟩)
    have e1 : Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding
        = Θ.comap (G.slice 1) (G.slice 1).isOpenEmbedding := by
      have q : (h.slice 1 : M × unitInterval → M × unitInterval) = f.slice 1 ∘ G.slice 1 :=
        funext fun z => hap 1 z
      rw [hΘ, comap_comp]
      simp only [q]
    refine (comap_comp Γ.total W.isOpen.isOpenEmbedding_subtypeVal
      (h.slice 1).isOpenEmbedding).symm.trans ?_
    rw [e1]
    change (Θ.comap (G.slice 1) (G.slice 1).isOpenEmbedding).restrict W
      = (σ.prod interval).restrict W
    refine restrict_eq_of_forall fun y hy => ?_
    rcases hy.1 with k | k
    · set O : Opens (M × unitInterval) := ⟨A ×ˢ univ, Ao.prod isOpen_univ⟩ with hO
      refine ⟨O, ⟨k, mem_univ _⟩, ?_⟩
      rw [restrict_comap_of_eqOn Θ (G.slice 1) O fun z hz => Gfix 1 z (Or.inl hz.1)]
      exact restrict_eq_of_le eU' fun z hz => ⟨AU (subset_closure hz.1), mem_univ _⟩
    · refine ⟨⟨range j, jo.isOpen_range⟩, ⟨((⟨y.1, k⟩ : Nop), y.2), rfl⟩, ?_⟩
      obtain ⟨g1o, g1e⟩ := gimb
      have q : (G.slice 1 ∘ j) = (j ∘ g.slice 1) := funext fun w => Gin 1 w
      have p : (σ.restrict Nop).prod interval = (σ.prod interval).comap j jo := by
        rw [comap_prod σ interval v IsOpenEmbedding.id, DiffStructure.comap_id]
        rfl
      have key : (Θ.comap (G.slice 1) (G.slice 1).isOpenEmbedding).comap j jo
          = (σ.prod interval).comap j jo := by
        rw [comap_comp, ← p, ← g1e]
        change _ = (Θ.comap j jo).comap (g.slice 1) g1o
        rw [hΘ, comap_comp, comap_comp, comap_comp]
        simp only [q]
      exact restrict_eq_of_comap_eq jo key Subset.rfl
  · have s2 : Continuous fun z : M × unitInterval => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    set OG : Set (M × unitInterval) := Prod.fst ⁻¹' A ∪ Prod.fst ⁻¹' (closure N)ᶜ
      ∪ {z | (z.2 : ℝ) < min (κ z.1) (1 / 16) / 4} with hOG
    have OGo : IsOpen OG := ((Ao.preimage continuous_fst).union
      (isClosed_closure.isOpen_compl.preimage continuous_fst)).union
      (isOpen_lt s2 (((κ.continuous.comp continuous_fst).min continuous_const).div_const 4))
    have fix : ∀ t, ∀ z ∈ OG ∩ Z, h.slice t z = z := by
      intro t z hz
      have a : G.slice t z = z := Gfix t z (by
        rcases hz.1 with (k | k) | k
        exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr k)])
      rw [hap, a, fZ t z hz.2]
    refine ⟨OG ∩ Z, OGo.inter Zo, fun z hz => ⟨?_, subZ hz⟩, fun t z hz => by
      rw [fix t z hz, fix 0 z hz]⟩
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inr fun k => hz.1 (NVP k).1)
    · refine Or.inr ?_
      have z0 : z.2 = 0 := hz.2
      change (z.2 : ℝ) < min (κ z.1) (1 / 16) / 4
      rw [z0]
      exact div_pos (lt_min (κ0 _) (by norm_num)) (by norm_num)
    · exact Or.inl (Or.inl (CA hz.1))
  · intro t z hz
    have z1 : z.2 = 1 := hz.2
    have e' : z = (z.1, 1) := Prod.ext rfl z1
    rw [e', h1at]
    exact ⟨mem_univ _, G1at t _⟩
  · rintro t ⟨y, s⟩ ⟨-, hs⟩
    have s1 : s = 1 := hs
    subst s1
    by_cases hy : y ∈ N
    · obtain ⟨w, hw, ew⟩ := gsurj t (show ((⟨y, hy⟩ : Nop), (1 : unitInterval)) ∈ univ ×ˢ {1} from
        ⟨mem_univ _, mem_singleton _⟩)
      have w1 : w.2 = 1 := hw.2
      have e' : w = (w.1, 1) := Prod.ext rfl w1
      refine ⟨j w, ⟨mem_univ _, w1⟩, ?_⟩
      have q : j w = (w.1.1, 1) := Prod.ext rfl w1
      rw [q, h1at, ← q, Gin, ew]
      rfl
    · refine ⟨(y, 1), ⟨mem_univ _, mem_singleton _⟩, ?_⟩
      rw [h1at, Gout t (y, 1) hy]
  · intro t w
    have a : dist (f.slice t (G.slice t w)) (G.slice t w) ≤ e (G.slice t w).1 / 4 := fsmall t _
    have b := Gsmall t w
    have c : dist (G.slice t w).1 w.1 ≤ dist (G.slice t w) w := le_max_left _ _
    have l := el.dist_le_mul (G.slice t w).1 w.1
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at l
    have l' := (abs_le.1 l).2
    have tri := dist_triangle (f.slice t (G.slice t w)) (G.slice t w) w
    rw [hap]
    have := ρe w.1
    linarith [epos w.1, eε w.1]

theorem isotopy_of_boundary_subset [SigmaCompactSpace M] (hm : 5 ≤ n + 1)
    {σ σ₁ : DiffStructure (manifoldModel (n + 1)) M} (Γ : σ.Concordance σ₁)
    (hΓ0 : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hbU : (manifoldModel (n + 1)).boundary M ∩ (C ∪ D) ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t w, dist (h.slice t w) w < ε w.1 := by
  classical
  have bc : IsClosed ((manifoldModel (n + 1)).boundary M) := isClosed_halfSpaceBoundary
  obtain ⟨A, Ao, CA, AU⟩ := normal_exists_closure_subset (hC.union (bc.inter hD)) hU
    (union_subset hCU fun x hx => hbU ⟨hx.1, Or.inr hx.2⟩)
  obtain ⟨W', W'o, DW', W'b⟩ := normal_exists_closure_subset (hD.sdiff Ao) bc.isOpen_compl
    (show D \ A ⊆ ((manifoldModel (n + 1)).boundary M)ᶜ from fun x hx k =>
      hx.2 (CA (Or.inr ⟨k, hx.1⟩)))
  set Nop : Opens M := ⟨((manifoldModel (n + 1)).boundary M)ᶜ, bc.isOpen_compl⟩ with hNop
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n + 1)) M
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) M
  have : LocallyCompactSpace Nop := Nop.isOpen.locallyCompactSpace
  have v : IsOpenEmbedding (Subtype.val : Nop → M) := Nop.isOpen.isOpenEmbedding_subtypeVal
  set j : Nop × unitInterval → M × unitInterval := Prod.map Subtype.val id with hj
  have jo : IsOpenEmbedding j := v.prodMap IsOpenEmbedding.id
  have bσ : σ.boundary = (manifoldModel (n + 1)).boundary M := DiffStructure.boundary_eq σ
  have bN : (σ.restrict Nop).boundary = ∅ := by
    rw [DiffStructure.restrict, boundary_comap, bσ]
    exact eq_empty_of_forall_notMem fun y hy => y.2 hy
  have corners : (Γ.total.comap j jo).HasProductCorners (σ.restrict Nop).boundary
      interval.boundary := by
    have h := HasProductCorners.comap (k := n) Γ.corners (f := Subtype.val) jo fun _ => rfl
    rw [bσ] at h
    rw [bN]
    have e : (Subtype.val : Nop → M) ⁻¹' (manifoldModel (n + 1)).boundary M = ∅ :=
      eq_empty_of_forall_notMem fun y hy => y.2 hy
    rwa [e] at h
  let ΓN : (σ.restrict Nop).Concordance (σ₁.restrict Nop) :=
    { total := Γ.total.comap j jo
      corners := corners
      slice_zero := Γ.slice_zero.comap v jo fun _ => rfl
      slice_one := Γ.slice_one.comap v jo fun _ => rfl }
  have hbN : (manifoldModel (n + 1)).boundary Nop = ∅ :=
    eq_empty_of_forall_notMem fun y hy => y.2 hy
  obtain ⟨ρ, ρl, ρn, ρm, ρpos⟩ := Collaring.exists_lipschitz_minorant
    ⟨fun x => min (ε x) (gauge (Nop : Set M) x), ε.continuous.min continuous_gauge⟩
    fun x => le_min (hε x).le (gauge_nonneg x)
  have ρε : ∀ x, ρ x ≤ ε x := fun x => (ρm x).trans (min_le_left _ _)
  have ρ0 : ∀ x ∉ Nop, ρ x = 0 := fun x hx =>
    le_antisymm (((ρm x).trans (min_le_right _ _)).trans (gauge_eq_zero hx).le) (ρn x)
  have ρN : ∀ x : Nop, 0 < ρ x.1 / 2 := fun x =>
    half_pos (ρpos _ (lt_min (hε _) (gauge_pos Nop.isOpen x.2)))
  obtain ⟨P0, P0s, eP0⟩ := hΓ0
  set P0N : Opens (Nop × unitInterval) :=
    ⟨j ⁻¹' P0, P0.isOpen.preimage jo.continuous⟩ with hP0N
  set CN : Set Nop := Subtype.val ⁻¹' closure A with hCN
  set UN : Set Nop := Subtype.val ⁻¹' U with hUN
  have UNo : IsOpen UN := hU.preimage continuous_subtype_val
  obtain ⟨g, g0, ⟨Wg, Wgs, g1o, g1e⟩, ⟨Zg, Zgo, subZg, fixZg⟩, gresp, gsurj, gsmall⟩ :=
    isotopy_of_boundaryless_sigmaCompact (M := Nop) hm hbN ΓN
      ⟨P0N, fun z hz => P0s (show j z ∈ univ ×ˢ {0} from ⟨mem_univ _, hz.2⟩),
        restrict_piece eP0 Nop P0N fun _ h => h⟩
      (C := CN) (U := UN) (D := Subtype.val ⁻¹' D) (V := Subtype.val ⁻¹' (V ∩ W'))
      (isClosed_closure.preimage continuous_subtype_val) UNo (preimage_mono AU)
      (restrict_piece hΓU Nop ⟨UN ×ˢ univ, UNo.prod isOpen_univ⟩ fun _ h => h)
      (hD.preimage continuous_subtype_val) ((hV.inter W'o).preimage continuous_subtype_val)
      (fun x hx => ⟨hDV ⟨hx.1, fun k => hx.2 (subset_closure (CA (Or.inl k)))⟩,
        DW' ⟨hx.1, fun k => hx.2 (subset_closure k)⟩⟩)
      ⟨fun x => ρ x.1 / 2, (ρl.continuous.comp continuous_subtype_val).div_const 2⟩ ρN
  have g0a : ∀ w, g.slice 0 w = w := fun w => by
    rw [g0]
    rfl
  obtain ⟨G, Gin, Gout⟩ := exists_extend_isotopy Nop g ρ ρl ρ0 ρn fun t w => (gsmall t w).le
  have gZ : ∀ t, ∀ w ∈ Zg, g.slice t w = w := fun t w hw => by rw [fixZg t hw, g0a]
  have GA : ∀ t (z : M × unitInterval), z.1 ∈ A → G.slice t z = z := by
    intro t z hz
    by_cases hx : z.1 ∈ Nop
    swap
    · exact Gout t z hx
    have q : z = j ((⟨z.1, hx⟩ : Nop), z.2) := rfl
    rw [q, Gin, gZ t _ (subZg (Or.inr ⟨subset_closure hz, mem_univ _⟩))]
  have GZ : ∀ t, ∀ z ∈ j '' Zg, G.slice t z = z := by
    rintro t _ ⟨w, hw, rfl⟩
    rw [Gin, gZ t w hw]
  have G0 : ∀ z, G.slice 0 z = z := by
    intro z
    by_cases hx : z.1 ∈ Nop
    · have q : z = j ((⟨z.1, hx⟩ : Nop), z.2) := rfl
      rw [q, Gin, g0a]
    · exact Gout 0 z hx
  have inW : ∀ x : M, x ∈ D → x ∉ A → x ∈ Nop := fun x hx k =>
    W'b (subset_closure (DW' ⟨hx, k⟩))
  refine ⟨G, Homeomorph.ext fun z => by rw [G0]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · set W : Opens (M × unitInterval) :=
      ⟨A ×ˢ univ ∪ j '' Wg, (Ao.prod isOpen_univ).union (jo.isOpenMap _ Wg.isOpen)⟩ with hW
    refine ⟨W, fun z hz => ?_,
      (G.slice 1).isOpenEmbedding.comp W.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
    · by_cases a : z.1 ∈ A
      · exact Or.inl ⟨a, mem_univ _⟩
      · have zD : z.1 ∈ D := hz.1.resolve_left fun k => a (CA (Or.inl k))
        exact Or.inr ⟨((⟨z.1, inW _ zD a⟩ : Nop), z.2), Wgs ⟨Or.inr zD, mem_univ _⟩, rfl⟩
    refine (comap_comp Γ.total W.isOpen.isOpenEmbedding_subtypeVal
      (G.slice 1).isOpenEmbedding).symm.trans ?_
    change (Γ.total.comap (G.slice 1) (G.slice 1).isOpenEmbedding).restrict W
      = (σ.prod interval).restrict W
    refine restrict_eq_of_forall fun y hy => ?_
    rcases hy with k | k
    · set O : Opens (M × unitInterval) := ⟨A ×ˢ univ, Ao.prod isOpen_univ⟩ with hO
      refine ⟨O, k, ?_⟩
      rw [restrict_comap_of_eqOn Γ.total (G.slice 1) O fun z hz => GA 1 z hz.1]
      exact restrict_eq_of_le hΓU fun z hz => ⟨AU (subset_closure hz.1), mem_univ _⟩
    · refine ⟨⟨j '' Wg, jo.isOpenMap _ Wg.isOpen⟩, k, ?_⟩
      have wo : IsOpenEmbedding (j ∘ (Subtype.val : Wg → Nop × unitInterval)) :=
        jo.comp Wg.isOpen.isOpenEmbedding_subtypeVal
      have q : (G.slice 1 ∘ (j ∘ (Subtype.val : Wg → Nop × unitInterval)))
          = (j ∘ (g.slice 1 ∘ Subtype.val)) := funext fun w => Gin 1 w.1
      have p : (σ.restrict Nop).prod interval = (σ.prod interval).comap j jo := by
        rw [comap_prod σ interval v IsOpenEmbedding.id, DiffStructure.comap_id]
        rfl
      have key : (Γ.total.comap (G.slice 1) (G.slice 1).isOpenEmbedding).comap _ wo
          = (σ.prod interval).comap _ wo := by
        have r : (σ.prod interval).comap _ wo
            = ((σ.restrict Nop).prod interval).restrict Wg := by
          rw [p, DiffStructure.restrict, comap_comp]
        rw [r, ← g1e]
        change _ = (Γ.total.comap j jo).comap (g.slice 1 ∘ Subtype.val) g1o
        rw [comap_comp, comap_comp]
        simp only [q]
      refine restrict_eq_of_comap_eq wo key fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨⟨w, hw⟩, rfl⟩
  · have GW : ∀ t (z : M × unitInterval), z.1 ∉ closure W' → G.slice t z = z := by
      intro t z hz
      by_cases hx : z.1 ∈ Nop
      swap
      · exact Gout t z hx
      have q : z = j ((⟨z.1, hx⟩ : Nop), z.2) := rfl
      rw [q, Gin, gZ t _ (subZg (Or.inl (Or.inl ⟨fun k => hz (subset_closure k.2), mem_univ _⟩)))]
    refine ⟨A ×ˢ univ ∪ j '' Zg ∪ (closure W')ᶜ ×ˢ univ, ((Ao.prod isOpen_univ).union
      (jo.isOpenMap _ Zgo)).union (isClosed_closure.isOpen_compl.prod isOpen_univ), ?_,
      fun t z hz => ?_⟩
    · intro z hz
      by_cases a : z.1 ∈ A
      · exact Or.inl (Or.inl ⟨a, mem_univ _⟩)
      by_cases b : z.1 ∈ Nop
      · refine Or.inl (Or.inr ⟨((⟨z.1, b⟩ : Nop), z.2), subZg ?_, rfl⟩)
        rcases hz with (hz | hz) | hz
        · exact Or.inl (Or.inl ⟨fun k => hz.1 k.1, mem_univ _⟩)
        · exact Or.inl (Or.inr ⟨mem_univ _, hz.2⟩)
        · exact (a (CA (Or.inl hz.1))).elim
      · exact Or.inr ⟨fun k => b (W'b k), mem_univ _⟩
    · have fix : ∀ s, G.slice s z = z := fun s => by
        rcases hz with (hz | hz) | hz
        exacts [GA s z hz.1, GZ s z hz, GW s z hz.1]
      rw [fix t, fix 0]
  · rintro t ⟨y, s⟩ ⟨-, hs⟩
    have s1 : s = 1 := hs
    subst s1
    by_cases hy : y ∈ Nop
    · have q : ((y, 1) : M × unitInterval) = j ((⟨y, hy⟩ : Nop), 1) := rfl
      rw [q, Gin]
      exact ⟨mem_univ _, (gresp t ⟨mem_univ _, mem_singleton _⟩).2⟩
    · rw [Gout t (y, 1) hy]
      exact ⟨mem_univ _, mem_singleton _⟩
  · rintro t ⟨y, s⟩ ⟨-, hs⟩
    have s1 : s = 1 := hs
    subst s1
    by_cases hy : y ∈ Nop
    · obtain ⟨w, hw, ew⟩ := gsurj t (show ((⟨y, hy⟩ : Nop), (1 : unitInterval)) ∈ univ ×ˢ {1} from
        ⟨mem_univ _, mem_singleton _⟩)
      refine ⟨j w, ⟨mem_univ _, hw.2⟩, ?_⟩
      rw [Gin, ew]
      rfl
    · exact ⟨(y, 1), ⟨mem_univ _, mem_singleton _⟩, Gout t (y, 1) hy⟩
  · intro t w
    by_cases hx : w.1 ∈ Nop
    · have q : w = j ((⟨w.1, hx⟩ : Nop), w.2) := rfl
      have k : dist (G.slice t w) w < ρ w.1 / 2 := by
        rw [q, Gin]
        exact gsmall t _
      linarith [ρε w.1, hε w.1]
    · rw [Gout t w hx, dist_self]
      exact hε _

end Novikov.Concordance
