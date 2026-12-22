module

public import Novikov.SmoothStructure.Concordance.Theorem41
public import Novikov.SmoothStructure.Concordance.Bottom

@[expose] public section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

open DiffStructure Concordance

theorem lipschitzWith_gauge {X : Type*} [PseudoMetricSpace X] (S : Set X) :
    LipschitzWith 1 (gauge S) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  have h : min 1 (infEDist x Sᶜ) ≤ min 1 (infEDist y Sᶜ) + edist x y := by
    rcases le_total 1 (infEDist y Sᶜ) with k | k
    · rw [min_eq_left k]
      exact (min_le_left _ _).trans le_self_add
    · rw [min_eq_right k]
      exact (min_le_right _ _).trans infEDist_le_infEDist_add_edist
  have f : min 1 (infEDist y Sᶜ) ≠ (⊤ : ℝ≥0∞) := ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne
  have k := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f, edist_ne_top x y⟩) h
  rwa [ENNReal.toReal_add f (edist_ne_top x y), ← dist_edist] at k

theorem concordance_implies_isotopy_complement {m : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] {σ : DiffStructure (manifoldModel m) M}
    {Γ : DiffStructure ((manifoldModel m).prod (𝓡∂ 1)) (M × unitInterval)}
    (hΓc : Γ.HasProductCorners ((manifoldModel m).boundary M) interval.boundary)
    (hΓ : σ.IsSliceOf Γ 0)
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M × unitInterval, ℝ≥0∞)) (hε : ∀ x, 0 < ε x)
    (hm : 6 ≤ m ∨ m = 5 ∧ (manifoldModel m).boundary M ⊆ U) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      (∃ N : Opens (M × unitInterval), D ×ˢ univ ⊆ h.slice 1 '' N ∧
        ((σ.prod interval).restrict N).IsImbedding Γ (h.slice 1 ∘ Subtype.val)) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ C ×ˢ univ) ∧
      h.Fixes (univ ×ˢ {0}) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t x, edist (h.slice t x) x < ε x := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set A : Set M := (manifoldModel (n + 1)).boundary M with hA
  have Ac : IsClosed A := isClosed_halfSpaceBoundary
  obtain ⟨C₀, C₀c, CC₀, C₀U, hm₀⟩ : ∃ C₀ : Set M, IsClosed C₀ ∧ C ⊆ C₀ ∧ C₀ ⊆ U ∧
      (6 ≤ n + 1 ∨ n + 1 = 5 ∧ A ⊆ C₀) := by
    rcases hm with h | ⟨h5, hb⟩
    · exact ⟨C, hC, subset_rfl, hCU, Or.inl h⟩
    · exact ⟨C ∪ A, hC.union Ac, subset_union_left, union_subset hCU hb,
        Or.inr ⟨h5, subset_union_right⟩⟩
  obtain ⟨N₁, N₁o, CN₁, N₁U⟩ := normal_exists_closure_subset C₀c hU C₀U
  obtain ⟨N₂, N₂o, CN₂, N₂N₁⟩ := normal_exists_closure_subset C₀c N₁o CN₁
  obtain ⟨N₃, N₃o, CN₃, N₃N₂⟩ := normal_exists_closure_subset C₀c N₂o CN₂
  set D₁ : Set M := D ∩ N₃ᶜ with hD₁
  have D₁c : IsClosed D₁ := hD.inter N₃o.isClosed_compl
  have D₁V : D₁ ⊆ V := fun x hx => hDV ⟨hx.1, fun c => hx.2 (CN₃ (CC₀ c))⟩
  obtain ⟨W, Wo, DW, WV⟩ := normal_exists_closure_subset D₁c hV D₁V
  obtain ⟨V₅, V₅o, WV₅, V₅V⟩ := normal_exists_closure_subset isClosed_closure hV WV
  obtain ⟨W', W'o, DW', W'W⟩ := normal_exists_closure_subset D₁c Wo DW
  obtain ⟨W'', W''o, DW'', W''W'⟩ := normal_exists_closure_subset D₁c W'o DW'
  have D₁I : IsClosed (D₁ ×ˢ (univ : Set unitInterval)) := D₁c.prod isClosed_univ
  have W''I : IsOpen (W'' ×ˢ (univ : Set unitInterval)) := W''o.prod isOpen_univ
  set T : M × unitInterval → ℝ≥0∞ := fun w => min (min (ε w) 1)
    (max (infEDist w (D₁ ×ˢ univ)) (infEDist w (W'' ×ˢ univ)ᶜ)) with hT
  have Tfin : ∀ w, T w ≠ (⊤ : ℝ≥0∞) := fun w =>
    (((min_le_left _ _).trans (min_le_right _ _)).trans_lt ENNReal.one_lt_top).ne
  have Tc : Continuous T :=
    (ε.continuous.min continuous_const).min (continuous_infEDist.max continuous_infEDist)
  have Tpos : ∀ w, 0 < T w := by
    intro w
    refine lt_min (lt_min (hε w) zero_lt_one) ?_
    by_cases h : w ∈ D₁ ×ˢ (univ : Set unitInterval)
    · refine lt_max_of_lt_right (pos_iff_ne_zero.2 fun k => ?_)
      have c : w ∈ closure (W'' ×ˢ (univ : Set unitInterval))ᶜ :=
        mem_closure_iff_infEDist_zero.2 k
      rw [W''I.isClosed_compl.closure_eq] at c
      exact c ⟨DW'' h.1, mem_univ _⟩
    · refine lt_max_of_lt_left (pos_iff_ne_zero.2 fun k => h ?_)
      have c : w ∈ closure (D₁ ×ˢ (univ : Set unitInterval)) := mem_closure_iff_infEDist_zero.2 k
      rwa [D₁I.closure_eq] at c
  have fc : Continuous fun w => (T w).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous Tc Tfin
  obtain ⟨e, elip, e0, ef, epos⟩ := Collaring.exists_lipschitz_minorant
    ⟨fun w => (T w).toReal / 4, fc.div_const 4⟩ fun w => div_nonneg ENNReal.toReal_nonneg
      (by norm_num)
  replace ef : ∀ w, e w ≤ (T w).toReal / 4 := ef
  have fpos : ∀ w, 0 < (T w).toReal := fun w => ENNReal.toReal_pos (Tpos w).ne' (Tfin w)
  replace epos : ∀ w, 0 < e w := fun w => epos w (div_pos (fpos w) (by norm_num))
  have ec : Continuous e := elip.continuous
  have tc : Continuous fun w : M × unitInterval => (w.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  set εg : C(M × unitInterval, ℝ) :=
    ⟨fun w => min (e w) (min (gauge V₅ w.1) (max (3 / 4 - (w.2 : ℝ)) 0)),
      ec.min ((continuous_gauge.comp continuous_fst).min
        ((continuous_const.sub tc).max continuous_const))⟩ with hεg
  have εg0 : ∀ w, 0 ≤ εg w := fun w =>
    le_min (e0 w) (le_min (gauge_nonneg _) (le_max_right _ _))
  set UU : Opens (M × unitInterval) := ⟨U ×ˢ univ, hU.prod isOpen_univ⟩ with hUU
  set F : Set (M × unitInterval) := closure N₁ ×ˢ univ with hF
  obtain ⟨g, g0, gbot, gC, gd, Q₀, Q₀D, eQ₀⟩ := exists_bottom_isotopy_of_metric Γ hΓc σ hΓ UU hΓU
    (F := F) (isClosed_closure.prod isClosed_univ) (prod_mono N₁U subset_rfl)
    (C := closure N₂) isClosed_closure
    (fun x hx => mem_of_superset ((N₁o.prod isOpen_univ).mem_nhds ⟨N₂N₁ hx, mem_univ _⟩)
      (prod_mono subset_closure subset_rfl))
    (D := closure W) isClosed_closure εg εg0 (fun x hx =>
      lt_min (epos _) (lt_min (gauge_pos V₅o (WV₅ hx)) (lt_max_of_lt_left (by
        change (0 : ℝ) < 3 / 4 - 0
        norm_num))))
  have gz : ∀ t w, εg w = 0 → g.slice t w = w := fun t w k => by
    have := gd t w
    rw [k] at this
    exact dist_le_zero.1 this
  have gV : ∀ t w, w.1 ∉ V₅ → g.slice t w = w := by
    intro t w hw
    refine gz t w (le_antisymm ?_ (εg0 w))
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (gauge_eq_zero hw).le)
  have gtop : ∀ t w, 3 / 4 ≤ (w.2 : ℝ) → g.slice t w = w := by
    intro t w hw
    refine gz t w (le_antisymm ?_ (εg0 w))
    have k : max (3 / 4 - (w.2 : ℝ)) 0 = 0 := max_eq_right (by linarith)
    exact (min_le_right _ _).trans ((min_le_right _ _).trans k.le)
  have g0a : ∀ w, g.slice 0 w = w := fun w => by
    rw [g0]
    rfl
  have gat0 : ∀ t w, w.2 = 0 → g.slice t w = w := fun t w hw => by
    rw [gbot t (show w ∈ univ ×ˢ {0} from ⟨mem_univ _, hw⟩), g0a]
  have gN : ∀ t w, w.1 ∈ closure N₂ → g.slice t w = w := fun t w hw => by
    rw [gC t (show w ∈ closure N₂ ×ˢ univ from ⟨hw, mem_univ _⟩), g0a]
  set g1 := g.slice 1 with hg1
  have gend : ∀ w : M × unitInterval, w.2 = 0 ∨ w.2 = 1 → g1 w = w := by
    rintro w (h | h)
    · exact gat0 1 w h
    · refine gtop 1 w ?_
      rw [h]
      norm_num
  set Γ₁ := Γ.comap g1 g1.isOpenEmbedding with hΓ₁
  have Γ₁c : Γ₁.HasProductCorners A interval.boundary := by
    have corner : ∀ z : M × unitInterval, (g1 z).1 ∈ A ∧ (g1 z).2 ∈ interval.boundary ↔
        z.1 ∈ A ∧ z.2 ∈ interval.boundary := by
      intro z
      rw [interval_boundary]
      constructor
      · intro h
        have k : g1 (g1 z) = g1 z := gend _ h.2
        have l := g1.injective k
        rwa [l] at h
      · intro h
        rwa [gend z h.2]
    refine hasProductCorners_of_charts fun z => ?_
    obtain ⟨c, hc, hz⟩ := Γ.cover (g1 z)
    have : Nonempty (M × unitInterval) := ⟨z⟩
    set k := g1.isOpenEmbedding.toOpenPartialHomeomorph g1 with hk
    refine ⟨k.trans c, Γ.mem_atlas_comap g1.isOpenEmbedding hc, ⟨by simp [hk], hz⟩, ?_⟩
    exact (hΓc c hc (g1 z) hz).trans (corner z)
  set M'' : Opens M := ⟨N₂ ∪ W, N₂o.union Wo⟩ with hM''
  have val : IsOpenEmbedding (Subtype.val : M'' → M) := M''.isOpen.isOpenEmbedding_subtypeVal
  set j : M'' × unitInterval → M × unitInterval := Prod.map Subtype.val id with hj
  have jo : IsOpenEmbedding j := val.prodMap IsOpenEmbedding.id
  set Θ'' := Γ₁.comap j jo with hΘ''
  set σ'' := σ.restrict M'' with hσ''
  have cor'' : Θ''.HasProductCorners ((manifoldModel (n + 1)).boundary M'') interval.boundary := by
    rw [ModelWithCorners.boundary_open]
    exact HasProductCorners.comap (k := n) Γ₁c jo fun _ => rfl
  have s0 : σ''.IsSliceOf Θ'' 0 := by
    have a : σ.IsSliceOf Γ₁ 0 := by
      have b := hΓ.comap (f := id) IsOpenEmbedding.id g1.isOpenEmbedding
        fun x => gend (x, 0) (Or.inl rfl)
      rwa [DiffStructure.comap_id] at b
    exact a.comap val jo fun _ => rfl
  obtain ⟨σ₁, s1⟩ := exists_end_structure Θ'' cor'' 1 (Or.inr rfl)
  let Γc : σ''.Concordance σ₁ :=
    { total := Θ''
      corners := by
        have b : σ''.boundary = (manifoldModel (n + 1)).boundary M'' := DiffStructure.boundary_eq σ''
        rw [b]
        exact cor''
      slice_zero := s0
      slice_one := s1 }
  set NN : Opens (M × unitInterval) := ⟨N₂ ×ˢ univ, N₂o.prod isOpen_univ⟩ with hNN
  have eN : Γ₁.restrict NN = (σ.prod interval).restrict NN := by
    rw [hΓ₁, restrict_comap_of_eqOn Γ g1 NN fun w hw => gN 1 w (subset_closure hw.1)]
    exact restrict_eq_of_le hΓU fun w hw => ⟨N₁U (subset_closure (N₂N₁ (subset_closure hw.1))),
      mem_univ _⟩
  have eQ : Γ₁.restrict (Q₀ ⊔ NN) = (σ.prod interval).restrict (Q₀ ⊔ NN) := by
    refine restrict_eq_of_forall fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨Q₀, hy, eQ₀⟩
    · exact ⟨NN, hy, eN⟩
  have bot : Θ''.AgreeNear (σ''.prod interval) (univ ×ˢ {0}) := by
    refine ⟨⟨j ⁻¹' (Q₀ ⊔ NN : Opens (M × unitInterval)),
      (Q₀ ⊔ NN).isOpen.preimage jo.continuous⟩, ?_, restrict_piece eQ M'' _ fun _ h => h⟩
    rintro w ⟨-, hw⟩
    have w0 : w.2 = 0 := hw
    rcases w.1.2 with h | h
    · refine Or.inr ⟨h, mem_univ _⟩
    · refine Or.inl (Q₀D ⟨subset_closure h, ?_⟩)
      exact w0
  set U'' : Set M'' := Subtype.val ⁻¹' N₂ with hU''
  have U''o : IsOpen U'' := N₂o.preimage continuous_subtype_val
  set C'' : Set M'' := Subtype.val ⁻¹' closure N₃ with hC''
  have C''c : IsClosed C'' := isClosed_closure.preimage continuous_subtype_val
  set D'' : Set M'' := Subtype.val ⁻¹' closure W'' with hD''
  have D''c : IsClosed D'' := isClosed_closure.preimage continuous_subtype_val
  set V'' : Set M'' := Subtype.val ⁻¹' W' with hV''
  have V''o : IsOpen V'' := W'o.preimage continuous_subtype_val
  have eU : Θ''.restrict ⟨U'' ×ˢ univ, U''o.prod isOpen_univ⟩
      = (σ''.prod interval).restrict ⟨U'' ×ˢ univ, U''o.prod isOpen_univ⟩ :=
    restrict_piece eN M'' _ fun w hw => ⟨hw.1, mem_univ _⟩
  set ε'' : C(M'' × unitInterval, ℝ≥0∞) :=
    ⟨fun w => ENNReal.ofReal (min (e (j w)) (gauge (M'' : Set M) w.1.1 / 2)),
      ENNReal.continuous_ofReal.comp ((ec.comp jo.continuous).min
        ((continuous_gauge.comp (continuous_subtype_val.comp continuous_fst)).div_const 2))⟩
    with hε''
  have ε''0 : ∀ w, 0 < ε'' w := fun w =>
    ENNReal.ofReal_pos.2 (lt_min (epos _) (div_pos (gauge_pos M''.isOpen w.1.2) two_pos))
  have hm'' : 6 ≤ n + 1 ∨ n + 1 = 5 ∧ (manifoldModel (n + 1)).boundary M'' ⊆ U'' := by
    rcases hm₀ with h | ⟨h5, hb⟩
    · exact Or.inl h
    refine Or.inr ⟨h5, ?_⟩
    rw [ModelWithCorners.boundary_open]
    exact fun x hx => CN₂ (hb hx)
  obtain ⟨k, k0, kimb, krel, kresp, ksurj, ksmall⟩ :=
    concordance_implies_isotopy_of_product_bottom Γc bot (C := C'') (U := U'') (D := D'')
      (V := V'') C''c U''o (preimage_mono N₃N₂) eU D''c V''o
      (fun x hx => W''W' hx.1) ε'' ε''0 hm''
  have kd : ∀ t w, dist (k.slice t w) w < min (e (j w)) (gauge (M'' : Set M) w.1.1 / 2) := by
    intro t w
    have a := ksmall t w
    change edist (k.slice t w) w < ENNReal.ofReal _ at a
    exact edist_lt_ofReal.1 a
  obtain ⟨H, Hin, Hout⟩ := exists_extend_isotopy (X := M) (Y := unitInterval) M'' k
    (gauge (M'' : Set M)) (lipschitzWith_gauge _) (fun x hx => gauge_eq_zero hx)
    (fun x => gauge_nonneg x) fun t w => ((kd t w).trans_le (min_le_right _ _)).le
  change ∀ t w, H.slice t (j w) = j (k.slice t w) at Hin
  set h : Isotopy (M × unitInterval) (M × unitInterval) :=
    ⟨H.toHomeomorph.trans g.toHomeomorph, fun z => (g.fst_apply _).trans (H.fst_apply z)⟩ with hh
  have hap : ∀ t z, h.slice t z = g.slice t (H.slice t z) := by
    intro t z
    have a : H.toHomeomorph (t, z) = (t, H.slice t z) := Prod.ext (H.fst_apply _) rfl
    change (g.toHomeomorph (H.toHomeomorph (t, z))).2 = _
    rw [a]
    rfl
  have Hsplit : ∀ z : M × unitInterval, (∃ w : M'' × unitInterval, z = j w) ∨ z.1 ∉ M'' := by
    intro z
    by_cases c : z.1 ∈ M''
    · exact Or.inl ⟨(⟨z.1, c⟩, z.2), rfl⟩
    · exact Or.inr c
  have H0 : ∀ z, H.slice 0 z = z := by
    intro z
    rcases Hsplit z with ⟨w, rfl⟩ | c
    · rw [Hin, k0]
      rfl
    · exact Hout 0 z c
  have h_0 : h.slice 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun z => ?_
    rw [hap, H0, g0a]
    rfl
  have h0a : ∀ z, h.slice 0 z = z := fun z => by
    rw [h_0]
    rfl
  obtain ⟨Z'', Z''o, subZ, fixZ⟩ := krel
  have kfix : ∀ t, ∀ w ∈ Z'', k.slice t w = w := by
    intro t w hw
    rw [fixZ t hw, k0]
    rfl
  have Hfix : ∀ t (w : M'' × unitInterval), w ∈ Z'' → H.slice t (j w) = j w := by
    intro t w hw
    rw [Hin, kfix t w hw]
  obtain ⟨Q'', subQ, hfQ, eQ''⟩ := kimb
  set k1 := k.slice 1 with hk1
  set h1 := h.slice 1 with hh1
  set Q : Opens (M × unitInterval) := ⟨j '' Q'', jo.isOpenMap _ Q''.isOpen⟩ with hQ
  have eQQ : (Γ.comap h1 h1.isOpenEmbedding).restrict Q = (σ.prod interval).restrict Q := by
    have q : IsOpenEmbedding (Subtype.val : Q'' → M'' × unitInterval) :=
      Q''.isOpen.isOpenEmbedding_subtypeVal
    have a : (Θ''.comap k1 k1.isOpenEmbedding).restrict Q'' = (σ''.prod interval).restrict Q'' := by
      have b := eQ''
      change Γc.total.comap (k1 ∘ Subtype.val) hfQ = (σ''.prod interval).restrict Q'' at b
      rw [← b]
      exact comap_comp Γc.total q k1.isOpenEmbedding
    have b : (Γ.comap h1 h1.isOpenEmbedding).comap j jo = Θ''.comap k1 k1.isOpenEmbedding := by
      rw [hΘ'', hΓ₁, comap_comp, comap_comp, comap_comp]
      have c : h1 ∘ j = g1 ∘ j ∘ k1 := funext fun w => by
        change h.slice 1 (j w) = g.slice 1 (j (k.slice 1 w))
        rw [hap, Hin]
      simp only [c]
    have c : (σ.prod interval).comap j jo = σ''.prod interval := by
      rw [comap_prod σ interval val IsOpenEmbedding.id, DiffStructure.comap_id]
      rfl
    refine restrict_eq_of_comap_eq (j := j ∘ (Subtype.val : Q'' → M'' × unitInterval))
      (jo.comp q) ?_ ?_
    swap
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
    have c1 := comap_comp (Γ.comap h1 h1.isOpenEmbedding) q jo
    have c2 := comap_comp (σ.prod interval) q jo
    exact c1.symm.trans ((congrArg (fun τ => τ.comap Subtype.val q) b).trans
      (a.trans ((congrArg (fun τ => τ.comap Subtype.val q) c.symm).trans c2)))
  have QN : ∀ z : M × unitInterval, z.1 ∈ closure N₃ → z ∈ Q := by
    intro z hz
    have c : z.1 ∈ M'' := Or.inl (N₃N₂ hz)
    refine ⟨(⟨z.1, c⟩, z.2), subQ ⟨Or.inl ?_, mem_univ _⟩, rfl⟩
    exact hz
  have QD : ∀ z : M × unitInterval, z.1 ∈ closure W'' → z ∈ Q := by
    intro z hz
    have c : z.1 ∈ M'' := Or.inr (W'W (subset_closure (W''W' hz)))
    refine ⟨(⟨z.1, c⟩, z.2), subQ ⟨Or.inr ?_, mem_univ _⟩, rfl⟩
    exact hz
  have nearN : ∀ t (z : M × unitInterval), z.1 ∈ N₃ → h.slice t z = z := by
    intro t z hz
    have c : z.1 ∈ M'' := Or.inl (N₃N₂ (subset_closure hz))
    have m : (⟨z.1, c⟩, z.2) ∈ Z'' := subZ (Or.inr ⟨subset_closure hz, mem_univ _⟩)
    have a : H.slice t z = z := Hfix t (⟨z.1, c⟩, z.2) m
    rw [hap, a]
    exact gN t z (subset_closure (N₃N₂ (subset_closure hz)))
  have imb : ((σ.prod interval).restrict Q).IsImbedding Γ (h1 ∘ Subtype.val) := by
    refine ⟨h1.isOpenEmbedding.comp Q.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
    rw [← eQQ]
    exact (comap_comp Γ Q.isOpen.isOpenEmbedding_subtypeVal h1.isOpenEmbedding).symm
  have Hd : ∀ t z, dist (H.slice t z) z ≤ e z := by
    intro t z
    rcases Hsplit z with ⟨w, rfl⟩ | c
    · rw [Hin]
      exact ((kd t w).trans_le (min_le_left _ _)).le
    · rw [Hout t z c, dist_self]
      exact e0 z
  have small : ∀ t z, dist (h.slice t z) z < (T z).toReal := by
    intro t z
    have a := Hd t z
    have b : dist (g.slice t (H.slice t z)) (H.slice t z) ≤ e (H.slice t z) :=
      (gd t _).trans (min_le_left _ _)
    have l := elip.dist_le_mul (H.slice t z) z
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at l
    have c := (abs_le.1 l).2
    rw [hap]
    have tri := dist_triangle (g.slice t (H.slice t z)) (H.slice t z) z
    have d := ef z
    have f := fpos z
    linarith
  have esmall : ∀ t z, edist (h.slice t z) z < T z := by
    intro t z
    have a := edist_lt_ofReal.2 (small t z)
    rwa [ENNReal.ofReal_toReal (Tfin z)] at a
  refine ⟨h, h_0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Q, ?_, imb⟩
    rintro z ⟨hz | hz, -⟩
    · exact QN z (subset_closure (CN₃ (CC₀ hz)))
    by_cases c : z.1 ∈ N₃
    · exact QN z (subset_closure c)
    exact QD z (subset_closure (DW'' ⟨hz, c⟩))
  · refine ⟨Q, ?_, imb⟩
    rintro y ⟨hy, -⟩
    by_cases c : y.1 ∈ N₃
    · exact ⟨y, QN y (subset_closure c), nearN 1 y c⟩
    set x := h1.symm y with hx
    have hxy : h1 x = y := h1.apply_symm_apply y
    refine ⟨x, ?_, hxy⟩
    by_cases d : x ∈ W'' ×ˢ (univ : Set unitInterval)
    · exact QD x (subset_closure d.1)
    have s : edist (h1 x) x < infEDist x (D₁ ×ˢ univ) := by
      refine (esmall 1 x).trans_le ((min_le_right _ _).trans (max_le le_rfl ?_))
      rw [infEDist_zero_of_mem (show x ∈ (W'' ×ˢ (univ : Set unitInterval))ᶜ from d)]
      exact zero_le
    rw [hxy] at s
    have le : infEDist x (D₁ ×ˢ univ) ≤ edist x y :=
      infEDist_le_edist_of_mem ⟨⟨hy, c⟩, mem_univ _⟩
    rw [edist_comm] at s
    exact absurd (s.trans_le le) (lt_irrefl _)
  · set Z : Set (M × unitInterval) := N₃ ×ˢ univ ∪ (closure V₅)ᶜ ×ˢ univ with hZ
    have Zo : IsOpen Z := (N₃o.prod isOpen_univ).union
      (isClosed_closure.isOpen_compl.prod isOpen_univ)
    have fix : ∀ t, ∀ z ∈ Z, h.slice t z = z := by
      intro t z hz
      rcases hz with ⟨hz, -⟩ | ⟨hz, -⟩
      · exact nearN t z hz
      have a : H.slice t z = z := by
        rcases Hsplit z with ⟨w, rfl⟩ | c
        · refine Hfix t w (subZ (Or.inl (Or.inl ⟨fun d => hz ?_, mem_univ _⟩)))
          exact subset_closure (WV₅ (subset_closure (W'W (subset_closure d))))
        · exact Hout t z c
      rw [hap, a]
      exact gV t z fun d => hz (subset_closure d)
    refine ⟨Z, Zo, ?_, fun t z hz => by rw [fix t z hz, h0a]⟩
    rintro z (⟨hz, -⟩ | ⟨hz, -⟩)
    · exact Or.inr ⟨fun d => hz (V₅V d), mem_univ _⟩
    · exact Or.inl ⟨CN₃ (CC₀ hz), mem_univ _⟩
  · intro t z hz
    have z0 : z.2 = 0 := hz.2
    have a : H.slice t z = z := by
      rcases Hsplit z with ⟨w, rfl⟩ | c
      · exact Hfix t w (subZ (Or.inl (Or.inr ⟨mem_univ _, z0⟩)))
      · exact Hout t z c
    rw [hap, a, gat0 t z z0, h0a]
  · intro t z hz
    have z1 : z.2 = 1 := hz.2
    have a : (H.slice t z).2 = 1 := by
      rcases Hsplit z with ⟨w, rfl⟩ | c
      · rw [Hin]
        exact (kresp t ⟨mem_univ _, z1⟩).2
      · rw [Hout t z c]
        exact z1
    refine ⟨mem_univ _, ?_⟩
    rw [hap, gtop t (H.slice t z) (by rw [a]; norm_num)]
    exact a
  · intro t z hz
    have z1 : z.2 = 1 := hz.2
    have gz1 : g.slice t z = z := gtop t z (by rw [z1]; norm_num)
    rcases Hsplit z with ⟨w, rfl⟩ | c
    · obtain ⟨u, hu, ue⟩ := ksurj t (show w ∈ univ ×ˢ {1} from ⟨mem_univ _, z1⟩)
      refine ⟨j u, ⟨mem_univ _, hu.2⟩, ?_⟩
      rw [hap, Hin, ue]
      exact gz1
    · refine ⟨z, hz, ?_⟩
      rw [hap, Hout t z c]
      exact gz1
  · intro t z
    exact (esmall t z).trans_le ((min_le_left _ _).trans (min_le_left _ _))

end Novikov
