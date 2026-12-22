module

public import Novikov.SmoothStructure.Concordance.Face
public import Novikov.SmoothStructure.Collar.LocalUniqueness

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

omit [ChartedSpace (ManifoldHalfSpace (n + 1)) M] in
theorem slice_eq_of_restrict_eq {σ α : DiffStructure (manifoldModel (n + 1)) M}
    {Θ : DiffStructure (slabModel n) (M × unitInterval)} {t : unitInterval}
    {U : Set M} (hU : IsOpen U) {P₁ P₂ : Opens (M × unitInterval)}
    (e₁ : Θ.restrict P₁ = (α.prod interval).restrict P₁)
    (e₂ : Θ.restrict P₂ = (σ.prod interval).restrict P₂)
    (h₁ : ∀ x ∈ U, (x, t) ∈ P₁) (h₂ : ∀ x ∈ U, (x, t) ∈ P₂) :
    α.restrict ⟨U, hU⟩ = σ.restrict ⟨U, hU⟩ := by
  refine restrict_eq_of_forall fun x hx => ?_
  obtain ⟨u, v, uo, vo, xu, tv, sub⟩ := isOpen_prod_iff.1 (P₁ ⊓ P₂).isOpen x t
    ⟨h₁ x hx, h₂ x hx⟩
  refine ⟨⟨u, uo⟩, xu, ?_⟩
  set N : Opens M := ⟨u, uo⟩ with hN
  set J : Opens unitInterval := ⟨v, vo⟩ with hJ
  have vN : IsOpenEmbedding (Subtype.val : N → M) := N.isOpen.isOpenEmbedding_subtypeVal
  have vJ : IsOpenEmbedding (Subtype.val : J → unitInterval) := J.isOpen.isOpenEmbedding_subtypeVal
  have m : ∀ z : N × J, (Prod.map Subtype.val Subtype.val z : M × unitInterval) ∈ P₁ ⊓ P₂ :=
    fun z => sub ⟨z.1.2, z.2.2⟩
  have a : (α.prod interval).comap _ (vN.prodMap vJ)
      = (σ.prod interval).comap _ (vN.prodMap vJ) :=
    (comap_eq_of_eq_restrict e₁ _ fun z => (m z).1).symm.trans
      (comap_eq_of_eq_restrict e₂ _ fun z => (m z).2)
  rw [comap_prod α interval vN vJ, comap_prod σ interval vN vJ] at a
  have : Nonempty J := ⟨⟨t, tv⟩⟩
  exact prod_right_cancel a

theorem exists_condition_top [SigmaCompactSpace M]
    (hb : (manifoldModel (n + 1)).boundary M = ∅)
    {σ σ₁ : DiffStructure (manifoldModel (n + 1)) M} (Γ : σ.Concordance σ₁)
    {C U : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    {D V : Set M} (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧ h.Fixes (univ ×ˢ {1}) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      (∀ t w, dist (h.slice t w) w ≤ ε w.1) ∧
      (Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding).AgreeNear (σ₁.prod interval)
        (D ×ˢ {1}) := by
  classical
  set Θ := Γ.total with hΘ
  set UU : Opens (M × unitInterval) := ⟨U ×ˢ univ, hU.prod isOpen_univ⟩ with hUU
  have hc : Θ.HasProductCorners ∅ interval.boundary := by
    have e : σ.boundary = ∅ := (DiffStructure.boundary_eq σ).trans hb
    have := Γ.corners
    rwa [e] at this
  have hσU : σ₁.restrict ⟨U, hU⟩ = σ.restrict ⟨U, hU⟩ := by
    set Uo : Opens M := ⟨U, hU⟩ with hUo
    set J : Opens unitInterval := ⟨univ, isOpen_univ⟩ with hJ
    have v : IsOpenEmbedding (Subtype.val : Uo → M) := Uo.isOpen.isOpenEmbedding_subtypeVal
    have w : IsOpenEmbedding (Subtype.val : J → unitInterval) :=
      J.isOpen.isOpenEmbedding_subtypeVal
    have k : Θ.comap (Prod.map Subtype.val Subtype.val) (v.prodMap w)
        = (σ.restrict Uo).prod (interval.restrict J) := by
      rw [comap_eq_of_eq_restrict hΓU (v.prodMap w) fun z => ⟨z.1.2, mem_univ _⟩,
        comap_prod σ interval v w]
      rfl
    exact eq_restrict_of_slice (κ := interval) Γ.slice_one (mem_univ _) k
  have eU : Θ.restrict UU = (σ₁.prod interval).restrict UU := by
    have v : IsOpenEmbedding (Subtype.val : (⟨U, hU⟩ : Opens M) → M) :=
      hU.isOpenEmbedding_subtypeVal
    have vv : IsOpenEmbedding (Prod.map (Subtype.val : (⟨U, hU⟩ : Opens M) → M)
        (id : unitInterval → unitInterval)) := v.prodMap IsOpenEmbedding.id
    have k : (σ.prod interval).comap _ vv = (σ₁.prod interval).comap _ vv := by
      have k' : σ.comap Subtype.val v = σ₁.comap Subtype.val v := hσU.symm
      rw [comap_prod σ interval v IsOpenEmbedding.id,
        comap_prod σ₁ interval v IsOpenEmbedding.id, k']
    have e2 : (σ.prod interval).restrict UU = (σ₁.prod interval).restrict UU :=
      restrict_eq_of_comap_eq vv k fun z hz => ⟨(⟨z.1, hz.1⟩, z.2), rfl⟩
    exact hΓU.trans e2
  obtain ⟨N, No, CN, NU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨f, V, Vo, V0, femb, f0, fs, fo, ⟨g, gs, gf⟩, fN⟩ :=
    exists_face_collar hb Θ hc σ₁ Γ.slice_one UU eU (C := closure N) isClosed_closure
      (fun p hp => ⟨NU hp.1, mem_univ _⟩)
  obtain ⟨N₁, N₁o, CN₁, N₁N⟩ := normal_exists_closure_subset hC No CN
  obtain ⟨N₂, N₂o, CN₂, N₂N₁⟩ := normal_exists_closure_subset hC N₁o CN₁
  set i : M → M × unitInterval := fun x => (x, 1) with hi
  set g' : M × Collaring.Time → M × unitInterval := fun p => (p.1, flipTime p.2) with hg'
  set W : Set (M × Collaring.Time) := V ∩ {p | Collaring.time p.2 < 1 / 2} with hW
  have tc : Continuous fun p : M × Collaring.Time => Collaring.time p.2 :=
    Collaring.continuous_time.comp continuous_snd
  have Wo : IsOpen W := Vo.inter (isOpen_lt tc continuous_const)
  have t0 : Collaring.atTime 0 = 0 := Collaring.atTime_time (0 : Collaring.Time)
  have W0 : ∀ x, (x, (0 : Collaring.Time)) ∈ W := fun x => ⟨t0 ▸ V0 x, by
    change Collaring.time (0 : Collaring.Time) < 1 / 2
    change (0 : ℝ) < 1 / 2
    norm_num⟩
  have flipv : ∀ u : Collaring.Time, Collaring.time u ≤ 1 →
      (flipTime u : ℝ) = 1 - Collaring.time u := by
    intro u hu
    have n := Collaring.time_nonneg u
    change (projIcc (0 : ℝ) 1 zero_le_one (1 - Collaring.time u) : ℝ) = _
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have g'c : Continuous g' := by
    refine continuous_fst.prodMk (continuous_projIcc.comp ?_)
    exact continuous_const.sub tc
  set back : M × unitInterval → M × Collaring.Time :=
    fun z => (z.1, Collaring.atTime (1 - (z.2 : ℝ))) with hback
  have backc : Continuous back := continuous_fst.prodMk (Collaring.continuous_atTime.comp
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))
  have bg : ∀ p ∈ W, back (g' p) = p := by
    intro p hp
    have h2 : Collaring.time p.2 < 1 / 2 := hp.2
    refine Prod.ext rfl ?_
    change Collaring.atTime (1 - (flipTime p.2 : ℝ)) = p.2
    rw [flipv _ (by linarith), sub_sub_cancel, Collaring.atTime_time]
  have gb : ∀ z : M × unitInterval, 0 < (z.2 : ℝ) → g' (back z) = z := by
    intro z hz
    have a := z.2.2.2
    refine Prod.ext rfl (Subtype.ext ?_)
    change (flipTime (Collaring.atTime (1 - (z.2 : ℝ))) : ℝ) = z.2
    have e : Collaring.time (Collaring.atTime (1 - (z.2 : ℝ))) = 1 - z.2 :=
      Collaring.time_atTime_of_nonneg (by linarith)
    rw [flipv _ (by rw [e]; linarith), e, sub_sub_cancel]
  have g'img : ∀ O ⊆ W, IsOpen O → IsOpen (g' '' O) := by
    intro O sub Oo
    have e : g' '' O = {z : M × unitInterval | 0 < (z.2 : ℝ)} ∩ back ⁻¹' O := by
      refine Subset.antisymm ?_ fun z hz => ⟨back z, hz.2, gb z hz.1⟩
      rintro _ ⟨p, hp, rfl⟩
      have h2 : Collaring.time p.2 < 1 / 2 := (sub hp).2
      refine ⟨?_, ?_⟩
      · change 0 < (flipTime p.2 : ℝ)
        rw [flipv _ (by linarith)]
        linarith
      · rw [mem_preimage, bg p (sub hp)]
        exact hp
    rw [e]
    exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (Oo.preimage backc)
  have g'emb : IsOpenEmbedding (W.domRestrict g') := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (g'c.comp continuous_subtype_val) (fun a b h => Subtype.ext ?_) fun O hO => ?_
    · rw [← bg _ a.2, ← bg _ b.2]
      exact congrArg back h
    · have e : W.domRestrict g' '' O = g' '' (Subtype.val '' O) := by
        rw [image_image]
        rfl
      rw [e]
      refine g'img _ ?_ (Wo.isOpenMap_subtype_val _ hO)
      rintro _ ⟨p, -, rfl⟩
      exact p.2
  have femb' : IsOpenEmbedding (W.domRestrict f) := by
    have e : W.domRestrict f = V.domRestrict f ∘ Set.inclusion (inter_subset_left : W ⊆ V) := rfl
    rw [e]
    refine femb.comp (Topology.IsOpenEmbedding.inclusion inter_subset_left ?_)
    exact Wo.preimage continuous_subtype_val
  have agree : ∀ x ∈ closure N₁, ∀ᶠ z in 𝓝[closure N₁ ×ˢ univ] (x, (0 : Collaring.Time)),
      f z = g' z := by
    intro x hx
    have k := fN x (subset_closure (N₁N hx))
    rw [t0] at k
    exact k.filter_mono nhdsWithin_le_nhds
  have D2 : IsClosed (D \ N₁) := hD.sdiff N₁o
  obtain ⟨G, Go, DG, GV⟩ := normal_exists_closure_subset D2 hV
    fun x hx => hDV ⟨hx.1, fun k => hx.2 (CN₁ k)⟩
  set εW : C(M × unitInterval, ℝ) :=
    ⟨fun z => min (min (ε z.1 / 2) (gauge G z.1))
        (min (gauge (closure N₂)ᶜ z.1) (max ((z.2 : ℝ) - 1 / 4) 0)),
      (((ε.continuous.comp continuous_fst).div_const 2).min
          (continuous_gauge.comp continuous_fst)).min
        ((continuous_gauge.comp continuous_fst).min
          (((continuous_subtype_val.comp continuous_snd).sub continuous_const).max
            continuous_const))⟩ with hεW
  have εW0 : ∀ w, 0 ≤ εW w := fun w =>
    le_min (le_min (div_nonneg (hε _).le zero_le_two) (gauge_nonneg _))
      (le_min (gauge_nonneg _) (le_max_right _ _))
  cases isEmpty_or_nonempty M with
  | inl hM =>
    refine ⟨⟨Homeomorph.refl _, fun _ => rfl⟩, Homeomorph.ext fun _ => rfl,
      fun t z _ => (hM.false z.1).elim, ⟨∅, isOpen_empty, fun z _ => (hM.false z.1).elim,
      fun t z h => h.elim⟩, fun t w => (hM.false w.1).elim, ⊥, fun z _ => (hM.false z.1).elim, ?_⟩
    have : IsEmpty (⊥ : Opens (M × unitInterval)) := ⟨fun w => w.2⟩
    have e : (⟨∅, isOpen_empty⟩ : Opens (M × unitInterval)) = ⊥ := rfl
    exact Subsingleton.elim (α := DiffStructure (slabModel n) (⊥ : Opens (M × unitInterval))) _ _
  | inr hM =>
  have εD : ∀ x ∈ D \ N₁, 0 < εW (i x) := by
    intro x hx
    refine lt_min (lt_min (half_pos (hε _)) (gauge_pos Go (DG hx)))
      (lt_min ?_ (lt_max_of_lt_left ?_))
    · exact gauge_pos isClosed_closure.isOpen_compl fun k => hx.2 (N₂N₁ k)
    · change (0 : ℝ) < 1 - 1 / 4
      norm_num
  obtain ⟨h, h0, hfix, h1, hC', hd, -⟩ :=
    Collaring.exists_isotopy_of_local_collarings (i := i) Wo W0 femb' g'emb
      (fun x => t0 ▸ f0 x) (fun x => by
        refine Prod.ext rfl (Subtype.ext ?_)
        change (flipTime (0 : Collaring.Time) : ℝ) = 1
        have z : Collaring.time (0 : Collaring.Time) = 0 := rfl
        rw [flipv _ (by rw [z]; norm_num), z, sub_zero]) (C := closure N₁) (D := D \ N₁)
      isClosed_closure D2 agree εW εW0 εD
  have sz : ∀ t w, εW w = 0 → h.slice t w = w := fun t w k => by
    have := hd t w
    rw [k] at this
    exact dist_le_zero.1 this
  refine ⟨h, h0, ?_, ?_, fun t w => ?_, ?_⟩
  · intro t z hz
    have z1 : z = i z.1 := Prod.ext rfl hz.2
    rw [z1]
    exact hfix t (mem_range_self _)
  · set R : Set (M × unitInterval) :=
      {z | (z.2 : ℝ) < 1 / 4} ∪ Prod.fst ⁻¹' N₂ ∪ Prod.fst ⁻¹' (closure G)ᶜ with hR
    have Ro : IsOpen R := ((isOpen_lt (continuous_subtype_val.comp continuous_snd)
      continuous_const).union (N₂o.preimage continuous_fst)).union
      (isClosed_closure.isOpen_compl.preimage continuous_fst)
    have fix : ∀ t, ∀ z ∈ R, h.slice t z = z := by
      intro t z hz
      refine sz t z (le_antisymm ?_ (εW0 z))
      rcases hz with (hz | hz) | hz
      · have : max ((z.2 : ℝ) - 1 / 4) 0 = 0 := max_eq_right (by
          have : (z.2 : ℝ) < 1 / 4 := hz
          linarith)
        exact (min_le_right _ _).trans ((min_le_right _ _).trans this.le)
      · have : gauge (closure N₂)ᶜ z.1 = 0 := gauge_eq_zero fun k => k (subset_closure hz)
        exact (min_le_right _ _).trans ((min_le_left _ _).trans this.le)
      · have : gauge G z.1 = 0 := gauge_eq_zero fun k => hz (subset_closure k)
        exact (min_le_left _ _).trans ((min_le_right _ _).trans this.le)
    refine ⟨R, Ro, ?_, fun t z hz => by rw [fix t z hz, fix 0 z hz]⟩
    rintro z ((hz | hz) | hz)
    · exact Or.inr fun k => hz.1 (GV k)
    · refine Or.inl (Or.inl ?_)
      have z0 : z.2 = 0 := hz.2
      change (z.2 : ℝ) < 1 / 4
      rw [z0]
      change (0 : ℝ) < 1 / 4
      norm_num
    · exact Or.inl (Or.inr (CN₂ hz.1))
  · exact (hd t w).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (by
      have := hε w.1
      linarith)))
  have rs : interval.Smooth halfline fun s : unitInterval => Collaring.atTime (1 - (s : ℝ)) := by
    have k : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
        (Collaring.atTime ∘ fun s : unitInterval => 1 - (s : ℝ)) :=
      Collaring.contMDiffOn_atTime.comp_contMDiff
        (contMDiff_const.sub contMDiff_subtypeVal_Icc) fun s => sub_nonneg.2 s.2.2
    exact smooth_ofChartedSpace k
  have backs : (σ₁.prod interval).Smooth (σ₁.prod halfline) back :=
    (smooth_fst σ₁ interval).prodMk (rs.comp (smooth_snd σ₁ interval))
  set T : Set (M × Collaring.Time) := {p | Collaring.time p.2 < 1} with hT
  have To : IsOpen T := isOpen_lt tc continuous_const
  have flo : IsOpen {u : Collaring.Time | Collaring.time u < 1} :=
    isOpen_lt Collaring.continuous_time continuous_const
  have fl : halfline.SmoothOn interval flipTime {u | Collaring.time u < 1} := by
    have a : ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ flipTime {u | Collaring.time u < 1} :=
      contMDiffOn_projIcc.comp
        (contMDiff_const.sub Collaring.contMDiff_time).contMDiffOn fun u hu => by
          have h2 : Collaring.time u < 1 := hu
          have h0 := Collaring.time_nonneg u
          exact ⟨by linarith, by linarith⟩
    exact smoothOn_ofChartedSpace flo a
  have g's : (σ₁.prod halfline).SmoothOn (σ₁.prod interval) g' T := by
    refine (smoothOn_iff_restrict _ _ g' ⟨T, To⟩).2 ?_
    have v : ((σ₁.prod halfline).restrict ⟨T, To⟩).Smooth (σ₁.prod halfline) Subtype.val :=
      (σ₁.prod halfline).smooth_comap To.isOpenEmbedding_subtypeVal
    have w : ((σ₁.prod halfline).restrict ⟨T, To⟩).Smooth interval
        (flipTime ∘ (Prod.snd ∘ (Subtype.val : (⟨T, To⟩ : Opens (M × Collaring.Time)) → _))) :=
      Smooth.compOn fl flo ((smooth_snd σ₁ halfline).comp v) fun y => y.2
    exact ((smooth_fst σ₁ halfline).comp v).prodMk w
  have near : ∀ x ∈ D, ∃ O : Opens (M × unitInterval), (x, 1) ∈ O ∧
      (Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding).restrict O
        = (σ₁.prod interval).restrict O := by
    intro x xD
    have s2 : Continuous fun z : M × unitInterval => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have back1 : back (x, 1) = (x, 0) := by
      refine Prod.ext rfl ?_
      change Collaring.atTime (1 - (1 : ℝ)) = 0
      rw [sub_self, t0]
    have pos1 : (0 : ℝ) < ((x, (1 : unitInterval)).2 : ℝ) := zero_lt_one
    by_cases hx : x ∈ N₁
    · set O : Opens (M × unitInterval) := ⟨{z | z.1 ∈ N₁ ∧ 0 < (z.2 : ℝ) ∧ back z ∈ W},
        (N₁o.preimage continuous_fst).inter
          ((isOpen_lt continuous_const s2).inter (Wo.preimage backc))⟩ with hO
      refine ⟨O, ⟨hx, pos1, back1 ▸ W0 x⟩, ?_⟩
      have v : IsOpenEmbedding (Subtype.val : O → M × unitInterval) :=
        O.isOpen.isOpenEmbedding_subtypeVal
      have fix : h.slice 1 ∘ (Subtype.val : O → M × unitInterval) = Subtype.val := by
        funext y
        have k := hC' 1 (back y.1) y.2.2.2 (subset_closure y.2.1)
        rw [gb y.1 y.2.2.1] at k
        exact k
      change (Γ.total.comap (h.slice 1) (h.slice 1).isOpenEmbedding).comap Subtype.val v
        = (σ₁.prod interval).comap Subtype.val v
      rw [comap_comp]
      simp only [fix]
      refine comap_eq_of_eq_restrict eU v fun y => ?_
      exact ⟨NU (subset_closure (N₁N (subset_closure y.2.1))), mem_univ _⟩
    · obtain ⟨Z, Zsub, Zo, Zx⟩ := mem_nhds_iff.1
        (inter_mem (h1 x ⟨xD, hx⟩) (Wo.mem_nhds (W0 x)))
      set O : Opens (M × unitInterval) := ⟨{z | 0 < (z.2 : ℝ) ∧ back z ∈ Z},
        (isOpen_lt continuous_const s2).inter (Zo.preimage backc)⟩ with hO
      refine ⟨O, ⟨pos1, back1 ▸ Zx⟩, ?_⟩
      have inV : ∀ y ∈ O, back y ∈ V := fun y hy => (Zsub hy.2).2.1
      have val : ∀ y ∈ O, h.slice 1 y = f (back y) := by
        intro y hy
        have k : h.slice 1 (g' (back y)) = f (back y) := (Zsub hy.2).1
        rwa [gb y hy.1] at k
      refine restrict_comap_homeomorph (h.slice 1) ?_ ?_
      · have a := SmoothOn.trans (Smooth.smoothOn backs O) fs inV
        exact a.of_eqOn val
      · have img : h.slice 1 '' O ⊆ f '' V := by
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨back y, inV y hy, (val y hy).symm⟩
        have gT : MapsTo g (h.slice 1 '' O) T := by
          rintro _ ⟨y, hy, rfl⟩
          rw [val y hy, gf _ (inV y hy)]
          have k : Collaring.time (back y).2 < 1 / 2 := (Zsub hy.2).2.2
          exact lt_trans k (by norm_num)
        have a := SmoothOn.trans (gs.restrictSet img) g's gT
        refine a.of_eqOn fun w hw => ?_
        obtain ⟨y, hy, rfl⟩ := hw
        rw [(h.slice 1).symm_apply_apply]
        change y = g' (g (h.slice 1 y))
        rw [val y hy, gf _ (inV y hy), gb y hy.1]
  choose O hO eO using near
  refine ⟨⟨⋃ x : D, (O x x.2 : Set (M × unitInterval)),
    isOpen_iUnion fun x => (O x x.2).isOpen⟩, ?_, ?_⟩
  · intro z hz
    have z1 : z = (z.1, 1) := Prod.ext rfl hz.2
    rw [z1]
    exact mem_iUnion.2 ⟨⟨z.1, hz.1⟩, hO z.1 hz.1⟩
  · refine restrict_eq_of_forall fun y hy => ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact ⟨O x x.2, hx, eO x x.2⟩

end Novikov.Concordance
