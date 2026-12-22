module

public import Novikov.SmoothStructure.Handle.Bandage
public import Novikov.SmoothStructure.Handle.CornerGerm
public import Novikov.SmoothStructure.Handle.LocalPullback
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing

theorem boundary_structure_unique {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] (σ τ : DiffStructure I M) : σ.boundary = τ.boundary := by
  ext x
  obtain ⟨e, he, hx⟩ := σ.cover x
  obtain ⟨e', he', hx'⟩ := τ.cover x
  have h1 : x ∈ σ.boundary ↔ I (e x) ∈ frontier (range I) := by
    let _ := σ.chartedSpace
    exact mem_boundary_iff_of_chart hx
  have h2 : x ∈ τ.boundary ↔ I (e' x) ∈ frontier (range I) := by
    let _ := τ.chartedSpace
    exact mem_boundary_iff_of_chart hx'
  rw [h1, h2, I.isClosed_range.frontier_eq]
  exact and_congr (iff_of_true (mem_range_self _) (mem_range_self _))
    (not_congr ⟨mem_interior_range_of_chart hx hx', mem_interior_range_of_chart hx' hx⟩)

def collarProdEquiv (k : ℕ) :
    ModelEquiv ((SmoothCobordism.closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1)) where
  base := HomotopySphere.halfSpaceProdHomeomorph k
  linear := HomotopySphere.vectorProdLinearEquiv k
  comm _ := rfl

abbrev edgeSet (p : ℕ) (V : Type*) [TopologicalSpace V] [ChartedSpace (ManifoldHalfSpace p) V] :
    Set (V × unitInterval) :=
  (manifoldModel p).boundary V ×ˢ univ ∪ univ ×ˢ {0}

theorem exists_edge_neighbourhood {p : ℕ} {V : Type*} [TopologicalSpace V] [T2Space V]
    [SigmaCompactSpace V] [ChartedSpace (ManifoldHalfSpace (p + 1)) V]
    [IsManifold (manifoldModel (p + 1)) ∞ V] {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
    (ν : ModelEquiv (K.prod (𝓡∂ 1)) (manifoldModel (p + 1))) {B : Type*} [TopologicalSpace B]
    [T2Space B] [SigmaCompactSpace B] [ParacompactSpace B] [NormalSpace B] [ChartedSpace H' B]
    [IsManifold K ∞ B] (cV : B × Time → V)
    (hv : SmoothCobordism.IsSmoothOpenEmbedding (K.prod (𝓡∂ 1)) (manifoldModel (p + 1)) cV)
    (hK : IsClosed (cV '' {z | time z.2 ≤ 1 / 2}))
    (h0 : ∀ b, cV (b, atTime 0) ∈ (manifoldModel (p + 1)).boundary V)
    (hs : (manifoldModel (p + 1)).boundary V ⊆ range fun b => cV (b, atTime 0))
    (Θ : DiffStructure ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (V × unitInterval))
    (hΘ : Θ.AgreeNear (ofChartedSpace ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (V × unitInterval))
      (edgeSet (p + 1) V))
    (f : V × unitInterval ≃ₜ V × unitInterval)
    (fs : (ofChartedSpace ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (V × unitInterval)).Smooth Θ f)
    (fi : Θ.Smooth (ofChartedSpace ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (V × unitInterval))
      f.symm)
    (fe : ∀ z ∈ edgeSet (p + 1) V, f z = z) :
    ∃ F : V × unitInterval ≃ₜ V × unitInterval,
      (ofChartedSpace ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (V × unitInterval)).Smooth Θ F ∧
      Θ.Smooth (ofChartedSpace ((manifoldModel (p + 1)).prod (𝓡∂ 1)) (V × unitInterval))
        F.symm ∧
      ∃ W, IsOpen W ∧ edgeSet (p + 1) V ⊆ W ∧ EqOn F id W := by
  let J := (manifoldModel (p + 1)).prod (𝓡∂ 1)
  let S := ofChartedSpace J (V × unitInterval)
  have smoothS : ∀ h : V × unitInterval → V × unitInterval, ContMDiff J J ∞ h → S.Smooth S h :=
    fun h hh => smooth_ofChartedSpace hh
  obtain ⟨U, hEU, hU⟩ := hΘ
  have toStd : Θ.SmoothOn S id U := smoothOn_id_of_restrict_eq hU
  have ofStd : S.SmoothOn Θ id U := smoothOn_id_of_restrict_eq hU.symm
  have canon : ∀ (h : V × unitInterval → V × unitInterval) (O : Set (V × unitInterval)),
      IsOpen O → S.SmoothOn S h O → ContMDiffOn J J ∞ h O := fun h O hO hh =>
    contMDiffOn_of_smoothOn_ofChartedSpace hO hh
  have transfer : ∀ F : V × unitInterval ≃ₜ V × unitInterval, S.Smooth Θ F →
      Θ.Smooth S F.symm → (∀ z ∈ edgeSet (p + 1) V, F z = z) →
      ∃ O : Set (V × unitInterval), IsOpen O ∧ edgeSet (p + 1) V ⊆ O ∧
        ContMDiffOn J J ∞ F O ∧ ContMDiffOn J J ∞ F.symm (F '' O) ∧
        ∀ z ∈ U, F z ∈ U → z ∈ O := by
    intro F Fs Fi Fe
    have Oo : IsOpen ((U : Set (V × unitInterval)) ∩ F ⁻¹' U) :=
      U.isOpen.inter (U.isOpen.preimage F.continuous)
    refine ⟨U ∩ F ⁻¹' U, Oo, fun z hz => ⟨hEU hz, ?_⟩, ?_, ?_, fun z h1 h2 => ⟨h1, h2⟩⟩
    · rw [mem_preimage, Fe z hz]
      exact hEU hz
    · refine canon F _ Oo ?_
      have m : MapsTo F ((U : Set (V × unitInterval)) ∩ F ⁻¹' U) U := fun z hz => hz.2
      exact (smoothOn_comp_general toStd (Fs.smoothOn _) m).congr_fun fun _ _ => rfl
    · have h : S.SmoothOn S F.symm U :=
        (smoothOn_comp_general (Fi.smoothOn univ) ofStd (mapsTo_univ _ _)).congr_fun
          fun _ _ => rfl
      refine (canon F.symm U U.isOpen h).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
  have finish : ∀ F : V × unitInterval ≃ₜ V × unitInterval, S.Smooth Θ F → Θ.Smooth S F.symm →
      (∃ W, IsOpen W ∧ edgeSet (p + 1) V ⊆ W ∧ EqOn F id W) →
      ∃ F : V × unitInterval ≃ₜ V × unitInterval, S.Smooth Θ F ∧ Θ.Smooth S F.symm ∧
        ∃ W, IsOpen W ∧ edgeSet (p + 1) V ⊆ W ∧ EqOn F id W := fun F a b c => ⟨F, a, b, c⟩
  set c : V × Time → V × unitInterval := fun z => (z.1, shrink z.2) with hcc
  have cemb : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap isOpenEmbedding_shrink
  have cs' : ContMDiff (collarModel (p + 1)) J ∞ c := contMDiff_id.prodMap contMDiff_shrink
  set ci0 : V × unitInterval → V × Time := fun x => (x.1, stretchTime x.2) with hci0
  have cr : range c = univ ×ˢ {u : unitInterval | (u : ℝ) < 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨mem_univ _, shrink_lt_one _⟩
    · intro hx
      exact ⟨ci0 x, Prod.ext rfl (shrink_stretchTime hx.2)⟩
  have cis0 : ContMDiffOn J (collarModel (p + 1)) ∞ ci0 (range c) := by
    rw [cr]
    exact (contMDiff_id.contMDiffOn (s := univ)).prodMap contMDiffOn_stretchTime
  have cK : IsClosed (c '' {z | time z.2 ≤ 1}) := by
    have e : c '' {z | time z.2 ≤ 1} = {x | (x.2 : ℝ) ≤ 1 / 2} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact shrink_le_half.2 hz
      · intro hx
        have h1 : (x.2 : ℝ) < 1 := lt_of_le_of_lt hx (by norm_num)
        have e : c (ci0 x) = x := Prod.ext rfl (shrink_stretchTime h1)
        refine ⟨ci0 x, shrink_le_half.1 ?_, e⟩
        change (shrink (stretchTime x.2) : ℝ) ≤ 1 / 2
        rw [shrink_stretchTime h1]
        exact hx
    rw [e]
    exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have c0 : ∀ x : V, c (x, atTime 0) = (x, 0) := fun x => Prod.ext rfl shrink_zero
  have bot : ∀ x : V, ((x, 0) : V × unitInterval) ∈ edgeSet (p + 1) V := fun x =>
    Or.inr ⟨mem_univ _, rfl⟩
  have side : ∀ (x : V) (u : unitInterval), x ∈ (manifoldModel (p + 1)).boundary V →
      (x, u) ∈ edgeSet (p + 1) V := fun x u hx => Or.inl ⟨hx, mem_univ _⟩
  obtain ⟨O, Oo, EO, fsO, fiO, -⟩ := transfer f fs fi fe
  obtain ⟨G1, W1, G1s, G1i, W1o, W10, W1f, G1b, G1B, G1K⟩ :=
    exists_collar_extension (p := p + 1) (N := V) c cemb cs' ci0
      (fun z => Prod.ext rfl (stretchTime_shrink _)) cis0 cK f O Oo fsO fiO
      (fun x => by rw [c0]; exact EO (bot x))
      (fun x => by rw [c0]; exact fe _ (bot x))
      ((manifoldModel (p + 1)).boundary V)
      (fun x hx v => ⟨EO (side x _ hx), fe _ (side x _ hx)⟩)
  have G1e : ∀ z ∈ edgeSet (p + 1) V, G1 z = z := by
    intro z hz
    rcases hz with h | h
    · rcases lt_or_eq_of_le z.2.2.2 with hu | hu
      · have e : c (z.1, stretchTime z.2) = z := Prod.ext rfl (shrink_stretchTime hu)
        rw [← e]
        exact G1B z.1 h.1 _
      · refine G1K z ?_
        rintro ⟨w, -, e⟩
        have h1 := shrink_lt_one w.2
        have e2 : shrink w.2 = z.2 := congrArg Prod.snd e
        rw [e2, hu] at h1
        exact lt_irrefl _ h1
    · have e : c (z.1, atTime 0) = z := by
        rw [c0]
        exact Prod.ext rfl h.2.symm
      rw [← e]
      exact G1b z.1
  set f1 := G1.symm.trans f with hf1
  have f1s : S.Smooth Θ f1 := fs.comp (smoothS _ G1i)
  have f1i : Θ.Smooth S f1.symm := (smoothS _ G1s).comp fi
  have f1e : ∀ z ∈ edgeSet (p + 1) V, f1 z = z := by
    intro z hz
    change f (G1.symm z) = z
    have : G1.symm z = z := by
      conv_lhs => rw [← G1e z hz]
      exact G1.symm_apply_apply z
    rw [this, fe z hz]
  set V1 : Set (V × unitInterval) := G1 '' (c '' W1) with hV1
  have V1o : IsOpen V1 := G1.isOpenMap _ (cemb.isOpenMap _ W1o)
  have V1id : ∀ z ∈ V1, f1 z = z := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change f (G1.symm (G1 (c w))) = G1 (c w)
    rw [G1.symm_apply_apply, W1f w hw]
  have V1b : ∀ x : V, ((x, 0) : V × unitInterval) ∈ V1 := fun x =>
    ⟨(x, 0), ⟨(x, atTime 0), W10 x, c0 x⟩, G1e _ (bot x)⟩
  rcases isEmpty_or_nonempty B with hB | hB
  · refine finish f1 f1s f1i ⟨V1, V1o, fun z hz => ?_, V1id⟩
    rcases hz with h | h
    · obtain ⟨b, -⟩ := hs h.1
      exact (hB.false b).elim
    · have e : z = (z.1, 0) := Prod.ext rfl h.2
      rw [e]
      exact V1b _
  have hc : IsOpenEmbedding cV := hv.isOpenEmbedding
  have cs : ContMDiff (K.prod (𝓡∂ 1)) (manifoldModel (p + 1)) ∞ cV :=
    hv.isLocalDiffeomorph.contMDiff
  set ci : V → B × Time := Function.invFun cV with hci
  have ic : ∀ z, ci (cV z) = z := Function.leftInverse_invFun hc.injective
  have cis : ContMDiffOn (manifoldModel (p + 1)) (K.prod (𝓡∂ 1)) ∞ ci (range cV) :=
    contMDiffOn_invFun_of_isSmoothOpenEmbedding hv
  set I3 := K.prod (𝓡∂ 1) with hI3
  set N := B × unitInterval with hN
  set E0 : DiffStructure I3 N := ofChartedSpace I3 N with hE0
  set E1 := E0.changeModel ν with hE1
  have E_of := smooth_id_changeModel E0 ν
  let _ : ChartedSpace (ManifoldHalfSpace (p + 1)) N := E1.chartedSpace
  have : IsManifold (manifoldModel (p + 1)) ∞ N := E1.isManifold
  have toCanon' : ContMDiff (manifoldModel (p + 1)) I3 ∞ (fun x : N => x) :=
    contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted_target E1 isOpen_univ
      (E_of.2.smoothOn univ))
  have ofCanon' : ContMDiff I3 (manifoldModel (p + 1)) ∞ (fun x : N => x) :=
    contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted E1 isOpen_univ
      (E_of.1.smoothOn univ))
  set c' : N × Time → V × unitInterval := fun z => (cV (z.1.1, half z.2), z.1.2) with hc'
  have c'emb : IsOpenEmbedding c' := by
    let e : N × Time ≃ₜ (B × Time) × unitInterval :=
      { toFun := fun z => ((z.1.1, z.2), z.1.2)
        invFun := fun y => ((y.1.1, y.2), y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            (continuous_snd.comp continuous_fst)
        continuous_invFun :=
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
            (continuous_snd.comp continuous_fst) }
    exact ((hc.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_half)).prodMap
      IsOpenEmbedding.id).comp e.isOpenEmbedding
  have c's : ContMDiff (collarModel (p + 1)) J ∞ c' := by
    have h : ContMDiff (I3.prod (𝓡∂ 1)) J ∞ c' := by
      have p1 : ContMDiff (I3.prod (𝓡∂ 1)) K ∞ (fun z : N × Time => z.1.1) := contMDiff_fst.fst
      have p3 : ContMDiff (I3.prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun z : N × Time => z.1.2) :=
        contMDiff_fst.snd
      have p4 : ContMDiff (I3.prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun z : N × Time => half z.2) :=
        contMDiff_half.comp contMDiff_snd
      exact (cs.comp (p1.prodMk p4)).prodMk p3
    exact h.comp (toCanon'.prodMap contMDiff_id)
  set ci' : V × unitInterval → N × Time :=
    fun y => (((ci y.1).1, y.2), stretchTime (time (ci y.1).2)) with hci'
  have ic' : ∀ z, ci' (c' z) = z := fun z => by
    have e : ci (cV (z.1.1, half z.2)) = (z.1.1, half z.2) := ic _
    change (((ci (cV (z.1.1, half z.2))).1, z.1.2),
      stretchTime (time (ci (cV (z.1.1, half z.2))).2)) = z
    rw [e]
    exact Prod.ext rfl (stretch_half z.2)
  have c'r : ∀ y ∈ range c', y.1 ∈ range cV ∧ time (ci y.1).2 < 1 := by
    rintro _ ⟨z, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    change time (ci (cV (z.1.1, half z.2))).2 < 1
    rw [ic]
    exact time_half_lt_one _
  have c'is : ContMDiffOn J (collarModel (p + 1)) ∞ ci' (range c') := by
    have h : ContMDiffOn J (I3.prod (𝓡∂ 1)) ∞ ci' (range c') := by
      have q1 : ContMDiffOn J I3 ∞ (fun y : V × unitInterval => ci y.1) (range c') :=
        cis.comp contMDiff_fst.contMDiffOn fun y hy => (c'r y hy).1
      have q3 : ContMDiffOn J (𝓡∂ 1) ∞ (fun y : V × unitInterval => y.2) (range c') :=
        contMDiff_snd.contMDiffOn
      have q4 : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ (fun y : V × unitInterval => time (ci y.1).2)
          (range c') := contMDiff_time.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn q1)
      have q5 : ContMDiffOn J (𝓡∂ 1) ∞
          (fun y : V × unitInterval => stretchTime (time (ci y.1).2)) (range c') := by
        have d : ContMDiffOn J 𝓘(ℝ, ℝ) ∞
            (fun y : V × unitInterval => time (ci y.1).2 / (1 - time (ci y.1).2)) (range c') :=
          q4.div₀ (contMDiffOn_const.sub q4) fun y hy => (sub_pos.2 (c'r y hy).2).ne'
        exact contMDiffOn_atTime.comp d fun y hy =>
          div_nonneg (time_nonneg _) (sub_pos.2 (c'r y hy).2).le
      exact ((contMDiff_fst.comp_contMDiffOn q1).prodMk q3).prodMk q5
    exact (ofCanon'.prodMap contMDiff_id).comp_contMDiffOn h
  have c'K : IsClosed (c' '' {z | time z.2 ≤ 1}) := by
    have e : c' '' {z | time z.2 ≤ 1} = Prod.fst ⁻¹' (cV '' {z | time z.2 ≤ 1 / 2}) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(z.1.1, half z.2), ?_, rfl⟩
        change time (half z.2) ≤ 1 / 2
        exact time_half_le.2 hz
      · rintro ⟨⟨b, w⟩, hw, e⟩
        have h1 : time w < 1 := lt_of_le_of_lt hw (by norm_num)
        have hv : half (stretchTime (time w)) = w := half_stretch h1
        refine ⟨((b, y.2), stretchTime (time w)), ?_, ?_⟩
        · refine time_half_le.1 ?_
          change time (half (stretchTime (time w))) ≤ 1 / 2
          rw [hv]
          exact hw
        · change (cV (b, half (stretchTime (time w))), y.2) = y
          rw [hv, e]
    rw [e]
    exact hK.preimage continuous_fst
  obtain ⟨O', O'o, EO', fsO', fiO', UO'⟩ := transfer f1 f1s f1i f1e
  have c'0 : ∀ x : N, c' (x, atTime 0) = (cV (x.1, atTime 0), x.2) := fun x => by
    change (cV (x.1, half (atTime 0)), x.2) = _
    rw [half_zero]
  have c'0E : ∀ x : N, c' (x, atTime 0) ∈ edgeSet (p + 1) V := fun x => by
    rw [c'0]
    exact side _ _ (h0 _)
  set Q : Set (V × unitInterval) := V1 ∩ U with hQ
  have Qo : IsOpen Q := V1o.inter U.isOpen
  set F3 : B × ℝ × ℝ → V × unitInterval :=
    fun q => (cV (q.1, atTime q.2.2), projIcc 0 1 zero_le_one q.2.1) with hF3
  have F3c : Continuous F3 :=
    (hc.continuous.comp (continuous_fst.prodMk
      (continuous_atTime.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_projIcc.comp (continuous_fst.comp continuous_snd))
  set tε : B → Set ℝ := fun x => {e | 0 < e ∧ ∀ r ∈ Icc (0 : ℝ) 1,
    ∀ s ∈ Icc (0 : ℝ) e, F3 (x, s, r) ∈ Q} with htε
  have tc : ∀ x, Convex ℝ (tε x) := fun x => Set.OrdConnected.convex
    ⟨fun a ha b hb d hd => ⟨ha.1.trans_le hd.1, fun r hr s hs =>
      hb.2 r hr s ⟨hs.1, hs.2.trans hd.2⟩⟩⟩
  have tl : ∀ x₀, ∃ e : ℝ, ∀ᶠ x in 𝓝 x₀, e ∈ tε x := by
    intro x₀
    have ev : ∀ᶠ q : B × ℝ in 𝓝 (x₀, 0), ∀ r ∈ Icc (0 : ℝ) 1, F3 (q.1, q.2, r) ∈ Q := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
      have m : F3 (x₀, 0, r) ∈ Q := by
        have e : F3 (x₀, 0, r) = (cV (x₀, atTime r), 0) := by
          change (_, projIcc (0 : ℝ) 1 zero_le_one 0) = _
          rw [projIcc_left]
          rfl
        rw [e]
        exact ⟨V1b _, hEU (bot _)⟩
      have g : Continuous fun q : (B × ℝ) × ℝ => F3 (q.1.1, q.1.2, q.2) :=
        F3c.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      exact (g.tendsto ((x₀, 0), r)).eventually (Qo.mem_nhds m)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 ev
    obtain ⟨η, hη, hηv⟩ := Metric.mem_nhds_iff.1 hv
    refine ⟨η / 2, Filter.eventually_of_mem hu fun x hx => ⟨half_pos hη, fun r hr s hs => ?_⟩⟩
    have sv : s ∈ v := by
      refine hηv ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (half_lt_self hη)
    have m : (x, s) ∈ u ×ˢ v := ⟨hx, sv⟩
    exact huv m r hr
  obtain ⟨ε, hε⟩ := exists_continuous_forall_mem_convex_of_local_const tc tl
  set B' : Set N := {x | (x.2 : ℝ) ≤ ε x.1} with hB'
  have inQ : ∀ x ∈ B', ∀ v, c' (x, v) ∈ Q := by
    intro x hx v
    have h := (hε x.1).2 (shrink v) ⟨(shrink v).2.1, (shrink v).2.2⟩ x.2 ⟨x.2.2.1, hx⟩
    have e : F3 (x.1, (x.2 : ℝ), (shrink v : ℝ)) = c' (x, v) := by
      change (_, projIcc (0 : ℝ) 1 zero_le_one (x.2 : ℝ)) = _
      rw [projIcc_val]
      rfl
    rwa [e] at h
  obtain ⟨G2, W2, G2s, G2i, W2o, W20, W2f, G2b, G2B, G2K⟩ :=
    exists_collar_extension (p := p + 1) (N := N) c' c'emb c's ci' ic' c'is c'K f1 O' O'o
      fsO' fiO' (fun x => EO' (c'0E x)) (fun x => f1e _ (c'0E x)) B'
      (fun x hx v => by
        have h := inQ x hx v
        have e : f1 (c' (x, v)) = c' (x, v) := V1id _ h.1
        refine ⟨UO' _ h.2 ?_, e⟩
        rw [e]
        exact h.2)
  set f2 := G2.symm.trans f1 with hf2
  have f2s : S.Smooth Θ f2 := f1s.comp (smoothS _ G2i)
  have f2i : Θ.Smooth S f2.symm := (smoothS _ G2s).comp f1i
  set T : Set (V × unitInterval) :=
    (c' '' {z | time z.2 ≤ 1})ᶜ ∪ c' '' {z | (z.1.2 : ℝ) < ε z.1.1} with hT
  have To : IsOpen T := c'K.isOpen_compl.union (c'emb.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    (ε.continuous.comp (continuous_fst.comp continuous_fst))))
  have GT : ∀ z ∈ T, G2 z = z := by
    rintro z (h | ⟨w, hw, rfl⟩)
    · exact G2K z h
    · have h : (w.1.2 : ℝ) < ε w.1.1 := hw
      exact G2B w.1 (show w.1 ∈ B' from le_of_lt h) w.2
  refine finish f2 f2s f2i ⟨(V1 ∩ T) ∪ G2 '' (c' '' W2),
    (V1o.inter To).union (G2.isOpenMap _ (c'emb.isOpenMap _ W2o)), fun z hz => ?_, ?_⟩
  · rcases hz with h | h
    · obtain ⟨b, hb⟩ := hs h.1
      set x : N := (b, z.2) with hx
      have e : c' (x, atTime 0) = z := by
        rw [c'0]
        exact Prod.ext hb rfl
      refine Or.inr ⟨c' (x, atTime 0), ⟨(x, atTime 0), W20 x, rfl⟩, ?_⟩
      rw [G2b, e]
    · have e : z = (z.1, 0) := Prod.ext rfl h.2
      have v1 : z ∈ V1 := by
        rw [e]
        exact V1b _
      refine Or.inl ⟨v1, ?_⟩
      by_cases hz : z ∈ c' '' {z | time z.2 ≤ 1}
      · obtain ⟨w, -, hw⟩ := hz
        refine Or.inr ⟨w, ?_, hw⟩
        have u0 : w.1.2 = 0 := (congrArg Prod.snd hw).trans h.2
        change (w.1.2 : ℝ) < ε w.1.1
        rw [u0]
        exact (hε w.1.1).1
      · exact Or.inl hz
  · rintro z (⟨hz, hzT⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · change f1 (G2.symm z) = z
      have : G2.symm z = z := by
        conv_lhs => rw [← GT z hzT]
        exact G2.symm_apply_apply z
      rw [this, V1id z hz]
    · change f1 (G2.symm (G2 (c' w))) = G2 (c' w)
      rw [G2.symm_apply_apply, W2f w hw]

theorem exists_chart_data_of_std {p : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace p) V] [IsManifold (manifoldModel p) ∞ V]
    (Θ : DiffStructure ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval))
    {U : Opens (V × unitInterval)}
    (hU : Θ.restrict U
      = (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)).restrict U)
    (ρ : DiffStructure (manifoldModel p) V) {W : Opens V}
    (hW : ρ.restrict W = (ofChartedSpace (manifoldModel p) V).restrict W) {x : V} (xW : x ∈ W)
    (ε : unitInterval) (hε : ε = 0 ∨ ε = 1) (hx : (x, ε) ∈ U) :
    ∃ c ∈ Θ.atlas, ∃ d ∈ ρ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, (w, ε) ∈ c.source ∧ c (w, ε) = (d w, atTime 0) := by
  set d0 := chartAt (ManifoldHalfSpace p) x with hd0
  set e := chartAt (EuclideanHalfSpace 1) ε with he
  have ee : ε ∈ e.source := mem_chart_source _ _
  have ev : e ε = atTime 0 := by
    rcases hε with rfl | rfl
    · have h : e = IccLeftChart (0 : ℝ) 1 := by
        rw [he]
        exact ite_eq_left (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
      rw [h, atTime]
      refine Subtype.ext ?_
      ext i
      change ((0 : unitInterval) : ℝ) - 0 = max 0 0
      norm_num
    · have h : e = IccRightChart (0 : ℝ) 1 := by
        rw [he]
        exact ite_eq_right (show ¬((1 : unitInterval) : ℝ) < 1 by norm_num)
      rw [h, atTime]
      refine Subtype.ext ?_
      ext i
      change (1 : ℝ) - ((1 : unitInterval) : ℝ) = max 0 0
      norm_num
  have m : d0.prod e ∈ (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1))
      (V × unitInterval)).atlas :=
    IsManifold.mem_maximalAtlas_prod (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas ε)
  have cm := mem_atlas_of_agree _ _ hU m
  have dm : d0.restr W ∈ ρ.atlas := mem_atlas_of_agree _ _ hW
    (show d0 ∈ (ofChartedSpace (manifoldModel p) V).atlas from IsManifold.chart_mem_maximalAtlas x)
  have O : IsOpen {w : V | (w, ε) ∈ U} := U.isOpen.preimage (continuous_id.prodMk continuous_const)
  refine ⟨_, cm, _, ρ.restr_mem_atlas dm O, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ O,
      OpenPartialHomeomorph.restr_source' _ _ W.isOpen]
    exact ⟨⟨mem_chart_source _ x, xW⟩, hx⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ O,
      OpenPartialHomeomorph.restr_source' _ _ W.isOpen] at hw
    refine ⟨?_, Prod.ext rfl ev⟩
    rw [OpenPartialHomeomorph.restr_source' _ _ U.isOpen]
    exact ⟨⟨hw.1.1, ee⟩, hw.2⟩

theorem exists_std_near_boundary {p : ℕ} {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace p) V] [IsManifold (manifoldModel p) ∞ V]
    (σ : DiffStructure (manifoldModel p) V)
    (Γ : (ofChartedSpace (manifoldModel p) V).Concordance σ)
    (hΓ : Γ.total.AgreeNear
      (ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval)) (edgeSet p V))
    {x : V} (hx : x ∈ (manifoldModel p).boundary V) :
    ∃ W : Opens V, x ∈ W ∧ σ.restrict W = (ofChartedSpace (manifoldModel p) V).restrict W := by
  obtain ⟨U, hEU, hU⟩ := hΓ
  set S := ofChartedSpace ((manifoldModel p).prod (𝓡∂ 1)) (V × unitInterval) with hS
  have toStd : Γ.total.SmoothOn S id U := smoothOn_id_of_restrict_eq hU
  have ofStd : S.SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
  set s : V → V × unitInterval := fun w => (w, 1) with hs
  have sc : Continuous s := continuous_id.prodMk continuous_const
  set W : Opens V := ⟨s ⁻¹' U, U.isOpen.preimage sc⟩ with hW
  have xW : x ∈ W := hEU (Or.inl ⟨hx, mem_univ _⟩)
  have sσ : σ.Smooth Γ.total s := by
    let _ := σ.chartedSpace
    let _ := Γ.total.chartedSpace
    exact Γ.slice_one.1
  have fst' : S.Smooth (ofChartedSpace (manifoldModel p) V) Prod.fst :=
    smooth_ofChartedSpace contMDiff_fst
  have a : σ.SmoothOn (ofChartedSpace (manifoldModel p) V) id W := by
    have m : MapsTo s W U := fun _ h => h
    have b : σ.SmoothOn S s W :=
      (smoothOn_comp_general toStd (sσ.smoothOn (W : Set V)) m).congr_fun fun _ _ => rfl
    exact (fst'.comp_smoothOn b).congr_fun fun _ _ => rfl
  have s1 : (ofChartedSpace (manifoldModel p) V).Smooth S s :=
    smooth_ofChartedSpace (contMDiff_id.prodMk contMDiff_const)
  have k : (ofChartedSpace (manifoldModel p) V).SmoothOn Γ.total s (id '' (W : Set V)) := by
    rw [image_id]
    have m : MapsTo s W U := fun _ h => h
    exact (smoothOn_comp_general ofStd (s1.smoothOn (W : Set V)) m).congr_fun fun _ _ => rfl
  have b : (ofChartedSpace (manifoldModel p) V).SmoothOn σ id W :=
    smoothOn_of_immersive_factor σ (ofChartedSpace (manifoldModel p) V) Γ.total W.isOpen W.isOpen a
      continuousOn_id (mapsTo_id _) (fun _ _ => rfl) Γ.slice_one.2 k
      (by rw [image_id]; exact W.isOpen) (fun _ _ => rfl)
  exact ⟨W, xW, restrict_eq_of_smoothOn_id a b⟩


theorem exists_top_data_interior {k : ℕ} (hk : 0 < k) {V : Type} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) V] [IsManifold (manifoldModel (k + 1)) ∞ V]
    (σ : DiffStructure (manifoldModel (k + 1)) V)
    (Γ : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance σ) {x : V}
    (hx : x ∉ (manifoldModel (k + 1)).boundary V) :
    ∃ c ∈ Γ.total.atlas, ∃ d ∈ σ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, (w, (1 : unitInterval)) ∈ c.source ∧ c (w, 1) = (d w, atTime 0) := by
  let d0 := chartAt (ManifoldHalfSpace (k + 1)) x
  let I1 := manifoldModel (k + 1)
  set u0 := I1 (d0 x) with hu0
  have pos : 0 < u0 (zeroIndex (Nat.succ_pos k)) := by
    have h : u0 ∈ interior (range I1) := by
      by_contra h
      refine hx ?_
      change I1 (d0 x) ∈ frontier (range I1)
      rw [I1.isClosed_range.frontier_eq]
      exact ⟨mem_range_self _, h⟩
    exact (mem_interior_range_manifoldModel (Nat.succ_pos k) _).1 h
  set G : Set (Fin (k + 1) → ℝ) := {u | 0 < u (zeroIndex (Nat.succ_pos k))} ∩
    I1.symm ⁻¹' d0.target with hG
  have Go : IsOpen G := (isOpen_lt continuous_const (continuous_apply _)).inter
    (d0.open_target.preimage I1.continuous_symm)
  have u0G : u0 ∈ G := by
    refine ⟨pos, ?_⟩
    rw [mem_preimage, hu0, I1.left_inv]
    exact d0.map_source (mem_chart_source _ x)
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 Go u0 u0G
  set μ := lineEquiv k hk with hμ
  set m0 : Fin k → ℝ := Fin.init u0 with hm0
  set s0 : ℝ := u0 (Fin.last k) with hs0
  set L : (Fin k → ℝ) × ℝ → (Fin (k + 1) → ℝ) := fun p => Fin.snoc p.1 p.2 with hL
  have Lc : ContDiff ℝ ∞ L := μ.linear.contDiff
  have LG : ∀ a s, dist a m0 < δ → dist s s0 < δ → L (a, s) ∈ G := by
    intro a s ha hs
    refine hδ ((dist_pi_lt_iff δ0).2 fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change dist ((Fin.snoc a s : Fin (k + 1) → ℝ) (Fin.last k)) (u0 (Fin.last k)) < δ
      rw [Fin.snoc_last]
      exact hs
    · change dist ((Fin.snoc a s : Fin (k + 1) → ℝ) j.castSucc) (u0 j.castSucc) < δ
      rw [Fin.snoc_castSucc]
      exact ((dist_pi_lt_iff δ0).1 ha) j
  set M : Opens (ManifoldHalfSpace k) := ⟨{m | dist m.1 m0 < δ ∧ 0 < m.1 ⟨0, hk⟩},
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val))⟩ with hM
  set h : ℝ → ℝ := fun r => s0 + 2 * δ / Real.pi * Real.arctan r with hh
  have pi0 := Real.pi_pos
  have hd : ∀ r, dist (h r) s0 < δ := by
    intro r
    have b : |Real.arctan r| < Real.pi / 2 := abs_lt.2
      ⟨Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r⟩
    have c : 0 < 2 * δ / Real.pi := by positivity
    have e : 2 * δ / Real.pi * (Real.pi / 2) = δ := by
      field_simp
    rw [Real.dist_eq, hh]
    simp only [add_sub_cancel_left]
    rw [abs_mul, abs_of_pos c]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left b c) e
  set F : M × ℝ → Fin (k + 1) → ℝ := fun p => L (p.1.1.1, h p.2) with hF
  have FG : ∀ p, F p ∈ G := fun p => LG _ _ p.1.2.1 (hd p.2)
  have Fr : ∀ p, I1 (I1.symm (F p)) = F p := fun p => by
    refine I1.right_inv ?_
    exact interior_subset ((mem_interior_range_manifoldModel (Nat.succ_pos k) _).2 (FG p).1)
  set ψ : M × ℝ → V := fun p => d0.symm (I1.symm (F p)) with hψ
  set O : Set V := {v | v ∈ d0.source ∧ dist (Fin.init (I1 (d0 v))) m0 < δ ∧
    dist (I1 (d0 v) (Fin.last k)) s0 < δ ∧ 0 < I1 (d0 v) (zeroIndex (Nat.succ_pos k))} with hO
  have Ic : ContinuousOn (fun v => I1 (d0 v)) d0.source :=
    I1.continuous.comp_continuousOn d0.continuousOn
  have Oo : IsOpen O := by
    have o : IsOpen {u : Fin (k + 1) → ℝ | dist (Fin.init u) m0 < δ ∧
        dist (u (Fin.last k)) s0 < δ ∧ 0 < u (zeroIndex (Nat.succ_pos k))} := by
      refine (isOpen_lt (Continuous.dist ?_ continuous_const) continuous_const).inter
        ((isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const).inter
          (isOpen_lt continuous_const (continuous_apply _)))
      exact continuous_pi fun i => continuous_apply i.castSucc
    exact Ic.isOpen_inter_preimage d0.open_source o
  have init0 : ∀ u : Fin (k + 1) → ℝ, 0 < u (zeroIndex (Nat.succ_pos k)) →
      0 < Fin.init u ⟨0, hk⟩ := fun u hu => hu
  set back : V → Fin k → ℝ := fun v => Fin.init (I1 (d0 v)) with hback
  set time' : V → ℝ := fun v =>
    Real.tan (Real.pi / (2 * δ) * (I1 (d0 v) (Fin.last k) - s0)) with htime
  have mk : ∀ v ∈ O, ∀ i : Fin k, i.val = 0 → 0 ≤ back v i := by
    intro v hv i hi
    have e : i = ⟨0, hk⟩ := Fin.ext hi
    rw [e]
    exact (init0 _ hv.2.2.2).le
  have inO : ∀ v ∈ O, ∀ (w : ∀ i : Fin k, i.val = 0 → 0 ≤ back v i),
      (⟨back v, w⟩ : ManifoldHalfSpace k) ∈ M := fun v hv _ => ⟨hv.2.1, init0 _ hv.2.2.2⟩
  classical
  have Mne : (⟨m0, fun i hi => by
      have e : i = ⟨0, hk⟩ := Fin.ext hi
      rw [e]
      exact (init0 _ pos).le⟩ : ManifoldHalfSpace k) ∈ M :=
    ⟨by rw [dist_self]; exact δ0, init0 _ pos⟩
  set m1 : M := ⟨_, Mne⟩ with hm1
  set ψi : V → M × ℝ := fun v => if hv : v ∈ O then
    (⟨⟨back v, mk v hv⟩, inO v hv _⟩, time' v) else (m1, 0) with hψi
  have FO : ∀ p, ψ p ∈ d0.source ∧ I1 (d0 (ψ p)) = F p := by
    intro p
    have t : I1.symm (F p) ∈ d0.target := (FG p).2
    refine ⟨d0.map_target t, ?_⟩
    change I1 (d0 (d0.symm (I1.symm (F p)))) = F p
    rw [d0.right_inv t, Fr]
  have Fi : ∀ p, Fin.init (F p) = p.1.1.1 := fun p => Fin.init_snoc (α := fun _ => ℝ) _ _
  have Fl : ∀ p, F p (Fin.last k) = h p.2 := fun p => Fin.snoc_last (α := fun _ => ℝ) _ _
  have mapO : ∀ p, ψ p ∈ O := by
    intro p
    refine ⟨(FO p).1, ?_, ?_, ?_⟩
    · rw [(FO p).2, Fi]
      exact p.1.2.1
    · rw [(FO p).2, Fl]
      exact hd _
    · rw [(FO p).2]
      exact (FG p).1
  have left : ∀ p, ψi (ψ p) = p := by
    intro p
    rw [hψi]
    simp only [dite_eq_left (mapO p)]
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
    · change Fin.init (I1 (d0 (ψ p))) = p.1.1.1
      rw [(FO p).2, Fi]
    · change Real.tan (Real.pi / (2 * δ) * (I1 (d0 (ψ p)) (Fin.last k) - s0)) = p.2
      rw [(FO p).2, Fl, hh]
      have e : Real.pi / (2 * δ) * (s0 + 2 * δ / Real.pi * Real.arctan p.2 - s0)
          = Real.arctan p.2 := by
        field_simp
        ring
      rw [e, Real.tan_arctan]
  have bnd : ∀ v ∈ O, -(Real.pi / 2) < Real.pi / (2 * δ) * (I1 (d0 v) (Fin.last k) - s0) ∧
      Real.pi / (2 * δ) * (I1 (d0 v) (Fin.last k) - s0) < Real.pi / 2 := by
    intro v hv
    have b := hv.2.2.1
    rw [Real.dist_eq] at b
    have c : 0 < Real.pi / (2 * δ) := by positivity
    have e : Real.pi / (2 * δ) * δ = Real.pi / 2 := by
      field_simp
    have := mul_lt_mul_of_pos_left b c
    rw [e] at this
    refine abs_lt.1 ?_
    rwa [abs_mul, abs_of_pos c]
  have right : ∀ v ∈ O, ψ (ψi v) = v := by
    intro v hv
    rw [hψi]
    simp only [dite_eq_left hv]
    have e : F (⟨⟨back v, mk v hv⟩, inO v hv _⟩, time' v) = I1 (d0 v) := by
      have t : h (time' v) = I1 (d0 v) (Fin.last k) := by
        change s0 + 2 * δ / Real.pi * Real.arctan (Real.tan
          (Real.pi / (2 * δ) * (I1 (d0 v) (Fin.last k) - s0))) = _
        rw [Real.arctan_tan (bnd v hv).1 (bnd v hv).2]
        field_simp
        ring
      change Fin.snoc (Fin.init (I1 (d0 v))) (h (time' v)) = I1 (d0 v)
      rw [t]
      exact Fin.snoc_init_self (α := fun _ => ℝ) _
    change d0.symm (I1.symm (F _)) = v
    rw [e, I1.left_inv, d0.left_inv hv.1]
  have valM : ContMDiff (manifoldModel k) 𝓘(ℝ, Fin k → ℝ) ∞ (fun m : M => m.1.1) :=
    (manifoldModel k).contMDiff.comp contMDiff_subtype_val
  have Fs : ContMDiff (lineModel k) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ F := by
    have hs : ContDiff ℝ ∞ h :=
      contDiff_const.add (contDiff_const.mul Real.contDiff_arctan)
    have p : ContMDiff (lineModel k) 𝓘(ℝ, (Fin k → ℝ) × ℝ) ∞
        (fun p : M × ℝ => (p.1.1.1, h p.2)) :=
      (valM.comp contMDiff_fst).prodMk_space (hs.contMDiff.comp contMDiff_snd)
    exact Lc.contMDiff.comp p
  have ψs : ContMDiff (lineModel k) I1 ∞ ψ := by
    have a : ContMDiff (lineModel k) I1 ∞ (fun p => I1.symm (F p)) := by
      refine contMDiffOn_univ.1 (I1.contMDiffOn_symm.comp Fs.contMDiffOn fun p _ => ?_)
      exact show F p ∈ range I1 from interior_subset (s := range I1)
        ((mem_interior_range_manifoldModel (Nat.succ_pos k) _).2 (FG p).1)
    refine contMDiffOn_univ.1 ((contMDiffOn_chart_symm (x := x)).comp a.contMDiffOn fun p _ => ?_)
    exact (FG p).2
  have Ids : ContMDiffOn I1 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (fun v => I1 (d0 v)) O := by
    refine I1.contMDiff.comp_contMDiffOn ?_
    exact (contMDiffOn_chart (x := x)).mono fun v hv => hv.1
  have ψis : ContMDiffOn I1 (lineModel k) ∞ ψi O := by
    have a : ContMDiffOn I1 (manifoldModel k) ∞ (fun v => (ψi v).1) O := by
      intro v hv
      have c : ContMDiffOn I1 𝓘(ℝ, Fin k → ℝ) ∞ back O := by
        have l : ContDiff ℝ ∞ (fun u : Fin (k + 1) → ℝ => Fin.init u) :=
          contDiff_pi' fun i => contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ) i.castSucc
        exact l.contMDiff.comp_contMDiffOn Ids
      have j : ContMDiffOn I1 (manifoldModel k) ∞ (fun v => (manifoldModel k).symm (back v)) O := by
        refine (manifoldModel k).contMDiffOn_symm.comp c fun w hw => ?_
        exact ⟨⟨back w, mk w hw⟩, rfl⟩
      have q : ∀ w ∈ O, ((ψi w).1).1 = (manifoldModel k).symm (back w) := by
        intro w hw
        have e : (manifoldModel k).symm (back w) = ⟨back w, mk w hw⟩ :=
          (manifoldModel k).left_inv ⟨back w, mk w hw⟩
        rw [e, hψi]
        simp only [dite_eq_left hw]
      have jc : ContinuousOn (fun v => (ψi v).1) O :=
        continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2
          ((continuousOn_iff_continuous_domRestrict.1 j.continuousOn).congr fun w =>
            (q w.1 w.2).symm))
      refine contMDiffWithinAt_iff_target.2 ⟨jc v hv, ?_⟩
      have t : ContMDiffOn I1 𝓘(ℝ, Fin k → ℝ) ∞
          (fun w => manifoldModel k ((ψi w).1).1) O := by
        refine c.congr fun w hw => ?_
        rw [q w hw]
        exact (manifoldModel k).right_inv ⟨⟨back w, mk w hw⟩, rfl⟩
      exact t v hv
    have b : ContMDiffOn I1 𝓘(ℝ, ℝ) ∞ (fun v => (ψi v).2) O := by
      have c : ContMDiffOn I1 𝓘(ℝ, ℝ) ∞ time' O := by
        intro v hv
        have l : ContDiffAt ℝ ∞ (fun t => Real.tan (Real.pi / (2 * δ) * (t - s0)))
            (I1 (d0 v) (Fin.last k)) := by
          refine ContDiffAt.comp (I1 (d0 v) (Fin.last k))
            (f := fun t => Real.pi / (2 * δ) * (t - s0)) (Real.contDiffAt_tan.2 ?_)
            (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
          exact (Real.cos_pos_of_mem_Ioo ⟨(bnd v hv).1, (bnd v hv).2⟩).ne'
        have e : ContMDiffWithinAt I1 𝓘(ℝ, ℝ) ∞ (fun v => I1 (d0 v) (Fin.last k)) O v :=
          ((contDiff_apply ℝ (fun _ : Fin (k + 1) => ℝ)
            (Fin.last k)).contMDiff.comp_contMDiffOn Ids) v hv
        exact ContMDiffAt.comp_contMDiffWithinAt (I' := 𝓘(ℝ, ℝ))
          (g := fun t => Real.tan (Real.pi / (2 * δ) * (t - s0))) v l.contMDiffAt e
      refine c.congr fun w hw => ?_
      rw [hψi]
      simp only [dite_eq_left hw]
    exact a.prodMk b
  set e : OpenPartialHomeomorph (M × ℝ) V :=
    { toFun := ψ
      invFun := ψi
      source := univ
      target := O
      map_source' := fun p _ => mapO p
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun p _ => left p
      right_inv' := right
      open_source := isOpen_univ
      open_target := Oo
      continuousOn_toFun := ψs.continuous.continuousOn
      continuousOn_invFun := ψis.continuousOn } with he
  have ψe : IsOpenEmbedding ψ := e.isOpenEmbedding rfl
  have xO : x ∈ O := by
    refine ⟨mem_chart_source _ x, ?_, ?_, pos⟩
    · change dist (Fin.init u0) m0 < δ
      rw [dist_self]
      exact δ0
    · change dist (u0 (Fin.last k)) s0 < δ
      rw [dist_self]
      exact δ0
  let S := ofChartedSpace I1 V
  let D := ofChartedSpace (lineModel k) (M × ℝ)
  have pull : D.changeModel μ = S.comapLocal ψ ψe.isLocalHomeomorph := by
    refine eq_comapLocal_of_smooth _ ((smooth_ofChartedSpace ψs).comp
      (smooth_id_changeModel D μ).2) fun p => ?_
    refine ⟨O, ψi, Oo, mapO p, ?_, Filter.Eventually.of_forall left⟩
    have a : S.SmoothOn D ψi O := smoothOn_ofChartedSpace_general ψis Oo
    exact (smooth_id_changeModel D μ).1.comp_smoothOn a
  have Fe : IsOpenEmbedding (Prod.map ψ (id : unitInterval → unitInterval)) :=
    ψe.prodMap IsOpenEmbedding.id
  let Γψ := Γ.comapLocal ψe.isLocalHomeomorph Fe.isLocalHomeomorph
  let σψ := σ.comapLocal ψ ψe.isLocalHomeomorph
  set ν := μ.prodRight (𝓡∂ 1) with hν
  have corners : (Γψ.total.changeModel ν.symm).HasProductCorners D.boundary interval.boundary := by
    have b : D.boundary = (S.comapLocal ψ ψe.isLocalHomeomorph).boundary := by
      rw [← pull, boundary_changeModel]
    rw [b]
    exact hasProductCorners_changeModel Γψ.corners μ.symm ν.symm fun _ => rfl
  have z0 : D.IsSliceOf (Γψ.total.changeModel ν.symm) 0 := by
    have a : (D.changeModel μ).IsSliceOf Γψ.total 0 := by
      rw [pull]
      exact Γψ.slice_zero
    have b := a.changeModel μ.symm ν.symm
    rwa [changeModel_symm] at b
  set Γ' : (stdLine k M).Concordance (σψ.changeModel μ.symm) :=
    { total := Γψ.total.changeModel ν.symm
      corners := corners
      slice_zero := z0
      slice_one := Γψ.slice_one.changeModel μ.symm ν.symm } with hΓ'
  have inner : m1 ∈ euclideanPart k M := by
    refine (mem_euclideanPart_iff (q := k) (M := M) m1).2 fun hb => ?_
    change manifoldModel k (chartAt (ManifoldHalfSpace k) m1 m1)
      ∈ frontier (range (manifoldModel k)) at hb
    rw [(manifoldModel k).isClosed_range.frontier_eq] at hb
    exact hb.2 ((mem_interior_range_manifoldModel hk _).2 (init0 _ pos))
  set p0 : M × ℝ := ψi x with hp0
  have p01 : p0 = (m1, 0) := by
    have e : ψ (m1, 0) = x := by
      have a : F (m1, 0) = u0 := by
        have t : h 0 = s0 := by
          rw [hh]
          simp only [Real.arctan_zero, mul_zero, add_zero]
        change Fin.snoc m0 (h 0) = u0
        rw [t]
        exact Fin.snoc_init_self (α := fun _ => ℝ) _
      change d0.symm (I1.symm (F (m1, 0))) = x
      rw [a, hu0, I1.left_inv, d0.left_inv (mem_chart_source _ x)]
    rw [hp0, ← e, left]
  have ψp0 : ψ p0 = x := right x xO
  obtain ⟨c', ⟨c0, hc0, rfl⟩, d', ⟨d1, hd1, rfl⟩, pd, data⟩ :=
    exists_topData_interior hk (σψ.changeModel μ.symm) Γ' p0 (by rw [p01]; exact inner)
  have z1 := (data p0 pd).1
  have hc0' : c0 ∈ (Γ.total.comapLocal (Prod.map ψ id) Fe.isLocalHomeomorph).atlas := hc0
  have hd1' : d1 ∈ (σ.comapLocal ψ ψe.isLocalHomeomorph).atlas := hd1
  obtain ⟨W2, W2o, W2m, W2s, -, c, hc, hcW⟩ :=
    exists_atlas_of_comapLocal Γ.total Fe.isLocalHomeomorph hc0' (x := (p0, 1)) z1
  obtain ⟨W1, W1o, W1m, W1s, -, d, hd', hdW⟩ :=
    exists_atlas_of_comapLocal σ ψe.isLocalHomeomorph hd1' (x := p0) pd
  set N : Set (M × ℝ) := W1 ∩ (fun w => (w, (1 : unitInterval))) ⁻¹' W2 with hN
  have No : IsOpen N := W1o.inter (W2o.preimage (continuous_id.prodMk continuous_const))
  have NO : IsOpen (ψ '' N) := ψe.isOpenMap _ No
  refine ⟨c, hc, d.restr (ψ '' N), σ.restr_mem_atlas hd' NO, ?_, fun w hw => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ NO, ← ψp0]
    exact ⟨(hdW p0 W1m).1, p0, ⟨W1m, W2m⟩, rfl⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ NO] at hw
    obtain ⟨-, a, ha, rfl⟩ := hw
    have h1 := hcW (a, 1) ha.2
    have h2 := hdW a ha.1
    refine ⟨h1.1, h1.2.trans ?_⟩
    have q : ν.base.symm (c0 (a, 1)) = (μ.base.symm (d1 a), atTime 0) := (data a (W1s ha.1)).2
    have r : c0 (a, 1) = (d1 a, atTime 0) := by
      rw [← ν.base.apply_symm_apply (c0 (a, 1)), q]
      change (μ.base (μ.base.symm (d1 a)), atTime 0) = (d1 a, atTime 0)
      rw [μ.base.apply_symm_apply]
    change c0 (a, 1) = (d (ψ a), atTime 0)
    rw [r, h2.2]


theorem isImmersion_of_chartData {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N Z : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [TopologicalSpace Z]
    (Θ : DiffStructure (I.prod (𝓡∂ 1)) Z) {s : N → Z} (sc : Continuous s)
    (data : ∀ x, ∃ c ∈ Θ.atlas, ∃ d ∈ IsManifold.maximalAtlas I ∞ N, x ∈ d.source ∧
      ∀ w ∈ d.source, s w ∈ c.source ∧ c (s w) = (d w, atTime 0)) :
    letI := Θ.chartedSpace
    Manifold.IsImmersion I (I.prod (𝓡∂ 1)) ∞ s := by
  let _ := Θ.chartedSpace
  have := Θ.isManifold
  refine Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x => ?_
  obtain ⟨c, hc, d, hd, hx, h⟩ := data x
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt sc.continuousAt
    (ContinuousLinearEquiv.refl ℝ (E × EuclideanSpace ℝ (Fin 1))) d c hx (h x hx).1
    hd (Θ.mem_maximalAtlas_of_mem_atlas hc) fun u hu => ?_
  rw [OpenPartialHomeomorph.extend_target] at hu
  obtain ⟨h1, h2⟩ := hu
  have h1 : I.symm u ∈ d.target := h1
  have m := h (d.symm (I.symm u)) (d.map_target h1)
  change (I.prod (𝓡∂ 1)) (c (s (d.symm (I.symm u)))) = (u, 0)
  rw [m.2, d.right_inv h1]
  refine Prod.ext (I.right_inv h2) ?_
  change (atTime 0).1 = 0
  ext i
  rw [Subsingleton.elim i 0]
  exact time_atTime_of_nonneg le_rfl

def Recharted (X : Type*) : Type _ := X

instance (X : Type*) [TopologicalSpace X] : TopologicalSpace (Recharted X) :=
  inferInstanceAs (TopologicalSpace X)

theorem isImmersion_of_restrict_eq {E E' H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N] (β : DiffStructure J N) {f : M → N}
    (hf : Manifold.IsImmersion I J ∞ f)
    (h : ∀ x, ∃ U : Opens N, f x ∈ U ∧ β.restrict U = (ofChartedSpace J N).restrict U) :
    letI := β.chartedSpace
    Manifold.IsImmersion I J ∞ f := by
  let c : ChartedSpace H' (Recharted N) := β.chartedSpace
  have : IsManifold J ∞ (Recharted N) := β.isManifold
  have key : Manifold.IsImmersion I J ∞ (fun x => (show Recharted N from f x)) := by
    refine isImmersion_comp_local (N := N) (N' := Recharted N) hf fun x => ?_
    obtain ⟨U, xU, hU⟩ := h x
    have a : ContMDiffOn J J ∞ (fun y : N => (show Recharted N from y)) U :=
      contMDiffOn_of_smoothOn_charted β U.isOpen (smoothOn_id_of_restrict_eq hU.symm)
    have b : ContMDiffOn J J ∞ (fun y : Recharted N => (show N from y)) (U : Set N) :=
      contMDiffOn_of_smoothOn_charted_target β U.isOpen (smoothOn_id_of_restrict_eq hU)
    have o : IsOpen (univ ∩ (U : Set N)) := by
      rw [univ_inter]
      exact U.isOpen
    let P : PartialDiffeomorph J J N (Recharted N) ∞ :=
      { toFun := fun y => (show Recharted N from y)
        invFun := fun y => (show N from y)
        source := univ ∩ (U : Set N)
        target := univ ∩ (U : Set N)
        map_source' := fun _ hy => hy
        map_target' := fun _ hy => hy
        left_inv' := fun _ _ => rfl
        right_inv' := fun _ _ => rfl
        open_source := o
        open_target := o
        contMDiffOn_toFun := a.mono inter_subset_right
        contMDiffOn_invFun := b.mono inter_subset_right }
    exact ⟨P, ⟨mem_univ _, xU⟩, Filter.EventuallyEq.rfl⟩
  exact key

def structureManifold {p : ℕ} {V : Type} [TopologicalSpace V] [T2Space V]
    [SecondCountableTopology V] [CompactSpace V] (σ : DiffStructure (manifoldModel p) V) :
    SmoothCobordism.CompactManifold.{0} (manifoldModel p) where
  carrier := V
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  compact := inferInstance
  charts := σ.chartedSpace
  smooth := σ.isManifold

def slabManifold {p : ℕ} {V : Type} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    [CompactSpace V]
    (Θ : DiffStructure (SmoothCobordism.cobordismModel p) (V × unitInterval)) :
    SmoothCobordism.CompactManifold.{0} (SmoothCobordism.cobordismModel p) where
  carrier := V × unitInterval
  topology := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  compact := inferInstance
  charts := Θ.chartedSpace
  smooth := Θ.isManifold

theorem exists_product_of_compact_concordance {k : ℕ} (hk : 4 ≤ k) {V : Type}
    [TopologicalSpace V] [T2Space V] [SecondCountableTopology V] [CompactSpace V]
    [ConnectedSpace V] [ChartedSpace (ManifoldHalfSpace (k + 1)) V]
    [IsManifold (manifoldModel (k + 1)) ∞ V]
    (hπ : ∀ x : V, ∃ r : ℕ, Nonempty (FundamentalGroup V x ≃* Multiplicative (Fin r → ℤ)))
    (σ : DiffStructure (manifoldModel (k + 1)) V)
    (Γ : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance σ)
    (hΓ : Γ.total.AgreeNear
      (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval))
      (edgeSet (k + 1) V)) :
    ∃ f : V × unitInterval ≃ₜ V × unitInterval,
      (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval)).Smooth Γ.total f ∧
      Γ.total.Smooth (ofChartedSpace ((manifoldModel (k + 1)).prod (𝓡∂ 1)) (V × unitInterval))
        f.symm ∧
      ∃ W, IsOpen W ∧ edgeSet (k + 1) V ⊆ W ∧ EqOn f id W := by
  have k0 : 0 < k := by omega
  let JT := (manifoldModel (k + 1)).prod (𝓡∂ 1)
  let Vm : SmoothCobordism.CompactManifold.{0} (manifoldModel (k + 1)) := { carrier := V }
  obtain ⟨B, ⟨β⟩⟩ := WallSurgery.Normal.exists_boundaryManifold (k := k) Vm
  let V'm := structureManifold (p := k + 1) σ
  let Ym := slabManifold (p := k + 1) Γ.total
  let S := ofChartedSpace (manifoldModel (k + 1)) V
  let ST := ofChartedSpace JT (V × unitInterval)
  have hΓ' := hΓ
  obtain ⟨U, hEU, hU⟩ := hΓ'
  have toStd : Γ.total.SmoothOn ST id U := smoothOn_id_of_restrict_eq hU
  have ofStd : ST.SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
  have βc : Continuous (β : B.carrier → V) := β.isSmoothEmbedding.isEmbedding.continuous
  have βb : ∀ b, β b ∈ (manifoldModel (k + 1)).boundary V := fun b => by
    change (β : B.carrier → V) b ∈ (manifoldModel (k + 1)).boundary Vm.carrier
    rw [← β.range_eq]
    exact mem_range_self b
  have bdσ : σ.boundary = (manifoldModel (k + 1)).boundary V := σ.boundary_eq
  have bdT : Γ.total.boundary = ST.boundary := boundary_structure_unique Γ.total ST
  have std0 : ∀ x : V, ((x, 0) : V × unitInterval) ∈ U := fun x =>
    hEU (Or.inr ⟨mem_univ _, rfl⟩)
  have lower : ∀ x : V, ∃ c ∈ Γ.total.atlas, ∃ d ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ V,
      x ∈ d.source ∧
      ∀ w ∈ d.source, (w, (0 : unitInterval)) ∈ c.source ∧ c (w, 0) = (d w, atTime 0) :=
    fun x => exists_chart_data_of_std Γ.total hU S (W := ⊤) rfl (mem_univ x) 0 (Or.inl rfl)
      (std0 x)
  have upper : ∀ x : V, ∃ c ∈ Γ.total.atlas, ∃ d ∈ σ.atlas, x ∈ d.source ∧
      ∀ w ∈ d.source, (w, (1 : unitInterval)) ∈ c.source ∧ c (w, 1) = (d w, atTime 0) := by
    intro x
    by_cases hx : x ∈ (manifoldModel (k + 1)).boundary V
    · obtain ⟨W, xW, hW⟩ := exists_std_near_boundary σ Γ hΓ hx
      exact exists_chart_data_of_std Γ.total hU σ hW xW 1 (Or.inr rfl)
        (hEU (Or.inl ⟨hx, mem_univ _⟩))
    · exact exists_top_data_interior k0 σ Γ hx
  have ℓemb : Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (SmoothCobordism.cobordismModel (k + 1)) ∞
      (fun x : Vm.carrier => (show Ym.carrier from (x, 0))) := by
    have c : Continuous fun x : V => ((x, 0) : V × unitInterval) :=
      continuous_id.prodMk continuous_const
    refine ⟨isImmersion_of_chartData Γ.total c lower, ?_⟩
    exact (c.isClosedEmbedding fun a b h => (Prod.ext_iff.1 h).1).isEmbedding
  have uemb : Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (SmoothCobordism.cobordismModel (k + 1)) ∞
      (fun x : V'm.carrier => (show Ym.carrier from (x, 1))) := by
    have c : Continuous fun x : V => ((x, 1) : V × unitInterval) :=
      continuous_id.prodMk continuous_const
    refine ⟨isImmersion_of_sliceData σ Γ.total c upper, ?_⟩
    exact (c.isClosedEmbedding fun a b h => (Prod.ext_iff.1 h).1).isEmbedding
  have near : ∀ x ∈ (manifoldModel (k + 1)).boundary V, ∃ W : Opens V, x ∈ W ∧ σ.restrict W = S.restrict W :=
    fun x hx => exists_std_near_boundary σ Γ hΓ hx
  have βemb : Manifold.IsSmoothEmbedding (SmoothCobordism.closedModel k) (manifoldModel (k + 1)) ∞
      (fun b => (show V'm.carrier from β b)) := by
    refine ⟨?_, β.isSmoothEmbedding.isEmbedding⟩
    exact isImmersion_of_restrict_eq σ (M := B.carrier) (N := V) (f := fun b => β b)
      β.isSmoothEmbedding.isImmersion fun b => near _ (βb b)
  let β1 : SmoothCobordism.BoundaryParametrization B V'm :=
    { toFun := β
      isSmoothEmbedding := βemb
      range_eq := β.range_eq.trans bdσ.symm }
  have semb : Manifold.IsSmoothEmbedding ((SmoothCobordism.closedModel k).prod (𝓡∂ 1))
      (SmoothCobordism.cobordismModel (k + 1)) ∞
      (fun p : B.carrier × unitInterval => (show Ym.carrier from (β p.1, p.2))) := by
    have c : Continuous fun p : B.carrier × unitInterval => ((β p.1, p.2) : V × unitInterval) :=
      (βc.comp continuous_fst).prodMk continuous_snd
    refine ⟨?_, (c.isClosedEmbedding fun a b h => Prod.ext
      (β.isSmoothEmbedding.isEmbedding.injective (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2).isEmbedding⟩
    have i0 : Manifold.IsImmersion ((SmoothCobordism.closedModel k).prod (𝓡∂ 1)) JT ∞
        (fun p : B.carrier × unitInterval => ((β p.1, p.2) : V × unitInterval)) :=
      β.isSmoothEmbedding.isImmersion.prodMap (Manifold.IsImmersion.id (I := 𝓡∂ 1))
    exact isImmersion_of_restrict_eq Γ.total (N := V × unitInterval) i0 fun p =>
      ⟨U, hEU (Or.inl ⟨βb _, mem_univ _⟩), hU⟩
  have bdST : ST.boundary = (manifoldModel (k + 1)).boundary V ×ˢ univ ∪ univ ×ˢ {0, 1} := by
    rw [boundary_eq (I := JT), ModelWithCorners.boundary_prod, boundary_Icc, union_comm]
    rfl
  have corner : ∀ (b : B.carrier) (t : unitInterval), t = 0 ∨ t = 1 →
      SmoothCobordism.IsCorner (n := k + 1) (show Ym.carrier from (β b, t)) := by
    intro b t ht
    have h := Γ.corners (Γ.total.cover (β b, t)).choose
      (Γ.total.cover (β b, t)).choose_spec.1 (β b, t)
      (Γ.total.cover (β b, t)).choose_spec.2
    refine h.2 ⟨?_, ?_⟩
    · change β b ∈ S.boundary
      rw [boundary_structure_unique S σ, bdσ]
      exact βb b
    · change t ∈ interval.boundary
      have e : interval.boundary = (𝓡∂ 1).boundary unitInterval := by
        rw [interval, boundary_eq (I := 𝓡∂ 1)]
      rw [e, boundary_Icc]
      exact ht
  let cob : SmoothCobordism.RelativeCobordism Vm V'm B :=
    { boundary₀ := β
      boundary₁ := β1
      total := Ym
      lower := fun x => (show Ym.carrier from (x, 0))
      upper := fun x => (show Ym.carrier from (x, 1))
      side := fun p => (show Ym.carrier from (β p.1, p.2))
      lower_isSmoothEmbedding := ℓemb
      upper_isSmoothEmbedding := uemb
      side_isSmoothEmbedding := semb
      disjoint_lower_upper := by
        refine disjoint_left.2 ?_
        rintro _ ⟨a, rfl⟩ ⟨a', h⟩
        exact one_ne_zero (Prod.ext_iff.1 h).2
      side_zero := fun _ => rfl
      side_one := fun _ => rfl
      eq_zero_of_side_mem_lower := by
        rintro ⟨b, t⟩ ⟨a, h⟩
        exact (Prod.ext_iff.1 h).2.symm
      eq_one_of_side_mem_upper := by
        rintro ⟨b, t⟩ ⟨a, h⟩
        exact (Prod.ext_iff.1 h).2.symm
      boundary_total := by
        change Γ.total.boundary = range (fun x : V => ((x, 0) : V × unitInterval))
          ∪ range (fun p : B.carrier × unitInterval => ((β p.1, p.2) : V × unitInterval))
          ∪ range (fun x : V => ((x, 1) : V × unitInterval))
        rw [bdT, bdST]
        have br : range (β : B.carrier → V) = (manifoldModel (k + 1)).boundary V := β.range_eq
        ext ⟨x, t⟩
        constructor
        · rintro (⟨hx, -⟩ | ⟨-, ht | ht⟩)
          · rw [← br] at hx
            obtain ⟨b, rfl⟩ := hx
            exact Or.inl (Or.inr ⟨(b, t), rfl⟩)
          · exact Or.inl (Or.inl ⟨x, Prod.ext rfl ht.symm⟩)
          · exact Or.inr ⟨x, Prod.ext rfl (mem_singleton_iff.1 ht).symm⟩
        · rintro ((⟨a, h⟩ | ⟨p, h⟩) | ⟨a, h⟩)
          · exact Or.inr ⟨mem_univ _, Or.inl (Prod.ext_iff.1 h).2.symm⟩
          · refine Or.inl ⟨?_, mem_univ _⟩
            exact (Prod.ext_iff.1 h).1 ▸ βb p.1
          · exact Or.inr ⟨mem_univ _, Or.inr (Prod.ext_iff.1 h).2.symm⟩
      isCorner_side_zero := fun b => corner b 0 (Or.inl rfl)
      isCorner_side_one := fun b => corner b 1 (Or.inr rfl) }
  have slab : ∀ ε : unitInterval, ∃ e : ContinuousMap.HomotopyEquiv V (V × unitInterval),
      ⇑e.toFun = fun x => (x, ε) := by
    intro ε
    refine ⟨{ toFun := ⟨fun x => (x, ε), continuous_id.prodMk continuous_const⟩
              invFun := ⟨Prod.fst, continuous_fst⟩
              left_inv := ContinuousMap.Homotopic.refl _
              right_inv := ?_ }, rfl⟩
    refine ⟨{ toFun := fun p => (p.2.1, Set.projIcc 0 1 zero_le_one
                ((1 - (p.1 : ℝ)) * ε + (p.1 : ℝ) * p.2.2))
              continuous_toFun := ?_
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · refine (continuous_fst.comp continuous_snd).prodMk (continuous_projIcc.comp ?_)
      fun_prop
    · change (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - 0) * (ε : ℝ) + 0 * (p.2 : ℝ)))
        = (p.1, ε)
      rw [sub_zero, one_mul, zero_mul, add_zero, Set.projIcc_val]
    · change (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one ((1 - 1) * (ε : ℝ) + 1 * (p.2 : ℝ))) = p
      rw [sub_self, zero_mul, one_mul, zero_add, Set.projIcc_val]
  have hcob : cob.IsHCobordism := by
    obtain ⟨e0, h0⟩ := slab 0
    obtain ⟨e1, h1⟩ := slab 1
    exact ⟨⟨e0, h0⟩, ⟨e1, h1⟩⟩
  have : ConnectedSpace cob.total.carrier :=
    inferInstanceAs (ConnectedSpace (V × unitInterval))
  obtain ⟨x0⟩ := (inferInstance : Nonempty V)
  have wh : Subsingleton (WhiteheadGroup (FundamentalGroup (V × unitInterval) (x0, 0))) := by
    obtain ⟨r, ⟨e⟩⟩ := hπ x0
    obtain ⟨p⟩ := nonempty_mulEquiv_prod x0 (0 : unitInterval)
    have : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    have : Unique (FundamentalGroup unitInterval 0) :=
      Unique.mk' (FundamentalGroup unitInterval 0)
    exact subsingleton_whiteheadGroup (e.symm.trans
      (MulEquiv.prodUnique.symm.trans p.symm))
  have prodC := SmoothCobordism.sCobordism hk cob hcob (show Ym.carrier from (x0, 0)) wh
  obtain ⟨Φ, Φ0, Φs, Φ1⟩ := prodC
  set f : V × unitInterval ≃ₜ V × unitInterval := Φ.toHomeomorph with hf
  have fs : ST.Smooth Γ.total f := by
    have a : ContMDiff JT JT ∞ (fun z : V × unitInterval => (show Ym.carrier from f z)) := Φ.contMDiff
    exact smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x,
      smoothOn_charted_of_contMDiffOn Γ.total isOpen_univ a.contMDiffOn⟩
  have fi : Γ.total.Smooth ST f.symm := by
    have a : ContMDiff JT JT ∞ (fun z : Ym.carrier => (f.symm z : V × unitInterval)) :=
      Φ.symm.contMDiff
    exact smooth_of_locally fun x => ⟨univ, isOpen_univ, mem_univ x,
      smoothOn_charted_of_contMDiffOn_model Γ.total f.symm isOpen_univ a.contMDiffOn⟩
  have fe : ∀ z ∈ edgeSet (k + 1) V, f z = z := by
    rintro ⟨x, t⟩ (⟨hx, -⟩ | ⟨-, ht⟩)
    · change x ∈ (manifoldModel (k + 1)).boundary V at hx
      rw [← β.range_eq] at hx
      obtain ⟨b, rfl⟩ := hx
      exact Φs b t
    · have e : t = 0 := ht
      rw [e]
      exact Φ0 x
  rcases isEmpty_or_nonempty B.carrier with hB | hB
  · have e0 : IsEmpty (B.carrier × Time) := inferInstanceAs (IsEmpty (B.carrier × Time))
    refine exists_edge_neighbourhood (p := k) (V := V) (collarProdEquiv k) (B := B.carrier)
      (fun z => e0.elim z) ⟨IsOpenEmbedding.of_isEmpty _, fun z => e0.elim z⟩ ?_
      (fun b => hB.elim b) (fun x hx => ?_) Γ.total hΓ f fs fi fe
    · rw [range_eq_empty (fun z : B.carrier × Time => (e0.elim z : V))
        |> (image_subset_range _ _).trans_eq |> subset_empty_iff.1]
      exact isClosed_empty
    · change x ∈ (manifoldModel (k + 1)).boundary V at hx
      rw [← β.range_eq] at hx
      obtain ⟨b, -⟩ := hx
      exact (hB.false b).elim
  obtain ⟨cV, cVs, cV0⟩ := HomotopySphere.exists_collar (n := k) (M := B.carrier) (W := V)
    β.isSmoothEmbedding β.range_eq.subset
  have cV0' : ∀ b, cV (b, atTime 0) = β b := fun b => by
    have e : atTime 0 = HomotopySphere.halfLine 0 le_rfl :=
      Subtype.ext (by
        change HomotopySphere.timeCoordinate (max 0 0) = HomotopySphere.timeCoordinate 0
        rw [max_self])
    rw [e]
    exact cV0 b
  have hK : IsClosed (cV '' {z | time z.2 ≤ 1 / 2}) := by
    have e : cV '' {z | time z.2 ≤ 1 / 2} = cV '' (univ ×ˢ (atTime '' Icc 0 (1 / 2))) := by
      congr 1
      ext z
      constructor
      · intro hz
        exact ⟨mem_univ _, time z.2, ⟨time_nonneg _, hz⟩, atTime_time _⟩
      · rintro ⟨-, r, hr, e⟩
        change time z.2 ≤ 1 / 2
        rw [← e, time_atTime_of_nonneg hr.1]
        exact hr.2
    rw [e]
    exact ((isCompact_univ.prod (isCompact_Icc.image continuous_atTime)).image
      cVs.isOpenEmbedding.continuous).isClosed
  refine exists_edge_neighbourhood (p := k) (V := V) (collarProdEquiv k) (B := B.carrier) cV cVs hK
    (fun b => ?_) (fun x hx => ?_) Γ.total hΓ f fs fi fe
  · rw [cV0']
    exact βb b
  · rw [← β.range_eq] at hx
    obtain ⟨b, hb⟩ := hx
    exact ⟨b, (cV0' b).trans hb⟩

end Novikov
