module

public import Novikov.SmoothStructure.Handle.Bandage
public import Novikov.SmoothStructure.Handle.CornerGerm

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing

theorem exists_product_of_end_concordance {q : ℕ} (hq : 4 ≤ q) {M : Type} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (ManifoldHalfSpace q) M] [IsManifold (manifoldModel q) ∞ M]
    (hπ : ∀ x : M, ∃ r : ℕ, Nonempty (FundamentalGroup M x ≃* Multiplicative (Fin r → ℤ)))
    (σ : DiffStructure ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (Γ : (ofChartedSpace ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ)).Concordance σ)
    (hΓ : Γ.total.AgreeNear
      ((ofChartedSpace ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ)).prod interval)
      (((manifoldModel q).boundary M ×ˢ univ) ×ˢ univ ∪ univ ×ˢ {0})) :
    ∃ f : ((M × ℝ) × unitInterval) ≃ₜ ((M × ℝ) × unitInterval),
      ((ofChartedSpace ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ)).prod interval).IsImbedding
        Γ.total f ∧
      ∃ W, IsOpen W ∧
        ((manifoldModel q).boundary M ×ˢ univ) ×ˢ univ ∪ univ ×ˢ {0} ⊆ W ∧ EqOn f id W := by
  have q0 : 0 < q := by omega
  obtain ⟨f, fs, fi, fe⟩ := exists_edge_fixing (M := M) hq hπ σ Γ hΓ
  have finish : ∀ F : ((M × ℝ) × unitInterval) ≃ₜ ((M × ℝ) × unitInterval),
      (stdTotal q M).Smooth Γ.total F → Γ.total.Smooth (stdTotal q M) F.symm →
      (∃ W, IsOpen W ∧ edge q M ⊆ W ∧ EqOn F id W) →
      ∃ f : ((M × ℝ) × unitInterval) ≃ₜ ((M × ℝ) × unitInterval),
        (stdTotal q M).IsImbedding Γ.total f ∧
          ∃ W, IsOpen W ∧ edge q M ⊆ W ∧ EqOn f id W := by
    intro F Fs Fi hW
    refine ⟨F, ⟨F.isOpenEmbedding, ?_⟩, hW⟩
    refine comap_eq_of_smooth F.isOpenEmbedding Fs (g := F.symm) F.symm_apply_apply ?_
    exact Fi.smoothOn _
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  obtain ⟨U, hEU, hU⟩ := hΓ
  have toStd : Γ.total.SmoothOn (stdTotal (k + 1) M) id U := smoothOn_id_of_restrict_eq hU
  have ofStd : (stdTotal (k + 1) M).SmoothOn Γ.total id U :=
    smoothOn_id_of_restrict_eq hU.symm
  have canon : ∀ (h : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval)
      (O : Set ((M × ℝ) × unitInterval)), IsOpen O →
      (stdTotal (k + 1) M).SmoothOn (stdTotal (k + 1) M) h O →
      ContMDiffOn (totalModel (k + 1)) (totalModel (k + 1)) ∞ h O := by
    intro h O hO hh
    rw [stdTotal_eq] at hh
    exact contMDiffOn_of_smoothOn_ofChartedSpace hO hh
  have transfer : ∀ F : ((M × ℝ) × unitInterval) ≃ₜ ((M × ℝ) × unitInterval),
      (stdTotal (k + 1) M).Smooth Γ.total F → Γ.total.Smooth (stdTotal (k + 1) M) F.symm →
      (∀ z ∈ edge (k + 1) M, F z = z) →
      ∃ O : Set ((M × ℝ) × unitInterval), IsOpen O ∧ edge (k + 1) M ⊆ O ∧
        ContMDiffOn (totalModel (k + 1)) (totalModel (k + 1)) ∞ F O ∧
        ContMDiffOn (totalModel (k + 1)) (totalModel (k + 1)) ∞ F.symm (F '' O) ∧
        ∀ z ∈ U, F z ∈ U → z ∈ O := by
    intro F Fs Fi Fe
    have Oo : IsOpen ((U : Set ((M × ℝ) × unitInterval)) ∩ F ⁻¹' U) :=
      U.isOpen.inter (U.isOpen.preimage F.continuous)
    refine ⟨U ∩ F ⁻¹' U, Oo, fun z hz => ⟨hEU hz, ?_⟩, ?_, ?_, fun z h1 h2 => ⟨h1, h2⟩⟩
    · rw [mem_preimage, Fe z hz]
      exact hEU hz
    · refine canon F _ Oo ?_
      have m : MapsTo F ((U : Set ((M × ℝ) × unitInterval)) ∩ F ⁻¹' U) U := fun z hz => hz.2
      exact (smoothOn_comp_general toStd (Fs.smoothOn _) m).congr_fun fun _ _ => rfl
    · have h : (stdTotal (k + 1) M).SmoothOn (stdTotal (k + 1) M) F.symm U :=
        (smoothOn_comp_general (Fi.smoothOn univ) ofStd (mapsTo_univ _ _)).congr_fun
          fun _ _ => rfl
      refine (canon F.symm U U.isOpen h).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2
  set μ := lineEquiv (k + 1) q0 with hμ
  set D := (stdLine (k + 1) M).changeModel μ with hD
  have D_of := smooth_id_changeModel (stdLine (k + 1) M) μ
  let _ : ChartedSpace (ManifoldHalfSpace (k + 1 + 1)) (M × ℝ) := D.chartedSpace
  have : IsManifold (manifoldModel (k + 1 + 1)) ∞ (M × ℝ) := D.isManifold
  have toCanon : ContMDiff (manifoldModel (k + 1 + 1)) (lineModel (k + 1)) ∞
      (fun x : M × ℝ => x) :=
    contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted_target D isOpen_univ
      (D_of.2.smoothOn univ))
  have ofCanon : ContMDiff (lineModel (k + 1)) (manifoldModel (k + 1 + 1)) ∞
      (fun x : M × ℝ => x) :=
    contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted D isOpen_univ (D_of.1.smoothOn univ))
  set c : (M × ℝ) × Time → (M × ℝ) × unitInterval := fun z => (z.1, shrink z.2) with hc
  have cemb : IsOpenEmbedding c := IsOpenEmbedding.id.prodMap isOpenEmbedding_shrink
  have cs : ContMDiff (collarModel (k + 1 + 1)) (totalModel (k + 1)) ∞ c :=
    toCanon.prodMap contMDiff_shrink
  set ci : (M × ℝ) × unitInterval → (M × ℝ) × Time := fun x => (x.1, stretchTime x.2) with hci
  have cr : range c = univ ×ˢ {u : unitInterval | (u : ℝ) < 1} := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨mem_univ _, shrink_lt_one _⟩
    · intro hx
      exact ⟨ci x, Prod.ext rfl (shrink_stretchTime hx.2)⟩
  have cis : ContMDiffOn (totalModel (k + 1)) (collarModel (k + 1 + 1)) ∞ ci (range c) := by
    rw [cr]
    exact (ofCanon.contMDiffOn (s := univ)).prodMap contMDiffOn_stretchTime
  have cK : IsClosed (c '' {z | time z.2 ≤ 1}) := by
    have e : c '' {z | time z.2 ≤ 1} = {x | (x.2 : ℝ) ≤ 1 / 2} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact shrink_le_half.2 hz
      · intro hx
        have h1 : (x.2 : ℝ) < 1 := lt_of_le_of_lt hx (by norm_num)
        have e : c (ci x) = x := Prod.ext rfl (shrink_stretchTime h1)
        refine ⟨ci x, shrink_le_half.1 ?_, e⟩
        change (shrink (stretchTime x.2) : ℝ) ≤ 1 / 2
        rw [shrink_stretchTime h1]
        exact hx
    rw [e]
    exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  obtain ⟨O, Oo, EO, fsO, fiO, -⟩ := transfer f fs fi fe
  have c0 : ∀ x : M × ℝ, c (x, atTime 0) = (x, 0) := fun x => Prod.ext rfl shrink_zero
  have bot : ∀ x : M × ℝ, ((x, 0) : (M × ℝ) × unitInterval) ∈ edge (k + 1) M := fun x =>
    Or.inr ⟨mem_univ _, rfl⟩
  have side : ∀ (x : M × ℝ) (u : unitInterval), x.1 ∈ (manifoldModel (k + 1)).boundary M →
      (x, u) ∈ edge (k + 1) M := fun x u hx => Or.inl ⟨⟨hx, mem_univ _⟩, mem_univ _⟩
  obtain ⟨G1, W1, G1s, G1i, W1o, W10, W1f, G1b, G1B, G1K⟩ :=
    exists_collar_extension (p := k + 1 + 1) (N := M × ℝ) c cemb cs ci
      (fun z => Prod.ext rfl (stretchTime_shrink _)) cis cK f O Oo fsO fiO
      (fun x => by rw [c0]; exact EO (bot x))
      (fun x => by rw [c0]; exact fe _ (bot x))
      {x : M × ℝ | x.1 ∈ (manifoldModel (k + 1)).boundary M}
      (fun x hx v => ⟨EO (side x _ hx), fe _ (side x _ hx)⟩)
  have G1e : ∀ z ∈ edge (k + 1) M, G1 z = z := by
    intro z hz
    rcases hz with h | h
    · rcases lt_or_eq_of_le z.2.2.2 with hu | hu
      · have e : c (z.1, stretchTime z.2) = z := Prod.ext rfl (shrink_stretchTime hu)
        rw [← e]
        exact G1B z.1 h.1.1 _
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
  have f1s : (stdTotal (k + 1) M).Smooth Γ.total f1 := fs.comp (smooth_stdTotal G1i)
  have f1i : Γ.total.Smooth (stdTotal (k + 1) M) f1.symm := (smooth_stdTotal G1s).comp fi
  have f1e : ∀ z ∈ edge (k + 1) M, f1 z = z := by
    intro z hz
    change f (G1.symm z) = z
    have : G1.symm z = z := by
      conv_lhs => rw [← G1e z hz]
      exact G1.symm_apply_apply z
    rw [this, fe z hz]
  set V1 : Set ((M × ℝ) × unitInterval) := G1 '' (c '' W1) with hV1
  have V1o : IsOpen V1 := G1.isOpenMap _ (cemb.isOpenMap _ W1o)
  have V1id : ∀ z ∈ V1, f1 z = z := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    change f (G1.symm (G1 (c w))) = G1 (c w)
    rw [G1.symm_apply_apply, W1f w hw]
  have V1b : ∀ x : M × ℝ, ((x, 0) : (M × ℝ) × unitInterval) ∈ V1 := fun x =>
    ⟨(x, 0), ⟨(x, atTime 0), W10 x, c0 x⟩, G1e _ (bot x)⟩
  let M' : SmoothCobordism.CompactManifold.{0} (manifoldModel (k + 1)) := { carrier := M }
  obtain ⟨B, ⟨β⟩⟩ := WallSurgery.Normal.exists_boundaryManifold (k := k) M'
  have βr : range (β : B.carrier → M) = (manifoldModel (k + 1)).boundary M := β.range_eq
  rcases isEmpty_or_nonempty B.carrier with hB | hB
  · refine finish f1 f1s f1i ⟨V1, V1o, fun z hz => ?_, V1id⟩
    rcases hz with h | h
    · have : z.1.1 ∈ range (β : B.carrier → M) := by
        rw [βr]
        exact h.1.1
      obtain ⟨b, -⟩ := this
      exact (hB.false b).elim
    · have e : z = (z.1, 0) := Prod.ext rfl h.2
      rw [e]
      exact V1b _
  obtain ⟨cM, cMs, cM0⟩ := HomotopySphere.exists_collar (n := k) (M := B.carrier) (W := M)
    β.isSmoothEmbedding (by rw [βr])
  have cM0' : ∀ b, cM (b, atTime 0) = β b := fun b => by
    have e : atTime 0 = HomotopySphere.halfLine 0 le_rfl :=
      Subtype.ext (by
        change HomotopySphere.timeCoordinate (max 0 0) = HomotopySphere.timeCoordinate 0
        rw [max_self])
    rw [e]
    exact cM0 b
  set cMi : M → B.carrier × Time := Function.invFun cM with hcMi
  have cMl : ∀ p, cMi (cM p) = p := Function.leftInverse_invFun cMs.isOpenEmbedding.injective
  have cMis : ContMDiffOn (manifoldModel (k + 1)) ((SmoothCobordism.closedModel k).prod (𝓡∂ 1))
      ∞ cMi (range cM) := contMDiffOn_invFun_of_isSmoothOpenEmbedding cMs
  set I3 := ((SmoothCobordism.closedModel k).prod 𝓘(ℝ, ℝ)).prod (𝓡∂ 1) with hI3
  set N := (B.carrier × ℝ) × unitInterval with hN
  set E0 : DiffStructure I3 N := ofChartedSpace I3 N with hE0
  set ν := cornerEquiv k with hν
  set E1 := E0.changeModel ν with hE1
  have E_of := smooth_id_changeModel E0 ν
  let _ : ChartedSpace (ManifoldHalfSpace (k + 1 + 1)) N := E1.chartedSpace
  have : IsManifold (manifoldModel (k + 1 + 1)) ∞ N := E1.isManifold
  have toCanon' : ContMDiff (manifoldModel (k + 1 + 1)) I3 ∞ (fun x : N => x) :=
    contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted_target E1 isOpen_univ
      (E_of.2.smoothOn univ))
  have ofCanon' : ContMDiff I3 (manifoldModel (k + 1 + 1)) ∞ (fun x : N => x) :=
    contMDiffOn_univ.1 (contMDiffOn_of_smoothOn_charted E1 isOpen_univ
      (E_of.1.smoothOn univ))
  set c' : N × Time → (M × ℝ) × unitInterval :=
    fun z => ((cM (z.1.1.1, half z.2), z.1.1.2), z.1.2) with hc'
  have c'emb : IsOpenEmbedding c' := by
    let e : N × Time ≃ₜ ((B.carrier × Time) × ℝ) × unitInterval :=
      { toFun := fun z => (((z.1.1.1, z.2), z.1.1.2), z.1.2)
        invFun := fun y => (((y.1.1.1, y.1.2), y.2), y.1.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          ((((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            continuous_snd).prodMk (continuous_snd.comp (continuous_fst.comp
            continuous_fst))).prodMk (continuous_snd.comp continuous_fst))
        continuous_invFun :=
          ((((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_snd.comp continuous_fst)).prodMk continuous_snd).prodMk
            (continuous_snd.comp (continuous_fst.comp continuous_fst))) }
    exact (((cMs.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_half)).prodMap
      IsOpenEmbedding.id).prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding
  have c's : ContMDiff (collarModel (k + 1 + 1)) (totalModel (k + 1)) ∞ c' := by
    have h : ContMDiff (I3.prod (𝓡∂ 1)) (totalModel (k + 1)) ∞ c' := by
      have p1 : ContMDiff (I3.prod (𝓡∂ 1)) (SmoothCobordism.closedModel k) ∞
          (fun z : N × Time => z.1.1.1) := contMDiff_fst.fst.fst
      have p2 : ContMDiff (I3.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ (fun z : N × Time => z.1.1.2) :=
        contMDiff_fst.fst.snd
      have p3 : ContMDiff (I3.prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun z : N × Time => z.1.2) :=
        contMDiff_fst.snd
      have p4 : ContMDiff (I3.prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun z : N × Time => half z.2) :=
        contMDiff_half.comp contMDiff_snd
      have cMc : ContMDiff ((SmoothCobordism.closedModel k).prod (𝓡∂ 1)) (manifoldModel (k + 1))
          ∞ cM := cMs.isLocalDiffeomorph.contMDiff
      exact ((cMc.comp (p1.prodMk p4)).prodMk p2).prodMk p3
    exact h.comp (toCanon'.prodMap contMDiff_id)
  set ci' : (M × ℝ) × unitInterval → N × Time :=
    fun y => ((((cMi y.1.1).1, y.1.2), y.2), stretchTime (time (cMi y.1.1).2)) with hci'
  have ic' : ∀ z, ci' (c' z) = z := fun z => by
    have e : cMi (cM (z.1.1.1, half z.2)) = (z.1.1.1, half z.2) := cMl _
    change ((((cMi (cM (z.1.1.1, half z.2))).1, z.1.1.2), z.1.2),
      stretchTime (time (cMi (cM (z.1.1.1, half z.2))).2)) = z
    rw [e]
    exact Prod.ext rfl (stretch_half z.2)
  have c'r : ∀ y ∈ range c', y.1.1 ∈ range cM ∧ time (cMi y.1.1).2 < 1 := by
    rintro _ ⟨z, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    change time (cMi (cM (z.1.1.1, half z.2))).2 < 1
    rw [cMl]
    exact time_half_lt_one _
  have c'is : ContMDiffOn (totalModel (k + 1)) (collarModel (k + 1 + 1)) ∞ ci' (range c') := by
    have h : ContMDiffOn (totalModel (k + 1)) (I3.prod (𝓡∂ 1)) ∞ ci' (range c') := by
      have q1 : ContMDiffOn (totalModel (k + 1))
          ((SmoothCobordism.closedModel k).prod (𝓡∂ 1)) ∞
          (fun y : (M × ℝ) × unitInterval => cMi y.1.1) (range c') :=
        cMis.comp contMDiff_fst.fst.contMDiffOn fun y hy => (c'r y hy).1
      have q2 : ContMDiffOn (totalModel (k + 1)) 𝓘(ℝ, ℝ) ∞
          (fun y : (M × ℝ) × unitInterval => y.1.2) (range c') := contMDiff_fst.snd.contMDiffOn
      have q3 : ContMDiffOn (totalModel (k + 1)) (𝓡∂ 1) ∞
          (fun y : (M × ℝ) × unitInterval => y.2) (range c') := contMDiff_snd.contMDiffOn
      have q4 : ContMDiffOn (totalModel (k + 1)) 𝓘(ℝ, ℝ) ∞
          (fun y : (M × ℝ) × unitInterval => time (cMi y.1.1).2) (range c') :=
        contMDiff_time.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn q1)
      have q5 : ContMDiffOn (totalModel (k + 1)) (𝓡∂ 1) ∞
          (fun y : (M × ℝ) × unitInterval => stretchTime (time (cMi y.1.1).2)) (range c') := by
        have d : ContMDiffOn (totalModel (k + 1)) 𝓘(ℝ, ℝ) ∞
            (fun y : (M × ℝ) × unitInterval =>
              time (cMi y.1.1).2 / (1 - time (cMi y.1.1).2)) (range c') :=
          q4.div₀ (contMDiffOn_const.sub q4) fun y hy => (sub_pos.2 (c'r y hy).2).ne'
        exact contMDiffOn_atTime.comp d fun y hy =>
          div_nonneg (time_nonneg _) (sub_pos.2 (c'r y hy).2).le
      exact (((contMDiff_fst.comp_contMDiffOn q1).prodMk q2).prodMk q3).prodMk q5
    exact (ofCanon'.prodMap contMDiff_id).comp_contMDiffOn h
  have c'K : IsClosed (c' '' {z | time z.2 ≤ 1}) := by
    set L : Set M := cM '' (univ ×ˢ (atTime '' Icc 0 (1 / 2))) with hL
    have Lc : IsCompact L :=
      (isCompact_univ.prod (isCompact_Icc.image continuous_atTime)).image
        cMs.isOpenEmbedding.continuous
    have e : c' '' {z | time z.2 ≤ 1} = (fun y => y.1.1) ⁻¹' L := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(z.1.1.1, half z.2), ⟨mem_univ _, time (half z.2), ⟨time_nonneg _, ?_⟩,
          atTime_time _⟩, rfl⟩
        exact time_half_le.2 hz
      · rintro ⟨⟨b, w⟩, ⟨-, r, hr, rfl⟩, e⟩
        have tr : time (atTime r) = r := time_atTime_of_nonneg hr.1
        have h1 : time (atTime r) < 1 := by
          rw [tr]
          linarith [hr.2]
        have hv : half (stretchTime (time (atTime r))) = atTime r := half_stretch h1
        refine ⟨(((b, y.1.2), y.2), stretchTime (time (atTime r))), ?_, ?_⟩
        · refine time_half_le.1 ?_
          change time (half (stretchTime (time (atTime r)))) ≤ 1 / 2
          rw [hv, tr]
          exact hr.2
        · change ((cM (b, half (stretchTime (time (atTime r)))), y.1.2), y.2) = y
          rw [hv, e]
    rw [e]
    exact Lc.isClosed.preimage (continuous_fst.comp continuous_fst)
  obtain ⟨O', O'o, EO', fsO', fiO', UO'⟩ := transfer f1 f1s f1i f1e
  have bnd : ∀ b, β b ∈ (manifoldModel (k + 1)).boundary M := fun b => by
    rw [← βr]
    exact mem_range_self b
  have c'0 : ∀ x : N, c' (x, atTime 0) = ((β x.1.1, x.1.2), x.2) := fun x => by
    change ((cM (x.1.1, half (atTime 0)), x.1.2), x.2) = _
    rw [half_zero, cM0']
  have c'0E : ∀ x : N, c' (x, atTime 0) ∈ edge (k + 1) M := fun x => by
    rw [c'0]
    exact side _ _ (bnd _)
  set Q : Set ((M × ℝ) × unitInterval) := V1 ∩ U with hQ
  have Qo : IsOpen Q := V1o.inter U.isOpen
  set F3 : (B.carrier × ℝ) × ℝ × ℝ → (M × ℝ) × unitInterval :=
    fun p => ((cM (p.1.1, atTime p.2.2), p.1.2), projIcc 0 1 zero_le_one p.2.1) with hF3
  have F3c : Continuous F3 := by
    refine ((cMs.isOpenEmbedding.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_atTime.comp (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_fst)).prodMk
      (continuous_projIcc.comp (continuous_fst.comp continuous_snd))
  set tε : B.carrier × ℝ → Set ℝ := fun x => {e | 0 < e ∧ ∀ r ∈ Icc (0 : ℝ) 1,
    ∀ s ∈ Icc (0 : ℝ) e, F3 (x, s, r) ∈ Q} with htε
  have tc : ∀ x, Convex ℝ (tε x) := fun x => Set.OrdConnected.convex
    ⟨fun a ha b hb d hd => ⟨ha.1.trans_le hd.1, fun r hr s hs =>
      hb.2 r hr s ⟨hs.1, hs.2.trans hd.2⟩⟩⟩
  have tl : ∀ x₀, ∃ e : ℝ, ∀ᶠ x in 𝓝 x₀, e ∈ tε x := by
    intro x₀
    have ev : ∀ᶠ p : (B.carrier × ℝ) × ℝ in 𝓝 (x₀, 0), ∀ r ∈ Icc (0 : ℝ) 1,
        F3 (p.1, p.2, r) ∈ Q := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
      have m : F3 (x₀, 0, r) ∈ Q := by
        have e : F3 (x₀, 0, r) = ((cM (x₀.1, atTime r), x₀.2), 0) := by
          change (_, projIcc (0 : ℝ) 1 zero_le_one 0) = _
          rw [projIcc_left]
          rfl
        rw [e]
        exact ⟨V1b _, hEU (bot _)⟩
      have g : Continuous fun p : ((B.carrier × ℝ) × ℝ) × ℝ => F3 (p.1.1, p.1.2, p.2) :=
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
  set B' : Set N := {x | (x.2 : ℝ) ≤ ε (x.1.1, x.1.2)} with hB'
  have B'c : IsClosed B' := isClosed_le (continuous_subtype_val.comp continuous_snd)
    (ε.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_fst)))
  have inQ : ∀ x ∈ B', ∀ v, c' (x, v) ∈ Q := by
    intro x hx v
    have h := (hε (x.1.1, x.1.2)).2 (shrink v) ⟨(shrink v).2.1, (shrink v).2.2⟩ x.2
      ⟨x.2.2.1, hx⟩
    have e : F3 ((x.1.1, x.1.2), (x.2 : ℝ), (shrink v : ℝ)) = c' (x, v) := by
      change (_, projIcc (0 : ℝ) 1 zero_le_one (x.2 : ℝ)) = _
      rw [projIcc_val]
      rfl
    rwa [e] at h
  obtain ⟨G2, W2, G2s, G2i, W2o, W20, W2f, G2b, G2B, G2K⟩ :=
    exists_collar_extension (p := k + 1 + 1) (N := N) c' c'emb c's ci' ic' c'is c'K f1 O' O'o
      fsO' fiO' (fun x => EO' (c'0E x)) (fun x => f1e _ (c'0E x)) B'
      (fun x hx v => by
        have h := inQ x hx v
        have e : f1 (c' (x, v)) = c' (x, v) := V1id _ h.1
        refine ⟨UO' _ h.2 ?_, e⟩
        rw [e]
        exact h.2)
  set f2 := G2.symm.trans f1 with hf2
  have f2s : (stdTotal (k + 1) M).Smooth Γ.total f2 := f1s.comp (smooth_stdTotal G2i)
  have f2i : Γ.total.Smooth (stdTotal (k + 1) M) f2.symm := (smooth_stdTotal G2s).comp f1i
  set S : Set ((M × ℝ) × unitInterval) :=
    (c' '' {z | time z.2 ≤ 1})ᶜ ∪ c' '' {z | (z.1.2 : ℝ) < ε (z.1.1.1, z.1.1.2)} with hS
  have So : IsOpen S := c'K.isOpen_compl.union (c'emb.isOpenMap _ (isOpen_lt
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    (ε.continuous.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst))))))
  have GS : ∀ z ∈ S, G2 z = z := by
    rintro z (h | ⟨w, hw, rfl⟩)
    · exact G2K z h
    · have h : (w.1.2 : ℝ) < ε (w.1.1.1, w.1.1.2) := hw
      exact G2B w.1 (show w.1 ∈ B' from le_of_lt h) w.2
  refine finish f2 f2s f2i ⟨(V1 ∩ S) ∪ G2 '' (c' '' W2),
    (V1o.inter So).union (G2.isOpenMap _ (c'emb.isOpenMap _ W2o)), fun z hz => ?_, ?_⟩
  · rcases hz with h | h
    · have : z.1.1 ∈ range (β : B.carrier → M) := by
        rw [βr]
        exact h.1.1
      obtain ⟨b, hb⟩ := this
      set x : N := ((b, z.1.2), z.2) with hx
      have e : c' (x, atTime 0) = z := by
        rw [c'0]
        exact Prod.ext (Prod.ext hb rfl) rfl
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
        change (w.1.2 : ℝ) < ε (w.1.1.1, w.1.1.2)
        rw [u0]
        exact (hε (w.1.1.1, w.1.1.2)).1
      · exact Or.inl hz
  · rintro z (⟨hz, hzS⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · change f1 (G2.symm z) = z
      have : G2.symm z = z := by
        conv_lhs => rw [← GS z hzS]
        exact G2.symm_apply_apply z
      rw [this, V1id z hz]
    · change f1 (G2.symm (G2 (c' w))) = G2 (c' w)
      rw [G2.symm_apply_apply, W2f w hw]

end Novikov
