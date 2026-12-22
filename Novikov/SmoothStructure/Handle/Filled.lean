module

public import Novikov.SmoothStructure.Handle.Layer
public import Novikov.SmoothStructure.Handle.Squeezed

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem isSliceOf_comap_of_factor {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {M N D P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace D] [TopologicalSpace P] {σ : DiffStructure I N}
    {L : DiffStructure (I.prod J) D} {F : M × P → D} (hF : IsOpenEmbedding F)
    {G : N × P → D} (hG : IsOpenEmbedding G) {p : P} (h : σ.IsSliceOf (L.comap G hG) p)
    {f : M → N} (hf : IsOpenEmbedding f) (e : ∀ x, F (x, p) = G (f x, p)) :
    (σ.comap f hf).IsSliceOf (L.comap F hF) p := by
  have j1 : σ.Smooth (L.comap G hG) fun y => (y, p) := by
    let _ := σ.chartedSpace
    let _ := (L.comap G hG).chartedSpace
    exact h.1
  have ee : (F ∘ fun x => (x, p)) = G ∘ (fun y => (y, p)) ∘ f := funext e
  have j : (σ.comap f hf).Smooth (L.comap F hF) fun x => (x, p) := by
    refine smooth_into_comap hF ?_
    rw [ee]
    exact (L.smooth_comap hG).comp (j1.comp (σ.smooth_comap hf))
  refine ⟨j, fun x => ?_⟩
  let _ := (σ.comap f hf).chartedSpace
  let _ := σ.chartedSpace
  let _ := (L.comap G hG).chartedSpace
  let _ := (L.comap F hF).chartedSpace
  let _ := L.chartedSpace
  have dj : MDifferentiableAt I (I.prod J) (fun y : M => (y, p)) x :=
    ((j : ContMDiff I (I.prod J) ∞ fun y : M => (y, p)) x).mdifferentiableAt (by simp)
  have dF : MDifferentiableAt (I.prod J) (I.prod J) F (x, p) :=
    ((L.smooth_comap hF : ContMDiff (I.prod J) (I.prod J) ∞ F) (x, p)).mdifferentiableAt (by simp)
  have dG : MDifferentiableAt (I.prod J) (I.prod J) G (f x, p) :=
    ((L.smooth_comap hG : ContMDiff (I.prod J) (I.prod J) ∞ G) (f x, p)).mdifferentiableAt
      (by simp)
  have dj1 : MDifferentiableAt I (I.prod J) (fun y : N => (y, p)) (f x) :=
    ((j1 : ContMDiff I (I.prod J) ∞ fun y : N => (y, p)) (f x)).mdifferentiableAt (by simp)
  have df : MDifferentiableAt I I f x :=
    ((σ.smooth_comap hf : ContMDiff I I ∞ f) x).mdifferentiableAt (by simp)
  have iG : Injective (mfderiv (I.prod J) (I.prod J) G (f x, p)) := by
    have a := injective_mfderiv_comapLocal L hG.isLocalHomeomorph (f x, p)
    rwa [← comap_eq_comapLocal] at a
  have if' : Injective (mfderiv I I f x) := by
    have a := injective_mfderiv_comapLocal σ hf.isLocalHomeomorph x
    rwa [← comap_eq_comapLocal] at a
  have key : Injective (mfderiv I (I.prod J) (F ∘ fun y : M => (y, p)) x) := by
    have dj1f : MDifferentiableAt I (I.prod J) ((fun y : N => (y, p)) ∘ f) x := dj1.comp x df
    rw [ee, mfderiv_comp x dG dj1f, mfderiv_comp x dj1 df]
    exact iG.comp ((h.2 (f x)).comp if')
  rw [mfderiv_comp x dF dj] at key
  exact Injective.of_comp key

theorem comap_congr {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [TopologicalSpace N]
    (τ : DiffStructure I N) {f g : M → N} (e : f = g) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) : τ.comap f hf = τ.comap g hg := by
  subst e
  rfl

theorem layer_std {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) {δ : ℝ}
    (L : DiffStructure ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)) (layerDomain h c δ))
    (Lb : ∀ U : Opens (layerDomain h c δ),
      (∀ z ∈ U, (z.1.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) z.1.1‖) →
      L.restrict U = ((ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1))
        (TorusDomain h × unitInterval)).restrict (layerDomain h c δ)).restrict U)
    (M : Type) [TopologicalSpace M] (i : M → layerDomain h c δ) (hi : IsOpenEmbedding i)
    (hm : ∀ m, ((i m).1.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) (i m).1.1‖)
    (hv : IsOpenEmbedding fun m => (i m).1) :
    L.comap i hi = (ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1))
      (TorusDomain h × unitInterval)).comap _ hv := by
  let U' : Opens (layerDomain h c δ) := ⟨range i, hi.isOpen_range⟩
  have a := Lb U' (by
    rintro _ ⟨m, rfl⟩
    exact hm m)
  let c : M → U' := fun m => ⟨i m, mem_range_self m⟩
  have co : IsOpenEmbedding c :=
    IsOpenEmbedding.of_comp c U'.isOpen.isOpenEmbedding_subtypeVal hi
  have l : L.comap i hi = (L.restrict U').comap c co := by
    unfold DiffStructure.restrict
    rw [comap_comp]
    rfl
  rw [l, a]
  unfold DiffStructure.restrict
  rw [comap_comp, comap_comp]
  rfl

theorem exists_filled_layer {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) (hq : 3 ≤ q) {δ : ℝ}
    (δ0 : 0 < δ) (δ2 : δ < 1 / 2)
    (L : DiffStructure ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)) (layerDomain h c δ))
    (La : ∀ z : layerDomain h c δ,
      z.1.1 ∉ (manifoldModel (q + 1 + 1)).boundary (TorusDomain h) →
        ∀ d ∈ L.atlas, z ∈ d.source → ¬CornerAt d z)
    (Lb : ∀ U : Opens (layerDomain h c δ),
      (∀ z ∈ U, (z.1.2 : ℝ) < δ ∨ c < ‖first (torusConstraint h) z.1.1‖) →
      L.restrict U = ((ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1))
        (TorusDomain h × unitInterval)).restrict (layerDomain h c δ)).restrict U)
    (Lc : ∀ O : Opens (TorusDomain h), (∀ p ∈ O, p ∉ layerBad h c) →
      ∃ (σ₁ : DiffStructure (manifoldModel (q + 1 + 1)) O)
        (Γ₁ : (ofChartedSpace (manifoldModel (q + 1 + 1)) O).Concordance σ₁),
        ∀ (j : O × unitInterval → layerDomain h c δ) (hj : IsOpenEmbedding j),
          (∀ w, (j w).1 = ((w.1 : TorusDomain h), w.2)) → Γ₁.total = L.comap j hj)
    (Y : Opens (TorusDomain h)) (e : Y ≃ₜ EuclideanSpace ℝ (Fin (q + 1 + 1)))
    (es : ContMDiff (manifoldModel (q + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) ∞ e)
    (ei : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) (manifoldModel (q + 1 + 1)) ∞ e.symm)
    (hbad : ∀ p ∈ layerBad h c, ∃ hp : p ∈ Y, ‖e ⟨p, hp⟩‖ ≤ 1)
    (hY : ∀ p ∈ Y, ‖first (torusConstraint h) p‖ < 1) :
    ∃ (σf : DiffStructure (manifoldModel (q + 1 + 1)) Y)
      (Γf : (ofChartedSpace (manifoldModel (q + 1 + 1)) Y).Concordance σf) (R l : ℝ),
      1 ≤ R ∧ 0 < l ∧ l < δ ∧
      (∀ (M : Type) [TopologicalSpace M] (a : M → Y × unitInterval) (ha : IsOpenEmbedding a)
        (b : M → layerDomain h c δ) (hb : IsOpenEmbedding b),
        (∀ m, (b m).1 = (((a m).1 : TorusDomain h), (a m).2)) → (∀ m, R < ‖e (a m).1‖) →
        Γf.total.comap a ha = L.comap b hb) ∧
      ∀ W : Opens (Y × unitInterval), (∀ z ∈ W, (z.2 : ℝ) < l) →
        Γf.total.restrict W
          = (ofChartedSpace ((manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)) (Y × unitInterval)).restrict
            W := by
  let V := TorusDomain h
  let D := layerDomain h c δ
  let JT := (manifoldModel (q + 1 + 1)).prod (𝓡∂ 1)
  let ST := ofChartedSpace JT (V × unitInterval)
  have Lstd := layer_std h c L Lb
  let Z : Opens Y := ⟨{y | e y ≠ 0}, isOpen_ne.preimage e.continuous⟩
  have hZ : ∀ y, y ∈ Z ↔ e y ≠ 0 := fun y => Iff.rfl
  obtain ⟨Rs, δ', δ'0, F0, F0o, Fid, F1, Fbad, FY, Ftop⟩ :=
    exists_squeezed_embedding Y e Z hZ (layerBad h c) hbad δ0 (by linarith : δ < 1)
  have F0D : ∀ w, F0 w ∈ D := fun w c => Fbad w ⟨c.1, c.2⟩
  let F : Z × unitInterval → D := fun w => ⟨F0 w, F0D w⟩
  have Fo : IsOpenEmbedding F :=
    IsOpenEmbedding.of_comp F D.isOpen.isOpenEmbedding_subtypeVal F0o
  have YV : IsOpenEmbedding (Prod.map (Subtype.val : Y → V) (id : unitInterval → _)) :=
    Y.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have ZY : IsOpenEmbedding (Prod.map (Subtype.val : Z → Y) (id : unitInterval → _)) :=
    Z.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let SZ := ofChartedSpace (manifoldModel (q + 1 + 1)) Z
  let STZ := ofChartedSpace JT (Z × unitInterval)
  let STY := ofChartedSpace JT (Y × unitInterval)
  have stY : ST.comap _ YV = STY := ofChartedSpace_comap_opens Y YV
  have stZ : STY.comap _ ZY = STZ := ofChartedSpace_comap_opens Z ZY
  have stZV : ST.comap _ (YV.comp ZY) = STZ := by
    rw [← stZ, ← stY, comap_comp]
  let A := L.comap F Fo
  have bdV : ∀ p ∈ Y, p ∉ (manifoldModel (q + 1 + 1)).boundary V := by
    intro p hp c
    have a := (mem_boundary_iff (torusConstraint h) p).1 c
    exact (hY p hp).ne a
  have bdZ : SZ.boundary = ∅ := by
    rw [SZ.boundary_eq, boundary_opens, boundary_opens]
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact bdV _ z.1.2 hz
  have corners : A.HasProductCorners SZ.boundary interval.boundary := by
    refine hasProductCorners_of_charts (k := q + 1) fun w => ?_
    obtain ⟨c, hc, xc⟩ := L.cover (F w)
    have : Nonempty (Z × unitInterval) := ⟨w⟩
    have nb : (F w).1.1 ∉ (manifoldModel (q + 1 + 1)).boundary V := bdV _ (FY w)
    refine ⟨_, L.mem_atlas_comap Fo hc, ⟨mem_univ _, xc⟩, ?_⟩
    rw [bdZ]
    refine iff_of_false (fun cn => ?_) fun hh => hh.1
    exact La (F w) nb c hc xc cn
  let t0 := min (min δ δ') (1 / 2) / 2
  have t00 : 0 < t0 := div_pos (lt_min (lt_min δ0 δ'0) (by norm_num)) two_pos
  have m1 : min (min δ δ') (1 / 2 : ℝ) ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : min (min δ δ') (1 / 2 : ℝ) ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : min (min δ δ') (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have t01 : t0 < 1 := by
    change min (min δ δ') (1 / 2) / 2 < 1
    linarith
  have t0d : t0 < δ := by
    change min (min δ δ') (1 / 2) / 2 < δ
    change 0 < min (min δ δ') (1 / 2) / 2 at t00
    linarith
  have t0d' : t0 < δ' := by
    change min (min δ δ') (1 / 2) / 2 < δ'
    change 0 < min (min δ δ') (1 / 2) / 2 at t00
    linarith
  let U0 : Opens (Z × unitInterval) := ⟨{w | (w.2 : ℝ) < t0},
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
  have F0t : ∀ w : U0, F0 w.1 = ((w.1.1.1 : V), w.1.2) := fun w =>
    Fid w.1 (Or.inr (le_of_lt (lt_trans w.2 t0d')))
  have ha : A.restrict U0 = STZ.restrict U0 := by
    have v : IsOpenEmbedding (Subtype.val : U0 → Z × unitInterval) :=
      U0.isOpen.isOpenEmbedding_subtypeVal
    have v2 : IsOpenEmbedding fun w : U0 => (F w.1).1 := by
      have e1 : (fun w : U0 => (F w.1).1) = (Prod.map Subtype.val id ∘ Prod.map Subtype.val id)
          ∘ Subtype.val := funext F0t
      rw [e1]
      exact (YV.comp ZY).comp v
    have a : A.restrict U0 = L.comap (F ∘ Subtype.val) (Fo.comp v) := comap_comp _ _ _
    have b : L.comap (F ∘ Subtype.val) (Fo.comp v) = ST.comap _ v2 :=
      Lstd U0 _ _ (fun w => Or.inl (by
        change ((F0 w.1).2 : ℝ) < δ
        rw [F0t w]
        exact lt_trans w.2 t0d)) v2
    have c : ST.comap _ v2 = ST.comap _ ((YV.comp ZY).comp v) := by
      congr 1
      exact funext F0t
    rw [a, b, c, ← stZV]
    unfold DiffStructure.restrict
    rw [comap_comp]
  let C : Set V := (fun v => (e.symm v : V)) '' closedBall 0 1
  have Cc : IsCompact C := (isCompact_closedBall _ _).image
    (continuous_subtype_val.comp e.symm.continuous)
  let O1 : Opens V := ⟨Cᶜ, Cc.isClosed.isOpen_compl⟩
  have O1bad : ∀ p ∈ O1, p ∉ layerBad h c := by
    intro p hp c
    obtain ⟨hpY, hn1⟩ := hbad p c
    refine hp ⟨e ⟨p, hpY⟩, mem_closedBall_zero_iff.2 hn1, ?_⟩
    change ((e.symm (e ⟨p, hpY⟩) : Y) : V) = p
    rw [e.symm_apply_apply]
  obtain ⟨σ1, Γ1, hΓ1⟩ := Lc O1 O1bad
  have eO1 : IsOpenEmbedding (Prod.map (Subtype.val : O1 → V) (id : unitInterval → _)) :=
    O1.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have inD1 : ∀ w : O1 × unitInterval, ((w.1 : V), w.2) ∈ D := fun w c => O1bad w.1 w.1.2 c.1
  let k1 : O1 × unitInterval → D := fun w => ⟨((w.1 : V), w.2), inD1 w⟩
  have k1o : IsOpenEmbedding k1 :=
    IsOpenEmbedding.of_comp k1 D.isOpen.isOpenEmbedding_subtypeVal eO1
  have Γ1t : Γ1.total = L.comap k1 k1o := hΓ1 k1 k1o fun _ => rfl
  let f : Z → O1 := fun z => ⟨(F0 (z, 1)).1, Ftop z⟩
  have fo : IsOpenEmbedding f := by
    have c : Continuous f := Continuous.subtype_mk (continuous_fst.comp
      (F0o.continuous.comp (continuous_id.prodMk continuous_const))) _
    refine isOpenEmbedding_iff_continuous_injective_isOpenMap.2 ⟨c, fun a b hab => ?_,
      fun W Wo => ?_⟩
    · have e1 : (F0 (a, 1)).1 = (F0 (b, 1)).1 := (Subtype.ext_iff.1 hab :)
      have e2 : F0 (a, 1) = F0 (b, 1) :=
        Prod.ext e1 (((F1 _).2 rfl).trans ((F1 _).2 rfl).symm)
      exact (Prod.ext_iff.1 (F0o.injective e2)).1
    · have im : f '' W = (fun p : O1 => ((p : V), (1 : unitInterval))) ⁻¹'
          (F0 '' (W ×ˢ univ)) := by
        ext p
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨(z, 1), ⟨hz, mem_univ _⟩, Prod.ext rfl ((F1 _).2 rfl)⟩
        · rintro ⟨w, ⟨hw, -⟩, ew⟩
          have w1 : w.2 = 1 := (F1 w).1 (Prod.ext_iff.1 ew).2
          have we : w = (w.1, 1) := Prod.ext rfl w1
          rw [we] at ew
          exact ⟨w.1, hw, Subtype.ext (Prod.ext_iff.1 ew).1⟩
      rw [im]
      exact (F0o.isOpenMap _ (Wo.prod isOpen_univ)).preimage
        (continuous_subtype_val.prodMk continuous_const)
  have z0 : SZ.IsSliceOf A 0 := by
    have a : SZ.IsSliceOf STZ 0 := by
      have e1 : STZ = SZ.prod interval := ofChartedSpace_prod_interval.symm
      rw [e1]
      exact isSliceOf_prod _ _ _
    exact a.of_restrict_eq (O := U0) ha.symm fun y => show ((0 : unitInterval) : ℝ) < t0 by
      rw [Set.Icc.coe_zero]
      exact t00
  have z1 : (σ1.comap f fo).IsSliceOf A 1 := by
    have a : σ1.IsSliceOf (L.comap k1 k1o) 1 := by
      rw [← Γ1t]
      exact Γ1.slice_one
    refine isSliceOf_comap_of_factor Fo k1o a fo fun z => Subtype.ext ?_
    exact Prod.ext rfl ((F1 _).2 rfl)
  let Γa : SZ.Concordance (σ1.comap f fo) :=
    { total := A, corners := corners, slice_zero := z0, slice_one := z1 }
  obtain ⟨σf, Γf, Rf, fagree, fstd⟩ := exists_fill (q := q) hq (Y := Y) e es ei Z hZ _ Γa t00 t01
    U0 (fun _ => Iff.rfl) ha
  let R' := max (max Rf Rs) 1
  have R1 : 1 ≤ R' := le_max_right _ _
  have Rf' : Rf ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
  have Rs' : Rs ≤ R' := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨σf, Γf, R', t0 / 6, R1, div_pos t00 (by norm_num), lt_trans (by
    change 0 < t0 at t00
    linarith) t0d, ?_, fstd⟩
  intro M _ a ha' b hb hab far
  let W : Opens (Z × unitInterval) := ⟨{w | R' < ‖e w.1.1‖}, isOpen_lt continuous_const
    (e.continuous.comp (continuous_subtype_val.comp continuous_fst)).norm⟩
  have mZ : ∀ m, (a m).1 ∈ Z := fun m => by
    change e _ ≠ 0
    intro c
    have := far m
    rw [c, norm_zero] at this
    exact absurd this (not_lt.2 (le_trans zero_le_one R1))
  let c : M → W := fun m => ⟨(⟨(a m).1, mZ m⟩, (a m).2), far m⟩
  have vW : IsOpenEmbedding (Subtype.val : W → Z × unitInterval) :=
    W.isOpen.isOpenEmbedding_subtypeVal
  have co : IsOpenEmbedding c := IsOpenEmbedding.of_comp c (ZY.comp vW) ha'
  have ag := fagree W (fun z hz => lt_of_le_of_lt Rf' hz) ZY
  change A.restrict W = _ at ag
  have l : Γf.total.comap a ha' = ((Γf.total.comap _ ZY).restrict W).comap c co := by
    unfold DiffStructure.restrict
    rw [comap_comp, comap_comp]
    rfl
  have bF : (F ∘ Subtype.val) ∘ c = b := funext fun m => by
    have far' : Rs ≤ ‖e (c m).1.1.1‖ := le_of_lt (lt_of_le_of_lt Rs' (far m))
    exact Subtype.ext ((Fid (c m).1 (Or.inl far')).trans (hab m).symm)
  have r : (A.restrict W).comap c co = L.comap b hb :=
    ((comap_comp _ _ _).trans (comap_comp _ _ _)).trans (comap_congr L bF _ _)
  exact l.trans ((congrArg (fun τ => τ.comap c co) ag.symm).trans r)

end Novikov
