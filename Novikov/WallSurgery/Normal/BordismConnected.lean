module

public import Novikov.WallSurgery.Normal.BelowMiddle
public import Novikov.WallSurgery.Realization.FaceRestriction

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism IsCorner)
open Novikov.SmoothCobordism.MorseExistence
open Novikov.WallSurgery.Realization

variable {X : Type v} [TopologicalSpace X] {ξ : ProjectionBundle X} {m : ℕ}

theorem NormalBordant.exists_isConnectedMap [T2Space X] [CWComplex (univ : Set X)]
    [RelCWComplex.Finite (univ : Set X)] {P Q : NormalMap.{u} ξ (m + 1)} (h : NormalBordant P Q)
    {d : ℕ} (hd : 2 * d ≤ m + 2) :
    ∃ (B : CompactManifold.{u} (closedModel m)) (c : RelativeCobordism P.manifold Q.manifold B)
      (G : NormalBordism P Q c), IsConnectedMap d G.map := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨B, c, ⟨G⟩⟩ := h
  obtain ⟨κ, -, -, -, -, -, -, -, -, κc, κi, κl, -, -, -, -, -, -, -, -, κcorner⟩ :=
    exists_cornerData c
  obtain ⟨cs, sm, hid, hrc⟩ := exists_straightening κ κc κl κi.injOn κcorner
  let _ : ChartedSpace (ManifoldHalfSpace (m + 2)) c.total.carrier := cs
  have _ : IsManifold (manifoldModel (m + 2)) ∞ c.total.carrier := sm
  set Zs : CompactManifold.{u} (manifoldModel (m + 2)) :=
    restructure c.total (manifoldModel (m + 2)) with hZs
  let _ : MetricSpace Zs := TopologicalSpace.metrizableSpaceMetric Zs
  obtain ⟨cl, hcl, hcl0⟩ := Novikov.Collaring.exists_boundary_collar (n := m + 1) (M := Zs)
  have tc : Continuous fun q : (manifoldModel (m + 2)).boundary Zs × EuclideanHalfSpace 1 =>
      Collaring.time q.2 :=
    (continuous_apply (A := fun _ : Fin 1 => ℝ) 0).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd))
  set A : Opens c.total.carrier := ⟨cl '' {q | Collaring.time q.2 < 1},
    hcl.isOpenEmbedding.isOpenMap _ (isOpen_lt tc continuous_const)⟩ with hA
  have smoothBd : ∀ z : c.total, (manifoldModel (m + 2)).IsBoundaryPoint (show Zs from z) →
      z ∈ A := by
    intro z hz
    refine ⟨(⟨z, hz⟩, 0), ?_, hcl0 ⟨z, hz⟩⟩
    change (0 : ℝ) < 1
    exact one_pos
  have origin : ∀ n, (cornerDomainModel m).IsBoundaryPoint
      (originC n : ((B ⊕ B) × unitInterval) × unitInterval) := by
    intro n
    have h : originC n ∈ (cornerDomainModel m).boundary
        (((B ⊕ B) × unitInterval) × unitInterval) := by
      rw [ModelWithCorners.boundary_prod]
      refine Or.inl ⟨mem_univ _, ?_⟩
      rw [boundary_Icc]
      exact Or.inl rfl
    exact h
  have originS : ∀ n, (manifoldModel (m + 2)).IsBoundaryPoint (show Zs from κ (originC n)) := by
    intro n
    have b₁ : (halfDomainModel m).IsBoundaryPoint
        (originD n : ((B ⊕ B) × ℝ) × Collaring.Time) := by
      have h : originD n ∈ (halfDomainModel m).boundary (((B ⊕ B) × ℝ) × Collaring.Time) := by
        rw [ModelWithCorners.boundary_of_boundaryless_left]
        refine ⟨mem_univ _, ?_⟩
        change (𝓡∂ 1).IsBoundaryPoint (0 : EuclideanHalfSpace 1)
        rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
        rfl
      exact h
    have k := ((hrc _ (originD_mem n)).isBoundaryPoint_iff hn).1 b₁
    rwa [rootC_originD] at k
  have bdZ : ∀ z : c.total, (manifoldModel (m + 2)).IsBoundaryPoint (show Zs from z) ↔
      (cobordismModel (m + 1)).IsBoundaryPoint z := by
    intro z
    by_cases hz : ∃ n, κ (originC n) = z
    · obtain ⟨n, rfl⟩ := hz
      exact iff_of_true (originS n)
        (((κl _ (originC_mem n)).isBoundaryPoint_iff hn).1 (origin n))
    · exact ((hid z fun n e => hz ⟨n, e⟩).isBoundaryPoint_iff hn).symm
  obtain ⟨ε, ε0, hε⟩ := exists_small_time (K := B ⊕ B) (T := unitInterval × unitInterval) (0, 0)
    (U := (fun p : (B ⊕ B) × (unitInterval × unitInterval) => κ ((p.1, p.2.1), p.2.2)) ⁻¹' A)
    (A.isOpen.preimage (κc.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))))
    fun n => smoothBd _ (originS n)
  set e : ℝ := min (ε / 2) 1 with he
  have e0 : 0 < e := lt_min (half_pos ε0) one_pos
  have e1 : e ≤ 1 := min_le_right _ _
  have sv : ∀ t : unitInterval, (shrinkInterval e t : ℝ) = e * t := coe_shrinkInterval e0.le e1
  have sh0 : shrinkInterval e 0 = 0 := Subtype.ext (by rw [sv, Set.Icc.coe_zero, mul_zero])
  have shc : Continuous (shrinkInterval e) :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have shi : Injective (shrinkInterval e) := fun a b h => by
    have k := congrArg Subtype.val h
    rw [sv, sv] at k
    exact Subtype.ext (mul_left_cancel₀ e0.ne' k)
  have shlt : ∀ t : unitInterval, (shrinkInterval e t : ℝ) < 1 ∨ (t : ℝ) = 1 := fun t => by
    rcases t.2.2.lt_or_eq with h | h
    · rw [sv]
      exact Or.inl (lt_of_le_of_lt (mul_le_of_le_one_left t.2.1 e1) h)
    · exact Or.inr h
  set sc : ((B ⊕ B) × unitInterval) × unitInterval → ((B ⊕ B) × unitInterval) × unitInterval :=
    fun c => ((c.1.1, shrinkInterval e c.1.2), shrinkInterval e c.2) with hsc
  set κe : ((B ⊕ B) × unitInterval) × unitInterval → c.total := κ ∘ sc with hκe
  have scq : ∀ c ∈ cornerQuad, sc c ∈ (cornerQuad : Set (((B ⊕ B) × unitInterval) ×
      unitInterval)) := by
    rintro ⟨⟨n, r⟩, t⟩ ⟨hr, ht⟩
    constructor
    · change (shrinkInterval e r : ℝ) < 1
      rw [sv]
      exact lt_of_le_of_lt (mul_le_of_le_one_left r.2.1 e1) hr
    · change (shrinkInterval e t : ℝ) < 1
      rw [sv]
      exact lt_of_le_of_lt (mul_le_of_le_one_left t.2.1 e1) ht
  have κec : Continuous κe :=
    κc.comp (((continuous_fst.comp continuous_fst).prodMk (shc.comp
      (continuous_snd.comp continuous_fst))).prodMk (shc.comp continuous_snd))
  have κei : Injective κe := fun a b h => by
    obtain ⟨⟨n, r⟩, t⟩ := a
    obtain ⟨⟨n', r'⟩, t'⟩ := b
    have k := κi h
    obtain ⟨k₁, k₂⟩ := Prod.ext_iff.1 k
    obtain ⟨k₃, k₄⟩ := Prod.ext_iff.1 k₁
    change n = n' at k₃
    change shrinkInterval e r = shrinkInterval e r' at k₄
    change shrinkInterval e t = shrinkInterval e t' at k₂
    rw [k₃, shi k₄, shi k₂]
  have κel : ∀ c ∈ cornerQuad,
      IsLocalDiffeomorphAt (cornerDomainModel m) (cobordismModel (m + 1)) ∞ κe c := by
    intro c' hc'
    obtain ⟨⟨n, r⟩, t⟩ := c'
    have h₁ := isLocalDiffeomorphAt_prodMap (isLocalDiffeomorphAt_prodMap
      (show IsLocalDiffeomorphAt (closedModel m) (closedModel m) ∞ (id : B ⊕ B → B ⊕ B) n from
        (Diffeomorph.refl (closedModel m) (B ⊕ B) ∞).isLocalDiffeomorph n)
      (isLocalDiffeomorphAt_shrinkInterval e0 e1 r hc'.1))
      (isLocalDiffeomorphAt_shrinkInterval e0 e1 t hc'.2)
    exact IsLocalDiffeomorphAt.comp (hf := h₁) (hg := κl _ (scq _ hc'))
  have κeA : ∀ c, κe c ∈ A := by
    rintro ⟨⟨n, r⟩, t⟩
    refine hε n (shrinkInterval e r, shrinkInterval e t) ?_
    have small : ∀ s : unitInterval, dist (shrinkInterval e s) 0 < ε := fun s => by
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg (shrinkInterval e s).2.1, sv]
      exact lt_of_le_of_lt (mul_le_of_le_one_right e0.le s.2.2)
        ((min_le_left _ _).trans_lt (half_lt_self ε0))
    rw [Prod.dist_eq]
    exact max_lt (small r) (small t)
  have κeo : ∀ n, κe (originC n) = κ (originC n) := fun n => by
    change κ ((n, shrinkInterval e 0), shrinkInterval e 0) = κ ((n, 0), 0)
    rw [sh0]
  have hide : ∀ x : c.total, (∀ n, κe (originC n) ≠ x) →
      IsLocalDiffeomorphAt (cobordismModel (m + 1)) (manifoldModel (m + 2)) ∞
        (id : c.total → c.total) x :=
    fun x hx => hid x fun n h => hx n ((κeo n).trans h)
  have e2 : (0 : ℝ) < e ^ 2 := pow_pos e0 2
  set S : ((B ⊕ B) × ℝ) × Collaring.Time → ((B ⊕ B) × ℝ) × Collaring.Time :=
    Prod.map (Prod.map id fun a => e ^ 2 * a) (halfScale (e ^ 2)) with hS
  have Sq : ∀ c' ∈ (cornerQuad : Set (((B ⊕ B) × unitInterval) × unitInterval)),
      S (sqD c') = sqD (sc c') := by
    rintro ⟨⟨n, r⟩, t⟩ -
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change e ^ 2 * ((r : ℝ) ^ 2 - (t : ℝ) ^ 2) =
        (shrinkInterval e r : ℝ) ^ 2 - (shrinkInterval e t : ℝ) ^ 2
      rw [sv, sv]
      ring
    · have h₁ : Collaring.time (Collaring.atTime (2 * (r : ℝ) * (t : ℝ))) = 2 * r * t :=
        Collaring.time_atTime_of_nonneg (mul_nonneg (mul_nonneg zero_le_two r.2.1) t.2.1)
      change Collaring.atTime (e ^ 2 * Collaring.time (Collaring.atTime (2 * (r : ℝ) * (t : ℝ)))) =
        Collaring.atTime (2 * (shrinkInterval e r : ℝ) * (shrinkInterval e t : ℝ))
      rw [h₁, sv, sv]
      congr 1
      ring
  have hrce : ∀ y ∈ halfDisc, IsLocalDiffeomorphAt (halfDomainModel m)
      (manifoldModel (m + 2)) ∞ (fun y => κe (rootC y)) y := by
    intro y hy
    have Sm : ∀ z ∈ (halfDisc : Set (((B ⊕ B) × ℝ) × Collaring.Time)),
        S z ∈ (halfDisc : Set (((B ⊕ B) × ℝ) × Collaring.Time)) ∧
          κ (rootC (S z)) = κe (rootC z) := by
      intro z hz
      have h : S z = sqD (sc (rootC z)) := by
        rw [← Sq _ (rootC_mem hz), sqD_rootC hz]
      rw [h]
      exact ⟨sqD_mem (scq _ (rootC_mem hz)), by
        rw [rootC_sqD]
        rfl⟩
    have Sl : IsLocalDiffeomorphAt (halfDomainModel m) (halfDomainModel m) ∞ S y := by
      obtain ⟨⟨n, a⟩, τ⟩ := y
      set L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (e ^ 2) e2.ne') with hL
      exact isLocalDiffeomorphAt_prodMap (isLocalDiffeomorphAt_prodMap
        (show IsLocalDiffeomorphAt (closedModel m) (closedModel m) ∞ (id : B ⊕ B → B ⊕ B) n from
          (Diffeomorph.refl (closedModel m) (B ⊕ B) ∞).isLocalDiffeomorph n)
        (show IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun a => e ^ 2 * a) a from
          L.toDiffeomorph.isLocalDiffeomorph a))
        ((halfScaleDiffeo (e ^ 2) e2).isLocalDiffeomorph τ)
    have h := IsLocalDiffeomorphAt.comp (hf := Sl) (hg := hrc _ (Sm y hy).1)
    refine isLocalDiffeomorphAt_congr' h ?_
    filter_upwards [isOpen_halfDisc.mem_nhds hy] with z hz
    exact (Sm z hz).2
  obtain ⟨T, hTc, hTc', -, hTf⟩ := exists_roundingIso κe κec κel hrce κei.injOn hide
  set E₀ : Model m ≃L[ℝ] (Fin (m + 2) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_model, finrank_fin_fun]) with hE₀
  set ψ : C(c.total, X) := G.map with hψd
  set Ft := pullFraming (I := manifoldModel (m + 2)) (M := c.total.carrier) G.framing
    (ContinuousMap.id c.total) (fun x => (T x).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin G.stab → ℝ)))
    ((hTc.comp continuous_fst).prodMk continuous_snd)
    (E₀.prodCongr ((ContinuousLinearEquiv.refl ℝ (Fin ξ.rank → ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin G.stab → ℝ)))) with hFt
  set Pt : NormalMap.{u} ξ (m + 2) :=
    ⟨restructure c.total (manifoldModel (m + 2)), ψ, G.stab, Ft⟩ with hPt
  obtain ⟨P', hN, hconn⟩ := exists_normalBordant_isConnectedMap Pt (d := d) (by omega)
  obtain ⟨B₂, c₂, ⟨G₂⟩⟩ := hN
  obtain ⟨Zc, Zi, Z0, Zl, Zr⟩ := boundaryStrip_spec (V := Zs) hcl hcl0 c₂.boundary₀
  obtain ⟨colU, Uc, Ui, U0, Ul⟩ := exists_boundaryStrip P'.manifold c₂.boundary₁
  set colZ : B₂ × unitInterval → c.total := boundaryStrip (V := Zs) cl c₂.boundary₀ with hcolZ
  have hAc : (A : Set c.total) = colZ '' {p | (p.2 : ℝ) < 1} := Zr.symm
  obtain ⟨Λ, cu, smu, T', Λcol, Λi, Λc, Λs, bdU, T'c, compat⟩ :=
    exists_cornerTransfer (Z := c.total.carrier) (U := P'.manifold) κe κec κei κel hrce hide T hTc'
      hTf colZ Zi Zl colU Ui Ul A hAc κeA
  let _ : ChartedSpace (ModelProd (ManifoldHalfSpace (m + 1)) (EuclideanHalfSpace 1))
      P'.manifold.carrier := cu
  have _ : IsManifold (cobordismModel (m + 1)) ∞ P'.manifold.carrier := smu
  set Uk : CompactManifold.{u} (cobordismModel (m + 1)) :=
    restructure P'.manifold (cobordismModel (m + 1)) with hUk
  have Λcont : Continuous Λ := continuous_iff_continuousAt.2 fun a =>
    (Λs a).contMDiffAt.continuousAt
  have bdA : ∀ z : c.total, (cobordismModel (m + 1)).IsBoundaryPoint z → z ∈ A := fun z hz =>
    smoothBd z ((bdZ z).2 hz)
  have bdβ : ∀ z : c.total, (cobordismModel (m + 1)).IsBoundaryPoint z →
      ∃ b, c₂.boundary₀.toFun b = z := by
    intro z hz
    have h : (show Zs from z) ∈ range c₂.boundary₀.toFun := by
      rw [c₂.boundary₀.range_eq]
      exact (bdZ z).2 hz
    exact h
  have βbd : ∀ b, (cobordismModel (m + 1)).IsBoundaryPoint
      (show c.total from c₂.boundary₀.toFun b) := by
    intro b
    refine (bdZ _).1 ?_
    have h : c₂.boundary₀.toFun b ∈ (manifoldModel (m + 2)).boundary Zs := by
      rw [← c₂.boundary₀.range_eq]
      exact mem_range_self _
    exact h
  have Λβ : ∀ (a : A) (b : B₂), c₂.boundary₀.toFun b = a.1 → Λ a = c₂.boundary₁.toFun b :=
    fun a b h => (Λcol a (b, 0) (by simp) ((Z0 b).trans h)).trans (U0 b)
  have hψΛ : ∀ a : A, (cobordismModel (m + 1)).IsBoundaryPoint a.1 → P'.map (Λ a) = ψ a.1 := by
    intro a ha
    obtain ⟨b, hb⟩ := bdβ a.1 ha
    rw [Λβ a b hb, ← hb]
    have h₁ := G₂.map_upper (c₂.boundary₁.toFun b)
    have h₂ := G₂.map_side b 0
    have h₃ := G₂.map_side b 1
    rw [c₂.side_one] at h₃
    exact h₁.symm.trans h₃
  have faceBd : ∀ x : c.total, x ∈ range c.lower ∨ x ∈ range c.side ∨ x ∈ range c.upper →
      (cobordismModel (m + 1)).IsBoundaryPoint x := by
    intro x hx
    have h : x ∈ (cobordismModel (m + 1)).boundary c.total := by
      rw [c.boundary_total]
      rcases hx with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    exact h
  have lowA : ∀ v, c.lower v ∈ A := fun v => bdA _ (faceBd _ (Or.inl (mem_range_self v)))
  have sideA : ∀ p, c.side p ∈ A := fun p => bdA _ (faceBd _ (Or.inr (Or.inl (mem_range_self p))))
  have upA : ∀ w, c.upper w ∈ A := fun w =>
    bdA _ (faceBd _ (Or.inr (Or.inr (mem_range_self w))))
  set lo : P.manifold → Uk := fun v => Λ ⟨c.lower v, lowA v⟩ with hlo
  set up : Q.manifold → Uk := fun w => Λ ⟨c.upper w, upA w⟩ with hup
  set si : B × unitInterval → Uk := fun p => Λ ⟨c.side p, sideA p⟩ with hsi
  have Λeq : ∀ a a' : A, Λ a = Λ a' → (a : c.total) = a' := fun a a' h => congrArg Subtype.val (Λi h)
  set c₃ : RelativeCobordism P.manifold Q.manifold B := {
    boundary₀ := c.boundary₀
    boundary₁ := c.boundary₁
    total := Uk
    lower := lo
    upper := up
    side := si
    lower_isSmoothEmbedding := isSmoothEmbedding_comp_opens
      (M := P.manifold.carrier) (N := c.total.carrier) (P := P'.manifold.carrier)
      c.lower_isSmoothEmbedding A lowA Λc Λi
    upper_isSmoothEmbedding := isSmoothEmbedding_comp_opens
      (M := Q.manifold.carrier) (N := c.total.carrier) (P := P'.manifold.carrier)
      c.upper_isSmoothEmbedding A upA Λc Λi
    side_isSmoothEmbedding := isSmoothEmbedding_comp_opens
      (M := B.carrier × unitInterval) (N := c.total.carrier) (P := P'.manifold.carrier)
      c.side_isSmoothEmbedding A sideA Λc Λi
    disjoint_lower_upper := by
      refine Set.disjoint_left.2 ?_
      rintro x ⟨v, rfl⟩ ⟨w, h⟩
      have k := Λeq _ _ h
      exact Set.disjoint_left.1 c.disjoint_lower_upper (mem_range_self v) ⟨w, k⟩
    side_zero := fun b => congrArg Λ (Subtype.ext (c.side_zero b))
    side_one := fun b => congrArg Λ (Subtype.ext (c.side_one b))
    eq_zero_of_side_mem_lower := by
      rintro p ⟨v, h⟩
      exact c.eq_zero_of_side_mem_lower p ⟨v, Λeq _ _ h⟩
    eq_one_of_side_mem_upper := by
      rintro p ⟨w, h⟩
      exact c.eq_one_of_side_mem_upper p ⟨w, Λeq _ _ h⟩
    boundary_total := by
      ext x
      have key : (cobordismModel (m + 1)).IsBoundaryPoint (show Uk from x) ↔
          x ∈ range c₂.boundary₁.toFun := by
        refine (bdU x).trans ?_
        rw [c₂.boundary₁.range_eq]
        rfl
      refine key.trans ⟨?_, ?_⟩
      · rintro ⟨b, rfl⟩
        have h : (show c.total from c₂.boundary₀.toFun b) ∈
            (cobordismModel (m + 1)).boundary c.total := βbd b
        rw [c.boundary_total] at h
        have go : ∀ (a : A), (a : c.total) = c₂.boundary₀.toFun b →
            Λ a = c₂.boundary₁.toFun b := fun a ha => Λβ a b ha.symm
        rcases h with (⟨v, hv⟩ | ⟨p, hp⟩) | ⟨w, hw⟩
        · exact Or.inl (Or.inl ⟨v, go ⟨c.lower v, lowA v⟩ hv⟩)
        · exact Or.inl (Or.inr ⟨p, go ⟨c.side p, sideA p⟩ hp⟩)
        · exact Or.inr ⟨w, go ⟨c.upper w, upA w⟩ hw⟩
      · have go : ∀ (a : A), (cobordismModel (m + 1)).IsBoundaryPoint a.1 →
            Λ a ∈ range c₂.boundary₁.toFun := fun a ha => by
          obtain ⟨b, hb⟩ := bdβ a.1 ha
          exact ⟨b, (Λβ a b hb).symm⟩
        rintro ((⟨v, rfl⟩ | ⟨p, rfl⟩) | ⟨w, rfl⟩)
        · exact go _ (faceBd _ (Or.inl (mem_range_self v)))
        · exact go _ (faceBd _ (Or.inr (Or.inl (mem_range_self p))))
        · exact go _ (faceBd _ (Or.inr (Or.inr (mem_range_self w))))
    isCorner_side_zero := fun b => isCorner_of_isLocalDiffeomorphAt (k := m)
      (W := A) (W' := Uk) (Φ := Λ) (y := ⟨c.side (b, 0), sideA (b, 0)⟩) (Λc _)
      (c.isCorner_side_zero b)
    isCorner_side_one := fun b => isCorner_of_isLocalDiffeomorphAt (k := m)
      (W := A) (W' := Uk) (Φ := Λ) (y := ⟨c.side (b, 1), sideA (b, 1)⟩) (Λc _)
      (c.isCorner_side_one b) } with hc₃
  set F₃ : StableFraming (cobordismModel (m + 1)) (M := P'.manifold.carrier)
      (ξ.pullback (show C(P'.manifold.carrier, X) from P'.map)) P'.stab :=
    pullFraming (I := cobordismModel (m + 1)) (M := P'.manifold.carrier) P'.framing
    (ContinuousMap.id P'.manifold.carrier) (fun x => (T' x).symm.prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin P'.stab → ℝ)))
    ((T'c.comp continuous_fst).prodMk continuous_snd)
    (E₀.symm.prodCongr ((ContinuousLinearEquiv.refl ℝ (Fin ξ.rank → ℝ)).prodCongr
      (ContinuousLinearEquiv.refl ℝ (Fin P'.stab → ℝ)))) with hF₃
  have inward : ∀ (M : CompactManifold.{u} (manifoldModel (m + 1))) (f : M → c.total)
      (hfA : ∀ x, f x ∈ A)
      (ν : (x : M) → TangentSpace (cobordismModel (m + 1)) (f x)),
      Manifold.IsSmoothEmbedding (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f →
      IsInwardNormal (manifoldModel (m + 1)) (cobordismModel (m + 1)) f ν →
      IsInwardNormal (manifoldModel (m + 1)) (cobordismModel (m + 1)) (N := P'.manifold.carrier)
        (fun x => Λ ⟨f x, hfA x⟩)
        (fun x => mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩
          (ν x)) := by
    intro M f hfA ν hf hν
    have fs : ContMDiff (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f :=
      hf.isImmersion.contMDiff
    have df : ∀ (x : M) (u : Fin (m + 1) → ℝ), (show Model m from
        mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) (M' := P'.manifold.carrier)
          (fun x => Λ ⟨f x, hfA x⟩) x u) =
        mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩
          (show Model m from mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f x u) := by
      intro x u
      obtain ⟨k, s, so, ms, sm', -, hs⟩ := exists_ambient (W := P'.manifold.carrier) Λc ⟨f x, hfA x⟩
      have eq : (fun x => (Λ ⟨f x, hfA x⟩ : P'.manifold.carrier)) =ᶠ[𝓝 x] k ∘ f := by
        filter_upwards [fs.continuous.continuousAt.preimage_mem_nhds (so.mem_nhds ms)] with y hy
        obtain ⟨hz, e, -⟩ := hs (f y) hy
        exact e.symm
      have c' := mfderiv_comp x ((sm'.contMDiffAt (so.mem_nhds ms)).mdifferentiableAt hn)
        (fs.mdifferentiableAt hn)
      rw [eq.mfderiv_eq]
      obtain ⟨hz, -, d'⟩ := hs (f x) ms
      exact (DFunLike.congr_fun c' u).trans (d' _)
    refine ⟨continuous_tangent_opens (I := cobordismModel (m + 1)) (W := P'.manifold.carrier) Λc hfA
      hν.continuous, fun x => ?_, fun x => ?_⟩
    · obtain ⟨k, s, so, ms, sm', -, hs⟩ := exists_ambient (W := P'.manifold.carrier) Λc ⟨f x, hfA x⟩
      obtain ⟨hz, e, d'⟩ := hs (f x) ms
      have h := cone_map (k := m) (W := c.total.carrier) (W' := P'.manifold.carrier) (Φ := k) (y := f x)
        ((sm'.contMDiffAt (so.mem_nhds ms)).mdifferentiableAt hn) (hν.mem_cone x)
      have v := d' (show Model m from ν x)
      exact Eq.subst (motive := fun w : Model m => w ∈ posTangentConeAt
        (range (cobordismModel (m + 1))) (extChartAt (cobordismModel (m + 1))
          (show P'.manifold.carrier from Λ ⟨f x, hfA x⟩) (Λ ⟨f x, hfA x⟩))) v
        (Eq.subst (motive := fun y : P'.manifold.carrier => (show Model m from
          mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) k (f x) (ν x)) ∈
            posTangentConeAt (range (cobordismModel (m + 1)))
              (extChartAt (cobordismModel (m + 1)) (show P'.manifold.carrier from y) y)) e h)
    · rintro ⟨u, hu⟩
      refine hν.notMem_range x ⟨u, ?_⟩
      exact ((Λc ⟨f x, hfA x⟩).mfderivToContinuousLinearEquiv hn).injective
        ((df x u).symm.trans hu)
  have restrict : ∀ (M : CompactManifold.{u} (manifoldModel (m + 1))) (f : M → c.total)
      (hf : Manifold.IsSmoothEmbedding (manifoldModel (m + 1)) (cobordismModel (m + 1)) ∞ f)
      (hfA : ∀ x, f x ∈ A) (hfb : ∀ x, (cobordismModel (m + 1)).IsBoundaryPoint (f x))
      (ν : (x : M) → TangentSpace (cobordismModel (m + 1)) (f x))
      (hνc : Continuous fun x => (⟨f x, ν x⟩ : TangentBundle (cobordismModel (m + 1)) c.total))
      (hνr : ∀ x, ν x ∉ range (mfderiv (manifoldModel (m + 1)) (cobordismModel (m + 1)) f x))
      (φ : C(M, X)) (hφ : ∀ x, ψ (f x) = φ x)
      (F : StableFraming (manifoldModel (m + 1)) (ξ.pullback φ) (G.stab + 1)),
      IsBoundaryRestriction (N := c.total) G.framing f ν F →
      ∃ F₁ : StableFraming (manifoldModel (m + 1)) (ξ.pullback φ) (P'.stab + 1),
        IsBoundaryRestriction (N := Uk) F₃ (fun x => Λ ⟨f x, hfA x⟩)
          (fun x => mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ ⟨f x, hfA x⟩ (ν x))
          F₁ ∧ F.StablyHomotopic F₁ := by
    intro M f hf hfA hfb ν hνc hνr φ hφ F hF
    have fc : Continuous f := hf.isImmersion.contMDiff.continuous
    have hfr : ∀ x, f x ∈ range (show B₂ → c.total from c₂.boundary₀.toFun) := fun x =>
      bdβ _ (hfb x)
    have k : ∀ x, P'.map (Λ ⟨f x, hfA x⟩) = ψ (f x) := fun x => hψΛ _ (hfb x)
    refine exists_face_restriction c.total ψ G.framing Ft P' c₂ G₂ A Λ Λc Λs T T' hTc' compat
      colZ colU Zc Z0 Zl Uc U0 Ul Λcol E₀ (fun _ _ _ _ => rfl) F₃ (fun _ _ _ _ => rfl) M f hf hfA
      hfr ν hνc hνr φ hφ k F hF
  have lowbd : ∀ v, (cobordismModel (m + 1)).IsBoundaryPoint (c.lower v) := fun v =>
    faceBd _ (Or.inl (mem_range_self v))
  have upbd : ∀ w, (cobordismModel (m + 1)).IsBoundaryPoint (c.upper w) := fun w =>
    faceBd _ (Or.inr (Or.inr (mem_range_self w)))
  set G₃ : NormalBordism P Q c₃ := {
    map := P'.map
    map_lower := fun x => (hψΛ _ (lowbd x)).trans (G.map_lower x)
    map_upper := fun x => (hψΛ _ (upbd x)).trans (G.map_upper x)
    map_side := fun b t => (hψΛ _ (faceBd _ (Or.inr (Or.inl (mem_range_self (b, t)))))).trans
      (G.map_side b t)
    stab := P'.stab
    framing := F₃
    inward := fun x => mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ
      ⟨c.lower x, lowA x⟩ (G.inward x)
    isInwardNormal_inward := inward P.manifold c.lower lowA G.inward c.lower_isSmoothEmbedding
      G.isInwardNormal_inward
    restrict_lower := by
      obtain ⟨F, hF, hs⟩ := G.restrict_lower
      obtain ⟨F₁, h₁, h₂⟩ := restrict P.manifold c.lower c.lower_isSmoothEmbedding lowA lowbd
        G.inward G.isInwardNormal_inward.continuous G.isInwardNormal_inward.notMem_range P.map
        G.map_lower F hF
      exact ⟨F₁, h₁, hs.trans h₂⟩
    inward' := fun x => mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ
      ⟨c.upper x, upA x⟩ (G.inward' x)
    isInwardNormal_inward' := inward Q.manifold c.upper upA G.inward' c.upper_isSmoothEmbedding
      G.isInwardNormal_inward'
    restrict_upper := by
      obtain ⟨F, hF, hs⟩ := G.restrict_upper
      have νc : Continuous fun x => (⟨c.upper x, -G.inward' x⟩ :
          TangentBundle (cobordismModel (m + 1)) c.total) := by
        refine (continuous_smul_tangent G.isInwardNormal_inward'.continuous
          (continuous_const (y := (-1 : ℝ)))).congr fun x => ?_
        have e : (-1 : ℝ) • (show Model m from G.inward' x) = -(show Model m from G.inward' x) :=
          neg_one_smul ℝ _
        exact congrArg (fun w : Model m => (⟨c.upper x, w⟩ :
          TangentBundle (cobordismModel (m + 1)) c.total)) e
      have νr : ∀ x, -G.inward' x ∉ range (mfderiv (manifoldModel (m + 1))
          (cobordismModel (m + 1)) c.upper x) := by
        rintro x ⟨u, hu⟩
        refine G.isInwardNormal_inward'.notMem_range x ⟨-u, ?_⟩
        rw [map_neg, hu, neg_neg]
      obtain ⟨F₁, h₁, h₂⟩ := restrict Q.manifold c.upper c.upper_isSmoothEmbedding upA upbd
        (fun x => -G.inward' x) νc νr Q.map G.map_upper F hF
      refine ⟨F₁, h₁.congr rfl fun x => ?_, hs.trans h₂⟩
      exact map_neg (mfderiv (cobordismModel (m + 1)) (cobordismModel (m + 1)) Λ
        ⟨c.upper x, upA x⟩) (G.inward' x) } with hG₃
  exact ⟨B, c₃, G₃, hconn⟩

end Novikov.WallSurgery.Normal
