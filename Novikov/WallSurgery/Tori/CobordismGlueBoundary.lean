module

public import Novikov.WallSurgery.Tori.CobordismGlueData

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (StableFraming)
open _root_.Novikov.WallSurgery.Realization

variable {k n : ℕ}

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

theorem boundary_inl {w : c.data.2.manifold} (hw : w ∈ D.U0) :
    D.inl w ∈ (manifoldModel (k + 1 + n)).boundary D.Space ↔
      w ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold :=
  mem_boundary_iff_of_isLocalDiffeomorphAt (D.isLocalDiffeomorphAt_inl hw)

theorem boundary_inr {w : c'.data.2.manifold} (hw : w ∈ D.U1) :
    D.inr w ∈ (manifoldModel (k + 1 + n)).boundary D.Space ↔
      w ∈ (manifoldModel (k + 1 + n)).boundary c'.data.2.manifold :=
  mem_boundary_iff_of_isLocalDiffeomorphAt (D.isLocalDiffeomorphAt_inr hw)

theorem boundary_e2 {w : c.data.2.manifold} (hw : w ∈ D.U2) :
    D.e2 w ∈ (manifoldModel (k + 1 + n)).boundary D.Space ↔
      w ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold :=
  mem_boundary_iff_of_isLocalDiffeomorphAt (D.isLocalDiffeomorphAt_e2 hw)

theorem notMem_boundary_u {q : y'.manifold} (hq : q ∈ D.inner) :
    D.inl (D.u q) ∉ (manifoldModel (k + 1 + n)).boundary D.Space := by
  obtain ⟨p, hp, hτ, hpq, e⟩ := D.u_of_inner hq
  have hU : D.κ p ∈ D.U3 := mem_image_of_mem _ hp
  rw [← e, mem_boundary_iff_of_isLocalDiffeomorphAt (D.isLocalDiffeomorphAt_e3 hU)]
  have hb := D.notMem_boundary_of_inner hp.1
  have h := D.hκ.isLocalDiffeomorphAt p.1 hb p.2 (lt_trans hp.2.2 (by norm_num))
  have hi : p ∉ ((manifoldModel (k + n)).prod (𝓡∂ 1)).boundary (y'.manifold × unitInterval) := by
    rw [ModelWithCorners.boundary_prod]
    rintro (⟨-, h1⟩ | ⟨h1, -⟩)
    · rw [boundary_Icc] at h1
      rcases h1 with h1 | h1
      · have := congrArg Subtype.val h1
        change (p.2 : ℝ) = 0 at this
        linarith [hp.2.1]
      · have := congrArg Subtype.val h1
        change (p.2 : ℝ) = 1 at this
        linarith [hp.2.2]
    · exact hb h1
  intro hc
  have h1 := h.isInteriorPoint_iff (n := ∞) (by simp)
  have h2 : ((manifoldModel (k + n)).prod (𝓡∂ 1)).IsInteriorPoint p := by
    by_contra c1
    exact hi ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 c1)
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hc (h1.1 h2)

theorem norm_map_face {w : c.data.2.manifold}
    (h : w ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold)
    (hl : ((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0) :
    D.foldT (c.data.2.map w) = c.data.2.map w :=
  Prod.ext (Subtype.ext (foldPt_eq_self (c.data.2.norm_map w h) hl)) rfl

theorem mem_range_u_of_last {w : c.data.2.manifold}
    (h : w ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold)
    (hl : 0 ≤ ((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) :
    w ∈ range D.u := by
  have h1 : w ∈ upperFace c.data.2 := ⟨h, c.data.2.norm_map w h, hl⟩
  exact D.m.range_upper.symm ▸ h1

theorem mem_range_l_of_last {w : c'.data.2.manifold}
    (h : w ∈ (manifoldModel (k + 1 + n)).boundary c'.data.2.manifold)
    (hl : ((c'.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0) :
    w ∈ range D.l := by
  have h1 : w ∈ lowerFace c'.data.2 := ⟨h, c'.data.2.norm_map w h, hl⟩
  exact D.m'.range_lower.symm ▸ h1

theorem foldT'_face {w : c'.data.2.manifold}
    (h : w ∈ (manifoldModel (k + 1 + n)).boundary c'.data.2.manifold)
    (hl : 0 ≤ ((c'.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) :
    D.foldT' (c'.data.2.map w) = c'.data.2.map w := by
  have h1 : D.foldT (targetReflection k n (c'.data.2.map w)) =
      targetReflection k n (c'.data.2.map w) := by
    refine Prod.ext (Subtype.ext (foldPt_eq_self ?_ ?_)) rfl
    · rw [targetReflection_fst, LinearIsometryEquiv.norm_map]
      exact c'.data.2.norm_map w h
    · rw [targetReflection_fst, Novikov.WallSurgery.Odd.lastReflection_apply, ite_eq_left rfl]
      linarith
  change targetReflection k n (D.foldT (targetReflection k n (c'.data.2.map w))) = _
  rw [h1, targetReflection_targetReflection]

theorem l_notMem_boundary_map {q : y'.manifold} (hq : q ∉ D.inner) :
    ((c.data.2.map (D.u q)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 ∧
      D.u q ∈ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold := by
  refine ⟨?_, (D.u_mem_upperFace q).1⟩
  have h1 : ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.1 (y'.map q).1.2) (not_lt.1 hq)
  rw [(D.map_u q).1]
  simp [hemisphere, h1]

theorem u_mem_lowerFace {q : y'.manifold} (hq : q ∉ D.inner) :
    D.u q ∈ lowerFace c.data.2 := by
  obtain ⟨h1, h2⟩ := D.l_notMem_boundary_map hq
  exact ⟨h2, c.data.2.norm_map _ h2, h1.le⟩

theorem norm_fV (x : D.Space) (hx : x ∈ (manifoldModel (k + 1 + n)).boundary D.Space) :
    ‖((D.fV x).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  have left : ∀ w, D.inl w ∈ (manifoldModel (k + 1 + n)).boundary D.Space →
      ‖((D.fV (D.inl w)).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
    intro w hw
    rw [D.fV_inl]
    by_cases h0 : w ∈ D.U0
    · have hb := (D.boundary_inl h0).1 hw
      have hl : ((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0 :=
        le_of_not_ge fun h => h0 (D.mem_range_u_of_last hb h)
      rw [D.norm_map_face hb hl]
      exact c.data.2.norm_map w hb
    obtain ⟨q, rfl⟩ := D.exists_of_notMem_U0 h0
    have hq : q ∉ D.inner := fun h => D.notMem_boundary_u h hw
    obtain ⟨h1, h2⟩ := D.l_notMem_boundary_map hq
    rw [D.norm_map_face h2 h1.le]
    exact c.data.2.norm_map _ h2
  rcases D.inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact left w hx
  by_cases h1 : w ∈ D.U1
  · have hb := (D.boundary_inr h1).1 hx
    have hl : 0 ≤ ((c'.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) :=
      le_of_not_ge fun h => h1 (D.mem_range_l_of_last hb h)
    rw [D.fV_inr, D.foldT'_face hb hl]
    exact c'.data.2.norm_map w hb
  obtain ⟨q, hq⟩ := not_not.1 h1
  rw [← hq, ← D.inl_u] at hx ⊢
  exact left _ hx

def lowerEmb (q : y.manifold) : D.Space := D.inl (D.m.lower q)

def upperEmb (q : y''.manifold) : D.Space := D.inr (D.m'.upper q)

theorem lower_mem (q : y.manifold) : D.m.lower q ∈ lowerFace c.data.2 :=
  D.m.range_lower ▸ mem_range_self q

theorem upper_mem (q : y''.manifold) : D.m'.upper q ∈ upperFace c'.data.2 :=
  D.m'.range_upper ▸ mem_range_self q

theorem notMem_inner_of_cos {q : y'.manifold}
    (h : Real.cos (Real.pi / 2 * ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖) ≤ 0) :
    q ∉ D.inner := fun hq => by
  change ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ < 1 at hq
  have hpi := Real.pi_pos
  have h0 := norm_nonneg ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
  exact h.not_gt (Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩)

theorem near_lower {q : y.manifold} (hq : D.m.lower q ∉ D.U0) :
    D.m.lower q ∈ D.U2 ∧ ∀ᶠ z in 𝓝 q, D.inl (D.m.lower z) = D.e2 (D.m.lower z) := by
  obtain ⟨p, hp⟩ := D.exists_of_notMem_U0 hq
  have hpi : p ∉ D.inner := by
    refine D.notMem_inner_of_cos ?_
    have h4 : ((c.data.2.map (D.u p)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0 :=
      hp ▸ (D.lower_mem q).2.2
    rw [(D.map_u p).1] at h4
    simpa [hemisphere] using h4
  obtain ⟨b, -, -, hb⟩ := D.u_of_notMem_inner hpi
  have h2 : D.m.lower q ∈ D.U2 := ⟨b, hb.trans hp.symm⟩
  refine ⟨h2, ?_⟩
  have hcont : Continuous D.m.lower := D.m.isSmoothEmbedding_lower.isEmbedding.continuous
  filter_upwards [(D.isOpen_U2.preimage hcont).mem_nhds h2] with z hz
  obtain ⟨a, ha⟩ := hz
  have h1 := (D.lower_mem z).2
  rw [← ha, D.map_C] at h1
  obtain ⟨n1, n2⟩ := h1
  have hd : dep a = 0 := norm_collarPoint_eq_one n1
  have hs : sig a ≤ 0 := by
    change ((collarPoint a.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) ≤ 0 at n2
    rw [collarPoint_fst, merPt_last, hd, zero_div, sub_zero, one_mul] at n2
    refine le_of_not_gt fun c1 => ?_
    have hpi := Real.pi_pos
    have h3 := (abs_lt.1 (abs_sig a)).2
    have : 0 < Real.sin (Real.pi * sig a / 4) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi c1) four_pos) (by nlinarith)
    linarith
  rw [← ha, D.e2_C, D.γ_of_dep_eq_zero hd hs]

theorem isSmoothEmbedding_lowerEmb : Manifold.IsSmoothEmbedding (manifoldModel (k + n))
    (manifoldModel (k + 1 + n)) ∞ D.lowerEmb := by
  have hi := D.m.isSmoothEmbedding_lower.isImmersion
  have hcont : Continuous D.lowerEmb :=
    D.continuous_inl.comp D.m.isSmoothEmbedding_lower.isEmbedding.continuous
  refine ⟨(show Manifold.IsImmersionOfComplement hi.complement (manifoldModel (k + n))
    (manifoldModel (k + 1 + n)) ∞ D.lowerEmb from fun x => ?_).isImmersion,
    (hcont.isClosedEmbedding
      (D.inl_injective.comp D.m.isSmoothEmbedding_lower.isEmbedding.injective)).isEmbedding⟩
  have h := hi.isImmersionOfComplement_complement x
  by_cases h0 : D.m.lower x ∈ D.U0
  · exact isImmersionAtOfComplement_isLocalDiffeomorphAt_comp h
      (D.isLocalDiffeomorphAt_inl h0)
  obtain ⟨h2, he⟩ := D.near_lower h0
  exact (isImmersionAtOfComplement_isLocalDiffeomorphAt_comp h
    (D.isLocalDiffeomorphAt_e2 h2)).congr_of_eventuallyEq (he.mono fun _ e => e.symm)

theorem collarFlip_eq_bandPoint (b : BandDomain k n) :
    collarFlip b = bandPoint (dirn b) b.1.2.1 (-sig b) (dep b)
      (by rw [abs_neg]; exact abs_sig b) (dep_nonneg b) (dep_lt b) := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  change Novikov.WallSurgery.Odd.lastReflection k (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
    (faceSphere (dirn b) (-sig b) : EuclideanSpace ℝ (Fin (k + 1)))
  rw [coe_faceSphere, ← lastReflection_merPt]
  exact congrArg _ (merPt_band b.2.1).symm

theorem phiBand_of_dep_eq_zero_nonneg {b : BandDomain k n} (hd : dep b = 0) (hs : 0 ≤ sig b) :
    phiBand b = collarFlip b := by
  have e₁ : foldSig (sig b) (dep b / 4) = -sig b := by
    rw [hd, zero_div, foldSig, zero_pow two_ne_zero, zero_sub, add_zero, Real.sqrt_sq hs]
    rcases eq_or_lt_of_le hs with h | h
    · rw [← h]
      norm_num
    · field_simp
  have e₂ : foldDep (sig b) (dep b / 4) = dep b := by
    rw [hd, zero_div, foldDep, mul_zero, zero_div]
  rw [collarFlip_eq_bandPoint]
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl (Subtype.ext e₂)))
  exact congrArg (faceSphere (dirn b)) e₁

theorem near_upper {q : y''.manifold} (hq : D.m'.upper q ∉ D.U1) :
    ∃ Φ : c'.data.2.manifold → D.Space, IsLocalDiffeomorphAt (manifoldModel (k + 1 + n))
      (manifoldModel (k + 1 + n)) ∞ Φ (D.m'.upper q) ∧
      ∀ᶠ z in 𝓝 q, D.inr (D.m'.upper z) = Φ (D.m'.upper z) := by
  obtain ⟨p, hp⟩ := not_not.1 hq
  have hpi : p ∉ D.inner := by
    refine D.notMem_inner_of_cos ?_
    have h4 : 0 ≤ ((c'.data.2.map (D.l p)).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) :=
      hp.symm ▸ (D.upper_mem q).2.2
    rw [(D.map_l p).1] at h4
    simpa [reflectedHemisphere] using h4
  obtain ⟨b₀, hbd, hbs, hb⟩ := D.u_of_notMem_inner hpi
  have hb' : D.C' b₀ = D.l p := by
    have e := D.C'_phiBand_of_sig_eq_zero hbs
    have e1 := D.C_phiBand_of_sig_eq_zero hbs
    rw [phiBand_of_dep_eq_zero hbd hbs.le] at e e1
    rw [e, D.u_injective (e1.symm.trans hb)]
  set C2 := c'.data.2.collar.toFun with hC2
  have h0 : C2 (collarFlip b₀) = D.m'.upper q := hb'.trans hp
  have hC2d := c'.data.2.collar.isLocalDiffeomorph
  obtain ⟨Ψ, hΨ, hΨa, hΨt, hΨr⟩ := exists_smoothInverse (hC2d (collarFlip b₀)) h0
  have hΨl : IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (collarModel (k + 1) n) ∞
      (hC2d (collarFlip b₀)).localInverse (D.m'.upper q) :=
    h0 ▸ (hC2d (collarFlip b₀)).localInverse_isLocalDiffeomorphAt
  set L := (hC2d (collarFlip b₀)).localInverse with hL
  have hLr : ∀ᶠ w in 𝓝 (D.m'.upper q), C2 (L w) = w :=
    h0 ▸ (hC2d (collarFlip b₀)).localInverse_eventuallyEq_right
  refine ⟨fun w => D.γ (L w), ?_, ?_⟩
  · exact isLocalDiffeomorphAt_chain (I₂ := collarModel (k + 1) n)
      (I₃ := manifoldModel (k + 1 + n)) inferInstance inferInstance inferInstance inferInstance
      L D.γ id hΨl (D.isLocalDiffeomorph_γ _)
      ((Diffeomorph.refl (manifoldModel (k + 1 + n)) D.Space ∞).isLocalDiffeomorph _)
      EventuallyEq.rfl
  have hcont : Continuous D.m'.upper := D.m'.isSmoothEmbedding_upper.isEmbedding.continuous
  filter_upwards [hcont.continuousAt.eventually hLr] with z hz
  set a := L (D.m'.upper z) with ha
  have h1 := (D.upper_mem z).2
  rw [← hz] at h1
  rw [show c'.data.2.map (C2 a) = collarPoint a.1 from c'.data.2.collar.map_toFun a] at h1
  obtain ⟨n1, n2⟩ := h1
  have hd : dep a = 0 := norm_collarPoint_eq_one n1
  have hs : 0 ≤ sig a := by
    change 0 ≤ ((collarPoint a.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) at n2
    rw [collarPoint_fst, merPt_last, hd, zero_div, sub_zero, one_mul] at n2
    refine le_of_not_gt fun c1 => ?_
    have hpi := Real.pi_pos
    have h3 := (abs_lt.1 (abs_sig a)).1
    have : Real.sin (Real.pi * sig a / 4) < 0 := by
      rw [show Real.pi * sig a / 4 = -(Real.pi * -sig a / 4) by ring, Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi (neg_pos.2 c1)) four_pos)
        (by nlinarith)
    linarith
  change D.inr (D.m'.upper z) = D.γ a
  rw [D.γ_of_nonneg hs, phiBand_of_dep_eq_zero_nonneg hd hs]
  refine congrArg D.inr (hz.symm.trans ?_)
  change C2 a = C2 (collarFlip (collarFlip a))
  rw [collarFlip_collarFlip]

theorem isSmoothEmbedding_upperEmb : Manifold.IsSmoothEmbedding (manifoldModel (k + n))
    (manifoldModel (k + 1 + n)) ∞ D.upperEmb := by
  have hi := D.m'.isSmoothEmbedding_upper.isImmersion
  have hcont : Continuous D.upperEmb :=
    D.continuous_inr.comp D.m'.isSmoothEmbedding_upper.isEmbedding.continuous
  refine ⟨(show Manifold.IsImmersionOfComplement hi.complement (manifoldModel (k + n))
    (manifoldModel (k + 1 + n)) ∞ D.upperEmb from fun x => ?_).isImmersion,
    (hcont.isClosedEmbedding
      (D.inr_injective.comp D.m'.isSmoothEmbedding_upper.isEmbedding.injective)).isEmbedding⟩
  have h := hi.isImmersionOfComplement_complement x
  by_cases h0 : D.m'.upper x ∈ D.U1
  · exact isImmersionAtOfComplement_isLocalDiffeomorphAt_comp h
      (D.isLocalDiffeomorphAt_inr h0)
  obtain ⟨Φ, hΦ, he⟩ := D.near_upper h0
  exact (isImmersionAtOfComplement_isLocalDiffeomorphAt_comp h hΦ).congr_of_eventuallyEq
    (he.mono fun _ e => e.symm)

theorem range_lowerEmb : range D.lowerEmb =
    {x | x ∈ (manifoldModel (k + 1 + n)).boundary D.Space ∧ D.fV x ∈ lowerTarget k n} := by
  have mem : ∀ w ∈ lowerFace c.data.2,
      D.inl w ∈ (manifoldModel (k + 1 + n)).boundary D.Space ∧
        D.fV (D.inl w) = c.data.2.map w := by
    intro w hw
    refine ⟨?_, D.norm_map_face hw.1 hw.2.2⟩
    obtain ⟨q, rfl⟩ : w ∈ range D.m.lower := D.m.range_lower.symm ▸ hw
    by_cases h0 : D.m.lower q ∈ D.U0
    · exact (D.boundary_inl h0).2 hw.1
    obtain ⟨h2, he⟩ := D.near_lower h0
    rw [he.self_of_nhds]
    exact (D.boundary_e2 h2).2 hw.1
  apply Subset.antisymm
  · rintro _ ⟨q, rfl⟩
    obtain ⟨h1, h2⟩ := mem _ (D.lower_mem q)
    exact ⟨h1, show D.fV (D.inl (D.m.lower q)) ∈ lowerTarget k n from h2 ▸ (D.lower_mem q).2⟩
  rintro x ⟨hx, hl⟩
  have fin : ∀ w ∈ lowerFace c.data.2, D.inl w ∈ range D.lowerEmb := by
    intro w hw
    obtain ⟨q, hq⟩ : w ∈ range D.m.lower := D.m.range_lower.symm ▸ hw
    exact ⟨q, congrArg D.inl hq⟩
  have left : ∀ w, D.inl w ∈ (manifoldModel (k + 1 + n)).boundary D.Space →
      D.fV (D.inl w) ∈ lowerTarget k n → D.inl w ∈ range D.lowerEmb := by
    intro w hx hl
    by_cases h0 : w ∈ D.U0
    · have hb := (D.boundary_inl h0).1 hx
      refine fin w ⟨hb, c.data.2.norm_map w hb, le_of_not_gt fun c1 => ?_⟩
      exact h0 (D.mem_range_u_of_last hb c1.le)
    obtain ⟨q, rfl⟩ := D.exists_of_notMem_U0 h0
    have hq : q ∉ D.inner := fun h => D.notMem_boundary_u h hx
    exact fin _ (D.u_mem_lowerFace hq)
  rcases D.inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact left w hx hl
  by_cases h1 : w ∈ D.U1
  · have hb := (D.boundary_inr h1).1 hx
    have hw : 0 < ((c'.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) :=
      lt_of_not_ge fun h => h1 (D.mem_range_l_of_last hb h)
    rw [D.fV_inr, D.foldT'_face hb hw.le] at hl
    exact absurd hl.2 (not_le.2 hw)
  obtain ⟨q, hq⟩ := not_not.1 h1
  rw [← hq, ← D.inl_u] at hx hl ⊢
  exact left _ hx hl

theorem range_upperEmb : range D.upperEmb =
    {x | x ∈ (manifoldModel (k + 1 + n)).boundary D.Space ∧ D.fV x ∈ upperTarget k n} := by
  have mem : ∀ w ∈ upperFace c'.data.2,
      D.inr w ∈ (manifoldModel (k + 1 + n)).boundary D.Space ∧
        D.fV (D.inr w) = c'.data.2.map w := by
    intro w hw
    refine ⟨?_, D.foldT'_face hw.1 hw.2.2⟩
    obtain ⟨q, rfl⟩ : w ∈ range D.m'.upper := D.m'.range_upper.symm ▸ hw
    by_cases h0 : D.m'.upper q ∈ D.U1
    · exact (D.boundary_inr h0).2 hw.1
    obtain ⟨Φ, hΦ, he⟩ := D.near_upper h0
    rw [he.self_of_nhds]
    exact (mem_boundary_iff_of_isLocalDiffeomorphAt hΦ).2 hw.1
  apply Subset.antisymm
  · rintro _ ⟨q, rfl⟩
    obtain ⟨h1, h2⟩ := mem _ (D.upper_mem q)
    exact ⟨h1, show D.fV (D.inr (D.m'.upper q)) ∈ upperTarget k n from h2 ▸ (D.upper_mem q).2⟩
  rintro x ⟨hx, hu⟩
  have fin : ∀ w ∈ upperFace c'.data.2, D.inr w ∈ range D.upperEmb := by
    intro w hw
    obtain ⟨q, hq⟩ : w ∈ range D.m'.upper := D.m'.range_upper.symm ▸ hw
    exact ⟨q, congrArg D.inr hq⟩
  have right : ∀ w, D.inr w ∈ (manifoldModel (k + 1 + n)).boundary D.Space →
      D.fV (D.inr w) ∈ upperTarget k n → w ∈ D.U1 → D.inr w ∈ range D.upperEmb := by
    intro w hx _ h1
    have hb := (D.boundary_inr h1).1 hx
    refine fin w ⟨hb, c'.data.2.norm_map w hb, le_of_not_gt fun c1 => ?_⟩
    exact h1 (D.mem_range_l_of_last hb c1.le)
  have seam : ∀ q, D.inl (D.u q) ∈ (manifoldModel (k + 1 + n)).boundary D.Space →
      D.inl (D.u q) ∈ range D.upperEmb := by
    intro q hx
    have hq : q ∉ D.inner := fun h => D.notMem_boundary_u h hx
    have hl : D.l q ∈ upperFace c'.data.2 := by
      have h1 : D.l q ∈ lowerFace c'.data.2 := D.m'.range_lower ▸ mem_range_self q
      refine ⟨h1.1, h1.2.1, ?_⟩
      have h2 : ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 (y'.map q).1.2) (not_lt.1 hq)
      rw [(D.map_l q).1]
      simp [reflectedHemisphere, h2]
    rw [D.inl_u]
    exact fin _ hl
  rcases D.inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases h0 : w ∈ D.U0
    · have hb := (D.boundary_inl h0).1 hx
      have hw : ((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) < 0 :=
        lt_of_not_ge fun h => h0 (D.mem_range_u_of_last hb h)
      rw [D.fV_inl, D.norm_map_face hb hw.le] at hu
      exact absurd hu.2 (not_le.2 hw)
    obtain ⟨q, rfl⟩ := D.exists_of_notMem_U0 h0
    exact seam q hx
  by_cases h1 : w ∈ D.U1
  · exact right w hx hu h1
  obtain ⟨q, hq⟩ := not_not.1 h1
  rw [← hq, ← D.inl_u] at hx ⊢
  exact seam q hx

theorem map_lowerEmb (q : y.manifold) : D.fV (D.lowerEmb q) = c.data.2.map (D.m.lower q) :=
  D.norm_map_face (D.lower_mem q).1 (D.lower_mem q).2.2

theorem map_upperEmb (q : y''.manifold) : D.fV (D.upperEmb q) = c'.data.2.map (D.m'.upper q) :=
  D.foldT'_face (D.upper_mem q).1 (D.upper_mem q).2.2

def normalRep (ξ : Coefficient (k + 1) n (equatorBand k)) (s : ℕ)
    (F : StableFraming (manifoldModel (k + 1 + n))
      (ξ.bundle.pullback ⟨D.fV, D.continuous_fV⟩) s)
    (hF : ∀ a : BandDomain k n, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      F.toFun (D.γ a)
          (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ a v, w, u) =
        (Novikov.WallSurgery.Normal.appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v), ξ.triv (D.fV (D.γ a)) w, u)) :
    NormalRep ξ where
  manifold := { carrier := D.Space }
  map := ⟨D.fV, D.continuous_fV⟩
  norm_map := D.norm_fV
  collar := D.collar
  stab := s
  framing := F
  framing_collar := hF

section Assemble

variable (ξ : Coefficient (k + 1) n (equatorBand k)) (s : ℕ)
  (F : StableFraming (manifoldModel (k + 1 + n)) (ξ.bundle.pullback ⟨D.fV, D.continuous_fV⟩) s)
  (hF : ∀ a : BandDomain k n, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
    F.toFun (D.γ a)
        (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ a v, w, u) =
      (Novikov.WallSurgery.Normal.appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v), ξ.triv (D.fV (D.γ a)) w, u))

theorem isLowerBoundary : IsLowerBoundary ⟨ξ, D.normalRep ξ s F hF⟩ y := by
  refine ⟨D.lowerEmb, D.isSmoothEmbedding_lowerEmb, D.range_lowerEmb, fun q => ?_⟩
  change ((D.fV (D.lowerEmb q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
    (D.fV (D.lowerEmb q)).2 = _
  rw [D.map_lowerEmb]
  exact D.m.map_lower q

theorem isUpperBoundary : IsUpperBoundary ⟨ξ, D.normalRep ξ s F hF⟩ y'' := by
  refine ⟨D.upperEmb, D.isSmoothEmbedding_upperEmb, D.range_upperEmb, fun q => ?_⟩
  change ((D.fV (D.upperEmb q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
    (D.fV (D.upperEmb q)).2 = _
  rw [D.map_upperEmb]
  exact D.m'.map_upper q

def cobordism : Cobordism y y'' where
  data := ⟨ξ, D.normalRep ξ s F hF⟩
  lower := D.isLowerBoundary ξ s F hF
  upper := D.isUpperBoundary ξ s F hF

def marking : (D.cobordism ξ s F hF).Marking where
  lower := D.lowerEmb
  upper := D.upperEmb
  isSmoothEmbedding_lower := D.isSmoothEmbedding_lowerEmb
  isSmoothEmbedding_upper := D.isSmoothEmbedding_upperEmb
  range_lower := D.range_lowerEmb
  range_upper := D.range_upperEmb
  map_lower q := by
    change ((D.fV (D.lowerEmb q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
      (D.fV (D.lowerEmb q)).2 = _
    rw [D.map_lowerEmb]
    exact D.m.map_lower q
  map_upper q := by
    change ((D.fV (D.upperEmb q)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ ∧
      (D.fV (D.upperEmb q)).2 = _
    rw [D.map_upperEmb]
    exact D.m'.map_upper q

end Assemble

theorem homotopic_id_of_torus {f : C(Target (k + 1) n, Target (k + 1) n)}
    (hf : ∀ z, (f z).2 = z.2) : f.Homotopic (ContinuousMap.id _) := by
  have hm : ∀ p : unitInterval × Target (k + 1) n,
      (1 - (p.1 : ℝ)) • ((f p.2).1 : EuclideanSpace ℝ (Fin (k + 1))) +
        (p.1 : ℝ) • (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈ closedBall 0 1 := fun p =>
    (convex_closedBall _ _) (f p.2).1.2 p.2.1.2 (sub_nonneg.2 p.1.2.2) p.1.2.1
      (sub_add_cancel _ _)
  have h1 : Continuous fun p : unitInterval × Target (k + 1) n =>
      ((f p.2).1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp (f.continuous.comp continuous_snd))
  have h2 : Continuous fun p : unitInterval × Target (k + 1) n =>
      (p.2.1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous fun p : unitInterval × Target (k + 1) n => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨{ toFun := fun p => (⟨_, hm p⟩, p.2.2)
            continuous_toFun := ((((continuous_const.sub ht).smul h1).add
              (ht.smul h2)).subtype_mk _).prodMk (continuous_snd.comp continuous_snd)
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · refine Prod.ext (Subtype.ext ?_) (hf z).symm
    change (1 - (0 : ℝ)) • _ + (0 : ℝ) • _ = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine Prod.ext (Subtype.ext ?_) rfl
    change (1 - (1 : ℝ)) • _ + (1 : ℝ) • _ = _
    rw [sub_self, zero_smul, zero_add, one_smul]
    rfl

theorem homotopic_foldT : D.foldT.Homotopic (ContinuousMap.id (Target (k + 1) n)) :=
  homotopic_id_of_torus fun _ => rfl

theorem homotopic_foldT' : D.foldT'.Homotopic (ContinuousMap.id (Target (k + 1) n)) :=
  homotopic_id_of_torus fun _ => rfl

theorem notMem_U0_of_interior {w : c.data.2.manifold} (h : w ∉ c.boundarySet) : w ∈ D.U0 := by
  rintro ⟨q, rfl⟩
  exact h (D.u_mem_upperFace q).1

theorem notMem_U1_of_interior {w : c'.data.2.manifold} (h : w ∉ c'.boundarySet) : w ∈ D.U1 := by
  rintro ⟨q, rfl⟩
  exact h (D.m'.range_lower ▸ mem_range_self q : D.l q ∈ lowerFace c'.data.2).1

theorem range_inl_union : range D.inl ∪ range D.inr = univ :=
  eq_univ_of_forall fun x => (D.inl_or_inr x).imp id id

end GlueData

end Novikov.WallSurgery.Tori
