module

public import Novikov.SmoothCobordism.Fundamental.Span
public import Novikov.SmoothCobordism.Slide.Ordered

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_lift_homotopy {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
    (p : C(E, X)) (hp : IsCoveringMap p) {l : ℕ} (G : C(Disc l, E)) (H : C(I × Disc l, X))
    (h0 : ∀ w, H (0, w) = p (G w)) {B : Set X} (hH : ∀ s, ∀ w ∈ discSphere l, H (s, w) ∈ B)
    (hG : MapsTo G (discSphere l) (p ⁻¹' B)) :
    ∃ G' : C(Disc l, E), (∀ w, p (G' w) = H (1, w)) ∧
      ∃ hG' : MapsTo G' (discSphere l) (p ⁻¹' B),
        ∀ n, (Relative.inducedMap ℤ (discSphere l) (p ⁻¹' B) G hG).homologyMap n =
          (Relative.inducedMap ℤ (discSphere l) (p ⁻¹' B) G' hG').homologyMap n := by
  set L := hp.liftHomotopy H G h0 with hL
  have hLp : ∀ q, p (L q) = H q := fun q => congrFun (hp.liftHomotopy_lifts H G h0) q
  set G' : C(Disc l, E) := ⟨fun w => L (1, w),
    L.continuous.comp (continuous_const.prodMk continuous_id)⟩ with hG'def
  let K : ContinuousMap.Homotopy G G' :=
    { toContinuousMap := L
      map_zero_left := fun w => hp.liftHomotopy_zero H G h0 w
      map_one_left := fun w => rfl }
  have hK : ∀ t, ∀ w ∈ discSphere l, K (t, w) ∈ p ⁻¹' B := fun t w hw => by
    change p (L (t, w)) ∈ B
    rw [hLp]
    exact hH t w hw
  have hG' : MapsTo G' (discSphere l) (p ⁻¹' B) := fun w hw => by
    have h := hK 1 w hw
    rwa [K.apply_one] at h
  exact ⟨G', fun w => hLp _, hG', fun n =>
    relative_eq_of_homotopy (A := discSphere l) (B := p ⁻¹' B) K hK hG hG' n⟩

theorem value_flow_neg_le {g : c.MorseFunction} {η : g.GradientLikeField}
    {f : c.MorseFunction} {ξ : f.GradientLikeField} {C : Set c.total} (hC : IsClosed C)
    (hξ : ∀ y ∉ C, η.toFun y = ξ.toFun y) {ε : ℝ} (hε : ∀ y ∈ C, ε < g y) {y : c.total}
    (hy : g y ≤ ε) {u : ℝ} (hu : 0 ≤ u) : g (flow ξ (-u) y) ≤ ε := by
  set φ : ℝ → ℝ := fun s => g (flow ξ (-s) y) with hφ
  have hd : ∀ s, HasDerivAt φ (-((f (flow ξ (-s) y) * (1 - f (flow ξ (-s) y))) *
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g (flow ξ (-s) y)
        (ξ.toFun (flow ξ (-s) y))))) s := by
    intro s
    have h := ξ.speedFlow.hasDerivAt_comp (G := g) (x := y) (t := -s)
      (g.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    have h' := h.scomp s (hasDerivAt_neg s)
    rw [neg_one_smul] at h'
    exact h'
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hsub : Icc 0 u ⊆ {s | φ s ≤ ε} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      ((isClosed_le hφc continuous_const).inter isClosed_Icc) ?_ fun t ht => ?_
    · change g (flow ξ (-0) y) ≤ ε
      rwa [neg_zero, flow_zero]
    · have htC : flow ξ (-t) y ∉ C := fun h => (hε _ h).not_ge ht.1
      have hcont : Continuous fun s => flow ξ (-s) y :=
        (continuous_flow_time ξ y).comp continuous_neg
      have hev : ∀ᶠ s in 𝓝 t, flow ξ (-s) y ∉ C :=
        hcont.continuousAt.preimage_mem_nhds (hC.isOpen_compl.mem_nhds htC)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
      have hanti : AntitoneOn φ (Icc t (t + δ / 2)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hφc.continuousOn
          (fun s _ => (hd s).hasDerivWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        have hsC : flow ξ (-s) y ∉ C := hball s (by
          rw [mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        rw [neg_nonpos, ← hξ _ hsC]
        exact mul_nonneg (mul_nonneg (f.mem_Icc _).1 (sub_nonneg.2 (f.mem_Icc _).2))
          (η.mfderiv_apply_nonneg _)
      refine mem_of_superset (Icc_mem_nhdsGT (show t < t + δ / 2 by linarith)) fun s hs => ?_
      exact (hanti (left_mem_Icc.2 (by linarith)) hs hs.1).trans ht.1
  exact hsub (right_mem_Icc.2 hu)

theorem Marking.coreClass_eq_zero [ConnectedSpace c.total] {g : c.MorseFunction}
    {ζ η : g.GradientLikeField} {q s α β : ℕ} {x : c.total} (m : Marking ζ q s α β x)
    (i : Fin α) {t : ℝ} (hvt : m.value < t) (htp : t < g (m.high i))
    (hreg : ∀ z ∈ g.criticalPoints, g z ∉ Icc m.value t)
    (hagree : ∀ y, t ≤ g y → ζ.toFun y = η.toFun y)
    (hbelow : ∀ z ∈ g.criticalPoints, Rearrange.Link ζ z (m.high i) → g z < m.value)
    (hfree : ∀ z ∈ g.criticalPoints, ¬Rearrange.Link η z (m.high i))
    {f : c.MorseFunction} {ξ : f.GradientLikeField} {C : Set c.total} (hC : IsClosed C)
    (hCi : ∀ y ∈ C, (cobordismModel (k + 1)).IsInteriorPoint y)
    (hξ : ∀ y ∉ C, η.toFun y = ξ.toFun y)
    (hold : ∀ p ∈ f.criticalPoints, ∀ y ∈ ξ.rightHandSet p, y ∉ η.leftHandSet (m.high i))
    {e : Relative.Homology ℤ (coverProj c x ⁻¹' {y | g y ≤ m.value}) (q + 3)}
    (he : m.IsCoreClass i e) : e = 0 := by
  classical
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  set Q := m.high i with hQdef
  have hQ : Q ∈ g.criticalPoints :=
    (m.range_high ▸ mem_range_self i : m.high i ∈ ζ.criticalOfIndex (q + 3)).1
  have hQI := Rearrange.mem_Ioo_of_mem_criticalPoints hQ
  have hv0 := m.value_pos
  obtain ⟨F, hF, hFi, -, -⟩ := m.exists_coreMap_full i
  obtain ⟨ε₀, hε₀⟩ := m.exists_isCoreClass_of_coreMap i F hF
  rw [m.isCoreClass_unique i hbelow he hε₀]
  suffices h0 : (Relative.inducedMap ℤ _ _ F (m.mapsTo_coreMap i F hF)).homologyMap (q + 3)
      (discClass (q + 3) (by omega)) = 0 by
    refine (congrArg _ h0).trans ?_
    exact smul_zero _
  set p := coverProj c x with hpdef
  set P : Disc (q + 3) → c.total := fun w => p (F w) with hPdef
  have hPc : Continuous P := p.continuous.comp F.continuous
  have hPl : ∀ w, P w ∈ ζ.leftHandSet Q := fun w => (hF.2 w).1
  have hPv : ∀ w, m.value ≤ g (P w) := fun w => (hF.2 w).2
  have hPle : ∀ w, g (P w) ≤ g Q := fun w => apply_le_of_mem_leftHandSet' ζ (hPl w)
  have hPI : ∀ w, g (P w) ∈ Ioo (0 : ℝ) 1 := fun w =>
    ⟨hv0.trans_le (hPv w), (hPle w).trans_lt hQI.2⟩
  have hPS : ∀ w ∈ discSphere (q + 3), g (P w) = m.value := fun w hw => by
    have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
      simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    change g (F w).1 = m.value
    rw [e, hF.1 _ (PathConnectedSpace.somePath m.spherePoint _)]
    exact (show m.level.incl _ ∈ g.toFun ⁻¹' {m.value} from m.level.range_eq ▸ mem_range_self _)
  have hregt : ∀ z ∈ g.criticalPoints, g z ≠ t := fun z hz h => hreg z hz ⟨h ▸ hvt.le, h.le⟩
  have hdom : ∀ w, g (P w) ≤ t → P w ∈ levelDomain ζ t := by
    intro w hw
    have hn : P w ∉ g.criticalPoints := fun h => by
      have e := eq_of_mem_leftHandSet_of_mem_criticalPoints hQ h (hPl w)
      rw [e] at hw
      linarith
    have htop := (Rearrange.mem_leftHandSet_iff ζ (hPI w) hQ).1 (hPl w)
    have h1 := (g.contMDiff.continuous.tendsto Q).comp htop
    obtain ⟨u, hu, hu0⟩ := ((h1.eventually (lt_mem_nhds htp)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
      (g.contMDiff.continuous.comp (continuous_flow_time ζ (P w))).continuousOn
      (show t ∈ Icc (g (flow ζ 0 (P w))) (g (flow ζ u (P w))) from
        ⟨by rw [flow_zero]; exact hw, le_of_lt hu⟩)
    exact ⟨hPI w, u', hu'⟩
  set τ : Disc (q + 3) → ℝ := fun w => if t ≤ g (P w) then 0 else levelTime ζ t (P w) with hτ
  have hτc : Continuous τ := by
    refine continuous_if_le continuous_const (g.contMDiff.continuous.comp hPc)
      continuousOn_const ?_ fun w hw => ?_
    · exact (continuousOn_levelTime hregt).comp hPc.continuousOn fun w hw => hdom w hw
    · exact (levelTime_eq hregt (hPI w) (by rw [flow_zero]; exact hw.symm)).symm
  have hτv : ∀ w, ¬t ≤ g (P w) → g (flow ζ (τ w) (P w)) = t := by
    intro w h
    have e : τ w = levelTime ζ t (P w) := ite_eq_right h
    rw [e]
    exact apply_levelPush (hdom w (not_le.1 h).le)
  have hτ0 : ∀ w, 0 ≤ τ w := by
    intro w
    by_cases h : t ≤ g (P w)
    · exact (ite_eq_left h).ge
    by_contra hn
    have h1 := monotone_value_flow ζ (P w) (not_le.1 hn).le
    simp only [flow_zero] at h1
    rw [hτv w h] at h1
    exact h h1
  set H1 : C(I × Disc (q + 3), c.total) := ⟨fun z => flow ζ ((z.1 : ℝ) * τ z.2) (P z.2),
    (continuous_flow ζ).comp (((continuous_subtype_val.comp continuous_fst).mul
      (hτc.comp continuous_snd)).prodMk (hPc.comp continuous_snd))⟩ with hH1
  have h10 : ∀ w, H1 (0, w) = p (F w) := fun w => by
    change flow ζ (((0 : I) : ℝ) * τ w) (P w) = P w
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  have h1S : ∀ u, ∀ w ∈ discSphere (q + 3), H1 (u, w) ∈ {y | g y ≤ t} := by
    intro u w hw
    have hPw : ¬t ≤ g (P w) := by
      rw [hPS w hw]
      exact not_le.2 hvt
    refine (monotone_value_flow ζ (P w) (mul_le_of_le_one_left (hτ0 w) u.2.2)).trans ?_
    exact (hτv w hPw).le
  have hFt : MapsTo F (discSphere (q + 3)) (p ⁻¹' {y | g y ≤ t}) := fun w hw => by
    change g (P w) ≤ t
    rw [hPS w hw]
    exact hvt.le
  obtain ⟨F1, hF1p, hF1m, hF1⟩ := exists_lift_homotopy p hcov F H1 h10 h1S hFt
  set P1 : Disc (q + 3) → c.total := fun w => H1 (1, w) with hP1def
  have hP1 : ∀ w, P1 w = flow ζ (τ w) (P w) := fun w => by
    change flow ζ (((1 : I) : ℝ) * τ w) (P w) = _
    rw [Set.Icc.coe_one, one_mul]
  have hP1c : Continuous P1 := H1.continuous.comp (continuous_const.prodMk continuous_id)
  have hP1v : ∀ w, t ≤ g (P1 w) := by
    intro w
    rw [hP1]
    by_cases h : t ≤ g (P w)
    · have e : τ w = 0 := ite_eq_left h
      rw [e, flow_zero]
      exact h
    · exact (hτv w h).ge
  have hP1l : ∀ w, P1 w ∈ η.leftHandSet Q := by
    intro w
    have h1 : P1 w ∈ ζ.leftHandSet Q := by
      rw [hP1]
      exact (flow_mem_leftHandSet_iff (ξ := ζ) (hPI w) hQ _).2 (hPl w)
    obtain ⟨γ, h0, hγ, hlim⟩ := h1
    refine ⟨γ, h0, fun u hu => ?_, hlim⟩
    have hmono := ζ.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
    have h2 : g (γ 0) ≤ g (γ u) := hmono self_mem_Ici hu hu
    rw [h0] at h2
    rw [← hagree _ ((hP1v w).trans h2)]
    exact hγ u hu
  have hP1S : ∀ w ∈ discSphere (q + 3), g (P1 w) = t := fun w hw => by
    rw [hP1]
    exact hτv w (by rw [hPS w hw]; exact not_le.2 hvt)
  have hP1le : ∀ w, g (P1 w) ≤ g Q := fun w => apply_le_of_mem_leftHandSet' η (hP1l w)
  have hP1I : ∀ w, g (P1 w) ∈ Ioo (0 : ℝ) 1 := fun w =>
    ⟨(hv0.trans hvt).trans_le (hP1v w), (hP1le w).trans_lt hQI.2⟩
  have hmin : ∀ z ∈ C, 0 < g z := by
    intro z hz
    refine lt_of_le_of_ne (g.mem_Icc z).1 fun h => ?_
    have h1 : z ∈ (cobordismModel (k + 1)).boundary c.total := by
      rw [c.boundary_total]
      exact Or.inl (Or.inl ((g.eq_zero_iff z).1 h.symm))
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hCi z hz) h1
  have hcrit0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < t ∧ (∀ z ∈ g.criticalPoints, ε < g z) ∧
      ∀ z ∈ C, ε < g z := by
    have hC' : ∃ a : ℝ, 0 < a ∧ ∀ z ∈ C, a ≤ g z := by
      rcases C.eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
      obtain ⟨z, hz, hz'⟩ := hC.isCompact.exists_isMinOn h g.contMDiff.continuous.continuousOn
      exact ⟨g z, hmin z hz, fun y hy => hz' hy⟩
    obtain ⟨a, ha, haC⟩ := hC'
    have h0 : ∀ a : ℝ, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun a ha =>
      nhdsWithin_le_nhds (gt_mem_nhds ha)
    refine (h0 t (hv0.trans hvt)).and (Eventually.and
      ((η.finite_criticalPoints.eventually_all).2 fun z hz => ?_) ?_)
    · exact h0 _ (Rearrange.mem_Ioo_of_mem_criticalPoints hz).1
    · exact (h0 a ha).mono fun ε hε z hz => hε.trans_le (haC z hz)
  obtain ⟨ε, ⟨hεt, hεc, hεC⟩, hε0⟩ := (hcrit0.and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  have hregε : ∀ z ∈ g.criticalPoints, g z ≠ ε := fun z hz h => (hεc z hz).ne' h
  set M : ℝ := (t + g Q) / 2 with hM
  have htM : t < M := by linarith
  have hMQ : M < g Q := by linarith
  have hne : ∀ w, g (P1 w) ≤ M → P1 w ≠ Q := fun w hw h => by
    rw [h] at hw
    linarith
  have hdomε : ∀ w, g (P1 w) ≤ M → P1 w ∈ levelDomain η ε := by
    intro w hw
    have hn : P1 w ∉ g.criticalPoints := fun h =>
      hne w hw (eq_of_mem_leftHandSet_of_mem_criticalPoints hQ h (hP1l w))
    have htop := (Rearrange.mem_leftHandSet_iff η (hP1I w) hQ).1 (hP1l w)
    have hback : ∃ u ≤ (0 : ℝ), g (flow η u (P1 w)) < ε := by
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero η (hP1I w) with ⟨z, hz, h⟩ | h
      · have hzQ : z ≠ Q := fun hzQ => by
          have h1 := Rearrange.value_lt_of_tendsto_atBot (hP1I w) hn h
          have h2 := hP1le w
          rw [hzQ] at h1
          linarith
        exact absurd ⟨hz, hQ, hzQ, P1 w, hP1I w, h, htop⟩ (hfree z hz)
      · obtain ⟨u, hu, hu0⟩ := ((h.eventually (gt_mem_nhds hε0)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨u, hu0, hu⟩
    obtain ⟨u, hu0, hu⟩ := hback
    obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
      (g.contMDiff.continuous.comp (continuous_flow_time η (P1 w))).continuousOn
      (show ε ∈ Icc (g (flow η u (P1 w))) (g (flow η 0 (P1 w))) from
        ⟨le_of_lt hu, by rw [flow_zero]; exact hεt.le.trans (hP1v w)⟩)
    exact ⟨hP1I w, u', hu'⟩
  set χ : Disc (q + 3) → ℝ := fun w => max 0 (min 1 ((M - g (P1 w)) / (M - t))) with hχ
  have hχc : Continuous χ := continuous_const.max (continuous_const.min
    ((continuous_const.sub (g.contMDiff.continuous.comp hP1c)).div_const _))
  have hχM : ∀ w, g (P1 w) = M → χ w = 0 := fun w hw => by
    change max 0 (min 1 ((M - g (P1 w)) / (M - t))) = 0
    rw [hw, sub_self, zero_div, min_eq_right zero_le_one, max_self]
  set sg : Disc (q + 3) → ℝ := fun w =>
    if g (P1 w) ≤ M then χ w * levelTime η ε (P1 w) else 0 with hsg
  have hsgc : Continuous sg := by
    refine continuous_if_le (g.contMDiff.continuous.comp hP1c) continuous_const ?_
      continuousOn_const fun w hw => by rw [hχM w hw, zero_mul]
    exact hχc.continuousOn.mul ((continuousOn_levelTime hregε).comp hP1c.continuousOn
      fun w hw => hdomε w hw)
  have hTneg : ∀ w, g (P1 w) ≤ M → levelTime η ε (P1 w) ≤ 0 := by
    intro w hw
    have h1 : g (flow η (levelTime η ε (P1 w)) (P1 w)) = ε := apply_levelPush (hdomε w hw)
    by_contra hn
    have h2 := monotone_value_flow η (P1 w) (not_le.1 hn).le
    simp only [flow_zero, h1] at h2
    exact (hεt.trans_le (hP1v w)).not_ge h2
  have hsg0 : ∀ w, sg w ≤ 0 := by
    intro w
    change (if g (P1 w) ≤ M then _ else _) ≤ 0
    split_ifs with h
    · exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (hTneg w h)
    · exact le_rfl
  set H2 : C(I × Disc (q + 3), c.total) := ⟨fun z => flow η ((z.1 : ℝ) * sg z.2) (P1 z.2),
    (continuous_flow η).comp (((continuous_subtype_val.comp continuous_fst).mul
      (hsgc.comp continuous_snd)).prodMk (hP1c.comp continuous_snd))⟩ with hH2
  have h20 : ∀ w, H2 (0, w) = p (F1 w) := fun w => by
    change flow η (((0 : I) : ℝ) * sg w) (P1 w) = p (F1 w)
    rw [Set.Icc.coe_zero, zero_mul, flow_zero, hF1p]
  have h2S : ∀ u, ∀ w ∈ discSphere (q + 3), H2 (u, w) ∈ {y | g y ≤ t} := by
    intro u w hw
    have h := monotone_value_flow η (P1 w)
      (mul_nonpos_of_nonneg_of_nonpos u.2.1 (hsg0 w))
    simp only [flow_zero] at h
    exact h.trans (hP1S w hw).le
  obtain ⟨F2, hF2p, hF2m, hF2⟩ := exists_lift_homotopy p hcov F1 H2 h20 h2S hF1m
  set P2 : Disc (q + 3) → c.total := fun w => H2 (1, w) with hP2def
  have hP2 : ∀ w, P2 w = flow η (sg w) (P1 w) := fun w => by
    change flow η (((1 : I) : ℝ) * sg w) (P1 w) = _
    rw [Set.Icc.coe_one, one_mul]
  have hP2c : Continuous P2 := H2.continuous.comp (continuous_const.prodMk continuous_id)
  have hP2l : ∀ w, P2 w ∈ η.leftHandSet Q := fun w => by
    rw [hP2]
    exact (flow_mem_leftHandSet_iff (ξ := η) (hP1I w) hQ _).2 (hP1l w)
  have hP2S : ∀ w ∈ discSphere (q + 3), g (P2 w) = ε := fun w hw => by
    have hle : g (P1 w) ≤ M := (hP1S w hw).le.trans htM.le
    have hχ1 : χ w = 1 := by
      change max 0 (min 1 ((M - g (P1 w)) / (M - t))) = 1
      rw [hP1S w hw, div_self (sub_pos.2 htM).ne', min_self, max_eq_right zero_le_one]
    have e : sg w = levelTime η ε (P1 w) := by
      change (if g (P1 w) ≤ M then χ w * levelTime η ε (P1 w) else 0) = _
      rw [ite_eq_left hle, hχ1, one_mul]
    rw [hP2, e]
    exact apply_levelPush (hdomε w hle)
  have hsmall : ∃ a : ℝ, 0 < a ∧ ∀ y, f y < a → g y < ε := by
    set K : Set c.total := {y | ε ≤ g y} with hK
    have hKc : IsCompact K := (isClosed_le continuous_const g.contMDiff.continuous).isCompact
    rcases K.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun y _ => lt_of_not_ge fun hy => ?_⟩
      have : y ∈ K := hy
      rw [h] at this
      exact this
    obtain ⟨z, hz, hz'⟩ := hKc.exists_isMinOn h f.contMDiff.continuous.continuousOn
    refine ⟨f z, lt_of_le_of_ne (f.mem_Icc z).1 fun h0 => ?_, fun y hy => lt_of_not_ge
      fun h => hy.not_ge (hz' h)⟩
    have h1 : g z = 0 := (g.eq_zero_iff z).2 ((f.eq_zero_iff z).1 h0.symm)
    have h2 : ε ≤ g z := hz
    linarith
  obtain ⟨a, ha0, hasmall⟩ := hsmall
  have hpush : ∀ y ∈ η.leftHandSet Q, ∀ᶠ u in atTop, g (flow ξ (-u) y) < ε := by
    intro y hy
    have hyg : g y ≤ g Q := apply_le_of_mem_leftHandSet' η hy
    have hy1 : f y < 1 := by
      refine lt_of_le_of_ne (f.mem_Icc y).2 fun h => ?_
      have h1 : g y = 1 := (g.eq_one_iff y).2 ((f.eq_one_iff y).1 h)
      linarith [hQI.2]
    rcases (f.mem_Icc y).1.eq_or_lt with h | h
    · refine Eventually.of_forall fun u => ?_
      have h1 : g y = 0 := (g.eq_zero_iff y).2 ((f.eq_zero_iff y).1 h.symm)
      have h2 : flow ξ (-u) y = y := ξ.speedFlow.apply_of_end (Or.inl h.symm) (-u)
      rw [h2, h1]
      exact hε0
    have hyI : f y ∈ Ioo (0 : ℝ) 1 := ⟨h, hy1⟩
    rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ξ hyI with ⟨z, hz, ht⟩ | ht
    · exact absurd hy (hold z hz y ((Rearrange.mem_rightHandSet_iff ξ hyI hz).2 ht))
    · have h1 := ht.comp tendsto_neg_atTop_atBot
      exact (h1.eventually (gt_mem_nhds ha0)).mono fun u hu => hasmall _ hu
  have huni : ∃ N : ℝ, 0 ≤ N ∧ ∀ w, g (flow ξ (-N) (P2 w)) < ε := by
    set O : ℕ → Set (Disc (q + 3)) := fun n => {w | g (flow ξ (-(n : ℝ)) (P2 w)) < ε} with hO
    have hOo : ∀ n, IsOpen (O n) := fun n => isOpen_lt
      (g.contMDiff.continuous.comp ((continuous_flow ξ).comp
        (continuous_const.prodMk hP2c))) continuous_const
    have hOm : Monotone O := by
      intro n n' h w (hw : g (flow ξ (-(n : ℝ)) (P2 w)) < ε)
      have h' : (n : ℝ) ≤ n' := by exact_mod_cast h
      have e : flow ξ (-(n' : ℝ)) (P2 w) =
          flow ξ (-((n' : ℝ) - n)) (flow ξ (-(n : ℝ)) (P2 w)) := by
        rw [flow_flow]
        congr 1
        ring
      change g (flow ξ (-(n' : ℝ)) (P2 w)) < ε
      rw [e]
      exact lt_of_le_of_lt (value_flow_neg_le hC hξ
        (fun z hz => lt_trans hw (hεC z hz)) le_rfl (sub_nonneg.2 h')) hw
    obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover O hOo (fun w _ => by
      have h := (hpush _ (hP2l w)).filter_mono (le_refl atTop)
      obtain ⟨n, hn⟩ := (tendsto_natCast_atTop_atTop.eventually h).exists
      exact mem_iUnion.2 ⟨n, hn⟩) hOm.directed_le
    exact ⟨n, Nat.cast_nonneg n, fun w => hn (mem_univ w)⟩
  obtain ⟨N, hN0, hN⟩ := huni
  set H3 : C(I × Disc (q + 3), c.total) := ⟨fun z => flow ξ (-((z.1 : ℝ) * N)) (P2 z.2),
    (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
      continuous_const).neg.prodMk (hP2c.comp continuous_snd))⟩ with hH3
  have h30 : ∀ w, H3 (0, w) = p (F2 w) := fun w => by
    change flow ξ (-(((0 : I) : ℝ) * N)) (P2 w) = p (F2 w)
    rw [Set.Icc.coe_zero, zero_mul, neg_zero, flow_zero, hF2p]
  have h3S : ∀ u, ∀ w ∈ discSphere (q + 3), H3 (u, w) ∈ {y | g y ≤ t} := by
    intro u w hw
    exact (value_flow_neg_le hC hξ hεC (hP2S w hw).le (mul_nonneg u.2.1 hN0)).trans hεt.le
  obtain ⟨F3, hF3p, hF3m, hF3⟩ := exists_lift_homotopy p hcov F2 H3 h30 h3S hF2m
  have hzero : (Relative.inducedMap ℤ (discSphere (q + 3)) (p ⁻¹' {y | g y ≤ t}) F3
      hF3m).homologyMap (q + 3) = 0 := by
    refine relative_eq_zero F3 hF3m (fun w => ?_) _
    change g (p (F3 w)) ≤ t
    rw [hF3p]
    change g (flow ξ (-(((1 : I) : ℝ) * N)) (P2 w)) ≤ t
    rw [Set.Icc.coe_one, one_mul]
    exact (hN w).le.trans hεt.le
  have htv : (Relative.inducedMap ℤ (discSphere (q + 3)) (p ⁻¹' {y | g y ≤ t}) F
      hFt).homologyMap (q + 3) = 0 := by
    rw [hF1, hF2, hF3, hzero]
  have hsub : {y | g y ≤ m.value} ⊆ {y | g y ≤ t} := fun y (hy : g y ≤ m.value) =>
    hy.trans hvt.le
  have hinj : Injective (coverIncl (x := x) hsub (q + 3)) := by
    have hregv : ∀ z ∈ g.criticalPoints, g z ≠ m.value := fun z hz h =>
      hreg z hz ⟨h.ge, h.le.trans hvt.le⟩
    have hdv : ∀ y, g y ≤ t → m.value ≤ g y → y ∈ levelDomain ζ m.value := by
      intro y hyt hyv
      have hyI : g y ∈ Ioo (0 : ℝ) 1 :=
        ⟨hv0.trans_le hyv, hyt.trans_lt (htp.trans hQI.2)⟩
      have hback : ∃ u ≤ (0 : ℝ), g (flow ζ u y) ≤ m.value := by
        rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ζ hyI with ⟨z, hz, h⟩ | h
        · have h1 := Rearrange.le_value_of_tendsto_atBot h 0
          rw [flow_zero] at h1
          have h2 : g z < m.value := by
            by_contra h3
            exact hreg z hz ⟨not_lt.1 h3, h1.trans hyt⟩
          have h3 := (g.contMDiff.continuous.tendsto z).comp h
          obtain ⟨u, hu, hu0⟩ := ((h3.eventually (gt_mem_nhds h2)).and
            (eventually_le_atBot (0 : ℝ))).exists
          exact ⟨u, hu0, le_of_lt hu⟩
        · obtain ⟨u, hu, hu0⟩ := ((h.eventually (gt_mem_nhds hv0)).and
            (eventually_le_atBot (0 : ℝ))).exists
          exact ⟨u, hu0, le_of_lt hu⟩
      obtain ⟨u, hu0, hu⟩ := hback
      obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
        (g.contMDiff.continuous.comp (continuous_flow_time ζ y)).continuousOn
        (show m.value ∈ Icc (g (flow ζ u y)) (g (flow ζ 0 y)) from
          ⟨hu, by rw [flow_zero]; exact hyv⟩)
      exact ⟨hyI, u', hu'⟩
    set A' : Set (PathCover x) := p ⁻¹' {y | g y ≤ t} with hA'
    set δ : A' → ℝ := fun a => if g (p a.1) ≤ m.value then 0 else levelTime ζ m.value (p a.1)
      with hδ
    have hpa : Continuous fun a : A' => p a.1 := p.continuous.comp continuous_subtype_val
    have hδc : Continuous δ := by
      refine continuous_if_le (g.contMDiff.continuous.comp hpa) continuous_const
        continuousOn_const ?_ fun a ha => ?_
      · exact (continuousOn_levelTime hregv).comp hpa.continuousOn fun a ha => hdv _ a.2 ha
      · exact (levelTime_eq hregv ⟨ha ▸ hv0, ha ▸ hvt.trans (htp.trans hQI.2)⟩
          (by rw [flow_zero]; exact ha)).symm
    have hδv : ∀ a : A', ¬g (p a.1) ≤ m.value → g (flow ζ (δ a) (p a.1)) = m.value := by
      intro a h
      have e : δ a = levelTime ζ m.value (p a.1) := ite_eq_right h
      rw [e]
      exact apply_levelPush (hdv _ a.2 (not_le.1 h).le)
    have hδ0 : ∀ a, δ a ≤ 0 := by
      intro a
      by_cases h : g (p a.1) ≤ m.value
      · exact (ite_eq_left h).le
      by_contra hn
      have h1 := monotone_value_flow ζ (p a.1) (not_le.1 hn).le
      simp only [flow_zero] at h1
      rw [hδv a h] at h1
      exact h h1
    set H : C(I × A', c.total) := ⟨fun z => flow ζ ((z.1 : ℝ) * δ z.2) (p z.2.1),
      (continuous_flow ζ).comp (((continuous_subtype_val.comp continuous_fst).mul
        (hδc.comp continuous_snd)).prodMk (hpa.comp continuous_snd))⟩ with hH
    have hH0 : ∀ a : A', H (0, a) = p a.1 := fun a => by
      change flow ζ (((0 : I) : ℝ) * δ a) (p a.1) = p a.1
      rw [Set.Icc.coe_zero, zero_mul, flow_zero]
    set L := hcov.liftHomotopy H ⟨Subtype.val, continuous_subtype_val⟩ hH0 with hL
    have hLp : ∀ z, p (L z) = H z := fun z => congrFun (hcov.liftHomotopy_lifts H _ hH0) z
    have hL0 : ∀ a, L (0, a) = a.1 := fun a => hcov.liftHomotopy_zero H _ hH0 a
    have hLt : ∀ z, L z ∈ A' := by
      intro z
      change g (p (L z)) ≤ t
      rw [hLp]
      have h := monotone_value_flow ζ (p z.2.1)
        (mul_nonpos_of_nonneg_of_nonpos z.1.2.1 (hδ0 z.2))
      simp only [flow_zero] at h
      exact h.trans z.2.2
    refine injective_coverIncl_of_deformation hsub
      ⟨fun z => ⟨L z, hLt z⟩, L.continuous.subtype_mk _⟩ (fun a => Subtype.ext (hL0 a))
      (fun a => ?_) (fun u a ha => Subtype.ext ?_) _
    · change g (p (L (1, a))) ≤ m.value
      rw [hLp]
      change g (flow ζ (((1 : I) : ℝ) * δ a) (p a.1)) ≤ m.value
      rw [Set.Icc.coe_one, one_mul]
      by_cases h : g (p a.1) ≤ m.value
      · have e : δ a = 0 := ite_eq_left h
        rw [e, flow_zero]
        exact h
      · exact (hδv a h).le
    · have e : δ a = 0 := ite_eq_left ha
      have hc : Continuous fun u : I => L (u, a) :=
        L.continuous.comp (continuous_id.prodMk continuous_const)
      have key := hcov.eq_of_comp_eq hc (continuous_const (y := a.1)) (funext fun u => by
        change p (L (u, a)) = p a.1
        rw [hLp]
        change flow ζ ((u : ℝ) * δ a) (p a.1) = p a.1
        rw [e, mul_zero, flow_zero]) 0 (hL0 a)
      exact congrFun key u
  refine (map_eq_zero_iff _ hinj).1 ?_
  exact (relative_apply_comp F (ContinuousMap.id _) F (ContinuousMap.ext fun _ => rfl)
    (m.mapsTo_coreMap i F hF) (mapsTo_coverIncl hsub) hFt (q + 3) _).trans
    (DFunLike.congr_fun htv _)

end Novikov.SmoothCobordism.Slide
