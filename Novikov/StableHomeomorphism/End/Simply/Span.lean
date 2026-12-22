module

public import Novikov.StableHomeomorphism.End.Simply.Kill
public import Novikov.SmoothCobordism.Whitney.Nearby

@[expose] public section

noncomputable section

open Set Function Topology Metric Filter
open Novikov.SmoothCobordism Novikov.SmoothCobordism.Whitney
open scoped Manifold ContDiff unitInterval Real

namespace Novikov.EndCollar

universe u

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def circlePoint (t : ℝ) : Plane := !₂[Real.cos (2 * π * t), Real.sin (2 * π * t)]

theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := by
  rw [circlePoint, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
  change ‖Real.cos (2 * π * t)‖ ^ 2 + ‖Real.sin (2 * π * t)‖ ^ 2 = 1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]

def circleLoop : C(I, sphere (0 : Plane) 1) :=
  ⟨fun t => ⟨circlePoint t.1, mem_sphere_zero_iff_norm.2 (norm_circlePoint _)⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩

theorem surjective_circleLoop : Surjective circleLoop := by
  rintro ⟨v, hv⟩
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hn : ‖z‖ = 1 := by
    have h := mem_sphere_zero_iff_norm.1 hv
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs] at h
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply, ← sq, ← sq]
    exact h
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set θ : ℝ := toIcoMod h2π 0 (Complex.arg z) with hθ
  have hmem : θ ∈ Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico h2π 0 _
  rw [zero_add] at hmem
  have ht : θ / (2 * π) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hmem.1 h2π.le, (div_le_one h2π).2 hmem.2.le⟩
  have e : θ = Complex.arg z - toIcoDiv h2π 0 (Complex.arg z) • (2 * π) :=
    (self_sub_toIcoDiv_zsmul h2π 0 _).symm
  have hcos : Real.cos θ = v 0 := by
    rw [e, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
    have h := Complex.norm_mul_cos_arg z
    rwa [hn, one_mul] at h
  have hsin : Real.sin θ = v 1 := by
    rw [e, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]
    have h := Complex.norm_mul_sin_arg z
    rwa [hn, one_mul] at h
  refine ⟨⟨θ / (2 * π), ht⟩, Subtype.ext ?_⟩
  change circlePoint (θ / (2 * π)) = v
  rw [circlePoint, mul_div_cancel₀ _ h2π.ne', hcos, hsin]
  ext i
  fin_cases i <;> rfl

theorem circleLoop_eq {s t : I} (h : circleLoop s = circleLoop t) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  have h1 : circlePoint s.1 = circlePoint t.1 := congrArg Subtype.val h
  have hc : Real.cos (2 * π * s.1) = Real.cos (2 * π * t.1) := congrArg (fun v : Plane => v 0) h1
  have hs : Real.sin (2 * π * s.1) = Real.sin (2 * π * t.1) := congrArg (fun v : Plane => v 1) h1
  have ha : ((2 * π * s.1 : ℝ) : Real.Angle) = (2 * π * t.1 : ℝ) :=
    Real.Angle.cos_sin_inj hc hs
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ha
  have h2π : (2 : ℝ) * π ≠ 0 := by positivity
  have e : s.1 - t.1 = n := by
    refine mul_left_cancel₀ h2π ?_
    rw [mul_sub]
    exact hn
  have hlo : (-1 : ℤ) ≤ n := by
    have : (-1 : ℝ) ≤ n := by linarith [s.2.1, t.2.2]
    exact_mod_cast this
  have hhi : n ≤ 1 := by
    have : (n : ℝ) ≤ 1 := by linarith [s.2.2, t.2.1]
    exact_mod_cast this
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  · push_cast at e
    have h2 : s.1 = 0 := by linarith [s.2.1, t.2.2]
    have h3 : t.1 = 1 := by linarith [s.2.1, t.2.2]
    exact Or.inr ⟨Or.inl (Subtype.ext h2), Or.inr (Subtype.ext h3)⟩
  · push_cast at e
    exact Or.inl (Subtype.ext (by linarith))
  · push_cast at e
    have h2 : s.1 = 1 := by linarith [s.2.2, t.2.1]
    have h3 : t.1 = 0 := by linarith [s.2.2, t.2.1]
    exact Or.inr ⟨Or.inr (Subtype.ext h2), Or.inl (Subtype.ext h3)⟩

theorem circleLoop_zero_one : circleLoop 0 = circleLoop 1 := by
  refine Subtype.ext ?_
  change circlePoint 0 = circlePoint 1
  rw [circlePoint, circlePoint, mul_zero, mul_one, Real.cos_zero, Real.sin_zero, Real.cos_two_pi,
    Real.sin_two_pi]

theorem exists_circle_map {X : Type*} [TopologicalSpace X] {x : X} (ℓ : Path x x) :
    ∃ f : C(sphere (0 : Plane) 1, X), ∀ t, f (circleLoop t) = ℓ t := by
  have hq : IsQuotientMap circleLoop :=
    circleLoop.continuous.isClosedMap.isQuotientMap circleLoop.continuous surjective_circleLoop
  have hfac : FactorsThrough ℓ.toContinuousMap circleLoop := fun s t h => by
    rcases circleLoop_eq h with rfl | ⟨h1, h2⟩
    · rfl
    have h3 : ∀ u : I, u = 0 ∨ u = 1 → ℓ u = x := by
      rintro u (rfl | rfl)
      · exact ℓ.source
      · exact ℓ.target
    exact (h3 s h1).trans (h3 t h2).symm
  exact ⟨hq.lift _ hfac, fun t => DFunLike.congr_fun (hq.lift_comp _ hfac) t⟩

def radial (v : Plane) : Plane := ‖v‖⁻¹ • v

theorem norm_radial {v : Plane} (h : v ≠ 0) : ‖radial v‖ = 1 := by
  rw [radial, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem radial_of_norm_eq_one {v : Plane} (h : ‖v‖ = 1) : radial v = v := by
  rw [radial, h, inv_one, one_smul]

theorem norm_smul_radial (v : Plane) : ‖v‖ • radial v = v := by
  rcases eq_or_ne v 0 with h | h
  · rw [h, norm_zero, zero_smul]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h) v

theorem contDiffAt_radial {v : Plane} (h : v ≠ 0) : ContDiffAt ℝ ∞ radial v :=
  ((contDiffAt_norm ℝ h).inv (norm_ne_zero_iff.2 h)).smul contDiffAt_id

theorem eq_zero_of_fderiv_radial {v w : Plane} (h : v ≠ 0) (h1 : fderiv ℝ radial v w = 0)
    (h2 : fderiv ℝ (fun v : Plane => ‖v‖) v w = 0) : w = 0 := by
  have hr : DifferentiableAt ℝ radial v := (contDiffAt_radial h).differentiableAt (by simp)
  have hn : DifferentiableAt ℝ (fun v : Plane => ‖v‖) v :=
    (contDiffAt_norm ℝ h (n := ∞)).differentiableAt (by simp)
  have e : (fun v : Plane => ‖v‖ • radial v) = id := funext norm_smul_radial
  have h3 := (hn.hasFDerivAt.smul hr.hasFDerivAt)
  rw [show ((fun v : Plane => ‖v‖) • radial) = id from e] at h3
  have h4 := DFunLike.congr_fun (h3.unique (hasFDerivAt_id v)) w
  rw [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, h1, h2, smul_zero, zero_smul, add_zero] at h4
  exact h4.symm

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

theorem Cut.exists_circle (c : Cut m W) (hm : 4 ≤ m) (s₀ : c.S) (ℓ : Path s₀ s₀) :
    ∃ (b : Plane → c.S) (τ : Path s₀ (b (circleLoop 0).1)),
      (∀ v : Plane, ‖v‖ = 1 → ContMDiffAt 𝓘(ℝ, Plane) (closedModel (m + 1)) ∞ b v ∧
        Injective (mfderiv 𝓘(ℝ, Plane) (closedModel (m + 1)) b v) ∧ b v ≠ s₀) ∧
      InjOn b (sphere 0 1) ∧
      ∀ β : Path (b (circleLoop 0).1) (b (circleLoop 0).1), (∀ t, β t = b (circleLoop t).1) →
        ℓ.Homotopic (τ.trans (β.trans τ.symm)) := by
  have : Nonempty c.S := ⟨s₀⟩
  obtain ⟨A⟩ := nonempty_ambient (EV := Fin (m + 1) → ℝ) (V := c.S)
  obtain ⟨AM⟩ := nonempty_ambient (EV := EuclideanSpace ℝ (Fin 0))
    (V := EuclideanSpace ℝ (Fin 0))
  obtain ⟨f, hf⟩ := exists_circle_map ℓ
  set L : (ℝ × ℝ) ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp) with hL
  obtain ⟨δ, hδ, hnear⟩ := exists_homotopic_nhds A f
  have hrad : ∀ z ∈ sphere (0 : Plane) 1, z ≠ 0 := fun z hz h => by
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hz
    exact zero_ne_one hz
  have hproj (v : Plane) (hv : v ≠ 0) : radial v ∈ sphere (0 : Plane) 1 :=
    mem_sphere_zero_iff_norm.2 (norm_radial hv)
  classical
  set F : ℝ × ℝ → c.S := fun z =>
    if h : L z ≠ 0 then f ⟨radial (L z), hproj _ h⟩ else s₀ with hF
  set K : Set (ℝ × ℝ) := L ⁻¹' sphere 0 1 with hK
  have hKc : IsCompact K := L.toHomeomorph.isCompact_preimage.2 (isCompact_sphere _ _)
  have hFK (z : ℝ × ℝ) (hz : z ∈ K) : F z = f ⟨L z, hz⟩ := by
    refine (dite_eq_left (hrad _ hz)).trans (congrArg f (Subtype.ext ?_))
    exact radial_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hz)
  have hFc : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : K.domRestrict F = fun z : K => f ⟨L z.1, z.2⟩ := funext fun z => hFK z.1 z.2
    rw [e]
    exact f.continuous.comp ((L.continuous.comp continuous_subtype_val).subtype_mk _)
  set e : sphere (0 : Plane) 1 → EuclideanSpace ℝ (Fin A.N) := fun w => A.e (f w) with he
  have hec : Continuous e := A.contMDiff.continuous.comp f.continuous
  have hcov : ∀ w : sphere (0 : Plane) 1, ∃ r > 0, ∀ w' : sphere (0 : Plane) 1,
      w' ∈ closedBall w r → dist (e w') (e w) < δ / 4 := fun w => by
    obtain ⟨r, hr, h⟩ := Metric.continuous_iff.1 hec w (δ / 4) (by positivity)
    exact ⟨r / 2, half_pos hr, fun w' hw' => h w' ((mem_closedBall.1 hw').trans_lt (half_lt_self hr))⟩
  choose r hr hrδ using hcov
  have : CompactSpace (sphere (0 : Plane) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun w => ball w (r w))
    (fun w _ => ball_mem_nhds w (hr w))
  set incl : sphere (0 : Plane) 1 → ℝ × ℝ := fun w => L.symm w.1 with hincl
  have hinclc : Continuous incl := L.symm.continuous.comp continuous_subtype_val
  have hinclK (w) : incl w ∈ K := by
    change L (L.symm w.1) ∈ sphere (0 : Plane) 1
    rw [L.apply_symm_apply]
    exact w.2
  have hFincl (w) : F (incl w) = f w := by
    rw [hFK _ (hinclK w)]
    exact congrArg f (Subtype.ext (L.apply_symm_apply w.1))
  obtain ⟨a, ha, hai, haj, -, haR, haO⟩ := exists_disk_embedding (V := c.S) A AM
    (r := fun _ => s₀) contMDiff_const (by simp; omega) (by simp; omega) hKc
    isCompact_empty (f := F) (g := fun _ => s₀) hFc (U := ∅) isOpen_empty (empty_subset _)
    contMDiffOn_const (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.1.elim)
    (ι := T) (C := fun w => incl '' closedBall w.1 (r w.1))
    (O := fun w => {s | dist (A.e s) (e w.1) < δ / 2})
    (fun w => ((isClosed_closedBall).isCompact).image hinclc)
    (fun w => image_subset_iff.2 fun w' _ => hinclK w')
    (fun w => isOpen_lt (A.contMDiff.continuous.dist continuous_const) continuous_const)
    (fun w z hz => by
      obtain ⟨w', hw', rfl⟩ := hz
      change dist (A.e (F (incl w'))) (e w.1) < δ / 2
      rw [hFincl]
      exact (hrδ w.1 w' hw').trans (by linarith))
  set b : Plane → c.S := fun v => a (L.symm v) with hb
  have hbK (v : Plane) (hv : ‖v‖ = 1) : L.symm v ∈ K := by
    change L (L.symm v) ∈ sphere (0 : Plane) 1
    rw [L.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.2 hv
  have hbs (v : Plane) (hv : ‖v‖ = 1) :
      ContMDiffAt 𝓘(ℝ, Plane) (closedModel (m + 1)) ∞ b v :=
    (ha _ (hbK v hv)).self_of_nhds.comp v L.symm.contDiff.contMDiff.contMDiffAt
  have hbc : Continuous fun w : sphere (0 : Plane) 1 => b w.1 := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    exact (hbs w.1 (mem_sphere_zero_iff_norm.1 w.2)).continuousAt.comp
      continuous_subtype_val.continuousAt
  set bC : C(sphere (0 : Plane) 1, c.S) := ⟨fun w => b w.1, hbc⟩ with hbC
  have hhom : f.Homotopic bC := by
    refine hnear bC fun w => ?_
    obtain ⟨v, hv, hw⟩ := mem_iUnion₂.1 (hT (mem_univ w))
    have h1 := hrδ v w (ball_subset_closedBall hw)
    have h2 : dist (A.e (a (incl w))) (e v) < δ / 2 :=
      haO ⟨v, hv⟩ (mem_image_of_mem _ (ball_subset_closedBall hw))
    change dist (A.e (a (incl w))) (e w) < δ
    have h3 := dist_triangle_right (A.e (a (incl w))) (e w) (e v)
    linarith
  obtain ⟨H⟩ := hhom
  set G : C(I × I, c.S) := ⟨fun z => H (z.1, circleLoop z.2),
    H.continuous.comp (continuous_fst.prodMk (circleLoop.continuous.comp continuous_snd))⟩ with hG
  have hG01 (s : I) : G (s, 0) = G (s, 1) := by
    change H (s, circleLoop 0) = H (s, circleLoop 1)
    rw [circleLoop_zero_one]
  have hG0 (t : I) : G (0, t) = ℓ t := (H.apply_zero _).trans (hf t)
  have hG1 (t : I) : G (1, t) = b (circleLoop t).1 := H.apply_one _
  have h00 : G (0, 0) = s₀ := (hG0 0).trans ℓ.source
  have h10 : G (1, 0) = b (circleLoop 0).1 := hG1 0
  set τ : Path s₀ (b (circleLoop 0).1) :=
    ⟨⟨fun s => G (s, 0), G.continuous.comp (continuous_id.prodMk continuous_const)⟩, h00, h10⟩
    with hτ
  refine ⟨b, τ, fun v hv => ⟨hbs v hv, ?_, ?_⟩, fun v hv w hw h => ?_, fun β hβ => ?_⟩
  · have h1 := (ha _ (hbK v hv)).self_of_nhds
    have h2 := mfderiv_comp v (h1.mdifferentiableAt (by simp))
      ((L.symm.contDiff (n := ∞)).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    change Injective (mfderiv 𝓘(ℝ, Plane) (closedModel (m + 1)) (a ∘ L.symm) v)
    rw [h2, mfderiv_eq_fderiv, L.symm.fderiv]
    exact (hai _ (hbK v hv)).comp L.symm.injective
  · exact fun h => haR _ (hbK v hv) (notMem_empty _) ⟨0, h.symm⟩
  · exact L.symm.injective (haj (hbK v (mem_sphere_zero_iff_norm.1 hv))
      (hbK w (mem_sphere_zero_iff_norm.1 hw)) h)
  · have h := homotopic_conj_of_square G hG01 (a := ℓ.cast h00 h00)
      (τ := τ.cast h00 h10) (b := β.cast h10 h10) (fun t => (hG0 t).symm) (fun _ => rfl)
      (fun t => (hβ t).trans (hG1 t).symm)
    obtain ⟨M⟩ := h
    refine ⟨{ toFun := M, continuous_toFun := M.continuous
              map_zero_left := M.apply_zero
              map_one_left := fun t => (M.apply_one t).trans ?_
              prop' := fun s t ht => M.eq_fst s ht }⟩
    change ((τ.cast h00 h10).trans ((β.cast h10 h10).trans (τ.cast h00 h10).symm)) t =
      (τ.trans (β.trans τ.symm)) t
    simp only [Path.trans_apply, Path.symm_apply, Path.cast_coe, Function.comp_apply]

theorem Cut.exists_push (c : Cut m W) {V : Set W} (hV : IsOpen V) (hK : c.level ⊆ V) :
    ∃ ε > 0, ∀ s : c.S, ∀ t : ℝ, |t| ≤ 2 * ε → c.map (s, t) ∈ V := by
  have hsub : (univ : Set c.S) ×ˢ ({0} : Set ℝ) ⊆ c.map ⁻¹' V := by
    rintro ⟨s, t⟩ ⟨-, rfl : t = 0⟩
    exact hK ⟨s, rfl⟩
  obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hV.preimage c.smooth.isOpenEmbedding.continuous) hsub
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB 0 (h0 rfl)
  refine ⟨ε / 3, by positivity, fun s t ht => hAB (show (s, t) ∈ A ×ˢ B from
    ⟨hA trivial, hεB ?_⟩)⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  linarith

theorem Cut.exists_inward [T2Space W] (c : Cut m W) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : C(c.side, c.side), (∀ y, (P y).1 ∈ interior c.side) ∧
      (∀ s : c.S, ∀ t : ℝ, ∀ h : c.map (s, t) ∈ c.side, t ≤ ε →
        (P ⟨c.map (s, t), h⟩).1 = c.map (s, ε)) ∧
      ∀ y : c.side, (∀ s : c.S, ∀ t : ℝ, t ≤ ε → c.map (s, t) ≠ y.1) → P y = y := by
  classical
  set e := c.smooth.isOpenEmbedding with he
  have hin (s : c.S) : c.map (s, ε) ∈ c.side := (c.mem_side s ε).2 hε.le
  set P : c.side → c.side := fun y =>
    if h : ∃ p : c.S × ℝ, p.2 ≤ ε ∧ c.map p = y.1 then ⟨c.map (h.choose.1, ε), hin _⟩ else y
    with hP
  have hP1 (s : c.S) (t : ℝ) (h : c.map (s, t) ∈ c.side) (ht : t ≤ ε) :
      (P ⟨c.map (s, t), h⟩).1 = c.map (s, ε) := by
    have hex : ∃ p : c.S × ℝ, p.2 ≤ ε ∧ c.map p = c.map (s, t) := ⟨(s, t), ht, rfl⟩
    have e1 : hex.choose = (s, t) := e.injective hex.choose_spec.2
    change (dite _ _ _ : c.side).1 = _
    rw [dite_eq_left hex]
    change c.map (hex.choose.1, ε) = c.map (s, ε)
    rw [e1]
  have hP2 (y : c.side) (h : ∀ s : c.S, ∀ t : ℝ, t ≤ ε → c.map (s, t) ≠ y.1) : P y = y :=
    dite_eq_right fun ⟨p, hp, hpy⟩ => h p.1 p.2 hp hpy
  set C₁ : Set c.side := Subtype.val ⁻¹' (c.map '' (univ ×ˢ Icc 0 ε)) with hC₁
  set C₂ : Set c.side := Subtype.val ⁻¹' (c.map '' (univ ×ˢ Ico 0 ε))ᶜ with hC₂
  have hC₁c : IsClosed C₁ :=
    (((isCompact_univ.prod isCompact_Icc).image e.continuous).isClosed).preimage
      continuous_subtype_val
  have hC₂c : IsClosed C₂ := by
    have h : C₂ = Subtype.val ⁻¹' (c.map '' (univ ×ˢ Iio ε))ᶜ := by
      ext y
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨p, ⟨-, hp⟩, hpy⟩
        exact ⟨p, ⟨trivial, hp.2⟩, hpy⟩
      · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, hpy⟩
        exact ⟨(s, t), ⟨trivial, (c.mem_side s t).1 (hpy ▸ y.2), ht⟩, hpy⟩
    rw [h]
    exact (e.isOpenMap _ (isOpen_univ.prod isOpen_Iio)).isClosed_compl.preimage
      continuous_subtype_val
  have hcov : C₁ ∪ C₂ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases h : y.1 ∈ c.map '' (univ ×ˢ Ico 0 ε)
    · exact Or.inl (image_mono (Set.prod_mono Subset.rfl Ico_subset_Icc_self) h)
    · exact Or.inr h
  have hPc : Continuous P := by
    refine continuousOn_of_two_closed hC₁c hC₂c hcov ?_ ?_
    · have : Nonempty (c.S × ℝ) ∨ IsEmpty (c.S × ℝ) := (isEmpty_or_nonempty _).symm
      rcases this with hne | hem
      swap
      · exact fun y hy => by
          obtain ⟨p, -, -⟩ := hy
          exact (hem.false p).elim
      set f := e.toOpenPartialHomeomorph c.map with hfd
      have h1 : ContinuousOn (fun y : c.side => f.symm y.1) C₁ := by
        refine f.continuousOn_symm.comp continuous_subtype_val.continuousOn fun y hy => ?_
        obtain ⟨p, -, hp⟩ := hy
        rw [← hp]
        exact f.map_source (by simp [hfd])
      have h2 : ContinuousOn (fun y : c.side => c.map ((f.symm y.1).1, ε)) C₁ :=
        e.continuous.comp_continuousOn (h1.fst.prodMk continuousOn_const)
      refine (IsInducing.subtypeVal.continuousOn_iff).2 (h2.congr fun y hy => ?_)
      obtain ⟨⟨s, t⟩, ⟨-, ht⟩, hp⟩ := hy
      have h3 : f.symm y.1 = (s, t) := by
        rw [← hp]
        exact e.toOpenPartialHomeomorph_left_inv c.map
      have e2 : y = ⟨c.map (s, t), hp ▸ y.2⟩ := Subtype.ext hp.symm
      change (P y).1 = c.map ((f.symm y.1).1, ε)
      rw [h3, e2]
      exact hP1 s t _ ht.2
    · refine continuousOn_id.congr fun y hy => ?_
      by_cases h : ∃ p : c.S × ℝ, p.2 ≤ ε ∧ c.map p = y.1
      swap
      · exact hP2 y fun s t ht hst => h ⟨(s, t), ht, hst⟩
      obtain ⟨⟨s, t⟩, ht, hp⟩ := h
      have h0 : 0 ≤ t := (c.mem_side s t).1 (hp ▸ y.2)
      have h1 : t = ε := by
        rcases ht.lt_or_eq with h | h
        · exact (hy ⟨(s, t), ⟨trivial, h0, h⟩, hp⟩).elim
        · exact h
      have e2 : y = ⟨c.map (s, t), hp ▸ y.2⟩ := Subtype.ext hp.symm
      refine Subtype.ext ?_
      change (P y).1 = y.1
      rw [e2, hP1 s t _ ht]
      exact congrArg (fun t => c.map (s, t)) h1.symm
  refine ⟨⟨P, hPc⟩, fun y => ?_, hP1, hP2⟩
  change (P y).1 ∈ interior c.side
  by_cases h : ∃ p : c.S × ℝ, p.2 ≤ ε ∧ c.map p = y.1
  · obtain ⟨⟨s, t⟩, ht, hp⟩ := h
    have e2 : y = ⟨c.map (s, t), hp ▸ y.2⟩ := Subtype.ext hp.symm
    rw [e2, hP1 s t _ ht]
    exact (c.mem_interior_side s ε).2 hε
  · have h1 : P y = y := hP2 y fun s t ht hst => h ⟨(s, t), ht, hst⟩
    rw [h1]
    by_contra hn
    have h2 : y.1 ∈ frontier c.side := by
      rw [c.isClosed.frontier_eq]
      exact ⟨y.2, hn⟩
    rw [c.frontier_side] at h2
    obtain ⟨s, hs⟩ := h2
    exact h ⟨(s, 0), hε.le, hs⟩

end Novikov.EndCollar
