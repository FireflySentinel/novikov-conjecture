module

public import Novikov.WallSurgery.Tori.Normal.Level

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

variable {K k n : ℕ}

def normCircle (p : LevelAmbient K k n) : LevelAmbient K k n :=
  (fun i => (‖p.1 i‖⁻¹ : ℂ) * p.1 i, p.2)

theorem norm_normCircle {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) (i : Fin n) :
    ‖(normCircle p).1 i‖ = 1 := by
  change ‖(‖p.1 i‖⁻¹ : ℂ) * p.1 i‖ = 1
  rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h i))]

theorem normCircle_ne_zero {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) (i : Fin n) :
    (normCircle p).1 i ≠ 0 := by
  refine norm_ne_zero_iff.1 ?_
  rw [norm_normCircle h]
  exact one_ne_zero

theorem normCircle_normCircle {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) :
    normCircle (normCircle p) = normCircle p := by
  refine Prod.ext (funext fun i => ?_) rfl
  change (‖(normCircle p).1 i‖⁻¹ : ℂ) * (normCircle p).1 i = (normCircle p).1 i
  rw [norm_normCircle h, Complex.ofReal_one, inv_one, one_mul]

theorem torusOf_normCircle {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) (i : Fin n) :
    torusOf ((normCircle p).1 i) = torusOf (p.1 i) := by
  change torusOf ((‖p.1 i‖⁻¹ : ℂ) * p.1 i) = _
  rw [← Complex.ofReal_inv, torusOf_real_mul (inv_pos.2 (norm_pos_iff.2 (h i)))]

theorem contDiffOn_normCircle :
    ContDiffOn ℝ ∞ (normCircle (K := K) (k := k) (n := n)) {p | ∀ i, p.1 i ≠ 0} := by
  refine (contDiffOn_pi.2 fun i => ?_).prodMk contDiff_snd.contDiffOn
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiffAt ℝ ∞ (fun q : LevelAmbient K k n => q.1 i) p :=
    (show ContDiff ℝ ∞ (fun q : LevelAmbient K k n => q.1 i) from
      contDiff_pi.1 contDiff_fst i).contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    ((h.norm ℝ (hp i)).inv (norm_ne_zero_iff.2 (hp i)))).mul h |>.congr_of_eventuallyEq
      (Eventually.of_forall fun q => by
        simp only [comp_apply, Complex.ofRealCLM_apply, Pi.inv_apply, Complex.ofReal_inv])

variable {γ : Twist k K} {y y' : StructureRep k n} {e : TwistedEmbedding K γ y}
  {e' : TwistedEmbedding K γ y'} (H : ContinuousMap.Homotopy e.collapse e'.collapse)

theorem levelValue_normCircle {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) :
    levelValue H (normCircle p) = levelValue H p := by
  have ht : (fun i => torusOf ((normCircle p).1 i)) = fun i => torusOf (p.1 i) :=
    funext (torusOf_normCircle h)
  rw [levelValue, ht]
  rfl

theorem normCircle_mem_levelDom {p : LevelAmbient K k n} (h : p ∈ levelDom H) :
    normCircle p ∈ levelDom H :=
  ⟨normCircle_ne_zero h.1, levelValue_normCircle H h.1 ▸ h.2⟩

theorem levelFun_normCircle {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0) :
    levelFun H (normCircle p) = levelFun H p := by
  rw [levelFun, levelFun, levelValue_normCircle H h]

theorem levelFun_radial {p : LevelAmbient K k n} (h : 1 / 4 < ‖p.2.1‖) {c : ℝ}
    (hr : 1 / 4 ≤ c * ‖p.2.1‖) : levelFun H (p.1, c • p.2.1, p.2.2) = levelFun H p := by
  have h0 : 0 < ‖p.2.1‖ := lt_trans (by norm_num) h
  have hu : ‖‖p.2.1‖⁻¹ • p.2.1‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have h₁ : p.2.1 = ‖p.2.1‖ • ‖p.2.1‖⁻¹ • p.2.1 := (smul_inv_smul₀ h0.ne' _).symm
  have e₁ : (clampBall p.2.1).1 = ‖p.2.1‖⁻¹ • p.2.1 := by
    conv_lhs => rw [h₁]
    exact clampBall_smul h.le hu
  have e₂ : (clampBall (c • p.2.1)).1 = ‖p.2.1‖⁻¹ • p.2.1 := by
    conv_lhs => rw [h₁, smul_smul]
    exact clampBall_smul hr hu
  have e₃ : clampBall (c • p.2.1) = clampBall p.2.1 := Subtype.ext (e₂.trans e₁.symm)
  change (fill H (clampBall (c • p.2.1), _, _)).elim 0 id = _
  rw [e₃]
  rfl

theorem isCompact_levelSet_box :
    ∃ C : Set (LevelAmbient K k n), IsCompact C ∧
      (∀ p ∈ C, p ∈ levelDom H ∧ (∀ i, ‖p.1 i‖ = 1) ∧ ‖p.2.1‖ ≤ 1) ∧
      ∀ p ∈ levelDom H, (∀ i, ‖p.1 i‖ = 1) → ‖p.2.1‖ ≤ 1 → ‖levelFun H p‖ ≤ 1 / 2 → p ∈ C := by
  set T : Set (FibreSphere K) := ((↑) : Fibre K → FibreSphere K) '' closedBall 0 (1 / 2) with hT
  have hTc : IsCompact T := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  set Z : Set (Torus n × Disc (k + 1) × FibreSphere K) :=
    (fun x => fill H (x.2.1, x.1, x.2.2)) ⁻¹' T with hZ
  have hZc : IsCompact Z := (hTc.isClosed.preimage ((fill H).continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).isCompact
  set W : Set (Fibre K) := (↑) ⁻¹' ((fun x => x.2.2) '' Z) with hW
  have hWc : IsCompact W := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage'
      (hZc.image (continuous_snd.comp continuous_snd)) ?_
    rintro _ ⟨⟨t, b, σ⟩, hx, rfl⟩
    refine OnePoint.ne_infty_iff_exists.1 fun h : σ = OnePoint.infty => ?_
    obtain ⟨w, -, hw⟩ := hx
    dsimp only at hw
    rw [h, fill_infty] at hw
    exact OnePoint.coe_ne_infty w hw
  set B : Set (LevelAmbient K k n) :=
    (univ.pi fun _ => sphere (0 : ℂ) 1) ×ˢ (closedBall 0 1 ×ˢ W) with hB
  have hBc : IsCompact B := (isCompact_univ_pi fun _ => isCompact_sphere _ _).prod
    ((isCompact_closedBall _ _).prod hWc)
  have hB0 : B ⊆ {p | ∀ i, p.1 i ≠ 0} := fun p hp i => by
    have h := hp.1 i (mem_univ _)
    rw [mem_sphere_zero_iff_norm] at h
    exact norm_ne_zero_iff.1 (h.symm ▸ one_ne_zero)
  refine ⟨B ∩ levelValue H ⁻¹' T, ?_, fun p hp => ?_, fun p hp ha hb hv => ?_⟩
  · exact hBc.of_isClosed_subset (((continuousOn_levelValue H).mono
      hB0).preimage_isClosed_of_isClosed hBc.isClosed hTc.isClosed) inter_subset_left
  · obtain ⟨hpB, w, -, hw⟩ := hp
    exact ⟨mem_levelDom_of_eq H (hB0 hpB) hw.symm, fun i => mem_sphere_zero_iff_norm.1
      (hpB.1 i (mem_univ _)), mem_closedBall_zero_iff.1 hpB.2.1⟩
  · have hm : levelValue H p ∈ T :=
      ⟨levelFun H p, mem_closedBall_zero_iff.2 hv, coe_levelFun H hp⟩
    refine ⟨⟨fun i _ => mem_sphere_zero_iff_norm.2 (ha i), mem_closedBall_zero_iff.2 hb, ?_⟩, hm⟩
    exact ⟨(fun i => torusOf (p.1 i), clampBall p.2.1, (p.2.2 : FibreSphere K)), hm, rfl⟩

open Classical in
theorem exists_level_function :
    ∃ Φ : LevelAmbient K k n → Fibre K, ContDiffOn ℝ ∞ Φ (levelDom H) ∧
      (∀ p ∈ levelDom H, 1 / 2 ≤ ‖p.2.1‖ → Φ p = levelFun H p) ∧
      (∀ p ∈ levelDom H, Φ (normCircle p) = Φ p) ∧
      (∀ p ∈ levelDom H, Φ p = 0 → Surjective (fderiv ℝ Φ p)) ∧
      IsCompact {p | p ∈ levelDom H ∧ (∀ i, ‖p.1 i‖ = 1) ∧ ‖p.2.1‖ ≤ 1 ∧ Φ p = 0} := by
  have hWo := isOpen_levelDom H
  let Wo : Opens (LevelAmbient K k n) := ⟨levelDom H, hWo⟩
  have : LocallyCompactSpace Wo := hWo.locallyCompactSpace
  have hfc : Continuous fun p : Wo => levelFun H p.1 :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_levelFun H)
  have hbc : Continuous fun p : LevelAmbient K k n => ‖p.2.1‖ :=
    (continuous_fst.comp continuous_snd).norm
  set S : Set Wo := {p | 3 / 8 ≤ ‖p.1.2.1‖} with hS
  set U : Set Wo := {p | 1 / 4 < ‖p.1.2.1‖} with hU
  have hSc : IsClosed S := isClosed_le continuous_const (hbc.comp continuous_subtype_val)
  have hUS : U ∈ 𝓝ˢ S :=
    (isOpen_lt continuous_const (hbc.comp continuous_subtype_val)).mem_nhdsSet.mpr
      fun p (hp : 3 / 8 ≤ ‖p.1.2.1‖) => show 1 / 4 < ‖p.1.2.1‖ by linarith
  have hfU : ContMDiffOn 𝓘(ℝ, LevelAmbient K k n) 𝓘(ℝ, Fibre K) ∞
      (fun p : Wo => levelFun H p.1) U := by
    intro p hp
    refine ((contMDiffAt_subtype_iff (U := Wo) (x := p)).2 ?_).contMDiffWithinAt
    exact contMDiffAt_iff_contDiffAt.2 (levelFun_contDiffAt H p.2 hp).1
  obtain ⟨G, hGF, hGS, -⟩ := hfc.exists_contMDiff_approx_and_eqOn
    𝓘(ℝ, LevelAmbient K k n) (⊤ : ℕ∞) (ε := fun _ => 1 / 4) continuous_const
    (fun _ => by norm_num) hSc hUS hfU
  set Gt : LevelAmbient K k n → Fibre K :=
    fun p => if hp : p ∈ levelDom H then G ⟨p, hp⟩ else 0 with hGt
  have hGtW : ∀ p : Wo, Gt p.1 = G p := fun p => dite_eq_left p.2
  have hGts : ContDiffOn ℝ ∞ Gt (levelDom H) := by
    intro p hp
    refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.mp ?_)
    refine (contMDiffAt_subtype_iff (U := Wo) (x := ⟨p, hp⟩)).mp ?_
    exact (G.contMDiff ⟨p, hp⟩).congr_of_eventuallyEq (Eventually.of_forall hGtW)
  set G' := Gt ∘ normCircle with hG'
  have hG's : ContDiffOn ℝ ∞ G' (levelDom H) :=
    hGts.comp (contDiffOn_normCircle.mono fun p hp => hp.1)
      fun p hp => normCircle_mem_levelDom H hp
  have hG'F : ∀ p ∈ levelDom H, 3 / 8 ≤ ‖p.2.1‖ → G' p = levelFun H p := by
    intro p hp h
    have hn := normCircle_mem_levelDom H hp
    change Gt (normCircle p) = _
    rw [hGtW ⟨_, hn⟩, hGS (show (⟨_, hn⟩ : Wo) ∈ S from h)]
    exact levelFun_normCircle H hp.1
  have hG'd : ∀ p ∈ levelDom H, ‖G' p - levelFun H p‖ < 1 / 4 := by
    intro p hp
    have hn := normCircle_mem_levelDom H hp
    change ‖Gt (normCircle p) - _‖ < _
    rw [hGtW ⟨_, hn⟩, ← levelFun_normCircle H hp.1, ← dist_eq_norm]
    exact hGF ⟨_, hn⟩
  have hsard : volume (G' '' (levelDom H ∩ {p | ¬Surjective (fderiv ℝ G' p)})) = 0 :=
    OAI.Analysis.Sard.measure_criticalValues volume G' (levelDom H) hWo
      fun p hp => hG's.contDiffAt (hWo.mem_nhds hp)
  obtain ⟨v, hvn, hvc⟩ : ∃ v : Fibre K, ‖v‖ < 1 / 4 ∧
      v ∉ G' '' (levelDom H ∩ {p | ¬Surjective (fderiv ℝ G' p)}) := by
    have hpos : 0 < volume (ball (0 : Fibre K) (1 / 4)) := measure_ball_pos volume _ (by norm_num)
    by_contra hc
    refine hpos.ne' (measure_mono_null (fun v hv => ?_) hsard)
    exact not_not.mp fun h => hc ⟨v, mem_ball_zero_iff.mp hv, h⟩
  set τ : ℝ → ℝ := fun t => smoothTransition ((1 / 4 - t) / (1 / 4 - 49 / 256)) with hτ
  have hτs : ContDiff ℝ ∞ τ := smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _)
  have hτ0 : ∀ r : ℝ, 1 / 2 ≤ r → τ (r ^ 2) = 0 := fun r hr =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith) (by norm_num))
  have hτ1 : ∀ r : ℝ, 0 ≤ r → r ≤ 7 / 16 → τ (r ^ 2) = 1 := fun r h0 hr =>
    smoothTransition.one_of_one_le (by
      rw [one_le_div (by norm_num)]
      nlinarith)
  set β : LevelAmbient K k n → ℝ := fun p => τ (‖p.2.1‖ ^ 2) with hβ
  have hβs : ContDiff ℝ ∞ β :=
    hτs.comp ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)
  set Φ : LevelAmbient K k n → Fibre K := fun p => G' p - β p • v with hΦ
  have hΦs : ContDiffOn ℝ ∞ Φ (levelDom H) := hG's.sub (hβs.smul contDiff_const).contDiffOn
  refine ⟨Φ, hΦs, fun p hp h => ?_, fun p hp => ?_, fun p hp h0 => ?_, ?_⟩
  · change G' p - τ (‖p.2.1‖ ^ 2) • v = _
    rw [hτ0 _ h, zero_smul, sub_zero]
    exact hG'F p hp (by linarith)
  · change Gt (normCircle (normCircle p)) - _ = Gt (normCircle p) - _
    rw [normCircle_normCircle hp.1]
    rfl
  · rcases lt_or_ge ‖p.2.1‖ (7 / 16) with h | h
    · have heq : Φ =ᶠ[𝓝 p] fun q => G' q - v := by
        filter_upwards [(isOpen_lt hbc continuous_const).mem_nhds h] with q (hq : ‖q.2.1‖ < 7 / 16)
        change G' q - τ (‖q.2.1‖ ^ 2) • v = _
        rw [hτ1 _ (norm_nonneg _) hq.le, one_smul]
      rw [heq.fderiv_eq, fderiv_sub_const]
      refine not_not.mp fun hs => hvc ⟨p, ⟨hp, hs⟩, ?_⟩
      have h1 : G' p = β p • v := sub_eq_zero.mp h0
      rw [h1]
      change τ (‖p.2.1‖ ^ 2) • v = v
      rw [hτ1 _ (norm_nonneg _) h.le, one_smul]
    have h38 : 3 / 8 < ‖p.2.1‖ := lt_of_lt_of_le (by norm_num) h
    have h14 : 1 / 4 < ‖p.2.1‖ := lt_trans (by norm_num) h38
    have hb0 : ‖p.2.1‖ ≠ 0 := (lt_trans (by norm_num) h14).ne'
    obtain ⟨hFs, hFd⟩ := levelFun_contDiffAt H hp h14
    have heq : Φ =ᶠ[𝓝 p] fun q => levelFun H q - β q • v := by
      filter_upwards [hWo.mem_nhds hp, (isOpen_lt continuous_const hbc).mem_nhds h38]
        with q hq (hq' : 3 / 8 < ‖q.2.1‖)
      change G' q - _ = _
      rw [hG'F q hq hq'.le]
    have hF : HasFDerivAt (levelFun H) (fderiv ℝ (levelFun H) p) p :=
      (hFs.differentiableAt (by simp)).hasFDerivAt
    set Pb : LevelAmbient K k n →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _) with hPb
    set D : LevelAmbient K k n →L[ℝ] ℝ :=
      deriv τ (‖p.2.1‖ ^ 2) • ((2 • innerSL ℝ p.2.1).comp Pb) with hD
    have hβd : HasFDerivAt β D p := by
      have h₁ : HasFDerivAt (fun q : LevelAmbient K k n => ‖q.2.1‖ ^ 2)
          ((2 • innerSL ℝ p.2.1).comp Pb) p := Pb.hasFDerivAt.norm_sq
      exact (hτs.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p h₁
    have hΦd : HasFDerivAt Φ (fderiv ℝ (levelFun H) p - D.smulRight v) p :=
      (hF.sub (hβd.smul_const v)).congr_of_eventuallyEq heq
    set rad : LevelAmbient K k n := (0, p.2.1, 0) with hrad
    have hzero : fderiv ℝ (levelFun H) p rad = 0 := by
      set ℓ : ℝ → LevelAmbient K k n := fun t => p + t • rad with hℓ
      have hℓd : HasDerivAt ℓ rad 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const rad).const_add p
        rwa [one_smul] at h
      have hℓ0 : ℓ 0 = p := by simp [hℓ]
      have h₁ : HasDerivAt (levelFun H ∘ ℓ) (fderiv ℝ (levelFun H) p rad) 0 :=
        (hℓ0.symm ▸ hF : HasFDerivAt (levelFun H) _ (ℓ 0)).comp_hasDerivAt 0 hℓd
      have h₂ : levelFun H ∘ ℓ =ᶠ[𝓝 0] fun _ => levelFun H p := by
        have hc : ContinuousAt (fun t : ℝ => (1 + t) * ‖p.2.1‖) 0 :=
          ((continuous_const.add continuous_id).mul continuous_const).continuousAt
        filter_upwards [hc.eventually_const_lt (show 1 / 4 < (1 + 0) * ‖p.2.1‖ by
            rw [add_zero, one_mul]; exact h14)] with t ht
        have e₁ : ℓ t = (p.1, (1 + t) • p.2.1, p.2.2) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · change p.1 + t • (0 : Fin n → ℂ) = p.1
            rw [smul_zero, add_zero]
          · change p.2.1 + t • p.2.1 = (1 + t) • p.2.1
            rw [add_smul, one_smul]
          · change p.2.2 + t • (0 : Fibre K) = p.2.2
            rw [smul_zero, add_zero]
        change levelFun H (ℓ t) = _
        rw [e₁]
        exact levelFun_radial H h14 ht.le
      exact h₁.unique ((hasDerivAt_const (0 : ℝ) (levelFun H p)).congr_of_eventuallyEq h₂)
    rw [hΦd.fderiv]
    intro c
    obtain ⟨δ, hδ⟩ := hFd c
    set μ := inner ℝ p.2.1 δ.2.1 / ‖p.2.1‖ ^ 2 with hμ
    refine ⟨δ - μ • rad, ?_⟩
    have h₁ : fderiv ℝ (levelFun H) p (δ - μ • rad) = c := by
      rw [map_sub, map_smul, hzero, smul_zero, sub_zero, hδ]
    have h₂ : D (δ - μ • rad) = 0 := by
      change deriv τ (‖p.2.1‖ ^ 2) * (2 • inner ℝ p.2.1 (δ.2.1 - μ • p.2.1)) = 0
      have h₃ : inner ℝ p.2.1 (δ.2.1 - μ • p.2.1) = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hμ,
          div_mul_cancel₀ _ (pow_ne_zero 2 hb0), sub_self]
      rw [h₃, smul_zero, mul_zero]
    rw [_root_.sub_apply, ContinuousLinearMap.smulRight_apply, h₁, h₂, zero_smul, sub_zero]
  · obtain ⟨C, hCc, hC, hmem⟩ := isCompact_levelSet_box H
    have e₁ : {p | p ∈ levelDom H ∧ (∀ i, ‖p.1 i‖ = 1) ∧ ‖p.2.1‖ ≤ 1 ∧ Φ p = 0} =
        C ∩ Φ ⁻¹' {0} := by
      ext p
      constructor
      · rintro ⟨hp, ha, hb, h0⟩
        refine ⟨hmem p hp ha hb ?_, h0⟩
        have h1 : G' p = β p • v := sub_eq_zero.mp h0
        have h2 : ‖G' p‖ < 1 / 4 := by
          rw [h1, norm_smul, Real.norm_of_nonneg (smoothTransition.nonneg _)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (smoothTransition.le_one _)).trans_lt hvn
        have h3 := norm_le_norm_add_norm_sub (G' p) (levelFun H p)
        have h4 := hG'd p hp
        linarith
      · rintro ⟨hp, h0⟩
        obtain ⟨h₁, h₂, h₃⟩ := hC p hp
        exact ⟨h₁, h₂, h₃, h0⟩
    rw [e₁]
    exact hCc.of_isClosed_subset ((hΦs.continuousOn.mono fun p hp =>
      (hC p hp).1).preimage_isClosed_of_isClosed hCc.isClosed isClosed_singleton) inter_subset_left

end Novikov.WallSurgery.Tori
