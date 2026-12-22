module

public import Novikov.WallSurgery.Tori.CobordismGlueSmooth

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo
  contMDiffAt_interval)

variable {k n : ℕ}

def seamRoot (σ τ : ℝ) : ℂ :=
  (Real.sqrt (Real.sqrt (σ ^ 2 + τ ^ 2)) : ℂ) * ((σ : ℂ) + τ * Complex.I) ^ (1 / 2 : ℂ)

theorem seamRoot_sq (σ τ : ℝ) :
    seamRoot σ τ ^ 2 = Real.sqrt (σ ^ 2 + τ ^ 2) * ((σ : ℂ) + τ * Complex.I) := by
  rw [seamRoot, mul_pow, sqrtCpow_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem seamRoot_fold {σ τ : ℝ} (h : 0 < σ) :
    0 ≤ (seamRoot σ τ).re ∧
      foldSig (seamRoot σ τ).im (seamRoot σ τ).re = σ ∧
      2 * (seamRoot σ τ).im * (seamRoot σ τ).re /
        Real.sqrt ((seamRoot σ τ).im ^ 2 + (seamRoot σ τ).re ^ 2) = τ := by
  set r := Real.sqrt (σ ^ 2 + τ ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos h 2) (sq_nonneg _))
  have hsq := seamRoot_sq σ τ
  rw [← hr] at hsq
  have h₁ : (seamRoot σ τ).re ^ 2 - (seamRoot σ τ).im ^ 2 = r * σ := by
    have := congrArg Complex.re hsq
    simp [sq] at this ⊢
    linear_combination this
  have h₂ : 2 * (seamRoot σ τ).re * (seamRoot σ τ).im = r * τ := by
    have := congrArg Complex.im hsq
    simp [sq] at this ⊢
    linear_combination this
  have h₃ : Real.sqrt ((seamRoot σ τ).im ^ 2 + (seamRoot σ τ).re ^ 2) = r := by
    have e : (seamRoot σ τ).im ^ 2 + (seamRoot σ τ).re ^ 2 = r ^ 2 := by
      have hn : ‖seamRoot σ τ ^ 2‖ = r * r := by
        rw [hsq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
          Complex.norm_add_mul_I, ← hr]
      rw [norm_pow, Complex.sq_norm, Complex.normSq_apply] at hn
      linear_combination hn
    rw [e, Real.sqrt_sq hr0.le]
  refine ⟨?_, ?_, ?_⟩
  · have hz : ((σ : ℂ) + τ * Complex.I) ≠ 0 := fun e => by
      have := congrArg Complex.re e
      simp at this
      exact h.ne' this
    rw [seamRoot, Complex.re_ofReal_mul]
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    have e : (Complex.log ((σ : ℂ) + τ * Complex.I) * (1 / 2)).im =
        ((σ : ℂ) + τ * Complex.I).arg / 2 := by
      simp [Complex.mul_im, Complex.log_im, div_eq_mul_inv]
    rw [e]
    have h1 := Complex.neg_pi_lt_arg ((σ : ℂ) + τ * Complex.I)
    have h2 := Complex.arg_le_pi ((σ : ℂ) + τ * Complex.I)
    constructor <;> linarith
  · rw [foldSig, h₃, h₁, mul_div_cancel_left₀ _ hr0.ne']
  · rw [h₃, mul_right_comm, h₂, mul_div_cancel_left₀ _ hr0.ne']

theorem seamRoot_zero {σ : ℝ} (h : 0 ≤ σ) : seamRoot σ 0 = σ := by
  have h1 : Real.sqrt (σ ^ 2 + 0 ^ 2) = σ := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq h]
  have h2 : ((σ : ℂ) + (0 : ℝ) * Complex.I) ^ (1 / 2 : ℂ) = (Real.sqrt σ : ℂ) := by
    rw [Complex.ofReal_zero, zero_mul, add_zero, Real.sqrt_eq_rpow,
      Complex.ofReal_cpow h]
    norm_num
  rw [seamRoot, h1, h2, ← Complex.ofReal_mul, Real.mul_self_sqrt h]

theorem contDiffAt_seamRoot {p : ℝ × ℝ} (h : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => seamRoot p.1 p.2) p := by
  have h0 : p.1 ^ 2 + p.2 ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (pow_pos h 2) (sq_nonneg _)).ne'
  have h1 : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h0.symm)
  have hz : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_snd).mul contDiffAt_const)
  have hm : (p.1 : ℂ) + p.2 * Complex.I ∈ Complex.slitPlane := Or.inl (by simpa using h)
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℂ) + p.2 * Complex.I) ^ (1 / 2 : ℂ)) p :=
    ContDiffAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) p (contDiffAt_cpowHalf hm) hz
  have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      (Real.sqrt (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt h0).sqrt h1)
  exact h3.mul h2

def Trans {E H A B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B]
    [ChartedSpace H B] (e : A → V) (e' : B → V) (x : A) (y : B) : Prop :=
  ∃ g : A → B, ContMDiffAt I I ∞ g x ∧ g x = y ∧ ∀ᶠ x' in 𝓝 x, e' (g x') = e x'

theorem Trans.comp {E H A B C V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace C] [ChartedSpace H C]
    {e : A → V} {e' : B → V} {e'' : C → V} {x : A} {y : B} {z : C} (h : Trans I e e' x y)
    (h' : Trans I e' e'' y z) : Trans I e e'' x z := by
  obtain ⟨g, hg, hgx, hge⟩ := h
  obtain ⟨g', hg', hgy, hge'⟩ := h'
  refine ⟨g' ∘ g, (hgx.symm ▸ hg' :).comp x hg, (congrArg g' hgx).trans hgy, ?_⟩
  have ht : Tendsto g (𝓝 x) (𝓝 y) := hgx ▸ hg.continuousAt
  filter_upwards [hge, ht.eventually hge'] with a ha ha'
  exact ha'.trans ha

theorem contMDiffAt_projAffine {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (h0 : 0 < f x) (h1 : f x < 1) :
    ContMDiffAt I (𝓡∂ 1) ∞ (fun w => projIcc (0 : ℝ) 1 zero_le_one (f w)) x := by
  refine contMDiffAt_interval (hf.congr_of_eventuallyEq ?_)
  filter_upwards [hf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h0 h1)] with w hw
  rw [projIcc_of_mem _ (Ioo_subset_Icc_self hw)]

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

def P4 : Set (y'.manifold × unitInterval) :=
  {p | p.1 ∈ D.inner ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 / 2}

theorem isOpen_P4 : IsOpen D.P4 :=
  (D.isOpen_inner.preimage continuous_fst).inter
    ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))

def U0 : Set c.data.2.manifold := (range D.u)ᶜ

def U1 : Set c'.data.2.manifold := (range D.l)ᶜ

def U2 : Set c.data.2.manifold := range D.C

def U3 : Set c.data.2.manifold := D.κ '' D.P4

theorem isOpen_U0 : IsOpen D.U0 := (isCompact_range D.continuous_u).isClosed.isOpen_compl

theorem isOpen_U1 : IsOpen D.U1 := (isCompact_range D.continuous_l).isClosed.isOpen_compl

theorem isOpen_U2 : IsOpen D.U2 := by
  rw [U2, ← image_univ]
  exact D.isOpenMap_C _ isOpen_univ

theorem isOpen_U3 : IsOpen D.U3 :=
  D.isOpen_image_κ D.hκ.isLocalDiffeomorphAt D.isOpen_P4 fun _ hp =>
    ⟨hp.1, lt_trans hp.2.2 (by norm_num)⟩

def e2 (w : c.data.2.manifold) : D.Space :=
  open scoped Classical in if h : w ∈ range D.C then D.γ h.choose else D.inl w

def e3 (w : c.data.2.manifold) : D.Space :=
  open scoped Classical in
  if h : w ∈ D.κ '' D.P4 then D.seam h.choose.1 (2 * (h.choose.2 : ℝ) - 1 / 2) else D.inl w

theorem e2_C (a : BandDomain k n) : D.e2 (D.C a) = D.γ a := by
  have h : D.C a ∈ range D.C := mem_range_self a
  rw [e2, dite_eq_left h]
  exact D.γ_eq_of_C_eq h.choose_spec

theorem e3_κ {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) :
    D.e3 (D.κ p) = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2) := by
  have h : D.κ p ∈ D.κ '' D.P4 := mem_image_of_mem _ hp
  have e : h.choose = p :=
    D.hκ.injOn (lt_trans h.choose_spec.1.2.2 (by norm_num)) (lt_trans hp.2.2 (by norm_num))
      h.choose_spec.2
  rw [e3, dite_eq_left h, e]

def foldT (_ : GlueData c c') : C(Target (k + 1) n, Target (k + 1) n) :=
  ⟨fun z => (⟨foldPt z.1.1, mem_closedBall_zero_iff.2
      (norm_foldPt_le (mem_closedBall_zero_iff.1 z.1.2))⟩, z.2),
    (Continuous.subtype_mk (continuousOn_foldPt.comp_continuous
      (continuous_subtype_val.comp continuous_fst)
      fun z => mem_closedBall_zero_iff.1 z.1.2) _).prodMk continuous_snd⟩

def foldT' : C(Target (k + 1) n, Target (k + 1) n) :=
  (targetReflection k n).comp (D.foldT.comp (targetReflection k n))

theorem lastReflection_merPt (v : EuclideanSpace ℝ (Fin k)) (σ s : ℝ) :
    Novikov.WallSurgery.Odd.lastReflection k (merPt v σ s) = merPt v (-σ) s := by
  refine disc_ext ?_ ?_
  · have h : discX (Novikov.WallSurgery.Odd.lastReflection k (merPt v σ s)) =
        discX (merPt v σ s) := by
      ext i
      change Novikov.WallSurgery.Odd.lastReflection k (merPt v σ s) i.castSucc = _
      rw [Novikov.WallSurgery.Odd.lastReflection_apply, ite_eq_right (Fin.castSucc_ne_last i)]
      rfl
    rw [h, discX_merPt, discX_merPt, show Real.pi * -σ / 4 = -(Real.pi * σ / 4) by ring,
      Real.cos_neg]
  · rw [Novikov.WallSurgery.Odd.lastReflection_apply, ite_eq_left rfl, merPt_last, merPt_last,
      show Real.pi * -σ / 4 = -(Real.pi * σ / 4) by ring, Real.sin_neg, mul_neg]

theorem lastReflection_eq_self {w : EuclideanSpace ℝ (Fin (k + 1))} (h : w (Fin.last k) = 0) :
    Novikov.WallSurgery.Odd.lastReflection k w = w := by
  ext i
  rw [Novikov.WallSurgery.Odd.lastReflection_apply]
  split_ifs with hi
  · rw [hi, h, neg_zero]
  · rfl

theorem map_u (q : y'.manifold) :
    ((c.data.2.map (D.u q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      hemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
      (c.data.2.map (D.u q)).2 = (y'.map q).2 := D.m.map_upper q

theorem map_l (q : y'.manifold) :
    ((c'.data.2.map (D.l q)).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      reflectedHemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) ∧
      (c'.data.2.map (D.l q)).2 = (y'.map q).2 := D.m'.map_lower q

theorem reflect_map_l (q : y'.manifold) :
    targetReflection k n (c'.data.2.map (D.l q)) = c.data.2.map (D.u q) := by
  refine Prod.ext (Subtype.ext ?_) ((D.map_l q).2.trans (D.map_u q).2.symm)
  rw [targetReflection_fst, (D.map_l q).1, lastReflection_reflectedHemisphere, (D.map_u q).1]

theorem u_mem_upperFace (q : y'.manifold) : D.u q ∈ upperFace c.data.2 :=
  D.m.range_upper ▸ mem_range_self q

theorem foldT_map_u_last (q : y'.manifold) :
    ((D.foldT (c.data.2.map (D.u q))).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 := by
  obtain ⟨h1, h2⟩ := (D.u_mem_upperFace q).2
  exact foldPt_last_eq_zero h1 h2

theorem seam_compat (q : y'.manifold) :
    D.foldT (c.data.2.map (D.u q)) = D.foldT' (c'.data.2.map (D.l q)) := by
  change _ = targetReflection k n (D.foldT (targetReflection k n (c'.data.2.map (D.l q))))
  rw [D.reflect_map_l]
  refine Prod.ext (Subtype.ext ?_) rfl
  exact (lastReflection_eq_self (D.foldT_map_u_last q)).symm

def fV : D.Space → Target (k + 1) n :=
  Quotient.lift (Sum.elim (fun w => D.foldT (c.data.2.map w)) fun w => D.foldT' (c'.data.2.map w))
    (by
      rintro (a | a) (b | b) h
      · exact congrArg (fun w => D.foldT (c.data.2.map w)) h
      · obtain ⟨q, rfl, rfl⟩ := h
        exact D.seam_compat q
      · obtain ⟨q, rfl, rfl⟩ := h
        exact (D.seam_compat q).symm
      · exact congrArg (fun w => D.foldT' (c'.data.2.map w)) h)

theorem fV_inl (w : c.data.2.manifold) : D.fV (D.inl w) = D.foldT (c.data.2.map w) := rfl

theorem fV_inr (w : c'.data.2.manifold) : D.fV (D.inr w) = D.foldT' (c'.data.2.map w) := rfl

theorem continuous_fV : Continuous D.fV :=
  Continuous.quotient_lift ((D.foldT.continuous.comp c.data.2.map.continuous).sumElim
    (D.foldT'.continuous.comp c'.data.2.map.continuous)) _

theorem map_C'_reflect (a : BandDomain k n) :
    targetReflection k n (c'.data.2.map (D.C' a)) = collarPoint a.1 := D.map_C' a

theorem collarPoint_eq (a : BandDomain k n) :
    collarPoint a.1 =
      (⟨merPt (dirn a) (sig a) (dep a), mem_closedBall_zero_iff.2
        (norm_merPt_le (norm_dirn a).le _ (dep_nonneg a) (by linarith [dep_lt a]))⟩,
        torusMk a.1.2.1) :=
  Prod.ext (Subtype.ext (collarPoint_fst a)) rfl

theorem foldPt_phiBand {a : BandDomain k n} {σ : ℝ} (hσ : |σ| = |sig a|) (h0 : σ ≤ 0) :
    foldPt ((collarPoint (phiBand a).1).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      merPt (dirn a) σ (dep a) := by
  have hsq : σ ^ 2 = sig a ^ 2 := by rw [← sq_abs, hσ, sq_abs]
  have e₁ : foldSig (sig a) (dep a / 4) = foldSig σ (dep a / 4) := by
    rw [foldSig, foldSig, hsq]
  have e₂ : foldDep (sig a) (dep a / 4) = foldDep σ (dep a / 4) := by
    rw [foldDep, foldDep, hsq, hσ]
  rw [collarPoint_fst, show dirn (phiBand a) = dirn a from dirn_bandPoint .., sig_phiBand,
    dep_phiBand, e₁, e₂]
  exact foldPt_merPt (norm_dirn a) (hσ ▸ abs_sig a) h0 (dep_nonneg a) (dep_lt a)

theorem fV_γ (a : BandDomain k n) : D.fV (D.γ a) = collarPoint a.1 := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · rcases le_or_gt (sig a) 0 with h | h
    · rw [D.γ_of_nonpos h, D.fV_inl, D.map_C, collarPoint_fst a]
      exact foldPt_phiBand (σ := sig a) rfl h
    · rw [D.γ_of_nonneg h.le, D.fV_inr]
      change Novikov.WallSurgery.Odd.lastReflection k (foldPt
        ((targetReflection k n (c'.data.2.map (D.C' (phiBand a)))).1 :
          EuclideanSpace ℝ (Fin (k + 1)))) = _
      rw [D.map_C'_reflect, foldPt_phiBand (a := a) (σ := -sig a) (abs_neg _)
        (neg_nonpos.2 h.le), lastReflection_merPt, neg_neg, collarPoint_fst a]
  · rcases le_or_gt (sig a) 0 with h | h
    · rw [D.γ_of_nonpos h, D.fV_inl, D.map_C]
      rfl
    · rw [D.γ_of_nonneg h.le, D.fV_inr]
      change (targetReflection k n (c'.data.2.map (D.C' (phiBand a)))).2 = _
      rw [D.map_C'_reflect]
      rfl

theorem collar_data_of_collarPoint_eq {a b : BandDomain k n}
    (h : collarPoint a.1 = collarPoint b.1) :
    a.1.1 = b.1.1 ∧ torusMk a.1.2.1 = torusMk b.1.2.1 ∧ a.1.2.2 = b.1.2.2 := by
  have h1 := congrArg (fun z : Target (k + 1) n => (z.1 : EuclideanSpace ℝ (Fin (k + 1)))) h
  change (1 - dep a / 2) • (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
    (1 - dep b / 2) • (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))) at h1
  have ha : 0 < 1 - dep a / 2 := by linarith [dep_lt a]
  have hb : 0 < 1 - dep b / 2 := by linarith [dep_lt b]
  have h2 := congrArg norm h1
  rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2,
    mem_sphere_zero_iff_norm.1 b.1.1.2, mul_one, mul_one, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le] at h2
  rw [h2] at h1
  refine ⟨Subtype.ext (smul_right_injective _ hb.ne' h1), congrArg Prod.snd h,
    Subtype.ext ?_⟩
  change dep a = dep b
  linarith

theorem C_eq_of_γ_eq {a b : BandDomain k n} (h : D.γ a = D.γ b) : D.C a = D.C b := by
  refine (c.data.2.collar.eq_iff a b).2 (collar_data_of_collarPoint_eq ?_)
  rw [← D.fV_γ, ← D.fV_γ, h]

theorem injOn_e2 : InjOn D.e2 D.U2 := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
  rw [D.e2_C, D.e2_C] at h
  exact D.C_eq_of_γ_eq h

theorem half_mem {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) :
    2 * (p.2 : ℝ) - 1 / 2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
  ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩

theorem injOn_e3 : InjOn D.e3 D.U3 := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
  rw [D.e3_κ hp, D.e3_κ hp'] at h
  have e := D.injOn_seam (x₁ := (p.1, 2 * (p.2 : ℝ) - 1 / 2))
    (x₂ := (p'.1, 2 * (p'.2 : ℝ) - 1 / 2)) ⟨hp.1, D.half_mem hp⟩ ⟨hp'.1, D.half_mem hp'⟩ h
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  refine congrArg D.κ (Prod.ext e₁ (Subtype.ext ?_))
  change 2 * (p.2 : ℝ) - 1 / 2 = 2 * (p'.2 : ℝ) - 1 / 2 at e₂
  linarith

theorem isOpenEmbedding_e0 : IsOpenEmbedding fun w : D.U0 => D.inl w.1 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (D.continuous_inl.comp continuous_subtype_val)
    (D.inl_injective.comp Subtype.val_injective) fun S hS => ?_
  have hS' := D.isOpen_U0.isOpenMap_subtype_val S hS
  rw [show (fun w : D.U0 => D.inl w.1) '' S = D.inl '' (Subtype.val '' S) from
    (image_image _ _ _).symm]
  refine D.isOpen_iff.2 ⟨by rwa [D.inl_injective.preimage_image], ?_⟩
  have e : D.inr ⁻¹' (D.inl '' (Subtype.val '' S)) = ∅ := by
    refine eq_empty_of_forall_notMem fun w' hw' => ?_
    obtain ⟨w, ⟨x, _, hx⟩, h⟩ := hw'
    obtain ⟨q, hq, _⟩ := D.inl_eq_inr.1 h
    exact x.2 ⟨q, hq.symm.trans hx.symm⟩
  rw [e]
  exact isOpen_empty

theorem isOpenEmbedding_e1 : IsOpenEmbedding fun w : D.U1 => D.inr w.1 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (D.continuous_inr.comp continuous_subtype_val)
    (D.inr_injective.comp Subtype.val_injective) fun S hS => ?_
  have hS' := D.isOpen_U1.isOpenMap_subtype_val S hS
  rw [show (fun w : D.U1 => D.inr w.1) '' S = D.inr '' (Subtype.val '' S) from
    (image_image _ _ _).symm]
  refine D.isOpen_iff.2 ⟨?_, by rwa [D.inr_injective.preimage_image]⟩
  have e : D.inl ⁻¹' (D.inr '' (Subtype.val '' S)) = ∅ := by
    refine eq_empty_of_forall_notMem fun w' hw' => ?_
    obtain ⟨w, ⟨x, _, hx⟩, h⟩ := hw'
    obtain ⟨q, _, hq⟩ := D.inl_eq_inr.1 h.symm
    exact x.2 ⟨q, hq.symm.trans hx.symm⟩
  rw [e]
  exact isOpen_empty

theorem isOpenEmbedding_e2 : IsOpenEmbedding fun w : D.U2 => D.e2 w.1 := by
  have hpre : ∀ S : Set D.Space,
      (fun w : D.U2 => D.e2 w.1) ⁻¹' S = Subtype.val ⁻¹' (D.C '' (D.γ ⁻¹' S)) := by
    intro S
    ext ⟨w, a, rfl⟩
    change D.e2 (D.C a) ∈ S ↔ D.C a ∈ D.C '' (D.γ ⁻¹' S)
    rw [D.e2_C]
    refine ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, e⟩ => ?_⟩
    rwa [← D.γ_eq_of_C_eq e]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.2 fun S hS => ?_) (fun a b h => Subtype.ext (D.injOn_e2 a.2 b.2 h))
    fun S hS => ?_
  · rw [hpre]
    exact (D.isOpenMap_C _ (hS.preimage D.continuous_γ)).preimage continuous_subtype_val
  · have e : (fun w : D.U2 => D.e2 w.1) '' S = D.γ '' (D.C ⁻¹' (Subtype.val '' S)) := by
      ext x
      constructor
      · rintro ⟨⟨w, a, rfl⟩, hw, rfl⟩
        exact ⟨a, ⟨_, hw, rfl⟩, (D.e2_C a).symm⟩
      · rintro ⟨a, ⟨w, hw, e⟩, rfl⟩
        exact ⟨w, hw, by change D.e2 w.1 = _; rw [e, D.e2_C]⟩
    rw [e]
    exact D.isOpenMap_γ _ ((D.isOpen_U2.isOpenMap_subtype_val S hS).preimage D.continuous_C)

theorem isOpenEmbedding_e3 : IsOpenEmbedding fun w : D.U3 => D.e3 w.1 := by
  set g : y'.manifold × unitInterval → D.Space :=
    fun p => D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2) with hg
  have hgc : Continuous g := D.continuous_seam.comp (continuous_fst.prodMk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
  have hlt : ∀ p ∈ D.P4, p.1 ∈ D.inner ∧ (p.2 : ℝ) < 1 := fun p hp =>
    ⟨hp.1, lt_trans hp.2.2 (by norm_num)⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_def.2 fun S hS => ?_) (fun a b h => Subtype.ext (D.injOn_e3 a.2 b.2 h))
    fun S hS => ?_
  · have e : (fun w : D.U3 => D.e3 w.1) ⁻¹' S = Subtype.val ⁻¹' (D.κ '' (D.P4 ∩ g ⁻¹' S)) := by
      ext ⟨w, p, hp, rfl⟩
      change D.e3 (D.κ p) ∈ S ↔ D.κ p ∈ D.κ '' (D.P4 ∩ g ⁻¹' S)
      rw [D.e3_κ hp]
      refine ⟨fun h => ⟨p, ⟨hp, h⟩, rfl⟩, fun ⟨p', ⟨hp', h'⟩, e⟩ => ?_⟩
      obtain rfl : p' = p := D.hκ.injOn (hlt p' hp').2 (hlt p hp).2 e
      exact h'
    rw [e]
    exact (D.isOpen_image_κ D.hκ.isLocalDiffeomorphAt (D.isOpen_P4.inter (hS.preimage hgc))
      fun p hp => hlt p hp.1).preimage continuous_subtype_val
  · set A : Set c.data.2.manifold := Subtype.val '' S with hA
    have hAo : IsOpen A := D.isOpen_U3.isOpenMap_subtype_val S hS
    set h : y'.manifold × ℝ → y'.manifold × unitInterval :=
      fun p => (p.1, projIcc 0 1 zero_le_one (p.2 / 2 + 1 / 4)) with hh
    have hhc : Continuous h := continuous_fst.prodMk
      (continuous_projIcc.comp ((continuous_snd.div_const 2).add continuous_const))
    have key : ∀ (q : y'.manifold) (τ : ℝ), τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
        ((h (q, τ)).2 : ℝ) = τ / 2 + 1 / 4 := fun q τ hτ => by
      change ((projIcc (0 : ℝ) 1 zero_le_one (τ / 2 + 1 / 4) : unitInterval) : ℝ) = _
      rw [projIcc_of_mem _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
    have e : (fun w : D.U3 => D.e3 w.1) '' S = (fun p : y'.manifold × ℝ => D.seam p.1 p.2) ''
        ((D.inner ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)) ∩ (D.κ ∘ h) ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨⟨w, p, hp, rfl⟩, hw, rfl⟩
        have hτ := D.half_mem hp
        have e1 : h (p.1, 2 * (p.2 : ℝ) - 1 / 2) = p := by
          refine Prod.ext rfl (Subtype.ext ?_)
          rw [key _ _ hτ]
          ring
        refine ⟨(p.1, 2 * (p.2 : ℝ) - 1 / 2), ⟨⟨hp.1, hτ⟩, ?_⟩, (D.e3_κ hp).symm⟩
        change D.κ (h _) ∈ A
        rw [e1]
        exact ⟨_, hw, rfl⟩
      · rintro ⟨⟨q, τ⟩, ⟨⟨hq, hτ⟩, w, hw, e2⟩, rfl⟩
        have v := key q τ hτ
        have hp : h (q, τ) ∈ D.P4 :=
          ⟨hq, by rw [v]; linarith [hτ.1], by rw [v]; linarith [hτ.2]⟩
        refine ⟨w, hw, ?_⟩
        change D.e3 w.1 = D.seam q τ
        rw [e2, Function.comp_apply, D.e3_κ hp, v, show (h (q, τ)).1 = q from rfl]
        congr 1
        ring
    rw [e]
    exact D.isOpen_image_seam ((D.isOpen_inner.prod isOpen_Ioo).inter
      (hAo.preimage (D.hκ.continuous.comp hhc))) inter_subset_left

end GlueData

end Novikov.WallSurgery.Tori
