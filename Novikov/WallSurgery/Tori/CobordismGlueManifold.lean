module

public import Novikov.WallSurgery.Tori.CobordismGlueTransition

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo
  contMDiffAt_interval)

variable {k n : ℕ}

def glueSeamTime (a : BandDomain k n) : ℝ :=
  sig a * (dep a / 4) / Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) + 1 / 4

theorem contMDiffAt_seamTime {a : BandDomain k n} (h : 0 < dep a) :
    ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ (glueSeamTime (k := k) (n := n)) a := by
  have hβ : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ (fun a : BandDomain k n => dep a / 4) a :=
    (contDiff_id.div_const 4).contMDiff.contMDiffAt.comp a contMDiff_dep.contMDiffAt
  have hp := (contMDiffAt_sig a).prodMk_space hβ
  have h0 : sig a ^ 2 + (dep a / 4) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (div_pos h four_pos) 2)).ne'
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + 1 / 4)
      (sig a, dep a / 4) :=
    ((contDiffAt_fst.mul contDiffAt_snd).div
      (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).sqrt h0)
      (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h0.symm))).add contDiffAt_const
  exact ContMDiffAt.comp (g := fun p : ℝ × ℝ => p.1 * p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2) + 1 / 4)
    a h1.contMDiffAt hp

def faceBand (a : BandDomain k n) : collarDomain k n ⊤ :=
  ⟨(dirn a, a.1.2.1, projIcc 0 1 zero_le_one (foldSig (sig a) (dep a / 4))), trivial, by
    have h := (abs_lt.1 (abs_foldSig_band a)).2
    change ((projIcc (0 : ℝ) 1 zero_le_one (foldSig (sig a) (dep a / 4)) : unitInterval) : ℝ) < 1
    rw [coe_projIcc]
    exact max_lt one_pos (min_lt_of_right_lt (h.trans (by norm_num)))⟩

theorem contMDiffAt_faceBand {a : BandDomain k n} (h : sig a = 0) (hd : 0 < dep a) :
    ContMDiffAt (collarModel (k + 1) n) (collarModel k n) ∞ (faceBand (k := k) (n := n)) a := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := by
    refine ⟨k - 1, (Nat.succ_pred_eq_of_ne_zero fun e => ?_).symm⟩
    subst e
    exact isEmptyElim (dirn a)
  have hβ : ContMDiffAt (collarModel (m + 1 + 1) n) 𝓘(ℝ) ∞
      (fun a : BandDomain (m + 1) n => dep a / 4) a :=
    (contDiff_id.div_const 4).contMDiff.contMDiffAt.comp a contMDiff_dep.contMDiffAt
  have hp := (contMDiffAt_sig a).prodMk_space hβ
  have h0 : sig a ^ 2 + (dep a / 4) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (div_pos hd four_pos) 2)).ne'
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => foldSig p.1 p.2) (sig a, dep a / 4) :=
    contDiffAt_foldSig contDiffAt_fst contDiffAt_snd h0
  have h2 : ContMDiffAt (collarModel (m + 1 + 1) n) 𝓘(ℝ) ∞
      (fun a : BandDomain (m + 1) n => foldSig (sig a) (dep a / 4)) a :=
    ContMDiffAt.comp (g := fun p : ℝ × ℝ => foldSig p.1 p.2) a h1.contMDiffAt hp
  have hv : foldSig (sig a) (dep a / 4) = dep a / 4 := by
    have hb : 0 ≤ dep a / 4 := div_nonneg (dep_nonneg a) zero_le_four
    rw [h, foldSig, zero_pow two_ne_zero, sub_zero, zero_add, Real.sqrt_sq hb, sq,
      mul_self_div_self]
  have h3 := contMDiffAt_projAffine h2 (by rw [hv]; linarith)
    (by rw [hv]; linarith [dep_lt a])
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hz : ∀ b : BandDomain (m + 1) n, (dirn b : EuclideanSpace ℝ (Fin (m + 1))) ∈ Ω :=
    fun b => ne_zero_of_mem_unit_sphere (dirn b)
  have h4 : ContMDiffAt (collarModel (m + 1 + 1) n) (𝓡 m) ∞
      (fun b : BandDomain (m + 1) n => dirn b) a := by
    classical
    have h5 := (contMDiff_normalizeSphere (k := m)).contMDiffAt.comp a
      (contMDiffAt_liftTo Ω ⟨_, hz a⟩ (contMDiffAt_dirn a) (hz a))
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun b => ?_)
    have e : (liftTo Ω ⟨_, hz a⟩ (fun b : BandDomain (m + 1) n =>
        (dirn b : EuclideanSpace ℝ (Fin (m + 1)))) b : EuclideanSpace ℝ (Fin (m + 1))) =
        (dirn b : EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [liftTo, dite_eq_left (hz b)]
    refine Subtype.ext ?_
    change (dirn b : EuclideanSpace ℝ (Fin (m + 1))) = ‖_‖⁻¹ • _
    rw [e, norm_dirn, inv_one, one_smul]
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  exact h4.prodMk (contMDiff_bandT.contMDiffAt.prodMk h3)

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

theorem γ_eq_seam {a : BandDomain k n} (h : |sig a| < dep a / 4) :
    D.γ a = D.seam (y'.collar.toFun (faceBand a))
        (2 * sig a * (dep a / 4) / Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2)) ∧
      y'.collar.toFun (faceBand a) ∈ D.inner ∧
      2 * sig a * (dep a / 4) / Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) ∈
        Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have hβ : 0 < dep a / 4 := lt_of_le_of_lt (abs_nonneg _) h
  have hβ4 : dep a / 4 < 1 / 4 := by linarith [dep_lt a]
  set r := Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hβ 2))
  have hsq : sig a ^ 2 < (dep a / 4) ^ 2 := sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2
  have hW0 : 0 < foldSig (sig a) (dep a / 4) := div_pos (sub_pos.2 hsq) hr0
  have hW4 : foldSig (sig a) (dep a / 4) ≤ 1 / 4 :=
    (abs_lt.1 (abs_foldSig_lt (c := 1 / 4) (h.trans hβ4) hβ.le hβ4)).2.le
  have hD := foldDep_band_le a
  have hD0 := foldDep_band_nonneg a
  have hDlt : foldDep (sig a) (dep a / 4) < 1 / 2 :=
    lt_of_le_of_lt (foldDep_le _ hβ.le) (by linarith)
  have hτ : |2 * sig a * (dep a / 4) / r| = foldDep (sig a) (dep a / 4) := by
    rw [foldDep, ← hr, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos hβ, abs_of_pos hr0]
  have hmem : 2 * sig a * (dep a / 4) / r ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
    have := hτ ▸ hDlt
    exact ⟨(abs_lt.1 this).1, (abs_lt.1 this).2⟩
  have hfb : faceBand a = faceColl (dirn a) a.1.2.1 (foldSig (sig a) (dep a / 4)) hW0.le
      (lt_of_le_of_lt hW4 (by norm_num)) := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    exact projIcc_of_mem zero_le_one ⟨hW0.le, hW4.trans (by norm_num)⟩
  have hin : y'.collar.toFun (faceBand a) ∈ D.inner := by
    change ‖((y'.map (y'.collar.toFun (faceBand a))).1 : EuclideanSpace ℝ (Fin k))‖ < 1
    rw [norm_map_collar, hfb]
    change 1 - foldSig (sig a) (dep a / 4) / 2 < 1
    linarith
  refine ⟨?_, hin, hmem⟩
  have hC := D.C_face (dirn a) a.1.2.1 hW0.le hW4 hD0 hD
    (abs_foldSig_band a) (lt_of_le_of_lt hD (by norm_num))
  have hC' := D.C'_face (dirn a) a.1.2.1 hW0.le hW4 hD0 hD
    (abs_foldSig_band a) (lt_of_le_of_lt hD (by norm_num))
  have hproj : projIcc (0 : ℝ) 1 zero_le_one (foldDep (sig a) (dep a / 4)) =
      ⟨foldDep (sig a) (dep a / 4), hD0, hD.trans (by norm_num)⟩ :=
    projIcc_of_mem _ ⟨hD0, hD.trans (by norm_num)⟩
  rcases le_total (sig a) 0 with hs | hs
  · have ht : 2 * sig a * (dep a / 4) / r ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos zero_le_two hs) hβ.le) hr0.le
    have e : -(2 * sig a * (dep a / 4) / r) = foldDep (sig a) (dep a / 4) := by
      rw [← hτ, abs_of_nonpos ht]
    rw [D.γ_of_nonpos hs, D.seam_of_nonpos _ ht, e, hproj, hfb]
    exact congrArg D.inl hC
  · have ht : 0 ≤ 2 * sig a * (dep a / 4) / r :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two hs) hβ.le) hr0.le
    have e : 2 * sig a * (dep a / 4) / r = foldDep (sig a) (dep a / 4) := by
      rw [← hτ, abs_of_nonneg ht]
    rw [D.γ_of_nonneg hs, D.seam_of_nonneg _ ht, e, hproj, hfb]
    exact congrArg D.inr hC'

theorem dep_pos_of_seam {a : BandDomain k n} {q : y'.manifold} (hq : q ∈ D.inner) (h : sig a = 0)
    (e : D.γ a = D.inl (D.u q)) : 0 < dep a ∧ y'.collar.toFun (faceBand a) = q := by
  have hb : 0 ≤ dep a / 4 := div_nonneg (dep_nonneg a) zero_le_four
  have hv : foldSig (sig a) (dep a / 4) = dep a / 4 := by
    rw [h, foldSig, zero_pow two_ne_zero, sub_zero, zero_add, Real.sqrt_sq hb, sq,
      mul_self_div_self]
  have hfb : faceBand a = faceColl (dirn a) a.1.2.1 (dep a / 4) hb
      (by linarith [dep_lt a]) := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
    change projIcc 0 1 zero_le_one (foldSig (sig a) (dep a / 4)) = _
    rw [hv]
    exact projIcc_of_mem zero_le_one ⟨hb, by linarith [dep_lt a]⟩
  rw [D.γ_of_nonpos h.le, D.C_phiBand_of_sig_eq_zero h] at e
  have e' : y'.collar.toFun (faceBand a) = q :=
    hfb ▸ D.u_injective (D.inl_injective e)
  refine ⟨?_, e'⟩
  have h1 : ‖((y'.map (y'.collar.toFun (faceBand a))).1 : EuclideanSpace ℝ (Fin k))‖ < 1 :=
    e'.symm ▸ hq
  rw [norm_map_collar, hfb] at h1
  change 1 - dep a / 4 / 2 < 1 at h1
  linarith

theorem trans_23_seam {a : BandDomain k n} {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    (hs : sig a = 0) (h : D.γ a = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2))
    (hτ : (p.2 : ℝ) = 1 / 4) :
    Trans (manifoldModel (k + 1 + n)) D.e2 D.e3 (D.C a) (D.κ p) := by
  have h' : D.γ a = D.inl (D.u p.1) := by
    rw [h, hτ, D.seam_of_nonpos _ (by norm_num),
      show -(2 * (1 / 4 : ℝ) - 1 / 2) = 0 by norm_num, projIcc_left]
    exact congrArg D.inl (D.hκ.zero p.1)
  obtain ⟨hd, hq⟩ := D.dep_pos_of_seam hp.1 hs h'
  obtain ⟨Ψ, hΨ, hΨa, hΨt, hΨr⟩ := exists_smoothInverse (D.isLocalDiffeomorph_C a) rfl
  set g : BandDomain k n → y'.manifold × unitInterval :=
    fun b => (y'.collar.toFun (faceBand b), projIcc 0 1 zero_le_one (glueSeamTime b)) with hg
  have hT : glueSeamTime a = 1 / 4 := by rw [glueSeamTime, hs, zero_mul, zero_div, zero_add]
  have hgs : ContMDiffAt (collarModel (k + 1) n) ((manifoldModel (k + n)).prod (𝓡∂ 1)) ∞ g a :=
    ((y'.collar.isLocalDiffeomorph _).contMDiffAt.comp a (contMDiffAt_faceBand hs hd)).prodMk
      (contMDiffAt_projAffine (contMDiffAt_seamTime hd) (by rw [hT]; norm_num)
        (by rw [hT]; norm_num))
  have hga : g a = p := by
    refine Prod.ext hq (Subtype.ext ?_)
    change ((projIcc (0 : ℝ) 1 zero_le_one (glueSeamTime a) : unitInterval) : ℝ) = p.2
    rw [hT, hτ, projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
  have hκ : ContMDiffAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) ∞ D.κ
      p := (D.hκ.isLocalDiffeomorphAt p.1 (D.notMem_boundary_of_inner hp.1) p.2
    (lt_trans hp.2.2 (by norm_num))).contMDiffAt
  refine ⟨D.κ ∘ g ∘ Ψ, ?_, ?_, ?_⟩
  · exact ContMDiffAt.comp_of_eq hκ (ContMDiffAt.comp_of_eq hgs hΨ hΨa)
      (show g (Ψ (D.C a)) = p by rw [hΨa, hga])
  · change D.κ (g (Ψ (D.C a))) = D.κ p
    rw [hΨa, hga]
  · have hn : ∀ᶠ b in 𝓝 a, |sig b| < dep b / 4 := by
      refine (isOpen_lt continuous_sig.abs (continuous_dep.div_const 4)).mem_nhds ?_
      change |sig a| < dep a / 4
      rw [hs, abs_zero]
      exact div_pos hd four_pos
    filter_upwards [hΨr, hΨt.eventually hn] with x hx hb
    change D.e3 (D.κ (g (Ψ x))) = D.e2 x
    obtain ⟨e1, e2, e3⟩ := D.γ_eq_seam hb
    have hr : 0 < Real.sqrt (sig (Ψ x) ^ 2 + (dep (Ψ x) / 4) ^ 2) :=
      Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (pow_pos (lt_of_le_of_lt (abs_nonneg _) hb) 2))
    have eT : glueSeamTime (Ψ x) = (2 * sig (Ψ x) * (dep (Ψ x) / 4) /
        Real.sqrt (sig (Ψ x) ^ 2 + (dep (Ψ x) / 4) ^ 2)) / 2 + 1 / 4 := by
      rw [glueSeamTime]
      ring
    have m : glueSeamTime (Ψ x) ∈ Ioo (0 : ℝ) (1 / 2) := by
      rw [eT]
      exact ⟨by linarith [e3.1], by linarith [e3.2]⟩
    have v : ((g (Ψ x)).2 : ℝ) = glueSeamTime (Ψ x) := by
      change ((projIcc (0 : ℝ) 1 zero_le_one (glueSeamTime (Ψ x)) : unitInterval) : ℝ) = _
      rw [projIcc_of_mem _ ⟨m.1.le, m.2.le.trans (by norm_num)⟩]
    have hm : g (Ψ x) ∈ D.P4 := ⟨e2, by rw [v]; exact m.1, by rw [v]; exact m.2⟩
    rw [D.e3_κ hm, v]
    conv_rhs => rw [← hx, D.e2_C, e1]
    congr 1
    rw [eT]
    ring

def bandT (v : HandleSphere k) (t : Fin n → ℝ) (σ s : ℝ) (a : BandDomain k n) : BandDomain k n :=
  if h : |σ| < 1 / 2 ∧ 0 ≤ s ∧ s < 1 then bandPoint v t σ s h.1 h.2.1 h.2.2 else a

theorem trans_32_seam {a : BandDomain k n} {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    (hs : sig a = 0) (h : D.γ a = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2))
    (hτ : (p.2 : ℝ) = 1 / 4) :
    Trans (manifoldModel (k + 1 + n)) D.e3 D.e2 (D.κ p) (D.C a) := by
  have h' : D.γ a = D.inl (D.u p.1) := by
    rw [h, hτ, D.seam_of_nonpos _ (by norm_num),
      show -(2 * (1 / 4 : ℝ) - 1 / 2) = 0 by norm_num, projIcc_left]
    exact congrArg D.inl (D.hκ.zero p.1)
  obtain ⟨hd, hq⟩ := D.dep_pos_of_seam hp.1 hs h'
  have hb : 0 < dep a / 4 := div_pos hd four_pos
  set a₀ := faceBand a with ha₀
  have hσ0 : (a₀.1.2.2 : ℝ) = dep a / 4 := by
    have hv : foldSig (sig a) (dep a / 4) = dep a / 4 := by
      rw [hs, foldSig, zero_pow two_ne_zero, sub_zero, zero_add, Real.sqrt_sq hb.le, sq,
        mul_self_div_self]
    change ((projIcc (0 : ℝ) 1 zero_le_one (foldSig (sig a) (dep a / 4)) : unitInterval) : ℝ) = _
    rw [hv, projIcc_of_mem _ ⟨hb.le, by linarith [dep_lt a]⟩]
  obtain ⟨Φ, hΦ, hΦq, hΦt, hΦr⟩ := exists_smoothInverse (y'.collar.isLocalDiffeomorph a₀) hq
  obtain ⟨Ξ, hΞ, hΞp, hΞt, hΞr⟩ := exists_smoothInverse
    (D.hκ.isLocalDiffeomorphAt p.1 (D.notMem_boundary_of_inner hp.1) p.2
      (lt_trans hp.2.2 (by norm_num))) rfl
  set σq : y'.manifold × unitInterval → ℝ := fun w => ((Φ w.1).1.2.2 : ℝ) with hσq
  set τq : y'.manifold × unitInterval → ℝ := fun w => 2 * (w.2 : ℝ) - 1 / 2 with hτq
  set z : y'.manifold × unitInterval → ℂ := fun w => seamRoot (σq w) (τq w) with hz
  set B : y'.manifold × unitInterval → BandDomain k n :=
    fun w => bandT (Φ w.1).1.1 (Φ w.1).1.2.1 (z w).im (4 * (z w).re) a with hB
  set J := (manifoldModel (k + n)).prod (𝓡∂ 1) with hJ
  have hΦ' : ContMDiffAt J (collarModel k n) ∞ (fun w => Φ w.1) p :=
    ContMDiffAt.comp (g := Φ) p hΦ contMDiffAt_fst
  have hval : ContMDiffAt J ((𝓡 (k - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))) ∞
      (fun w => (Φ w.1).1) p :=
    ContMDiffAt.comp (g := Subtype.val) p contMDiff_subtype_val.contMDiffAt hΦ'
  have h1 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun w => ((Φ w.1).1.1 : EuclideanSpace ℝ (Fin k))) p :=
    ContMDiffAt.comp (g := ((↑) : HandleSphere k → EuclideanSpace ℝ (Fin k))) p
      (contMDiff_coe_handleSphere k).contMDiffAt hval.fst
  have h2 : ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ (fun w => (Φ w.1).1.2.1) p := hval.snd.fst
  have h3 : ContMDiffAt J 𝓘(ℝ) ∞ σq p :=
    ContMDiffAt.comp (g := Subtype.val) p contMDiff_subtypeVal_Icc.contMDiffAt hval.snd.snd
  have h4 : ContMDiffAt J 𝓘(ℝ) ∞ τq p :=
    ContMDiffAt.comp (g := fun t : ℝ => 2 * t - 1 / 2) p
      ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.contMDiffAt
      (contMDiff_subtypeVal_Icc.contMDiffAt.comp p contMDiffAt_snd)
  have hΦp : Φ p.1 = a₀ := hΦq
  have hσp : σq p = dep a / 4 := by
    change ((Φ p.1).1.2.2 : ℝ) = _
    rw [hΦp, hσ0]
  have hτp : τq p = 0 := by
    change 2 * (p.2 : ℝ) - 1 / 2 = 0
    rw [hτ]
    norm_num
  have hzp : z p = ((dep a / 4 : ℝ) : ℂ) := by
    change seamRoot (σq p) (τq p) = _
    rw [hσp, hτp, seamRoot_zero hb.le]
  have h5 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ z p := by
    have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => seamRoot q.1 q.2) (σq p, τq p) :=
      contDiffAt_seamRoot (by change 0 < σq p; rw [hσp]; exact hb)
    exact ContMDiffAt.comp (g := fun q : ℝ × ℝ => seamRoot q.1 q.2) p h6.contMDiffAt
      (h3.prodMk_space h4)
  have h7 : ContMDiffAt J 𝓘(ℝ) ∞ (fun w => (z w).im) p :=
    ContMDiffAt.comp (g := Complex.imCLM) p Complex.imCLM.contDiff.contMDiff.contMDiffAt h5
  have h8 : ContMDiffAt J 𝓘(ℝ) ∞ (fun w => 4 * (z w).re) p :=
    ContMDiffAt.comp (g := fun q : ℂ => 4 * q.re) p
      (contDiff_const.mul Complex.reCLM.contDiff).contMDiff.contMDiffAt h5
  have hcond : ∀ᶠ w in 𝓝 p, |(z w).im| < 1 / 2 ∧ 0 < 4 * (z w).re ∧ 4 * (z w).re < 1 := by
    have c1 := h7.continuousAt.abs.eventually_lt_const (u := 1 / 2)
      (show |(z p).im| < 1 / 2 by rw [hzp, Complex.ofReal_im, abs_zero]; norm_num)
    have c2 := h8.continuousAt.eventually_const_lt (u := 0)
      (show 0 < 4 * (z p).re by rw [hzp, Complex.ofReal_re]; linarith)
    have c3 := h8.continuousAt.eventually_lt_const (u := 1)
      (show 4 * (z p).re < 1 by rw [hzp, Complex.ofReal_re]; linarith [dep_lt a])
    filter_upwards [c1, c2, c3] with w a1 a2 a3 using ⟨a1, a2, a3⟩
  have hBs : ContMDiffAt J (collarModel (k + 1) n) ∞ B p := by
    refine contMDiffAt_bandCoord h1 h2 h7 h8 ?_
    filter_upwards [hcond] with w hw
    have e : B w = bandPoint (Φ w.1).1.1 (Φ w.1).1.2.1 (z w).im (4 * (z w).re) hw.1 hw.2.1.le
        hw.2.2 := dite_eq_left ⟨hw.1, hw.2.1.le, hw.2.2⟩
    rw [e, collarPoint_fst, show dirn (bandPoint (Φ w.1).1.1 (Φ w.1).1.2.1 (z w).im
        (4 * (z w).re) hw.1 hw.2.1.le hw.2.2) = (Φ w.1).1.1 from dirn_bandPoint ..,
      sig_bandPoint]
    exact ⟨rfl, rfl⟩
  have hBp : B p = a := by
    have hw := hcond.self_of_nhds
    have e : B p = bandPoint (Φ p.1).1.1 (Φ p.1).1.2.1 (z p).im (4 * (z p).re) hw.1 hw.2.1.le
        hw.2.2 := dite_eq_left ⟨hw.1, hw.2.1.le, hw.2.2⟩
    refine e.trans (Eq.trans (Subtype.ext ?_) (bandPoint_eta a))
    have e1 : (Φ p.1).1.1 = dirn a := by rw [hΦp]; rfl
    have e2 : (Φ p.1).1.2.1 = a.1.2.1 := by rw [hΦp]; rfl
    have e3 : (z p).im = sig a := by rw [hzp, hs, Complex.ofReal_im]
    have e4 : 4 * (z p).re = dep a := by
      rw [hzp, Complex.ofReal_re]
      ring
    exact Prod.ext (congrArg₂ faceSphere e1 e3) (Prod.ext e2 (Subtype.ext e4))
  refine ⟨D.C ∘ B ∘ Ξ, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp_of_eq (D.isLocalDiffeomorph_C a).contMDiffAt
      (ContMDiffAt.comp_of_eq hBs hΞ hΞp) ?_
    change B (Ξ (D.κ p)) = a
    rw [hΞp]
    exact hBp
  · change D.C (B (Ξ (D.κ p))) = D.C a
    rw [hΞp]
    exact congrArg D.C hBp
  · have hn : ∀ᶠ w in 𝓝 p, (|(z w).im| < 1 / 2 ∧ 0 < 4 * (z w).re ∧ 4 * (z w).re < 1) ∧
        0 < σq w ∧ y'.collar.toFun (Φ w.1) = w.1 ∧ w.1 ∈ D.inner ∧ 0 < (w.2 : ℝ) ∧
        (w.2 : ℝ) < 1 / 2 := by
      have c1 := h3.continuousAt.eventually_const_lt (u := 0)
        (show 0 < σq p by rw [hσp]; exact hb)
      have c2 : ∀ᶠ w in 𝓝 p, y'.collar.toFun (Φ w.1) = w.1 :=
        (continuous_fst.tendsto p).eventually hΦr
      have c3 : ∀ᶠ w in 𝓝 p, w ∈ D.P4 := D.isOpen_P4.mem_nhds hp
      filter_upwards [hcond, c1, c2, c3] with w a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
    filter_upwards [hΞr, hΞt.eventually hn] with x hx hw
    change D.e2 (D.C (B (Ξ x))) = D.e3 x
    set w := Ξ x with hwdef
    obtain ⟨hc, hσw, hyw, hin, hw0, hw1⟩ := hw
    have e : B w = bandPoint (Φ w.1).1.1 (Φ w.1).1.2.1 (z w).im (4 * (z w).re) hc.1 hc.2.1.le
        hc.2.2 := dite_eq_left ⟨hc.1, hc.2.1.le, hc.2.2⟩
    obtain ⟨hre, hfs, hfd⟩ := seamRoot_fold (τ := τq w) hσw
    have hsb : sig (B w) = (z w).im := by rw [e]; exact sig_bandPoint ..
    have hdb : dep (B w) / 4 = (z w).re := by
      rw [e]
      exact mul_div_cancel_left₀ _ four_ne_zero
    have hfs' : foldSig (sig (B w)) (dep (B w) / 4) = σq w := by rw [hsb, hdb]; exact hfs
    have hlt : |sig (B w)| < dep (B w) / 4 := by
      rw [hsb, hdb]
      have hz0 : 0 < (z w).re := by linarith [hc.2.1]
      have hsqlt : (z w).im ^ 2 < (z w).re ^ 2 := by
        have h9 : 0 < foldSig (z w).im (z w).re := hfs.symm ▸ hσw
        have h10 : 0 < (z w).re ^ 2 - (z w).im ^ 2 := by
          refine lt_of_not_ge fun c => ?_
          exact absurd h9 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg c (Real.sqrt_nonneg _)))
        linarith
      exact abs_lt_of_sq_lt_sq hsqlt hz0.le
    obtain ⟨g1, -, -⟩ := D.γ_eq_seam hlt
    have hfb : y'.collar.toFun (faceBand (B w)) = w.1 := by
      have e' : faceBand (B w) = Φ w.1 := by
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
        · change dirn (B w) = (Φ w.1).1.1
          rw [e]
          exact dirn_bandPoint ..
        · change (B w).1.2.1 = (Φ w.1).1.2.1
          rw [e]
          rfl
        · change projIcc 0 1 zero_le_one (foldSig (sig (B w)) (dep (B w) / 4)) = (Φ w.1).1.2.2
          rw [hfs']
          exact projIcc_val zero_le_one (Φ w.1).1.2.2
      rw [e', hyw]
    have hτb : 2 * sig (B w) * (dep (B w) / 4) /
        Real.sqrt (sig (B w) ^ 2 + (dep (B w) / 4) ^ 2) = 2 * (w.2 : ℝ) - 1 / 2 := by
      rw [hsb, hdb]
      exact hfd
    have hwP : w ∈ D.P4 := ⟨hin, hw0, hw1⟩
    rw [D.e2_C, g1, hfb, hτb, ← hx, D.e3_κ hwP]

end GlueData

end Novikov.WallSurgery.Tori
