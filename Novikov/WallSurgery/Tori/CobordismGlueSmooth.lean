module

public import Novikov.WallSurgery.Tori.CobordismGlueCharts

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo
  contMDiffAt_interval)

variable {k n : ℕ}

theorem contDiff_discX : ContDiff ℝ ∞ (discX (k := k)) := by
  refine contDiff_piLp' 2 fun i => ?_
  exact contDiff_piLp_apply 2

theorem contDiffAt_merDir {w : EuclideanSpace ℝ (Fin (k + 1))} (h : 0 < ‖discX w‖) :
    ContDiffAt ℝ ∞ (merDir (k := k)) w :=
  ((contDiff_discX.contDiffAt.norm ℝ (norm_pos_iff.1 h)).inv h.ne').smul
    contDiff_discX.contDiffAt

theorem contDiffAt_merSig {w : EuclideanSpace ℝ (Fin (k + 1))} (h : 0 < ‖discX w‖) :
    ContDiffAt ℝ ∞ (merSig (k := k)) w :=
  contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp w
    ((contDiff_piLp_apply 2).contDiffAt.div
      (contDiff_discX.contDiffAt.norm ℝ (norm_pos_iff.1 h)) h.ne'))

theorem contDiffAt_merPt {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {v : Y → EuclideanSpace ℝ (Fin k)} {σ s : Y → ℝ} {y : Y} (hv : ContDiffAt ℝ ∞ v y)
    (hσ : ContDiffAt ℝ ∞ σ y) (hs : ContDiffAt ℝ ∞ s y) :
    ContDiffAt ℝ ∞ (fun y => merPt (v y) (σ y) (s y)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun y => 1 - s y / 2) y := contDiffAt_const.sub (hs.div_const 2)
  have h2 : ContDiffAt ℝ ∞ (fun y => Real.pi * σ y / 4) y :=
    (contDiffAt_const.mul hσ).div_const 4
  refine contDiffAt_piLp' 2 fun i => ?_
  change ContDiffAt ℝ ∞ (fun y => Fin.snoc (α := fun _ => ℝ)
    (fun i => (1 - s y / 2) * Real.cos (Real.pi * σ y / 4) * v y i)
    ((1 - s y / 2) * Real.sin (Real.pi * σ y / 4)) i) y
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    exact h1.mul (Real.contDiff_sin.contDiffAt.comp y h2)
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (h1.mul (Real.contDiff_cos.contDiffAt.comp y h2)).mul
      ((contDiff_piLp_apply 2).contDiffAt.comp y hv)

theorem contDiffAt_foldSig {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {σ β : Y → ℝ}
    {y : Y} (hσ : ContDiffAt ℝ ∞ σ y) (hβ : ContDiffAt ℝ ∞ β y) (h : σ y ^ 2 + β y ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => foldSig (σ y) (β y)) y :=
  ((hβ.pow 2).sub (hσ.pow 2)).div (((hσ.pow 2).add (hβ.pow 2)).sqrt h)
    (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h.symm))

theorem contDiffAt_signedDep {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {σ β : Y → ℝ}
    {y : Y} (hσ : ContDiffAt ℝ ∞ σ y) (hβ : ContDiffAt ℝ ∞ β y) (h : σ y ^ 2 + β y ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => 2 * σ y * β y / Real.sqrt (σ y ^ 2 + β y ^ 2)) y :=
  ((contDiffAt_const.mul hσ).mul hβ).div (((hσ.pow 2).add (hβ.pow 2)).sqrt h)
    (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h.symm))

theorem contDiffAt_foldDep {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {σ β : Y → ℝ}
    {y : Y} (hσ : ContDiffAt ℝ ∞ σ y) (hβ : ContDiffAt ℝ ∞ β y) (h : σ y ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => foldDep (σ y) (β y)) y := by
  have h0 : σ y ^ 2 + β y ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  exact ((contDiffAt_const.mul (hσ.abs h)).mul hβ).div (((hσ.pow 2).add (hβ.pow 2)).sqrt h0)
    (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h0.symm))

theorem contDiffAt_cpowHalf {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : ℂ => z ^ (1 / 2 : ℂ)) z := by
  have h : DifferentiableOn ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) Complex.slitPlane := fun w hw =>
    (differentiableAt_id.cpow_const hw).differentiableWithinAt
  exact ((h.contDiffOn Complex.isOpen_slitPlane).contDiffAt
    (Complex.isOpen_slitPlane.mem_nhds hz)).restrict_scalars ℝ

theorem contDiffAt_halfRoot {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {σ s : Y → ℝ}
    {y : Y} (hσ : ContDiffAt ℝ ∞ σ y) (hs : ContDiffAt ℝ ∞ s y) (h : 0 < s y ∨ σ y ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => halfRoot (σ y) (s y)) y := by
  have h0 : σ y ^ 2 + s y ^ 2 ≠ 0 := by
    rcases h with h | h
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h 2)).ne'
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  have h1 : Real.sqrt (σ y ^ 2 + s y ^ 2) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) h0.symm)
  have hz : ContDiffAt ℝ ∞ (fun y => ((s y : ℂ) - σ y * Complex.I)) y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y hs).sub
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp y hσ).mul contDiffAt_const)
  have hm : (s y : ℂ) - σ y * Complex.I ∈ Complex.slitPlane := by
    rcases h with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr (by simpa using h)
  have h2 : ContDiffAt ℝ ∞ (fun y => ((s y : ℂ) - σ y * Complex.I) ^ (1 / 2 : ℂ)) y :=
    ContDiffAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) y (contDiffAt_cpowHalf hm) hz
  have h3 : ContDiffAt ℝ ∞ (fun y => (Real.sqrt (Real.sqrt (σ y ^ 2 + s y ^ 2)) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y
      ((((hσ.pow 2).add (hs.pow 2)).sqrt h0).sqrt h1)
  exact (contDiffAt_const.mul h3).mul h2

def normalizeSphere (z : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 1))))) : HandleSphere (k + 1) :=
  ⟨‖z.1‖⁻¹ • z.1, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 z.2)])⟩

theorem contMDiff_normalizeSphere :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 k) ∞
      (fun z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens (EuclideanSpace ℝ (Fin (k + 1)))) =>
        normalizeSphere ⟨z.1, z.2⟩) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens (EuclideanSpace ℝ (Fin (k + 1)))) =>
        ‖z.1‖⁻¹ • z.1) := fun z => by
    have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (k + 1)) => ‖w‖⁻¹ • w) z.1 :=
      ((contDiffAt_id.norm ℝ z.2).inv (norm_ne_zero_iff.2 z.2)).smul contDiffAt_id
    exact h1.contMDiffAt.comp z contMDiff_subtype_val.contMDiffAt
  exact h.codRestrict_sphere (n := k) fun z => (normalizeSphere ⟨z.1, z.2⟩).2

theorem contMDiffAt_bandDomain {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → BandDomain k n} {x : M}
    (h : ContMDiffAt J 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) ∞ (fun w => collarCoord (g w)) x) :
    ContMDiffAt J (collarModel (k + 1) n) ∞ g x := by
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_
  set z : M → EuclideanSpace ℝ (Fin (k + 1)) := fun w => WithLp.toLp 2 (collarCoord (g w)).1 with hz
  have hzs : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ z x :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).symm.contDiff.comp
      contDiff_fst).contMDiff.contMDiffAt.comp x h
  have ht : ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ (fun w => (collarCoord (g w)).2) x :=
    contDiff_snd.contMDiff.contMDiffAt.comp x h
  have hza : ∀ w, z w = (1 - ((g w).1.2.2 : ℝ) / 2) •
      ((g w).1.1 : EuclideanSpace ℝ (Fin (k + 1))) := fun _ => rfl
  have hr : ∀ w, 0 < 1 - ((g w).1.2.2 : ℝ) / 2 := fun w => by
    have : ((g w).1.2.2 : ℝ) < 1 := (g w).2.2
    linarith
  have hn : ∀ w, ‖z w‖ = 1 - ((g w).1.2.2 : ℝ) / 2 := fun w => by
    rw [hza, norm_smul, mem_sphere_zero_iff_norm.1 (g w).1.1.2, mul_one,
      Real.norm_of_nonneg (hr w).le]
  have hz0 : ∀ w, z w ≠ 0 := fun w => by
    rw [← norm_ne_zero_iff, hn]
    exact (hr w).ne'
  let Ω : Opens (EuclideanSpace ℝ (Fin (k + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let y0 : Ω := ⟨z x, hz0 x⟩
  classical
  have h1 : ContMDiffAt J (𝓡 k) ∞ (fun w => (g w).1.1) x := by
    have h2 := (contMDiff_normalizeSphere (k := k)).contMDiffAt.comp x
      (contMDiffAt_liftTo Ω y0 hzs (hz0 x))
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    have e : (liftTo Ω y0 z w : EuclideanSpace ℝ (Fin (k + 1))) = z w := by
      rw [liftTo, dite_eq_left (show z w ∈ Ω from hz0 w)]
    refine Subtype.ext ?_
    change ((g w).1.1 : EuclideanSpace ℝ (Fin (k + 1))) =
      ‖(liftTo Ω y0 z w : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
        (liftTo Ω y0 z w : EuclideanSpace ℝ (Fin (k + 1)))
    rw [e, hn, hza, inv_smul_smul₀ (hr w).ne']
  have h3 : ContMDiffAt J (𝓡∂ 1) ∞ (fun w => (g w).1.2.2) x := by
    refine contMDiffAt_interval ?_
    have h4 : ContMDiffAt J 𝓘(ℝ) ∞ (fun w => 2 * (1 - ‖z w‖)) x := by
      have h5 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin (k + 1)) => 2 * (1 - ‖w‖))
          (z x) := contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.norm ℝ (hz0 x)))
      exact h5.contMDiffAt.comp x hzs
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    change ((g w).1.2.2 : ℝ) = 2 * (1 - ‖z w‖)
    rw [hn]
    ring
  exact h1.prodMk (ht.prodMk h3)

theorem contMDiff_bandU : ContMDiff (collarModel (k + 1) n)
    𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
    (fun a : BandDomain k n => (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun u : HandleSphere (k + 1) => (u : EuclideanSpace ℝ (Fin (k + 1)))) :=
    contMDiff_coe_sphere
  exact h.comp (contMDiff_fst.comp contMDiff_subtype_val)

theorem contMDiff_bandT : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
    (fun a : BandDomain k n => a.1.2.1) :=
  contMDiff_fst.comp (contMDiff_snd.comp contMDiff_subtype_val)

theorem contMDiff_dep : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ) ∞ (dep (k := k) (n := n)) :=
  contMDiff_subtypeVal_Icc.comp
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_subtype_val))

theorem contMDiffAt_sig (a : BandDomain k n) :
    ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ (sig (k := k) (n := n)) a :=
  (contDiffAt_merSig (norm_discX_band a.2.1)).contMDiffAt.comp a
    contMDiff_bandU.contMDiffAt

theorem contMDiffAt_dirn (a : BandDomain k n) :
    ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun a : BandDomain k n => (dirn a : EuclideanSpace ℝ (Fin k))) a := by
  have h : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun a : BandDomain k n => merDir (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) a :=
    ContMDiffAt.comp (g := merDir (k := k)) a
      (contDiffAt_merDir (norm_discX_band a.2.1)).contMDiffAt contMDiff_bandU.contMDiffAt
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

theorem contMDiffAt_bandCoord {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {g : M → BandDomain k n} {x : M} {v : M → EuclideanSpace ℝ (Fin k)} {t : M → Fin n → ℝ}
    {σ s : M → ℝ} (hv : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ v x)
    (ht : ContMDiffAt J 𝓘(ℝ, Fin n → ℝ) ∞ t x) (hσ : ContMDiffAt J 𝓘(ℝ) ∞ σ x)
    (hs : ContMDiffAt J 𝓘(ℝ) ∞ s x)
    (e : ∀ᶠ w in 𝓝 x, ((collarPoint (g w).1).1 : EuclideanSpace ℝ (Fin (k + 1))) =
      merPt (v w) (σ w) (s w) ∧ (g w).1.2.1 = t w) :
    ContMDiffAt J (collarModel (k + 1) n) ∞ g x := by
  refine contMDiffAt_bandDomain ?_
  set P : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) → (Fin (k + 1) → ℝ) :=
    fun p => WithLp.ofLp (merPt p.1 p.2.1 p.2.2) with hP
  have hPs : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 fun p =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).contDiff.contDiffAt.comp p
      (contDiffAt_merPt contDiffAt_fst (contDiffAt_fst.comp p contDiffAt_snd)
        (contDiffAt_snd.comp p contDiffAt_snd))
  have h1 : ContMDiffAt J 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (fun w => P (v w, σ w, s w)) x :=
    hPs.contMDiff.contMDiffAt.comp x (hv.prodMk_space (hσ.prodMk_space hs))
  refine (h1.prodMk_space ht).congr_of_eventuallyEq ?_
  filter_upwards [e] with w hw
  exact Prod.ext (congrArg WithLp.ofLp hw.1) hw.2

theorem contMDiffAt_phiBand {a : BandDomain k n} (h : sig a ≠ 0) :
    ContMDiffAt (collarModel (k + 1) n) (collarModel (k + 1) n) ∞ (phiBand (k := k) (n := n)) a := by
  have hβ : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞ (fun a : BandDomain k n => dep a / 4) a :=
    (contDiff_id.div_const 4).contMDiff.contMDiffAt.comp a contMDiff_dep.contMDiffAt
  have hp := (contMDiffAt_sig a).prodMk_space hβ
  have h0 : sig a ^ 2 + (dep a / 4) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => foldSig p.1 p.2) (sig a, dep a / 4) :=
    contDiffAt_foldSig contDiffAt_fst contDiffAt_snd h0
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => foldDep p.1 p.2) (sig a, dep a / 4) :=
    contDiffAt_foldDep contDiffAt_fst contDiffAt_snd h
  refine contMDiffAt_bandCoord (contMDiffAt_dirn a) contMDiff_bandT.contMDiffAt
    (h1.contMDiffAt.comp a hp) (h2.contMDiffAt.comp a hp) (Eventually.of_forall fun w => ?_)
  refine ⟨?_, rfl⟩
  rw [collarPoint_fst, show dirn (phiBand w) = dirn w from dirn_bandPoint .., sig_phiBand,
    dep_phiBand]
  rfl

def unphiT (ε : ℝ) (hε : |ε| = 1) (b : BandDomain k n) : BandDomain k n :=
  open scoped Classical in if h : NearRoot b then unphiBand ε hε b h else b

theorem unphiT_of_near (ε : ℝ) (hε : |ε| = 1) {b : BandDomain k n} (h : NearRoot b) :
    unphiT ε hε b = unphiBand ε hε b h := dite_eq_left h

theorem contMDiffAt_unphiT (ε : ℝ) (hε : |ε| = 1) {b : BandDomain k n} (hb : NearRoot b)
    (h : 0 < dep b ∨ sig b ≠ 0) :
    ContMDiffAt (collarModel (k + 1) n) (collarModel (k + 1) n) ∞ (unphiT ε hε) b := by
  have hp := (contMDiffAt_sig b).prodMk_space contMDiff_dep.contMDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => halfRoot p.1 p.2) (sig b, dep b) :=
    contDiffAt_halfRoot contDiffAt_fst contDiffAt_snd h
  have h2 : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, ℂ) ∞ (rootPt (k := k) (n := n)) b :=
    h1.contMDiffAt.comp b hp
  have hre : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞
      (fun w : BandDomain k n => 4 * (rootPt w).re) b :=
    (contDiff_const.mul Complex.reCLM.contDiff).contMDiff.contMDiffAt.comp b h2
  have him : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ) ∞
      (fun w : BandDomain k n => ε * (rootPt w).im) b :=
    (contDiff_const.mul Complex.imCLM.contDiff).contMDiff.contMDiffAt.comp b h2
  refine contMDiffAt_bandCoord (contMDiffAt_dirn b) contMDiff_bandT.contMDiffAt him hre ?_
  filter_upwards [GlueData.isOpen_nearRoot.mem_nhds hb] with w hw
  rw [unphiT_of_near ε hε hw, collarPoint_fst,
    show dirn (unphiBand ε hε w hw) = dirn w from dirn_bandPoint ..,
    show sig (unphiBand ε hε w hw) = ε * (rootPt w).im from sig_bandPoint ..]
  exact ⟨rfl, rfl⟩

end Novikov.WallSurgery.Tori
