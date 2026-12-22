module

public import Novikov.WallSurgery.Tori.CobordismOfEquivFraming

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

variable {y' : StructureRep k n} (D : FaceHomotopy y y')

theorem hasFDerivAt_faceRadiusMap (x : EuclideanSpace ℝ (Fin k) × ℝ × ℝ) :
    ∃ L : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) →L[ℝ] (Fin k → ℝ),
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ =>
        WithLp.ofLp ((1 - (q.2.1 ^ 2 + q.2.2 / 16) / 2) • q.1)) L x ∧
      ∀ h, L h = (1 - (x.2.1 ^ 2 + x.2.2 / 16) / 2) • WithLp.ofLp h.1 -
        (x.2.1 * h.2.1 + h.2.2 / 32) • WithLp.ofLp x.1 := by
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ _ _) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    hasFDerivAt_snd.snd
  have h4 := ((hasFDerivAt_const (1 : ℝ) x).sub (((h2.pow 2).add
    (h3.mul_const (16 : ℝ)⁻¹)).mul_const (2 : ℝ)⁻¹)).smul h1
  have h5 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).hasFDerivAt.comp x h4
  refine ⟨_, h5, fun h => funext fun i => ?_⟩
  simp
  ring_nf

theorem hasFDerivAt_faceMerMap (x : EuclideanSpace ℝ (Fin k) × ℝ × ℝ) :
    ∃ L : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) →L[ℝ] (Fin (k + 1) → ℝ),
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ =>
        WithLp.ofLp (merPt q.1 q.2.1 q.2.2)) L x ∧
      ∀ h, L h = Fin.snoc (α := fun _ => ℝ)
        (fun i => -(h.2.2 / 2) * Real.cos (Real.pi * x.2.1 / 4) * x.1 i +
          (1 - x.2.2 / 2) * (-Real.sin (Real.pi * x.2.1 / 4) * (Real.pi * h.2.1 / 4)) * x.1 i +
          (1 - x.2.2 / 2) * Real.cos (Real.pi * x.2.1 / 4) * h.1 i)
        (-(h.2.2 / 2) * Real.sin (Real.pi * x.2.1 / 4) +
          (1 - x.2.2 / 2) * (Real.cos (Real.pi * x.2.1 / 4) * (Real.pi * h.2.1 / 4))) := by
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    hasFDerivAt_snd.fst
  have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) x :=
    hasFDerivAt_snd.snd
  have hr := (hasFDerivAt_const (1 : ℝ) x).sub (h3.mul_const (2 : ℝ)⁻¹)
  have hα := (h2.const_mul Real.pi).mul_const (4 : ℝ)⁻¹
  have hc := (hr.mul hα.cos)
  have hs := (hr.mul hα.sin)
  have hi : ∀ i : Fin k, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => q.1 i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hasFDerivAt_fst
  have hcomp : ∀ j : Fin (k + 1), ∃ L : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => merPt q.1 q.2.1 q.2.2 j) L x ∧
      ∀ h, L h = Fin.snoc (α := fun _ => ℝ)
        (fun i => -(h.2.2 / 2) * Real.cos (Real.pi * x.2.1 / 4) * x.1 i +
          (1 - x.2.2 / 2) * (-Real.sin (Real.pi * x.2.1 / 4) * (Real.pi * h.2.1 / 4)) * x.1 i +
          (1 - x.2.2 / 2) * Real.cos (Real.pi * x.2.1 / 4) * h.1 i)
        (-(h.2.2 / 2) * Real.sin (Real.pi * x.2.1 / 4) +
          (1 - x.2.2 / 2) * (Real.cos (Real.pi * x.2.1 / 4) * (Real.pi * h.2.1 / 4))) j := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      have e : (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ => merPt q.1 q.2.1 q.2.2 (Fin.last k)) =
          fun q => (1 - q.2.2 * 2⁻¹) * Real.sin (Real.pi * q.2.1 * 4⁻¹) := by
        funext q
        rw [merPt_last]
        simp only [div_eq_mul_inv]
      rw [e]
      refine ⟨_, hs, fun h => ?_⟩
      rw [Fin.snoc_last]
      simp
      ring_nf
    | cast i =>
      have e : (fun q : EuclideanSpace ℝ (Fin k) × ℝ × ℝ =>
          merPt q.1 q.2.1 q.2.2 i.castSucc) =
          fun q => (1 - q.2.2 * 2⁻¹) * Real.cos (Real.pi * q.2.1 * 4⁻¹) * q.1 i := by
        funext q
        simp [merPt, div_eq_mul_inv]
      rw [e]
      refine ⟨_, hc.mul (hi i), fun h => ?_⟩
      rw [Fin.snoc_castSucc]
      simp
      ring_nf
  choose L hL hLv using hcomp
  refine ⟨ContinuousLinearMap.pi L, hasFDerivAt_pi.2 hL, fun h => funext fun j => hLv j h⟩

theorem faceRot_collar (a : BandDomain k n) (ha : (a.1.2.2 : ℝ) ≤ 1 / 2)
    (ν : TangentSpace (collarModel (k + 1) n) a) :
    faceRot y (faceEmbed y a)
        (appendStab k n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) (fun b : BandDomain k n => collarCoord (faceArg b)) a ν),
          (show ℝ from mfderiv (collarModel (k + 1) n) 𝓘(ℝ) (sig (k := k) (n := n)) a ν)) =
      appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a ν) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set V : BandDomain k n → EuclideanSpace ℝ (Fin k) := fun b =>
    (dirn b : EuclideanSpace ℝ (Fin k)) with hV
  set g : BandDomain k n → EuclideanSpace ℝ (Fin k) × ℝ × ℝ := fun b => (V b, sig b, dep b)
    with hg
  set g' : BandDomain k n → (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) × (Fin n → ℝ) := fun b =>
    (g b, b.1.2.1) with hg'
  have hVs : ContMDiffAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ V a :=
    contMDiffAt_dirn a
  have hgs : ContMDiffAt (collarModel (k + 1) n)
      𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) × (Fin n → ℝ)) ∞ g' a :=
    (hVs.prodMk_space ((contMDiffAt_sig a).prodMk_space
      contMDiff_dep.contMDiffAt)).prodMk_space contMDiff_bandT.contMDiffAt
  have hgd := (hgs.mdifferentiableAt hne).hasMFDerivAt
  set G := mfderiv (collarModel (k + 1) n)
    𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) × (Fin n → ℝ)) g' a with hG
  set X : (EuclideanSpace ℝ (Fin k) × ℝ × ℝ) × (Fin n → ℝ) := G ν with hX
  set δ : EuclideanSpace ℝ (Fin k) × ℝ × ℝ := X.1 with hδ
  set τ : Fin n → ℝ := X.2 with hτn
  have hdV : mfderiv (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) V a ν = δ.1 := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := g' a)).fst).hasMFDerivAt.comp a hgd
    exact DFunLike.congr_fun h1.mfderiv ν
  have hdσ : (show ℝ from mfderiv (collarModel (k + 1) n) 𝓘(ℝ) (sig (k := k) (n := n)) a ν) =
      δ.2.1 := by
    have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := g' a)).snd).fst).hasMFDerivAt.comp a hgd
    exact DFunLike.congr_fun h1.mfderiv ν
  have hsum : ∑ i, V a i * δ.1 i = 0 := by
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin k) => ∑ i, w i ^ 2)
        (∑ i, (2 * V a i) • (EuclideanSpace.proj (𝕜 := ℝ) i)) (V a) := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := V a)).pow 2
      simpa [pow_one, two_mul, smul_smul] using h2
    have h3 := h1.hasMFDerivAt.comp a (hVs.mdifferentiableAt hne).hasMFDerivAt
    have h4 : (fun w : EuclideanSpace ℝ (Fin k) => ∑ i, w i ^ 2) ∘ V = fun _ => 1 := by
      funext b
      have h := EuclideanSpace.norm_sq_eq (V b)
      rw [hV, norm_dirn, one_pow] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      exact h.symm
    rw [h4] at h3
    have h5 := h3.mfderiv
    rw [mfderiv_const] at h5
    have h6 := DFunLike.congr_fun h5 ν
    change (0 : ℝ) = (∑ i, (2 * V a i) • (EuclideanSpace.proj (𝕜 := ℝ) i))
      (mfderiv (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) V a ν) at h6
    rw [hdV] at h6
    have h7 : (∑ i, (2 * V a i) • (EuclideanSpace.proj (𝕜 := ℝ) i)) δ.1 =
        2 * ∑ i, V a i * δ.1 i := by
      rw [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change (2 * V a i) * δ.1 i = _
        ring
    rw [h7] at h6
    linarith
  obtain ⟨L1, hL1, hL1v⟩ := hasFDerivAt_faceRadiusMap (g a)
  obtain ⟨L2, hL2, hL2v⟩ := hasFDerivAt_faceMerMap (g a)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k) × ℝ × ℝ)
    (F := Fin n → ℝ) (p := g' a)
  have hfst := hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k) × ℝ × ℝ)
    (F := Fin n → ℝ) (p := g' a)
  have hA : mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
      (fun b : BandDomain k n => collarCoord (faceArg b)) a ν = (L1 δ, τ) := by
    have h1 := ((hL1.comp (g' a) hfst).prodMk hsnd).hasMFDerivAt.comp a hgd
    exact DFunLike.congr_fun h1.mfderiv ν
  have hB : mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))
      collarCoord a ν = (L2 δ, τ) := by
    have h1 := ((hL2.comp (g' a) hfst).prodMk hsnd).hasMFDerivAt.comp a hgd
    have e : (collarCoord : BandDomain k n → (Fin (k + 1) → ℝ) × (Fin n → ℝ)) =
        fun b => (WithLp.ofLp (merPt (g b).1 (g b).2.1 (g b).2.2), b.1.2.1) := by
      funext b
      exact Prod.ext (congrArg WithLp.ofLp (collarPoint_fst b)) rfl
    rw [e]
    exact DFunLike.congr_fun h1.mfderiv ν
  have hd : sig a ^ 2 + dep a / 16 ≤ 9 / 32 := by
    have h1 := abs_lt.1 (abs_sig a)
    have h2 : sig a ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' h1.1.le h1.2.le
    have h3 : dep a ≤ 1 / 2 := ha
    linarith
  have hlev : faceLevel y (faceEmbed y a) = dep a := by
    change 16 * (faceDepth y (y.collar.toFun (faceArg a)) - sig a ^ 2) = dep a
    rw [faceDepth_faceArg]
    ring
  have hdep : faceDepth y ((faceEmbed y a).val y).1 = sig a ^ 2 + dep a / 16 :=
    faceDepth_faceArg y a
  have hcut : faceCut y (faceEmbed y a) = 1 := by
    have h3 : dep a ≤ 1 / 2 := ha
    rw [faceCut, hdep, hlev, faceClamp_of_one_le (by linarith),
      faceClamp_of_one_le (by linarith), mul_one]
  have hframe : faceFrame y (faceEmbed y a) (L1 δ, δ.2.1) = L2 δ := by
    have hdir : faceDir y ((faceEmbed y a).val y).1 = V a :=
      faceDir_collar y (faceArg a)
    have hτ₀ : ((faceEmbed y a).val y).2 = sig a := rfl
    have h1 : faceAngleAt y (faceEmbed y a) = Real.pi * sig a / 4 := by
      rw [faceAngleAt, hcut, one_mul, hτ₀]
    have h2 : faceRadial y (faceEmbed y a) = 16 := by
      rw [faceRadial, hcut]
      norm_num
    have h3 : faceShear y (faceEmbed y a) = 16 * sig a := by
      rw [faceShear, hcut, mul_one, hτ₀]
    have h4 : faceNormalScale y (faceEmbed y a) = (1 - dep a / 2) * Real.pi / 4 := by
      rw [faceNormalScale, hcut, hlev, one_mul]
      ring
    have h5 : faceTangentScale y (faceEmbed y a) = (1 - dep a / 2) *
        Real.cos (Real.pi * sig a / 4) / (1 - (sig a ^ 2 + dep a / 16) / 2) := by
      rw [faceTangentScale, hcut, hlev, hτ₀, hdep, one_mul]
      ring
    have hn : ∑ i, V a i * V a i = 1 := by
      have h := EuclideanSpace.norm_sq_eq (V a)
      rw [hV, norm_dirn, one_pow] at h
      rw [h]
      exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    have hb := faceRot_band (v := WithLp.ofLp (V a)) (dv := WithLp.ofLp δ.1) (V := V a)
      (fun _ => rfl) hn hsum (sig a) δ.2.1 (dep a) δ.2.2
      (sig a ^ 2 + dep a / 16) (by linarith)
    rw [faceFrame, hdir, h1, h2, h3, h4, h5, hL1v, hL2v]
    exact hb
  rw [hA, hB, hdσ, faceRot_apply]
  have e := (appendStab k n).symm_apply_apply (L1 δ, τ)
  rw [e]
  exact congrArg (fun z => appendStab (k + 1) n (z, τ)) hframe

theorem faceFraming_collar (ξ : Coefficient k n ⊤)
    (F₀ : StableFraming (manifoldModel (k + n)) (ξ.bundle.pullback y.map) 0)
    (hF₀ : ∀ b : collarDomain k n ⊤, (b.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      F₀.toFun (y.collar.toFun b)
          (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun b v, w, u) =
        (appendStab k n (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
          collarCoord b v), ξ.triv (y.map (y.collar.toFun b)) w, u))
    (T : C(FaceProduct y, (Fin ξ.bundle.amb → ℝ) →L[ℝ] (Fin ξ.bundle.amb → ℝ)))
    (hT1 : ∀ a : BandDomain k n, T (faceEmbed y a) = 1)
    (a : BandDomain k n) (ha : (a.1.2.2 : ℝ) ≤ 1 / 2)
    (ν : TangentSpace (collarModel (k + 1) n) a) (w : Fin ξ.bundle.amb → ℝ) (u : Fin 0 → ℝ) :
    faceFraming y D ξ F₀ T (faceEmbed y a)
        (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) (faceEmbed y) a ν, w, u) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a ν),
        ξ.triv (faceProj (faceMap y D (faceEmbed y a))) w, u) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc := (isLocalDiffeomorph_faceEmbed y a).mdifferentiableAt hne
  have harg : MDifferentiableAt (collarModel (k + 1) n) (collarModel k n)
      (faceArg (k := k) (n := n)) a := (contMDiff_faceArg a).mdifferentiableAt hne
  have hκ := (y.collar.isLocalDiffeomorph (faceArg a)).mdifferentiableAt hne
  set ν' : Fin (k + 1 + n) → ℝ :=
    mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) (faceEmbed y) a ν with hν
  have hY : faceY y (faceEmbed y a) ν' =
      mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun (faceArg a)
        (mfderiv (collarModel (k + 1) n) (collarModel k n) faceArg a ν) := by
    have h1 := mfderiv_comp a
      ((contMDiff_faceTilde y).mdifferentiableAt hne (x := faceEmbed y a)) hc
    have h2 := mfderiv_comp a hκ harg
    exact (DFunLike.congr_fun h1 ν).symm.trans (DFunLike.congr_fun h2 ν)
  have hS : faceS y (faceEmbed y a) ν' =
      (show ℝ from mfderiv (collarModel (k + 1) n) 𝓘(ℝ) (sig (k := k) (n := n)) a ν) := by
    have h1 := mfderiv_comp a
      ((contMDiff_faceTauMap y).mdifferentiableAt hne (x := faceEmbed y a)) hc
    exact (DFunLike.congr_fun h1 ν).symm
  have hcc : MDifferentiableAt (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
      (collarCoord (j := k) (n := n) (O := ⊤)) (faceArg a) := by
    have h0 : ContMDiff (collarModel k n) (collarModel k n) ∞
        (Subtype.val : collarDomain k n ⊤ → _) := contMDiff_subtype_val
    have h1 : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
        (fun b : collarDomain k n ⊤ => (b.1.1 : EuclideanSpace ℝ (Fin k))) :=
      (contMDiff_coe_handleSphere k).comp (contMDiff_fst.comp h0)
    have h2 : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
        (fun b : collarDomain k n ⊤ => (b.1.2.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp h0))
    have h3 : ContMDiff (collarModel k n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun b : collarDomain k n ⊤ => b.1.2.1) :=
      contMDiff_fst.comp (contMDiff_snd.comp h0)
    have h4 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin k) =>
        WithLp.ofLp ((1 - q.1 / 2) • q.2)) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).contDiff.comp
        ((contDiff_const.sub (contDiff_fst.div_const 2)).smul contDiff_snd)
    exact (((h4.contMDiff.comp (h2.prodMk_space h1)).prodMk_space h3) (faceArg a)).mdifferentiableAt
      hne
  have hcomp : mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord (faceArg a)
      (mfderiv (collarModel (k + 1) n) (collarModel k n) faceArg a ν) =
      mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
        (fun b : BandDomain k n => collarCoord (faceArg b)) a ν :=
    (DFunLike.congr_fun (mfderiv_comp a hcc harg) ν).symm
  have hx : y.map ((faceEmbed y a).val y).1 = faceProj (faceMap y D (faceEmbed y a)) :=
    (faceProj_faceMap y D a).symm
  have hdep : (((faceArg a).1.2.2 : unitInterval) : ℝ) ≤ 1 / 2 := by
    change sig a ^ 2 + dep a / 16 ≤ 1 / 2
    have h1 := sig_sq_add_lt a
    linarith
  have hB : faceBaseFraming y D ξ F₀ T (faceEmbed y a) (ν', w, u) =
      (appendStab k n (mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
          (fun b : BandDomain k n => collarCoord (faceArg b)) a ν),
        ξ.triv (faceProj (faceMap y D (faceEmbed y a))) w, u) := by
    rw [faceBaseFraming_apply, hT1, ← hx, hY]
    have h1 := hF₀ (faceArg a) hdep
      (mfderiv (collarModel (k + 1) n) (collarModel k n) faceArg a ν)
      (ξ.bundle.proj (y.map ((faceEmbed y a).val y).1) w) u
    refine h1.trans ?_
    exact congrArg₂ Prod.mk (by rw [hcomp]) (congrArg₂ Prod.mk (ξ.triv_proj _ _) rfl)
  rw [faceFraming_apply, hB, hS]
  exact Prod.ext (faceRot_collar y a ha ν) rfl

end Novikov.WallSurgery.Tori
