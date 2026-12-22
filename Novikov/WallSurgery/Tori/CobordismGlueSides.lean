module

public import Novikov.WallSurgery.Tori.CobordismGlueStdFraming
public import Novikov.WallSurgery.Tori.CobordismPaste

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Odd (lastReflection)

variable {k n s : ℕ}

theorem liftDisc_id : liftDisc n (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))) =
    ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨⟨x, t⟩, rfl⟩ := (appendStab (k + 1) n).surjective X
  rw [liftDisc_appendStab]
  rfl

theorem det_frameB_conj {A : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)}
    (h : A.det ≠ 0) : ((flipAmbient k n).toContinuousLinearMap.comp
      (A.comp (flipAmbient k n).toContinuousLinearMap)).det ≠ 0 := by
  change LinearMap.det ((flipAmbient k n).toLinearEquiv.toLinearMap ∘ₗ
    (A.toLinearMap ∘ₗ (flipAmbient k n).toLinearEquiv.toLinearMap)) ≠ 0
  rw [LinearMap.det_comp, LinearMap.det_comp]
  exact mul_ne_zero (flipAmbient k n).toLinearEquiv.isUnit_det'.ne_zero
    (mul_ne_zero h (flipAmbient k n).toLinearEquiv.isUnit_det'.ne_zero)

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c') (η : Coefficient (k + 1) n (equatorBand k))
  (F : StableFraming (manifoldModel (k + 1 + n)) (η.bundle.pullback c.data.2.map) s)
  (F' : StableFraming (manifoldModel (k + 1 + n)) (η.reflect.bundle.pullback c'.data.2.map) s)

def stdEval (t : TangentBundle (collarModel (k + 1) n) (BandDomain k n))
    (b : Fin η.bundle.amb → ℝ) (u : Fin s → ℝ) :
    (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) :=
  (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
    𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord t.proj t.2),
    η.triv (uMap k n (D.fV (D.γ t.proj))) b, u)

theorem continuous_stdEval : Continuous fun z :
    TangentBundle (collarModel (k + 1) n) (BandDomain k n) × (Fin η.bundle.amb → ℝ) ×
      (Fin s → ℝ) => D.stdEval η z.1 z.2.1 z.2.2 := by
  have hcc : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) ∞
      (collarCoord (j := k + 1) (n := n) (O := equatorBand k)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) =>
      ℝ).toContinuousLinearMap.contMDiff.comp contMDiff_bandPt).prodMk_space contMDiff_bandTorus
  have h₁ : Continuous fun t : TangentBundle (collarModel (k + 1) n) (BandDomain k n) =>
      (show (Fin (k + 1) → ℝ) × (Fin n → ℝ) from mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord t.proj t.2) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))).continuous.comp
        (hcc.continuous_tangentMap (by simp)))
  have hπ : Continuous fun z : TangentBundle (collarModel (k + 1) n) (BandDomain k n) ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => z.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have ht : Continuous fun z : TangentBundle (collarModel (k + 1) n) (BandDomain k n) ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) =>
        η.triv (uMap k n (D.fV (D.γ z.1.proj))) :=
    η.triv.continuous.comp ((uMap k n).continuous.comp
      (D.continuous_fV.comp (D.continuous_γ.comp hπ)))
  exact ((appendStab (k + 1) n).continuous.comp (h₁.comp continuous_fst)).prodMk
    ((ht.clm_apply (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))

theorem glueMap_γ_of_ne (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1)) {a : BandDomain k n}
    (ha : dep a ≤ 1 / 2) (hs : sig a ≠ 0) (v : TangentSpace (collarModel (k + 1) n) a)
    (b : Fin η.bundle.amb → ℝ) (u : Fin s → ℝ) :
    D.glueMap η F F' (D.γ a) (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      D.γ a v, b, u) = D.stdEval η ⟨a, v⟩ b u := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ : MDifferentiableAt (collarModel (k + 1) n) (collarModel (k + 1) n) phiBand a :=
    (contMDiffAt_phiBand hs).mdifferentiableAt hn
  set dφ := mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) phiBand a v with hdφ
  have hdep : dep (phiBand a) ≤ 1 / 2 := by
    rw [dep_phiBand]
    exact foldDep_band_le a
  have htriv : uMap k n (D.fV (D.γ a)) = collarPoint (phiBand a).1 := by
    rw [D.fV_γ, uMap_collarPoint]
  have hshift : D.shift η (collarPoint (phiBand a).1) = 1 :=
    D.shift_of_fixed η (D.uMap_foldT_collarPoint a)
  have hcc := mfderiv_collarCoord_apply hφ (fun _ => rfl) v
  rw [← hdφ] at hcc
  have hsplit := mfderiv_collarCoord_split a v
  have hfr : frameE (bandPt (phiBand a)) = fderiv ℝ halfAmb (bandPt (phiBand a)) := by
    rw [frameE, blendTime_bandPt_phiBand ha]
    module
  have hsc : Continuous (sig (k := k) (n := n)) := continuous_sig
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · have hU : D.C (phiBand a) ∈ D.U0 := by
      rintro ⟨q, hq⟩
      have e : D.γ a = D.inl (D.C (phiBand a)) := D.γ_of_nonpos hlt.le
      rw [← hq] at e
      exact hlt.not_ge (D.γ_eq_inr.1 (e.trans (D.inl_u q))).1
    have he : D.γ =ᶠ[𝓝 a] D.inl ∘ D.C ∘ phiBand := by
      filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds hlt] with z hz
      exact D.γ_of_nonpos (le_of_lt hz)
    have hC : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.C
        (phiBand a) := (D.isLocalDiffeomorph_C (phiBand a)).mdifferentiableAt hn
    have hi := (D.isLocalDiffeomorphAt_inl hU).mdifferentiableAt hn
    set d := (D.isLocalDiffeomorphAt_inl hU).mfderivToContinuousLinearEquiv hn with hd
    have hinv : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
        (D.C (phiBand a))).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
    set z : Fin (k + 1 + n) → ℝ := mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      D.C (phiBand a) dφ with hz
    have hdγ : (show Fin (k + 1 + n) → ℝ from mfderiv (collarModel (k + 1) n)
        (manifoldModel (k + 1 + n)) D.γ a v) = d z := by
      have h₁ := (hi.hasMFDerivAt.comp a (hC.hasMFDerivAt.comp a hφ.hasMFDerivAt))
      have h₂ := (h₁.congr_of_eventuallyEq he).mfderiv
      exact DFunLike.congr_fun h₂ v
    have hT : (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
          (D.C (phiBand a))).inverse) (mfderiv (collarModel (k + 1) n)
            (manifoldModel (k + 1 + n)) D.γ a v) = z := by
      change (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
        (D.C (phiBand a))).inverse _ = z
      rw [hinv]
      exact (congrArg d.symm hdγ).trans (d.symm_apply_apply z)
    have hF := hstd (phiBand a) hdep (by
      rw [one_mul, fst_last]
      exact sin_sig_phiBand_le) dφ b u
    change F.toFun (D.C (phiBand a)) (z, b, u) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord (phiBand a) dφ),
        η.triv (c.data.2.map (D.C (phiBand a))) b, u) at hF
    rw [D.map_C] at hF
    have hg : (fun z => halfAmb (bandPt (phiBand z))) =ᶠ[𝓝 a] fun z => id (bandPt z) := by
      filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds hlt] with z hz
      rw [halfAmb_bandPt_phiBand, abs_of_neg hz, neg_neg]
      exact (bandPt_eq z).symm
    have hA := mfderiv_bandPt_phiBand hs (hasFDerivAt_id (bandPt a)) hg v
    have e : D.γ a = D.inl (D.C (phiBand a)) := D.γ_of_nonpos hlt.le
    have hm : D.glueMap η F F' (D.γ a) = D.glueLeft η F (D.C (phiBand a))
        (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
            (D.C (phiBand a))).inverse) := by
      rw [e]
      exact D.glueMap_inl η F F' hU
    rw [hm, glueLeft]
    erw [conjFraming_apply, hT, D.map_C, hshift]
    change (frameA (collarPoint (phiBand a).1) (show (Fin (k + 1 + n) → ℝ) ×
      (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from F.toFun (D.C (phiBand a)) (z, b, u)).1,
      (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (D.C (phiBand a)) (z, b, u)).2) = _
    rw [hF, stdEval, htriv]
    refine Prod.ext ?_ rfl
    change frameA (collarPoint (phiBand a).1) (appendStab (k + 1) n _) = appendStab (k + 1) n _
    refine (congrArg (fun w => frameA (collarPoint (phiBand a).1) (appendStab (k + 1) n w))
      hcc).trans ?_
    refine Eq.trans ?_ (congrArg (appendStab (k + 1) n) hsplit.symm)
    rw [frameA_appendStab]
    refine congrArg (fun w => appendStab (k + 1) n (WithLp.ofLp w, _)) ?_
    change frameE (bandPt (phiBand a)) _ = _
    rw [hfr, WithLp.toLp_ofLp]
    exact hA
  · have hU : D.C' (phiBand a) ∈ D.U1 := by
      rintro ⟨q, hq⟩
      have e : D.γ a = D.inr (D.C' (phiBand a)) := D.γ_of_nonneg hgt.le
      rw [← hq] at e
      exact hgt.not_ge (D.γ_eq_inl.1 (e.trans (D.inl_u q).symm)).1
    have he : D.γ =ᶠ[𝓝 a] D.inr ∘ D.C' ∘ phiBand := by
      filter_upwards [(isOpen_lt continuous_const hsc).mem_nhds hgt] with z hz
      exact D.γ_of_nonneg (le_of_lt hz)
    have hC : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.C'
        (phiBand a) := (D.isLocalDiffeomorph_C' (phiBand a)).mdifferentiableAt hn
    have hi := (D.isLocalDiffeomorphAt_inr hU).mdifferentiableAt hn
    set d := (D.isLocalDiffeomorphAt_inr hU).mfderivToContinuousLinearEquiv hn with hd
    have hinv : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
        (D.C' (phiBand a))).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
    set z : Fin (k + 1 + n) → ℝ := mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      D.C' (phiBand a) dφ with hz
    have hdγ : (show Fin (k + 1 + n) → ℝ from mfderiv (collarModel (k + 1) n)
        (manifoldModel (k + 1 + n)) D.γ a v) = d z := by
      have h₁ := (hi.hasMFDerivAt.comp a (hC.hasMFDerivAt.comp a hφ.hasMFDerivAt))
      have h₂ := (h₁.congr_of_eventuallyEq he).mfderiv
      exact DFunLike.congr_fun h₂ v
    have hT : (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
          (D.C' (phiBand a))).inverse) (mfderiv (collarModel (k + 1) n)
            (manifoldModel (k + 1 + n)) D.γ a v) = z := by
      change (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
        (D.C' (phiBand a))).inverse _ = z
      rw [hinv]
      exact (congrArg d.symm hdγ).trans (d.symm_apply_apply z)
    have hflip : MDifferentiableAt (collarModel (k + 1) n) (collarModel (k + 1) n)
        collarFlip (phiBand a) :=
      (isLocalDiffeomorph_collarFlip (phiBand a)).mdifferentiableAt hn
    set w₁ := mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) collarFlip (phiBand a) dφ
      with hw₁
    have hC₂ : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
        c'.data.2.collar.toFun (collarFlip (phiBand a)) :=
      (c'.data.2.collar.isLocalDiffeomorph (collarFlip (phiBand a))).mdifferentiableAt hn
    have hzz : z = (show Fin (k + 1 + n) → ℝ from mfderiv (collarModel (k + 1) n)
        (manifoldModel (k + 1 + n)) c'.data.2.collar.toFun (collarFlip (phiBand a)) w₁) := by
      have h := mfderiv_comp (phiBand a) hC₂ hflip
      exact DFunLike.congr_fun h dφ
    have hF := hstd' (collarFlip (phiBand a)) hdep (by
      change -1 * lastReflection k ((phiBand a).1.1 : EuclideanSpace ℝ (Fin (k + 1)))
        (Fin.last k) ≤ _
      rw [Novikov.WallSurgery.Odd.lastReflection_apply, ite_eq_left rfl, neg_one_mul, neg_neg,
        fst_last]
      exact sin_sig_phiBand_le) w₁ b u
    have hmap : targetReflection k n (c'.data.2.map (c'.data.2.collar.toFun
        (collarFlip (phiBand a)))) = collarPoint (phiBand a).1 := D.map_C'_reflect (phiBand a)
    change F'.toFun (D.C' (phiBand a)) (_, b, u) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord (collarFlip (phiBand a)) w₁),
        η.triv (targetReflection k n (c'.data.2.map (c'.data.2.collar.toFun
          (collarFlip (phiBand a))))) b, u) at hF
    have hF' : (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
        F'.toFun (D.C' (phiBand a)) (z, b, u)) =
        (appendStab (k + 1) n (flipCoord k n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord (phiBand a) dφ)),
          η.triv (collarPoint (phiBand a).1) b, u) := by
      refine (congrArg (fun t : Fin (k + 1 + n) → ℝ => (show (Fin (k + 1 + n) → ℝ) ×
        (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from F'.toFun (D.C' (phiBand a)) (t, b, u)))
          hzz).trans (hF.trans (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · exact congrArg (appendStab (k + 1) n) (mfderiv_collarCoord_collarFlip (phiBand a) dφ)
      · exact congrArg (fun y => η.triv y b) hmap
    have hg : (fun z => halfAmb (bandPt (phiBand z))) =ᶠ[𝓝 a]
        fun z => lastReflection k (bandPt z) := by
      filter_upwards [(isOpen_lt continuous_const hsc).mem_nhds hgt] with z hz
      rw [halfAmb_bandPt_phiBand, abs_of_pos hz, bandPt_eq, GlueData.lastReflection_merPt]
    have hA := mfderiv_bandPt_phiBand hs
      (lastReflection k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt hg v
    have e : D.γ a = D.inr (D.C' (phiBand a)) := D.γ_of_nonneg hgt.le
    have hm : D.glueMap η F F' (D.γ a) = D.glueRight η F' (D.C' (phiBand a))
        (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
            (D.C' (phiBand a))).inverse) := by
      rw [e]
      exact D.glueMap_inr η F F' hU
    have hmap' : targetReflection k n (c'.data.2.map (D.C' (phiBand a))) =
        collarPoint (phiBand a).1 := D.map_C'_reflect (phiBand a)
    rw [hm, glueRight]
    erw [conjFraming_apply, hT, hmap', hshift]
    change (frameB (collarPoint (phiBand a).1) (show (Fin (k + 1 + n) → ℝ) ×
      (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from F'.toFun (D.C' (phiBand a)) (z, b, u)).1,
      (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
        F'.toFun (D.C' (phiBand a)) (z, b, u)).2) = _
    rw [hF', stdEval, htriv]
    refine Prod.ext ?_ rfl
    change flipAmbient k n (frameA (collarPoint (phiBand a).1) (flipAmbient k n
      (appendStab (k + 1) n (flipCoord k n _)))) = appendStab (k + 1) n _
    have hfl : ∀ q, flipAmbient k n (appendStab (k + 1) n (flipCoord k n q)) =
        appendStab (k + 1) n q := flipAmbient_flipAmbient_appendStab
    refine (congrArg (fun w => flipAmbient k n (frameA (collarPoint (phiBand a).1) w))
      (hfl _)).trans ?_
    refine (congrArg (fun w => flipAmbient k n (frameA (collarPoint (phiBand a).1)
      (appendStab (k + 1) n w))) hcc).trans ?_
    refine Eq.trans ?_ (congrArg (appendStab (k + 1) n) hsplit.symm)
    rw [frameA_appendStab, flipAmbient_appendStab]
    refine congrArg (fun w => appendStab (k + 1) n (WithLp.ofLp w, _)) ?_
    rw [WithLp.toLp_ofLp]
    change lastReflection k (frameE (bandPt (phiBand a)) _) = _
    rw [hfr, WithLp.toLp_ofLp]
    exact (congrArg (lastReflection k) hA).trans
      (Novikov.WallSurgery.Odd.lastReflection_lastReflection k _)

theorem glueMap_γ (h : D.Aligned η F F') (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1)) {a : BandDomain k n}
    (ha : dep a ≤ 1 / 2) (v : TangentSpace (collarModel (k + 1) n) a)
    (b : Fin η.bundle.amb → ℝ) (u : Fin s → ℝ) :
    D.glueMap η F F' (D.γ a) (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      D.γ a v, b, u) = D.stdEval η ⟨a, v⟩ b u := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases hs : sig a = 0
  swap
  · exact D.glueMap_γ_of_ne η F F' hstd hstd' ha hs v b u
  rcases (dep_nonneg a).eq_or_lt with hd | hd
  · have hC : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.C a :=
      (D.isLocalDiffeomorph_C a).mdifferentiableAt hn
    have h₂ := D.isLocalDiffeomorphAt_e2 (w := D.C a) (mem_range_self _)
    set d := h₂.mfderivToContinuousLinearEquiv hn with hd'
    have hinv : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.e2
        (D.C a)).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
    set z : Fin (k + 1 + n) → ℝ := mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      D.C a v with hz
    have hdγ : (show Fin (k + 1 + n) → ℝ from mfderiv (collarModel (k + 1) n)
        (manifoldModel (k + 1 + n)) D.γ a v) = d z := by
      have e : D.γ = D.e2 ∘ D.C := funext fun x => (D.e2_C x).symm
      have h := mfderiv_comp a (h₂.mdifferentiableAt hn) hC
      rw [← e] at h
      exact DFunLike.congr_fun h v
    have hT : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.e2
        (D.C a)).inverse (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ a v) =
        z := by
      rw [hinv]
      exact (congrArg d.symm hdγ).trans (d.symm_apply_apply z)
    have hF := hstd a ha (by
      rw [one_mul, fst_last, hs, mul_zero, zero_div, Real.sin_zero]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
      v b u
    change F.toFun (D.C a) (z, b, u) = (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
      𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v),
      η.triv (c.data.2.map (D.C a)) b, u) at hF
    rw [D.glueMap_corner η F F' hs hd.symm, glueCorner]
    erw [conjFraming_apply]
    change ((show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
      F.toFun (D.C a) ((mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.e2
        (D.C a)).inverse (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ a v),
          b, u)).1, (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
      F.toFun (D.C a) ((mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.e2
        (D.C a)).inverse (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ a v),
          b, u)).2) = _
    rw [hT, hF, stdEval, D.uMap_fV_γ_corner hs hd.symm]
  have hsc : Continuous (sig (k := k) (n := n)) := continuous_sig
  set P : Set (BandDomain k n) := {z | sig z < 0 ∧ dep z ≤ 1 / 2} with hP
  have hmem : a ∈ closure P := by
    have hlt : ∀ t : Ioo (0 : ℝ) (1 / 2), |-(t : ℝ)| < 1 / 2 := fun t => by
      rw [abs_neg, abs_of_pos t.2.1]
      exact t.2.2
    set g : Icc (0 : ℝ) (1 / 4) → BandDomain k n := fun t =>
      bandPoint (dirn a) a.1.2.1 (-(t : ℝ)) (dep a)
        (by rw [abs_neg, abs_of_nonneg t.2.1]; exact lt_of_le_of_lt t.2.2 (by norm_num))
        (dep_nonneg a) (dep_lt a) with hg
    have hgc : Continuous g := continuous_bandPoint continuous_const continuous_const
      continuous_subtype_val.neg continuous_const
    set t₀ : Icc (0 : ℝ) (1 / 4) := ⟨0, le_rfl, by norm_num⟩ with ht₀
    have h0 : g t₀ = a := by
      conv_rhs => rw [← bandPoint_eta a]
      refine Subtype.ext (Prod.ext ?_ rfl)
      change faceSphere (dirn a) (-(0 : ℝ)) = faceSphere (dirn a) (sig a)
      rw [neg_zero, hs]
    have ht : t₀ ∈ closure {t : Icc (0 : ℝ) (1 / 4) | 0 < (t : ℝ)} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      have h₁ : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
      refine ⟨⟨min (ε / 2) (1 / 4), h₁.le, min_le_right _ _⟩, h₁, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, ht₀, zero_sub, abs_neg, abs_of_pos h₁]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    rw [← h0]
    refine map_mem_closure hgc ht fun t ht => ⟨?_, ?_⟩
    · rw [hg]
      dsimp only
      rw [sig_bandPoint]
      exact neg_neg_iff_pos.2 ht
    · exact ha
  set t : TangentBundle (collarModel (k + 1) n) (BandDomain k n) := ⟨a, v⟩ with ht
  set S : Set (TangentBundle (collarModel (k + 1) n) (BandDomain k n)) := TotalSpace.proj ⁻¹' P
    with hS
  have htS : t ∈ closure S :=
    (FiberBundle.isOpenMap_proj (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ) ×
      EuclideanSpace ℝ (Fin 1)) (TangentSpace (collarModel (k + 1) n) :
        BandDomain k n → Type _)).preimage_closure_subset_closure_preimage hmem
  have hac : D.γ a ∉ D.corners := by
    rintro ⟨z, ⟨-, hz⟩, e⟩
    have h₁ := (c.data.2.collar.eq_iff _ _).1 (D.C_eq_of_γ_eq e)
    have h₂ : dep z = dep a := congrArg Subtype.val h₁.2.2
    exact hd.ne (hz.symm.trans h₂)
  set G : TangentBundle (collarModel (k + 1) n) (BandDomain k n) →
      (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) := fun z =>
    D.glueEval η F F' (tangentMap (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ z, b, u)
    with hG
  have hGc : ContinuousAt G t := by
    have h₁ : Continuous fun z => (tangentMap (collarModel (k + 1) n)
        (manifoldModel (k + 1 + n)) D.γ z, b, u) :=
      (D.isLocalDiffeomorph_γ.contMDiff.continuous_tangentMap (by simp)).prodMk continuous_const
    exact ContinuousAt.comp (g := D.glueEval η F F')
      (D.continuousAt_glueEval η F F' h _ hac) h₁.continuousAt
  have hHc : ContinuousAt (fun z => D.stdEval η z b u) t :=
    ((D.continuous_stdEval η).comp (continuous_id.prodMk
      (continuous_const (y := (b, u))))).continuousAt
  have heq : G =ᶠ[𝓝[S] t] fun z => D.stdEval η z b u :=
    eventually_mem_nhdsWithin.mono fun z hz =>
      D.glueMap_γ_of_ne η F F' hstd hstd' hz.2 (ne_of_lt hz.1) z.2 b u
  have : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htS
  exact tendsto_nhds_unique_of_eventuallyEq (hGc.mono_left nhdsWithin_le_nhds)
    (hHc.mono_left nhdsWithin_le_nhds) heq

theorem continuous_glueEval (h : D.Aligned η F F')
    (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1)) :
    Continuous (D.glueEval η F F') := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases hp₀ : p₀.1.proj ∈ D.corners
  swap
  · exact D.continuousAt_glueEval η F F' h p₀ hp₀
  obtain ⟨a, ⟨-, hd⟩, e⟩ := hp₀
  obtain ⟨Ψ, U, hU, hm, hΨa, hΨ, hch⟩ :=
    exists_localInverse_mfderiv (D.isLocalDiffeomorph_γ a)
  set O := U ∩ Ψ ⁻¹' {z | dep z < 1 / 2} with hOdef
  have hO : IsOpen O := hΨ.continuousOn.isOpen_inter_preimage hU
    (isOpen_lt continuous_dep continuous_const)
  have hπ : Continuous fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => p.1.proj :=
    (FiberBundle.continuous_proj _ _).comp continuous_fst
  have hmem : p₀.1.proj ∈ O := e ▸ ⟨hm, by
    rw [mem_preimage, hΨa, mem_ofPred_eq, hd]
    norm_num⟩
  set S : Set (TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
    (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) := (fun p => p.1.proj) ⁻¹' O with hSdef
  have hW : ContinuousOn (fun p : TangentBundle (manifoldModel (k + 1 + n)) D.Space ×
      (Fin η.bundle.amb → ℝ) × (Fin s → ℝ) => tangentMap (manifoldModel (k + 1 + n))
        (collarModel (k + 1) n) Ψ p.1) S := by
    have h := ((hΨ.mono inter_subset_left).continuousOn_tangentMapWithin (by simp)
      hO.uniqueMDiffOn).congr fun z hz => (show tangentMap (manifoldModel (k + 1 + n))
          (collarModel (k + 1) n) Ψ z = tangentMapWithin (manifoldModel (k + 1 + n))
            (collarModel (k + 1) n) Ψ O z by
          rw [tangentMapWithin, mfderivWithin_of_isOpen hO hz]
          rfl)
    exact h.comp continuous_fst.continuousOn fun p hp => hp
  have hc := (D.continuous_stdEval η (s := s)).comp_continuousOn
    (hW.prodMk (continuous_snd (X := TangentBundle (manifoldModel (k + 1 + n)) D.Space)
      (Y := (Fin η.bundle.amb → ℝ) × (Fin s → ℝ))).continuousOn)
  refine (hc.congr fun p hp => ?_).continuousAt ((hO.preimage hπ).mem_nhds hmem)
  obtain ⟨h₁, h₂, -⟩ := hch _ hp.1
  have hg := D.glueMap_γ η F F' h hstd hstd' (a := Ψ p.1.proj) (le_of_lt hp.2)
    (mfderiv (manifoldModel (k + 1 + n)) (collarModel (k + 1) n) Ψ p.1.proj p.1.2) p.2.1 p.2.2
  have h₃ : (show Fin (k + 1 + n) → ℝ from mfderiv (collarModel (k + 1) n)
      (manifoldModel (k + 1 + n)) D.γ (Ψ p.1.proj)
        (mfderiv (manifoldModel (k + 1 + n)) (collarModel (k + 1) n) Ψ p.1.proj p.1.2)) =
      p.1.2 := h₂ p.1.2
  have h₄ : D.glueMap η F F' (D.γ (Ψ p.1.proj)) = D.glueMap η F F' p.1.proj := by
    rw [h₁]
  rw [h₄] at hg
  refine Eq.trans ?_ hg
  exact congrArg (fun z => D.glueMap η F F' p.1.proj (z, p.2)) h₃.symm

def glueFraming (h : D.Aligned η F F') (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1)) :
    StableFraming (manifoldModel (k + 1 + n))
      ((glueCoefficient η).bundle.pullback ⟨D.fV, D.continuous_fV⟩) s where
  toFun x := D.glueMap η F F' x
  continuous := D.continuous_glueEval η F F' h hstd hstd'
  apply_proj x v w u := D.glueMap_proj η F F' x v w u
  bijOn x := D.bijOn_glueMap η F F' x

theorem glueFraming_collar (h : D.Aligned η F F')
    (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1)) :
    ∀ a : BandDomain k n, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v w u,
      (D.glueFraming η F F' h hstd hstd').toFun (D.γ a)
          (mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) D.γ a v, w, u) =
        (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v),
          (glueCoefficient η).triv (D.fV (D.γ a)) w, u) :=
  fun _ ha v w u => D.glueMap_γ η F F' h hstd hstd' ha v w u

def glued (h : D.Aligned η F F') (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1)) : Cobordism y y'' :=
  D.cobordism (glueCoefficient η) s (D.glueFraming η F F' h hstd hstd')
    (D.glueFraming_collar η F F' h hstd hstd')

def leftSide (h : D.Aligned η F F') (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1))
    (hiso : FramingIso c.data.2.framing F) : c.PastedSide (D.glued η F F' h hstd hstd') where
  incl := ⟨D.inl, D.continuous_inl⟩
  isLocalDiffeomorphAt_incl _ hw := D.isLocalDiffeomorphAt_inl (D.notMem_U0_of_interior hw)
  fold := D.foldT
  homotopic_fold := D.homotopic_foldT
  map_incl _ := rfl
  torus_fold _ := rfl
  coefficient := η
  stab := s
  framing := F
  framingIso := hiso
  stab_eq := rfl
  amb_eq := rfl
  rank_eq := rfl
  frame p := liftDisc n (frameH (p.1 : ℝ) (discPart (c.data.2.map p.2)))
  continuousOn_frame := by
    have h₁ : Continuous fun p : unitInterval × c.data.2.manifold =>
        ((p.1 : ℝ), discPart (c.data.2.map p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_discPart.comp (c.data.2.map.continuous.comp continuous_snd))
    exact continuous_liftDisc.comp_continuousOn (continuousOn_frameH.comp h₁.continuousOn
      fun p hp => ⟨norm_discPart_le _, D.noncorner_left (D.notMem_U0_of_interior hp)⟩)
  frame_zero w _ := by
    change liftDisc n (frameH 0 (discPart (c.data.2.map w))) = _
    rw [frameH_zero, liftDisc_id]
  det_frame t w hw := by
    change (liftDisc n (frameH (t : ℝ) (discPart (c.data.2.map w)))).det ≠ 0
    rw [det_liftDisc]
    exact det_frameH_ne_zero t.2 (norm_discPart_le _)
      (D.noncorner_left (D.notMem_U0_of_interior hw))
  shift := D.shift η
  bijOn_shift z := D.bijOn_shift η z
  proj_shift z v := D.proj_shift η z v
  framing_incl w hw v b u := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hU := D.notMem_U0_of_interior hw
    set d := (D.isLocalDiffeomorphAt_inl hU).mfderivToContinuousLinearEquiv hn with hd
    have hinv : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
        w).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
    have hT : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
        w).inverse (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl w v) =
        v := by
      rw [hinv]
      exact d.symm_apply_apply v
    have e₁ : frameH (1 : ℝ) (discPart (c.data.2.map w)) =
        frameE (discPart (c.data.2.map w)) := frameH_one _
    change D.glueMap η F F' (D.inl w) (mfderiv (manifoldModel (k + 1 + n))
      (manifoldModel (k + 1 + n)) D.inl w v, b, u) = _
    rw [D.glueMap_inl η F F' hU, glueLeft]
    erw [conjFraming_apply]
    change (frameA (c.data.2.map w) (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) ×
        (Fin s → ℝ) from F.toFun w ((mfderiv (manifoldModel (k + 1 + n))
          (manifoldModel (k + 1 + n)) D.inl w).inverse (mfderiv (manifoldModel (k + 1 + n))
            (manifoldModel (k + 1 + n)) D.inl w v), D.shift η (c.data.2.map w) b, u)).1,
      (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
        F.toFun w ((mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl
          w).inverse (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl w v),
            D.shift η (c.data.2.map w) b, u)).2) = _
    rw [hT]
    change _ = (liftDisc n (frameH (1 : ℝ) (discPart (c.data.2.map w))) _, _)
    rw [e₁]
    rfl

def rightSide (h : D.Aligned η F F') (hstd : StructureStandard c.data.2.collar η F 1)
    (hstd' : StructureStandard c'.data.2.collar η.reflect F' (-1))
    (hiso : FramingIso c'.data.2.framing F') : c'.PastedSide (D.glued η F F' h hstd hstd') where
  incl := ⟨D.inr, D.continuous_inr⟩
  isLocalDiffeomorphAt_incl _ hw := D.isLocalDiffeomorphAt_inr (D.notMem_U1_of_interior hw)
  fold := D.foldT'
  homotopic_fold := D.homotopic_foldT'
  map_incl _ := rfl
  torus_fold _ := rfl
  coefficient := η.reflect
  stab := s
  framing := F'
  framingIso := hiso
  stab_eq := rfl
  amb_eq := rfl
  rank_eq := rfl
  frame p := (flipAmbient k n).toContinuousLinearMap.comp
    ((liftDisc n (frameH (p.1 : ℝ)
      (discPart (targetReflection k n (c'.data.2.map p.2))))).comp
        (flipAmbient k n).toContinuousLinearMap)
  continuousOn_frame := by
    have h₁ : Continuous fun p : unitInterval × c'.data.2.manifold =>
        ((p.1 : ℝ), discPart (targetReflection k n (c'.data.2.map p.2))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk (continuous_discPart.comp
        ((targetReflection k n).continuous.comp (c'.data.2.map.continuous.comp continuous_snd)))
    exact continuousOn_const.clm_comp ((continuous_liftDisc.comp_continuousOn
      (continuousOn_frameH.comp h₁.continuousOn fun p hp =>
        ⟨norm_discPart_le _, D.noncorner_right (D.notMem_U1_of_interior hp)⟩)).clm_comp
          continuousOn_const)
  frame_zero w _ := by
    change (flipAmbient k n).toContinuousLinearMap.comp
      ((liftDisc n (frameH 0 (discPart (targetReflection k n (c'.data.2.map w))))).comp
        (flipAmbient k n).toContinuousLinearMap) = _
    rw [frameH_zero, liftDisc_id, ContinuousLinearMap.id_comp]
    refine ContinuousLinearMap.ext fun X => ?_
    obtain ⟨⟨x, t⟩, rfl⟩ := (appendStab (k + 1) n).surjective X
    change flipAmbient k n (flipAmbient k n (appendStab (k + 1) n (x, t))) =
      appendStab (k + 1) n (x, t)
    rw [flipAmbient_appendStab, flipAmbient_appendStab, WithLp.toLp_ofLp,
      Novikov.WallSurgery.Odd.lastReflection_lastReflection, WithLp.ofLp_toLp]
  det_frame t w hw := by
    refine det_frameB_conj ?_
    rw [det_liftDisc]
    exact det_frameH_ne_zero t.2 (norm_discPart_le _)
      (D.noncorner_right (D.notMem_U1_of_interior hw))
  shift := (D.shift η).comp (targetReflection k n)
  bijOn_shift z := by
    have e : (glueCoefficient η).bundle.proj (D.foldT' z) =
        η.bundle.proj (uMap k n (D.foldT (targetReflection k n z))) :=
      congrArg η.bundle.proj (uMap_targetReflection _)
    change BijOn (D.shift η (targetReflection k n z))
      {v | (glueCoefficient η).bundle.proj (D.foldT' z) v = v}
      {v | η.bundle.proj (targetReflection k n z) v = v}
    rw [e]
    exact D.bijOn_shift η _
  proj_shift z v := by
    have e : (glueCoefficient η).bundle.proj (D.foldT' z) =
        η.bundle.proj (uMap k n (D.foldT (targetReflection k n z))) :=
      congrArg η.bundle.proj (uMap_targetReflection _)
    change η.bundle.proj (targetReflection k n z) (D.shift η (targetReflection k n z) v) =
      D.shift η (targetReflection k n z) ((glueCoefficient η).bundle.proj (D.foldT' z) v)
    rw [e]
    exact D.proj_shift η _ v
  framing_incl w hw v b u := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hU := D.notMem_U1_of_interior hw
    set d := (D.isLocalDiffeomorphAt_inr hU).mfderivToContinuousLinearEquiv hn with hd
    have hinv : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
        w).inverse = d.symm := ContinuousLinearMap.inverse_equiv d
    have hT : (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
        w).inverse (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr w v) =
        v := by
      rw [hinv]
      exact d.symm_apply_apply v
    set z := targetReflection k n (c'.data.2.map w) with hz
    have e₁ : frameH (1 : ℝ) (discPart z) = frameE (discPart z) := frameH_one _
    change D.glueMap η F F' (D.inr w) (mfderiv (manifoldModel (k + 1 + n))
      (manifoldModel (k + 1 + n)) D.inr w v, b, u) = _
    rw [D.glueMap_inr η F F' hU, glueRight]
    erw [conjFraming_apply]
    change (frameB z (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) ×
        (Fin s → ℝ) from F'.toFun w ((mfderiv (manifoldModel (k + 1 + n))
          (manifoldModel (k + 1 + n)) D.inr w).inverse (mfderiv (manifoldModel (k + 1 + n))
            (manifoldModel (k + 1 + n)) D.inr w v), D.shift η z b, u)).1,
      (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
        F'.toFun w ((mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr
          w).inverse (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr w v),
            D.shift η z b, u)).2) = _
    rw [hT]
    change _ = (flipAmbient k n (liftDisc n (frameH (1 : ℝ) (discPart z)) (flipAmbient k n _)), _)
    rw [e₁]
    rfl

end GlueData

end Novikov.WallSurgery.Tori
