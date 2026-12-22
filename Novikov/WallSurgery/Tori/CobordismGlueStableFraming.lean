module

public import Novikov.WallSurgery.Tori.CobordismGlueFrameSeam

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab
  contMDiff_coe_handleSphere)
open _root_.Novikov.WallSurgery.Odd (lastReflection)
open _root_.Novikov.WallSurgery.Realization (mem_boundary_iff_of_isLocalDiffeomorphAt)

variable {k n s : ℕ}

def bandPt (a : BandDomain k n) : EuclideanSpace ℝ (Fin (k + 1)) := discPart (collarPoint a.1)

def bandTorus (a : BandDomain k n) : Fin n → ℝ := a.1.2.1

theorem contMDiff_bandPt : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
    ∞ (bandPt (k := k) (n := n)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hu : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞
      (fun a : BandDomain k n => (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) :=
    (contMDiff_coe_handleSphere (k + 1)).comp (contMDiff_fst.comp contMDiff_subtype_val)
  have hs : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ) ∞
      (fun a : BandDomain k n => 1 - dep a / 2) :=
    ((contDiff_const.sub (contDiff_id.div_const 2)).contMDiff).comp contMDiff_dep
  exact hs.smul hu

theorem contMDiff_bandTorus : ContMDiff (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) ∞
    (bandTorus (k := k) (n := n)) :=
  contMDiff_fst.comp (contMDiff_snd.comp contMDiff_subtype_val)

theorem coe_fst_eq (a : BandDomain k n) :
    (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) = merPt (dirn a) (sig a) 0 := by
  have h := congrArg (fun b : BandDomain k n => (b.1.1 : EuclideanSpace ℝ (Fin (k + 1))))
    (bandPoint_eta a)
  exact h.symm.trans (coe_faceSphere _ _)

theorem fst_last (a : BandDomain k n) :
    (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = Real.sin (Real.pi * sig a / 4) := by
  rw [coe_fst_eq, merPt_last, zero_div, sub_zero, one_mul]

theorem bandPt_eq (a : BandDomain k n) : bandPt a = merPt (dirn a) (sig a) (dep a) :=
  collarPoint_fst a

theorem sin_sig_phiBand_le {a : BandDomain k n} :
    Real.sin (Real.pi * sig (phiBand a) / 4) ≤ Real.sin (Real.pi / 16) := by
  have hβ : 0 ≤ dep a / 4 := div_nonneg (dep_nonneg a) zero_le_four
  have h₁ : sig (phiBand a) ≤ 1 / 4 := by
    rw [sig_phiBand, foldSig]
    refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) ?_
    have h₂ : dep a / 4 ≤ Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have h₃ : (dep a / 4) * (dep a / 4) ≤
        (1 / 4) * Real.sqrt (sig a ^ 2 + (dep a / 4) ^ 2) :=
      mul_le_mul (by linarith [dep_lt a]) h₂ hβ (by norm_num)
    nlinarith [sq_nonneg (sig a)]
  have h₄ := (abs_lt.1 (abs_sig (phiBand a))).1
  have hp := Real.pi_pos
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)

theorem halfAmb_bandPt_phiBand (a : BandDomain k n) :
    halfAmb (bandPt (phiBand a)) = merPt (dirn a) (-|sig a|) (dep a) := by
  have h₁ := (abs_sig (phiBand a)).trans (by norm_num : (1 : ℝ) / 2 < 2)
  have h₂ : dep (phiBand a) < 2 := (dep_lt _).trans one_lt_two
  have hd : dirn (phiBand a) = dirn a := dirn_bandPoint ..
  obtain ⟨hr, hi⟩ := rootPt_phiBand a
  rw [halfAmb, bandPt_eq, hd, merDir_merPt (norm_dirn a) h₁ h₂,
    merSig_merPt (norm_dirn a) h₁ h₂, merDep_merPt (norm_dirn a) _ h₂.le]
  change merPt (dirn a : EuclideanSpace ℝ (Fin k)) (-(rootPt (phiBand a)).im)
    (4 * (rootPt (phiBand a)).re) = _
  rw [hr, hi, mul_div_cancel₀ _ four_ne_zero]

theorem blendTime_bandPt_phiBand {a : BandDomain k n} (ha : dep a ≤ 1 / 2) :
    blendTime (bandPt (phiBand a)) = 0 := by
  have h₁ := (abs_sig (phiBand a)).trans (by norm_num : (1 : ℝ) / 2 < 2)
  have h₂ : dep (phiBand a) < 2 := (dep_lt _).trans one_lt_two
  obtain ⟨hr, hi⟩ := rootPt_phiBand a
  have hx : ¬‖discX (bandPt (phiBand a))‖ ≤ 1 / 4 := by
    rw [bandPt_eq, norm_discX_merPt (norm_dirn _) h₁ h₂, not_le]
    have h₃ : dep (phiBand a) ≤ 1 / 2 := by
      rw [dep_phiBand]
      exact foldDep_band_le a
    have h₄ := abs_sig (phiBand a)
    have hp := Real.pi_pos
    have h₅ : 1 / 2 ≤ Real.cos (Real.pi * sig (phiBand a) / 4) := by
      have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi * sig (phiBand a) / 4)
      have h' : |Real.pi * sig (phiBand a) / 4| ≤ 1 / 2 := by
        rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have := mul_le_mul Real.pi_le_four h₄.le (abs_nonneg _) zero_le_four
        linarith
      have h'' : (Real.pi * sig (phiBand a) / 4) ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h' 2
      linarith
    have h₆ := mul_le_mul (show 3 / 4 ≤ 1 - dep (phiBand a) / 2 by linarith) h₅ (by norm_num)
      (by linarith)
    linarith
  have hms : merSig (bandPt (phiBand a)) = sig (phiBand a) := by
    rw [bandPt_eq, merSig_merPt (norm_dirn _) h₁ h₂]
  have hmd : merDep (bandPt (phiBand a)) = dep (phiBand a) := by
    rw [bandPt_eq, merDep_merPt (norm_dirn _) _ h₂.le]
  rw [blendTime, ite_eq_right hx, hms, hmd]
  change max (ramp (((rootPt (phiBand a)).re - 1 / 8) * 20))
    (ramp (((rootPt (phiBand a)).im - 1 / 2) * 20)) = 0
  rw [hr, hi, ramp_of_nonpos (by linarith),
    ramp_of_nonpos (by linarith [abs_sig a]), max_self]

theorem mem_halfDom_phiBand {a : BandDomain k n} (ha : sig a ≠ 0) :
    bandPt (phiBand a) ∈ halfDom k := by
  have h₁ := (abs_sig (phiBand a)).trans (by norm_num : (1 : ℝ) / 2 < 2)
  have h₂ : dep (phiBand a) < 2 := (dep_lt _).trans one_lt_two
  refine ⟨?_, ?_⟩
  · rw [bandPt_eq]
    exact norm_discX_merPt_pos (norm_dirn _) h₁ h₂
  rw [bandPt_eq, merSig_merPt (norm_dirn _) h₁ h₂, merDep_merPt (norm_dirn _) _ h₂.le]
  rcases (dep_nonneg a).eq_or_lt with h | h
  · refine Or.inr ?_
    rw [sig_phiBand, ← h, zero_div, foldSig, zero_pow two_ne_zero, zero_sub, add_zero]
    exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 ha))
      (Real.sqrt_ne_zero'.2 (sq_pos_of_ne_zero ha))
  · refine Or.inl ?_
    rw [dep_phiBand, foldDep]
    exact div_pos (mul_pos (mul_pos two_pos (abs_pos.2 ha)) (div_pos h four_pos))
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)))

theorem mfderiv_collarCoord_split (b : BandDomain k n)
    (w : TangentSpace (collarModel (k + 1) n) b) :
    (show (Fin (k + 1) → ℝ) × (Fin n → ℝ) from mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b w) =
      (WithLp.ofLp (show EuclideanSpace ℝ (Fin (k + 1)) from mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) bandPt b w),
        show Fin n → ℝ from mfderiv (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) bandTorus b w) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] (Fin (k + 1) → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).toContinuousLinearMap
  have hX := (contMDiff_bandPt (k := k) (n := n)).mdifferentiable hn b
  have hcc : MDifferentiableAt (collarModel (k + 1) n)
      𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b := by
    have h : (collarCoord (j := k + 1) (n := n) (O := equatorBand k)) =
        fun b => (L (bandPt b), bandTorus b) := rfl
    rw [h]
    exact ((L.contMDiff.comp contMDiff_bandPt).prodMk_space contMDiff_bandTorus).mdifferentiable
      hn b
  refine Prod.ext ?_ ?_
  · have h₁ := ((ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin n → ℝ)).hasMFDerivAt
      (x := collarCoord b)).comp b hcc.hasMFDerivAt
    have h₂ := (L.hasMFDerivAt (x := bandPt b)).comp b hX.hasMFDerivAt
    have h₃ := h₁.mfderiv.symm.trans h₂.mfderiv
    exact DFunLike.congr_fun h₃ w
  · have h₁ := ((ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) (Fin n → ℝ)).hasMFDerivAt
      (x := collarCoord b)).comp b hcc.hasMFDerivAt
    have h₂ := ((contMDiff_bandTorus (k := k) (n := n)).mdifferentiable hn b).hasMFDerivAt
    have h₃ := h₁.mfderiv.symm.trans h₂.mfderiv
    exact DFunLike.congr_fun h₃ w

theorem mfderiv_collarCoord_apply {g : BandDomain k n → BandDomain k n} {a : BandDomain k n}
    (hg : MDifferentiableAt (collarModel (k + 1) n) (collarModel (k + 1) n) g a)
    (ht : ∀ b, bandTorus (g b) = bandTorus b)
    (v : TangentSpace (collarModel (k + 1) n) a) :
    (show (Fin (k + 1) → ℝ) × (Fin n → ℝ) from mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord (g a)
          (mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) g a v)) =
      (WithLp.ofLp (show EuclideanSpace ℝ (Fin (k + 1)) from mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (bandPt ∘ g) a v),
        show Fin n → ℝ from mfderiv (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) bandTorus a v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (mfderiv_collarCoord_split (g a) _).trans (Prod.ext ?_ ?_)
  · have h := mfderiv_comp a ((contMDiff_bandPt (k := k) (n := n)).mdifferentiable hn (g a)) hg
    exact congrArg WithLp.ofLp (DFunLike.congr_fun h v).symm
  · have h := mfderiv_comp a ((contMDiff_bandTorus (k := k) (n := n)).mdifferentiable hn (g a)) hg
    have e : bandTorus (k := k) (n := n) ∘ g = bandTorus := funext ht
    rw [e] at h
    exact (DFunLike.congr_fun h v).symm

theorem mfderiv_bandPt_phiBand {a : BandDomain k n} (ha : sig a ≠ 0)
    {G : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
    {g : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hg : HasFDerivAt g G (bandPt a))
    (h : (fun b => halfAmb (bandPt (phiBand b))) =ᶠ[𝓝 a] fun b => g (bandPt b))
    (v : TangentSpace (collarModel (k + 1) n) a) :
    fderiv ℝ halfAmb (bandPt (phiBand a)) (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          (bandPt ∘ phiBand) a v) =
      G (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) bandPt a v) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hX : MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (bandPt ∘ phiBand) a := (contMDiff_bandPt.mdifferentiable hn (phiBand a)).comp a
    ((contMDiffAt_phiBand ha).mdifferentiableAt hn)
  have hA : HasFDerivAt halfAmb (fderiv ℝ halfAmb (bandPt (phiBand a))) (bandPt (phiBand a)) :=
    ((contDiffAt_halfAmb (mem_halfDom_phiBand ha)).differentiableAt hn).hasFDerivAt
  have h₁ := hA.hasMFDerivAt.comp a hX.hasMFDerivAt
  have h₂ := hg.hasMFDerivAt.comp a (contMDiff_bandPt.mdifferentiable hn a).hasMFDerivAt
  have h₃ := (h₁.congr_of_eventuallyEq h.symm).mfderiv.symm.trans h₂.mfderiv
  exact DFunLike.congr_fun h₃ v

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c') (η : Coefficient (k + 1) n (equatorBand k))
  (F : StableFraming (manifoldModel (k + 1 + n)) (η.bundle.pullback c.data.2.map) s)
  (F' : StableFraming (manifoldModel (k + 1 + n)) (η.reflect.bundle.pullback c'.data.2.map) s)

def glueLeft (w : c.data.2.manifold)
    (T : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)) :
    ((Fin (k + 1 + n) → ℝ) × (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) :=
  conjFraming (frameA (c.data.2.map w)) T (D.shift η (c.data.2.map w)) (F.toFun w)

def glueRight (w : c'.data.2.manifold)
    (T : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)) :
    ((Fin (k + 1 + n) → ℝ) × (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) :=
  conjFraming (frameB (targetReflection k n (c'.data.2.map w))) T
    (D.shift η (targetReflection k n (c'.data.2.map w))) (F'.toFun w)

def glueCorner (w : c.data.2.manifold) :
    ((Fin (k + 1 + n) → ℝ) × (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) :=
  conjFraming (ContinuousLinearMap.id ℝ _)
    (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.e2 w).inverse)
    (ContinuousLinearMap.id ℝ _) (F.toFun w)

def corners : Set D.Space := D.γ '' {a | sig a = 0 ∧ dep a = 0}

def glueMap (x : D.Space) :
    ((Fin (k + 1 + n) → ℝ) × (Fin η.bundle.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) :=
  open scoped Classical in
  if h : x ∈ D.corners then D.glueCorner η F (D.C h.choose)
  else if h : x ∈ (fun q => D.inl (D.u q)) '' D.inner then
    D.glueLeft η F (D.u h.choose) (D.seamT D.κ (-2) (1 / 2) (D.chartMid h.choose))
  else if h : x ∈ range D.inl then
    D.glueLeft η F h.choose (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl h.choose).inverse)
  else if h : x ∈ range D.inr then
    D.glueRight η F' h.choose (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
      (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr h.choose).inverse)
  else 0

theorem mem_boundary_collar {a b : StructureRep k n} (c₀ : Cobordism a b) {d : BandDomain k n}
    (hd : dep d = 0) :
    c₀.data.2.collar.toFun d ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold := by
  have key : d ∈ (collarModel (k + 1) n).boundary (BandDomain k n) := by
    refine (mem_boundary_iff_of_isLocalDiffeomorphAt
      (isLocalDiffeomorphAt_opensVal (I := collarModel (k + 1) n) _ d)).1 ?_
    have h0 : d.1.2.2 = 0 := Subtype.ext hd
    have h1 : (0 : unitInterval) ∈ (𝓡∂ 1).boundary unitInterval := by
      rw [boundary_Icc]
      exact Or.inl rfl
    change d.1 ∈ ((𝓡 k).prod ((𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))).boundary
      (HandleSphere (k + 1) × (Fin n → ℝ) × unitInterval)
    rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod]
    exact Or.inl ⟨mem_univ _, Or.inl ⟨mem_univ _, h0 ▸ h1⟩⟩
  have h := (c₀.data.2.collar.isLocalDiffeomorph d).isInteriorPoint_iff (n := ∞) (by simp)
  refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun c => ?_
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 key (h.2 c)

theorem C_mem_range_u {a : BandDomain k n} (hs : sig a = 0) (hd : dep a = 0) :
    D.C a ∈ range D.u := by
  refine D.mem_range_u_of_last (mem_boundary_collar c hd) (le_of_eq ?_)
  change 0 = discPart (c.data.2.map (D.C a)) (Fin.last k)
  rw [D.map_C]
  change 0 = bandPt a (Fin.last k)
  rw [bandPt_eq, merPt_last, hs, mul_zero, zero_div, Real.sin_zero, mul_zero]

theorem C'_mem_range_l {a : BandDomain k n} (hs : sig a = 0) (hd : dep a = 0) :
    D.C' a ∈ range D.l := by
  refine D.mem_range_l_of_last (mem_boundary_collar c'.reverse hd) (le_of_eq ?_)
  have h := congrArg (fun z => discPart z (Fin.last k)) (D.map_C'_reflect a)
  change lastReflection k (discPart (c'.data.2.map (D.C' a))) (Fin.last k) =
    bandPt a (Fin.last k) at h
  rw [Novikov.WallSurgery.Odd.lastReflection_apply, ite_eq_left rfl, bandPt_eq, merPt_last, hs,
    mul_zero, zero_div, Real.sin_zero, mul_zero] at h
  exact neg_eq_zero.1 h

theorem noncorner_left {w : c.data.2.manifold} (hw : w ∈ D.U0) :
    ¬IsDiscCorner (discPart (c.data.2.map w)) :=
  not_isDiscCorner_map c fun _ hs hd h => hw (h ▸ D.C_mem_range_u hs hd)

theorem noncorner_right {w : c'.data.2.manifold} (hw : w ∈ D.U1) :
    ¬IsDiscCorner (discPart (targetReflection k n (c'.data.2.map w))) :=
  not_isDiscCorner_map c'.reverse fun _ hs hd h => hw (h ▸ D.C'_mem_range_l hs hd)

theorem norm_map_u (q : y'.manifold) : ‖discPart (c.data.2.map (D.u q))‖ = 1 :=
  c.data.2.norm_map _ (D.u_mem_upperFace q).1

theorem last_map_u_pos {q : y'.manifold} (hq : q ∈ D.inner) :
    0 < discPart (c.data.2.map (D.u q)) (Fin.last k) := by
  have h : discPart (c.data.2.map (D.u q)) =
      hemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) := (D.map_u q).1
  change ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖ < 1 at hq
  rw [h]
  simp only [hemisphere, PiLp.toLp_apply, Fin.snoc_last]
  have h0 := norm_nonneg ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
  have hp := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

theorem noncorner_u {q : y'.manifold} (hq : q ∈ D.inner) :
    ¬IsDiscCorner (discPart (c.data.2.map (D.u q))) :=
  fun h => (D.last_map_u_pos hq).ne' h.2

theorem glueMap_corner {a : BandDomain k n} (hs : sig a = 0) (hd : dep a = 0) :
    D.glueMap η F F' (D.γ a) = D.glueCorner η F (D.C a) := by
  have h : D.γ a ∈ D.corners := ⟨a, ⟨hs, hd⟩, rfl⟩
  rw [glueMap, dite_eq_left h]
  exact congrArg (D.glueCorner η F) (D.C_eq_of_γ_eq h.choose_spec.2)

theorem inl_notMem_corners {w : c.data.2.manifold}
    (h : ∀ a, sig a = 0 → dep a = 0 → D.C a ≠ w) : D.inl w ∉ D.corners := by
  rintro ⟨a, ⟨hs, hd⟩, e⟩
  rw [D.γ_of_dep_eq_zero hd hs.le] at e
  exact h a hs hd (D.inl_injective e)

theorem glueMap_seam {q : y'.manifold} (hq : q ∈ D.inner) :
    D.glueMap η F F' (D.inl (D.u q)) =
      D.glueLeft η F (D.u q) (D.seamT D.κ (-2) (1 / 2) (D.chartMid q)) := by
  have h₁ : D.inl (D.u q) ∉ D.corners := D.inl_notMem_corners fun a hs hd e => by
    refine (D.last_map_u_pos hq).ne' ?_
    rw [← e, D.map_C]
    change bandPt a (Fin.last k) = 0
    rw [bandPt_eq, merPt_last, hs, mul_zero, zero_div, Real.sin_zero, mul_zero]
  have h₂ : D.inl (D.u q) ∈ (fun q => D.inl (D.u q)) '' D.inner := ⟨q, hq, rfl⟩
  rw [glueMap, dite_eq_right h₁, dite_eq_left h₂]
  have e : h₂.choose = q := D.u_injective (D.inl_injective h₂.choose_spec.2)
  rw [e]

theorem glueMap_inl {w : c.data.2.manifold} (hw : w ∈ D.U0) :
    D.glueMap η F F' (D.inl w) =
      D.glueLeft η F w (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inl w).inverse) := by
  have h₁ : D.inl w ∉ D.corners :=
    D.inl_notMem_corners fun a hs hd e => hw (e ▸ D.C_mem_range_u hs hd)
  have h₂ : D.inl w ∉ (fun q => D.inl (D.u q)) '' D.inner := by
    rintro ⟨q, -, e⟩
    exact hw ⟨q, D.inl_injective e⟩
  have h₃ : D.inl w ∈ range D.inl := mem_range_self _
  rw [glueMap, dite_eq_right h₁, dite_eq_right h₂, dite_eq_left h₃]
  have e : h₃.choose = w := D.inl_injective h₃.choose_spec
  rw [e]

theorem glueMap_inr {w : c'.data.2.manifold} (hw : w ∈ D.U1) :
    D.glueMap η F F' (D.inr w) =
      D.glueRight η F' w (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) D.inr w).inverse) := by
  have h₀ : D.inr w ∉ range D.inl := by
    rintro ⟨z, e⟩
    obtain ⟨q, -, h⟩ := D.inl_eq_inr.1 e
    exact hw ⟨q, h.symm⟩
  have h₁ : D.inr w ∉ D.corners := by
    rintro ⟨a, ⟨hs, hd⟩, e⟩
    rw [D.γ_of_dep_eq_zero hd hs.le] at e
    exact h₀ ⟨_, e⟩
  have h₂ : D.inr w ∉ (fun q => D.inl (D.u q)) '' D.inner := by
    rintro ⟨q, -, e⟩
    exact h₀ ⟨_, e⟩
  have h₃ : D.inr w ∈ range D.inr := mem_range_self _
  rw [glueMap, dite_eq_right h₁, dite_eq_right h₂, dite_eq_right h₀, dite_eq_left h₃]
  have e : h₃.choose = w := D.inr_injective h₃.choose_spec
  rw [e]

theorem notMem_corners_cases {x : D.Space} (hx : x ∉ D.corners) :
    (∃ w ∈ D.U0, D.inl w = x) ∨ (∃ w ∈ D.U1, D.inr w = x) ∨
      ∃ q ∈ D.inner, D.inl (D.u q) = x := by
  have seam : ∀ q, D.inl (D.u q) = x → q ∈ D.inner := fun q e => by
    by_contra hq
    obtain ⟨b, hd, hs, hb⟩ := D.u_of_notMem_inner hq
    refine hx ⟨b, ⟨hs, hd⟩, ?_⟩
    rw [D.γ_of_dep_eq_zero hd hs.le, hb, e]
  rcases D.inl_or_inr x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ D.U0
    · exact Or.inl ⟨w, hw, rfl⟩
    obtain ⟨q, rfl⟩ := D.exists_of_notMem_U0 hw
    exact Or.inr (Or.inr ⟨q, seam q rfl, rfl⟩)
  by_cases hw : w ∈ D.U1
  · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
  obtain ⟨q, hq⟩ := not_not.1 hw
  have e : D.inl (D.u q) = D.inr w := by
    rw [D.inl_u, hq]
  exact Or.inr (Or.inr ⟨q, seam q e, e⟩)

theorem glueMap_chartMap {p : y'.manifold × unitInterval} (hp : p ∈ D.P4) :
    D.glueMap η F F' (D.chartMap p) =
      if (p.2 : ℝ) ≤ 1 / 4 then
        D.glueLeft η F (stripMap D.κ (sweep (-2) (1 / 2) p)) (D.seamT D.κ (-2) (1 / 2) p)
      else D.glueRight η F' (stripMap D.κ' (sweep 2 (-(1 / 2)) p))
        (D.seamT D.κ' 2 (-(1 / 2)) p) := by
  have hc : Continuous fun z : y'.manifold × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have h0 := p.2.2.1
  rcases lt_trichotomy (p.2 : ℝ) (1 / 4) with h | h | h
  · rw [ite_eq_left h.le, D.chartMap_left hp h.le]
    set w := stripMap D.κ (sweep (-2) (1 / 2) p) with hw
    have hs : (sweep (-2) (1 / 2) p).2 ∈ Ioo (0 : ℝ) 1 := by
      change 1 / 2 + -2 * (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1
      exact ⟨by linarith, by linarith [hp.2.1]⟩
    have hU : w ∈ D.U0 := by
      rintro ⟨q, hq⟩
      have h1 : (p.1, projIcc (0 : ℝ) 1 zero_le_one (sweep (-2) (1 / 2) p).2) = (q, 0) := by
        refine D.hκ.injOn ?_ (show ((0 : unitInterval) : ℝ) < 1 from one_pos)
          (hq.symm.trans (D.hκ.zero q).symm)
        change ((projIcc (0 : ℝ) 1 zero_le_one (sweep (-2) (1 / 2) p).2 : unitInterval) : ℝ) < 1
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
        exact hs.2
      have h2 := congrArg (fun z : y'.manifold × unitInterval => (z.2 : ℝ)) h1
      change ((projIcc (0 : ℝ) 1 zero_le_one (sweep (-2) (1 / 2) p).2 : unitInterval) : ℝ) = 0
        at h2
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)] at h2
      exact hs.1.ne' h2
    rw [D.glueMap_inl η F F' hU]
    refine congrArg (D.glueLeft η F w) (D.mfderiv_comp_seamT D.isLocalDiffeomorphAt_κ hp hs
      (D.isLocalDiffeomorphAt_inl hU) ?_)
    have ho : IsOpen (D.P4 ∩ {z | (z.2 : ℝ) < 1 / 4}) :=
      D.isOpen_P4.inter (isOpen_lt hc continuous_const)
    filter_upwards [ho.mem_nhds ⟨hp, h⟩] with z hz
    exact D.chartMap_left hz.1 (le_of_lt hz.2)
  · have e : p = D.chartMid p.1 := Prod.ext rfl (Subtype.ext h)
    rw [ite_eq_left h.le]
    conv_lhs => rw [e, D.chartMap_mid hp.1, D.glueMap_seam η F F' hp.1]
    conv_rhs => rw [e, sweep_left_mid, stripMap_left_zero]
  · rw [ite_eq_right h.not_ge, D.chartMap_right hp h.le]
    set w := stripMap D.κ' (sweep 2 (-(1 / 2)) p) with hw
    have hs : (sweep 2 (-(1 / 2)) p).2 ∈ Ioo (0 : ℝ) 1 := by
      change -(1 / 2) + 2 * (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1
      exact ⟨by linarith, by linarith [hp.2.2]⟩
    have hU : w ∈ D.U1 := by
      rintro ⟨q, hq⟩
      have h1 : (p.1, projIcc (0 : ℝ) 1 zero_le_one (sweep 2 (-(1 / 2)) p).2) = (q, 0) := by
        refine D.hκ'.injOn ?_ (show ((0 : unitInterval) : ℝ) < 1 from one_pos)
          (hq.symm.trans (D.hκ'.zero q).symm)
        change ((projIcc (0 : ℝ) 1 zero_le_one (sweep 2 (-(1 / 2)) p).2 : unitInterval) : ℝ) < 1
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
        exact hs.2
      have h2 := congrArg (fun z : y'.manifold × unitInterval => (z.2 : ℝ)) h1
      change ((projIcc (0 : ℝ) 1 zero_le_one (sweep 2 (-(1 / 2)) p).2 : unitInterval) : ℝ) = 0
        at h2
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)] at h2
      exact hs.1.ne' h2
    rw [D.glueMap_inr η F F' hU]
    refine congrArg (D.glueRight η F' w) (D.mfderiv_comp_seamT D.isLocalDiffeomorphAt_κ' hp hs
      (D.isLocalDiffeomorphAt_inr hU) ?_)
    have ho : IsOpen (D.P4 ∩ {z | 1 / 4 < (z.2 : ℝ)}) :=
      D.isOpen_P4.inter (isOpen_lt continuous_const hc)
    filter_upwards [ho.mem_nhds ⟨hp, h⟩] with z hz
    exact D.chartMap_right hz.1 (le_of_lt hz.2)

def Aligned : Prop :=
  ∀ (q : y'.manifold) (a : TangentSpace (manifoldModel (k + n)) q) (r : ℝ) w u,
    let du : Fin (k + 1 + n) → ℝ :=
      mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => D.κ (p, 0)) q a
    let dl : Fin (k + 1 + n) → ℝ :=
      mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => D.κ' (p, 0)) q a
    let ν : Fin (k + 1 + n) → ℝ := D.m.faceNormal D.κ q
    let ν' : Fin (k + 1 + n) → ℝ := D.m'.reverse.faceNormal D.κ' q
    let z := F.toFun (D.κ (q, 0)) (du - r • ν, w, u)
    F'.toFun (D.κ' (q, 0)) (dl + r • ν', w, u) =
      (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) z.1, z.2.1, z.2.2)

theorem glue_mid (h : D.Aligned η F F') {q : y'.manifold} (hq : q ∈ D.inner) :
    D.glueLeft η F (D.u q) (D.seamT D.κ (-2) (1 / 2) (D.chartMid q)) =
      D.glueRight η F' (D.l q) (D.seamT D.κ' 2 (-(1 / 2)) (D.chartMid q)) := by
  refine ContinuousLinearMap.ext fun ⟨v, b, u⟩ => ?_
  set a := (D.chartDeriv (D.chartMid q) v).1 with ha
  set σ := intervalDeriv (D.chartMid q).2 (D.chartDeriv (D.chartMid q) v).2 with hσ
  set z := c.data.2.map (D.u q) with hz
  have hrefl : targetReflection k n (c'.data.2.map (D.l q)) = z := D.reflect_map_l q
  have h₁ := D.seamT_mid D.isLocalDiffeomorphAt_κ hq (D.sweep_left_mid q) v
  have h₂ := D.seamT_mid D.isLocalDiffeomorphAt_κ' hq (D.sweep_right_mid q) v
  rw [← ha, ← hσ] at h₁ h₂
  have h₃ := h q a (2 * σ) (D.shift η z b) u
  dsimp only at h₃
  have e₁ : D.seamT D.κ (-2) (1 / 2) (D.chartMid q) v =
      (show Fin (k + 1 + n) → ℝ from mfderiv (manifoldModel (k + n))
        (manifoldModel (k + 1 + n)) (fun p => D.κ (p, 0)) q a) -
      (2 * σ) • (show Fin (k + 1 + n) → ℝ from D.m.faceNormal D.κ q) := by
    refine h₁.trans ?_
    rw [neg_mul, neg_smul, ← sub_eq_add_neg]
    rfl
  have e₂ : D.seamT D.κ' 2 (-(1 / 2)) (D.chartMid q) v =
      (show Fin (k + 1 + n) → ℝ from mfderiv (manifoldModel (k + n))
        (manifoldModel (k + 1 + n)) (fun p => D.κ' (p, 0)) q a) +
      (2 * σ) • (show Fin (k + 1 + n) → ℝ from D.m'.reverse.faceNormal D.κ' q) := h₂
  rw [← e₁, ← e₂, D.hκ.zero q, D.hκ'.zero q] at h₃
  change (frameA (c.data.2.map (D.u q)) _, _) =
    (frameB (targetReflection k n (c'.data.2.map (D.l q))) _, _)
  rw [hrefl, ← hz]
  change _ = (frameB z (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
    F'.toFun (D.l q) (D.seamT D.κ' 2 (-(1 / 2)) (D.chartMid q) v, D.shift η z b, u)).1,
    (show (Fin (k + 1 + n) → ℝ) × (Fin η.bundle.rank → ℝ) × (Fin s → ℝ) from
    F'.toFun (D.l q) (D.seamT D.κ' 2 (-(1 / 2)) (D.chartMid q) v, D.shift η z b, u)).2)
  erw [h₃]
  rw [frameB_faceReflection (z := z) (v := ((y'.map q).1 : EuclideanSpace ℝ (Fin k)))
    (D.map_u q).1 (D.norm_map_u q) (D.last_map_u_pos hq)]
  rfl

end GlueData

end Novikov.WallSurgery.Tori
