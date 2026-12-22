module

public import Novikov.WallSurgery.Tori.AlignStd

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff InnerProductSpace

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (StableFraming appendStab)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem exists_faceSeam {c : Cobordism y y'} {c' : Cobordism y' y''} {m : c.Marking}
    {m' : c'.Marking} {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ')
    {a : collarDomain k n ⊤} (ha : (a.1.2.2 : ℝ) < 1 / 4) :
    ∃ (b : collarDomain (k + 1) n (equatorBand k))
      (Δ : FaceModel k n →L[ℝ] TangentSpace (collarModel (k + 1) n) b)
      (X : (Fin (k + n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (S : (Fin (k + n) → ℝ) →L[ℝ] (Fin n → ℝ)) (g : ℝ →L[ℝ] ℝ),
      (b.1.2.2 : ℝ) = 0 ∧ κ (y'.collar.toFun a, 0) = c.data.2.collar.toFun b ∧
      κ' (y'.collar.toFun a, 0) = c'.data.2.collar.toFun (collarFlip b) ∧
      (∀ x, ⟪hemisphere ((y'.map (y'.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k)), X x⟫_ℝ = 0) ∧
      (∀ t, faceDeriv κ (y'.collar.toFun a) t =
        mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) c.data.2.collar.toFun b
          (Δ t)) ∧
      (∀ t, faceDeriv (c := c'.reverse) κ' (y'.collar.toFun a) t =
        mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
          (c'.data.2.collar.toFun ∘ collarFlip) b (Δ t)) ∧
      ∀ t : FaceModel k n,
        mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b (Δ t) =
          (WithLp.ofLp (X t.1 - (g t.2 / 2) •
            hemisphere ((y'.map (y'.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))), S t.1) := by
  have h012 : ((0 : unitInterval) : ℝ) < 1 / 2 := by simp
  obtain ⟨B, hB⟩ := exists_faceLift (k := k) a ha
  set b := B (a, 0) with hb
  have hb1 : b.1 = faceAnglePoint a 0 := (hB (a, 0) ha h012).1
  have hBd : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B (a, 0) :=
    (hB (a, 0) ha h012).2.mdifferentiableAt (by simp)
  set q := y'.collar.toFun a with hq
  have hp : hemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) =
      (faceSphere a.1.1 (a.1.2.2 : ℝ) : EuclideanSpace ℝ (Fin (k + 1))) := by
    rw [hq, y'.collar.map_toFun]
    exact hemisphere_collarPoint
  have hev : ∀ᶠ p in 𝓝 ((a, 0) : collarDomain k n ⊤ × unitInterval),
      (p.1.1.2.2 : ℝ) < 1 / 4 ∧ (p.2 : ℝ) < 1 / 2 := by
    refine (IsOpen.and (isOpen_lt ?_ continuous_const) (isOpen_lt ?_ continuous_const)).mem_nhds
      ⟨ha, h012⟩
    · exact continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst)))
    · exact continuous_subtype_val.comp continuous_snd
  set C' := c'.data.2.collar.toFun ∘ collarFlip with hC'
  have hcomm : (fun p : collarDomain k n ⊤ × unitInterval => κ (y'.collar.toFun p.1, p.2)) =ᶠ[𝓝
      (a, 0)] c.data.2.collar.toFun ∘ B := by
    filter_upwards [hev] with p hp
    exact hκ.collar p.1 p.2 (B p) hp.1.le hp.2.le (hB p hp.1 hp.2).1
  have hcomm' : (fun p : collarDomain k n ⊤ × unitInterval => κ' (y'.collar.toFun p.1, p.2)) =ᶠ[𝓝
      (a, 0)] C' ∘ B := by
    filter_upwards [hev] with p hp
    exact hκ'.collar p.1 p.2 (B p) hp.1.le hp.2.le (hB p hp.1 hp.2).1
  have hcol : MDifferentiableAt (collarModel k n) (manifoldModel (k + n)) y'.collar.toFun a :=
    (y'.collar.isLocalDiffeomorph a).contMDiffAt.mdifferentiableAt (by simp)
  have hid : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) 0 :=
    mdifferentiableAt_id
  have hPm : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1))
      ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (Prod.map y'.collar.toFun (id : unitInterval → unitInterval)) (a, (0 : unitInterval)) :=
    MDifferentiableAt.prodMap hcol hid
  have hsm : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M]
      [IsManifold (manifoldModel (k + 1 + n)) ∞ M] (κ₀ : y'.manifold × unitInterval → M)
      (C₀ : collarDomain (k + 1) n (equatorBand k) → M),
      MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ₀
        (q, 0) →
      MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) C₀ b →
      ((fun p : collarDomain k n ⊤ × unitInterval => κ₀ (y'.collar.toFun p.1, p.2)) =ᶠ[𝓝 (a, 0)]
        C₀ ∘ B) →
      ∀ z : TangentSpace ((collarModel k n).prod (𝓡∂ 1)) (a, (0 : unitInterval)),
        mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ₀ (q, 0)
          (mfderiv ((collarModel k n).prod (𝓡∂ 1)) ((manifoldModel (k + n)).prod (𝓡∂ 1))
            (Prod.map y'.collar.toFun (id : unitInterval → unitInterval)) (a, 0) z) =
        mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) C₀ b
          (mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B (a, 0) z) := by
    intro M _ _ _ κ₀ C₀ hκ₀ hC₀ he z
    have h₁ := mfderiv_comp_apply ((a, (0 : unitInterval)))
      (show MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ₀
        (Prod.map y'.collar.toFun id (a, (0 : unitInterval))) from hκ₀) hPm z
    have h₂ := mfderiv_comp_apply ((a, (0 : unitInterval))) hC₀ hBd z
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    exact DFunLike.congr_fun he.mfderiv_eq z
  obtain ⟨⟨U, hU, hqU, hs⟩, -⟩ := hκ.exists_smooth q
  have hκd : MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ
      (q, 0) := (hs.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  obtain ⟨⟨U', hU', hqU', hs'⟩, -⟩ := hκ'.exists_smooth q
  have hκd' : MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ'
      (q, 0) := (hs'.contMDiffAt (hU'.mem_nhds hqU')).mdifferentiableAt (by simp)
  have hC : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      c.data.2.collar.toFun b :=
    (c.data.2.collar.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp)
  have hC'd : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) C' b :=
    MDifferentiableAt.comp b
      ((c'.data.2.collar.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_collarFlip b).contMDiffAt.mdifferentiableAt (by simp))
  set E₁ := (y'.collar.isLocalDiffeomorph a).mfderivToContinuousLinearEquiv (n := ∞) (by simp)
    with hE₁
  obtain ⟨Li, hLi⟩ : ∃ Li : (Fin (k + n) → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)),
      ∀ w, mfderiv (collarModel k n) (manifoldModel (k + n)) y'.collar.toFun a (Li w) = w :=
    ⟨E₁.symm.toContinuousLinearMap, fun w => E₁.apply_symm_apply w⟩
  set e₁ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) with he₁
  obtain ⟨dB, hdB⟩ : ∃ dB : ((EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
      × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin (k + 1 - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)),
      dB = mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B (a, 0) := ⟨_, rfl⟩
  set Z : FaceModel k n →L[ℝ] ((EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) ×
      EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) := Li.prodMap e₁ with hZ
  have hPZ : ∀ t : FaceModel k n, mfderiv ((collarModel k n).prod (𝓡∂ 1))
      ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (Prod.map y'.collar.toFun (id : unitInterval → unitInterval)) (a, 0) (Z t) =
        (t.1, t.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    intro t
    rw [mfderiv_prodMap hcol hid]
    refine Prod.ext (hLi t.1) ?_
    change mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) 0 (e₁ t.2) = _
    rw [mfderiv_id]
    rfl
  set Δ : FaceModel k n →L[ℝ] TangentSpace (collarModel (k + 1) n) b := dB.comp Z with hΔ
  have hface : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (k + 1 + n)) M]
      [IsManifold (manifoldModel (k + 1 + n)) ∞ M] (κ₀ : y'.manifold × unitInterval → M)
      (C₀ : collarDomain (k + 1) n (equatorBand k) → M),
      MDifferentiableAt ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ₀
        (q, 0) →
      MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) C₀ b →
      ((fun p : collarDomain k n ⊤ × unitInterval => κ₀ (y'.collar.toFun p.1, p.2)) =ᶠ[𝓝 (a, 0)]
        C₀ ∘ B) →
      ∀ t : FaceModel k n,
        mfderiv ((manifoldModel (k + n)).prod (𝓡∂ 1)) (manifoldModel (k + 1 + n)) κ₀ (q, 0)
          (t.1, t.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) C₀ b (Δ t) := by
    intro M _ _ _ κ₀ C₀ hκ₀ hC₀ he t
    have h := hsm κ₀ C₀ hκ₀ hC₀ he (Z t)
    rw [hPZ t] at h
    refine h.trans (congrArg _ ?_)
    rw [← hdB]
    rfl
  set A : collarDomain k n ⊤ → EuclideanSpace ℝ (Fin (k + 1)) := fun a' =>
    faceAmbient ((a'.1.1 : EuclideanSpace ℝ (Fin k)), (a'.1.2.2 : ℝ)) with hA
  have hAs : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ A :=
    contDiff_faceAmbient.contMDiff.comp
      (((contMDiff_coe_handleSphere k).comp (contMDiff_fst.comp contMDiff_subtype_val)).prodMk_space
        (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp (contMDiff_snd.comp
          contMDiff_subtype_val))))
  have hTs : ContMDiff (collarModel k n) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun a' : collarDomain k n ⊤ => a'.1.2.1) :=
    contMDiff_fst.comp (contMDiff_snd.comp contMDiff_subtype_val)
  have hAd : MDifferentiableAt (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) A a :=
    hAs.contMDiffAt.mdifferentiableAt (by simp)
  have hTd : MDifferentiableAt (collarModel k n) 𝓘(ℝ, Fin n → ℝ)
      (fun a' : collarDomain k n ⊤ => a'.1.2.1) a :=
    hTs.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨dA, hdA⟩ : ∃ dA : (EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
      →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)),
      dA = mfderiv (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) A a := ⟨_, rfl⟩
  obtain ⟨dT, hdT⟩ : ∃ dT : (EuclideanSpace ℝ (Fin (k - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
      →L[ℝ] (Fin n → ℝ), dT = mfderiv (collarModel k n) 𝓘(ℝ, Fin n → ℝ)
        (fun a' : collarDomain k n ⊤ => a'.1.2.1) a := ⟨_, rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ dc : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      dc = mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 0 := ⟨_, rfl⟩
  have hHA : hemisphere ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) = A a := by
    rw [hp]
    rfl
  refine ⟨b, Δ, dA.comp Li, dT.comp Li, dc.comp e₁, ?_, hκ.collar a 0 b ha.le (by simp) hb1,
    hκ'.collar a 0 b ha.le (by simp) hb1, fun x => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [hb1]
    rfl
  · have hone : (fun a' => ⟪A a', A a'⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext a'
      rw [real_inner_self_eq_norm_sq]
      have h : ‖A a'‖ = 1 := by
        have h₁ := (faceSphere a'.1.1 (a'.1.2.2 : ℝ)).2
        exact mem_sphere_zero_iff_norm.1 h₁
      rw [h, one_pow]
    have hsq : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (k + 1)) => ‖x‖ ^ 2) (A a) :=
      (hasStrictFDerivAt_norm_sq (A a)).hasFDerivAt.differentiableAt
    have h₁ := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))) a
      hsq.mdifferentiableAt hAd (Li x)
    have e : (fun x : EuclideanSpace ℝ (Fin (k + 1)) => ‖x‖ ^ 2) ∘ A = fun _ => (1 : ℝ) := by
      funext a'
      rw [Function.comp_apply, ← real_inner_self_eq_norm_sq]
      exact congrFun hone a'
    rw [e, mfderiv_const, mfderiv_eq_fderiv,
      (hasStrictFDerivAt_norm_sq (A a)).hasFDerivAt.fderiv] at h₁
    have h₂ : (0 : ℝ) = 2 • ⟪A a, (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) A a (Li x))⟫_ℝ := h₁
    rw [two_nsmul] at h₂
    have h₃ : (dA.comp Li) x =
        mfderiv (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) A a (Li x) := by
      change dA (Li x) = _
      rw [hdA]
      rfl
    rw [hHA]
    change ⟪A a, (dA.comp Li) x⟫_ℝ = 0
    rw [h₃]
    linarith
  · have h := hface κ c.data.2.collar.toFun hκd hC hcomm t
    exact h
  · have h := hface κ' C' hκd' hC'd hcomm' t
    exact h
  · set G : collarDomain k n ⊤ × unitInterval → (Fin (k + 1) → ℝ) × (Fin n → ℝ) := fun p =>
      (WithLp.ofLp ((1 - (p.2 : ℝ) / 2) • A p.1), p.1.1.2.1) with hG
    have hGB : (collarCoord (j := k + 1) (n := n) (O := equatorBand k) ∘ B) =ᶠ[𝓝 (a, 0)] G := by
      filter_upwards [hev] with p hp
      have h := (hB p hp.1 hp.2).1
      change (WithLp.ofLp ((1 - ((B p).1.2.2 : ℝ) / 2) •
        ((B p).1.1 : EuclideanSpace ℝ (Fin (k + 1)))), (B p).1.2.1) = G p
      rw [h]
      rfl
    have hfst : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1)) (collarModel k n)
        (Prod.fst : collarDomain k n ⊤ × unitInterval → collarDomain k n ⊤) (a, 0) :=
      mdifferentiableAt_fst
    have hsnd : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1)) (𝓡∂ 1)
        (Prod.snd : collarDomain k n ⊤ × unitInterval → unitInterval) (a, 0) :=
      mdifferentiableAt_snd
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) 0 :=
      (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt.mdifferentiableAt
        (by simp)
    have hA₁ := hAd.hasMFDerivAt.comp (a, (0 : unitInterval)) hfst.hasMFDerivAt
    have hT₁ := hTd.hasMFDerivAt.comp (a, (0 : unitInterval)) hfst.hasMFDerivAt
    have hc₁ := hval.hasMFDerivAt.comp (a, (0 : unitInterval)) hsnd.hasMFDerivAt
    have hcc : MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))
        (collarCoord (j := k + 1) (n := n) (O := equatorBand k)) b :=
      (mdifferentiable_collarCoord b).mdifferentiableAt (by simp)
    have h₁ := mfderiv_comp_apply ((a, (0 : unitInterval))) hcc hBd (Z t)
    rw [hGB.mfderiv_eq] at h₁
    have hΔt : mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel (k + 1) n) B (a, 0) (Z t) =
        Δ t := by
      rw [← hdB]
      rfl
    rw [hΔt] at h₁
    refine h₁.symm.trans ?_
    set Ψ : EuclideanSpace ℝ (Fin (k + 1)) × ℝ × (Fin n → ℝ) → (Fin (k + 1) → ℝ) × (Fin n → ℝ) :=
      fun w => (WithLp.ofLp ((1 - w.2.1 / 2) • w.1), w.2.2) with hΨ
    have hGΨ : G = Ψ ∘ fun p => (A p.1, (p.2 : ℝ), p.1.1.2.1) := rfl
    set W : (collarDomain k n ⊤ × unitInterval) → EuclideanSpace ℝ (Fin (k + 1)) × ℝ × (Fin n → ℝ) :=
      fun p => (A p.1, (p.2 : ℝ), p.1.1.2.1) with hW
    have hWd : MDifferentiableAt ((collarModel k n).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × ℝ × (Fin n → ℝ)) W (a, 0) :=
      (hA₁.mdifferentiableAt).prodMk_space
        ((hc₁.mdifferentiableAt).prodMk_space hT₁.mdifferentiableAt)
    have hz₁ : mfderiv ((collarModel k n).prod (𝓡∂ 1)) (collarModel k n)
        (Prod.fst : collarDomain k n ⊤ × unitInterval → collarDomain k n ⊤) (a, 0) (Z t) =
          Li t.1 := by
      rw [mfderiv_fst]
      rfl
    have hz₂ : mfderiv ((collarModel k n).prod (𝓡∂ 1)) (𝓡∂ 1)
        (Prod.snd : collarDomain k n ⊤ × unitInterval → unitInterval) (a, 0) (Z t) = e₁ t.2 := by
      rw [mfderiv_snd]
      rfl
    have hcomp : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (φ : EuclideanSpace ℝ (Fin (k + 1)) × ℝ × (Fin n → ℝ) →L[ℝ] F),
        mfderiv ((collarModel k n).prod (𝓡∂ 1)) 𝓘(ℝ, F) (fun p => φ (W p)) (a, 0) (Z t) =
          φ (mfderiv ((collarModel k n).prod (𝓡∂ 1))
            𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × ℝ × (Fin n → ℝ)) W (a, 0) (Z t)) := by
      intro F _ _ φ
      exact DFunLike.congr_fun (φ.hasFDerivAt.hasMFDerivAt.comp _ hWd.hasMFDerivAt).mfderiv (Z t)
    set D := mfderiv ((collarModel k n).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × ℝ × (Fin n → ℝ)) W (a, 0) (Z t) with hD
    have c₁ : D.1 = dA (Li t.1) := by
      refine (hcomp (ContinuousLinearMap.fst ℝ _ _)).symm.trans ?_
      refine (DFunLike.congr_fun hA₁.mfderiv (Z t)).trans ?_
      rw [hdA]
      exact congrArg _ hz₁
    have c₂ : D.2.1 = dc (e₁ t.2) := by
      refine (hcomp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))).symm.trans ?_
      refine (DFunLike.congr_fun hc₁.mfderiv (Z t)).trans ?_
      rw [hdc]
      exact congrArg _ hz₂
    have c₃ : D.2.2 = dT (Li t.1) := by
      refine (hcomp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))).symm.trans ?_
      refine (DFunLike.congr_fun hT₁.mfderiv (Z t)).trans ?_
      rw [hdT]
      exact congrArg _ hz₁
    set π₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin (k + 1))) (ℝ × (Fin n → ℝ))
      with hπ₁
    set π₂ := (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (ℝ × (Fin n → ℝ))) with hπ₂
    set π₃ := (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (ℝ × (Fin n → ℝ))) with hπ₃
    set L := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).toContinuousLinearMap with hL
    have hΨd : HasFDerivAt Ψ ((L.comp ((1 - π₂ (W (a, 0)) / 2) • π₁ +
        (-((2 : ℝ)⁻¹ • π₂)).smulRight (π₁ (W (a, 0))))).prod π₃) (W (a, 0)) := by
      have hs : HasFDerivAt (fun w => 1 - π₂ w / 2) (-((2 : ℝ)⁻¹ • π₂)) (W (a, 0)) := by
        have h := ((2 : ℝ)⁻¹ • π₂).hasFDerivAt (x := W (a, 0))
        have h' := h.const_sub 1
        refine h'.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        change 1 - π₂ w / 2 = 1 - (2 : ℝ)⁻¹ * π₂ w
        ring
      exact (L.hasFDerivAt.comp (W (a, 0)) (hs.smul π₁.hasFDerivAt)).prodMk π₃.hasFDerivAt
    have h₂ := DFunLike.congr_fun (hΨd.hasMFDerivAt.comp (a, (0 : unitInterval))
      hWd.hasMFDerivAt).mfderiv (Z t)
    refine h₂.trans ?_
    have h0 : π₂ (W (a, 0)) = 0 := rfl
    have hW1 : π₁ (W (a, 0)) = A a := rfl
    rw [h0, hW1, hHA]
    change (L ((1 - (0 : ℝ) / 2) • D.1 + (-((2 : ℝ)⁻¹ * D.2.1)) • A a), D.2.2) =
      (WithLp.ofLp (dA (Li t.1) - (dc (e₁ t.2) / 2) • A a), dT (Li t.1))
    rw [c₁, c₂, c₃, zero_div, sub_zero, one_smul]
    have e : (1 : ℝ) • dA (Li t.1) + -((2 : ℝ)⁻¹ * dc (e₁ t.2)) • A a =
        dA (Li t.1) - (dc (e₁ t.2) / 2) • A a := by
      rw [one_smul, neg_smul, ← sub_eq_add_neg, inv_mul_eq_div]
    rw [one_smul] at e
    exact Prod.ext (congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => WithLp.ofLp z) e) rfl

theorem face_standard_of_lt {c : Cobordism y y'} {c' : Cobordism y' y''} {m : c.Marking}
    {m' : c'.Marking} {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ')
    (q : y'.manifold) (hq : 7 / 8 < ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖)
    (t : FaceModel k n) (v : Fin c'.data.1.bundle.amb → ℝ) (w : Fin c.data.1.bundle.amb → ℝ)
    (u' : Fin c'.data.2.stab → ℝ) (u : Fin c.data.2.stab → ℝ) :
    c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u') =
      ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
        c'.data.1.triv (c'.data.2.map (κ' (q, 0))) v, u') ∧
    (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
        (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
      (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2) =
      ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
        c.data.1.triv (c.data.2.map (κ (q, 0))) w, u) := by
  obtain ⟨a, rfl⟩ := exists_collar_eq y' (lt_trans (by norm_num) hq)
  have ha : (a.1.2.2 : ℝ) < 1 / 4 := by
    rw [y'.collar.map_toFun, norm_collarPoint] at hq
    linarith
  obtain ⟨b, Δ, X, S, g, hb0, hκb, hκ'b, horth, hd, hd', hcc⟩ := exists_faceSeam hκ hκ' ha
  have hflip : ((collarFlip b).1.2.2 : ℝ) ≤ 1 / 2 := by
    change (b.1.2.2 : ℝ) ≤ 1 / 2
    rw [hb0]
    norm_num
  have hb12 : (b.1.2.2 : ℝ) ≤ 1 / 2 := by
    rw [hb0]
    norm_num
  have hC' : MDifferentiableAt (collarModel (k + 1) n) (manifoldModel (k + 1 + n))
      c'.data.2.collar.toFun (collarFlip b) :=
    (c'.data.2.collar.isLocalDiffeomorph _).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt (collarModel (k + 1) n) (collarModel (k + 1) n)
      (collarFlip (k := k) (n := n)) b :=
    (isLocalDiffeomorph_collarFlip b).contMDiffAt.mdifferentiableAt (by simp)
  have F1 : ∀ (z : FaceModel k n) (v : Fin c'.data.1.bundle.amb → ℝ)
      (u' : Fin c'.data.2.stab → ℝ),
      c'.data.2.framing.toFun (κ' (y'.collar.toFun a, 0))
        (faceDeriv (c := c'.reverse) κ' (y'.collar.toFun a) z, v, u') =
      (appendStab (k + 1) n (flipCoord k n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b (Δ z))),
        c'.data.1.triv (c'.data.2.map (κ' (y'.collar.toFun a, 0))) v, u') := by
    intro z v u'
    have hco : ∀ p : c'.data.2.manifold, p = c'.data.2.collar.toFun (collarFlip b) →
        ∀ e : Fin (k + 1 + n) → ℝ, c'.data.2.framing.toFun p (e, v, u') =
          c'.data.2.framing.toFun (c'.data.2.collar.toFun (collarFlip b)) (e, v, u') := by
      rintro p rfl e
      rfl
    have hd'' : faceDeriv (c := c'.reverse) κ' (y'.collar.toFun a) z =
        mfderiv (collarModel (k + 1) n) (manifoldModel (k + 1 + n)) c'.data.2.collar.toFun
          (collarFlip b) (mfderiv (collarModel (k + 1) n) (collarModel (k + 1) n) collarFlip b
            (Δ z)) :=
      (hd' z).trans (mfderiv_comp_apply b hC' hf (Δ z))
    refine (hco _ hκ'b _).trans ?_
    rw [hd'']
    refine (c'.data.2.framing_collar (collarFlip b) hflip _ v u').trans ?_
    rw [mfderiv_collarCoord_collarFlip, ← hκ'b]
  have F2 : ∀ (z : FaceModel k n),
      c.data.2.framing.toFun (κ (y'.collar.toFun a, 0))
        (faceDeriv κ (y'.collar.toFun a) z, w, u) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b (Δ z)),
        c.data.1.triv (c.data.2.map (κ (y'.collar.toFun a, 0))) w, u) := by
    intro z
    have hco : ∀ p : c.data.2.manifold, p = c.data.2.collar.toFun b →
        ∀ e : Fin (k + 1 + n) → ℝ, c.data.2.framing.toFun p (e, w, u) =
          c.data.2.framing.toFun (c.data.2.collar.toFun b) (e, w, u) := by
      rintro p rfl e
      rfl
    refine (hco _ hκb _).trans ?_
    rw [hd z]
    refine (c.data.2.framing_collar b hb12 _ w u).trans ?_
    rw [← hκb]
  refine ⟨?_, ?_⟩
  · exact (F1 t v u').trans (Prod.ext (congrArg Prod.fst (F1 t 0 0)).symm rfl)
  · refine (congrArg (fun z : (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) ×
        (Fin c.data.2.stab → ℝ) => (faceReflection n ((y'.map (y'.collar.toFun a)).1 :
          EuclideanSpace ℝ (Fin k)) z.1, z.2)) (F2 (t.1, -t.2))).trans
      (Eq.trans ?_ (congrArg (fun z : (Fin (k + 1 + n) → ℝ) × (Fin c'.data.1.bundle.rank → ℝ) ×
        (Fin c'.data.2.stab → ℝ) => (z.1,
          c.data.1.triv (c.data.2.map (κ (y'.collar.toFun a, 0))) w, u)) (F1 t 0 0)).symm)
    refine Prod.ext ?_ rfl
    set H := hemisphere ((y'.map (y'.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k)) with hH
    change faceReflection n ((y'.map (y'.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b (Δ (t.1, -t.2)))) =
      appendStab (k + 1) n (flipCoord k n (mfderiv (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b (Δ t)))
    have h₁ : mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b
        (Δ (t.1, -t.2)) = (WithLp.ofLp (X t.1 + (g t.2 / 2) • H), S t.1) := by
      rw [hcc]
      refine Prod.ext (congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) => WithLp.ofLp z) ?_) rfl
      change X t.1 - (g (-t.2) / 2) • H = X t.1 + (g t.2 / 2) • H
      rw [map_neg, neg_div, neg_smul, sub_neg_eq_add]
    have h₂ : mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord b
        (Δ t) = (WithLp.ofLp (X t.1 - (g t.2 / 2) • H), S t.1) := hcc t
    have h₃ : faceSum k ((y'.map (y'.collar.toFun a)).1 : EuclideanSpace ℝ (Fin k))
        (WithLp.ofLp (X t.1 + (g t.2 / 2) • H)) = WithLp.ofLp (X t.1 - (g t.2 / 2) • H) := by
      have h₄ : ∑ i, H i * (X t.1 + (g t.2 / 2) • H) i = g t.2 / 2 := by
        have h₅ : ∑ i, H i * X t.1 i = 0 := by
          have h := horth t.1
          rw [PiLp.inner_apply] at h
          simpa [mul_comm] using h
        have h₆ : ∑ i, H i * H i = 1 := sum_sq_hemisphere _
        have e : ∀ i, H i * (X t.1 + (g t.2 / 2) • H) i =
            H i * X t.1 i + (g t.2 / 2) * (H i * H i) := fun i => by
          change H i * (X t.1 i + (g t.2 / 2) * H i) = _
          ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h₅, h₆, zero_add, mul_one]
      rw [faceSum_apply]
      change WithLp.ofLp (X t.1 + (g t.2 / 2) • H) -
        (2 * ∑ i, H i * (X t.1 + (g t.2 / 2) • H) i) • WithLp.ofLp H = _
      rw [h₄, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul]
      module
    rw [h₁, h₂, faceReflection_appendStab, h₃]
    change appendStab (k + 1) n (flipCoord k n ((appendStab (k + 1) n).symm
      (appendStab (k + 1) n _))) = _
    rw [(appendStab (k + 1) n).symm_apply_apply]

theorem Cobordism.face_standard {c : Cobordism y y'} {c' : Cobordism y' y''} {m : c.Marking}
    {m' : c'.Marking} {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ')
    (q : y'.manifold) (hq : 7 / 8 ≤ ‖((y'.map q).1 : EuclideanSpace ℝ (Fin k))‖)
    (t : FaceModel k n) (v : Fin c'.data.1.bundle.amb → ℝ) (w : Fin c.data.1.bundle.amb → ℝ)
    (u' : Fin c'.data.2.stab → ℝ) (u : Fin c.data.2.stab → ℝ) :
    c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, v, u') =
      ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
        c'.data.1.triv (c'.data.2.map (κ' (q, 0))) v, u') ∧
    (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k))
        (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).1,
      (c.data.2.framing.toFun (κ (q, 0)) (faceDeriv κ q (t.1, -t.2), w, u)).2) =
      ((c'.data.2.framing.toFun (κ' (q, 0)) (faceDeriv (c := c'.reverse) κ' q t, 0, 0)).1,
        c.data.1.triv (c.data.2.map (κ (q, 0))) w, u) := by
  set t₀ : FaceModel k n := (faceChart y' q q).symm t with ht₀
  set τ : y'.manifold → FaceModel k n := fun p => faceChart y' q p t₀ with hτ
  have hτq : τ q = t := (faceChart y' q q).apply_symm_apply t
  have hneg : ∀ (p : y'.manifold) (z : FaceModel k n),
      faceChart y' q p (z.1, -z.2) = ((faceChart y' q p z).1, -(faceChart y' q p z).2) := by
    intro p z
    unfold faceChart
    split_ifs <;> rfl
  set F₁ : y'.manifold → _ := fun p => c'.data.2.framing.toFun (κ' (p, 0))
    (faceDeriv (c := c'.reverse) κ' p (τ p), v, u') with hF₁
  set F₀ : y'.manifold → _ := fun p => c'.data.2.framing.toFun (κ' (p, 0))
    (faceDeriv (c := c'.reverse) κ' p (τ p), 0, 0) with hF₀
  set G : y'.manifold → _ := fun p => c.data.2.framing.toFun (κ (p, 0))
    (faceDeriv κ p ((τ p).1, -(τ p).2), w, u) with hG
  have hF₁c : ContinuousAt F₁ q :=
    continuousAt_framing_faceDeriv (c := c'.reverse) hκ' c'.data.2.framing q t₀ v u'
  have hF₀c : ContinuousAt F₀ q :=
    continuousAt_framing_faceDeriv (c := c'.reverse) hκ' c'.data.2.framing q t₀ 0 0
  have hGc : ContinuousAt G q := by
    have h := continuousAt_framing_faceDeriv hκ c.data.2.framing q (t₀.1, -t₀.2) w u
    exact h.congr (Eventually.of_forall fun p => congrArg
      (fun z => c.data.2.framing.toFun (κ (p, 0)) (faceDeriv κ p z, w, u)) (hneg p t₀))
  have hκ'c : Continuous fun p => κ' (p, 0) :=
    hκ'.continuous.comp (continuous_id.prodMk continuous_const)
  have hκc : Continuous fun p => κ (p, 0) :=
    hκ.continuous.comp (continuous_id.prodMk continuous_const)
  have htv' : Continuous fun p => c'.data.1.triv (c'.data.2.map (κ' (p, 0))) v :=
    (c'.data.1.triv.continuous.comp (c'.data.2.map.continuous.comp hκ'c)).clm_apply
      continuous_const
  have htv : Continuous fun p => c.data.1.triv (c.data.2.map (κ (p, 0))) w :=
    (c.data.1.triv.continuous.comp (c.data.2.map.continuous.comp hκc)).clm_apply
      continuous_const
  have hR : ContinuousAt (fun p => faceReflection n ((y'.map p).1 : EuclideanSpace ℝ (Fin k))
      (G p).1) q :=
    (continuous_faceReflection (continuous_subtype_val.comp
      (continuous_fst.comp y'.map.continuous))).continuousAt.clm_apply
      (continuous_fst.continuousAt.comp hGc)
  set s := {p : y'.manifold | 7 / 8 < ‖((y'.map p).1 : EuclideanSpace ℝ (Fin k))‖} with hs
  have hcl : q ∈ closure s := by
    obtain ⟨a, ha⟩ := exists_collar_eq y' (lt_of_lt_of_le (by norm_num) hq)
    have hs4 : (a.1.2.2 : ℝ) ≤ 1 / 4 := by
      rw [← ha, y'.collar.map_toFun, norm_collarPoint] at hq
      linarith
    set γ : ℝ → collarDomain k n ⊤ := fun r =>
      ⟨(a.1.1, a.1.2.1, projIcc 0 1 zero_le_one (min r (1 / 2))), trivial, by
        change (projIcc (0 : ℝ) 1 zero_le_one (min r (1 / 2)) : ℝ) < 1
        rw [coe_projIcc]
        exact max_lt one_pos (lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_right _ _) (by norm_num)))⟩ with hγ
    have hγc : Continuous γ := Continuous.subtype_mk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_projIcc.comp (continuous_id.min continuous_const)))) _
    have hγa : γ a.1.2.2 = a := by
      refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
      change projIcc (0 : ℝ) 1 zero_le_one (min (a.1.2.2 : ℝ) (1 / 2)) = a.1.2.2
      rw [min_eq_left (hs4.trans (by norm_num)), projIcc_val]
    have hmaps : MapsTo (fun r => y'.collar.toFun (γ r)) (Iio (1 / 4)) s := by
      intro r hr
      have hr' : r < 1 / 4 := hr
      change 7 / 8 < ‖((y'.map (y'.collar.toFun (γ r))).1 : EuclideanSpace ℝ (Fin k))‖
      rw [y'.collar.map_toFun, norm_collarPoint]
      have h₁ : ((γ r).1.2.2 : ℝ) < 1 / 4 := by
        change (projIcc (0 : ℝ) 1 zero_le_one (min r (1 / 2)) : ℝ) < 1 / 4
        rw [coe_projIcc]
        exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _)
          (lt_of_le_of_lt (min_le_left _ _) hr'))
      linarith
    have hc : Continuous fun r => y'.collar.toFun (γ r) :=
      y'.collar.isLocalDiffeomorph.contMDiff.continuous.comp hγc
    have h := map_mem_closure hc (show (a.1.2.2 : ℝ) ∈ closure (Iio (1 / 4)) by
      rw [closure_Iio]
      exact hs4) hmaps
    rwa [hγa, ha] at h
  have hne : (𝓝[s] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have key : ∀ p ∈ s, F₁ p = ((F₀ p).1, c'.data.1.triv (c'.data.2.map (κ' (p, 0))) v, u') ∧
      (faceReflection n ((y'.map p).1 : EuclideanSpace ℝ (Fin k)) (G p).1, (G p).2) =
        ((F₀ p).1, c.data.1.triv (c.data.2.map (κ (p, 0))) w, u) := fun p hp =>
    face_standard_of_lt hκ hκ' p hp (τ p) v w u' u
  have h₁ : F₁ q = ((F₀ q).1, c'.data.1.triv (c'.data.2.map (κ' (q, 0))) v, u') :=
    tendsto_nhds_unique_of_eventuallyEq (hF₁c.mono_left nhdsWithin_le_nhds)
      (((continuous_fst.continuousAt.comp hF₀c).prodMk
        (htv'.continuousAt.prodMk continuousAt_const)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun p hp => (key p hp).1)
  have h₂ : (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) (G q).1, (G q).2) =
      ((F₀ q).1, c.data.1.triv (c.data.2.map (κ (q, 0))) w, u) :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hR.prodMk (continuous_snd.continuousAt.comp hGc)).mono_left nhdsWithin_le_nhds)
      (((continuous_fst.continuousAt.comp hF₀c).prodMk
        (htv.continuousAt.prodMk continuousAt_const)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun p hp => (key p hp).2)
  rw [← hτq]
  exact ⟨h₁, h₂⟩

end Novikov.WallSurgery.Tori
