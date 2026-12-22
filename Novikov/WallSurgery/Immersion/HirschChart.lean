module

public import Novikov.WallSurgery.Immersion.CellStepFamily
public import Novikov.WallSurgery.Immersion.HirschLift
public import Novikov.WallSurgery.Immersion.HirschChartRadial

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n i : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem exists_chartLift [T2Space M] [IsManifold (closedModel n) ∞ M] {U A : Set 𝔽}
    {F : I → FrameFieldOn n (M := M) U} (hU : IsOpen U) (hA : IsOpen A)
    (hFc : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)))
    (hF : HolonomicFamily F A) (h0 : Holonomic (F 0) U)
    {Θ : 𝔼 n → 𝔽} {Θi : 𝔽 → 𝔼 n} (hΘ : ContDiff ℝ ∞ Θ) (hΘi : ContDiff ℝ ∞ Θi)
    (hl : LeftInverse Θi Θ) (hr : RightInverse Θi Θ) (hin : i < n)
    (hcoreU : Θ '' roundCore i n ⊆ U) (hrim : Θ '' roundRim i n ⊆ A)
    (c : Parametrisation n M) {ρ : I → ℝ} (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t)
    (hcore : ∀ t, ∀ x ∈ Θ '' roundCore i n, fieldBase (F t) x ∈ c.toFun '' ball 0 (ρ t / 2)) :
    ∃ (W B : Set 𝔽) (γ : I → 𝔽 → M), IsOpen W ∧ Θ '' roundCore i n ⊆ W ∧ W ⊆ U ∧ IsOpen B ∧
      Θ '' roundRim i n ⊆ B ∧ B ⊆ A ∩ W ∧
      (∀ u, 1 ≤ ‖prCoords hin.le u‖ → Θ u ∈ W → Θ u ∈ B) ∧ IsImmersionFamilyOn n γ W ∧
      EqOn (γ 0) (fieldBase (F 0)) W ∧ (∀ t, EqOn (γ t) (fieldBase (F t)) B) ∧
      ∀ t, ∀ x ∈ W, γ t x ∈ c.toFun '' ball 0 (ρ t) := by
  have hbasec : ContinuousOn (fun w : I × 𝔽 => fieldBase (F w.1) w.2) (univ ×ˢ U) :=
    (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
      (hFc.comp (f := fun w : I × 𝔽 => (w.1, (w.2, (0 : 𝔽)))) (by fun_prop)
        fun w hw => ⟨mem_univ _, hw.2, mem_univ _⟩)
  set Ω : Set (I × M) := {w | w.2 ∈ c.toFun '' ball 0 (ρ w.1 / 2)} with hΩ
  have hΩo : IsOpen Ω := by
    have h1 : IsOpen ((univ : Set I) ×ˢ range c.toFun) := isOpen_univ.prod c.isOpen_range
    have h2 : ContinuousOn (fun w : I × M => (w.1, c.inv w.2)) (univ ×ˢ range c.toFun) :=
      continuousOn_fst.prodMk (c.contMDiffOn_inv.continuousOn.comp continuousOn_snd
        fun w hw => hw.2)
    have h3 : IsOpen {v : I × 𝔼 n | ‖v.2‖ < ρ v.1 / 2} :=
      isOpen_lt continuous_snd.norm ((hρ.comp continuous_fst).div_const 2)
    have e : Ω = (univ ×ˢ range c.toFun) ∩ (fun w : I × M => (w.1, c.inv w.2)) ⁻¹'
        {v : I × 𝔼 n | ‖v.2‖ < ρ v.1 / 2} := by
      ext w
      constructor
      · rintro ⟨z, hz, h⟩
        refine ⟨⟨mem_univ _, z, h⟩, ?_⟩
        change ‖c.inv w.2‖ < ρ w.1 / 2
        rw [← h, c.left_inv]
        exact mem_ball_zero_iff.1 hz
      · rintro ⟨⟨-, hw⟩, h⟩
        exact ⟨c.inv w.2, mem_ball_zero_iff.2 h, c.right_inv hw⟩
    rw [e]
    exact h2.isOpen_inter_preimage h1 h3
  set Uc : Set (𝔼 n) := {u | Θ u ∈ U ∧ ∀ t, (t, fieldBase (F t) (Θ u)) ∈ Ω} with hUc
  have hrange : ∀ u ∈ Uc, ∀ t, fieldBase (F t) (Θ u) ∈ range c.toFun := fun u hu t =>
    image_subset_range _ _ (hu.2 t)
  have hUco : IsOpen Uc := by
    refine isOpen_iff_mem_nhds.2 fun u₀ hu₀ => ?_
    have h1 : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ (univ : Set I),
        Θ u ∈ U → (t, fieldBase (F t) (Θ u)) ∈ Ω := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : ContinuousAt (fun w : 𝔼 n × I => fieldBase (F w.2) (Θ w.1)) (u₀, t) :=
        ContinuousAt.comp_of_eq (g := fun w : I × 𝔽 => fieldBase (F w.1) w.2)
          (f := fun w : 𝔼 n × I => (w.2, Θ w.1)) (y := (t, Θ u₀))
          (hbasec.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hu₀.1⟩))
          (continuous_snd.prodMk (hΘ.continuous.comp continuous_fst)).continuousAt rfl
      have h3 : ContinuousAt (fun w : 𝔼 n × I => (w.2, fieldBase (F w.2) (Θ w.1))) (u₀, t) :=
        continuous_snd.continuousAt.prodMk h2
      filter_upwards [h3.preimage_mem_nhds (hΩo.mem_nhds (hu₀.2 t))] with w hw _
      exact hw
    filter_upwards [(hU.preimage hΘ.continuous).mem_nhds hu₀.1, h1] with u hu h2
    exact ⟨hu, fun t => h2 t (mem_univ _) hu⟩
  set Ac : Set (𝔼 n) := Θ ⁻¹' A ∩ Uc with hAc
  have hAco : IsOpen Ac := (hA.preimage hΘ.continuous).inter hUco
  set b : I → 𝔼 n → 𝔼 n := fun t u => c.inv (fieldBase (F t) (Θ u)) with hb
  set val : I → 𝔼 n → 𝔼 n → 𝔼 n := fun t u v =>
    (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv ((F t).toFun (Θ u, fderiv ℝ Θ u v))).2
    with hval
  set L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun t u =>
    ∑ j, (EuclideanSpace.proj j).smulRight (val t u (EuclideanSpace.single j 1)) with hL
  have hΘd : ∀ u, HasFDerivAt Θ (fderiv ℝ Θ u) u := fun u =>
    (hΘ.differentiable (by simp) u).hasFDerivAt
  have hΘid : ∀ x, HasFDerivAt Θi (fderiv ℝ Θi x) x := fun x =>
    (hΘi.differentiable (by simp) x).hasFDerivAt
  have hDD' : ∀ u v, fderiv ℝ Θi (Θ u) (fderiv ℝ Θ u v) = v := by
    intro u v
    have h1 : HasFDerivAt (Θi ∘ Θ) ((fderiv ℝ Θi (Θ u)).comp (fderiv ℝ Θ u)) u :=
      (hΘid _).comp _ (hΘd _)
    rw [show Θi ∘ Θ = id from funext hl] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
  have hlin : ∀ t, ∀ u ∈ Uc, ∃ Lm : 𝔼 n →ₗ[ℝ] 𝔼 n, Injective Lm ∧ ∀ v, val t u v = Lm v := by
    intro t u hu
    obtain ⟨y, Lf, hLf, hf⟩ := (F t).linear (Θ u) hu.1
    have hy : y = fieldBase (F t) (Θ u) := by rw [fieldBase, hf]
    have hyr : y ∈ range c.toFun := hy ▸ hrange u hu t
    set D : (Fin n → ℝ) →L[ℝ] 𝔼 n := mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv y with hD
    have hDi : Injective D := by
      have h2 : (c.toFun ∘ c.inv) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem (c.isOpen_range.mem_nhds hyr) fun a ha => c.right_inv ha
      have h3 := mfderiv_comp y (c.mdifferentiableAt (c.inv y)) (c.mdifferentiableAt_inv hyr)
      rw [h2.mfderiv_eq, mfderiv_id] at h3
      intro a d had
      have h4 := DFunLike.congr_fun h3 a
      have h5 := DFunLike.congr_fun h3 d
      change a = _ at h4
      change d = _ at h5
      rw [h4, h5]
      change mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun (c.inv y) (D a) =
        mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) c.toFun (c.inv y) (D d)
      rw [had]
    refine ⟨D.toLinearMap ∘ₗ Lf ∘ₗ (fderiv ℝ Θ u).toLinearMap, ?_, fun v => ?_⟩
    · refine hDi.comp (hLf.comp fun a d had => ?_)
      rw [← hDD' u a, ← hDD' u d]
      exact congrArg _ had
    · change (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv
        ((F t).toFun (Θ u, fderiv ℝ Θ u v))).2 = _
      rw [hf]
      rfl
  have hLval : ∀ t, ∀ u ∈ Uc, ∀ v, L t u v = val t u v := by
    intro t u hu v
    obtain ⟨Lm, -, hm⟩ := hlin t u hu
    have h1 : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
      simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    conv_rhs => rw [hm, h1, map_sum]
    rw [hL]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      map_smul]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hm]
      rfl
  have hLi : ∀ t, ∀ u ∈ Uc, Injective (L t u) := by
    intro t u hu x y hxy
    obtain ⟨Lm, hLm, hm⟩ := hlin t u hu
    refine hLm ?_
    rw [← hm, ← hm, ← hLval t u hu, ← hLval t u hu, hxy]
  have hsnd : Continuous fun v : TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n) => (v.2 : 𝔼 n) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).continuous
  set T : Set (TangentBundle (closedModel n) M) := {v | v.proj ∈ range c.toFun} with hT
  have htm : ContinuousOn (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv) T := by
    have h1 := c.contMDiffOn_inv.continuousOn_tangentMapWithin (by simp)
      c.isOpen_range.uniqueMDiffOn
    refine h1.congr fun v hv => ?_
    exact (tangentMapWithin_eq_tangentMap (c.isOpen_range.uniqueMDiffWithinAt hv)
      (c.mdifferentiableAt_inv hv)).symm
  have hvalc : ∀ v, ContinuousOn (fun w : I × 𝔼 n => val w.1 w.2 v) (univ ×ˢ Uc) := by
    intro v
    have h1 : ContinuousOn (fun w : I × 𝔼 n => (F w.1).toFun (Θ w.2, fderiv ℝ Θ w.2 v))
        (univ ×ˢ Uc) :=
      hFc.comp (f := fun w : I × 𝔼 n => (w.1, (Θ w.2, fderiv ℝ Θ w.2 v)))
        (continuous_fst.prodMk ((hΘ.continuous.comp continuous_snd).prodMk
          (((hΘ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
            continuous_const))).continuousOn
        fun w hw => ⟨mem_univ _, hw.2.1, mem_univ _⟩
    refine hsnd.comp_continuousOn (htm.comp h1 fun w hw => ?_)
    change ((F w.1).toFun _).proj ∈ range c.toFun
    rw [toFun_proj (F w.1) hw.2.1]
    exact hrange _ hw.2 w.1
  have hLc : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ Uc) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (𝔼 n) (𝔼 n)
      (EuclideanSpace.proj j)).continuous.comp_continuousOn (hvalc _)
  have hbsm : ∀ t (O : Set 𝔽), IsOpen O → Holonomic (F t) O → ∀ u ∈ Uc, Θ u ∈ O →
      ContDiffAt ℝ ∞ (b t) u ∧ fderiv ℝ (b t) u = L t u := by
    intro t O hO hh u hu huO
    have h1 : ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ (fieldBase (F t)) (Θ u) :=
      (hh.isImmersionOn.contMDiffOn _ huO).contMDiffAt (hO.mem_nhds huO)
    have h2 : ContMDiffAt (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ c.inv (fieldBase (F t) (Θ u)) :=
      c.contMDiffOn_inv.contMDiffAt (c.isOpen_range.mem_nhds (hrange u hu t))
    have h3 : ContMDiffAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) ∞ (b t) u :=
      h2.comp u (h1.comp u hΘ.contMDiff.contMDiffAt)
    refine ⟨h3.contDiffAt, ?_⟩
    have hm1 : MDifferentiableAt 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase (F t)) (Θ u) :=
      h1.mdifferentiableAt (by simp)
    have hm2 : MDifferentiableAt 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔽) Θ u :=
      (hΘ.differentiable (by simp) u).mdifferentiableAt
    have h4 := mfderiv_comp u (h2.mdifferentiableAt (by simp)) (hm1.comp u hm2)
    have h5 := mfderiv_comp u hm1 hm2
    ext1 w
    rw [hLval t u hu]
    change fderiv ℝ (b t) u w =
      (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv ((F t).toFun (Θ u, fderiv ℝ Θ u w))).2
    rw [hh.eqOn (show (Θ u, fderiv ℝ Θ u w) ∈ O ×ˢ univ from ⟨huO, mem_univ _⟩)]
    have e1 : fderiv ℝ (b t) u w = mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (b t) u w := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [e1]
    refine (DFunLike.congr_fun h4 w).trans ?_
    have e3 := DFunLike.congr_fun h5 w
    change mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv (fieldBase (F t) (Θ u))
        (mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (fieldBase (F t) ∘ Θ) u w) =
      mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) c.inv (fieldBase (F t) (Θ u))
        (mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase (F t)) (Θ u) (fderiv ℝ Θ u w))
    refine congrArg _ (e3.trans ?_)
    rw [mfderiv_eq_fderiv]
    rfl
  have hbs : SmoothFamily b Ac := by
    refine smoothFamily_of_param_local fun t₀ u₀ hu₀ => ?_
    obtain ⟨y, J, O, hJ, ht, hO, huO, hs, hf⟩ :=
      hF.isImmersionFamilyOn.smooth t₀ (Θ u₀) hu₀.1
    set ψ := extChartAt (closedModel n) y with hψ
    set D : Set (Fin n → ℝ) := ψ.target ∩ ψ.symm ⁻¹' range c.toFun with hD
    have hDo : IsOpen D := (contMDiffOn_extChartAt_symm (n := ∞) y).continuousOn.isOpen_inter_preimage
      (isOpen_extChartAt_target y) c.isOpen_range
    have hDs : ContDiffOn ℝ ∞ (fun z => c.inv (ψ.symm z)) D :=
      contMDiffOn_iff_contDiffOn.1 (c.contMDiffOn_inv.comp
        ((contMDiffOn_extChartAt_symm y).mono inter_subset_left) fun z hz => hz.2)
    set O' : Set (𝔼 n) := Θ ⁻¹' O ∩ Ac with hO'
    have hO'o : IsOpen O' := (hO.preimage hΘ.continuous).inter hAco
    refine ⟨J, O', hJ, ht, hO'o, ⟨huO, hu₀⟩, ?_⟩
    have h1 : SmoothFamily (fun (t : J) u => ψ (fieldBase (F t) (Θ u))) O' :=
      hf.comp ((SmoothFamily.of_contDiff hΘ).mono (subset_univ _)) fun _ u hu => hu.1
    have h2 := h1.map (t := D) (fun w hw => hDs.contDiffAt (hDo.mem_nhds hw)) fun t u hu => by
      have hsrc := hs t t.2 _ hu.1
      refine ⟨ψ.map_source hsrc, ?_⟩
      change ψ.symm (ψ (fieldBase (F t) (Θ u))) ∈ range c.toFun
      rw [ψ.left_inv hsrc]
      exact hrange u hu.2.2 t
    refine h2.congr fun t u hu => ?_
    filter_upwards [hO'o.mem_nhds hu] with z hz
    change c.inv (fieldBase (F t) (Θ z)) = c.inv (ψ.symm (ψ (fieldBase (F t) (Θ z))))
    rw [ψ.left_inv (hs t t.2 _ hz.1)]
  have hcoreU' : roundCore i n ⊆ Uc := fun u hu =>
    ⟨hcoreU (mem_image_of_mem _ hu), fun t => hcore t _ (mem_image_of_mem _ hu)⟩
  have hrimA : roundRim i n ⊆ Ac := by
    rintro u ⟨y, hy, rfl⟩
    have h1 : coordinateInclusion i n y ∈ roundCore i n :=
      ⟨y, sphere_subset_closedBall hy, rfl⟩
    exact ⟨hrim (mem_image_of_mem _ ⟨y, hy, rfl⟩), hcoreU' h1⟩
  have hb0 : ContDiffOn ℝ ∞ (b 0) Uc := fun u hu =>
    (hbsm 0 U hU h0 u hu hu.1).1.contDiffWithinAt
  have hAd : ∀ t, ∀ u ∈ Ac, fderiv ℝ (b t) u = L t u := fun t u hu =>
    (hbsm t A hA (hF.holonomic t) u hu.2 hu.1).2
  obtain ⟨WG, BG, G, hWG, hcW, hWU, hBG, hrB, hBW, hout, hGs, hGi, hGb, hG0⟩ :=
    exists_cellLiftFamily (h := b) (b := b) (L := L) (g₀ := b 0) (A := Ac) (U := Uc) hin hAco
      hrimA hUco hcoreU' hbs
      (fun t u hu => by
        rw [hAd t u hu]
        exact hLi t u hu.2) hLc hLi (fun t u hu => ⟨rfl, (hAd t u hu.1).symm⟩) hb0
      (fun u hu => ⟨rfl, (hbsm 0 U hU h0 u hu hu.1).2.symm⟩)
  obtain ⟨r, hrs, hrid, hrlt, hri⟩ := exists_radialCompression n
  set rr : I → 𝔼 n → 𝔼 n := fun t y => ρ t • r ((ρ t)⁻¹ • y) with hrr
  have rrid : ∀ t y, ‖y‖ < ρ t / 2 → rr t y = y := by
    intro t y hy
    have h1 : ‖(ρ t)⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hρ0 t).le, inv_mul_le_iff₀ (hρ0 t)]
      linarith
    change ρ t • r ((ρ t)⁻¹ • y) = y
    rw [hrid _ h1, smul_inv_smul₀ (hρ0 t).ne']
  have rrlt : ∀ t y, rr t y ∈ ball (0 : 𝔼 n) (ρ t) := by
    intro t y
    rw [mem_ball_zero_iff]
    change ‖ρ t • r ((ρ t)⁻¹ • y)‖ < ρ t
    rw [norm_smul, Real.norm_of_nonneg (hρ0 t).le]
    exact mul_lt_of_lt_one_right (hρ0 t) (hrlt _)
  have rrs : ∀ t, ContDiff ℝ ∞ (rr t) := fun t =>
    (hrs.comp (contDiff_id.const_smul (ρ t)⁻¹)).const_smul (ρ t)
  have rri : ∀ t y, Injective (fderiv ℝ (rr t) y) := by
    intro t y
    have h1 : HasFDerivAt (fun y : 𝔼 n => (ρ t)⁻¹ • y)
        ((ρ t)⁻¹ • ContinuousLinearMap.id ℝ (𝔼 n)) y := (hasFDerivAt_id y).const_smul (ρ t)⁻¹
    have h2 : HasFDerivAt (rr t)
        (ρ t • (fderiv ℝ r ((ρ t)⁻¹ • y)).comp ((ρ t)⁻¹ • ContinuousLinearMap.id ℝ (𝔼 n))) y :=
      ((hrs.differentiable (by simp) _).hasFDerivAt.comp y h1).const_smul (ρ t)
    rw [h2.fderiv]
    intro a d had
    have h3 := smul_right_injective (𝔼 n) (hρ0 t).ne' had
    exact smul_right_injective (𝔼 n) (inv_ne_zero (hρ0 t).ne') (hri _ h3)
  set W : Set 𝔽 := Θi ⁻¹' WG with hW
  set B : Set 𝔽 := Θi ⁻¹' BG with hB
  have hWo : IsOpen W := hWG.preimage hΘi.continuous
  set γ : I → 𝔽 → M := fun t x => c.toFun (rr t (G t (Θi x))) with hγ
  have low : ∀ t, ∀ u ∈ Uc, c.toFun (rr t (b t u)) = fieldBase (F t) (Θ u) := by
    intro t u hu
    obtain ⟨z, hz, h⟩ := hu.2 t
    change c.toFun z = fieldBase (F t) (Θ u) at h
    have e : b t u = z := by
      change c.inv (fieldBase (F t) (Θ u)) = z
      rw [← h, c.left_inv]
    rw [e, rrid t z (mem_ball_zero_iff.1 hz), h]
  have hγs : ∀ t, ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ (γ t) x := by
    intro t x hx
    have h1 : ContDiffAt ℝ ∞ (fun x => rr t (G t (Θi x))) x :=
      (rrs t).contDiffAt.comp x ((hGs.contDiffAt t _ hx).comp x hΘi.contDiffAt)
    exact c.contMDiff.contMDiffAt.comp x h1.contMDiffAt
  have hγi : ∀ t, ∀ x ∈ W, Injective (mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (γ t) x) := by
    intro t x hx
    have h1 : HasFDerivAt (fun x => rr t (G t (Θi x)))
        ((fderiv ℝ (rr t) (G t (Θi x))).comp
          ((fderiv ℝ (G t) (Θi x)).comp (fderiv ℝ Θi x))) x :=
      ((rrs t).differentiable (by simp) _).hasFDerivAt.comp x
        (((hGs.contDiffAt t _ hx).differentiableAt (by simp)).hasFDerivAt.comp x (hΘid x))
    have h2 := mfderiv_comp x (c.mdifferentiableAt (rr t (G t (Θi x))))
      h1.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, h1.fderiv] at h2
    have hΘii : Injective (fderiv ℝ Θi x) := by
      intro a d had
      have h3 : ∀ e, fderiv ℝ Θ (Θi x) (fderiv ℝ Θi x e) = e := by
        intro e
        have h4 : HasFDerivAt (Θ ∘ Θi) ((fderiv ℝ Θ (Θi x)).comp (fderiv ℝ Θi x)) x :=
          (hΘd _).comp _ (hΘid _)
        rw [show Θ ∘ Θi = id from funext hr] at h4
        exact DFunLike.congr_fun (h4.unique (hasFDerivAt_id _)) e
      rw [← h3 a, ← h3 d]
      exact congrArg _ had
    intro a d had
    have h5 := (DFunLike.congr_fun h2 a).symm.trans (had.trans (DFunLike.congr_fun h2 d))
    exact hΘii (hGi t _ hx (rri t _ (c.injective_mfderiv _ h5)))
  have hH : SmoothFamily (fun t x => rr t (G t (Θi x))) W := by
    have h1 : SmoothFamily (fun t x => (ρ t, G t (Θi x))) W :=
      (SmoothFamily.param hρ).prodMk
        (hGs.comp ((SmoothFamily.of_contDiff hΘi).mono (subset_univ _)) fun _ x hx => hx)
    refine h1.map (φ := fun q : ℝ × 𝔼 n => q.1 • r (q.1⁻¹ • q.2)) (t := {q | q.1 ≠ 0})
      (fun q hq => ?_) fun t x _ => (hρ0 t).ne'
    exact contDiffAt_fst.smul (hrs.contDiffAt.comp q
      ((contDiffAt_fst.inv hq).smul contDiffAt_snd))
  refine ⟨W, B, γ, hWo, ?_, ?_, hBG.preimage hΘi.continuous, ?_, ?_, ?_,
    ⟨fun t => ⟨fun x hx => (hγs t x hx).contMDiffWithinAt, fun x hx => hγi t x hx⟩,
      fun t₀ x₀ hx₀ => ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    change Θi (Θ u) ∈ WG
    rw [hl u]
    exact hcW hu
  · intro x hx
    exact hr x ▸ (hWU hx).1
  · rintro _ ⟨u, hu, rfl⟩
    change Θi (Θ u) ∈ BG
    rw [hl u]
    exact hrB hu
  · intro x hx
    exact ⟨hr x ▸ (hBW hx).1.1, (hBW hx).2⟩
  · intro u hu hm
    have hm' : u ∈ WG := hl u ▸ hm
    change Θi (Θ u) ∈ BG
    rw [hl u]
    exact hout u hm' hu
  · set y := γ t₀ x₀ with hy
    set ψ := extChartAt (closedModel n) y with hψ
    have hc : ContinuousOn (fun w : I × 𝔽 => γ w.1 w.2) (univ ×ˢ W) :=
      c.contMDiff.continuous.comp_continuousOn hH.continuousOn_eval
    have h1 : (univ ×ˢ W) ∩ (fun w : I × 𝔽 => γ w.1 w.2) ⁻¹' ψ.source ∈ 𝓝 (t₀, x₀) :=
      (hc.isOpen_inter_preimage (isOpen_univ.prod hWo) (isOpen_extChartAt_source y)).mem_nhds
        ⟨⟨mem_univ _, hx₀⟩, mem_extChartAt_source y⟩
    obtain ⟨J, O, hJ, ht, hO, hxO, hJO⟩ := mem_nhds_prod_iff'.1 h1
    refine ⟨y, J, O, hJ, ht, hO, hxO, fun t htJ x hx =>
      (hJO (show (t, x) ∈ J ×ˢ O from ⟨htJ, hx⟩)).2, ?_⟩
    have h2 : SmoothFamily (fun (t : J) x => rr t (G t (Θi x))) O :=
      (hH.reindex continuous_subtype_val).mono fun x hx =>
        (hJO (show (t₀, x) ∈ J ×ˢ O from ⟨ht, hx⟩)).1.2
    have hDo : IsOpen (c.toFun ⁻¹' ψ.source) :=
      (isOpen_extChartAt_source y).preimage c.contMDiff.continuous
    have hDs : ContDiffOn ℝ ∞ (fun z => ψ (c.toFun z)) (c.toFun ⁻¹' ψ.source) := by
      refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := y)).comp
        c.contMDiff.contMDiffOn fun z hz => ?_)
      rw [← extChartAt_source (closedModel n)]
      exact hz
    exact h2.map (fun z hz => hDs.contDiffAt (hDo.mem_nhds hz)) fun t x hx =>
      (hJO (show ((t : I), x) ∈ J ×ˢ O from ⟨t.2, hx⟩)).2
  · intro x hx
    have hu := hWU hx
    change c.toFun (rr 0 (G 0 (Θi x))) = fieldBase (F 0) x
    rw [hG0 hx, low 0 _ hu, hr x]
  · intro t x hx
    have hu := (hBW hx).1.2
    change c.toFun (rr t (G t (Θi x))) = fieldBase (F t) x
    rw [hGb t hx, low t _ hu, hr x]
  · intro t x _
    exact ⟨_, rrlt t _, rfl⟩

end Novikov.WallSurgery
