module

public import Novikov.WallSurgery.Immersion.CellStepFamily
public import Novikov.WallSurgery.Immersion.HirschParam

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

universe u

variable {q p n i : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

theorem nonempty_chartCellStep [IsManifold (closedModel n) ∞ M] {U A V₀ : Set 𝔽} {F : I → FrameFieldOn n (M := M) U}
    (hU : IsOpen U) (hA : IsOpen A)
    (hFc : ContinuousOn (fun w : I × (𝔽 × 𝔽) => (F w.1).toFun w.2) (univ ×ˢ (U ×ˢ univ)))
    (hF : HolonomicFamily F A) (hV₀ : IsOpen V₀)
    (hends : ∀ t, t = 0 ∨ t = 1 → Holonomic (F t) V₀)
    {Θ : 𝔼 n → 𝔽} {Θi : 𝔽 → 𝔼 n} (hΘ : ContDiff ℝ ∞ Θ) (hΘi : ContDiff ℝ ∞ Θi)
    (hl : LeftInverse Θi Θ) (hr : RightInverse Θi Θ) (hin : i < n)
    (c : Parametrisation n M) (hcoreU : Θ '' roundCore i n ⊆ U) (hcoreV : Θ '' roundCore i n ⊆ V₀)
    (hcoreP : ∀ t, ∀ x ∈ Θ '' roundCore i n, fieldBase (F t) x ∈ range c.toFun)
    (hrim : Θ '' roundRim i n ⊆ A) {E₀ : Set 𝔽} (hE : IsClosed E₀)
    (hdis : Disjoint E₀ (Θ '' roundCore i n)) :
    Nonempty (FamilyCellStep F A Θ i hin.le (fun _ => c) E₀) := by
  set P : I → Parametrisation n M := fun _ => c with hP
  have hbasec : ContinuousOn (fun w : I × 𝔽 => fieldBase (F w.1) w.2) (univ ×ˢ U) :=
    (FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))).comp_continuousOn
      (hFc.comp (f := fun w : I × 𝔽 => (w.1, (w.2, (0 : 𝔽)))) (by fun_prop)
        fun w hw => ⟨mem_univ _, hw.2, mem_univ _⟩)
  set Uc : Set (𝔼 n) := {u | Θ u ∈ U ∧ (∀ t, fieldBase (F t) (Θ u) ∈ range (P t).toFun) ∧
    Θ u ∈ V₀} with hUc
  have hUco : IsOpen Uc := by
    refine isOpen_iff_mem_nhds.2 fun u₀ hu₀ => ?_
    have h1 : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ (univ : Set I),
        Θ u ∈ U → fieldBase (F t) (Θ u) ∈ range (P t).toFun := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : ContinuousAt (fun w : 𝔼 n × I => fieldBase (F w.2) (Θ w.1)) (u₀, t) :=
        ContinuousAt.comp_of_eq (g := fun w : I × 𝔽 => fieldBase (F w.1) w.2)
          (f := fun w : 𝔼 n × I => (w.2, Θ w.1)) (y := (t, Θ u₀))
          (hbasec.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hu₀.1⟩))
          (continuous_snd.prodMk (hΘ.continuous.comp continuous_fst)).continuousAt rfl
      filter_upwards [h2.preimage_mem_nhds (c.isOpen_range.mem_nhds (hu₀.2.1 t))] with w hw _
      exact hw
    filter_upwards [(hU.preimage hΘ.continuous).mem_nhds hu₀.1, h1,
      (hV₀.preimage hΘ.continuous).mem_nhds hu₀.2.2] with u hu h2 h3
    exact ⟨hu, fun t => h2 t (mem_univ _) hu, h3⟩
  set Ac : Set (𝔼 n) := Θ ⁻¹' A ∩ Uc with hAc
  have hAco : IsOpen Ac := (hA.preimage hΘ.continuous).inter hUco
  set b : I → 𝔼 n → 𝔼 n := fun t u => (P t).inv (fieldBase (F t) (Θ u)) with hb
  set val : I → 𝔼 n → 𝔼 n → 𝔼 n := fun t u v =>
    (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv ((F t).toFun (Θ u, fderiv ℝ Θ u v))).2
    with hval
  set L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun t u =>
    ∑ j, (EuclideanSpace.proj j).smulRight (val t u (EuclideanSpace.single j 1)) with hL
  have hΘd : ∀ u, HasFDerivAt Θ (fderiv ℝ Θ u) u := fun u =>
    (hΘ.differentiable (by simp) u).hasFDerivAt
  have hΘid : ∀ x, HasFDerivAt Θi (fderiv ℝ Θi x) x := fun x =>
    (hΘi.differentiable (by simp) x).hasFDerivAt
  have hDD : ∀ u v, fderiv ℝ Θ u (fderiv ℝ Θi (Θ u) v) = v := by
    intro u v
    have h1 : HasFDerivAt (Θ ∘ Θi) ((fderiv ℝ Θ (Θi (Θ u))).comp (fderiv ℝ Θi (Θ u))) (Θ u) :=
      (hΘd _).comp _ (hΘid _)
    rw [show Θ ∘ Θi = id from funext hr, hl u] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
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
    have hyr : y ∈ range (P t).toFun := hy ▸ hu.2.1 t
    set D : (Fin n → ℝ) →L[ℝ] 𝔼 n := mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv y with hD
    have hDi : Injective D := by
      have h2 : ((P t).toFun ∘ (P t).inv) =ᶠ[𝓝 y] id :=
        Filter.eventually_of_mem ((P t).isOpen_range.mem_nhds hyr) fun a ha => (P t).right_inv ha
      have h3 := mfderiv_comp y ((P t).mdifferentiableAt ((P t).inv y))
        ((P t).mdifferentiableAt_inv hyr)
      rw [h2.mfderiv_eq, mfderiv_id] at h3
      intro a c hac
      have h4 := DFunLike.congr_fun h3 a
      have h5 := DFunLike.congr_fun h3 c
      change a = _ at h4
      change c = _ at h5
      rw [h4, h5]
      change mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun ((P t).inv y) (D a) =
        mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun ((P t).inv y) (D c)
      rw [hac]
    refine ⟨D.toLinearMap ∘ₗ Lf ∘ₗ (fderiv ℝ Θ u).toLinearMap, ?_, fun v => ?_⟩
    · refine hDi.comp (hLf.comp fun a c hac => ?_)
      rw [← hDD' u a, ← hDD' u c]
      exact congrArg _ hac
    · change (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv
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
  have hpairc : ContinuousOn (fun w : I × 𝔼 n => fieldBase (F w.1) (Θ w.2)) (univ ×ˢ Uc) :=
    hbasec.comp (f := fun w : I × 𝔼 n => (w.1, Θ w.2))
      (continuous_fst.prodMk (hΘ.continuous.comp continuous_snd)).continuousOn
      fun w hw => ⟨mem_univ _, hw.2.1⟩
  have hbc : ContinuousOn (fun w : I × 𝔼 n => b w.1 w.2) (univ ×ˢ Uc) :=
    c.contMDiffOn_inv.continuousOn.comp hpairc fun w hw => hw.2.2.1 w.1
  have hsnd : Continuous fun v : TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n) => (v.2 : 𝔼 n) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).continuous
  have hvalc : ∀ v, ContinuousOn (fun w : I × 𝔼 n => val w.1 w.2 v) (univ ×ˢ Uc) := by
    intro v
    have h1 : ContinuousOn (fun w : I × 𝔼 n => (F w.1).toFun (Θ w.2, fderiv ℝ Θ w.2 v))
        (univ ×ˢ Uc) :=
      hFc.comp (f := fun w : I × 𝔼 n => (w.1, (Θ w.2, fderiv ℝ Θ w.2 v)))
        (continuous_fst.prodMk ((hΘ.continuous.comp continuous_snd).prodMk
          (((hΘ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
            continuous_const))).continuousOn
        fun w hw => ⟨mem_univ _, hw.2.1, mem_univ _⟩
    refine hsnd.comp_continuousOn (c.continuousOn_tangentMap_inv.comp h1 fun w hw => ?_)
    change ((F w.1).toFun _).proj ∈ range (P w.1).toFun
    rw [toFun_proj (F w.1) hw.2.1]
    exact hw.2.2.1 w.1
  have hLc : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ Uc) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (𝔼 n) (𝔼 n)
      (EuclideanSpace.proj j)).continuous.comp_continuousOn (hvalc _)
  have hbsm : ∀ t (O : Set 𝔽), IsOpen O → Holonomic (F t) O → ∀ u ∈ Uc, Θ u ∈ O →
      ContDiffAt ℝ ∞ (b t) u ∧ fderiv ℝ (b t) u = L t u := by
    intro t O hO hh u hu huO
    have h1 : ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ (fieldBase (F t)) (Θ u) :=
      (hh.isImmersionOn.contMDiffOn _ huO).contMDiffAt (hO.mem_nhds huO)
    have h2 : ContMDiffAt (closedModel n) 𝓘(ℝ, 𝔼 n) ∞ (P t).inv (fieldBase (F t) (Θ u)) :=
      (P t).contMDiffOn_inv.contMDiffAt ((P t).isOpen_range.mem_nhds (hu.2.1 t))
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
      (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv ((F t).toFun (Θ u, fderiv ℝ Θ u w))).2
    rw [hh.eqOn (show (Θ u, fderiv ℝ Θ u w) ∈ O ×ˢ univ from ⟨huO, mem_univ _⟩)]
    have e1 : fderiv ℝ (b t) u w = mfderiv 𝓘(ℝ, 𝔼 n) 𝓘(ℝ, 𝔼 n) (b t) u w := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [e1]
    refine (DFunLike.congr_fun h4 w).trans ?_
    have e3 := DFunLike.congr_fun h5 w
    change mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv (fieldBase (F t) (Θ u))
        (mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (fieldBase (F t) ∘ Θ) u w) =
      mfderiv (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv (fieldBase (F t) (Θ u))
        (mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (fieldBase (F t)) (Θ u) (fderiv ℝ Θ u w))
    refine congrArg _ (e3.trans ?_)
    rw [mfderiv_eq_fderiv]
    rfl
  have hbs : SmoothFamily b Ac := by
    refine smoothFamily_of_param_local fun t₀ u₀ hu₀ => ?_
    obtain ⟨y, J, O, hJ, ht, hO, huO, hs, hf⟩ :=
      hF.isImmersionFamilyOn.smooth t₀ (Θ u₀) hu₀.1
    obtain ⟨D, hDo, hDm, hDs⟩ := c.contDiffOn_inv_extChartAt y
    set O' : Set (𝔼 n) := Θ ⁻¹' O ∩ Ac with hO'
    have hO'o : IsOpen O' := (hO.preimage hΘ.continuous).inter hAco
    refine ⟨J, O', hJ, ht, hO'o, ⟨huO, hu₀⟩, ?_⟩
    have h1 : SmoothFamily (fun (t : J) u =>
        extChartAt (closedModel n) y (fieldBase (F t) (Θ u))) O' :=
      hf.comp ((SmoothFamily.of_contDiff hΘ).mono (subset_univ _)) fun _ u hu => hu.1
    have h2 := h1.map (t := D) (fun w hw => hDs.contDiffAt (hDo.mem_nhds hw)) fun t u hu =>
      hDm _ (hs t t.2 _ hu.1) (hu.2.2.2.1 t)
    refine h2.congr fun t u hu => ?_
    filter_upwards [hO'o.mem_nhds hu] with z hz
    change (P t).inv (fieldBase (F t) (Θ z)) = (P t).inv ((extChartAt (closedModel n) y).symm
      (extChartAt (closedModel n) y (fieldBase (F t) (Θ z))))
    rw [(extChartAt (closedModel n) y).left_inv (hs t t.2 _ hz.1)]
  have hcore : roundCore i n ⊆ Uc := fun u hu =>
    ⟨hcoreU (mem_image_of_mem _ hu), fun t => hcoreP t _ (mem_image_of_mem _ hu),
      hcoreV (mem_image_of_mem _ hu)⟩
  have hrimA : roundRim i n ⊆ Ac := by
    rintro u ⟨y, hy, rfl⟩
    have h1 : coordinateInclusion i n y ∈ roundCore i n :=
      ⟨y, sphere_subset_closedBall hy, rfl⟩
    exact ⟨hrim (mem_image_of_mem _ ⟨y, hy, rfl⟩), hcore h1⟩
  have hend : ∀ e : I, e = 0 ∨ e = 1 → ContDiffOn ℝ ∞ (b e) Uc ∧
      ∀ u ∈ Uc, b e u = b e u ∧ L e u = fderiv ℝ (b e) u := fun e he =>
    ⟨fun u hu => (hbsm e V₀ hV₀ (hends e he) u hu hu.2.2).1.contDiffWithinAt,
      fun u hu => ⟨rfl, (hbsm e V₀ hV₀ (hends e he) u hu hu.2.2).2.symm⟩⟩
  have hAd : ∀ t, ∀ u ∈ Ac, fderiv ℝ (b t) u = L t u := fun t u hu =>
    (hbsm t A hA (hF.holonomic t) u hu.2 hu.1).2
  obtain ⟨Z⟩ := exists_cellExtensionFamily (h := b) (b := b) (L := L) (g₀ := b 0) (g₁ := b 1)
    (A := Ac) (U := Uc) hin hAco hrimA hUco hcore hbs
    (fun t u hu => by
      rw [hAd t u hu]
      exact hLi t u hu.2) hbc hLc hLi
    (fun t u hu => ⟨rfl, (hAd t u hu.1).symm⟩) (hend 0 (Or.inl rfl)).1 (hend 1 (Or.inr rfl)).1
    (hend 0 (Or.inl rfl)).2 (hend 1 (Or.inr rfl)).2
  have hcc : IsCompact (roundCore i n) :=
    (isCompact_closedBall _ _).image (coordinateInclusion i n).continuous
  set Ω : Set (𝔼 n) := Z.domain ∩ Θ ⁻¹' E₀ᶜ with hΩ
  have hΩo : IsOpen Ω := Z.isOpen_domain.inter (hE.isOpen_compl.preimage hΘ.continuous)
  have hcΩ : roundCore i n ⊆ Ω := fun u hu =>
    ⟨Z.core_subset hu, fun h => hdis.le_bot ⟨h, mem_image_of_mem _ hu⟩⟩
  obtain ⟨δ, hδ, hsub⟩ := hcc.exists_cthickening_subset_open hΩo hcΩ
  set K₁ : Set (𝔼 n) := cthickening (δ / 2) (roundCore i n) with hK₁
  set K₂ : Set (𝔼 n) := cthickening δ (roundCore i n) with hK₂
  have hK₂c : IsCompact K₂ := hcc.cthickening
  have hcne : (roundCore i n).Nonempty :=
    ⟨0, 0, mem_closedBall_self zero_le_one, map_zero _⟩
  set lam : 𝔼 n → ℝ := fun u => max 0 (min 1 (2 - infDist u (roundCore i n) * (2 / δ)))
    with hlam
  have hlamc : Continuous lam :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_infDist_pt _).mul continuous_const)))
  have hlam01 : ∀ u, lam u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmemK : ∀ (r : ℝ), 0 ≤ r → ∀ u, u ∈ cthickening r (roundCore i n) ↔
      infDist u (roundCore i n) ≤ r := by
    intro r hr0 u
    rw [mem_cthickening_iff, infDist, ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top hcne) hr0]
  have hlam1 : ∀ u ∈ K₁, lam u = 1 := by
    intro u hu
    have h1 := (hmemK _ (by linarith) u).1 hu
    have h2 : infDist u (roundCore i n) * (2 / δ) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hδ]
      linarith
    simp only [hlam]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hlam0 : ∀ u ∉ K₂, lam u = 0 := by
    intro u hu
    have h1 : δ < infDist u (roundCore i n) := not_le.1 fun h => hu ((hmemK _ hδ.le u).2 h)
    have h2 : 2 < infDist u (roundCore i n) * (2 / δ) := by
      rw [← mul_div_assoc, lt_div_iff₀ hδ]
      linarith
    simp only [hlam]
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  set τ : I → 𝔼 n → I := fun s u => ⟨s * lam u, mul_nonneg s.2.1 (hlam01 u).1,
    (mul_le_mul s.2.2 (hlam01 u).2 (hlam01 u).1 zero_le_one).trans_eq (one_mul 1)⟩ with hτ
  have hτ0 : ∀ u, τ 0 u = 0 := fun u => Subtype.ext (zero_mul _)
  have hτ1 : ∀ u, lam u = 1 → τ 1 u = 1 := fun u h =>
    Subtype.ext (show (1 : ℝ) * lam u = 1 by rw [h, one_mul])
  have hτz : ∀ s u, lam u = 0 → τ s u = 0 := fun s u h =>
    Subtype.ext (show (s : ℝ) * lam u = 0 by rw [h, mul_zero])
  have hτc : Continuous fun w : I × 𝔼 n => τ w.1 w.2 :=
    ((continuous_subtype_val.comp continuous_fst).mul (hlamc.comp continuous_snd)).subtype_mk _
  set push : I → I → 𝔽 → 𝔽 → TangentBundle (closedModel n) M := fun s t x v =>
    tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun
      ⟨Z.base (τ s (Θi x)) t (Θi x), Z.frame (τ s (Θi x)) t (Θi x) (fderiv ℝ Θi x v)⟩ with hpush
  have hpushF : ∀ s t x v, Θi x ∈ Z.domain → Z.base (τ s (Θi x)) t (Θi x) = b t (Θi x) →
      Z.frame (τ s (Θi x)) t (Θi x) = L t (Θi x) → push s t x v = (F t).toFun (x, v) := by
    intro s t x v hx h1 h2
    have huU := Z.domain_subset hx
    have hxU : x ∈ U := hr x ▸ huU.1
    have hyr : fieldBase (F t) x ∈ range (P t).toFun := hr x ▸ huU.2.1 t
    have h3 : ((F t).toFun (x, v)).proj ∈ range (P t).toFun := by
      rw [toFun_proj (F t) hxU]
      exact hyr
    have h4 : (⟨Z.base (τ s (Θi x)) t (Θi x),
        Z.frame (τ s (Θi x)) t (Θi x) (fderiv ℝ Θi x v)⟩ : TangentBundle 𝓘(ℝ, 𝔼 n) (𝔼 n)) =
        tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv ((F t).toFun (x, v)) := by
      rw [h1, h2, hLval t _ huU]
      have h5 : fderiv ℝ Θ (Θi x) (fderiv ℝ Θi x v) = v := by
        have h6 := hDD (Θi x) v
        rwa [hr x] at h6
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · change (P t).inv (fieldBase (F t) (Θ (Θi x))) = (P t).inv ((F t).toFun (x, v)).proj
        rw [hr x, toFun_proj (F t) hxU]
      · change (tangentMap (closedModel n) 𝓘(ℝ, 𝔼 n) (P t).inv
          ((F t).toFun (Θ (Θi x), fderiv ℝ Θ (Θi x) (fderiv ℝ Θi x v)))).2 = _
        rw [h5, hr x]
    change tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun _ = _
    rw [h4]
    exact (P t).tangentMap_tangentMap_inv h3
  have hpush0 : ∀ s t x v, Θi x ∈ Z.domain → τ s (Θi x) = 0 → push s t x v = (F t).toFun (x, v) :=
    fun s t x v hx hs => hpushF s t x v hx (by rw [hs]; exact Z.base_zero t hx)
      (by rw [hs]; exact Z.frame_zero t hx)
  have hpushe : ∀ s t x v, Θi x ∈ Z.domain → t = 0 ∨ t = 1 → push s t x v = (F t).toFun (x, v) := by
    intro s t x v hx ht
    refine hpushF s t x v hx ?_ ?_
    · rcases ht with rfl | rfl
      exacts [Z.base_left _ hx, Z.base_right _ hx]
    · rcases ht with rfl | rfl
      exacts [Z.frame_left _ hx, Z.frame_right _ hx]
  set S : Set 𝔽 := Θ '' K₂ with hS
  have hSc : IsCompact S := hK₂c.image hΘ.continuous
  set D : Set 𝔽 := Θi ⁻¹' Z.domain with hD
  have hDo : IsOpen D := Z.isOpen_domain.preimage hΘi.continuous
  have hSD : S ⊆ D := by
    rintro _ ⟨u, hu, rfl⟩
    change Θi (Θ u) ∈ Z.domain
    rw [hl u]
    exact (hsub hu).1
  have houtS : ∀ x, x ∉ S → lam (Θi x) = 0 := fun x hx =>
    hlam0 _ fun h => hx ⟨Θi x, h, hr x⟩
  classical
  set G : I → I → 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun s t w =>
    if w.1 ∈ D then push s t w.1 w.2 else (F t).toFun w with hG
  have hGS : ∀ s t x v, x ∉ S → G s t (x, v) = (F t).toFun (x, v) := by
    intro s t x v hx
    change (if x ∈ D then push s t x v else (F t).toFun (x, v)) = _
    split_ifs with h
    · exact hpush0 s t x v h (hτz s _ (houtS x hx))
    · rfl
  have hGD : ∀ s t x v, x ∈ D → G s t (x, v) = push s t x v := fun s t x v h => ite_eq_left h
  have hpc : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => push w.1.1 w.1.2 w.2.1 w.2.2)
      {w | w.2.1 ∈ D} := by
    have h1 : Continuous fun w : (I × I) × (𝔽 × 𝔽) => Θi w.2.1 :=
      hΘi.continuous.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous fun w : (I × I) × (𝔽 × 𝔽) =>
        ((τ w.1.1 (Θi w.2.1), w.1.2), Θi w.2.1) :=
      ((hτc.comp ((continuous_fst.comp continuous_fst).prodMk h1)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk h1
    have h3 : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) =>
        Z.base (τ w.1.1 (Θi w.2.1)) w.1.2 (Θi w.2.1)) {w | w.2.1 ∈ D} :=
      Z.continuousOn_base.comp h2.continuousOn fun w hw => ⟨mem_univ _, hw⟩
    have h4 : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) =>
        Z.frame (τ w.1.1 (Θi w.2.1)) w.1.2 (Θi w.2.1)) {w | w.2.1 ∈ D} :=
      Z.continuousOn_frame.comp h2.continuousOn fun w hw => ⟨mem_univ _, hw⟩
    have h5 : Continuous fun w : (I × I) × (𝔽 × 𝔽) => fderiv ℝ Θi w.2.1 w.2.2 :=
      ((hΘi.continuous_fderiv (by simp)).comp (continuous_fst.comp continuous_snd)).clm_apply
        (continuous_snd.comp continuous_snd)
    have h6 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 n)).symm.continuous.comp_continuousOn
      (h3.prodMk (h4.clm_apply h5.continuousOn))
    exact (c.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn h6
  have hGc : ContinuousOn (fun w : (I × I) × (𝔽 × 𝔽) => G w.1.1 w.1.2 w.2)
      (univ ×ˢ (U ×ˢ univ)) := by
    intro w hw
    by_cases h : w.2.1 ∈ D
    · have ho : IsOpen {w : (I × I) × (𝔽 × 𝔽) | w.2.1 ∈ D} :=
        hDo.preimage (continuous_fst.comp continuous_snd)
      refine ((hpc.continuousAt (ho.mem_nhds h)).congr ?_).continuousWithinAt
      filter_upwards [ho.mem_nhds h] with q hq
      exact (hGD q.1.1 q.1.2 q.2.1 q.2.2 hq).symm
    · have ho : IsOpen {w : (I × I) × (𝔽 × 𝔽) | w.2.1 ∉ S} :=
        hSc.isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_snd)
      have hwS : w.2.1 ∉ S := fun h' => h (hSD h')
      have h1 : ContinuousWithinAt (fun w : (I × I) × (𝔽 × 𝔽) => (F w.1.2).toFun w.2)
          (univ ×ˢ (U ×ˢ univ)) w :=
        (hFc.comp (f := fun w : (I × I) × (𝔽 × 𝔽) => (w.1.2, w.2)) (by fun_prop)
          fun q hq => ⟨mem_univ _, hq.2⟩) w hw
      refine h1.congr_of_eventuallyEq ?_ (hGS w.1.1 w.1.2 w.2.1 w.2.2 hwS)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hwS)] with q hq
      exact hGS q.1.1 q.1.2 q.2.1 q.2.2 hq
  have hfield : ∀ s t, ∃ H : FrameFieldOn n (M := M) U, H.toFun = G s t := by
    intro s t
    refine ⟨⟨G s t, ?_, fun x hx => ?_⟩, rfl⟩
    · exact hGc.comp (f := fun w : 𝔽 × 𝔽 => ((s, t), w)) (by fun_prop)
        fun w hw => ⟨mem_univ _, hw⟩
    by_cases h : x ∈ D
    · set u := Θi x with hu
      have hum : u ∈ Z.domain := h
      refine ⟨(P t).toFun (Z.base (τ s u) t u),
        (mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun (Z.base (τ s u) t u)).toLinearMap ∘ₗ
          (Z.frame (τ s u) t u).toLinearMap ∘ₗ (fderiv ℝ Θi x).toLinearMap, ?_, fun v => ?_⟩
      · refine ((P t).injective_mfderiv _).comp
          ((Z.injective_frame _ _ _ hum).comp fun a c hac => ?_)
        have h1 : ∀ d, fderiv ℝ Θ u (fderiv ℝ Θi x d) = d := by
          intro d
          have h2 := hDD u d
          rwa [hu, hr x] at h2
        rw [← h1 a, ← h1 c]
        exact congrArg _ hac
      · rw [hGD s t x v h]
        rfl
    · obtain ⟨y, Lf, hLf, hf⟩ := (F t).linear x hx
      exact ⟨y, Lf, hLf, fun v => by
        rw [hGS s t x v fun h' => h (hSD h'), hf]⟩
  choose H hH using hfield
  have hH0 : ∀ t, (H 0 t).toFun = (F t).toFun := by
    intro t
    rw [hH]
    funext ⟨x, v⟩
    change (if x ∈ D then push 0 t x v else (F t).toFun (x, v)) = _
    split_ifs with h
    · exact hpush0 0 t x v h (hτ0 _)
    · rfl
  have hHe : ∀ s t, t = 0 ∨ t = 1 → (H s t).toFun = (F t).toFun := by
    intro s t ht
    rw [hH]
    funext ⟨x, v⟩
    change (if x ∈ D then push s t x v else (F t).toFun (x, v)) = _
    split_ifs with h
    · exact hpushe s t x v h ht
    · rfl
  set E : Set 𝔽 := Θi ⁻¹' interior K₁ with hE'
  have hEo : IsOpen E := isOpen_interior.preimage hΘi.continuous
  have hcE : roundCore i n ⊆ interior K₁ := fun u hu =>
    interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening
      (self_subset_thickening (by linarith) _ hu)
  have hED : E ⊆ D := fun x hx =>
    (hsub (cthickening_mono (by linarith) _ (interior_subset (s := K₁) hx))).1
  set B : Set 𝔽 := Θi ⁻¹' Z.rimDomain with hB
  have hBA : B ⊆ A := fun x hx => hr x ▸ (Z.rimDomain_subset hx).1.1
  have hBF : ∀ s t, ∀ x ∈ B, ∀ v, (H s t).toFun (x, v) = (F t).toFun (x, v) := by
    intro s t x hx v
    rw [hH]
    have hxD : x ∈ D := (Z.rimDomain_subset hx).2
    rw [hGD s t x v hxD]
    exact hpushF s t x v hxD (Z.base_rim _ t hx) (Z.frame_rim _ t hx)
  refine ⟨⟨fun t => H 1 t, S, E, B, ⟨H, ?_, hH0, fun _ => rfl, fun s t x v hx => ?_, hHe⟩, hSc,
    ?_, hEo, ?_, Z.isOpen_rimDomain.preimage hΘi.continuous, hBA, ?_, fun t => hBF 1 t,
    fun u hu huS => ?_, fun t x hx => ?_⟩⟩
  · refine hGc.congr fun w _ => ?_
    change (H w.1.1 w.1.2).toFun w.2 = G w.1.1 w.1.2 w.2
    rw [hH]
  · rw [hH]
    exact hGS s t x v hx
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ h
    exact (hsub hu).2 h
  · rintro _ ⟨u, hu, rfl⟩
    change Θi (Θ u) ∈ interior K₁
    rw [hl u]
    exact hcE hu
  · set g : I → 𝔽 → M := fun t => (P t).toFun ∘ Z.toFun t ∘ Θi with hg
    have hZs : ∀ t, ∀ u ∈ Z.domain, ContDiffAt ℝ ∞ (Z.toFun t) u := fun t u hu =>
      Z.smooth.contDiffAt t u hu
    have hgs : ∀ t, ∀ y ∈ E, ContMDiffAt 𝓘(ℝ, 𝔽) (closedModel n) ∞ (g t) y := fun t y hy =>
      (P t).contMDiff.contMDiffAt.comp y
        (((hZs t _ (hED hy)).comp y hΘi.contDiffAt).contMDiffAt)
    have hgd : ∀ t, ∀ y ∈ E, ∀ v, mfderiv 𝓘(ℝ, 𝔽) (closedModel n) (g t) y v =
        mfderiv 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun (Z.toFun t (Θi y))
          (fderiv ℝ (Z.toFun t) (Θi y) (fderiv ℝ Θi y v)) := by
      intro t y hy v
      have h1 : HasFDerivAt (Z.toFun t ∘ Θi)
          ((fderiv ℝ (Z.toFun t) (Θi y)).comp (fderiv ℝ Θi y)) y :=
        ((hZs t _ (hED hy)).differentiableAt (by simp)).hasFDerivAt.comp y (hΘid y)
      have h2 := mfderiv_comp y ((P t).mdifferentiableAt ((Z.toFun t ∘ Θi) y))
        h1.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, h1.fderiv] at h2
      exact DFunLike.congr_fun h2 v
    refine holonomicFamily_of_local fun x hx => ⟨g, E, hEo, hx, ?_, fun t => ?_⟩
    · refine ⟨fun t => ⟨fun y hy => (hgs t y hy).contMDiffWithinAt, fun y hy => ?_⟩,
        fun t₀ x₀ hx₀ => ?_⟩
      · intro a c hac
        rw [hgd t y hy, hgd t y hy] at hac
        have h1 := Z.injective_fderiv t _ (hED hy) ((P t).injective_mfderiv _ hac)
        have h2 : ∀ d, fderiv ℝ Θ (Θi y) (fderiv ℝ Θi y d) = d := by
          intro d
          have h3 := hDD (Θi y) d
          rwa [hr y] at h3
        rw [← h2 a, ← h2 c]
        exact congrArg _ h1
      · set z := g t₀ x₀ with hz
        obtain ⟨hWo, hWs⟩ := c.contDiffOn_extChartAt_toFun z
        have hc : ContinuousOn (fun w : I × 𝔽 => Z.toFun w.1 (Θi w.2)) (univ ×ˢ E) :=
          Z.smooth.continuousOn_eval.comp (f := fun w : I × 𝔽 => (w.1, Θi w.2))
            (continuous_fst.prodMk (hΘi.continuous.comp continuous_snd)).continuousOn
            fun w hw => ⟨mem_univ _, hED hw.2⟩
        have h1 : (univ ×ˢ E) ∩ (fun w : I × 𝔽 => Z.toFun w.1 (Θi w.2)) ⁻¹'
            (c.toFun ⁻¹' (extChartAt (closedModel n) z).source) ∈ 𝓝 (t₀, x₀) := by
          refine (hc.isOpen_inter_preimage (isOpen_univ.prod hEo) hWo).mem_nhds
            ⟨⟨mem_univ _, hx₀⟩, ?_⟩
          exact mem_extChartAt_source z
        obtain ⟨J, O, hJ, ht, hO, hxO, hJO⟩ := mem_nhds_prod_iff'.1 h1
        refine ⟨z, J, O, hJ, ht, hO, hxO, fun t htJ x hx => ?_, ?_⟩
        · exact Set.mem_preimage.1 (Set.mem_preimage.1 (hJO (show (t, x) ∈ J ×ˢ O from ⟨htJ, hx⟩)).2)
        · have h2 : SmoothFamily (fun (t : J) x => Z.toFun t (Θi x)) O :=
            (Z.smooth.reindex continuous_subtype_val).comp
              ((SmoothFamily.of_contDiff hΘi).mono (subset_univ _))
              fun _ x hx => hED (hJO (show (t₀, x) ∈ J ×ˢ O from ⟨ht, hx⟩)).1.2
          exact h2.map (fun w hw => hWs.contDiffAt (hWo.mem_nhds hw))
            fun t x hx => (hJO (show ((t : I), x) ∈ J ×ˢ O from ⟨t.2, hx⟩)).2
    · rintro ⟨y, v⟩ ⟨hy, -⟩
      have h1 : τ 1 (Θi y) = 1 := hτ1 _ (hlam1 _ (interior_subset (s := K₁) hy))
      have h2 : Z.base 1 t (Θi y) = Z.toFun t (Θi y) := Z.base_one t (hED hy)
      have h3 : Z.frame 1 t (Θi y) = fderiv ℝ (Z.toFun t) (Θi y) := Z.frame_one t (hED hy)
      change (H 1 t).toFun (y, v) = tangentMap 𝓘(ℝ, 𝔽) (closedModel n) (g t) ⟨y, v⟩
      rw [hH, hGD 1 t y v (hED hy)]
      change tangentMap 𝓘(ℝ, 𝔼 n) (closedModel n) (P t).toFun
        ⟨Z.base (τ 1 (Θi y)) t (Θi y), Z.frame (τ 1 (Θi y)) t (Θi y) (fderiv ℝ Θi y v)⟩ = _
      rw [h1, h2, h3]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (hgd t y hy v).symm)
  · have h1 : Θ u ∈ S := huS
    obtain ⟨u', hu', he⟩ := h1
    have h2 : u' = u := by rw [← hl u', he, hl u]
    change Θi (Θ u) ∈ Z.rimDomain
    rw [hl u]
    exact Z.outer_subset u (h2 ▸ (hsub hu').1) hu
  · by_cases h : x ∈ D
    · refine Or.inr ?_
      have h1 : fieldBase (H 1 t) x = (P t).toFun (Z.base (τ 1 (Θi x)) t (Θi x)) := by
        rw [fieldBase, hH, hGD 1 t x 0 h]
        rfl
      rw [h1]
      exact mem_range_self _
    · refine Or.inl ?_
      rw [fieldBase, hH, hGS 1 t x 0 fun h' => h (hSD h'), fieldBase]

end Novikov.WallSurgery
