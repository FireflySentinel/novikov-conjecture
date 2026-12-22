module

public import Novikov.HomotopySphere.OddSurgery.Wu.Local
public import Novikov.HomotopySphere.Framed.Cobordant.Collared

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff NNReal

namespace Novikov.HomotopySphere.OddSurgery.Wu

variable {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace H] (J : ModelWithCorners ℝ EM H) {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold J ∞ X] [T2Space X] [CompactSpace X]

theorem exists_thickening (hb : IsClosed (J.boundary X)) {n : ℕ}
    (G : (x : X) → (TangentSpace J x × (Fin n → ℝ)) →L[ℝ] EM × (Fin n → ℝ))
    (hGc : Continuous fun p : TangentBundle J X × (Fin n → ℝ) => G p.1.proj (p.1.2, p.2))
    (hGb : ∀ x, Bijective (G x)) :
    ∃ (K M : ℕ) (f : ((J.boundary X)ᶜ : Set X) × (Fin K → ℝ) → Fin M → ℝ),
      finrank ℝ EM + K = M ∧ IsOpenEmbedding f := by
  obtain ⟨L₀, h, hh, hhi, hhd⟩ := Framed.exists_whitney J X
  let d := finrank ℝ EM
  let k := L₀ + d + 1
  let F := EuclideanSpace ℝ (Fin (d + k))
  let e : ((Fin L₀ → ℝ) × (Fin (2 * d + 1) → ℝ)) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_euclideanSpace_fin]
      simp only [k]
      omega)
  let inc : (Fin L₀ → ℝ) →L[ℝ] F :=
    (e : ((Fin L₀ → ℝ) × (Fin (2 * d + 1) → ℝ)) →L[ℝ] F).comp
      (ContinuousLinearMap.inl ℝ (Fin L₀ → ℝ) (Fin (2 * d + 1) → ℝ))
  have hinc : Injective inc := fun a b hab => congrArg Prod.fst (e.injective hab)
  let j : X → F := inc ∘ h
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hj : ContMDiff J 𝓘(ℝ, F) ∞ j := inc.contMDiff.comp hh
  have hjinj : Injective j := hinc.comp hhi
  have hjd (x : X) (v : TangentSpace J x) (hv : mfderiv J 𝓘(ℝ, F) j x v = 0) : v = 0 := by
    have e1 : mfderiv J 𝓘(ℝ, F) j x = (show (Fin L₀ → ℝ) →L[ℝ] F from inc).comp
        (mfderiv J 𝓘(ℝ, Fin L₀ → ℝ) h x) := by
      rw [mfderiv_comp x inc.differentiableAt.mdifferentiableAt
        ((hh x).mdifferentiableAt h1), mfderiv_eq_fderiv, inc.fderiv]
      rfl
    rw [e1] at hv
    exact hhd x v (hinc (hv.trans (map_zero inc).symm))
  have hdk : finrank ℝ EM < k := by
    simp only [k, d]
    omega
  have hF : finrank ℝ F = finrank ℝ EM + k := finrank_euclideanSpace_fin
  obtain ⟨B, hB⟩ := exists_normal_frame J hj hjd hdk hF G hGc hGb
  let P : X → F →L[ℝ] F := Framed.normalProjection J j
  have hPc : Continuous P := Framed.continuous_normalProjection J hj hjd
  have hPB (x : X) (a : EuclideanSpace ℝ (Fin k)) : P x (B x a) = B x a := by
    obtain ⟨w, hw⟩ := (hB.range_eq x).subset (mem_range_self a)
    rw [← hw]
    exact DFunLike.congr_fun (Framed.normalProjection_idem J hjd x) w
  have hBc : Continuous B := hB.continuous
  obtain ⟨c, hc0, hc⟩ : ∃ c > (0 : ℝ), ∀ x a, c * ‖a‖ ≤ ‖B x a‖ := by
    let S : Set (EuclideanSpace ℝ (Fin k)) := sphere 0 1
    have hS : IsCompact S := isCompact_sphere _ _
    obtain ⟨c, hc0, hc⟩ := (isCompact_univ.prod hS).exists_forall_le' (a := (0 : ℝ))
      (f := fun p : X × EuclideanSpace ℝ (Fin k) => ‖B p.1 p.2‖)
      (((hBc.comp continuous_fst).clm_apply continuous_snd).norm.continuousOn)
      fun p hp => by
        refine norm_pos_iff.2 fun h0 => ?_
        have h2 : p.2 = 0 := hB.injective p.1 (h0.trans (map_zero (B p.1)).symm)
        have h3 := mem_sphere_zero_iff_norm.1 hp.2
        rw [h2, norm_zero] at h3
        exact zero_ne_one h3
    refine ⟨c, hc0, fun x a => ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    have hu : ‖a‖⁻¹ • a ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h := hc (x, ‖a‖⁻¹ • a) ⟨mem_univ _, hu⟩
    change c ≤ ‖B x (‖a‖⁻¹ • a)‖ at h
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div,
      le_div_iff₀ (norm_pos_iff.2 ha)] at h
    exact h
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hPc.continuousOn (s := univ))
  let C' := max C 0
  have hC' (x : X) : ‖P x‖ ≤ C' := (hC x (mem_univ _)).trans (le_max_left _ _)
  have hC0 : 0 ≤ C' := le_max_right _ _
  let δ := c / (2 * (C' + 1))
  have hδ : 0 < δ := div_pos hc0 (by positivity)
  obtain ⟨A, hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const J (n := (⊤ : ℕ∞))
    (t := fun x => ball (B x) δ) (fun x => convex_ball _ _) fun x => by
      refine ⟨B x, ?_⟩
      filter_upwards [hBc.continuousAt.preimage_mem_nhds (ball_mem_nhds (B x) hδ)] with y hy
      exact mem_ball'.1 hy
  have htr (x : X) (v : TangentSpace J x) (a : EuclideanSpace ℝ (Fin k))
      (hva : (show F from mfderiv J 𝓘(ℝ, F) j x v) + A x a = 0) :
      (show EM from v) = 0 ∧ a = 0 := by
    have hPd : P x (show F from mfderiv J 𝓘(ℝ, F) j x v) = 0 :=
      Framed.normalProjection_mfderiv J hjd x v
    have h2 : P x (A x a) = 0 := by
      have := congrArg (P x) hva
      rwa [map_add, hPd, zero_add, map_zero] at this
    have h3 : ‖A x - B x‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (mem_ball.1 (hA x)).le
    have h4 : ‖P x (A x a - B x a)‖ = ‖B x a‖ := by
      rw [map_sub, h2, hPB, zero_sub, norm_neg]
    have h5 : ‖P x (A x a - B x a)‖ ≤ C' * (δ * ‖a‖) :=
      ((P x).le_opNorm _).trans (mul_le_mul (hC' x)
        (((A x - B x).le_opNorm a).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))
        (norm_nonneg _) hC0)
    have h6 : C' * δ ≤ c / 2 := by
      simp only [δ]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h7 : c * ‖a‖ ≤ c / 2 * ‖a‖ := by
      refine (hc x a).trans (h4 ▸ h5.trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
    have h8 : ‖a‖ = 0 := by
      have := norm_nonneg a
      nlinarith
    have ha : a = 0 := norm_eq_zero.1 h8
    refine ⟨?_, ha⟩
    rw [ha, map_zero, add_zero] at hva
    exact hjd x v hva
  let g : X × EuclideanSpace ℝ (Fin k) → F := fun p => j p.1 + A p.1 p.2
  have hgc : Continuous g := (hj.continuous.comp continuous_fst).add
    ((A.contMDiff.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hdim : finrank ℝ (EM × EuclideanSpace ℝ (Fin k)) = finrank ℝ F := by
    rw [finrank_prod, finrank_euclideanSpace_fin, hF]
  have hloc (x : X) := exists_local_thickening J hj A.contMDiff htr hdim x
  choose U hU hUinj hUmap using hloc
  obtain ⟨ρ₁, hρ₁, hρ₁U⟩ := Framed.exists_radius_of_nhds (M := X)
    (E := EuclideanSpace ℝ (Fin k)) (c := 0) (U := ⋃ x, interior (U x))
    (isOpen_iUnion fun _ => isOpen_interior) fun x =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hU x)⟩
  let Z : Set (X × EuclideanSpace ℝ (Fin k)) := univ ×ˢ {0}
  have hZ : IsCompact Z := isCompact_univ.prod isCompact_singleton
  have hinjZ : InjOn g Z := by
    rintro ⟨x, a⟩ ⟨-, ha⟩ ⟨y, b⟩ ⟨-, hb⟩ hab
    rw [mem_singleton_iff] at ha hb
    subst ha hb
    change j x + A x 0 = j y + A y 0 at hab
    rw [map_zero, map_zero, add_zero, add_zero] at hab
    rw [hjinj hab]
  obtain ⟨T, hT, hTinj⟩ := hinjZ.exists_mem_nhdsSet hZ (fun p _ => hgc.continuousAt) fun p hp => by
    obtain ⟨x, a⟩ := p
    have ha : a = 0 := hp.2
    subst ha
    exact ⟨U x, hU x, hUinj x⟩
  obtain ⟨ρ₂, hρ₂, hρ₂T⟩ := Framed.exists_radius_of_nhds (M := X)
    (E := EuclideanSpace ℝ (Fin k)) (c := 0) (U := interior T) isOpen_interior fun x =>
      mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hT (x, 0) ⟨mem_univ _, rfl⟩)
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  let β : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k)) :=
    OpenPartialHomeomorph.univUnitBall
  let rad : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) := fun v => ρ • β v
  have hrad : IsOpenEmbedding rad := by
    have hβ : IsOpenEmbedding β :=
      β.isOpenEmbedding OpenPartialHomeomorph.univUnitBall_source
    exact (Homeomorph.smulOfNeZero ρ hρ.ne').isOpenEmbedding.comp hβ
  have hradn (v : EuclideanSpace ℝ (Fin k)) : rad v ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ρ := by
    have h : β v ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      have := β.map_source (x := v) (by
        rw [show β.source = univ from OpenPartialHomeomorph.univUnitBall_source]
        exact mem_univ _)
      rwa [show β.target = ball 0 1 from OpenPartialHomeomorph.univUnitBall_target] at this
    rw [mem_ball_zero_iff] at h ⊢
    change ‖ρ • β v‖ < ρ
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ h
  let W : Set X := (J.boundary X)ᶜ
  have hW : IsOpen W := hb.isOpen_compl
  let ι : W × EuclideanSpace ℝ (Fin k) → X × EuclideanSpace ℝ (Fin k) :=
    Prod.map Subtype.val rad
  have hι : IsOpenEmbedding ι := hW.isOpenEmbedding_subtypeVal.prodMap hrad
  have hιT (p : W × EuclideanSpace ℝ (Fin k)) : ι p ∈ T :=
    interior_subset (hρ₂T p.1.1 (rad p.2)
      (ball_subset_ball (min_le_right _ _) (hradn p.2)))
  have hf : IsOpenEmbedding (g ∘ ι) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hgc.comp hι.continuous)
      (fun p q hpq => hι.injective (hTinj (hιT p) (hιT q) hpq)) ?_
    refine isOpenMap_iff_nhds_le.2 fun p => ?_
    have hU1 : ι p ∈ ⋃ x, interior (U x) :=
      hρ₁U p.1.1 (rad p.2) (ball_subset_ball (min_le_left _ _) (hradn p.2))
    obtain ⟨x, hx⟩ := mem_iUnion.1 hU1
    have hint : J.IsInteriorPoint (ι p).1 := by
      rw [J.isInteriorPoint_iff_not_isBoundaryPoint]
      exact p.1.2
    have hmap := hUmap x (ι p) (interior_subset hx) hint
    rw [← Filter.map_map, hι.map_nhds_eq]
    exact hmap.ge
  let eK : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let eM : F ≃L[ℝ] (Fin (d + k) → ℝ) := EuclideanSpace.equiv (Fin (d + k)) ℝ
  refine ⟨k, d + k, eM ∘ (g ∘ ι) ∘ Prod.map id eK, rfl, ?_⟩
  exact eM.toHomeomorph.isOpenEmbedding.comp
    (hf.comp (IsOpenEmbedding.id.prodMap eK.toHomeomorph.isOpenEmbedding))

end Novikov.HomotopySphere.OddSurgery.Wu
