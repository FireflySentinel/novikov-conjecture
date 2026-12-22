module

public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff NNReal

namespace Novikov.HomotopySphere.OddSurgery.Wu

variable {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace H] (J : ModelWithCorners ℝ EM H) {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold J ∞ X] [T2Space X] [CompactSpace X]

include J in
omit [T2Space X] in
lemma exists_normal_frame {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {j : X → F} (hj : ContMDiff J 𝓘(ℝ, F) ∞ j)
    (hi : ∀ x (v : TangentSpace J x), mfderiv J 𝓘(ℝ, F) j x v = 0 → v = 0) [T2Space X]
    {n k : ℕ} (hk : finrank ℝ EM < k) (hF : finrank ℝ F = finrank ℝ EM + k)
    (G : (x : X) → (TangentSpace J x × (Fin n → ℝ)) →L[ℝ] EM × (Fin n → ℝ))
    (hGc : Continuous fun p : TangentBundle J X × (Fin n → ℝ) => G p.1.proj (p.1.2, p.2))
    (hGb : ∀ x, Bijective (G x)) :
    Framed.HasFrame (EuclideanSpace ℝ (Fin k)) (Framed.normalProjection J j) := by
  let P : X → F →L[ℝ] F := Framed.normalProjection J j
  let tp : X → F →L[ℝ] EM := Framed.tangentPart J j
  let dj : X → EM →L[ℝ] F := fun x => mfderiv J 𝓘(ℝ, F) j x
  let A : X → (F × (Fin n → ℝ)) →L[ℝ] F × (EM × (Fin n → ℝ)) := fun x =>
    ((P x).comp (ContinuousLinearMap.fst ℝ F (Fin n → ℝ))).prod
      ((show (EM × (Fin n → ℝ)) →L[ℝ] EM × (Fin n → ℝ) from G x).comp
        ((tp x).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))))
  have hPdj (x : X) (v : EM) : P x (dj x v) = 0 := Framed.normalProjection_mfderiv J hi x v
  have hPP (x : X) (w : F) : P x (P x w) = P x w :=
    DFunLike.congr_fun (Framed.normalProjection_idem J hi x) w
  have htp (x : X) (v : EM) : tp x (dj x v) = v := Framed.tangentPart_mfderiv J hi x v
  have hdec (x : X) (w : F) : dj x (tp x w) = w - P x w := Framed.mfderiv_tangentPart J x w
  have htpP (x : X) (w : F) : tp x (P x w) = 0 := by
    have e : P x w = w - dj x (tp x w) := by rw [hdec, sub_sub_cancel]
    rw [e, map_sub, htp, sub_self]
  have hPc : Continuous P := Framed.continuous_normalProjection J hj hi
  have hA : Framed.IsFrameOf (fun x => (P x).prodMap
      (ContinuousLinearMap.id ℝ (EM × (Fin n → ℝ)))) A := by
    refine ⟨continuous_clm_apply.2 fun v => ?_, fun x => ?_, fun x => ?_⟩
    · have h1 : Continuous fun x => G x (tp x v.1, v.2) :=
        hGc.comp (((Framed.continuous_tangentPart J hj hi).comp
          (continuous_id.prodMk continuous_const)).prodMk continuous_const)
      exact (hPc.clm_apply continuous_const).prodMk h1
    · refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj hw
      change P x w.1 = 0 at h1
      change G x (tp x w.1, w.2) = 0 at h2
      have h3 := (hGb x).1 (h2.trans (map_zero (G x)).symm)
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      refine Prod.ext ?_ h5
      have h6 := hdec x w.1
      change tp x w.1 = 0 at h4
      rw [h4, map_zero, h1, sub_zero] at h6
      exact h6.symm
    · apply Subset.antisymm
      · rintro _ ⟨w, rfl⟩
        exact ⟨(w.1, G x (tp x w.1, w.2)), rfl⟩
      · rintro _ ⟨⟨u, y⟩, rfl⟩
        obtain ⟨⟨v, t⟩, ht⟩ := (hGb x).2 y
        refine ⟨(P x u + dj x v, t), Prod.ext ?_ ?_⟩
        · change P x (P x u + dj x v) = P x u
          refine (map_add (P x) _ _).trans ?_
          exact (congrArg₂ (· + ·) (hPP x u) (hPdj x v)).trans (add_zero _)
        · change G x (tp x (P x u + dj x v), t) = y
          have h : tp x (P x u + dj x v) = v :=
            (map_add (tp x) _ _).trans ((congrArg₂ (· + ·) (htpP x u) (htp x v)).trans (zero_add _))
          rw [h]
          exact ht
  let m := finrank ℝ EM + n
  let e : (EM × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin])
  let h : EuclideanSpace ℝ (Fin (k + m)) ≃L[ℝ] F × (Fin n → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_fin_fun, hF]
      simp only [m]
      omega)
  have hframe : Framed.HasFrame (EuclideanSpace ℝ (Fin (k + m))) fun x =>
      (P x).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) := by
    refine Framed.HasFrame.conj ((ContinuousLinearEquiv.refl ℝ F).prodCongr e) h
      (fun x v => ?_) ⟨A, hA⟩
    exact Prod.ext rfl rfl
  exact Framed.hasFrame_of_hasFrame_prod_euclidean (J := J) hk m P
    (fun x => Framed.normalProjection_idem J hi x) hframe

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ EM] in
lemma contDiffOn_comp_extChartAt_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X → G} (hf : ContMDiff J 𝓘(ℝ, G) ∞ f) (x : X) {s : Set EM}
    (hs : s ⊆ (extChartAt J x).target) :
    ContDiffOn ℝ ∞ (fun y => f ((extChartAt J x).symm y)) s :=
  (contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).mono hs

omit [T2Space X] [CompactSpace X] in
lemma exists_local_thickening {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {j : X → F} (hj : ContMDiff J 𝓘(ℝ, F) ∞ j)
    {A : X → V →L[ℝ] F} (hA : ContMDiff J 𝓘(ℝ, V →L[ℝ] F) ∞ A)
    (htr : ∀ x (v : TangentSpace J x) a,
      (show F from mfderiv J 𝓘(ℝ, F) j x v) + A x a = 0 →
        (show EM from v) = 0 ∧ a = 0)
    (hdim : finrank ℝ (EM × V) = finrank ℝ F) (x₀ : X) :
    ∃ U ∈ 𝓝 (x₀, (0 : V)), InjOn (fun p : X × V => j p.1 + A p.1 p.2) U ∧
      ∀ p ∈ U, J.IsInteriorPoint p.1 →
        map (fun p : X × V => j p.1 + A p.1 p.2) (𝓝 p) = 𝓝 (j p.1 + A p.1 p.2) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := extChartAt J x₀
  let y₀ := ψ x₀
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin x₀ (I := J))
  let s : Set EM := ball y₀ r ∩ range J
  have hs : s ⊆ ψ.target := hrt
  have hy₀ : y₀ ∈ s := ⟨mem_ball_self hr, by
    exact (hs.trans (extChartAt_target_subset_range x₀)) ⟨mem_ball_self hr, by
      change J _ ∈ range J
      exact mem_range_self _⟩⟩
  have hsconv : Convex ℝ s := (convex_ball y₀ r).inter J.convex_range
  let g : EM × V → F := fun q => j (ψ.symm q.1) + A (ψ.symm q.1) q.2
  have hsj : ContDiffOn ℝ ∞ (fun y => j (ψ.symm y)) s :=
    contDiffOn_comp_extChartAt_symm J hj x₀ hs
  have hsA : ContDiffOn ℝ ∞ (fun y => A (ψ.symm y)) s :=
    contDiffOn_comp_extChartAt_symm J hA x₀ hs
  have hsud : UniqueDiffOn ℝ (s ×ˢ (univ : Set V)) := by
    have hsud : UniqueDiffOn ℝ s := by
      rw [show s = range J ∩ ball y₀ r from inter_comm _ _]
      exact J.uniqueDiffOn.inter isOpen_ball
    exact hsud.prod uniqueDiffOn_univ
  have hg : ContDiffOn ℝ ∞ g (s ×ˢ univ) := by
    have hfst : MapsTo Prod.fst (s ×ˢ (univ : Set V)) s := fun q hq => hq.1
    exact (hsj.comp contDiffOn_fst hfst).add
      ((hsA.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd)
  have hmem : (y₀, (0 : V)) ∈ s ×ˢ (univ : Set V) := ⟨hy₀, mem_univ _⟩
  let D := fderivWithin ℝ g (s ×ˢ univ) (y₀, 0)
  have hψx : ψ.symm y₀ = x₀ := extChartAt_to_inv x₀
  have hD : Injective D := by
    have hud : UniqueDiffWithinAt ℝ s y₀ := by
      have h := J.uniqueDiffOn.inter (isOpen_ball (x := y₀) (ε := r))
      rw [show range J ∩ ball y₀ r = s from inter_comm _ _] at h
      exact h y₀ hy₀
    have hd1 : DifferentiableWithinAt ℝ (fun y => j (ψ.symm y)) s y₀ :=
      hsj.differentiableOn h1 y₀ hy₀
    have hdA : DifferentiableWithinAt ℝ (fun y => A (ψ.symm y)) s y₀ :=
      hsA.differentiableOn h1 y₀ hy₀
    have hDj : fderivWithin ℝ (fun y => j (ψ.symm y)) s y₀ =
        (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x₀) := by
      have hm : (show EM →L[ℝ] F from mfderiv J 𝓘(ℝ, F) j x₀) =
          fderivWithin ℝ (fun y => j (ψ.symm y)) (range J) y₀ := by
        rw [mfderiv, ite_eq_left ((hj x₀).mdifferentiableAt h1)]
        rfl
      rw [hm, show s = range J ∩ ball y₀ r from inter_comm _ _]
      exact fderivWithin_inter (isOpen_ball.mem_nhds (mem_ball_self hr))
    have hval : D = (fderivWithin ℝ (fun y => j (ψ.symm y)) s y₀).comp
        (ContinuousLinearMap.fst ℝ EM V) + (A x₀).comp (ContinuousLinearMap.snd ℝ EM V) := by
      have hfst : HasFDerivWithinAt (Prod.fst : EM × V → EM) (ContinuousLinearMap.fst ℝ EM V)
          (s ×ˢ univ) (y₀, 0) := hasFDerivWithinAt_fst
      have hm : MapsTo Prod.fst (s ×ˢ (univ : Set V)) s := fun q hq => hq.1
      have e1 := hd1.hasFDerivWithinAt.comp (y₀, (0 : V)) hfst hm
      have e2 := hdA.hasFDerivWithinAt.comp (y₀, (0 : V)) hfst hm
      have e3 := e2.clm_apply (hasFDerivWithinAt_snd (s := s ×ˢ univ) (p := (y₀, (0 : V))))
      refine (e1.add e3).fderivWithin (hsud _ hmem) |>.trans ?_
      refine ContinuousLinearMap.ext fun q => ?_
      simp [hψx]
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    rw [hval, hDj] at hq
    obtain ⟨h2, h3⟩ := htr x₀ q.1 q.2 hq
    exact Prod.ext h2 h3
  obtain ⟨c, hc0, hc⟩ := (show ∃ c > (0 : ℝ), ∀ q, c * ‖q‖ ≤ ‖D q‖ by
    obtain ⟨C, hC0, hC⟩ := (D : EM × V →ₗ[ℝ] F).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hD)
    refine ⟨(C : ℝ)⁻¹, inv_pos.2 hC0, fun q => ?_⟩
    have := hC.le_mul_dist q 0
    rw [dist_zero_right, show (D : EM × V →ₗ[ℝ] F) 0 = 0 from map_zero _, dist_zero_right] at this
    rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hC0)]
    exact this)
  have hDc : ContinuousOn (fderivWithin ℝ g (s ×ˢ univ)) (s ×ˢ univ) :=
    hg.continuousOn_fderivWithin hsud (by simp)
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ > 0, ∀ q ∈ (s ×ˢ (univ : Set V)) ∩ ball (y₀, 0) δ,
      ‖fderivWithin ℝ g (s ×ˢ univ) q - D‖ < c / 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hDc _ hmem) (c / 2) (half_pos hc0)
    exact ⟨δ, hδ, fun q hq => by
      rw [← dist_eq_norm]
      exact h hq.1 hq.2⟩
  let T : Set (EM × V) := (s ×ˢ univ) ∩ ball (y₀, 0) δ
  have hTconv : Convex ℝ T := (hsconv.prod convex_univ).inter (convex_ball _ _)
  have hinj : InjOn g T := by
    have hlip : LipschitzOnWith (c / 2).toNNReal (fun q => g q - D q) T := by
      refine hTconv.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
        (f' := fun q => fderivWithin ℝ g (s ×ˢ univ) q - D) (fun q hq => ?_) fun q hq => ?_
      · exact (((hg.differentiableOn h1) q hq.1).hasFDerivWithinAt.mono inter_subset_left).sub
          D.hasFDerivAt.hasFDerivWithinAt
      · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (half_pos hc0).le]
        exact (hδD q hq).le
    intro p hp q hq e
    have h := hlip.norm_sub_le hp hq
    rw [Real.coe_toNNReal _ (half_pos hc0).le, e] at h
    have h' : (g q - D p) - (g q - D q) = -D (p - q) := by
      rw [map_sub]
      abel
    rw [h', norm_neg] at h
    have h2 := (hc (p - q)).trans h
    have h3 : ‖p - q‖ = 0 := by
      have := norm_nonneg (p - q)
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  have hDinj (q : EM × V) (hq : q ∈ T) : Injective (fderivWithin ℝ g (s ×ˢ univ) q) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h := (fderivWithin ℝ g (s ×ˢ univ) q - D).le_opNorm z
    rw [sub_apply, hz, zero_sub, norm_neg] at h
    have h2 := (hc z).trans (h.trans
      (mul_le_mul_of_nonneg_right (hδD q hq).le (norm_nonneg z)))
    have h3 : ‖z‖ = 0 := by
      have := norm_nonneg z
      nlinarith
    exact norm_eq_zero.1 h3
  let U : Set (X × V) := {p | p.1 ∈ ψ.source ∧ (ψ p.1, p.2) ∈ ball (y₀, 0) δ ∧ ψ p.1 ∈ ball y₀ r}
  have hUo : IsOpen U := by
    have hco : ContinuousOn (fun p : X × V => (ψ p.1, p.2)) (ψ.source ×ˢ univ) :=
      ((continuousOn_extChartAt x₀).comp continuousOn_fst fun p hp => hp.1).prodMk
        continuousOn_snd
    have h := hco.isOpen_inter_preimage ((isOpen_extChartAt_source x₀).prod isOpen_univ)
      (isOpen_ball.inter (isOpen_ball.preimage continuous_fst) :
        IsOpen (ball (y₀, (0 : V)) δ ∩ Prod.fst ⁻¹' ball y₀ r))
    have e : U = (ψ.source ×ˢ univ) ∩ (fun p : X × V => (ψ p.1, p.2)) ⁻¹'
        (ball (y₀, (0 : V)) δ ∩ Prod.fst ⁻¹' ball y₀ r) := by
      ext p
      exact ⟨fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    exact e ▸ h
  have hUT (p : X × V) (hp : p ∈ U) : (ψ p.1, p.2) ∈ T :=
    ⟨⟨⟨hp.2.2, extChartAt_target_subset_range x₀ (ψ.map_source hp.1)⟩, mem_univ _⟩, hp.2.1⟩
  have hgG (p : X × V) (hp : p.1 ∈ ψ.source) : g (ψ p.1, p.2) = j p.1 + A p.1 p.2 := by
    change j (ψ.symm (ψ p.1)) + A (ψ.symm (ψ p.1)) p.2 = _
    rw [ψ.left_inv hp]
  have hx₀U : (x₀, (0 : V)) ∈ U :=
    ⟨mem_extChartAt_source x₀, mem_ball_self hδ, mem_ball_self hr⟩
  refine ⟨U, hUo.mem_nhds hx₀U, fun p hp q hq e => ?_, fun p hp hint => ?_⟩
  · have h := hinj (hUT p hp) (hUT q hq) ((hgG p hp.1).trans (e.trans (hgG q hq.1).symm))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    exact Prod.ext (ψ.injOn hp.1 hq.1 h2) h3
  have hint' : ψ p.1 ∈ interior (range J) :=
    (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) h1 (chart_mem_atlas H x₀)
      (by rw [← extChartAt_source J]; exact hp.1)).1 hint |> fun h => by
      exact interior_mono (extChartAt_target_subset_range x₀) h
  have hsn : s ×ˢ (univ : Set V) ∈ 𝓝 (ψ p.1, p.2) :=
    prod_mem_nhds (inter_mem (isOpen_ball.mem_nhds hp.2.2) (mem_interior_iff_mem_nhds.1 hint'))
      univ_mem
  have hstrict : HasStrictFDerivAt g (fderivWithin ℝ g (s ×ˢ univ) (ψ p.1, p.2)) (ψ p.1, p.2) := by
    have hcd : ContDiffAt ℝ ∞ g (ψ p.1, p.2) := hg.contDiffAt hsn
    rw [fderivWithin_of_mem_nhds hsn]
    exact hcd.hasStrictFDerivAt h1
  let L := fderivWithin ℝ g (s ×ˢ univ) (ψ p.1, p.2)
  have hLi : Injective L := hDinj _ (hUT p hp)
  let Le : (EM × V) ≃L[ℝ] F := (LinearEquiv.ofBijective (L : EM × V →ₗ[ℝ] F)
    ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hLi⟩).toContinuousLinearEquiv
  have hmap : map g (𝓝 (ψ p.1, p.2)) = 𝓝 (g (ψ p.1, p.2)) :=
    (show HasStrictFDerivAt g (Le : EM × V →L[ℝ] F) (ψ p.1, p.2) from hstrict).map_nhds_eq_of_equiv
  have hψmap : map ψ (𝓝 p.1) = 𝓝 (ψ p.1) :=
    (map_extChartAt_nhds' hp.1).trans (nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint'))
  have hpair : map (fun q : X × V => (ψ q.1, q.2)) (𝓝 p) = 𝓝 (ψ p.1, p.2) := by
    have e : (fun q : X × V => (ψ q.1, q.2)) = Prod.map ψ id := rfl
    rw [e, nhds_prod_eq, nhds_prod_eq, ← prod_map_map_eq', hψmap, map_id]
  have hev : (fun q : X × V => j q.1 + A q.1 q.2) =ᶠ[𝓝 p] g ∘ fun q : X × V => (ψ q.1, q.2) := by
    filter_upwards [hUo.mem_nhds hp] with q hq
    exact (hgG q hq.1).symm
  rw [Filter.map_congr hev, ← Filter.map_map, hpair, hmap, hgG p hp.1]

end Novikov.HomotopySphere.OddSurgery.Wu
