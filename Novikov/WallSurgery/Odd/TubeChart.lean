module

public import Novikov.WallSurgery.Odd.TubeModel
public import Novikov.WallSurgery.Even.Inputs

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel deckAction sphereClass
  sphereSign sphereSplit Orientation op_single_smul_coverHomology)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Chart

variable {k : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M]

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => Fin (2 * k + 1) → ℝ

omit [T2Space M] in
theorem exists_isInteriorPoint [Nonempty M] : ∃ y : M, (manifoldModel (2 * k + 1)).IsInteriorPoint y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  set c := extChartAt (manifoldModel (2 * k + 1)) x with hc
  have hx : c x ∈ c.target := mem_extChartAt_target x
  obtain ⟨O, hO, hxO, hsub⟩ := mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := (manifoldModel (2 * k + 1))) x)
  have hr : c x ∈ closure (interior (range (manifoldModel (2 * k + 1)))) :=
    (manifoldModel (2 * k + 1)).range_subset_closure_interior (extChartAt_target_subset_range x hx)
  obtain ⟨p, hpO, hp⟩ := mem_closure_iff.1 hr O hO hxO
  have hpt : p ∈ interior c.target :=
    mem_interior.2 ⟨O ∩ interior (range (manifoldModel (2 * k + 1))), fun q hq => hsub ⟨hq.1, interior_subset hq.2⟩,
      hO.inter isOpen_interior, hpO, hp⟩
  have hp' : p ∈ c.target := interior_subset hpt
  have hy : c.symm p ∈ (chartAt (ManifoldHalfSpace (2 * k + 1)) x).source := by
    have h := c.map_target hp'
    rwa [hc, extChartAt_source] at h
  refine ⟨c.symm p, ((manifoldModel (2 * k + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ x) hy).2 ?_⟩
  change c (c.symm p) ∈ interior c.target
  rwa [c.right_inv hp']

omit [T2Space M] in
theorem exists_interiorChart {K : Set M} (hK : IsClosed K) {y : M} (hy : y ∉ K)
    (hi : (manifoldModel (2 * k + 1)).IsInteriorPoint y) :
    ∃ G : C(V, M), IsOpenEmbedding G ∧ IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G ∧ (∀ v, G v ∉ K) ∧
      ∀ v, (manifoldModel (2 * k + 1)).IsInteriorPoint (G v) := by
  set e : V ≃L[ℝ] V := ContinuousLinearEquiv.refl ℝ V with he
  have hys : y ∈ (chartAt (ManifoldHalfSpace (2 * k + 1)) y).source := mem_chart_source _ y
  obtain ⟨r₀, hr₀⟩ := exists_isChartRadius (J := manifoldModel (2 * k + 1)) (e := e) hys hi
  set c := extChartAt (manifoldModel (2 * k + 1)) y with hc
  have ha : c y ∈ interior c.target := extChartAt_mem_interior_target (J := manifoldModel (2 * k + 1)) hys hi
  have hcont : ContinuousAt (fun v : V => c.symm (c y + v)) 0 := by
    have h : ContinuousAt c.symm (c y + 0) := by
      rw [add_zero]
      exact (continuousOn_extChartAt_symm y).continuousAt (mem_interior_iff_mem_nhds.1 ha)
    exact h.comp (continuous_const.add continuous_id).continuousAt
  have hn : (fun v : V => c.symm (c y + v)) ⁻¹' Kᶜ ∈ 𝓝 (0 : V) := by
    refine hcont.preimage_mem_nhds (hK.isOpen_compl.mem_nhds ?_)
    rw [add_zero, c.left_inv (mem_extChartAt_source y)]
    exact hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hn
  set r := min r₀ δ with hr
  have h : IsChartRadius (manifoldModel (2 * k + 1)) e y y r :=
    ⟨lt_min hr₀.1 hδ, hys, fun v hv => hr₀.2.2 v (hv.trans (min_le_left _ _))⟩
  have hG : ∀ v, h.map v = c.symm (c y + cubeMap (2 * k + 1) r v) := fun v => rfl
  have hmem : ∀ v, c y + cubeMap (2 * k + 1) r v ∈ c.target := fun v =>
    interior_subset (h.mem_target v)
  have hleft : ∀ v, uncubeMap (2 * k + 1) r (c (h.map v) - c y) = v := by
    intro v
    rw [hG, c.right_inv (hmem v), add_sub_cancel_left]
    funext i
    change Real.tan (2 * r / Real.pi * Real.arctan (v i) / (2 * r / Real.pi)) = v i
    rw [mul_div_cancel_left₀ _ (cubeScale_pos h.1).ne', Real.tan_arctan]
  have hcube : ContDiff ℝ ∞ (cubeMap (2 * k + 1) r) :=
    contDiff_pi.2 fun i => contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ (fun _ => ℝ) i))
  have huncube : ContDiffOn ℝ ∞ (uncubeMap (2 * k + 1) r) (ball 0 r) := by
    refine contDiffOn_pi.2 fun i x hx => ?_
    have hsc := cubeScale_pos h.1
    have hxi : |x i| < r := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans_lt (mem_ball_zero_iff.1 hx)
    have hb : |x i / (2 * r / Real.pi)| < Real.pi / 2 := by
      rw [abs_div, abs_of_pos hsc, div_lt_iff₀ hsc]
      refine hxi.trans_eq ?_
      have := Real.pi_ne_zero
      field_simp
    have ht : ContDiffAt ℝ ∞ Real.tan (x i / (2 * r / Real.pi)) :=
      Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)).ne'
    exact (ht.comp x ((contDiff_apply ℝ (fun _ : Fin (2 * k + 1) => ℝ) i).contDiffAt.div_const _)).contDiffWithinAt
  have hsrc : ∀ v, h.map v ∈ c.source := fun v => by
    rw [hG]
    exact c.map_target (hmem v)
  let Θ : PartialDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) V M ∞ :=
    { toFun := h.map
      invFun := fun p => uncubeMap (2 * k + 1) r (c p - c y)
      source := univ
      target := range h.map
      map_source' := fun v _ => mem_range_self v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hleft v
      right_inv' := by
        rintro _ ⟨v, rfl⟩
        exact congrArg h.map (hleft v)
      open_source := isOpen_univ
      open_target := h.isOpenEmbedding.isOpen_range
      contMDiffOn_toFun := by
        have h₁ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ fun v => c y + cubeMap (2 * k + 1) r v :=
          (contDiff_const.add hcube).contMDiff
        exact (contMDiffOn_extChartAt_symm y).comp h₁.contMDiffOn fun v _ => hmem v
      contMDiffOn_invFun := by
        have h₁ : ContMDiffOn (manifoldModel (2 * k + 1)) 𝓘(ℝ, V) ∞ (fun p => c p - c y) (range h.map) := by
          have h₂ : ContMDiffOn (manifoldModel (2 * k + 1)) 𝓘(ℝ, V) ∞ c (range h.map) :=
            contMDiffOn_extChartAt.mono (by
              rintro _ ⟨v, rfl⟩
              rw [← extChartAt_source (manifoldModel (2 * k + 1))]
              exact hsrc v)
          have hsub : ContDiff ℝ ∞ fun q : V => q - c y := contDiff_id.sub contDiff_const
          exact hsub.contMDiff.comp_contMDiffOn h₂
        refine huncube.contMDiffOn.comp h₁ ?_
        rintro _ ⟨v, rfl⟩
        refine mem_ball_zero_iff.2 ?_
        have e₁ : c (h.map v) - c y = cubeMap (2 * k + 1) r v := by
          rw [hG, c.right_inv (hmem v), add_sub_cancel_left]
        change ‖c (h.map v) - c y‖ < r
        rw [e₁]
        exact norm_cubeMap_lt h.1 v }
  refine ⟨h.map, h.isOpenEmbedding, fun v => Θ.isLocalDiffeomorphAt _ _ _ (mem_univ v),
    fun v => ?_, fun v => ?_⟩
  · have hv : ‖cubeMap (2 * k + 1) r v‖ < δ :=
      (norm_cubeMap_lt h.1 v).trans_le (min_le_right _ _)
    exact hball (mem_ball_zero_iff.2 hv)
  · have hv : h.map v ∈ (chartAt (ManifoldHalfSpace (2 * k + 1)) y).source := by
      rw [← extChartAt_source (manifoldModel (2 * k + 1))]
      exact hsrc v
    refine ((manifoldModel (2 * k + 1)).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ y) hv).2 ?_
    change c (h.map v) ∈ interior c.target
    rw [hG, c.right_inv (hmem v)]
    exact h.mem_target v

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y]
  {U : UniversalCover π Y} {φ : C(M, Y)}

def chartDeriv (G : C(V, M)) (v : V) : V →L[ℝ] V := mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G v

omit [T2Space M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem det_chartDeriv_ne_zero {G : C(V, M)} (hG : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G) (v : V) :
    LinearMap.det (chartDeriv G v).toLinearMap ≠ 0 := by
  have h : Bijective (chartDeriv G v) :=
    ((hG v).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (chartDeriv G v).toLinearMap h)).ne_zero

omit [T2Space M] in
theorem chartSign_eq {G : C(V, M)} (hG : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G)
    (lam : C(V, Cover U φ)) (hlam : ∀ v, (lam v).1.1 = G v) (o : Orientation (manifoldModel (2 * k + 1)) w U φ)
    (v v' : V) :
    (o.sign (lam v) : ℤ) * (SignType.sign (LinearMap.det (chartDeriv G v).toLinearMap) : ℤ) =
      (o.sign (lam v') : ℤ) *
        (SignType.sign (LinearMap.det (chartDeriv G v').toLinearMap) : ℤ) := by
  set c : V → ℤ := fun v => (o.sign (lam v) : ℤ) *
    (SignType.sign (LinearMap.det (chartDeriv G v).toLinearMap) : ℤ) with hc
  suffices h : IsLocallyConstant c from h.apply_eq_of_preconnectedSpace v v'
  refine (IsLocallyConstant.iff_eventually_eq c).2 fun v₀ => ?_
  set x := lam v₀ with hx
  set χ := chartAt (ManifoldHalfSpace (2 * k + 1)) x.1.1 with hχ
  have hG0 : G v₀ ∈ χ.source := by
    rw [← hlam]
    exact mem_chart_source _ _
  set O : Set V := G ⁻¹' χ.source with hO
  have hOo : IsOpen O := χ.open_source.preimage G.continuous
  set F : V → V := fun u => extChartAt (manifoldModel (2 * k + 1)) x.1.1 (G u) with hF
  have hFd : ContDiffOn ℝ ∞ F O := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_extChartAt (x := x.1.1)).comp hG.contMDiff.contMDiffOn fun u hu => hu
  have hdet : ContinuousOn (fun u => (fderiv ℝ F u).det) O :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hFd.continuousOn_fderiv_of_isOpen hOo (by simp))
  have hcomp : ∀ u ∈ O, fderiv ℝ F u =
      (show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (G u)).comp (chartDeriv G u) := by
    intro u hu
    have hχd : MDifferentiableAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (G u) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hu
    have hGd : MDifferentiableAt 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G u := hG.contMDiff.mdifferentiable (by simp) u
    have h₁ := mfderiv_comp u hχd hGd
    have h₂ : mfderiv 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) (χ ∘ G) u = fderiv ℝ F u := by
      rw [(hχd.comp u hGd).mfderiv]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id,
        fderivWithin_univ, id_eq]
      rfl
    exact h₂.symm.trans h₁
  have hsign : ∀ᶠ y in 𝓝 x, (o.sign y : ℤ) = o.sign x *
      (SignType.sign (show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ y.1.1).det : ℤ) := o.compatible x
  have hself := hsign.self_of_nhds
  have hχ0 : (show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (G v₀)).det ≠ 0 := by
    intro h0
    have h1 : x.1.1 = G v₀ := hlam v₀
    rw [h1, h0, sign_zero, SignType.coe_zero, mul_zero] at hself
    exact (o.sign x).ne_zero hself
  have hF0 : (fderiv ℝ F v₀).det ≠ 0 := by
    rw [hcomp v₀ hG0]
    change LinearMap.det ((show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (G v₀)).toLinearMap ∘ₗ
      (chartDeriv G v₀).toLinearMap) ≠ 0
    rw [LinearMap.det_comp]
    exact mul_ne_zero hχ0 (det_chartDeriv_ne_zero hG v₀)
  have hval : ∀ u ∈ O, (o.sign (lam u) : ℤ) = o.sign x *
      (SignType.sign (show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (lam u).1.1).det : ℤ) →
      c u = o.sign x * (SignType.sign (fderiv ℝ F u).det : ℤ) := by
    intro u hu h
    have hd : (fderiv ℝ F u).det = (show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (G u)).det *
        LinearMap.det (chartDeriv G u).toLinearMap := by
      rw [hcomp u hu]
      exact LinearMap.det_comp _ _
    change (o.sign (lam u) : ℤ) * _ = _
    rw [h, hlam, hd, sign_mul, SignType.coe_mul, mul_assoc]
  have h1 : ∀ᶠ u in 𝓝 v₀, u ∈ O := hOo.mem_nhds hG0
  have h2 : ∀ᶠ u in 𝓝 v₀, (o.sign (lam u) : ℤ) = o.sign x *
      (SignType.sign (show V →L[ℝ] V from mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) χ (lam u).1.1).det : ℤ) :=
    lam.continuous.continuousAt.eventually hsign
  have h3 : ∀ᶠ u in 𝓝 v₀, SignType.sign (fderiv ℝ F u).det =
      SignType.sign (fderiv ℝ F v₀).det := by
    have hca := hdet.continuousAt (hOo.mem_nhds hG0)
    rcases hF0.lt_or_gt with h | h
    · filter_upwards [hca.eventually (Iio_mem_nhds h)] with u hu
      rw [sign_neg hu, sign_neg h]
    · filter_upwards [hca.eventually (Ioi_mem_nhds h)] with u hu
      rw [sign_pos hu, sign_pos h]
  filter_upwards [h1, h2, h3] with u hu hu2 hu3
  rw [hval u hu hu2, hval v₀ hG0 h2.self_of_nhds, hu3]

def splitTube (k : ℕ) : (Fin (2 * k + 1) → ℝ) ≃ₗ[ℝ]
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearEquiv.ofBijective (tubeSplit k ∘ₗ (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap)
    (by
      have hi : Injective (tubeSplit k) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        funext i
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i
        · exact congrArg (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) =>
            q.1 a) hv
        · exact congrArg (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) =>
            q.2 a) hv
      have h : Injective (tubeSplit k ∘ₗ
          (oddCoordinates k).symm.toContinuousLinearMap.toLinearMap) :=
        hi.comp (oddCoordinates k).symm.injective
      refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h⟩
      rw [Module.finrank_fin_fun, Module.finrank_prod, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin]
      omega)

def sphereKernel (k : ℕ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) →ₗ[ℝ]
      (ℝ × EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin k) :=
  (((-(2 : ℝ)⁻¹) • ((LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
      (sphereSplit k ∘ₗ LinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) _))).prod
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin (k + 1))))).prod
    (((2 : ℝ)⁻¹) • ((LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
      (sphereSplit k ∘ₗ LinearMap.snd ℝ (EuclideanSpace ℝ (Fin k)) _)))

theorem bijective_sphereKernel (k : ℕ) : Bijective (sphereKernel k) := by
  have hi : Injective (sphereKernel k) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
    have h₁ : (-(2 : ℝ)⁻¹) • (splitHead k q.2).1 = 0 := congrArg (fun r => r.1.1) hq
    have h₂ : q.1 = 0 := congrArg (fun r => r.1.2) hq
    have h₃ : ((2 : ℝ)⁻¹) • (splitHead k q.2).2 = 0 := congrArg Prod.snd hq
    have h₄ : splitHead k q.2 = 0 :=
      Prod.ext ((smul_eq_zero.1 h₁).resolve_left (by norm_num))
        ((smul_eq_zero.1 h₃).resolve_left (by norm_num))
    exact Prod.ext h₂ ((map_eq_zero_iff _ (splitHead k).injective).1 h₄)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hi⟩
  simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  omega

def tubeConstant (k : ℕ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
  (splitTube k).toLinearMap ∘ₗ (modelSplit k).toLinearEquiv.toLinearMap ∘ₗ
    ((splitHead k).symm.toLinearEquiv.toLinearMap.prodMap LinearMap.id) ∘ₗ sphereKernel k

theorem det_tubeConstant_ne_zero (k : ℕ) : LinearMap.det (tubeConstant k) ≠ 0 := by
  have h : Bijective (tubeConstant k) := by
    have h₁ : Bijective ((splitHead k).symm.toLinearEquiv.toLinearMap.prodMap
        (LinearMap.id : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k))) :=
      (splitHead k).symm.bijective.prodMap bijective_id
    exact (splitTube k).bijective.comp ((modelSplit k).bijective.comp
      (h₁.comp (bijective_sphereKernel k)))
  exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (tubeConstant k) h)).ne_zero

omit [T2Space M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M] in
theorem tubeSign_modelTube {G : C(V, M)} (hG : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G)
    (lam : C(V, Cover U φ)) (hlam : ∀ v, (lam v).1.1 = G v) (o : Orientation (manifoldModel (2 * k + 1)) w U φ) (j : ℕ)
    (f : FramedTube U φ k) (hf : ∀ p, f p = lam (modelTube k j p)) (a : HandleSphere (k + 1)) :
    tubeSign o (oddCoordinates k) f a =
      (o.sign (lam (modelTube k j (a, 0))) : ℤ) *
        (SignType.sign (LinearMap.det
          (chartDeriv G (modelTube k j (a, 0))).toLinearMap) : ℤ) *
        (SignType.sign (LinearMap.det (tubeConstant k)) : ℤ) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hfun : (fun p => (f p).1.1) = G ∘ modelTube k j := by
    funext p
    rw [hf, hlam]
    rfl
  set C : F₂ →L[ℝ] F₁ := mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a with hC
  have hD : HasMFDerivAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) (fun p => (f p).1.1) (a, 0)
      ((chartDeriv G (modelTube k j (a, 0))).comp (modelDeriv a 0)) := by
    rw [hfun]
    have hGd : HasMFDerivAt 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G (modelTube k j (a, 0))
        (chartDeriv G (modelTube k j (a, 0))) :=
      (hG.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
    exact hGd.comp (a, 0) (hasMFDerivAt_modelTube j a 0)
  set W : (ℝ × F₂) →ₗ[ℝ] (ℝ × F₂) := sphereSplit k ∘ₗ
    (LinearMap.toSpanSingleton ℝ F₁ (a : F₁)).coprod C.toLinearMap with hW
  set K := LinearEquiv.ofBijective (sphereKernel k) (bijective_sphereKernel k) with hK
  have hsphere : sphereSign k a = (SignType.sign (LinearMap.det W) : ℤ) := rfl
  have hWb : Bijective W := by
    have hi : Injective W := by
      refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
      have h₀ : q.1 • (a : F₁) + C q.2 = 0 :=
        (map_eq_zero_iff _ (splitHead k).injective).1 hq
      have horth : ⟪(a : F₁), C q.2⟫ = 0 := by
        have h : C q.2 ∈ (ℝ ∙ (a : F₁))ᗮ := by
          have hr := range_mvfderiv_subtypeVal (n := k) a
          have hm : C q.2 ∈ LinearMap.range C.toLinearMap := ⟨q.2, rfl⟩
          exact (SetLike.ext_iff.1 hr (C q.2)).1 hm
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h
      have hna : ⟪(a : F₁), (a : F₁)⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.2, one_pow]
      have h1 : q.1 = 0 := by
        have h := congrArg (fun y : F₁ => ⟪(a : F₁), y⟫) h₀
        simpa only [inner_add_right, inner_smul_right, horth, hna, mul_one, add_zero,
          inner_zero_right] using h
      rw [h1, zero_smul, zero_add] at h₀
      have h2 : q.2 = 0 := injective_mvfderiv_subtypeVal_sphere (n := k) a
        (h₀.trans (map_zero _).symm)
      exact Prod.ext h1 h2
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hi⟩
  have hWd : LinearMap.det W ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective W hWb)).ne_zero
  have hA : ∀ q : F₂ × F₁, (modelDeriv a 0) q = modelSplit k
      ((splitHead k).symm (W (sphereKernel k q).1), (sphereKernel k q).2) := by
    intro q
    obtain ⟨u, x⟩ := q
    have hDh : ∀ y : F₁, fderiv ℝ (fibreHalf k) 0 y = (2 : ℝ)⁻¹ • y := fun y => by
      rw [hasFDerivAt_fibreHalf_zero.fderiv]
      rfl
    rw [modelDeriv_apply]
    refine congrArg (modelSplit k) (Prod.ext ?_ ?_)
    · have e : (splitHead k).symm (W (sphereKernel k (u, x)).1) =
          ((-(2 : ℝ)⁻¹) * (splitHead k x).1) • (a : F₁) + C u :=
        (splitHead k).symm_apply_apply _
      change (1 - fibreHalf k 0 0) • C u + (-(fderiv ℝ (fibreHalf k) 0 x 0)) • (a : F₁) = _
      refine Eq.trans ?_ e.symm
      simp only [fibreHalf_zero, PiLp.zero_apply, sub_zero, one_smul, hDh, PiLp.smul_apply,
        smul_eq_mul, splitHead_fst, neg_mul]
      exact add_comm _ _
    · change (splitHead k (fderiv ℝ (fibreHalf k) 0 x)).2 = (2 : ℝ)⁻¹ • (splitHead k x).2
      rw [hDh, map_smul]
      rfl
  have hcomp : (splitTube k).toLinearMap ∘ₗ
      (chartDeriv G (modelTube k j (a, 0))).toLinearMap ∘ₗ (modelDeriv a 0).toLinearMap =
      (splitTube k).conj (chartDeriv G (modelTube k j (a, 0))).toLinearMap ∘ₗ
        (tubeConstant k ∘ₗ (K.symm.conj (W.prodMap LinearMap.id))) := by
    refine LinearMap.ext fun q => ?_
    have e : K (K.symm.conj (W.prodMap (LinearMap.id : F₂ →ₗ[ℝ] F₂)) q) =
        (W (K q).1, (K q).2) := by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
      rfl
    have e' : tubeConstant k (K.symm.conj (W.prodMap LinearMap.id) q) =
        splitTube k (modelDeriv a 0 q) := by
      rw [hA]
      change splitTube k (modelSplit k ((splitHead k).symm
        (K (K.symm.conj (W.prodMap LinearMap.id) q)).1,
        (K (K.symm.conj (W.prodMap LinearMap.id) q)).2)) = _
      rw [e]
      rfl
    change _ = (splitTube k).conj (chartDeriv G (modelTube k j (a, 0))).toLinearMap
      (tubeConstant k (K.symm.conj (W.prodMap LinearMap.id) q))
    rw [e', LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  have hdet : LinearMap.det ((splitTube k).toLinearMap ∘ₗ
      (chartDeriv G (modelTube k j (a, 0))).toLinearMap ∘ₗ (modelDeriv a 0).toLinearMap) =
      LinearMap.det (chartDeriv G (modelTube k j (a, 0))).toLinearMap *
        (LinearMap.det (tubeConstant k) * LinearMap.det W) := by
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp]
    have hcj : ∀ {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
        (e : A ≃ₗ[ℝ] B) (g : A →ₗ[ℝ] A), LinearMap.det (e.conj g) = LinearMap.det g := by
      intro A B _ _ _ _ e g
      exact LinearMap.det_conj g e
    refine congrArg₂ _ (hcj _ _) (congrArg _ ?_)
    rw [hcj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  have hsq : (SignType.sign (LinearMap.det W) : ℤ) * (SignType.sign (LinearMap.det W) : ℤ) =
      1 := by
    rcases hWd.lt_or_gt with h | h
    · rw [sign_neg h]
      rfl
    · rw [sign_pos h]
      rfl
  unfold tubeSign
  dsimp only
  rw [hD.mfderiv, hsphere, hf]
  change _ * _ * (SignType.sign (LinearMap.det ((splitTube k).toLinearMap ∘ₗ
    (chartDeriv G (modelTube k j (a, 0))).toLinearMap ∘ₗ (modelDeriv a 0).toLinearMap)) : ℤ) = _
  rw [hdet, sign_mul, sign_mul, SignType.coe_mul, SignType.coe_mul]
  linear_combination ((o.sign (lam (modelTube k j (a, 0))) : ℤ) *
    (SignType.sign (LinearMap.det (chartDeriv G (modelTube k j (a, 0))).toLinearMap) : ℤ) *
    (SignType.sign (LinearMap.det (tubeConstant k)) : ℤ)) * hsq

def reflection (k : ℕ) : (Fin (2 * k + 1) → ℝ) ≃L[ℝ] (Fin (2 * k + 1) → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun i =>
    if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

theorem det_reflection (k : ℕ) :
    LinearMap.det (reflection k).toContinuousLinearMap.toLinearMap = -1 := by
  have h : (reflection k).toContinuousLinearMap.toLinearMap =
      LinearMap.pi fun i : Fin (2 * k + 1) =>
        ((if i = 0 then (-1 : ℝ) else 1) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).comp
          (LinearMap.proj i) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    change (if i = 0 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ) (v i) =
      (if i = 0 then (-1 : ℝ) else 1) * v i
    split_ifs
    · exact (neg_one_mul (v i)).symm
    · exact (one_mul (v i)).symm
  rw [h, LinearMap.det_pi]
  simp only [LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]
  rw [Finset.prod_ite_eq' Finset.univ (0 : Fin (2 * k + 1)) fun _ => (-1 : ℝ)]
  exact ite_eq_left (Finset.mem_univ _)

omit [T2Space M] in
theorem exists_signedChart (lift : ∀ G : C(V, M), ∃ lam : C(V, Cover U φ), ∀ v, (lam v).1.1 = G v)
    (o : Orientation (manifoldModel (2 * k + 1)) w U φ) {K : Set M} (hK : IsClosed K) {y : M} (hy : y ∉ K)
    (hi : (manifoldModel (2 * k + 1)).IsInteriorPoint y) :
    ∃ (G : C(V, M)) (lam : C(V, Cover U φ)), IsOpenEmbedding G ∧
      IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G ∧ (∀ v, (lam v).1.1 = G v) ∧ (∀ v, G v ∉ K) ∧
      (∀ v, (manifoldModel (2 * k + 1)).IsInteriorPoint (G v)) ∧
      ∀ (j : ℕ) (f : FramedTube U φ k), (∀ p, f p = lam (modelTube k j p)) →
        ∀ a, tubeSign o (oddCoordinates k) f a = 1 := by
  obtain ⟨G, hGo, hG, hGK, hGi⟩ := exists_interiorChart hK hy hi
  obtain ⟨lam, hlam⟩ := lift G
  set τ : ℤ := (o.sign (lam 0) : ℤ) *
    (SignType.sign (LinearMap.det (chartDeriv G 0).toLinearMap) : ℤ) *
    (SignType.sign (LinearMap.det (tubeConstant k)) : ℤ) with hτ
  have unit : ∀ x : ℝ, x ≠ 0 → (SignType.sign x : ℤ) = 1 ∨ (SignType.sign x : ℤ) = -1 := by
    intro x hx
    rcases hx.lt_or_gt with h | h
    · rw [sign_neg h]
      exact Or.inr rfl
    · rw [sign_pos h]
      exact Or.inl rfl
  have hτ1 : τ = 1 ∨ τ = -1 := by
    rw [hτ]
    rcases Int.units_eq_one_or (o.sign (lam 0)) with h | h <;>
      rcases unit _ (det_chartDeriv_ne_zero hG 0) with h' | h' <;>
      rcases unit _ (det_tubeConstant_ne_zero k) with h'' | h'' <;>
      rw [h, h', h''] <;> simp
  rcases hτ1 with h1 | h1
  · refine ⟨G, lam, hGo, hG, hlam, hGK, hGi, fun j f hf a => ?_⟩
    rw [tubeSign_modelTube hG lam hlam o j f hf, chartSign_eq hG lam hlam o _ 0, ← hτ, h1]
  set R : C(V, V) := ⟨reflection k, (reflection k).continuous⟩ with hR
  have hRd : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ R :=
    (reflection k).toDiffeomorph.isLocalDiffeomorph
  have hG' : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ (G.comp R) := fun v =>
    (hRd v).comp (K := (manifoldModel (2 * k + 1))) (P := M) (hG (R v))
  have hlam' : ∀ v, (lam.comp R v).1.1 = G.comp R v := fun v => hlam (R v)
  have hR0 : R 0 = 0 := map_zero (reflection k)
  have hd : chartDeriv (G.comp R) 0 =
      (chartDeriv G 0).comp (reflection k).toContinuousLinearMap := by
    have hGd : HasMFDerivAt 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) G (R 0) (chartDeriv G 0) := by
      rw [hR0]
      exact (hG.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
    have hRf : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V) R 0 (reflection k).toContinuousLinearMap :=
      (reflection k).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    exact (hGd.comp 0 hRf).mfderiv
  refine ⟨G.comp R, lam.comp R, hGo.comp (reflection k).toHomeomorph.isOpenEmbedding, hG', hlam',
    fun v => hGK _, fun v => hGi _, fun j f hf a => ?_⟩
  rw [tubeSign_modelTube hG' _ hlam' o j f hf, chartSign_eq hG' _ hlam' o _ 0]
  have e₁ : lam.comp R 0 = lam 0 := congrArg lam hR0
  have e₂ : LinearMap.det (chartDeriv (G.comp R) 0).toLinearMap =
      -LinearMap.det (chartDeriv G 0).toLinearMap := by
    rw [hd]
    change LinearMap.det ((chartDeriv G 0).toLinearMap ∘ₗ
      (reflection k).toContinuousLinearMap.toLinearMap) = _
    rw [LinearMap.det_comp, det_reflection, mul_neg_one]
  rw [e₁, e₂, Left.sign_neg, SignType.coe_neg, mul_neg, neg_mul, ← hτ, h1, neg_neg]

end Chart

end Novikov.WallSurgery.Odd
