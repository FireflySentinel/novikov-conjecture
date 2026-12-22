module

public import Novikov.HomotopySphere.Framed.Cobordant.Normal
public import Novikov.HomotopySphere.Framed.Cobordant.Tubular
public import Novikov.HomotopySphere.Framed.Cobordant.Charts
public import Novikov.HomotopySphere.Framed.Cobordant.Collared

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

theorem isDiscrete_of_chartedSpace_zero (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin 0 → ℝ) X] : DiscreteTopology X := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
  have h : (chartAt (Fin 0 → ℝ) x).source = {x} := by
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (mem_chart_source _ x))
    exact (chartAt (Fin 0 → ℝ) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)
  rw [← h]
  exact (chartAt (Fin 0 → ℝ) x).open_source

theorem continuous_normalProjection_range {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold J ∞ W] {f : W → V} (hf : ContMDiff J 𝓘(ℝ, V) ∞ f)
    (himm : ∀ w (v : TangentSpace J w), mfderiv J 𝓘(ℝ, V) f w v = 0 → v = 0)
    (D : W → E →L[ℝ] V) (hD : ∀ w v, D w v = mfderiv J 𝓘(ℝ, V) f w v) :
    Continuous fun w => (LinearMap.range (D w).toLinearMap).starProjection := by
  refine continuous_iff_continuousAt.2 fun w₀ => ?_
  set ψ := extChartAt J w₀ with hψ
  set s := ψ.target with hs
  set T : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin with hT
  set Dψ : E → E →L[ℝ] V := fun a => fderivWithin ℝ (f ∘ ψ.symm) s a with hDψ
  have hsymm : ContMDiffOn 𝓘(ℝ, E) J ∞ ψ.symm s := contMDiffOn_extChartAt_symm w₀
  have hfc : ContDiffOn ℝ ∞ (f ∘ ψ.symm) s :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hsymm)
  have hDc : ContinuousOn Dψ s :=
    hfc.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target w₀) (by simp)
  have hkey : ∀ w ∈ ψ.source, LinearMap.range (D w).toLinearMap =
      LinearMap.range ((Dψ (ψ w)).comp (T : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)).toLinearMap ∧
      Function.Injective ((Dψ (ψ w)).comp (T : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)) := by
    intro w hw
    have hmem : ψ ⁻¹' s ∈ 𝓝 w := by
      filter_upwards [(isOpen_extChartAt_source w₀).mem_nhds hw] with y hy
      exact ψ.map_source hy
    have h1 : ∀ v : TangentSpace J w, Dψ (ψ w) (mfderiv J 𝓘(ℝ, E) ψ w v) = D w v := by
      intro v
      exact (Framed.fderivWithin_comp_mfderiv_extChartAt hf hw hsymm (ψ.map_source hw) hmem
        v).trans (hD w v).symm
    have hinv := isInvertible_mfderiv_extChartAt (I := J) (x := w₀) (y := w) hw
    have hsurj : ∀ a : E, ∃ v : TangentSpace J w, mfderiv J 𝓘(ℝ, E) ψ w v = a := fun a =>
      hinv.bijective.2 a
    have hinj : Function.Injective (Dψ (ψ w)) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨v, rfl⟩ := hsurj a
      have ha' : mfderiv J 𝓘(ℝ, V) f w v = 0 := (hD w v).symm.trans ((h1 v).symm.trans ha)
      rw [himm w v ha', map_zero]
      rfl
    refine ⟨?_, hinj.comp T.injective⟩
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨T.symm (mfderiv J 𝓘(ℝ, E) ψ w v), ?_⟩
      exact (congrArg (Dψ (ψ w)) (T.apply_symm_apply _)).trans (h1 v)
    · rintro ⟨a, rfl⟩
      obtain ⟨v, hv⟩ := hsurj (T a)
      refine ⟨v, ?_⟩
      change D w v = Dψ (ψ w) (T a)
      rw [← hv]
      exact (h1 v).symm
  have hsource : ψ.source ∈ 𝓝 w₀ := extChartAt_source_mem_nhds w₀
  have hev : (fun w => (LinearMap.range (D w).toLinearMap).starProjection) =ᶠ[𝓝 w₀] fun w =>
      ((Dψ (ψ w)).comp (T : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)).comp
        (Framed.leftInverseMap ((Dψ (ψ w)).comp (T : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E))) := by
    filter_upwards [hsource] with w hw
    obtain ⟨h1, h2⟩ := hkey w hw
    simp only [h1]
    exact Framed.starProjection_range_eq h2
  refine ContinuousAt.congr ?_ hev.symm
  have hc : ContinuousAt (fun w => (Dψ (ψ w)).comp
      (T : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E)) w₀ := by
    have h1 : ContinuousWithinAt Dψ s (ψ w₀) := hDc _ (mem_extChartAt_target w₀)
    have h2 : Tendsto ψ (𝓝 w₀) (𝓝[s] (ψ w₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨continuousAt_extChartAt w₀, ?_⟩
      filter_upwards [hsource] with y hy
      exact ψ.map_source hy
    have h3 : ContinuousAt (fun w => Dψ (ψ w)) w₀ := h1.tendsto.comp h2
    exact ContinuousAt.clm_comp h3 continuousAt_const
  exact hc.clm_comp (Framed.continuousAt_leftInverseMap hc (hkey w₀ (mem_extChartAt_source w₀)).2)

theorem det_chartTransition_ne_zero {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] {φ ψ : OpenPartialHomeomorph M (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M) {x : M} (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) : (fderiv ℝ (φ.symm.trans ψ) (φ x)).det ≠ 0 := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set τ := φ.symm.trans ψ with hτ
  have hz : φ x ∈ τ.source := ⟨φ.map_source hx, by
    change φ.symm (φ x) ∈ ψ.source
    rwa [φ.left_inv hx]⟩
  have hτs : ContDiffOn ℝ ∞ τ τ.source :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hψ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun u hu => hu.1) fun u hu => hu.2)
  have hτs' : ContDiffOn ℝ ∞ τ.symm τ.target :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hφ).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono fun u hu => hu.1) fun u hu => hu.2)
  have hτd : DifferentiableAt ℝ τ (φ x) :=
    (hτs.contDiffAt (τ.open_source.mem_nhds hz)).differentiableAt h1inf
  have hτd' : DifferentiableAt ℝ τ.symm (τ (φ x)) :=
    (hτs'.contDiffAt (τ.open_target.mem_nhds (τ.map_source hz))).differentiableAt h1inf
  have h1 : τ.symm ∘ τ =ᶠ[𝓝 (φ x)] id := by
    filter_upwards [τ.open_source.mem_nhds hz] with u hu
    exact τ.left_inv hu
  have h2 := fderiv_comp (φ x) hτd' hτd
  rw [h1.fderiv_eq, fderiv_id] at h2
  have h3 := congrArg ContinuousLinearMap.det h2
  change LinearMap.det LinearMap.id = LinearMap.det
    ((fderiv ℝ τ.symm (τ (φ x))).toLinearMap ∘ₗ (fderiv ℝ τ (φ x)).toLinearMap) at h3
  rw [LinearMap.det_id, LinearMap.det_comp] at h3
  exact right_ne_zero_of_mul (h3 ▸ one_ne_zero)

theorem chartSign_of_fderiv_transition {d : ℕ} (N : ClosedOrientedManifold.{0} d)
    (e e' : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space) (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (T : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (hT : fderiv ℝ (e.symm.trans e') (e x) = T) (hdet : T.det ≠ 0) :
    chartSign N e' x hx' = (SignType.sign T.det : ℤ) * chartSign N e x hx := by
  subst hT
  exact chartSign_transition N e e' x hx hx' hdet

theorem chartSign_eq_of_isPreconnected {d : ℕ} (N : ClosedOrientedManifold.{0} d)
    (φ : OpenPartialHomeomorph N.space (Fin d → ℝ)) {s : Set N.space} (hs : _root_.IsPreconnected s)
    (hsub : s ⊆ φ.source) {x y : N.space} (hx : x ∈ s) (hy : y ∈ s) (hx' : x ∈ φ.source)
    (hy' : y ∈ φ.source) : chartSign N φ x hx' = chartSign N φ y hy' := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  exact ((isLocallyConstant_chartSign N φ).comp_continuous
    (continuous_inclusion hsub)).apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

theorem mul_sign_eq_of_det {a b t : ℝ} (h : a = b * t) (s s' : ℤ)
    (hs : s' = (SignType.sign t : ℤ) * s) :
    s' * (SignType.sign b : ℤ) = s * (SignType.sign a : ℤ) := by
  rw [h, sign_mul, hs, SignType.coe_mul]
  ring

theorem integralAbsoluteHomologyEquiv_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : integralHomology X n) :
    integralAbsoluteHomologyEquiv Y n (integralHomologyMap f n a) =
      (inducedMap ℤ f.hom).homologyMap n (integralAbsoluteHomologyEquiv X n a) := by
  have k : (integralSingularChainFunctor.map f) ≫ (integralSingularOAI_iso Y).hom =
      (integralSingularOAI_iso X).hom ≫ oaiIntegralChainMap (inducedMap ℤ f.hom) :=
    integralSingularOAI_iso_natural f
  have h2 : HomologicalComplex.homologyMap (integralSingularChainFunctor.map f) n ≫
        HomologicalComplex.homologyMap (integralSingularOAI_iso Y).hom n =
      HomologicalComplex.homologyMap (integralSingularOAI_iso X).hom n ≫
        HomologicalComplex.homologyMap (oaiIntegralChainMap (inducedMap ℤ f.hom)) n :=
    (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun g => HomologicalComplex.homologyMap g n) k).trans
        (HomologicalComplex.homologyMap_comp _ _ _))
  have h3 := ConcreteCategory.congr_hom h2 a
  exact (congrArg (oaiIntegralHomologyEquiv (singularComplex ℤ Y) n) h3).trans
    (oaiIntegralHomologyEquiv_natural (inducedMap ℤ f.hom) n _)

theorem integralHomologyMap_injective_of_leftInverse {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : (ContinuousMap.comp g.hom f.hom).Homotopic (ContinuousMap.id X)) (n : ℕ) :
    Function.Injective (integralHomologyMap f n) := by
  obtain ⟨H⟩ := h
  have H' : TopCat.Homotopy (f ≫ g) (𝟙 X) := H
  have e := H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) n
  have key : ∀ a : integralHomology X n,
      integralHomologyMap g n (integralHomologyMap f n a) = a := by
    intro a
    have e1 := congrArg (fun q => q.hom a) e
    simp only [Functor.map_comp, HomologicalComplex.homologyMap_comp,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at e1
    exact e1
  exact LeftInverse.injective key

abbrev AmbientSpace (N : ℕ) := EuclideanSpace ℝ (Fin (N + 1))

def ambientEquiv (N : ℕ) : ((Fin N → ℝ) × ℝ) ≃L[ℝ] AmbientSpace N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.snoc p.1 p.2)
      map_add' := fun a b => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      invFun := fun v => (fun j => v j.castSucc, v (Fin.last N))
      left_inv := fun p => by simp
      right_inv := fun v => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

theorem inner_ambientEquiv (N : ℕ) (a b : (Fin N → ℝ) × ℝ) :
    ⟪ambientEquiv N a, ambientEquiv N b⟫ =
      ⟪(EuclideanSpace.equiv (Fin N) ℝ).symm a.1, (EuclideanSpace.equiv (Fin N) ℝ).symm b.1⟫ +
        a.2 * b.2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪(Fin.snoc a.1 a.2 : Fin (N + 1) → ℝ) i.castSucc,
      (Fin.snoc b.1 b.2 : Fin (N + 1) → ℝ) i.castSucc⟫ = ⟪a.1 i, b.1 i⟫
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · change ⟪(Fin.snoc a.1 a.2 : Fin (N + 1) → ℝ) (Fin.last N),
      (Fin.snoc b.1 b.2 : Fin (N + 1) → ℝ) (Fin.last N)⟫ = a.2 * b.2
    rw [Fin.snoc_last, Fin.snoc_last, RCLike.inner_apply, conj_trivial, mul_comm]


theorem continuous_comp_inverse_gram {X V W : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {D : X → V →L[ℝ] W} (hD : Continuous D)
    (hinj : ∀ x, Function.Injective (D x)) :
    Continuous fun x => (D x).comp (Ring.inverse (Framed.gram (D x))) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  refine hD.clm_comp (continuous_iff_continuousAt.2 fun x => ?_)
  have hg : ContinuousAt (fun y => Framed.gram (D y)) x :=
    (ContinuousLinearMap.adjoint.continuous.comp hD).continuousAt.clm_comp hD.continuousAt
  obtain ⟨v, hv⟩ := Framed.isUnit_gram (hinj x)
  exact ContinuousAt.comp (f := fun y => Framed.gram (D y)) (g := Ring.inverse)
    (show ContinuousAt Ring.inverse (Framed.gram (D x)) from
      hv ▸ NormedRing.inverse_continuousAt v) hg

def appendCoordinates (n k : ℕ) : ((Fin n → ℝ) × (Fin k → ℝ)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.append p.1 p.2
      map_add' := fun a b => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c a => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      invFun := fun w => (fun i => w (Fin.castAdd k i), fun j => w (Fin.natAdd n j))
      left_inv := fun p => by simp
      right_inv := fun w => Fin.append_castAdd_natAdd }

theorem exists_estimate_end {M V Y F : Type*} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] {j : M → Y}
    (hj : Continuous j) {h : Y → F} {R : Set Y} (hR : IsOpen R) (hh : ContDiffOn ℝ 1 h R)
    (hjR : ∀ x, j x ∈ R) (h0 : ∀ x, h (j x) = 0) (π : V →L[ℝ] Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ x (u : V), ‖u‖ < η →
      ‖h (j x + π u) - fderiv ℝ h (j x) (π u)‖ ≤ ε * ‖u‖ := by
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  obtain ⟨r, hr, hrR⟩ := (isCompact_range hj).exists_cthickening_subset_open hR
    (range_subset_iff.2 hjR)
  set K := cthickening r (range j) with hK
  have hKc : IsCompact K := (isCompact_range hj).cthickening
  have hdc : ContinuousOn (fderiv ℝ h) K :=
    (hh.continuousOn_fderiv_of_isOpen hR le_rfl).mono hrR
  set c : ℝ := ε / (‖π‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hKc.uniformContinuousOn_of_continuous hdc) c hc0
  refine ⟨min r δ / (‖π‖ + 1), by positivity, fun x u hn => ?_⟩
  set y := π u with hy
  have hylt : ‖y‖ < min r δ := by
    refine lt_of_le_of_lt (π.le_opNorm u) ?_
    rw [lt_div_iff₀ (by positivity)] at hn
    nlinarith [norm_nonneg u, norm_nonneg π]
  have hball : closedBall (j x) ‖y‖ ⊆ K := fun z hz =>
    mem_cthickening_of_dist_le z (j x) r _ (mem_range_self x)
      (le_trans hz (hylt.le.trans (min_le_left _ _)))
  have hjx : j x ∈ K := self_subset_cthickening _ (mem_range_self x)
  have hmv : ‖h (j x + y) - h (j x) - fderiv ℝ h (j x) (j x + y - j x)‖ ≤
      c * ‖j x + y - j x‖ := by
    refine (convex_closedBall (j x) ‖y‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun z hz => (hh.contDiffAt (hR.mem_nhds (hrR (hball hz)))).differentiableAt one_ne_zero)
      (fun z hz => ?_) (mem_closedBall_self (norm_nonneg _)) ?_
    · have h1 := hu z (hball hz) (j x) hjx
        (lt_of_le_of_lt hz (hylt.trans_le (min_le_right _ _)))
      rw [dist_eq_norm] at h1
      exact h1.le
    · rw [mem_closedBall, dist_self_add_left]
  rw [add_sub_cancel_left, h0, sub_zero] at hmv
  refine hmv.trans ?_
  refine (mul_le_mul_of_nonneg_left (π.le_opNorm u) hc0.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg π]

end Novikov.HomotopySphere
