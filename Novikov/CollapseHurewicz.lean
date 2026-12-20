module

public import Novikov.ThomIsomorphism
public import Novikov.SimplexCycle
public import Novikov.TransferOrientation
public import Novikov.NormalOrientation
public import OAI.Topology.HomotopyGroup.HomotopyExtension

@[expose] public section

noncomputable section

open Set Function Module Filter Metric Matrix
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped unitInterval Topology ContDiff Manifold

namespace Novikov

theorem boundary_generator_identity (d : ℕ) :
    Chains.boundary ℤ d (Chains.generator (ContinuousMap.id (Simplex (d+1)))) ∈
      Chains.supportedIn ℤ (SimplexBoundary.boundary (d+1)) d := by
  rw [Chains.boundary_generator]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _
    (Chains.generator_mem_supported fun s => ⟨i,?_⟩)
  exact SimplexCone.facet_apply_self i s

theorem centeredTail_mapsTo {N : ℕ} {y : Fin N → ℝ} (hy : y ∈ openCoordinates N) :
    MapsTo (centeredTail y) (SimplexBoundary.boundary N) {0}ᶜ := by
  intro s hs h
  have e : coordinateTail N s = y := sub_eq_zero.mp h
  exact not_mem_boundary_of_open (e ▸ hy) hs

theorem simplexCycle_boundary {d : ℕ} {y : Fin (d+1) → ℝ} (hy : y ∈ openCoordinates (d+1)) :
    Chains.boundary ℤ d (simplexCycle y) ∈ Chains.supportedIn ℤ {0}ᶜ d := by
  unfold simplexCycle
  rw [← Chains.push_boundary]
  exact chains_push_supported _ (centeredTail_mapsTo hy) (boundary_generator_identity d)

theorem simplexCycle_translate {d : ℕ} {y y' : Fin (d+1) → ℝ} (hy : y ∈ openCoordinates (d+1))
    (hy' : y' ∈ openCoordinates (d+1)) :
    Congruent {0}ᶜ (simplexCycle y) (simplexCycle y') := by
  let H : ContinuousMap.Homotopy (centeredTail y') (centeredTail y) :=
    { toFun := fun p => coordinateTail (d+1) p.2 - ((1-(p.1:ℝ)) • y' + (p.1:ℝ) • y)
      continuous_toFun := by
        have ht : Continuous fun p : I × Simplex (d+1) => (p.1:ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((coordinateTail (d+1)).continuous.comp continuous_snd).sub
          (((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const))
      map_zero_left := fun s => by
        change coordinateTail (d+1) s - ((1-(0:ℝ)) • y' + (0:ℝ) • y) = coordinateTail (d+1) s - y'
        rw [sub_zero,one_smul,zero_smul,add_zero]
      map_one_left := fun s => by
        change coordinateTail (d+1) s - ((1-(1:ℝ)) • y' + (1:ℝ) • y) = coordinateTail (d+1) s - y
        rw [sub_self,zero_smul,one_smul,zero_add] }
  refine congruent_of_homotopy H (SimplexBoundary.boundary (d+1)) {0}ᶜ (fun t s hs h => ?_) _
    (boundary_generator_identity d)
  have e : coordinateTail (d+1) s = (1-(t:ℝ)) • y' + (t:ℝ) • y := sub_eq_zero.mp h
  have hconv : Convex ℝ (openCoordinates (d+1)) := by
    intro a ha b hb u v hu hv huv
    refine ⟨fun i => ?_,?_⟩
    · exact convex_Ioi (0:ℝ) (ha.1 i) (hb.1 i) hu hv huv
    · have h := convex_Iio (1:ℝ) ha.2 hb.2 hu hv huv
      refine lt_of_eq_of_lt ?_ h
      simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,Finset.smul_sum]
  refine not_mem_boundary_of_open ?_ hs
  rw [e]
  exact hconv hy' hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

def splitCoordinates {N n k : ℕ} (hN : N = n+k) :
    (Fin N → ℝ) ≃L[ℝ] (Fin n → ℝ) × (Fin k → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (splitIndex hN).symm).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin k) ℝ ℝ)).toContinuousLinearEquiv

def diskCoordinates {N n k : ℕ} (hN : N = n+k) : C(UnitDisk n × UnitDisk k, Fin N → ℝ) :=
  ⟨fun p => (splitCoordinates hN).symm (diskEmbed n p.1,diskEmbed k p.2),
    (splitCoordinates hN).symm.continuous.comp
      ((diskEmbed n).continuous.prodMap (diskEmbed k).continuous)⟩

theorem diskCoordinates_openEmbedding {N n k : ℕ} (hN : N = n+k) :
    Topology.IsOpenEmbedding (diskCoordinates hN) :=
  (splitCoordinates hN).symm.toHomeomorph.isOpenEmbedding.comp
    ((diskEmbed_openEmbedding n).prodMap (diskEmbed_openEmbedding k))

theorem diskCoordinates_origin {N n k : ℕ} (hN : N = n+k) :
    diskCoordinates hN (UnitDisk.origin n,UnitDisk.origin k) = 0 := by
  change (splitCoordinates hN).symm (diskEmbed n _,diskEmbed k _) = 0
  rw [diskEmbed_origin,diskEmbed_origin]
  exact map_zero _

theorem norm_diskEmbed_lt {k : ℕ} (w : UnitDisk k) : ‖diskEmbed k w‖ < 1 := by
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg w.1)).mpr fun i => ?_) w.2
  exact PiLp.norm_apply_le w.1 i

theorem exists_bundle_chart {M : Type} [TopologicalSpace M] {d q k : ℕ}
    (γ : C(M, OrientedPlane q k)) (e : OpenPartialHomeomorph M (Fin d → ℝ)) (x : M)
    (hx : x ∈ e.source) :
    ∃ (ρ : ℝ) (κ : C(UnitDisk d, M)) (A : C(UnitDisk d, Frame q k))
      (Â : M → Matrix (Fin q) (Fin k) ℝ), 0 < ρ ∧ Topology.IsOpenEmbedding κ ∧
      (∀ w, κ w ∈ e.source) ∧ (∀ w, e (κ w) = e x + ρ • diskEmbed d w) ∧
      κ (UnitDisk.origin d) = x ∧ (∀ w, γ (κ w) = Quotient.mk _ (A w)) ∧
      ContinuousAt Â x ∧ ∀ w, Â (κ w) = (A w).1 := by
  classical
  obtain ⟨V, hV, hxV, A, hA⟩ := exists_frame_lift γ x
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hV
  have hxO : e x ∈ e.target ∩ e.symm ⁻¹' V := by
    refine ⟨e.map_source hx,?_⟩
    change e.symm (e x) ∈ V
    rwa [e.left_inv hx]
  obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp hO _ hxO
  let φ : UnitDisk d → Fin d → ℝ := fun w => e x + ρ • diskEmbed d w
  have hφ : Topology.IsOpenEmbedding φ :=
    ((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (e x))).isOpenEmbedding.comp
      (diskEmbed_openEmbedding d)
  have hφO (w : UnitDisk d) : φ w ∈ e.target ∩ e.symm ⁻¹' V := by
    refine hsub ?_
    rw [mem_ball,dist_eq_norm,show φ w - e x = ρ • diskEmbed d w from add_sub_cancel_left _ _,
      norm_smul,Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (norm_diskEmbed_lt w)
  let κ : C(UnitDisk d, M) := ⟨fun w => e.symm (φ w),
    e.continuousOn_symm.comp_continuous hφ.continuous fun w => (hφO w).1⟩
  have hκ : Topology.IsOpenEmbedding κ := by
    refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap κ.continuous
      (fun a b h => hφ.injective (e.symm.injOn (hφO a).1 (hφO b).1 h)) fun W hW => ?_
    have h : κ '' W = e.symm '' (φ '' W) := (image_image e.symm φ W).symm
    rw [h]
    refine e.isOpen_image_symm_of_subset_target (hφ.isOpenMap W hW) ?_
    rintro _ ⟨w,_,rfl⟩
    exact (hφO w).1
  let κV : C(UnitDisk d, V) := ⟨fun w => ⟨κ w,(hφO w).2⟩,κ.continuous.subtype_mk _⟩
  let Â : M → Matrix (Fin q) (Fin k) ℝ := fun y => if h : y ∈ V then (A ⟨y,h⟩).1 else 0
  have hÂ : ContinuousAt Â x := by
    have h : ContinuousOn Â V := by
      refine continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp A.continuous).congr fun y => ?_)
      change (A y).1 = Â y.1
      simp only [Â,y.2,↓reduceDIte,Subtype.coe_eta]
    exact h.continuousAt (hV.mem_nhds hxV)
  refine ⟨ρ,κ,A.comp κV,Â,hρ,hκ,fun w => e.map_target (hφO w).1,fun w => e.right_inv (hφO w).1,
    ?_,fun w => (hA (κV w)).symm,hÂ,fun w => dite_eq_left (hφO w).2⟩
  change e.symm (e x + ρ • diskEmbed d (UnitDisk.origin d)) = x
  rw [diskEmbed_origin,smul_zero,add_zero,e.left_inv hx]

theorem hasFDerivAt_clm_apply_of_zero {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : E → F →L[ℝ] G} {s : E → F} {y : E} {S : E →L[ℝ] F} (hP : ContinuousAt P y)
    (hs : HasFDerivAt s S y) (h0 : s y = 0) :
    HasFDerivAt (fun z => P z (s z)) ((P y).comp S) y := by
  have h1 : HasFDerivAt (fun z => (P z - P y) (s z)) (0 : E →L[ℝ] G) y := by
    refine HasFDerivAt.of_isLittleO ?_
    have ha : (fun z => ‖P z - P y‖) =o[𝓝 y] (fun _ => (1:ℝ)) := by
      refine (Asymptotics.isLittleO_one_iff ℝ).mpr ?_
      have h : Tendsto (fun z => P z - P y) (𝓝 y) (𝓝 0) := by
        rw [← sub_self (P y)]
        exact Tendsto.sub hP tendsto_const_nhds
      simpa only [norm_zero] using h.norm
    have hb : (fun z => ‖s z‖) =O[𝓝 y] fun z => ‖z - y‖ := by
      have h := hs.isBigO_sub
      rw [h0] at h
      simpa only [sub_zero] using h.norm_norm
    have h := ha.mul_isBigO hb
    simp only [one_mul] at h
    refine Asymptotics.isLittleO_norm_right.mp (Asymptotics.IsBigO.trans_isLittleO ?_ h)
    refine Asymptotics.isBigO_of_le _ fun z => ?_
    rw [h0,map_zero,sub_zero,_root_.zero_apply,sub_zero,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (P z - P y).le_opNorm (s z)
  have h2 : HasFDerivAt (fun z => P y (s z)) ((P y).comp S) y := (P y).hasFDerivAt.comp y hs
  have h := h1.add h2
  rw [zero_add] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change P z (s z) = (P z - P y) (s z) + P y (s z)
  rw [_root_.sub_apply,sub_add_cancel]

theorem exists_collapse_linear {M : Type} [TopologicalSpace M] {n N k : ℕ}
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] (T : TubularEmbedding M n N)
    (hN : N = n+k) (e : OpenPartialHomeomorph M (Fin n → ℝ))
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M) (x : M) (hx : x ∈ e.source)
    (A : Frame N k) (hA : frameProjection A.1 = T.normalProjection (T.embed x))
    (Â : M → Matrix (Fin N) (Fin k) ℝ) (hÂ : ContinuousAt Â x) (hÂx : Â x = A.1)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (s : ℤ)
    (hsA : 0 < (s:ℝ) * (normalMatrix hN (T.chartDerivative e x) A.1).det) :
    ∃ L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ),
      0 < (s:ℝ) * (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)).det ∧
      HasFDerivAt (fun y => (splitCoordinates hN).symm (ρ⁻¹ • (e (T.proj y) - e x),
        (EuclideanSpace.equiv (Fin k) ℝ) (frameMap (Â (T.proj y)).transpose
          (ε⁻¹ • T.section' y))))
        (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (T.embed x) := by
  let y₀ := T.embed x
  have hU : y₀ ∈ T.neighbourhood := T.embed_mem_neighbourhood x
  have hp : T.proj y₀ = x := T.proj_embed x
  let D := T.chartDerivative e x
  have hQd : DifferentiableAt ℝ (e ∘ T.proj) y₀ := by
    have h : ContMDiffOn 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (e ∘ T.proj)
        (T.neighbourhood ∩ T.proj ⁻¹' e.source) :=
      (contMDiffOn_of_mem_maximalAtlas he).comp (T.contMDiffOn_proj.mono inter_subset_left)
        inter_subset_right
    refine ((contMDiffOn_iff_contDiffOn.mp h).contDiffAt ?_).differentiableAt (by simp)
    refine (T.contMDiffOn_proj.continuousOn.isOpen_inter_preimage T.isOpen_neighbourhood
      e.open_source).mem_nhds ⟨hU,?_⟩
    change T.proj y₀ ∈ e.source
    rwa [hp]
  let Q := fderiv ℝ (e ∘ T.proj) y₀
  have hQD : Q.comp D = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    have hf := T.differentiableAt_embed_symm he hx
    have hfz : (T.embed ∘ e.symm) (e x) = y₀ := congrArg T.embed (e.left_inv hx)
    have hid : (e ∘ T.proj) ∘ (T.embed ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with u hu
      change e (T.proj (T.embed (e.symm u))) = u
      rw [T.proj_embed,e.right_inv hu]
    have hg : DifferentiableAt ℝ (e ∘ T.proj) ((T.embed ∘ e.symm) (e x)) := by rwa [hfz]
    have h := fderiv_comp (e x) hg hf
    rw [hid.fderiv_eq,fderiv_id,hfz] at h
    exact h.symm
  have hsd : DifferentiableAt ℝ T.section' y₀ :=
    (T.contDiffOn_section.contDiffAt (T.isOpen_neighbourhood.mem_nhds hU)).differentiableAt
      (by simp)
  let Ds := fderiv ℝ T.section' y₀
  let F : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    fun y => frameMap (Â (T.proj y)).transpose
  have hF : ContinuousAt F y₀ := by
    have hproj : ContinuousAt T.proj y₀ :=
      (T.contMDiffOn_proj.contMDiffAt (T.isOpen_neighbourhood.mem_nhds hU)).continuousAt
    have hm : Continuous fun B : Matrix (Fin N) (Fin k) ℝ => frameMap B.transpose :=
      continuous_frameMap.comp continuous_id.matrix_transpose
    exact hm.continuousAt.comp (hÂ.comp_of_eq hproj hp)
  have hFy : F y₀ = frameMap A.1.transpose := by
    change frameMap (Â (T.proj y₀)).transpose = _
    rw [hp,hÂx]
  have hsec : HasFDerivAt (fun y => ε⁻¹ • T.section' y) (ε⁻¹ • Ds) y₀ :=
    hsd.hasFDerivAt.const_smul ε⁻¹
  have h2 := hasFDerivAt_clm_apply_of_zero hF hsec (show ε⁻¹ • T.section' y₀ = 0 by
    rw [T.section_embed,smul_zero])
  rw [hFy] at h2
  have h1 : HasFDerivAt (fun y => ρ⁻¹ • (e (T.proj y) - e x)) (ρ⁻¹ • Q) y₀ :=
    (hQd.hasFDerivAt.sub_const (e x)).const_smul ρ⁻¹
  have h3 := (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap.hasFDerivAt.comp y₀ h2
  let L₀ : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    (splitCoordinates hN).symm.toContinuousLinearMap.comp ((ρ⁻¹ • Q).prod
      ((EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearMap.comp
        ((frameMap A.1.transpose).comp (ε⁻¹ • Ds))))
  have hL₀ := (splitCoordinates hN).symm.toContinuousLinearMap.hasFDerivAt.comp y₀ (h1.prodMk h3)
  let QA : Matrix (Fin n) (Fin k) ℝ :=
    LinearMap.toMatrix' (Q.toLinearMap ∘ₗ Matrix.toLin' A.1)
  let B : Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) ℝ :=
    fromBlocks (ρ⁻¹ • 1) (ρ⁻¹ • QA) 0 (ε⁻¹ • 1)
  have hBdet : B.det = (ρ⁻¹)^n * (ε⁻¹)^k := by
    rw [det_fromBlocks_zero₂₁,det_smul,det_smul,det_one,det_one,mul_one,mul_one,
      Fintype.card_fin,Fintype.card_fin]
  have hmat : LinearMap.toMatrix' L₀.toLinearMap * normalMatrix hN D A.1 =
      B.submatrix (splitIndex hN) (splitIndex hN) := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    rw [Matrix.toLin'_apply,Matrix.toLin'_apply,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,
      normalMatrix_mulVec,submatrix_mulVec_equiv]
    set a := w ∘ (splitIndex hN).symm ∘ Sum.inl with ha
    set b := w ∘ (splitIndex hN).symm ∘ Sum.inr with hb
    have hsplit : w ∘ (splitIndex hN).symm = Sum.elim a b := (Sum.elim_comp_inl_inr _).symm
    rw [hsplit,fromBlocks_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr]
    have hPD : T.normalProjection y₀ (TubularEmbedding.toVector (D a)) = 0 := by
      have hr : D a ∈ LinearMap.range (fderiv ℝ T.retraction y₀).toLinearMap := by
        rw [← T.range_chartDerivative he hx]
        exact ⟨a,rfl⟩
      obtain ⟨u,hu⟩ := hr
      have h := T.normalProjection_derivative x (TubularEmbedding.toVector u)
      have e1 : T.derivative y₀ (TubularEmbedding.toVector u) =
          TubularEmbedding.toVector (D a) := by
        change TubularEmbedding.toVector (fderiv ℝ T.retraction y₀
          (TubularEmbedding.toVector.symm (TubularEmbedding.toVector u))) = _
        rw [TubularEmbedding.toVector.symm_apply_apply]
        exact congrArg _ hu
      rwa [e1] at h
    have hPA : T.normalProjection y₀ (TubularEmbedding.toVector (A.1 *ᵥ b)) =
        TubularEmbedding.toVector (A.1 *ᵥ b) := by
      rw [← hA]
      change frameMap A.1 (frameMap A.1.transpose (frameMap A.1 (WithLp.toLp 2 b))) =
        frameMap A.1 (WithLp.toLp 2 b)
      rw [frameProjection_transpose A.2]
    have hDs : Ds (D a + A.1 *ᵥ b) = TubularEmbedding.toVector (A.1 *ᵥ b) := by
      change fderiv ℝ T.section' (T.embed x) (D a + A.1 *ᵥ b) = _
      rw [T.fderiv_section,map_add,map_add,hPD,zero_add,hPA]
    have hfirst : (ρ⁻¹ • Q) (D a + A.1 *ᵥ b) = (ρ⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ a +
        (ρ⁻¹ • QA) *ᵥ b := by
      have h1 : Q (D a) = a := DFunLike.congr_fun hQD a
      have h2 : QA *ᵥ b = Q (A.1 *ᵥ b) := by
        change LinearMap.toMatrix' _ *ᵥ b = _
        rw [LinearMap.toMatrix'_mulVec]
        rfl
      rw [_root_.smul_apply,map_add,h1,smul_mulVec,smul_mulVec,one_mulVec,h2,smul_add]
    have hsecond : (EuclideanSpace.equiv (Fin k) ℝ) (frameMap A.1.transpose
        ((ε⁻¹ • Ds) (D a + A.1 *ᵥ b))) =
        (0 : Matrix (Fin k) (Fin n) ℝ) *ᵥ a + (ε⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ b := by
      rw [_root_.smul_apply,hDs,map_smul,zero_mulVec,zero_add,smul_mulVec,one_mulVec]
      have h : frameMap A.1.transpose (TubularEmbedding.toVector (A.1 *ᵥ b)) = WithLp.toLp 2 b :=
        frameProjection_transpose A.2 (WithLp.toLp 2 b)
      rw [h,map_smul]
      rfl
    change (splitCoordinates hN).symm ((ρ⁻¹ • Q) (D a + A.1 *ᵥ b),
      (EuclideanSpace.equiv (Fin k) ℝ) (frameMap A.1.transpose
        ((ε⁻¹ • Ds) (D a + A.1 *ᵥ b)))) = _
    rw [hfirst,hsecond]
    refine (splitCoordinates hN).symm_apply_eq.mpr ?_
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · change _ = Sum.elim _ _ (splitIndex hN ((splitIndex hN).symm (Sum.inl i)))
      rw [Equiv.apply_symm_apply]
      rfl
    · change _ = Sum.elim _ _ (splitIndex hN ((splitIndex hN).symm (Sum.inr i)))
      rw [Equiv.apply_symm_apply]
      rfl
  have hprod : L₀.det * (normalMatrix hN D A.1).det = (ρ⁻¹)^n * (ε⁻¹)^k := by
    have h := congrArg Matrix.det hmat
    rw [det_mul,det_submatrix_equiv_self,hBdet,LinearMap.det_toMatrix'] at h
    exact h
  have hpos : 0 < L₀.det * (normalMatrix hN D A.1).det := by
    rw [hprod]
    exact mul_pos (pow_pos (inv_pos.mpr hρ) _) (pow_pos (inv_pos.mpr hε) _)
  have hne : L₀.det ≠ 0 := left_ne_zero_of_mul hpos.ne'
  refine ⟨L₀.toContinuousLinearEquivOfDetNeZero hne,?_,hL₀⟩
  change 0 < (s:ℝ) * L₀.det
  have hn : (normalMatrix hN D A.1).det ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h : 0 < ((s:ℝ) * (normalMatrix hN D A.1).det) * (L₀.det * (normalMatrix hN D A.1).det) :=
    mul_pos hsA hpos
  have e2 : ((s:ℝ) * (normalMatrix hN D A.1).det) * (L₀.det * (normalMatrix hN D A.1).det) =
      ((s:ℝ) * L₀.det) * (normalMatrix hN D A.1).det^2 := by ring
  rw [e2] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

namespace ThomSpace

variable {q k : ℕ} {Y : Type} [TopologicalSpace Y]

omit [TopologicalSpace Y] in
theorem norm_vector_of_height_lt {t : ThomSpace q k Y} (ht : height t < 1) :
    ‖vector t‖ = height t := by
  induction t using Quotient.inductionOn with
  | _ a =>
    change ‖vector (mk a)‖ = repHeight a
    change repHeight a < 1 at ht
    have ha : ¬ a.IsBase := by
      intro h
      cases a with
      | inl p => exact ht.ne h
      | inr u => exact lt_irrefl _ ht
    rw [vector_mk_of_not_isBase ha]
    cases a with
    | inl p => exact norm_frameMap p.1.2.1 _
    | inr u => exact (lt_irrefl _ ht).elim

end ThomSpace

theorem boundary_lift_supported {X : Type} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (c : Chains ℤ U (n+1))
    (h : Chains.boundary ℤ n (Chains.push ℤ (Chains.inclusion U) (n+1) c) ∈
      Chains.supportedIn ℤ V n) :
    Chains.boundary ℤ n c ∈ Chains.supportedIn ℤ {u : U | u.1 ∈ V} n := by
  have h1 : Chains.boundary ℤ n (Chains.push ℤ (Chains.inclusion U) (n+1) c) ∈
      Chains.supportedIn ℤ U n := by
    rw [← Chains.push_boundary]
    exact Chains.push_supportedIn ℤ (Chains.inclusion U) (A := univ) (fun x _ => x.2) _
      (Chains.mem_supportedIn_univ _)
  have e : Chains.simplicesIn (U ∩ V) n = Chains.simplicesIn U n ∩ Chains.simplicesIn V n := by
    ext σ₀
    exact ⟨fun h => ⟨fun t => (h t).1,fun t => (h t).2⟩,fun h t => ⟨h.1 t,h.2 t⟩⟩
  have hboth : Chains.boundary ℤ n (Chains.push ℤ (Chains.inclusion U) (n+1) c) ∈
      Chains.supportedIn ℤ (U ∩ V) n := by
    change _ ∈ Finsupp.supported ℤ ℤ _
    rw [e,Finsupp.supported_inter]
    exact ⟨h1,h⟩
  have himage : Chains.inclusion U '' {u : U | u.1 ∈ V} = U ∩ V := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨x,h1⟩,h2,rfl⟩
  rw [← himage,← Chains.map_supportedIn ℤ _ Topology.IsInducing.subtypeVal] at hboth
  obtain ⟨b,hb,hbe⟩ := hboth
  have e2 : b = Chains.boundary ℤ n c := by
    refine Chains.injective_push ℤ (Chains.inclusion U) Subtype.val_injective n ?_
    exact hbe.trans (Chains.push_boundary ..).symm
  exact e2 ▸ hb

theorem transferAt_congruent {m r q : ℕ} (γ₀ : Chains ℤ (UnitDisk (r+2)) (r+2))
    (hγ₀ : Chains.boundary ℤ (r+1) γ₀ ∈ Chains.supportedIn ℤ (UnitDisk.punctured (r+2)) (r+1))
    {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) (S : Set B)
    {a b : Chains ℤ B (m+1)} (h : Congruent S a b) :
    Congruent (PlaneDisk.punctured P ∪ {e : PlaneDisk P | e.1.1 ∈ S})
      (transferAt (m+1) (fiberChains γ₀ (m+1)) P a)
      (transferAt (m+1) (fiberChains γ₀ (m+1)) P b) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨transferAt (m+1+1) (fiberChains γ₀ (m+1+1)) P w,?_⟩
  obtain ⟨z,hz⟩ : ∃ z : Chains ℤ B (m+1), z = a - b - Chains.boundary ℤ (m+1) w := ⟨_,rfl⟩
  rw [← hz] at hw
  have h1 := transfer_boundary_of_fiber (fiberBoundary (q := q) hγ₀ (m+1)) P w
  have h2 := transferAt_supported (m+1) (fiberChains γ₀ (m+1)) P S z hw
  have e : transferAt (m+1) (fiberChains γ₀ (m+1)) P a -
      transferAt (m+1) (fiberChains γ₀ (m+1)) P b -
      Chains.boundary ℤ (r+2+(m+1)) (transferAt (m+1+1) (fiberChains γ₀ (m+1+1)) P w) =
      transferAt (m+1) (fiberChains γ₀ (m+1)) P z -
        (Chains.boundary ℤ (r+2+(m+1)) (transferAt (m+1+1) (fiberChains γ₀ (m+1+1)) P w) -
          transferAt (m+1) (fiberChains γ₀ (m+1)) P (Chains.boundary ℤ (m+1) w)) := by
    rw [hz,map_sub (transferAt (m+1) (fiberChains γ₀ (m+1)) P),
      map_sub (transferAt (m+1) (fiberChains γ₀ (m+1)) P)]
    abel
  refine e ▸ Submodule.sub_mem _ (chains_supportedIn_mono subset_union_right h2)
    (chains_supportedIn_mono subset_union_left h1)

attribute [local instance] ClosedOrientedManifold.charts

structure CollapseData {r : ℕ} (F : FiberClass r) (m : ℕ) where
  cycle : LocalCycle m
  degree : ℤ
  degree_ne : degree ≠ 0
  degree_spec : ∀ h : Chains.boundary ℤ m (Chains.push ℤ (diskEmbed (m+1)) (m+1) cycle.chain) ∈
      Chains.supportedIn ℤ {0}ᶜ m,
    localPointClass 0 (Chains.push ℤ (diskEmbed (m+1)) (m+1) cycle.chain) h =
      degree • (OAI.AlgebraicGeometry.CycleClass.Geometric.RealLocalHomology.Cycles.topIso
        (m+1)).inv (1 : ℤ)
  frame : Frame (r+2+m+1) (r+2)
  dim : r+2+m+1 = (m+1)+(r+2)
  α : ℤ
  β : ℤ
  α_ne : α ≠ 0
  β_ne : β ≠ 0
  relation : Congruent {0}ᶜ (β • simplexCycle (barycenterCoordinates (r+2+m+1)))
    (α • Chains.push ℤ (diskCoordinates dim) (r+2+m+1)
      (fiberModelChain F.chain (constFrame (UnitDisk (m+1)) frame) (m+1) cycle.chain))

theorem nonempty_collapseData {r : ℕ} (F : FiberClass r) (m : ℕ) :
    Nonempty (CollapseData F m) := by
  obtain ⟨ζ⟩ := nonempty_localCycle m
  obtain ⟨a,ha0,ha⟩ := exists_disk_degree ζ
  have hkq : r+2 ≤ r+2+m+1 := by omega
  let E : Frame (r+2+m+1) (r+2) :=
    ⟨(1 : Matrix (Fin (r+2+m+1)) (Fin (r+2+m+1)) ℝ).submatrix id (Fin.castLE hkq),by
      rw [Matrix.transpose_submatrix,Matrix.transpose_one,
        ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.one_mul,
        Matrix.submatrix_one _ (Fin.castLE_injective hkq)]⟩
  have hN : r+2+m+1 = (m+1)+(r+2) := by omega
  let o : UnitDisk (m+1) × UnitDisk (r+2) := (UnitDisk.origin (m+1),UnitDisk.origin (r+2))
  let u₀ : Chains ℤ (UnitDisk (m+1) × UnitDisk (r+2)) (r+2+m+1) :=
    fiberModelChain F.chain (constFrame (UnitDisk (m+1)) E) (m+1) ζ.chain
  have hu₀b : Chains.boundary ℤ (r+2+m) u₀ ∈ Chains.supportedIn ℤ {o}ᶜ (r+2+m) := by
    have h1 := fiberModelChain_boundary F.chain (constFrame (UnitDisk (m+1)) E) F.boundary_mem m ζ.chain
    have h2 := fiberModelChain_supported F.chain (constFrame (UnitDisk (m+1)) E)
      (UnitDisk.punctured (m+1)) m _ ζ.boundary_mem
    have h3 := Submodule.add_mem _
      (chains_supportedIn_mono (show diskPunctured (UnitDisk (m+1)) (r+2) ⊆ {o}ᶜ from
        fun p hp e => hp (congrArg (fun p : UnitDisk (m+1) × UnitDisk (r+2) => p.2.1) e)) h1)
      (chains_supportedIn_mono
        (show {p : UnitDisk (m+1) × UnitDisk (r+2) | p.1 ∈ UnitDisk.punctured (m+1)} ⊆ {o}ᶜ from
          fun p hp e => hp (congrArg (fun p : UnitDisk (m+1) × UnitDisk (r+2) => p.1.1) e)) h2)
    rwa [sub_add_cancel] at h3
  have hu₀ne (j : ℤ) (hj : j ≠ 0) : ¬ Congruent {o}ᶜ (j • u₀) 0 := by
    rintro ⟨w,hw⟩
    rw [sub_zero] at hw
    exact fiberModelChain_nonzero F ζ E j hj w (chains_supportedIn_mono
      (show ({o}ᶜ : Set (UnitDisk (m+1) × UnitDisk (r+2))) ⊆ {p | p.1.1 = 0 ∧ p.2.1 = 0}ᶜ from
        fun p hp e => hp (Prod.ext (Subtype.ext e.1) (Subtype.ext e.2))) hw)
  let J := diskCoordinates (N := r+2+m+1) hN
  have hJ := diskCoordinates_openEmbedding (N := r+2+m+1) hN
  have hJo : J o = 0 := diskCoordinates_origin hN
  have hJmaps : MapsTo J {o}ᶜ {0}ᶜ := fun p hp e => hp (hJ.injective (e.trans hJo.symm))
  have hu'b : Chains.boundary ℤ (r+2+m) (Chains.push ℤ J (r+2+m+1) u₀) ∈
      Chains.supportedIn ℤ {0}ᶜ (r+2+m) := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hJmaps hu₀b
  have hu'ne (j : ℤ) (hj : j ≠ 0) :
      ¬ Congruent {0}ᶜ (j • Chains.push ℤ J (r+2+m+1) u₀) 0 := by
    intro hc'
    rw [← map_zsmul,← hJo] at hc'
    refine hu₀ne j hj (congruent_excision J hJ o _ ?_ hc')
    rw [map_zsmul]
    exact Submodule.smul_of_tower_mem _ j hu₀b
  have hbar := barycenterCoordinates_mem (r+2+m+1)
  obtain ⟨α,β,hβ,hrel⟩ := exists_multiple_punctured (p := r+2+m) (by omega)
    (simplexCycle (barycenterCoordinates (r+2+m+1))) (Chains.push ℤ J (r+2+m+1) u₀)
    (simplexCycle_boundary hbar) hu'b hu'ne
  have hα : α ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hrel
    obtain ⟨v,hv⟩ := hrel
    rw [sub_zero] at hv
    have h1 := rationalChains_supported _ _ hv
    have e : rationalChains _ _ (simplexCycle (barycenterCoordinates (r+2+m+1))) =
        Chains.generator (centeredTail (barycenterCoordinates (r+2+m+1))) := by
      rw [simplexCycle,rationalChains_push,rationalChains_generator,Chains.push_generator,
        ContinuousMap.comp_id]
    rw [map_sub,map_zsmul,rationalChains_boundary,e] at h1
    have h2 := simplexCycle_nontorsion (r+2+m) _ hbar β _ h1 (by
      rw [map_sub,boundary_square,sub_zero,← Int.cast_smul_eq_zsmul ℚ,map_smul])
    exact hβ (Int.cast_eq_zero.mp h2)
  exact ⟨⟨ζ,a,ha0,ha,E,hN,α,β,hα,hβ,hrel⟩⟩

theorem CollapseData.congruent_collapse {m r : ℕ} {F : FiberClass r} (D : CollapseData F m)
    (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] [Nonempty M.space] {Y : Type} [TopologicalSpace Y]
    (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (hN : r+2+m+1 = (m+1)+(r+2))
    {ε : ℝ} (hε : 0 < ε) (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
    (hγ : ∀ x, (γ x).projection = T.normalProjection (T.embed x))
    (c : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ)
    (hc : ∀ x, x ∈ (c x).source)
    (hatlas : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space)
    (hs : ∀ x, IsUnit (s x))
    (hsign : ∀ x z (hz : z ∈ (c x).source), chartSign M (c x) z hz = s x)
    (hγc : ∀ x z, z ∈ (c x).source → ∀ A : Frame (r+2+m+1) (r+2),
      γ z = Quotient.mk (frameSetoid _ _) A →
        0 < (s x : ℝ) * (normalMatrix hN (T.chartDerivative (c x) z) A.1).det)
    (f : C(M.space, Y)) (h : C(Simplex (r+2+m+1), ThomSpace (r+2+m+1) (r+2) Y))
    (O : Set (Fin (r+2+m+1) → ℝ)) (hO : IsOpen O)
    (hOsub : O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood)
    (hOembed : ∀ x, T.embed x ∈ O)
    (hOzero : ∀ y ∈ O, T.section' y = 0 → y ∈ range T.embed)
    (hOheight : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O →
      ThomSpace.height (h (coordinatePoint y)) < 1 ∧
      ThomSpace.vector (h (coordinatePoint y)) = ε⁻¹ • T.section' y.1)
    (hOpoint : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O → h (coordinatePoint y) =
      ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1)))
    (hout : ∀ y : closedCoordinates (r+2+m+1), y.1 ∉ O → h (coordinatePoint y) = ThomSpace.base)
    (z : Chains ℤ M.space (m+1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m+1))
    (hfund : integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass z hz) :
    Congruent {t : ThomSpace (r+2+m+1) (r+2) Y | 0 < ThomSpace.height t}
      (D.β • Chains.generator h)
      ((D.α*D.degree) • Chains.push ℤ (ThomSpace.universalDisk (r+2+m+1) (r+2) Y) (r+2+m+1)
        (transferAt (m+1) (fiberChains F.chain (m+1)) ContinuousMap.fst
          (Chains.push ℤ (γ.prodMk f) (m+1) z))) := by
  obtain ⟨ζ,a,ha0,ha,E,hN,α,β,hα,hβ,hrel⟩ := D
  dsimp only
  let o : UnitDisk (m+1) × UnitDisk (r+2) := (UnitDisk.origin (m+1),UnitDisk.origin (r+2))
  let u₀ : Chains ℤ (UnitDisk (m+1) × UnitDisk (r+2)) (r+2+m+1) :=
    fiberModelChain F.chain (constFrame (UnitDisk (m+1)) E) (m+1) ζ.chain
  have hu₀b : Chains.boundary ℤ (r+2+m) u₀ ∈ Chains.supportedIn ℤ {o}ᶜ (r+2+m) := by
    have h1 := fiberModelChain_boundary F.chain (constFrame (UnitDisk (m+1)) E) F.boundary_mem m ζ.chain
    have h2 := fiberModelChain_supported F.chain (constFrame (UnitDisk (m+1)) E)
      (UnitDisk.punctured (m+1)) m _ ζ.boundary_mem
    have h3 := Submodule.add_mem _
      (chains_supportedIn_mono (show diskPunctured (UnitDisk (m+1)) (r+2) ⊆ {o}ᶜ from
        fun p hp e => hp (congrArg (fun p : UnitDisk (m+1) × UnitDisk (r+2) => p.2.1) e)) h1)
      (chains_supportedIn_mono
        (show {p : UnitDisk (m+1) × UnitDisk (r+2) | p.1 ∈ UnitDisk.punctured (m+1)} ⊆ {o}ᶜ from
          fun p hp e => hp (congrArg (fun p : UnitDisk (m+1) × UnitDisk (r+2) => p.1.1) e)) h2)
    rwa [sub_add_cancel] at h3
  let J := diskCoordinates (N := r+2+m+1) hN
  have hJ := diskCoordinates_openEmbedding (N := r+2+m+1) hN
  have hJo : J o = 0 := diskCoordinates_origin hN
  have hJmaps : MapsTo J {o}ᶜ {0}ᶜ := fun p hp e => hp (hJ.injective (e.trans hJo.symm))
  have hbar := barycenterCoordinates_mem (r+2+m+1)
  have := M.hausdorff
  have := M.compact
  let tail := coordinateTail (r+2+m+1)
  let US : Set (Simplex (r+2+m+1)) := tail ⁻¹' O
  let VS : Set (Simplex (r+2+m+1)) := tail ⁻¹' (range T.embed)ᶜ
  have hUS : IsOpen US := hO.preimage tail.continuous
  have hVS : IsOpen VS :=
    (isCompact_range T.isEmbedding.continuous).isClosed.isOpen_compl.preimage tail.continuous
  have hcover (u : Simplex (r+2+m+1)) : u ∈ US ∪ VS := by
    by_cases hu : tail u ∈ range T.embed
    · obtain ⟨x,hx⟩ := hu
      exact Or.inl (show tail u ∈ O from hx ▸ hOembed x)
    · exact Or.inr hu
  have hbV : SimplexBoundary.boundary (r+2+m+1) ⊆ VS := by
    rintro u hu ⟨x,hx⟩
    exact not_mem_boundary_of_open (hx ▸ (hOsub (hOembed x)).1) hu
  obtain ⟨y,-,hy⟩ := Excision.exists_small_representative (R := ℤ) hUS hVS
    (Chains.generator (ContinuousMap.id (Simplex (r+2+m+1))))
    (Chains.generator_mem_supported fun u => hcover u) (by
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      change Chains.boundary ℤ (r+2+m) (Chains.generator (ContinuousMap.id _)) ∈
        Excision.smallChains ℤ US VS (r+2+m)
      rw [Excision.smallChains_eq_sup]
      exact Submodule.mem_sup_right
        (chains_supportedIn_mono hbV (boundary_generator_identity (r+2+m))))
  rw [Excision.smallChains_eq_sup] at hy
  obtain ⟨aU,haU,aV,haV,haUV⟩ := Submodule.mem_sup.mp hy
  obtain ⟨cU,hcU⟩ := exists_punctured_lift US aU haU
  have hgen : Chains.generator (ContinuousMap.id (Simplex (r+2+m+1))) =
      Chains.boundary ℤ (r+2+m+1) y + aU + aV := by
    rw [add_assoc (Chains.boundary ℤ (r+2+m+1) y),haUV]
    abel
  have haUb : Chains.boundary ℤ (r+2+m) aU ∈ Chains.supportedIn ℤ VS (r+2+m) := by
    have e : aU = Chains.generator (ContinuousMap.id (Simplex (r+2+m+1))) -
        Chains.boundary ℤ (r+2+m+1) y - aV := by
      rw [hgen]
      abel
    rw [e,map_sub,map_sub,boundary_square,sub_zero]
    obtain ⟨aV',haV'⟩ := exists_punctured_lift VS aV haV
    refine Submodule.sub_mem _
      (chains_supportedIn_mono hbV (boundary_generator_identity (r+2+m))) ?_
    rw [← haV',← Chains.push_boundary]
    exact Chains.push_supportedIn ℤ (Chains.inclusion VS) (A := univ) (fun x _ => x.2) _
      (Chains.mem_supportedIn_univ _)
  have hcUb : Chains.boundary ℤ (r+2+m) cU ∈
      Chains.supportedIn ℤ {u : US | u.1 ∈ VS} (r+2+m) :=
    boundary_lift_supported US VS cU (hcU ▸ haUb)
  have htailO (u : US) : tail u.1 ∈ O := u.2
  have htailU (u : US) : tail u.1 ∈ T.neighbourhood := (hOsub (htailO u)).2
  have hpc : Continuous fun u : US => T.proj (tail u.1) :=
    T.contMDiffOn_proj.continuousOn.comp_continuous
      (tail.continuous.comp continuous_subtype_val) htailU
  have hsc : Continuous fun u : US => ε⁻¹ • T.section' (tail u.1) :=
    (T.contDiffOn_section.continuousOn.comp_continuous
      (tail.continuous.comp continuous_subtype_val) htailU).const_smul ε⁻¹
  have hnp (w : Fin (r+2+m+1) → ℝ) (hw : w ∈ T.neighbourhood) :
      T.normalProjection (T.embed (T.proj w)) = T.normalProjection w := by
    unfold TubularEmbedding.normalProjection
    rw [T.retraction_embed,T.embed_proj w hw]
  have hfix (u : US) : (γ (T.proj (tail u.1))).projection (ε⁻¹ • T.section' (tail u.1)) =
      ε⁻¹ • T.section' (tail u.1) := by
    rw [hγ,hnp _ (htailU u),map_smul]
    exact congrArg _ (DFunLike.congr_fun (T.normalProjection_data (tail u.1)).1 _)
  have hlt (u : US) : ‖ε⁻¹ • T.section' (tail u.1)‖ < 1 := by
    have h1 := hOheight ⟨tail u.1,coordinateTail_closed _⟩ (htailO u)
    rw [← h1.2,ThomSpace.norm_vector_of_height_lt h1.1]
    exact h1.1
  let ψ : C(US, PlaneDisk γ) :=
    ⟨fun u => ⟨(T.proj (tail u.1),ε⁻¹ • T.section' (tail u.1)),hfix u,hlt u⟩,
      (hpc.prodMk hsc).subtype_mk _⟩
  let Φ := ThomSpace.bundleMap γ f
  have hΦψ : h.comp (Chains.inclusion US) = Φ.comp ψ := by
    refine ContinuousMap.ext fun u => ?_
    have h1 := hOpoint ⟨tail u.1,coordinateTail_closed _⟩ (htailO u)
    rw [coordinatePoint_tail] at h1
    exact h1
  have hψV : MapsTo ψ {u : US | u.1 ∈ VS} (PlaneDisk.punctured γ) := by
    intro u hu h0
    have h1 : T.section' (tail u.1) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (inv_ne_zero hε.ne')
    exact hu (hOzero _ (htailO u) h1)
  let Tz := transferAt (m+1) (fiberChains F.chain (m+1)) γ z
  let e := β • Chains.push ℤ ψ (r+2+m+1) cU - α • (a • Tz)
  have hz0 : Chains.boundary ℤ m z = 0 := (Complex.mem_cycles_succ ..).mp hz
  have hTzb : Chains.boundary ℤ (r+2+m) Tz ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured γ) (r+2+m) := by
    have h1 := transfer_boundary_of_fiber (fiberBoundary (q := r+2+m+1) F.boundary_mem m) γ z
    rwa [hz0,map_zero,sub_zero] at h1
  have heb : Chains.boundary ℤ (r+2+m) e ∈
      Chains.supportedIn ℤ (PlaneDisk.punctured γ) (r+2+m) := by
    change Chains.boundary ℤ (r+2+m)
      (β • Chains.push ℤ ψ (r+2+m+1) cU - α • (a • Tz)) ∈ _
    rw [map_sub,map_zsmul,map_zsmul,map_zsmul,← Chains.push_boundary]
    exact Submodule.sub_mem _
      (Submodule.smul_of_tower_mem _ β (chains_push_supported ψ hψV hcUb))
      (Submodule.smul_of_tower_mem _ α (Submodule.smul_of_tower_mem _ a hTzb))
  let K : Set (PlaneDisk γ) := (PlaneDisk.punctured γ)ᶜ
  have hK : IsCompact K := by
    let zs : M.space → PlaneDisk γ := fun x => ⟨(x,0),map_zero _,by
      rw [norm_zero]
      exact one_pos⟩
    have hzs : Continuous zs := (continuous_id.prodMk continuous_const).subtype_mk _
    have hr : K = range zs := by
      ext p
      constructor
      · intro hp
        have h0 : p.1.2 = 0 := not_not.mp hp
        exact ⟨p.1.1,Subtype.ext (Prod.ext rfl h0.symm)⟩
      · rintro ⟨x,rfl⟩ h
        exact h rfl
    rw [hr]
    exact isCompact_range hzs
  have hKc : Kᶜ = PlaneDisk.punctured γ := compl_compl _
  have hbundle (x : M.space) := exists_bundle_chart γ (c x) x (hc x)
  have hchart (p : PlaneDisk γ) :
      ∃ θ : UnitDisk (m+1) × UnitDisk (r+2) → PlaneDisk γ,
        Topology.IsOpenEmbedding θ ∧ p ∈ range θ := by
    obtain ⟨ρ,κ,A,Â,hρ,hκ,hκs,hκe,hκ0,hA,-,-⟩ := hbundle p.1.1
    refine ⟨PlaneDisk.lift γ κ ∘ frameInto (γ.comp κ) A hA,
      (lift_openEmbedding γ κ hκ).comp (frameInto_openEmbedding (γ.comp κ) A hA),?_⟩
    have hp : (γ (κ (UnitDisk.origin (m+1)))).projection p.1.2 = p.1.2 := by
      rw [hκ0]
      exact p.2.1
    obtain ⟨v,hv⟩ := frameInto_surjective (γ.comp κ) A hA ⟨(UnitDisk.origin (m+1),p.1.2),hp,p.2.2⟩
    refine ⟨v,?_⟩
    change PlaneDisk.lift γ κ (frameInto (γ.comp κ) A hA v) = p
    rw [hv]
    exact Subtype.ext (Prod.ext hκ0 rfl)
  choose θc hθc hθp using hchart
  let chart (p : PlaneDisk γ) : OpenPartialHomeomorph (PlaneDisk γ) (Fin (r+2+m+1) → ℝ) :=
    haveI : Nonempty (UnitDisk (m+1) × UnitDisk (r+2)) := ⟨o⟩
    ((hθc p).toOpenPartialHomeomorph (θc p)).symm.trans (hJ.toOpenPartialHomeomorph J)
  have hchartsrc (p : PlaneDisk γ) : p ∈ (chart p).source := by
    have : Nonempty (UnitDisk (m+1) × UnitDisk (r+2)) := ⟨o⟩
    refine ⟨?_,trivial⟩
    change p ∈ ((hθc p).toOpenPartialHomeomorph (θc p)).target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact hθp p
  let : ChartedSpace (Fin (r+2+m+1) → ℝ) (PlaneDisk γ) :=
    { atlas := range chart
      chartAt := chart
      mem_chart_source := hchartsrc
      chart_mem_atlas := fun p => ⟨p,rfl⟩ }
  have hpoint : ∀ p ∈ K, ∃ w, e - Chains.boundary ℤ (r+2+m+1) w ∈
      Chains.supportedIn ℤ {p}ᶜ (r+2+m+1) := by
    intro p hp
    have hp0 : p.1.2 = 0 := not_not.mp hp
    obtain ⟨x₀,rfl⟩ : ∃ x : M.space, p.1.1 = x := ⟨_,rfl⟩
    have hsx : chartSign M (c p.1.1) p.1.1 (hc p.1.1) = s p.1.1 := hsign _ _ _
    have hs1 : s p.1.1 = 1 ∨ s p.1.1 = -1 := Int.isUnit_iff.mp (hs _)
    have hss : s p.1.1 * s p.1.1 = 1 := Int.isUnit_mul_self (hs _)
    obtain ⟨ρ,κ,A,Â,hρ,hκ,hκs,hκe,hκ0,hA,hÂ,hÂκ⟩ := hbundle p.1.1
    let θ : C(UnitDisk (m+1) × UnitDisk (r+2), PlaneDisk γ) :=
      (PlaneDisk.lift γ κ).comp (frameInto (γ.comp κ) A hA)
    have hθinj : Function.Injective θ :=
      (lift_openEmbedding γ κ hκ).injective.comp (frameInto_injective (γ.comp κ) A hA)
    have hθo : θ o = p := by
      refine Subtype.ext (Prod.ext hκ0 ?_)
      change frameMap (A (UnitDisk.origin (m+1))).1 0 = p.1.2
      rw [map_zero,hp0]
    have hθmaps : MapsTo θ {o}ᶜ {p}ᶜ := fun u hu h => hu (hθinj (h.trans hθo.symm))
    have hT : Congruent {p}ᶜ (a • Tz) (s p.1.1 • Chains.push ℤ θ (r+2+m+1) u₀) := by
      have h1 := congruent_fundamental M z hz hfund ζ a ha (c p.1.1) p.1.1 (hc _) hρ κ hκ hκs hκe
      rw [hsx] at h1
      have h2 := transferAt_congruent F.chain F.boundary_mem γ {p.1.1}ᶜ h1
      rw [map_zsmul,map_zsmul] at h2
      have h3 : PlaneDisk.punctured γ ∪ {w : PlaneDisk γ | w.1.1 ∈ ({p.1.1}ᶜ : Set M.space)} ⊆
          {p}ᶜ := by
        rintro w (hw | hw) rfl
        · exact hw hp0
        · exact hw rfl
      have h4 : transferAt (m+1) (fiberChains F.chain (m+1)) γ (Chains.push ℤ κ (m+1) ζ.chain) =
          Chains.push ℤ θ (r+2+m+1) (fiberModelChain F.chain A (m+1) ζ.chain) := by
        rw [← transferAt_push,transferAt_model F.chain (γ.comp κ) A hA]
        exact push_push _ _ _ _
      rw [h4] at h2
      have h5 := fiberModelChain_frame_invariant F.chain F.boundary_mem (q := r+2+m+1) (by omega) E A ζ
      exact (h2.mono h3).trans ((h5.push θ hθmaps).zsmul (s p.1.1))
    have hS : Congruent {p}ᶜ (β • Chains.push ℤ ψ (r+2+m+1) cU)
        ((s p.1.1 * α) • Chains.push ℤ θ (r+2+m+1) u₀) := by
      let y₀ := T.embed p.1.1
      have hy₀O : y₀ ∈ O := hOembed _
      have hy₀ : y₀ ∈ openCoordinates (r+2+m+1) := (hOsub hy₀O).1
      let s₀ : Simplex (r+2+m+1) := coordinatePoint ⟨y₀,openCoordinates_subset hy₀⟩
      have hs₀ : tail s₀ = y₀ := rfl
      let sU : US := ⟨s₀,hy₀O⟩
      have hAx : frameProjection (A (UnitDisk.origin (m+1))).1 =
          T.normalProjection (T.embed p.1.1) := by
        rw [← hγ p.1.1]
        have h1 := hA (UnitDisk.origin (m+1))
        rw [hκ0] at h1
        rw [h1]
        rfl
      have hÂx : Â p.1.1 = (A (UnitDisk.origin (m+1))).1 := by
        have h1 := hÂκ (UnitDisk.origin (m+1))
        rwa [hκ0] at h1
      have hsA : 0 < (s p.1.1 : ℝ) * (normalMatrix hN (T.chartDerivative (c p.1.1) p.1.1)
          (A (UnitDisk.origin (m+1))).1).det := by
        refine hγc p.1.1 p.1.1 (hc _) _ ?_
        have h1 := hA (UnitDisk.origin (m+1))
        rwa [hκ0] at h1
      obtain ⟨L,hLs,hLd⟩ := exists_collapse_linear T hN (c p.1.1) (hatlas _) p.1.1 (hc _)
        (A (UnitDisk.origin (m+1))) hAx Â hÂ hÂx hρ hε (s p.1.1) hsA
      let g : (Fin (r+2+m+1) → ℝ) → (Fin (r+2+m+1) → ℝ) := fun w =>
        (splitCoordinates hN).symm (ρ⁻¹ • (c p.1.1 (T.proj w) - c p.1.1 p.1.1),
          (EuclideanSpace.equiv (Fin (r+2)) ℝ) (frameMap (Â (T.proj w)).transpose
            (ε⁻¹ • T.section' w)))
      have hg0 : g y₀ = 0 := by
        have h1 : c p.1.1 (T.proj y₀) - c p.1.1 p.1.1 = 0 := by
          rw [show T.proj y₀ = p.1.1 from T.proj_embed _,sub_self]
        have h2 : ε⁻¹ • T.section' y₀ = 0 := by rw [T.section_embed,smul_zero]
        change (splitCoordinates hN).symm (_,_) = 0
        rw [h1,h2,smul_zero,map_zero,map_zero]
        exact map_zero _
      obtain ⟨δ,hδ,hstraight⟩ := exists_straight_radius (d := r+2+m) g y₀ hg0 L hLd
      let W₀ : Set (Fin (r+2+m+1) → ℝ) :=
        ball y₀ δ ∩ (T.neighbourhood ∩ T.proj ⁻¹' range κ)
      have hW₀ : IsOpen W₀ := isOpen_ball.inter
        (T.contMDiffOn_proj.continuousOn.isOpen_inter_preimage T.isOpen_neighbourhood
          hκ.isOpen_range)
      let W : Set US := {u | tail u.1 ∈ W₀}
      have hW : IsOpen W := hW₀.preimage (tail.continuous.comp continuous_subtype_val)
      have hsW : sU ∈ W := by
        refine ⟨mem_ball_self hδ,T.embed_mem_neighbourhood _,UnitDisk.origin (m+1),?_⟩
        change κ _ = T.proj (T.embed p.1.1)
        rw [hκ0,T.proj_embed]
      have hcUs : Chains.boundary ℤ (r+2+m) cU ∈ Chains.supportedIn ℤ {sU}ᶜ (r+2+m) := by
        refine chains_supportedIn_mono ?_ hcUb
        rintro u hu rfl
        exact hu ⟨p.1.1,rfl⟩
      obtain ⟨q,hq,hqc⟩ := congruent_localize hW sU hsW cU hcUs
      let k : UnitDisk (m+1) ≃ₜ range κ := hκ.isEmbedding.toHomeomorph
      have hWp (u : W) : T.proj (tail u.1.1) ∈ range κ := u.2.2.2
      let χ₁ : W → UnitDisk (m+1) := fun u => k.symm ⟨T.proj (tail u.1.1),hWp u⟩
      have hχ₁ (u : W) : κ (χ₁ u) = T.proj (tail u.1.1) :=
        congrArg Subtype.val (k.apply_symm_apply ⟨_,hWp u⟩)
      have hχ₁c : Continuous χ₁ :=
        k.symm.continuous.comp ((hpc.comp continuous_subtype_val).subtype_mk _)
      have hPfix (u : W) : (framePlane A (χ₁ u)).projection
          (ε⁻¹ • T.section' (tail u.1.1)) = ε⁻¹ • T.section' (tail u.1.1) := by
        have h1 : framePlane A (χ₁ u) = γ (T.proj (tail u.1.1)) := by
          rw [← hχ₁ u]
          exact (hA _).symm
        rw [h1]
        exact hfix u.1
      let χ : C(W, UnitDisk (m+1) × UnitDisk (r+2)) :=
        (frameCoords A).comp ⟨fun u => ⟨(χ₁ u,ε⁻¹ • T.section' (tail u.1.1)),hPfix u,hlt u.1⟩,
          (hχ₁c.prodMk (hsc.comp continuous_subtype_val)).subtype_mk _⟩
      have hθχ : θ.comp χ = ψ.comp (Chains.inclusion W) := by
        refine ContinuousMap.ext fun u => Subtype.ext (Prod.ext (hχ₁ u) ?_)
        change frameMap (A (χ₁ u)).1 (frameMap (A (χ₁ u)).1.transpose
          (ε⁻¹ • T.section' (tail u.1.1))) = ε⁻¹ • T.section' (tail u.1.1)
        exact hPfix u
      have hJχ (u : W) : J (χ u) = g (tail u.1.1) := by
        refine congrArg (splitCoordinates hN).symm (Prod.ext ?_ ?_)
        · change diskEmbed (m+1) (χ₁ u) =
            ρ⁻¹ • (c p.1.1 (T.proj (tail u.1.1)) - c p.1.1 p.1.1)
          rw [← hχ₁ u,hκe,add_sub_cancel_left,inv_smul_smul₀ hρ.ne']
        · change (EuclideanSpace.equiv (Fin (r+2)) ℝ) (frameMap (A (χ₁ u)).1.transpose
              (ε⁻¹ • T.section' (tail u.1.1))) =
            (EuclideanSpace.equiv (Fin (r+2)) ℝ) (frameMap (Â (T.proj (tail u.1.1))).transpose
              (ε⁻¹ • T.section' (tail u.1.1)))
          rw [← hχ₁ u,hÂκ]
      have hψsU : MapsTo ψ {sU}ᶜ {p}ᶜ := by
        intro u hu h0
        refine hu (Subtype.ext (coordinateTail_injective _ ?_))
        have h1 : ε⁻¹ • T.section' (tail u.1) = 0 :=
          (congrArg (fun w : PlaneDisk γ => w.1.2) h0).trans hp0
        have h2 : T.proj (tail u.1) = p.1.1 := congrArg (fun w : PlaneDisk γ => w.1.1) h0
        obtain ⟨x,hx⟩ := hOzero _ (htailO u)
          ((smul_eq_zero.mp h1).resolve_left (inv_ne_zero hε.ne'))
        rw [← hx,T.proj_embed] at h2
        change tail u.1 = y₀
        rw [← hx,h2]
      let GW : C(W, Fin (r+2+m+1) → ℝ) := J.comp χ
      let LW : C(W, Fin (r+2+m+1) → ℝ) :=
        (L : C((Fin (r+2+m+1) → ℝ), (Fin (r+2+m+1) → ℝ))).comp
          ((centeredTail y₀).comp ((Chains.inclusion US).comp (Chains.inclusion W)))
      have htailW : Continuous fun u : W => tail u.1.1 :=
        tail.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
      let H : ContinuousMap.Homotopy GW LW :=
        { toFun := fun w => (1-(w.1:ℝ)) • GW w.2 + (w.1:ℝ) • LW w.2
          continuous_toFun := by
            have ht : Continuous fun w : I × W => (w.1:ℝ) :=
              continuous_subtype_val.comp continuous_fst
            exact ((continuous_const.sub ht).smul (GW.continuous.comp continuous_snd)).add
              (ht.smul (LW.continuous.comp continuous_snd))
          map_zero_left := fun u => by
            change (1-(0:ℝ)) • GW u + (0:ℝ) • LW u = GW u
            rw [sub_zero,one_smul,zero_smul,add_zero]
          map_one_left := fun u => by
            change (1-(1:ℝ)) • GW u + (1:ℝ) • LW u = LW u
            rw [sub_self,zero_smul,one_smul,zero_add] }
      have hH := congruent_of_homotopy H {u : W | u.1 ≠ sU} {0}ᶜ (fun t u hu h0 => by
        have hne : tail u.1.1 ≠ y₀ := fun he =>
          hu (Subtype.ext (coordinateTail_injective _ he))
        refine hstraight (tail u.1.1) u.2.1 hne t ?_
        have h1 : GW u = g (tail u.1.1) := hJχ u
        rw [← h1]
        exact h0) q hq
      let rq := Chains.push ℤ (Chains.inclusion US) (r+2+m+1)
        (Chains.push ℤ (Chains.inclusion W) (r+2+m+1) q)
      have hrq : Congruent {s₀}ᶜ rq (Chains.generator (ContinuousMap.id (Simplex (r+2+m+1)))) := by
        have h1 := hqc.push (Chains.inclusion US) (B := {s₀}ᶜ)
          (show MapsTo (Chains.inclusion US) {sU}ᶜ {s₀}ᶜ from fun u hu h => hu (Subtype.ext h))
        rw [hcU] at h1
        refine h1.trans ⟨-y,?_⟩
        have e1 : aU - Chains.generator (ContinuousMap.id (Simplex (r+2+m+1))) -
            Chains.boundary ℤ (r+2+m+1) (-y) = -aV := by
          rw [hgen,map_neg]
          abel
        rw [e1]
        refine Submodule.neg_mem _ (chains_supportedIn_mono ?_ haV)
        rintro u hu rfl
        exact hu ⟨p.1.1,rfl⟩
      have hmaps0 : MapsTo (centeredTail y₀) {s₀}ᶜ {0}ᶜ := fun u hu h0 =>
        hu (coordinateTail_injective _ (sub_eq_zero.mp h0))
      have hLmaps : MapsTo (L : C((Fin (r+2+m+1) → ℝ), (Fin (r+2+m+1) → ℝ))) {0}ᶜ {0}ᶜ :=
        fun w hw h0 => hw (L.injective (h0.trans (map_zero L).symm))
      have hLq : Chains.push ℤ LW (r+2+m+1) q =
          Chains.push ℤ (L : C((Fin (r+2+m+1) → ℝ), (Fin (r+2+m+1) → ℝ))) (r+2+m+1)
            (Chains.push ℤ (centeredTail y₀) (r+2+m+1) rq) := by
        change _ = Chains.push ℤ _ _ (Chains.push ℤ (centeredTail y₀) _
          (Chains.push ℤ (Chains.inclusion US) _ (Chains.push ℤ (Chains.inclusion W) _ q)))
        rw [push_push,push_push,push_push]
        rfl
      have h1 : Congruent {0}ᶜ (Chains.push ℤ LW (r+2+m+1) q)
          (s p.1.1 • simplexCycle (barycenterCoordinates (r+2+m+1))) := by
        have h2 := (hrq.push (centeredTail y₀) hmaps0).trans
          (simplexCycle_translate hy₀ hbar)
        rw [hLq]
        exact (h2.push _ hLmaps).trans
          (congruent_linear (d := r+2+m) L _ (simplexCycle_boundary hbar) (s p.1.1) hs1 hLs)
      have h3 := hH.symm.trans h1
      have h4 : Congruent {0}ᶜ (β • Chains.push ℤ GW (r+2+m+1) q)
          ((s p.1.1 * α) • Chains.push ℤ J (r+2+m+1) u₀) := by
        have h5 := h3.zsmul β
        rw [smul_comm] at h5
        have h6 := h5.trans (hrel.zsmul (s p.1.1))
        rwa [smul_smul] at h6
      have hχmaps : MapsTo χ {u : W | u.1 ≠ sU} {o}ᶜ := by
        intro u hu h0
        refine hψsU (show u.1 ∈ ({sU}ᶜ : Set US) from hu) ?_
        have h1 := DFunLike.congr_fun hθχ u
        change θ (χ u) = ψ u.1 at h1
        rw [← h1,h0,hθo]
        rfl
      have h7 : Congruent {o}ᶜ (β • Chains.push ℤ χ (r+2+m+1) q) ((s p.1.1 * α) • u₀) := by
        have hb : Chains.boundary ℤ (r+2+m) (β • Chains.push ℤ χ (r+2+m+1) q -
            (s p.1.1 * α) • u₀) ∈ Chains.supportedIn ℤ {o}ᶜ (r+2+m) := by
          rw [map_sub,map_zsmul,map_zsmul,← Chains.push_boundary]
          exact Submodule.sub_mem _
            (Submodule.smul_of_tower_mem _ β (chains_push_supported χ hχmaps hq))
            (Submodule.smul_of_tower_mem _ (s p.1.1 * α) hu₀b)
        have h8 : Congruent {J o}ᶜ (Chains.push ℤ J (r+2+m+1)
            (β • Chains.push ℤ χ (r+2+m+1) q - (s p.1.1 * α) • u₀)) 0 := by
          rw [hJo,map_sub,map_zsmul,map_zsmul,push_push]
          obtain ⟨w,hw⟩ := h4
          exact ⟨w,by rwa [sub_zero]⟩
        obtain ⟨w,hw⟩ := congruent_excision J hJ o _ hb h8
        exact ⟨w,by rwa [sub_zero] at hw⟩
      have h9 := h7.push θ hθmaps
      rw [map_zsmul,map_zsmul,push_push,hθχ,← push_push] at h9
      have h10 := (hqc.push ψ hψsU).zsmul β
      exact h10.symm.trans h9
    have h1 := hT.zsmul α
    have h2 : α • (s p.1.1 • Chains.push ℤ θ (r+2+m+1) u₀) =
        (s p.1.1 * α) • Chains.push ℤ θ (r+2+m+1) u₀ := by
      rw [smul_smul,mul_comm]
    rw [h2] at h1
    obtain ⟨w,hw⟩ := hS.trans h1.symm
    exact ⟨w,hw⟩
  obtain ⟨w,hw⟩ := exists_boundary_of_pointwise (n := r+2+m) K hK e
    (by rw [hKc]; exact heb) hpoint
  rw [hKc] at hw
  let Z : Set (ThomSpace (r+2+m+1) (r+2) Y) := {t | 0 < ThomSpace.height t}
  have hΦe : Congruent Z (Chains.push ℤ Φ (r+2+m+1) e) 0 := by
    have h1 : Congruent (PlaneDisk.punctured γ) e 0 := ⟨w,by rwa [sub_zero]⟩
    have h2 := h1.push Φ (ThomSpace.bundleMap_punctured γ f)
    rwa [map_zero] at h2
  let P : C(OrientedPlane (r+2+m+1) (r+2) × Y, OrientedPlane (r+2+m+1) (r+2)) :=
    ContinuousMap.fst
  let ΦB := ThomSpace.bundleMap P ContinuousMap.snd
  let TB := transferAt (m+1) (fiberChains F.chain (m+1)) P
  have h1 : Chains.push ℤ Φ (r+2+m+1) Tz =
      Chains.push ℤ ΦB (r+2+m+1) (TB (Chains.push ℤ (γ.prodMk f) (m+1) z)) := by
    have h2 := transferAt_push (m+1) (fiberChains F.chain (m+1)) P (γ.prodMk f) z
    refine Eq.trans ?_ (congrArg (Chains.push ℤ ΦB (r+2+m+1)) h2)
    exact (push_push (PlaneDisk.lift P (γ.prodMk f)) ΦB (r+2+m+1) Tz).symm
  have hhgen : Congruent Z (Chains.generator h)
      (Chains.push ℤ Φ (r+2+m+1) (Chains.push ℤ ψ (r+2+m+1) cU)) := by
    have h1 : Chains.push ℤ h (r+2+m+1)
        (Chains.generator (ContinuousMap.id (Simplex (r+2+m+1)))) = Chains.generator h := by
      rw [Chains.push_generator]
      rfl
    have h2 : Chains.push ℤ Φ (r+2+m+1) (Chains.push ℤ ψ (r+2+m+1) cU) =
        Chains.push ℤ h (r+2+m+1) aU := by
      rw [← hcU,push_push,push_push,hΦψ]
    have hVZ : MapsTo h VS Z := by
      intro u hu
      change 0 < ThomSpace.height (h u)
      by_cases huO : tail u ∈ O
      · have h3 := hOheight ⟨tail u,coordinateTail_closed _⟩ huO
        rw [coordinatePoint_tail] at h3
        rw [← ThomSpace.norm_vector_of_height_lt h3.1,h3.2]
        refine norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hε.ne') fun h0 => hu ?_)
        exact hOzero _ huO h0
      · have h3 := hout ⟨tail u,coordinateTail_closed _⟩ huO
        rw [coordinatePoint_tail] at h3
        rw [h3]
        exact one_pos
    refine ⟨Chains.push ℤ h (r+2+m+1+1) y,?_⟩
    rw [h2,← h1,← Chains.push_boundary,← map_sub,← map_sub]
    have e1 : Chains.generator (ContinuousMap.id (Simplex (r+2+m+1))) - aU -
        Chains.boundary ℤ (r+2+m+1) y = aV := by
      rw [hgen]
      abel
    rw [e1]
    exact chains_push_supported h hVZ haV
  refine (hhgen.zsmul β).trans ?_
  obtain ⟨w1,hw1⟩ := hΦe
  have h2 : Chains.push ℤ Φ (r+2+m+1) e =
      β • Chains.push ℤ Φ (r+2+m+1) (Chains.push ℤ ψ (r+2+m+1) cU) -
        (α*a) • Chains.push ℤ ΦB (r+2+m+1) (TB (Chains.push ℤ (γ.prodMk f) (m+1) z)) := by
    change Chains.push ℤ Φ (r+2+m+1) (β • Chains.push ℤ ψ (r+2+m+1) cU - α • (a • Tz)) = _
    rw [map_sub,map_zsmul,map_zsmul,map_zsmul,← h1,mul_smul]
  exact ⟨w1,by rwa [h2,sub_zero] at hw1⟩

theorem smul_sub_mem_of_mem {M : Type*} [AddCommGroup M] [Module ℚ M] (S : Submodule ℚ M)
    {b : ℚ} {g v w c : M} (h : b • g - v - w ∈ S) (hc : c ∈ S) : b • (g - c) - v - w ∈ S := by
  have e : b • (g - c) - v - w = (b • g - v - w) - b • c := by
    rw [smul_sub]
    abel
  rw [e]
  exact S.sub_mem h (S.smul_mem b hc)

theorem CollapseData.collapse_class {m r : ℕ} {F : FiberClass r} (D : CollapseData F m)
    (M : ClosedOrientedManifold.{0} (m+1))
    [IsManifold 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space] [Nonempty M.space] {Y : Type} [TopologicalSpace Y]
    (T : TubularEmbedding M.space (m+1) (r+2+m+1)) (hN : r+2+m+1 = (m+1)+(r+2))
    {ε : ℝ} (hε : 0 < ε) (γ : C(M.space, OrientedPlane (r+2+m+1) (r+2)))
    (hγ : ∀ x, (γ x).projection = T.normalProjection (T.embed x))
    (c : M.space → OpenPartialHomeomorph M.space (Fin (m+1) → ℝ)) (s : M.space → ℤ)
    (hc : ∀ x, x ∈ (c x).source)
    (hatlas : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m+1) → ℝ) ∞ M.space)
    (hs : ∀ x, IsUnit (s x))
    (hsign : ∀ x z (hz : z ∈ (c x).source), chartSign M (c x) z hz = s x)
    (hγc : ∀ x z, z ∈ (c x).source → ∀ A : Frame (r+2+m+1) (r+2),
      γ z = Quotient.mk (frameSetoid _ _) A →
        0 < (s x : ℝ) * (normalMatrix hN (T.chartDerivative (c x) z) A.1).det)
    (f : C(M.space, Y)) (h : C(Simplex (r+2+m+1), ThomSpace (r+2+m+1) (r+2) Y))
    (hbd : ∀ u ∈ SimplexBoundary.boundary (r+2+m+1), h u = ThomSpace.base)
    (O : Set (Fin (r+2+m+1) → ℝ)) (hO : IsOpen O)
    (hOsub : O ⊆ openCoordinates (r+2+m+1) ∩ T.neighbourhood)
    (hOembed : ∀ x, T.embed x ∈ O)
    (hOzero : ∀ y ∈ O, T.section' y = 0 → y ∈ range T.embed)
    (hOheight : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O →
      ThomSpace.height (h (coordinatePoint y)) < 1 ∧
      ThomSpace.vector (h (coordinatePoint y)) = ε⁻¹ • T.section' y.1)
    (hOpoint : ∀ y : closedCoordinates (r+2+m+1), y.1 ∈ O → h (coordinatePoint y) =
      ThomSpace.point (γ (T.proj y.1)) (ε⁻¹ • T.section' y.1) (f (T.proj y.1)))
    (hout : ∀ y : closedCoordinates (r+2+m+1), y.1 ∉ O → h (coordinatePoint y) = ThomSpace.base)
    (z : Chains ℤ M.space (m+1)) (hz : z ∈ (singularComplex ℤ M.space).cycles (m+1))
    (hfund : integralAbsoluteHomologyEquiv M.space (m+1) M.fundamentalClass =
      (singularComplex ℤ M.space).cycleClass z hz) :
    ∃ (hu : Chains.generator h - Chains.generator
          (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
            ThomSpace (r+2+m+1) (r+2) Y)) ∈
          (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)).cycles (r+2+m+1))
      (hz' : Chains.push ℚ (γ.prodMk f) (m+1) (rationalChains _ _ z) ∈
          (singularComplex ℚ (OrientedPlane (r+2+m+1) (r+2) × Y)).cycles (m+1)),
      (D.β : ℚ) • (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)).cycleClass _ hu =
        ((D.α*D.degree : ℤ) : ℚ) • F.thomEquiv (r+2+m+1) Y (m+1)
          ((singularComplex ℚ (OrientedPlane (r+2+m+1) (r+2) × Y)).cycleClass _ hz') := by
  have hface : Chains.boundary ℚ (r+2+m) (Chains.generator h) =
      Chains.boundary ℚ (r+2+m) (Chains.generator
        (ContinuousMap.const (Simplex (r+2+m+1))
          (ThomSpace.base : ThomSpace (r+2+m+1) (r+2) Y))) := by
    rw [Chains.boundary_generator,Chains.boundary_generator]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : h.comp (facet i) = (ContinuousMap.const (Simplex (r+2+m+1))
        (ThomSpace.base : ThomSpace (r+2+m+1) (r+2) Y)).comp (facet i) :=
      ContinuousMap.ext fun t => hbd _ ⟨i,SimplexCone.facet_apply_self i t⟩
    rw [e1]
  have hu : Chains.generator h - Chains.generator
      (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
        ThomSpace (r+2+m+1) (r+2) Y)) ∈
      (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)).cycles (r+2+m+1) := by
    refine (Complex.mem_cycles_succ ..).mpr ?_
    change Chains.boundary ℚ (r+2+m) (Chains.generator h - Chains.generator _) = 0
    rw [map_sub,hface,sub_self]
  have hz' : Chains.push ℚ (γ.prodMk f) (m+1) (rationalChains _ _ z) ∈
      (singularComplex ℚ (OrientedPlane (r+2+m+1) (r+2) × Y)).cycles (m+1) := by
    refine (Complex.mem_cycles_succ ..).mpr ?_
    have hz0 : Chains.boundary ℤ m z = 0 := (Complex.mem_cycles_succ ..).mp hz
    change Chains.boundary ℚ m (Chains.push ℚ (γ.prodMk f) (m+1) (rationalChains _ _ z)) = 0
    rw [← rationalChains_push,← rationalChains_boundary,← Chains.push_boundary,hz0,map_zero,
      map_zero]
  refine ⟨hu,hz',?_⟩
  obtain ⟨w,hw⟩ := D.congruent_collapse M T hN hε γ hγ c s hc hatlas hs hsign hγc f h O hO
    hOsub hOembed hOzero hOheight hOpoint hout z hz hfund
  have h1 := rationalChains_supported _ _ hw
  rw [map_sub,map_sub,map_zsmul,map_zsmul,rationalChains_generator,rationalChains_push,
    show rationalChains (PlaneDisk (ContinuousMap.fst : C(OrientedPlane (r+2+m+1) (r+2) × Y,
        OrientedPlane (r+2+m+1) (r+2)))) (r+2+m+1)
          (transferAt (m+1) (fiberChains F.chain (m+1)) ContinuousMap.fst
            (Chains.push ℤ (γ.prodMk f) (m+1) z)) =
        F.thom ContinuousMap.fst (m+1) (rationalChains _ (m+1)
          (Chains.push ℤ (γ.prodMk f) (m+1) z)) from
      F.rationalChains_transferAt _ _,rationalChains_push,rationalChains_boundary] at h1
  have key : F.thomEquiv (r+2+m+1) Y (m+1)
      ((singularComplex ℚ (OrientedPlane (r+2+m+1) (r+2) × Y)).cycleClass
        (((D.α*D.degree : ℤ) : ℚ) • Chains.push ℚ (γ.prodMk f) (m+1) (rationalChains _ _ z))
        (Submodule.smul_mem _ _ hz')) =
      (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)).cycleClass
        ((D.β : ℚ) • (Chains.generator h - Chains.generator
          (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
            ThomSpace (r+2+m+1) (r+2) Y)))) (Submodule.smul_mem _ _ hu) := by
    refine (F.thomEquiv_eq_iff (m+1) _ (Submodule.smul_mem _ _ hz') _
      (Submodule.smul_mem _ _ hu)).mpr ⟨rationalChains _ _ w,?_⟩
    have hconst : Chains.generator (ContinuousMap.const (Simplex (r+2+m+1))
        (ThomSpace.base : ThomSpace (r+2+m+1) (r+2) Y)) ∈
        Chains.supportedIn ℚ {t | 0 < ThomSpace.height t} (r+2+m+1) :=
      Chains.generator_mem_supported (R := ℚ) fun _ => show (0:ℝ) < 1 from one_pos
    let V : Chains ℚ (ThomSpace (r+2+m+1) (r+2) Y) (r+2+m+1) :=
      Chains.push ℚ (ThomSpace.universalDisk (r+2+m+1) (r+2) Y) (r+2+m+1)
        (F.thom ContinuousMap.fst (m+1)
          (Chains.push ℚ (γ.prodMk f) (m+1) (rationalChains _ _ z)))
    let W : Chains ℚ (ThomSpace (r+2+m+1) (r+2) Y) (r+2+m+1) :=
      Chains.boundary ℚ (r+2+m+1) (rationalChains _ _ w)
    have h2 : (D.β : ℚ) • Chains.generator h - ((D.α*D.degree : ℤ) : ℚ) • V - W ∈
        Chains.supportedIn ℚ {t | 0 < ThomSpace.height t} (r+2+m+1) := by
      rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
      exact h1
    have e : Chains.push ℚ (ThomSpace.universalDisk (r+2+m+1) (r+2) Y) (r+2+m+1)
        (F.thom ContinuousMap.fst (m+1) (((D.α*D.degree : ℤ) : ℚ) •
          Chains.push ℚ (γ.prodMk f) (m+1) (rationalChains _ _ z))) =
        ((D.α*D.degree : ℤ) : ℚ) • V :=
      (congrArg (Chains.push ℚ (ThomSpace.universalDisk (r+2+m+1) (r+2) Y) (r+2+m+1))
        (map_smul (F.thom ContinuousMap.fst (m+1)) _ _)).trans
        (map_smul (Chains.push ℚ (ThomSpace.universalDisk (r+2+m+1) (r+2) Y) (r+2+m+1)) _ _)
    exact (congrArg (fun a => (D.β : ℚ) • (Chains.generator h - Chains.generator
      (ContinuousMap.const (Simplex (r+2+m+1)) (ThomSpace.base :
        ThomSpace (r+2+m+1) (r+2) Y))) - a - W ∈
      Chains.supportedIn ℚ {t | 0 < ThomSpace.height t} (r+2+m+1)) e).mpr
      (smul_sub_mem_of_mem _ h2 hconst)
  have k1 := Complex.cycleClass_smul
    (singularComplex ℚ (OrientedPlane (r+2+m+1) (r+2) × Y)) ((D.α*D.degree : ℤ) : ℚ) hz'
  have k2 := Complex.cycleClass_smul
    (singularComplex ℚ (ThomSpace (r+2+m+1) (r+2) Y)) (D.β : ℚ) hu
  exact k2.symm.trans (key.symm.trans
    ((congrArg (F.thomEquiv (r+2+m+1) Y (m+1)) k1).trans (map_smul _ _ _)))

end Novikov
