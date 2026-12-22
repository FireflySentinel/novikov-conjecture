module

public import Novikov.StableSmoothing.SmoothingStraightenData
public import Novikov.StableSmoothing.SmoothingExistence

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff unitInterval

namespace Novikov.StableSmoothing

open DiffStructure

variable {k n d : ℕ}

theorem TorusSmoothing.eventually_fiber_exterior {N : GermNormalForm k d} (S : TorusSmoothing N n)
    (x : Fin k → ℝ) (hx : 1/2 < ‖diskCoordinates k x‖) :
    ∀ᶠ z in 𝓝 (x,(0 : Fin d → ℝ)),
      S.fiber z = (Matrix.of (N.matrix ((2:ℝ) • diskCoordinates k z.1)))ᵀ *ᵥ z.2 := by
  have h2 (p : Fin k → ℝ) (hp : 1/2 < ‖diskCoordinates k p‖) :
      1 < ‖(2:ℝ) • diskCoordinates k p‖ := by
    rw [norm_smul,Real.norm_two]
    linarith
  let O : Set (Fin k → ℝ) := {p | 1/2 < ‖diskCoordinates k p‖}
  have hOo : IsOpen O :=
    isOpen_lt continuous_const (continuous_norm.comp (diskCoordinates k).continuous)
  let ι : C(O,Fin k → ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  let g : C(O,exteriorDisk k) := ⟨fun q => ⟨(2:ℝ) • diskCoordinates k q.1,(h2 q.1 q.2).le⟩,
    (((diskCoordinates k).continuous.comp continuous_subtype_val).const_smul (2:ℝ)).subtype_mk _⟩
  have hA : Continuous fun q : O => N.matrix ((2:ℝ) • diskCoordinates k q.1) :=
    N.smooth.continuousOn.comp_continuous
      (((diskCoordinates k).continuous.comp continuous_subtype_val).const_smul (2:ℝ))
      fun q => lt_trans (show (1/2:ℝ) < 1 by norm_num) (h2 q.1 q.2)
  let B : C(O,SquareMatrix d) := ⟨fun q => N.matrix ((2:ℝ) • diskCoordinates k q.1),hA⟩
  have hB (q : O) : Matrix.of (B q) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    N.orthogonal _ (h2 q.1 q.2).le
  have hAt : Continuous fun q : O => Matrix.of.symm (Matrix.of (B q))ᵀ :=
    Continuous.matrix_transpose (A := fun q : O => Matrix.of (B q)) B.continuous
  let Bt : C(O,SquareMatrix d) := ⟨fun q => Matrix.of.symm (Matrix.of (B q))ᵀ,hAt⟩
  have hBt (q : O) : Matrix.of (Bt q) ∈ Matrix.orthogonalGroup (Fin d) ℝ := Unitary.star_mem (hB q)
  have hgB : FiberGerm.changeBase ι (FiberGerm.changeBase (diskCoordinates k) N.rescale.germ) =
      linGerm B (isInvertibleField_of_mem hB) := by
    have e2 : (scaleDisk k 2).comp ((diskCoordinates k).comp ι) =
        (⟨Subtype.val,continuous_subtype_val⟩ : C(exteriorDisk k,DiskSpace k)).comp g := rfl
    change FiberGerm.changeBase ι (FiberGerm.changeBase (diskCoordinates k)
      (FiberGerm.changeBase (scaleDisk k 2) N.germ)) = _
    rw [changeBase_changeBase,changeBase_changeBase,e2,← changeBase_changeBase,N.germ_eq,
      matrixGerm_eq_linGerm,changeBase_linGerm]
    exact linGerm_congr _ _ fun _ => rfl
  have hinv : (linGerm B (isInvertibleField_of_mem hB))⁻¹ =
      linGerm Bt (isInvertibleField_of_mem hBt) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [linGerm_mul]
    refine ((represents_linGerm _ _).congr represents_one fun _ => Eventually.of_forall fun z => ?_)
    change (Matrix.of (B z.1) * (Matrix.of (B z.1))ᵀ) *ᵥ z.2 = z.2
    have h : Matrix.of (B z.1) * (Matrix.of (B z.1))ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hB z.1)
    rw [h,one_mulVec]
  have h3 := S.represents.changeBase ι
  rw [map_inv,hgB,hinv] at h3
  have h4 := h3.eventuallyEq (represents_linGerm Bt _) ⟨x,hx⟩
  have hv : IsOpenEmbedding (Prod.map (Subtype.val : O → Fin k → ℝ) (id : (Fin d → ℝ) → _)) :=
    hOo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have h6 := hv.map_nhds_eq ((⟨x,hx⟩ : O),(0 : Fin d → ℝ))
  change _ = 𝓝 (x,0) at h6
  rw [← h6,eventually_map]
  exact h4

theorem TorusSmoothing.fiber_zero {N : GermNormalForm k d} (S : TorusSmoothing N n)
    (x : Fin k → ℝ) : S.fiber (x,0) = 0 := by
  obtain ⟨e,-,h⟩ := S.represents
  have h1 := (h x).self_of_nhds
  rw [e.zero_apply] at h1
  exact (congrArg Prod.snd h1).symm

theorem TorusSmoothing.smooth_endpoint {N : GermNormalForm k d} (S : TorusSmoothing N n) :
    (((standardTorusStructure k n).prod (euclidean d)).comap (coverEmbedding S.fiber)
        (isOpenEmbedding_coverEmbedding S.isOpenEmbedding_fiber)).Smooth
        (S.structure'.prod (euclidean d)) S.endpoint ∧
      (S.structure'.prod (euclidean d)).Smooth
        (((standardTorusStructure k n).prod (euclidean d)).comap (coverEmbedding S.fiber)
          (isOpenEmbedding_coverEmbedding S.isOpenEmbedding_fiber)) S.endpoint.symm :=
  smooth_of_comap_homeomorph_eq S.endpoint S.comap_endpoint

theorem contDiffOn_conjugate_endpoint {N N' : GermNormalForm k d} (S : TorusSmoothing N n)
    (T : TorusSmoothing N' n) (φ : TorusCover k n ≃ₜ TorusCover k n)
    (hφ : S.structure'.Smooth T.structure' φ)
    (Φ : (TorusCover k n × (Fin d → ℝ)) → (TorusCover k n × (Fin d → ℝ)))
    (hΦ : ∀ q, Φ q = T.endpoint.symm (Prod.map φ id (S.endpoint q))) :
    ContDiffOn ℝ ∞
      (fun q => coverEmbedding T.fiber (Φ (invFun (coverEmbedding (n := n) S.fiber) q)))
      (range (coverEmbedding (n := n) S.fiber)) := by
  let std := standardTorusStructure k n
  let euc := euclidean d
  have hS : IsOpenEmbedding (coverEmbedding (n := n) S.fiber) :=
    isOpenEmbedding_coverEmbedding S.isOpenEmbedding_fiber
  have hT : IsOpenEmbedding (coverEmbedding (n := n) T.fiber) :=
    isOpenEmbedding_coverEmbedding T.isOpenEmbedding_fiber
  have h1 : (std.prod euc).SmoothOn ((std.prod euc).comap (coverEmbedding S.fiber) hS)
      (invFun (coverEmbedding (n := n) S.fiber)) (range (coverEmbedding (n := n) S.fiber)) :=
    (std.prod euc).smoothOn_invFun_comap hS
  have h2 : (S.structure'.prod euc).Smooth (T.structure'.prod euc) (Prod.map φ id) :=
    Smooth.prodMk (hφ.comp (smooth_fst _ _)) (smooth_snd _ _)
  have h3 : ((std.prod euc).comap (coverEmbedding S.fiber) hS).Smooth (std.prod euc)
      (coverEmbedding T.fiber ∘ T.endpoint.symm ∘ Prod.map φ id ∘ S.endpoint) :=
    ((std.prod euc).smooth_comap hT).comp (T.smooth_endpoint.2.comp
      (h2.comp S.smooth_endpoint.1))
  have h4 := smoothOn_comp (h3.smoothOn univ) h1 (mapsTo_univ _ _)
  have h5 : (std.prod euc).SmoothOn (std.prod euc)
      (fun q => coverEmbedding T.fiber (Φ (invFun (coverEmbedding (n := n) S.fiber) q)))
      (range (coverEmbedding (n := n) S.fiber)) :=
    smoothOn_congr h4 fun q _ => congrArg (coverEmbedding T.fiber) (hΦ _)
  exact contDiffOn_of_smoothOn_prod hS.isOpen_range h5

theorem exists_scaled_alexander_isotopy (ψ : TorusCover k n ≃ₜ TorusCover k n) (r : ℝ)
    (hr : 0 < r) (hψ : ∀ z : TorusCover k n, r ≤ ‖z.1‖ → ψ z = z) (B : ℝ)
    (hB : ∀ z, ‖ψ z - z‖ ≤ B) :
    ∃ Ψ : I × TorusCover k n ≃ₜ I × TorusCover k n,
      (∀ z, (Ψ z).1 = z.1) ∧ (∀ z, Ψ (0,z) = (0,z)) ∧ (∀ z, Ψ (1,z) = (1,ψ z)) ∧
      ∀ t z, r ≤ ‖z.1‖ → Ψ (t,z) = (t,z) := by
  let s : TorusCover k n ≃ₜ TorusCover k n := Homeomorph.smulOfNeZero r hr.ne'
  let χ : TorusCover k n ≃ₜ TorusCover k n := s.trans (ψ.trans s.symm)
  have hs (z : TorusCover k n) : s z = r • z := rfl
  have hsi (z : TorusCover k n) : s.symm z = r⁻¹ • z := rfl
  have hχ (z : TorusCover k n) : χ z = r⁻¹ • ψ (r • z) := rfl
  have hnorm (w : Fin k → ℝ) : ‖r • w‖ = r * ‖w‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
  have hid (z : TorusCover k n) (hz : 1 ≤ ‖z.1‖) : χ z = z := by
    have h : r ≤ ‖(r • z).1‖ := by
      change r ≤ ‖r • z.1‖
      rw [hnorm]
      exact le_mul_of_one_le_right hr.le hz
    rw [hχ,hψ _ h,inv_smul_smul₀ hr.ne']
  have hb (z : TorusCover k n) : ‖χ z - z‖ ≤ r⁻¹ * B := by
    have e : χ z - z = r⁻¹ • (ψ (r • z) - r • z) := by
      rw [hχ,smul_sub,inv_smul_smul₀ hr.ne']
    rw [e,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hr.le)
  obtain ⟨Ψ,h1,h0,h2,h3⟩ := exists_alexander_isotopy χ hid _ hb
  let S : I × TorusCover k n ≃ₜ I × TorusCover k n := (Homeomorph.refl I).prodCongr s
  have e (t : I) (z : TorusCover k n) :
      (S.symm.trans (Ψ.trans S)) (t,z) = ((Ψ (t,r⁻¹ • z)).1,r • (Ψ (t,r⁻¹ • z)).2) := rfl
  refine ⟨S.symm.trans (Ψ.trans S),fun z => h1 (z.1,r⁻¹ • z.2),fun z => ?_,fun z => ?_,
    fun t z hz => ?_⟩
  · rw [e,h0]
    exact Prod.ext rfl (smul_inv_smul₀ hr.ne' z)
  · rw [e,h2,hχ,smul_inv_smul₀ hr.ne']
    exact Prod.ext rfl (smul_inv_smul₀ hr.ne' _)
  · have h : 1 ≤ ‖(r⁻¹ • z).1‖ := by
      change 1 ≤ ‖r⁻¹ • z.1‖
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div,le_div_iff₀ hr,
        one_mul]
      exact hz
    rw [e,h3 _ _ h]
    exact Prod.ext rfl (smul_inv_smul₀ hr.ne' z)

theorem exists_relativeSmoothing {N N' : GermNormalForm k d} (S : TorusSmoothing N n)
    (T : TorusSmoothing N' n) (R : ℝ) (ψ : TorusCover k n ≃ₜ TorusCover k n)
    (hψ : ∀ z : TorusCover k n, R ≤ ‖z.1‖ → ψ z = z) (B : ℝ) (hB : ∀ z, ‖ψ z - z‖ ≤ B)
    (h : T.structure'.comap ψ ψ.isOpenEmbedding = S.structure') :
    ∃ P : RelativeSmoothing k n d, P.source = S.fiber ∧ P.target = T.fiber ∧
      P.radius = max R 1 := by
  have hr : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Ψ,Ψ1,Ψ0,Ψe,Ψx⟩ := exists_scaled_alexander_isotopy ψ (max R 1) hr
    (fun z hz => hψ z (le_trans (le_max_left _ _) hz)) B hB
  let V := Fin d → ℝ
  let E : I × (TorusCover k n × V) ≃ₜ (I × TorusCover k n) × V :=
    (Homeomorph.prodAssoc I (TorusCover k n) V).symm
  let Ψh : I × (TorusCover k n × V) ≃ₜ I × (TorusCover k n × V) :=
    E.trans ((Ψ.prodCongr (Homeomorph.refl V)).trans E.symm)
  have hΨh (t : I) (q : TorusCover k n × V) :
      Ψh (t,q) = ((Ψ (t,q.1)).1,((Ψ (t,q.1)).2,q.2)) := rfl
  have Sfst (z) : (S.isotopy z).1 = z.1 := S.isotopy_fst z
  have Tsfst (z) : (T.isotopy.symm z).1 = z.1 := by
    have h := T.isotopy_fst (T.isotopy.symm z)
    rwa [T.isotopy.apply_symm_apply,eq_comm] at h
  have Ψhfst (z) : (Ψh z).1 = z.1 := Ψ1 (z.1,z.2.1)
  let F := S.isotopy.trans (Ψh.trans T.isotopy.symm)
  have F_apply (z) : F z = T.isotopy.symm (Ψh (S.isotopy z)) := rfl
  have Ffst (z) : (F z).1 = z.1 := by
    rw [F_apply,Tsfst,Ψhfst,Sfst]
  have F0 (q) : F (0,q) = (0,q) := by
    have h1 : Ψh (0,q) = (0,q) := by
      rw [hΨh,Ψ0]
    have h2 : T.isotopy.symm (0,q) = (0,q) := T.isotopy.symm_apply_eq.mpr (T.isotopy_zero q).symm
    rw [F_apply,S.isotopy_zero,h1,h2]
  have hsup (x : Fin k → ℝ) (hx : max R 1 < ‖x‖) : 1 < ‖diskCoordinates k x‖ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hx (norm_le_norm_diskCoordinates x))
  have Fx (t : I) (q : TorusCover k n × V) (hq : max R 1 < ‖q.1.1‖) : F (t,q) = (t,q) := by
    have hd : 4/5 ≤ ‖diskCoordinates k q.1.1‖ :=
      le_of_lt (lt_trans (show (4/5:ℝ) < 1 by norm_num) (hsup _ hq))
    have h1 : Ψh (t,q) = (t,q) := by
      rw [hΨh,Ψx t q.1 hq.le]
    have h2 : T.isotopy.symm (t,q) = (t,q) :=
      T.isotopy.symm_apply_eq.mpr (T.isotopy_exterior t q hd).symm
    rw [F_apply,S.isotopy_exterior t q hd,h1,h2]
  let ψh : TorusCover k n × V ≃ₜ TorusCover k n × V := ψ.prodCongr (Homeomorph.refl V)
  let last : TorusCover k n × V ≃ₜ TorusCover k n × V :=
    S.endpoint.trans (ψh.trans T.endpoint.symm)
  have F1 (q) : F (1,q) = (1,last q) := by
    have h1 : Ψh (1,S.endpoint q) = (1,ψh (S.endpoint q)) := by
      rw [hΨh,Ψe]
      rfl
    have h2 : T.isotopy.symm (1,ψh (S.endpoint q)) = (1,last q) := by
      refine T.isotopy.symm_apply_eq.mpr ?_
      rw [T.isotopy_one]
      exact Prod.ext rfl (T.endpoint.apply_symm_apply _).symm
    rw [F_apply,S.isotopy_one,h1,h2]
  obtain ⟨ψs,ψi⟩ := smooth_of_comap_homeomorph_eq ψ h
  have c1 : ContDiffOn ℝ ∞
      (fun q => coverEmbedding T.fiber (last (invFun (coverEmbedding (n := n) S.fiber) q)))
      (range (coverEmbedding (n := n) S.fiber)) :=
    contDiffOn_conjugate_endpoint S T ψ ψs last fun _ => rfl
  have c2 : ContDiffOn ℝ ∞
      (fun q => coverEmbedding S.fiber (last.symm (invFun (coverEmbedding (n := n) T.fiber) q)))
      (range (coverEmbedding (n := n) T.fiber)) :=
    contDiffOn_conjugate_endpoint T S ψ.symm ψi last.symm fun _ => rfl
  let A (x : Fin k → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (N.matrix ((2:ℝ) • diskCoordinates k x))
  let A' (x : Fin k → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of (N'.matrix ((2:ℝ) • diskCoordinates k x))
  let M (x : Fin k → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' ((A' x)ᵀ * A x))
  let Mi (x : Fin k → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' ((A x)ᵀ * A' x))
  have h2 (x : Fin k → ℝ) (hx : max R 1 < ‖x‖) : 1 < ‖(2:ℝ) • diskCoordinates k x‖ := by
    have h := hsup x hx
    rw [norm_smul,Real.norm_two]
    linarith
  have hl : ContDiff ℝ ∞ fun x : Fin k → ℝ => (2:ℝ) • diskCoordinates k x :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.contDiff.const_smul (2:ℝ)
  have hsm (L : GermNormalForm k d) (i j : Fin d) : ContDiffOn ℝ ∞
      (fun x : Fin k → ℝ => L.matrix ((2:ℝ) • diskCoordinates k x) i j) {x | max R 1 < ‖x‖} :=
    contDiffOn_pi.mp (contDiffOn_pi.mp (L.smooth.comp hl.contDiffOn
      fun x hx => lt_trans (show (1/2:ℝ) < 1 by norm_num) (h2 x hx)) i) j
  have hMs (L L' : GermNormalForm k d) (v : Fin d → ℝ) : ContDiffOn ℝ ∞
      (fun x : Fin k → ℝ => ((Matrix.of (L.matrix ((2:ℝ) • diskCoordinates k x)))ᵀ *
        Matrix.of (L'.matrix ((2:ℝ) • diskCoordinates k x))) *ᵥ v) {x | max R 1 < ‖x‖} := by
    refine contDiffOn_pi.mpr fun i => ?_
    change ContDiffOn ℝ ∞ (fun x : Fin k → ℝ => ∑ j,
      (∑ l, L.matrix ((2:ℝ) • diskCoordinates k x) l i *
        L'.matrix ((2:ℝ) • diskCoordinates k x) l j) * v j) {x | max R 1 < ‖x‖}
    exact ContDiffOn.sum fun j _ =>
      (ContDiffOn.sum fun l _ => (hsm L l i).mul (hsm L' l j)).mul contDiffOn_const
  have ho (L : GermNormalForm k d) (x : Fin k → ℝ) (hx : max R 1 < ‖x‖) :
      Matrix.of (L.matrix ((2:ℝ) • diskCoordinates k x)) ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
    L.orthogonal _ (h2 x hx).le
  have hex (x : Fin k → ℝ) (hx : max R 1 < ‖x‖) :
      ∀ᶠ z in 𝓝 (x,(0 : Fin d → ℝ)), T.fiber z = M z.1 (S.fiber z) := by
    have hx' : 1/2 < ‖diskCoordinates k x‖ :=
      lt_trans (show (1/2:ℝ) < 1 by norm_num) (hsup x hx)
    have hU : ∀ᶠ z in 𝓝 (x,(0 : Fin d → ℝ)), max R 1 < ‖z.1‖ :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).mem_nhds hx
    filter_upwards [S.eventually_fiber_exterior x hx',T.eventually_fiber_exterior x hx',hU]
      with z hS hT hz
    change T.fiber z = ((A' z.1)ᵀ * A z.1) *ᵥ S.fiber z
    have h1 : A z.1 * (A z.1)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (ho N z.1 hz)
    rw [hS,hT]
    change (A' z.1)ᵀ *ᵥ z.2 = ((A' z.1)ᵀ * A z.1) *ᵥ ((A z.1)ᵀ *ᵥ z.2)
    rw [mulVec_mulVec,Matrix.mul_assoc,h1,Matrix.mul_one]
  have hMi (x : Fin k → ℝ) (hx : max R 1 < ‖x‖) (v : Fin d → ℝ) : M x (Mi x v) = v := by
    change ((A' x)ᵀ * A x) *ᵥ (((A x)ᵀ * A' x) *ᵥ v) = v
    have h1 : A x * (A x)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (ho N x hx)
    have h3 : (A' x)ᵀ * A' x = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (ho N' x hx)
    rw [mulVec_mulVec,Matrix.mul_assoc,← Matrix.mul_assoc (A x),h1,Matrix.one_mul,h3,one_mulVec]
  exact ⟨
    { source := S.fiber
      target := T.fiber
      isOpenEmbedding_source := S.isOpenEmbedding_fiber
      isOpenEmbedding_target := T.isOpenEmbedding_fiber
      flow := F
      flow_fst := Ffst
      flow_zero := F0
      radius := max R 1
      flow_exterior := Fx
      last := last
      flow_one := F1
      contDiffOn_last := c1
      contDiffOn_last_symm := c2
      matrix := M
      matrixInv := Mi
      contDiffOn_matrix := contDiffOn_clm_apply.mpr fun v => hMs N' N v
      continuousOn_matrixInv := (contDiffOn_clm_apply.mpr fun v => hMs N N' v :
        ContDiffOn ℝ ∞ Mi {x | max R 1 < ‖x‖}).continuousOn
      matrix_matrixInv := hMi
      source_zero := S.fiber_zero
      target_zero := T.fiber_zero
      exterior := hex },rfl,rfl,rfl⟩

end Novikov.StableSmoothing
