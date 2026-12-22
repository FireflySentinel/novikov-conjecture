module

public import Novikov.HomotopySphere.EvenSurgery.FramedExtension

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module unitInterval
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere CompactManifold SurgeryTube Surgery)
open WallSurgery.Normal (ProjectionBundle StableFraming NormalMap SphereDatum
  InImmersionClass sphereToBall appendStab canSurger_iff_inImmersionClass)
open Closing

universe u

theorem exists_framed_surgery_of_tube {n a : ℕ} {V : CompactManifold.{u} (manifoldModel (n + 1))}
    [ConnectedSpace V] (h : a + 1 + (a + 1) = n + 1) (heven : Even (a + 1))
    (hV : IsParallelizable V) (T₀ : SurgeryTube V (a + 2) a) :
    ∃ T : SurgeryTube V (a + 2) a, (∀ z, T.toFun (z, 0) = T₀.toFun (z, 0)) ∧
      ∃ (W : CompactManifold.{u} (manifoldModel (n + 1))) (_ : Surgery T W)
        (η : ProjectionBundle W) (m : ℕ), η.amb = 0 ∧ η.rank = 0 ∧
          Nonempty (StableFraming (manifoldModel (n + 1)) η m) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ξ := nullBundle PUnit.{u + 1} with hξ
  set c : C(V, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit with hc
  obtain ⟨F⟩ := exists_stableFraming_of_isParallelizable (n := n) V hV (ξ.pullback c) rfl rfl
  have amb : ξ.amb = 0 := rfl
  have : IsEmpty (Fin ξ.amb) := by
    rw [amb]
    infer_instance
  have : Unique (Fin ξ.amb → ℝ) := Pi.uniqueOfIsEmpty _
  set P : NormalMap.{u} ξ (n + 1) := ⟨V, c, 0, F⟩ with hP
  have : PathConnectedSpace (HandleSphere (a + 2)) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < a + 2)) 0 zero_le_one)
  let z₀ : HandleSphere (a + 2) := ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.2 (by simp)⟩
  set A : HandleSphere (a + 2) → _ := tubeFrame F T₀ with hA
  have Ac : Continuous A := continuous_tubeFrame F T₀
  set N : ℕ := a + 2 + (a + 1) + (0 + 0) with hN
  let join : (EuclideanSpace ℝ (Fin (a + 2)) × EuclideanSpace ℝ (Fin (a + 1))) ≃L[ℝ]
      (Fin (a + 2 + (a + 1)) → ℝ) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (a + 2) => ℝ).prodCongr
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (a + 1) => ℝ)).trans
      (appendStab (a + 2) (a + 1))
  let dom : ((EuclideanSpace ℝ (Fin (a + 2)) × EuclideanSpace ℝ (Fin (a + 1))) ×
      (Fin ξ.amb → ℝ) × (Fin (0 + 0) → ℝ)) ≃L[ℝ] (Fin N → ℝ) :=
    (join.prodCongr (ContinuousLinearEquiv.uniqueProd ℝ (Fin (0 + 0) → ℝ)
      (Fin ξ.amb → ℝ))).trans (appendStab (a + 2 + (a + 1)) (0 + 0))
  have dims : finrank ℝ ((Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (0 + 1 + 0) → ℝ)) =
      finrank ℝ (Fin N → ℝ) := by
    have rank0 : ξ.rank = 0 := rfl
    simp only [finrank_prod, finrank_fin_fun, rank0]
    omega
  let cod : ((Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (0 + 1 + 0) → ℝ)) ≃L[ℝ]
      (Fin N → ℝ) := ContinuousLinearEquiv.ofFinrankEq dims
  set B : HandleSphere (a + 2) → Matrix (Fin N) (Fin N) ℝ := fun z =>
    LinearMap.toMatrix' (cod.toLinearEquiv.toLinearMap ∘ₗ (A z).toLinearMap ∘ₗ
      dom.symm.toLinearEquiv.toLinearMap) with hB
  have B_apply (z v) : B z *ᵥ v = cod (A z (dom.symm v)) := LinearMap.toMatrix'_mulVec _ _
  have Bc : Continuous B := by
    refine continuous_matrix fun i j => ?_
    have e : (fun z => B z i j) = fun z => cod (A z (dom.symm (Pi.single j 1))) i :=
      funext fun z => by
        rw [← B_apply, mulVec_single_one]
        rfl
    rw [e]
    exact (continuous_apply i).comp (cod.continuous.comp (Ac.clm_apply continuous_const))
  have Bdet (z) : (B z).det ≠ 0 := by
    intro c0
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr c0
    rw [B_apply] at hv
    have zero : A z (dom.symm v) = 0 := cod.injective (hv.trans (map_zero cod).symm)
    have := injective_tubeFrame F T₀ amb z (zero.trans (map_zero (A z)).symm)
    exact v0 (dom.symm.injective (this.trans (map_zero dom.symm).symm))
  set θ : C(HandleSphere (a + 2), Matrix (Fin N) (Fin N) ℝ) :=
    ⟨fun z => (B z₀)⁻¹ * B z, continuous_const.matrix_mul Bc⟩ with hθ
  have θdet (z) : (θ z).det ≠ 0 := by
    change ((B z₀)⁻¹ * B z).det ≠ 0
    rw [det_mul]
    exact mul_ne_zero (isUnit_nonsing_inv_det _ (Bdet z₀).isUnit).ne_zero (Bdet z)
  have θpos (z) : 0 < (θ z).det := by
    have one : (θ z₀).det = 1 := by
      change ((B z₀)⁻¹ * B z₀).det = 1
      rw [nonsing_inv_mul _ (Bdet z₀).isUnit, det_one]
    refine lt_of_not_ge fun le => ?_
    obtain ⟨y, hy⟩ := intermediate_value_univ z z₀ (θ.continuous.matrix_det)
      ⟨le, one ▸ zero_le_one⟩
    exact θdet y hy
  obtain ⟨Q, H₁, H₁0, H₁1, H₁det⟩ := exists_rotation_homotopy_of_det_pos θ θpos
  let ι : Fin (a + 1) → Fin N := fun j => Fin.castAdd (0 + 0) (Fin.natAdd (a + 2) j)
  have ιinj : Injective ι := fun x y e =>
    Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ e)
  set E : Matrix (Fin N) (Fin (a + 1)) ℝ := (1 : Matrix (Fin N) (Fin N) ℝ).submatrix id ι
    with hEdef
  have E_left (v : Fin N → ℝ) : Eᵀ *ᵥ v = v ∘ ι := by
    funext j
    change ∑ i, (1 : Matrix (Fin N) (Fin N) ℝ) i (ι j) * v i = v (ι j)
    simp [one_apply]
  have hE : Eᵀ * E = 1 := by
    ext i j
    change (Eᵀ *ᵥ fun k => E k j) i = _
    rw [E_left]
    change (1 : Matrix (Fin N) (Fin N) ℝ) (ι i) (ι j) = (1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) i j
    simp [one_apply, ιinj.eq_iff]
  obtain ⟨β, βsmooth, ⟨G⟩⟩ := exists_rotation_destabilization (k := a + 1) (by omega) heven E hE Q
  let α : C(HandleSphere (a + 2), Matrix.specialOrthogonalGroup (Fin (a + 1)) ℝ) :=
    ⟨fun z => ⟨(β z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)ᵀ,
      mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_orthogonalGroup_iff' (Fin (a + 1)) ℝ).mpr (by
          rw [transpose_transpose]
          exact (mem_orthogonalGroup_iff (Fin (a + 1)) ℝ).mp
            (mem_specialOrthogonalGroup_iff.mp (β z).2).1), by
          rw [det_transpose]
          exact (mem_specialOrthogonalGroup_iff.mp (β z).2).2⟩⟩,
      (continuous_subtype_val.comp β.continuous).matrix_transpose.subtype_mk _⟩
  have αsmooth : ∀ i j, ContMDiff (𝓡 (a + 1)) 𝓘(ℝ, ℝ) ∞ fun u =>
      (α u : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) i j := fun i j => βsmooth j i
  set T : SurgeryTube V (a + 2) a := fiberTwistTube α αsmooth T₀ with hT
  have core (z) : T.toFun (z, 0) = T₀.toFun (z, 0) := fiberTwistTube_zero α αsmooth T₀ z
  let twistOp (z : HandleSphere (a + 2)) (p : (EuclideanSpace ℝ (Fin (a + 2)) ×
      EuclideanSpace ℝ (Fin (a + 1))) × (Fin ξ.amb → ℝ) × (Fin (0 + 0) → ℝ)) :
      (EuclideanSpace ℝ (Fin (a + 2)) × EuclideanSpace ℝ (Fin (a + 1))) ×
        (Fin ξ.amb → ℝ) × (Fin (0 + 0) → ℝ) :=
    ((p.1.1, fiberAction α z p.1.2), p.2)
  have twisted (z p) : tubeFrame F T z p = A z (twistOp z p) := by
    have d : tubeDifferential T z p.1 = tubeDifferential T₀ z (twistOp z p).1 :=
      mfderiv_fiberTwistTube α αsmooth T₀ z _ _
    have base : ∀ q q' : V, q = q' → ∀ (x : Fin (n + 1) → ℝ) (w : Fin ξ.amb → ℝ)
        (s : Fin 0 → ℝ),
        (show (Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin 0 → ℝ) from F.toFun q (x, w, s)) =
          F.toFun q' (x, w, s) := by
      rintro q _ rfl x w s
      rfl
    have y : (show (Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin 0 → ℝ) from
        F.toFun (T.toFun (z, 0)) (tubeDifferential T z p.1, p.2.1,
          fun i => p.2.2 (Fin.castAdd 0 i))) =
        F.toFun (T₀.toFun (z, 0)) (tubeDifferential T₀ z (twistOp z p).1, p.2.1,
          fun i => p.2.2 (Fin.castAdd 0 i)) := by
      rw [d]
      exact base _ _ (core z) _ _ _
    exact congrArg (fun y : (Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin 0 → ℝ) =>
      (y.1, y.2.1, appendStab (0 + 1) 0
        (appendStab 0 1 (y.2.2, fun _ => ⟪(z : EuclideanSpace ℝ (Fin (a + 2))), p.1.1⟫),
          fun i => p.2.2 (Fin.natAdd 0 i)))) y
  have action (z p) : dom (twistOp z p) =
      rotationExtension E (α z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) *ᵥ dom p := by
    set g : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ := (α z).1 with hg
    have expand : rotationExtension E g *ᵥ dom p =
        dom p + E *ᵥ (g *ᵥ (dom p ∘ ι) - dom p ∘ ι) := by
      unfold rotationExtension
      rw [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, E_left, mulVec_sub]
      abel
    have block (q) : dom q = Fin.append (Fin.append (WithLp.ofLp q.1.1) (WithLp.ofLp q.1.2))
        q.2.2 := by
      change appendStab (a + 2 + (a + 1)) (0 + 0)
        (appendStab (a + 2) (a + 1) (WithLp.ofLp q.1.1, WithLp.ofLp q.1.2), q.2.2) = _
      rw [WallSurgery.Normal.appendStab_apply, WallSurgery.Normal.appendStab_apply]
    have part (q) : dom q ∘ ι = WithLp.ofLp q.1.2 := by
      funext j
      rw [Function.comp_apply, block, Fin.append_left, Fin.append_right]
    have single (v : Fin (a + 1) → ℝ) :
        E *ᵥ v = Fin.append (Fin.append (0 : Fin (a + 2) → ℝ) v) (0 : Fin (0 + 0) → ℝ) := by
      funext i
      change ∑ j, (1 : Matrix (Fin N) (Fin N) ℝ) i (ι j) * v j = _
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i =>
          rw [Fin.append_left, Fin.append_left, Pi.zero_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [one_apply_ne, zero_mul]
          intro e
          have := congrArg Fin.val e
          simp only [ι, Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        | right i =>
          rw [Fin.append_left, Fin.append_right]
          change ∑ j, (1 : Matrix (Fin N) (Fin N) ℝ) (ι i) (ι j) * v j = v i
          simp [one_apply, ιinj.eq_iff]
      | right i => exact absurd i.2 (by omega)
    rw [expand, part, single, block, block]
    funext i
    rw [Pi.add_apply]
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left, Pi.zero_apply, add_zero, twistOp]
      | right i =>
        simp only [Fin.append_left, Fin.append_right, twistOp, Pi.sub_apply]
        change (g *ᵥ WithLp.ofLp p.1.2) i = _
        abel
    | right i => exact absurd i.2 (by omega)
  have B' (z v) : (B z * rotationExtension E (α z : Matrix _ _ ℝ)) *ᵥ v =
      cod (tubeFrame F T z (dom.symm v)) := by
    rw [← mulVec_mulVec, B_apply, twisted]
    congr 2
    apply dom.injective
    rw [dom.apply_symm_apply, action, dom.apply_symm_apply]
  set ext : Matrix.specialOrthogonalGroup (Fin (a + 1)) ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun g => rotationExtension E g.1 with hext
  let h₁ : (ContinuousMap.mk θ θ.continuous).Homotopy
      (⟨fun z => (Q z : Matrix (Fin N) (Fin N) ℝ),
        continuous_subtype_val.comp Q.continuous⟩ : C(_, _)) :=
    { toContinuousMap := H₁
      map_zero_left := H₁0
      map_one_left := H₁1 }
  let h₂ : (⟨fun z => (Q z : Matrix (Fin N) (Fin N) ℝ),
      continuous_subtype_val.comp Q.continuous⟩ : C(HandleSphere (a + 2), _)).Homotopy
      (⟨fun z => rotationExtension E (β z).1,
        continuous_rotationExtension E (continuous_subtype_val.comp β.continuous)⟩ :
          C(_, _)) :=
    { toContinuousMap := ⟨fun p => (G p : Matrix (Fin N) (Fin N) ℝ),
        continuous_subtype_val.comp G.continuous⟩
      map_zero_left := fun x => congrArg Subtype.val (G.apply_zero x)
      map_one_left := fun x => congrArg Subtype.val (G.apply_one x) }
  set K := h₁.trans h₂ with hK
  have Kdet (p) : (K p).det ≠ 0 := by
    have rot : ∀ g : Matrix.specialOrthogonalGroup (Fin N) ℝ,
        (g : Matrix (Fin N) (Fin N) ℝ).det ≠ 0 := fun g => by
      rw [(mem_specialOrthogonalGroup_iff.mp g.2).2]
      exact one_ne_zero
    rw [hK, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact H₁det _
    · exact rot (G _)
  set H : I × HandleSphere (a + 2) → Matrix (Fin N) (Fin N) ℝ := fun p =>
    B z₀ * K p * ext (α p.2) with hH
  have Hc : Continuous H := by
    have e : Continuous fun p : I × HandleSphere (a + 2) => ext (α p.2) :=
      (continuous_subtype_val.comp
        ((rotationExtensionMap E hE).comp α).continuous).comp continuous_snd
    exact (continuous_const.matrix_mul K.continuous).matrix_mul e
  have Hdet (p) : (H p).det ≠ 0 := by
    change (B z₀ * K p * rotationExtension E (α p.2 : Matrix _ _ ℝ)).det ≠ 0
    rw [det_mul, det_mul, det_rotationExtension E hE,
      (mem_specialOrthogonalGroup_iff.mp (α p.2).2).2, mul_one]
    exact mul_ne_zero (Bdet z₀) (Kdet p)
  let Hop : C(I × HandleSphere (a + 2),
      ((EuclideanSpace ℝ (Fin (a + 2)) × EuclideanSpace ℝ (Fin (a + 1))) ×
        (Fin ξ.amb → ℝ) × (Fin (0 + 0) → ℝ)) →L[ℝ]
          (Fin (n + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin (0 + 1 + 0) → ℝ)) :=
    ⟨fun p => (cod.symm : (Fin N → ℝ) →L[ℝ] _) ∘L
        (Matrix.toLin' (H p)).toContinuousLinearMap ∘L
          (dom : _ →L[ℝ] (Fin N → ℝ)), by
      refine continuous_clm_apply.2 fun v => ?_
      exact cod.symm.continuous.comp (Hc.matrix_mulVec continuous_const)⟩
  have Hop_apply (p v) : Hop p v = cod.symm (H p *ᵥ dom v) := rfl
  have H0 (z) : Hop (0, z) = tubeFrame F T z := by
    refine ContinuousLinearMap.ext fun v => ?_
    have e : H (0, z) = B z * rotationExtension E (α z : Matrix _ _ ℝ) := by
      change B z₀ * K (0, z) * rotationExtension E (α z : Matrix _ _ ℝ) = _
      rw [K.apply_zero]
      change B z₀ * ((B z₀)⁻¹ * B z) * _ = _
      rw [← Matrix.mul_assoc (B z₀), mul_nonsing_inv _ (Bdet z₀).isUnit, Matrix.one_mul]
    rw [Hop_apply, e, B', dom.symm_apply_apply, cod.symm_apply_apply]
  have H1 (z) : H (1, z) = B z₀ := by
    change B z₀ * K (1, z) * rotationExtension E (α z : Matrix _ _ ℝ) = _
    rw [K.apply_one]
    change B z₀ * rotationExtension E (β z : Matrix _ _ ℝ) *
      rotationExtension E (α z : Matrix _ _ ℝ) = _
    have cancel : rotationExtension E (β z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) *
        rotationExtension E (α z : Matrix _ _ ℝ) = 1 := by
      have transposed : rotationExtension E (α z : Matrix _ _ ℝ) =
          (rotationExtension E (β z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ))ᵀ := by
        change rotationExtension E (β z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)ᵀ = _
        unfold rotationExtension
        simp only [transpose_add, transpose_sub, transpose_mul, transpose_transpose,
          transpose_one, Matrix.mul_assoc]
      rw [transposed]
      exact mul_eq_one_comm.mp (rotationExtension_orthogonal E hE _
        ((mem_orthogonalGroup_iff' (Fin (a + 1)) ℝ).mp
          (mem_specialOrthogonalGroup_iff.mp (β z).2).1))
    rw [Matrix.mul_assoc, cancel, Matrix.mul_one]
  have H1' (z) : Hop (1, z) = Hop (1, z₀) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [Hop_apply, Hop_apply, H1, H1]
  have bij (p) : Bijective (Hop p) := by
    have inj : Injective (Hop p) := fun v w e => by
      rw [Hop_apply, Hop_apply] at e
      have := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (Hdet p).isUnit)
        (cod.symm.injective e)
      exact dom.injective this
    refine ⟨inj, fun y => ?_⟩
    refine ⟨dom.symm ((H p)⁻¹ *ᵥ cod y), ?_⟩
    rw [Hop_apply, dom.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ (Hdet p).isUnit,
      one_mulVec, cod.symm_apply_apply]
  have framed : WallSurgery.Normal.FramingExtends P.framing T.toFun
      (ContinuousMap.const _ PUnit.unit) :=
    framingExtends_of_homotopy F T amb (Hop (1, z₀)) Hop H0 H1' bij
      (ContinuousMap.const _ PUnit.unit)
  let α₀ : SphereDatum P.map (a + 2) :=
    ⟨⟨fun z => T₀.toFun (z, 0), T₀.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const)⟩, ContinuousMap.const _ PUnit.unit,
      fun _ => rfl⟩
  have homotopic : α₀.Homotopic α₀ :=
    ⟨α₀.sphere.comp ContinuousMap.snd, α₀.disc.comp ContinuousMap.snd, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have htw : InImmersionClass P.framing α₀ T.toFun :=
    ⟨T.isSmoothOpenEmbedding.isLocalDiffeomorph, α₀, homotopic, fun z => (core z).symm, framed⟩
  obtain ⟨P', B₁, s, -⟩ := (canSurger_iff_inImmersionClass P α₀ T).2 htw
  exact ⟨T, core, P'.manifold, s, ξ.pullback P'.map, P'.stab, rfl, rfl, ⟨P'.framing⟩⟩

end Novikov.HomotopySphere.EvenSurgery
