module

public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame
public import Novikov.SerreClass.Projection.PlaneSeparation

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Novikov.ThomSpace
open scoped Manifold ContDiff unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ} {M : OrientedHomotopySphere.{u} n}

theorem continuousOn_chartMatrix_single {r q : ℕ}
    (D : GaussDatum (closedModel n) M.space r q)
    {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) :
    ContinuousOn (fun x => D.chartMatrix M φ x) φ.source := by
  have h := continuousOn_chartMatrix (T := Unit) (fun _ => D)
    (D.continuous_toFun.comp continuous_snd) hφ
  have h1 : ContinuousOn (fun x : M.space => ((), x)) φ.source :=
    continuousOn_const.prodMk continuousOn_id
  have h2 : MapsTo (fun x : M.space => ((), x)) φ.source (univ ×ˢ φ.source) :=
    fun x hx => ⟨mem_univ _, hx⟩
  exact h.comp h1 h2

theorem obstructionClass_eq [NeZero n]
    (D : GaussDatum (closedModel n) M.space 3 (2 * n + 6))
    (a : C(OnePoint (Fin n → ℝ), M.space)) :
    obstructionClass M a = freeClass (gaussBase n) ((stableGaussMap D).comp a) :=
  freeClass_eq_of_homotopic ((homotopic_gaussMap_stabilize _ D (NeZero.one_le) (by omega)
    (by omega)).comp (ContinuousMap.Homotopic.refl a))

theorem isSParallelizable_of_obstructionClass_eq_one [NeZero n] (hn : 2 ≤ n)
    (a : ContinuousMap.HomotopyEquiv (OnePoint (Fin n → ℝ)) M.space)
    (h : obstructionClass M a.toFun = 1) : IsSParallelizable M.toCompactManifold := by
  have h1n : 1 ≤ n := by omega
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨D⟩ := nonempty_sphereGaussDatum M
  set γ := stableGaussMap D with hγ
  rw [obstructionClass_eq D] at h
  have hnull := homotopic_const_of_freeClass_eq_one h
  have hconst : ContinuousMap.Homotopic (ContinuousMap.const M.space (gaussBase n)) γ := by
    have h2 := (ContinuousMap.Homotopic.refl γ).comp a.right_inv
    rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc] at h2
    exact (hnull.comp (ContinuousMap.Homotopic.refl a.invFun)).symm.trans h2
  obtain ⟨Γ⟩ := hconst
  set Q := 2 * n + 6 + (2 * n + 6) with hQ
  set k := 3 * n + 9 with hk
  set F := EuclideanSpace ℝ (Fin Q) with hF
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set P : C(I × M.space, F →L[ℝ] F) :=
    ⟨fun p => ContinuousLinearMap.id ℝ F - (Γ p).projection, by
      refine continuous_const.sub (Continuous.comp ?_ Γ.continuous)
      exact continuous_quot_lift _ (continuous_frameProjection.comp continuous_subtype_val)⟩ with hP
  have hproj : ∀ A : Frame Q k, OrientedPlane.projection (Quotient.mk (frameSetoid Q k) A) =
      frameProjection A.1 := fun _ => rfl
  have hframe : ∀ A : Frame Q k, frameProjection A.1 * frameProjection A.1 = frameProjection A.1 := by
    intro A
    unfold frameProjection
    refine ContinuousLinearMap.ext fun v => ?_
    change frameMap A.1 (frameMap A.1.transpose (frameMap A.1 (frameMap A.1.transpose v))) = _
    have e : ∀ w, frameMap A.1.transpose (frameMap A.1 w) = w := by
      intro w
      have h2 := DFunLike.congr_fun (frameMap_mul A.1.transpose A.1) w
      rw [A.2, frameMap_one] at h2
      exact h2.symm
    rw [e]
    rfl
  have hidem : ∀ p, P p * P p = P p := by
    intro p
    have hQ : (Γ p).projection * (Γ p).projection = (Γ p).projection := by
      obtain ⟨A, hA⟩ := Quotient.mk_surjective (Γ p)
      rw [← hA, hproj]
      exact hframe A
    change (1 - (Γ p).projection) * (1 - (Γ p).projection) = 1 - (Γ p).projection
    rw [mul_sub, mul_one, sub_mul, one_mul, hQ, sub_self, sub_zero]
  set L : M.space → (Fin n → ℝ) × (Fin 3 → ℝ) →L[ℝ] F := fun x =>
    ((EuclideanSpace.equiv (Fin Q) ℝ).symm : (Fin Q → ℝ) →L[ℝ] F).comp
      ((D.stabilize (2 * n + 6)).toFun x) with hL
  have hLinj : ∀ x, Injective (L x) := fun x =>
    (EuclideanSpace.equiv (Fin Q) ℝ).symm.injective.comp
      ((D.stabilize (2 * n + 6)).injective x)
  have hnormal : ∀ x v, (γ x).projection (L x v) = 0 := by
    intro x v
    obtain ⟨hφ, hx, -, -⟩ := positiveChart_spec M h1n x
    set B := (D.stabilize (2 * n + 6)).chartMatrix M (positiveChart M h1n x) x with hB
    have hBi := injective_chartMatrix (D.stabilize (2 * n + 6)) hφ hx
    have hsk : n + 3 + k = Q := by omega
    obtain ⟨A, hA⟩ := exists_isOrientedComplement hsk (by omega) hBi
    have e : γ x = Quotient.mk (frameSetoid Q k) A :=
      orientedComplement_eq hsk (by omega) hBi hA
    obtain ⟨w, hw⟩ : ∃ w, (D.stabilize (2 * n + 6)).toFun x v = B *ᵥ w := by
      obtain ⟨w₁, hw₁⟩ : ∃ w₁ : Fin n → ℝ,
          chartInverseDeriv M (positiveChart M h1n x) x w₁ = v.1 := by
        have hi := injective_chartInverseDeriv hφ hx
        exact (LinearMap.injective_iff_surjective
          (f := (chartInverseDeriv M (positiveChart M h1n x) x).toLinearMap)).1 hi v.1
      refine ⟨appendEquiv n 3 (w₁, v.2), ?_⟩
      unfold B GaussDatum.chartMatrix
      rw [LinearMap.toMatrix'_mulVec]
      change _ = (D.stabilize (2 * n + 6)).toFun x
        (chartInverseDeriv M (positiveChart M h1n x) x
          ((appendEquiv n 3).symm (appendEquiv n 3 (w₁, v.2))).1,
          ((appendEquiv n 3).symm (appendEquiv n 3 (w₁, v.2))).2)
      rw [ContinuousLinearEquiv.symm_apply_apply]
      dsimp only
      rw [hw₁]
    have h2 : A.1.transpose *ᵥ (B *ᵥ w) = 0 := by
      have h3 := congrArg Matrix.transpose hA.orthogonal
      rw [transpose_mul, transpose_transpose, transpose_zero] at h3
      rw [mulVec_mulVec, h3, zero_mulVec]
    rw [e, hproj]
    change frameMap A.1 (frameMap A.1.transpose (L x v)) = 0
    have h4 : frameMap A.1.transpose (L x v) = 0 := by
      change WithLp.toLp 2 (A.1.transpose *ᵥ ((D.stabilize (2 * n + 6)).toFun x v)) = 0
      rw [hw, h2]
      rfl
    rw [h4, map_zero]
  have hfr : Framed.HasFrame (EuclideanSpace ℝ (Fin (n + 3))) fun x => P (1, x) := by
    refine Framed.HasFrame.of_homotopy P hidem ?_
    have e0 : (fun x : M.space => P (0, x)) =
        fun _ => ContinuousLinearMap.id ℝ F - (gaussBase n).projection := funext fun x => by
      change ContinuousLinearMap.id ℝ F - (Γ (0, x)).projection = _
      rw [Γ.apply_zero]
      rfl
    rw [e0]
    set S : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - (gaussBase n).projection with hS
    obtain ⟨A, hA⟩ := Quotient.mk_surjective (gaussBase n)
    have hrange : finrank ℝ (LinearMap.range S.toLinearMap) = n + 3 := by
      have hAi : Injective (frameMap A.1) := by
        intro v w hvw
        have h2 := congrArg (frameMap A.1.transpose) hvw
        have e : ∀ z, frameMap A.1.transpose (frameMap A.1 z) = z := by
          intro z
          have h3 := DFunLike.congr_fun (frameMap_mul A.1.transpose A.1) z
          rw [A.2, frameMap_one] at h3
          exact h3.symm
        rwa [e, e] at h2
      have hker : LinearMap.ker S.toLinearMap =
          LinearMap.range (frameMap A.1).toLinearMap := by
        ext v
        rw [LinearMap.mem_ker]
        change v - (gaussBase n).projection v = 0 ↔ _
        rw [← hA, hproj, sub_eq_zero]
        constructor
        · intro hv
          exact ⟨frameMap A.1.transpose v, hv.symm⟩
        · rintro ⟨z, rfl⟩
          have e : frameMap A.1.transpose (frameMap A.1 z) = z := by
            have h3 := DFunLike.congr_fun (frameMap_mul A.1.transpose A.1) z
            rw [A.2, frameMap_one] at h3
            exact h3.symm
          change frameMap A.1 z = frameMap A.1 (frameMap A.1.transpose (frameMap A.1 z))
          rw [e]
      have h2 := S.toLinearMap.finrank_range_add_finrank_ker
      rw [hker, LinearMap.finrank_range_of_inj
        (show Injective (frameMap A.1).toLinearMap from hAi), finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin] at h2
      omega
    let e : EuclideanSpace ℝ (Fin (n + 3)) ≃L[ℝ] LinearMap.range S.toLinearMap :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hrange])
    refine ⟨fun _ => (LinearMap.range S.toLinearMap).subtypeL.comp
      (e : EuclideanSpace ℝ (Fin (n + 3)) →L[ℝ] LinearMap.range S.toLinearMap),
      continuous_const, fun _ => Subtype.val_injective.comp e.injective, fun _ => ?_⟩
    change range (Subtype.val ∘ e) = range S
    rw [e.surjective.range_comp, Subtype.range_coe_subtype]
    rfl
  obtain ⟨C, hC⟩ := hfr
  have hP1 : ∀ x, P (1, x) = ContinuousLinearMap.id ℝ F - (γ x).projection := fun x => by
    change ContinuousLinearMap.id ℝ F - (Γ (1, x)).projection = _
    rw [Γ.apply_one]
  have hLP : ∀ x v, P (1, x) (L x v) = L x v := by
    intro x v
    rw [hP1]
    change L x v - (γ x).projection (L x v) = L x v
    rw [hnormal, sub_zero]
  have hCrange : ∀ x, LinearMap.range (C x).toLinearMap = LinearMap.range (L x).toLinearMap := by
    intro x
    have hsub : LinearMap.range (L x).toLinearMap ≤ LinearMap.range (C x).toLinearMap := by
      rintro _ ⟨v, rfl⟩
      have h2 : L x v ∈ range (C x) := by
        rw [hC.range_eq x]
        exact ⟨L x v, hLP x v⟩
      exact h2
    refine (Submodule.eq_of_le_of_finrank_eq hsub ?_).symm
    rw [LinearMap.finrank_range_of_inj (show Injective (L x).toLinearMap from hLinj x),
      LinearMap.finrank_range_of_inj (show Injective (C x).toLinearMap from hC.injective x),
      finrank_euclideanSpace_fin, finrank_prod, finrank_fin_fun, finrank_fin_fun]
  set two : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i with htwo
  set one : ℝ →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0 with hone
  have htwoi : Injective two := by
    intro a b hab
    funext j
    exact congrFun hab j.succ
  have hsum : ∀ w : Fin 3 → ℝ, one (w 0) + two (fun j => w j.succ) = w := by
    intro w
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (if (0 : Fin 3) = 0 then ContinuousLinearMap.id ℝ ℝ else 0) (w 0) + 0 = w 0
      rw [ite_eq_left rfl, add_zero]
      rfl
    · change (if j.succ = 0 then ContinuousLinearMap.id ℝ ℝ else 0) (w 0) + w j.succ = w j.succ
      rw [ite_eq_right (Fin.succ_ne_zero j)]
      exact zero_add _
  set m2 : M.space → EuclideanSpace ℝ (Fin 2) →L[ℝ] F := fun x =>
    (L x).comp ((ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin 3 → ℝ)).comp
      (two.comp (EuclideanSpace.equiv (Fin 2) ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))))
    with hm2
  have hm2i : ∀ x, Injective (m2 x) := by
    intro x c d hcd
    have h2 := hLinj x hcd
    exact (EuclideanSpace.equiv (Fin 2) ℝ).injective (htwoi (Prod.mk.inj h2).2)
  have hLc : ∀ w : Fin 3 → ℝ, Continuous fun x => L x (0, w) := by
    intro w
    have hz : Continuous fun x : M.space =>
        ((⟨x, 0⟩ : TangentBundle (closedModel n) M.space), w) :=
      (Bundle.contMDiff_zeroSection (IB := closedModel n) (F := Fin n → ℝ) (n := ∞) ℝ
        (TangentSpace (closedModel n) : M.space → Type _)).continuous.prodMk continuous_const
    exact ((EuclideanSpace.equiv (Fin Q) ℝ).symm.continuous.comp
      ((D.stabilize (2 * n + 6)).continuous_toFun.comp hz))
  have hm2c : Continuous m2 := by
    refine continuous_clm_apply.2 fun c => ?_
    exact hLc (two (EuclideanSpace.equiv (Fin 2) ℝ c))
  set R : M.space → F →L[ℝ] F := fun x => (m2 x).comp (Framed.leftInverseMap (m2 x)) with hR
  have hRc : Continuous R := by
    refine hm2c.clm_comp ?_
    rw [← continuousOn_univ]
    exact Framed.continuousOn_leftInverseMap hm2c.continuousOn fun x _ => hm2i x
  have hRstar : ∀ x, R x = (LinearMap.range (m2 x).toLinearMap).starProjection := fun x =>
    (Framed.starProjection_range_eq (hm2i x)).symm
  set pr : M.space → F →L[ℝ] F := fun x => P (1, x) - R x with hpr_
  have hm2range : ∀ x c, P (1, x) (m2 x c) = m2 x c := fun x c => hLP x _
  have hRm : ∀ x c, R x (m2 x c) = m2 x c := by
    intro x c
    change m2 x (Framed.leftInverseMap (m2 x) (m2 x c)) = m2 x c
    rw [Framed.leftInverseMap_apply_self (hm2i x)]
  have hPR : ∀ x u, P (1, x) (R x u) = R x u := fun x u => hm2range x _
  have hRP : ∀ x u, R x (P (1, x) u) = R x u := by
    intro x u
    rw [hRstar, hP1]
    change (LinearMap.range (m2 x).toLinearMap).starProjection (u - (γ x).projection u) = _
    rw [map_sub, sub_eq_self]
    refine (LinearMap.range (m2 x).toLinearMap).starProjection_apply_eq_zero_iff.2 ?_
    refine (Submodule.mem_orthogonal _ _).2 ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨A, hA⟩ := Quotient.mk_surjective (γ x)
    have h2 : (γ x).projection (m2 x c) = 0 := hnormal x _
    rw [← hA, hproj] at h2 ⊢
    have hsym : ∀ y z : F, inner ℝ y (frameProjection A.1 z) =
        inner ℝ (frameProjection A.1 y) z := by
      intro y z
      have hadj : ContinuousLinearMap.adjoint (frameMap A.1) = frameMap A.1.transpose := by
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 (fun v w => ?_) |>.symm
        change inner ℝ (Matrix.toEuclideanLin A.1.transpose v) w =
          inner ℝ v (Matrix.toEuclideanLin A.1 w)
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          LinearMap.adjoint_inner_left]
      change inner ℝ y (frameMap A.1 (frameMap A.1.transpose z)) =
        inner ℝ (frameMap A.1 (frameMap A.1.transpose y)) z
      rw [← hadj, ← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right]
    rw [hsym]
    change inner ℝ (frameProjection A.1 (m2 x c)) u = 0
    rw [h2, inner_zero_left]
  have hpr_idem : ∀ x, pr x * pr x = pr x := by
    intro x
    refine ContinuousLinearMap.ext fun u => ?_
    have hPP : P (1, x) (P (1, x) u) = P (1, x) u := DFunLike.congr_fun (hidem (1, x)) u
    have hRR : R x (R x u) = R x u := hRm x _
    change P (1, x) (P (1, x) u - R x u) - R x (P (1, x) u - R x u) = P (1, x) u - R x u
    rw [map_sub, map_sub, hPP, hPR, hRP, hRR, sub_self, sub_zero]
  have hpr_c : Continuous pr :=
    (P.continuous.comp (continuous_const.prodMk continuous_id)).sub hRc
  set dfr : M.space → EuclideanSpace ℝ (Fin (n + 3)) →L[ℝ] F × EuclideanSpace ℝ (Fin 2) :=
    fun x => ((pr x).comp (C x)).prod
      ((Framed.leftInverseMap (m2 x)).comp ((R x).comp (C x))) with hdfr
  have hCP : ∀ x y, P (1, x) (C x y) = C x y := by
    intro x y
    have h2 : C x y ∈ range (L x) := by
      have h3 : C x y ∈ LinearMap.range (C x).toLinearMap := ⟨y, rfl⟩
      rw [hCrange] at h3
      exact h3
    obtain ⟨v, hv⟩ := h2
    rw [← hv, hLP]
  have hpr_m : ∀ x c, pr x (m2 x c) = 0 := fun x c => by
    change P (1, x) (m2 x c) - R x (m2 x c) = 0
    rw [hm2range, hRm, sub_self]
  have hfr2 : Framed.HasFrame (EuclideanSpace ℝ (Fin (n + 3))) fun x => (pr x).prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    have hLIc : Continuous fun x => Framed.leftInverseMap (m2 x) := by
      rw [← continuousOn_univ]
      exact Framed.continuousOn_leftInverseMap hm2c.continuousOn fun x _ => hm2i x
    refine ⟨dfr, ?_, fun x => ?_, fun x => ?_⟩
    · exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        ((hpr_c.clm_comp hC.continuous).prodMk (hLIc.clm_comp (hRc.clm_comp hC.continuous)))
    · refine (injective_iff_map_eq_zero (dfr x)).2 fun y hy => ?_
      obtain ⟨h2, h3⟩ := Prod.mk.inj hy
      change pr x (C x y) = 0 at h2
      change Framed.leftInverseMap (m2 x) (R x (C x y)) = 0 at h3
      have h4 : R x (C x y) = 0 := by
        have h5 : R x (R x (C x y)) = R x (C x y) := hRm x _
        rw [← h5]
        change m2 x (Framed.leftInverseMap (m2 x) (R x (C x y))) = 0
        rw [h3, map_zero]
      change P (1, x) (C x y) - R x (C x y) = 0 at h2
      rw [hCP, h4, sub_zero] at h2
      exact hC.injective x (h2.trans (map_zero _).symm)
    · apply Subset.antisymm
      · rintro _ ⟨y, rfl⟩
        refine ⟨((dfr x y).1, (dfr x y).2), Prod.ext ?_ rfl⟩
        exact DFunLike.congr_fun (hpr_idem x) (C x y)
      · rintro _ ⟨⟨u, c⟩, rfl⟩
        have h2 : pr x u + m2 x c ∈ range (C x) := by
          rw [hC.range_eq x]
          refine ⟨pr x u + m2 x c, ?_⟩
          change P (1, x) (pr x u + m2 x c) = pr x u + m2 x c
          have h3 : P (1, x) (pr x u) = pr x u := by
            change P (1, x) (P (1, x) u - R x u) = P (1, x) u - R x u
            rw [map_sub, hPR, show P (1, x) (P (1, x) u) = P (1, x) u from
              DFunLike.congr_fun (hidem (1, x)) u]
          rw [map_add, h3, hm2range]
        obtain ⟨y, hy⟩ := h2
        have h4 : pr x (C x y) = pr x u := by
          rw [hy, map_add, hpr_m, add_zero]
          exact DFunLike.congr_fun (hpr_idem x) u
        have h5 : R x (C x y) = m2 x c := by
          have h6 : R x (C x y) = C x y - pr x (C x y) := by
            change R x (C x y) = C x y - (P (1, x) (C x y) - R x (C x y))
            rw [hCP, sub_sub_cancel]
          rw [h6, h4, hy, add_sub_cancel_left]
        refine ⟨y, Prod.ext h4 ?_⟩
        change Framed.leftInverseMap (m2 x) (R x (C x y)) = c
        rw [h5, Framed.leftInverseMap_apply_self (hm2i x)]
  have hfr3 : Framed.HasFrame (EuclideanSpace ℝ (Fin (n + 1))) pr := by
    refine Framed.hasFrame_of_hasFrame_prod_euclidean (closedModel n) (k := n + 1)
      (by rw [finrank_fin_fun]; omega) 2 pr hpr_idem ?_
    exact hfr2
  obtain ⟨E, hE⟩ := hfr3
  set emb : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ) × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap one with hemb
  set split : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin n → ℝ) × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_fin_fun, finrank_self]) with hsplit
  set LE : M.space → F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    Framed.leftInverseMap (E x) with hLE
  have hLEc : Continuous LE := by
    rw [← continuousOn_univ]
    exact Framed.continuousOn_leftInverseMap hE.continuous.continuousOn fun x _ => hE.injective x
  have hELE : ∀ x u, u ∈ range (pr x) → E x (LE x u) = u := by
    intro x u hu
    have h2 : u ∈ range (E x) := by
      rw [hE.range_eq x]
      exact hu
    obtain ⟨y, hy⟩ := h2
    rw [← hy, hLE]
    dsimp only
    rw [Framed.leftInverseMap_apply_self (hE.injective x)]
  have hpr_E : ∀ x y, pr x (E x y) = E x y := by
    intro x y
    have h2 : E x y ∈ range (pr x) := hE.range_eq x ▸ mem_range_self y
    obtain ⟨w, hw⟩ := h2
    rw [← hw]
    exact DFunLike.congr_fun (hpr_idem x) w
  have hdecomp : ∀ x (v : Fin n → ℝ) (w : Fin 3 → ℝ),
      pr x (L x (v, w)) = pr x (L x (emb (v, w 0))) := by
    intro x v w
    have e : (v, w) = emb (v, w 0) + ((0 : Fin n → ℝ), two fun j => w j.succ) := by
      refine Prod.ext (add_zero v).symm ?_
      exact (hsum w).symm
    conv_lhs => rw [e]
    rw [map_add, map_add]
    have h2 : L x ((0 : Fin n → ℝ), two fun j => w j.succ) =
        m2 x ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun j => w j.succ) := by
      change _ = L x (0, two (EuclideanSpace.equiv (Fin 2) ℝ
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun j => w j.succ)))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [h2, hpr_m, add_zero]
  have hkey : ∀ x (z z' : (Fin n → ℝ) × ℝ), pr x (L x (emb z)) = pr x (L x (emb z')) → z = z' := by
    intro x z z' hz
    have h2 : pr x (L x (emb (z - z'))) = 0 := by rw [map_sub, map_sub, map_sub, hz, sub_self]
    have h3 : L x (emb (z - z')) = R x (L x (emb (z - z'))) := by
      change P (1, x) (L x (emb (z - z'))) - R x (L x (emb (z - z'))) = 0 at h2
      rwa [hLP, sub_eq_zero] at h2
    set c := Framed.leftInverseMap (m2 x) (L x (emb (z - z'))) with hc
    have h4 : L x (emb (z - z')) =
        L x (0, two (EuclideanSpace.equiv (Fin 2) ℝ c)) := h3
    have h5 := hLinj x h4
    obtain ⟨h6, h7⟩ := Prod.mk.inj h5
    have h8 : (z - z').2 = 0 := by
      have h9 := congrFun h7 0
      change (if (0 : Fin 3) = 0 then ContinuousLinearMap.id ℝ ℝ else 0) (z - z').2 = 0 at h9
      rwa [ite_eq_left rfl] at h9
    have h10 : z - z' = 0 := Prod.ext h6 h8
    exact sub_eq_zero.1 h10
  have hsurj : ∀ x (y : EuclideanSpace ℝ (Fin (n + 1))),
      ∃ z : (Fin n → ℝ) × ℝ, pr x (L x (emb z)) = E x y := by
    intro x y
    have h2 : E x y ∈ range (L x) := by
      have h3 : P (1, x) (E x y) = E x y := by
        rw [← hpr_E x y]
        change P (1, x) (P (1, x) (E x y) - R x (E x y)) = P (1, x) (E x y) - R x (E x y)
        rw [map_sub, hPR, show P (1, x) (P (1, x) (E x y)) = P (1, x) (E x y) from
          DFunLike.congr_fun (hidem (1, x)) _]
      have h4 : E x y ∈ range (C x) := by
        rw [hC.range_eq x]
        exact ⟨E x y, h3⟩
      have h5 : E x y ∈ LinearMap.range (C x).toLinearMap := h4
      rw [hCrange] at h5
      exact h5
    obtain ⟨⟨v, w⟩, hvw⟩ := h2
    exact ⟨(v, w 0), by rw [← hdecomp, hvw, hpr_E]⟩
  set fw : TangentBundle (closedModel n) M.space × ℝ → M.space × ((Fin n → ℝ) × ℝ) := fun p =>
    (p.1.proj, split (LE p.1.proj (pr p.1.proj (L p.1.proj (emb (p.1.2, p.2)))))) with hfw
  choose bz hbz using hsurj
  set bw : M.space × ((Fin n → ℝ) × ℝ) → TangentBundle (closedModel n) M.space × ℝ := fun p =>
    (⟨p.1, (bz p.1 (split.symm p.2)).1⟩, (bz p.1 (split.symm p.2)).2) with hbw
  have hfwbw : ∀ p, fw (bw p) = p := by
    rintro ⟨x, y⟩
    refine Prod.ext rfl ?_
    change split (LE x (pr x (L x (emb (bz x (split.symm y)))))) = y
    rw [hbz, hLE]
    dsimp only
    rw [Framed.leftInverseMap_apply_self (hE.injective x), ContinuousLinearEquiv.apply_symm_apply]
  have hbwfw : ∀ p, bw (fw p) = p := by
    rintro ⟨⟨x, v⟩, t⟩
    have h2 : bz x (split.symm (split (LE x (pr x (L x (emb (v, t))))))) = (v, t) := by
      refine hkey x _ _ ?_
      rw [hbz, ContinuousLinearEquiv.symm_apply_apply]
      exact hELE x _ (mem_range_self _)
    change ((⟨x, (bz x (split.symm (split (LE x (pr x (L x (emb (v, t)))))))).1⟩ :
        TangentBundle (closedModel n) M.space),
      (bz x (split.symm (split (LE x (pr x (L x (emb (v, t)))))))).2) = (⟨x, v⟩, t)
    rw [h2]
  have hfwc : Continuous fw := by
    have hpr : Continuous fun v : TangentBundle (closedModel n) M.space => v.proj :=
      FiberBundle.continuous_proj (Fin n → ℝ) (TangentSpace (closedModel n))
    have hLv : Continuous fun p : TangentBundle (closedModel n) M.space × ℝ =>
        L p.1.proj (emb (p.1.2, p.2)) := by
      have hw : Continuous fun p : TangentBundle (closedModel n) M.space × ℝ => one p.2 :=
        one.continuous.comp continuous_snd
      exact (EuclideanSpace.equiv (Fin Q) ℝ).symm.continuous.comp
        ((D.stabilize (2 * n + 6)).continuous_toFun.comp (continuous_fst.prodMk hw))
    have hpr' : Continuous fun p : TangentBundle (closedModel n) M.space × ℝ => p.1.proj :=
      hpr.comp continuous_fst
    exact hpr'.prodMk (split.continuous.comp
      ((hLEc.comp hpr').clm_apply ((hpr_c.comp hpr').clm_apply hLv)))
  have hbwc : Continuous bw := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    obtain ⟨hφ, hx₀, -, -⟩ := positiveChart_spec M h1n p₀.1
    set φ := positiveChart M h1n p₀.1 with hφd
    set U : Set (M.space × ((Fin n → ℝ) × ℝ)) := Prod.fst ⁻¹' φ.source with hU
    have hUo : IsOpen U := φ.open_source.preimage continuous_fst
    set Bm : M.space → Matrix (Fin (2 * n + 6 + (2 * n + 6))) (Fin (n + 3)) ℝ := fun x =>
      (D.stabilize (2 * n + 6)).chartMatrix M φ x with hBm
    set LB : M.space → Matrix (Fin (n + 3)) (Fin (2 * n + 6 + (2 * n + 6))) ℝ := fun x =>
      ((Bm x).transpose * Bm x)⁻¹ * (Bm x).transpose with hLB
    have hBmc : ContinuousOn Bm φ.source :=
      continuousOn_chartMatrix_single (D.stabilize (2 * n + 6)) hφ
    have hLBc : ContinuousOn LB φ.source := by
      rw [continuousOn_iff_continuous_domRestrict] at hBmc ⊢
      set B' : φ.source → Matrix (Fin (2 * n + 6 + (2 * n + 6))) (Fin (n + 3)) ℝ :=
        fun x => Bm x.1 with hB'
      have hG : Continuous fun x => (B' x).transpose * B' x :=
        hBmc.matrix_transpose.matrix_mul hBmc
      have hi : Continuous fun x => ((B' x).transpose * B' x)⁻¹ := by
        simp only [Matrix.inv_def, Ring.inverse_eq_inv']
        exact (hG.matrix_det.inv₀ fun x => det_transpose_mul_self_ne_zero
          (injective_chartMatrix (D.stabilize (2 * n + 6)) hφ x.2)).smul hG.matrix_adjugate
      exact hi.matrix_mul hBmc.matrix_transpose
    set u : M.space × ((Fin n → ℝ) × ℝ) → F := fun p => E p.1 (split.symm p.2) with hu
    have huc : Continuous u := (hE.continuous.comp continuous_fst).clm_apply
      (split.symm.continuous.comp continuous_snd)
    set z : M.space × ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) × (Fin 3 → ℝ) := fun p =>
      (appendEquiv n 3).symm (LB p.1 *ᵥ (EuclideanSpace.equiv (Fin _) ℝ (u p))) with hz
    have hzc : ContinuousOn z U := by
      have h2 : ContinuousOn (fun p : M.space × ((Fin n → ℝ) × ℝ) => LB p.1) U :=
        hLBc.comp continuous_fst.continuousOn fun p hp => hp
      have h3 : ContinuousOn (fun p => LB p.1 *ᵥ (EuclideanSpace.equiv (Fin _) ℝ (u p))) U := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        exact (continuousOn_iff_continuous_domRestrict.1 h2).matrix_mulVec
          (((EuclideanSpace.equiv (Fin _) ℝ).continuous.comp huc).comp continuous_subtype_val)
      exact (appendEquiv n 3).symm.continuous.comp_continuousOn h3
    have hzeq : ∀ p ∈ U, (chartInverseDeriv M φ p.1 (z p).1 = (bz p.1 (split.symm p.2)).1) ∧
        (z p).2 0 = (bz p.1 (split.symm p.2)).2 := by
      intro p hp
      set x := p.1 with hx
      set b := bz x (split.symm p.2) with hb
      have hbeq : pr x (L x (emb b)) = u p := hbz _ _
      obtain ⟨c, hc⟩ : ∃ c : Fin 2 → ℝ, u p = L x (b.1, one b.2 - two c) := by
        set c := EuclideanSpace.equiv (Fin 2) ℝ
          (Framed.leftInverseMap (m2 x) (L x (emb b))) with hcd
        refine ⟨c, ?_⟩
        have h2 : u p = L x (emb b) - L x (0, two c) := by
          rw [← hbeq]
          change P (1, x) (L x (emb b)) - R x (L x (emb b)) = _
          rw [hLP]
          rfl
        rw [h2, ← map_sub]
        refine congrArg (L x) (Prod.ext (sub_zero _) rfl)
      have hBmw : ∀ w : Fin (n + 3) → ℝ,
          (EuclideanSpace.equiv (Fin _) ℝ).symm (Bm x *ᵥ w) =
            L x (chartInverseDeriv M φ x ((appendEquiv n 3).symm w).1,
              ((appendEquiv n 3).symm w).2) := by
        intro w
        unfold Bm GaussDatum.chartMatrix
        rw [LinearMap.toMatrix'_mulVec]
        rfl
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin n → ℝ, chartInverseDeriv M φ x v₁ = b.1 :=
        (LinearMap.injective_iff_surjective
          (f := (chartInverseDeriv M φ x).toLinearMap)).1 (injective_chartInverseDeriv hφ hp) b.1
      set w := appendEquiv n 3 (v₁, one b.2 - two c) with hw
      have hBw : Bm x *ᵥ w = EuclideanSpace.equiv (Fin _) ℝ (u p) := by
        apply (EuclideanSpace.equiv (Fin _) ℝ).symm.injective
        rw [hBmw]
        simp only [w, ContinuousLinearEquiv.symm_apply_apply]
        rw [hv₁]
        exact hc.symm
      have hzw : z p = (v₁, one b.2 - two c) := by
        have h2 : LB x *ᵥ (EuclideanSpace.equiv (Fin _) ℝ (u p)) = w := by
          rw [← hBw, mulVec_mulVec, hLB]
          dsimp only
          rw [Matrix.mul_assoc, nonsing_inv_mul _ (det_transpose_mul_self_ne_zero
            (injective_chartMatrix (D.stabilize (2 * n + 6)) hφ hp)).isUnit, one_mulVec]
        change (appendEquiv n 3).symm (LB x *ᵥ _) = _
        rw [h2, hw, ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨?_, ?_⟩
      · rw [hzw]
        exact hv₁
      · rw [hzw]
        change (if (0 : Fin 3) = 0 then ContinuousLinearMap.id ℝ ℝ else 0) b.2 - 0 = b.2
        rw [ite_eq_left rfl, sub_zero]
        rfl
    have hsec : ContinuousOn (fun p : M.space × (Fin n → ℝ) =>
        (⟨p.1, chartInverseDeriv M φ p.1 p.2⟩ : TangentBundle (closedModel n) M.space))
        (Prod.fst ⁻¹' φ.source) := by
      have htm := (contMDiffOn_symm_of_mem_maximalAtlas hφ).continuousOn_tangentMapWithin
        (mod_cast le_top) φ.open_target.uniqueMDiffOn
      set e := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin n → ℝ) with he
      have hpair : ContinuousOn (fun p : M.space × (Fin n → ℝ) => e.symm (φ p.1, p.2))
          (Prod.fst ⁻¹' φ.source) :=
        e.symm.continuous.comp_continuousOn
          ((φ.continuousOn.comp continuous_fst.continuousOn fun p hp => hp).prodMk
            continuous_snd.continuousOn)
      have h2 := htm.comp hpair fun p hp => show φ p.1 ∈ φ.target from φ.map_source hp
      refine h2.congr fun p hp => ?_
      have h3 : mfderivWithin 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm φ.target (φ p.1) =
          mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) φ.symm (φ p.1) :=
        mfderivWithin_of_isOpen φ.open_target (φ.map_source hp)
      refine TotalSpace.ext (φ.left_inv hp).symm (heq_of_eq ?_)
      exact (DFunLike.congr_fun h3 p.2).symm
    have hres : ContinuousOn bw U := by
      have h2 : ContinuousOn (fun p => ((⟨p.1, chartInverseDeriv M φ p.1 (z p).1⟩ :
          TangentBundle (closedModel n) M.space), (z p).2 0)) U := by
        refine (hsec.comp (continuous_fst.continuousOn.prodMk hzc.fst) fun p hp => hp).prodMk ?_
        exact (continuous_apply 0).comp_continuousOn hzc.snd
      refine h2.congr fun p hp => ?_
      obtain ⟨h3, h4⟩ := hzeq p hp
      exact Prod.ext (congrArg (fun v : Fin n → ℝ =>
        (⟨p.1, v⟩ : TangentBundle (closedModel n) M.space)) h3.symm) h4.symm
    exact hres.continuousAt (hUo.mem_nhds hx₀)
  refine ⟨⟨⟨fw, bw, hbwfw, hfwbw⟩, hfwc, hbwc⟩, fun _ => rfl, fun x => ?_⟩
  exact (((split : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin n → ℝ) × ℝ).comp
    ((LE x).comp ((pr x).comp ((L x).comp emb))))).toLinearMap.isLinear

end Novikov.HomotopySphere
