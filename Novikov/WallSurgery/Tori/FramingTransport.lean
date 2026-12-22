module

public import Novikov.WallSurgery.Tori.PastingCompatible
public import Novikov.WallSurgery.Normal.Compose

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab splitStab)

universe u v

theorem stablyHomotopic_conj {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] {η : ProjectionBundle M} {s : ℕ}
    (F : StableFraming I η s) (A : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) :
    F.StablyHomotopic (F.conj A) := by
  classical
  have conjId (G : StableFraming I η s) (B : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ))
      (hB : ∀ c, B c = c) : G.conj B = G := by
    refine Normal.StableFraming.ext_toFun fun x p => ?_
    obtain ⟨v, w, c⟩ := p
    have hs (d : Fin s → ℝ) : B.symm d = d := by
      conv_lhs => rw [← hB d]
      exact B.symm_apply_apply d
    rw [Normal.StableFraming.conj_apply, hs, hB]
  have comp (G : StableFraming I η s) (B C : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) :
      (G.conj B).conj C = G.conj (B.trans C) := rfl
  let P : Matrix (Fin s) (Fin s) ℝ → Prop := fun m =>
    ∀ B : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ), (∀ c, B c = m *ᵥ c) →
      ∀ G : StableFraming I η s, G.StablyHomotopic (G.conj B)
  have path (G : StableFraming I η s) (B : unitInterval → (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ))
      (hB : Continuous fun p : unitInterval × (Fin s → ℝ) => B p.1 p.2)
      (hB' : Continuous fun p : unitInterval × (Fin s → ℝ) => (B p.1).symm p.2) :
      (G.conj (B 0)).StablyHomotopic (G.conj (B 1)) :=
    Normal.stablyHomotopic_of_homotopic (Normal.homotopic_conj_path G B hB hB')
  have units (d : Fin s → ℝ) (hd : ∀ i, d i ≠ 0) :
      ∃ B : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ), ∀ c i, B c i = d i * c i :=
    ⟨(LinearEquiv.piCongrRight fun i =>
      LinearEquiv.smulOfUnit (Units.mk0 (d i) (hd i))).toContinuousLinearEquiv, fun _ _ => rfl⟩
  have symmApply (B : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) (d : Fin s → ℝ)
      (hB : ∀ c i, B c i = d i * c i) (hd : ∀ i, d i ≠ 0) (c : Fin s → ℝ) (i : Fin s) :
      B.symm c i = (d i)⁻¹ * c i := by
    have h := hB (B.symm c) i
    rw [B.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left₀ (hd i)]
  have signs (S : Finset (Fin s)) : ∀ (B : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)),
      (∀ c i, B c i = if i ∈ S then -(c i) else c i) →
      ∀ G : StableFraming I η s, G.StablyHomotopic (G.conj B) := by
    induction S using Finset.induction_on with
    | empty =>
      intro B hB G
      rw [conjId G B fun c => funext fun i => by rw [hB, ite_eq_right (Finset.notMem_empty i)]]
      exact Normal.stablyHomotopic_of_homotopic (StableFraming.homotopic_self G)
    | insert j S hj ih =>
      intro B hB G
      have hneg : ∀ (c : Fin s → ℝ) (i), Normal.StableFraming.negate j c i =
          if i = j then -(c i) else c i := fun c i => by
        rw [Normal.StableFraming.negate_apply]
      obtain ⟨C, hC⟩ := units (fun i => if i ∈ S then -1 else 1) fun i => by
        split_ifs <;> norm_num
      have hC' (c : Fin s → ℝ) (i) : C c i = if i ∈ S then -(c i) else c i := by
        rw [hC]
        split_ifs <;> ring
      have e : (Normal.StableFraming.negate j).trans C = B := by
        refine ContinuousLinearEquiv.ext (funext fun c => funext fun i => ?_)
        change C (Normal.StableFraming.negate j c) i = B c i
        rw [hC', hneg, hB]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_right hj, ite_eq_left rfl, ite_eq_left (Finset.mem_insert_self _ _)]
        · rw [ite_eq_right hij]
          simp only [Finset.mem_insert, hij, false_or]
      rw [← e, ← comp]
      exact (Normal.StableFraming.stablyHomotopic_conj_negate G j).trans (ih C hC' _)
  have key : ∀ m : Matrix (Fin s) (Fin s) ℝ, m.det ≠ 0 → P m := by
    intro m hm
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero P m hm
      (fun d hd B hB G => ?_) (fun t B hB G => ?_) fun A₁ A₂ h₁ h₂ ih₁ ih₂ B hB G => ?_
    · have d0 (i) : d i ≠ 0 := by
        rw [det_diagonal] at hd
        exact Finset.prod_ne_zero_iff.1 hd i (Finset.mem_univ i)
      have hB' (c : Fin s → ℝ) (i) : B c i = d i * c i := by
        rw [hB, mulVec_diagonal]
      let e : Fin s → ℝ := fun i => if 0 < d i then 1 else -1
      have mix (τ : unitInterval) (i) : (1 - (τ : ℝ)) * e i + (τ : ℝ) * d i ≠ 0 := by
        have t0 := τ.2.1
        have t1 := τ.2.2
        simp only [e]
        split_ifs with h
        · intro h0
          rcases eq_or_lt_of_le t0 with t | t
          · rw [← t] at h0
            norm_num at h0
          · nlinarith [mul_pos t h]
        · have h' : d i < 0 := lt_of_le_of_ne (not_lt.1 h) (d0 i)
          intro h0
          rcases eq_or_lt_of_le t0 with t | t
          · rw [← t] at h0
            norm_num at h0
          · nlinarith [mul_neg_of_pos_of_neg t h']
      choose D hD using fun τ : unitInterval => units _ (mix τ)
      have cd (i : Fin s) : Continuous fun p : unitInterval × (Fin s → ℝ) =>
          (1 - (p.1 : ℝ)) * e i + (p.1 : ℝ) * d i := by
        fun_prop
      have c₁ : Continuous fun p : unitInterval × (Fin s → ℝ) => D p.1 p.2 := by
        refine continuous_pi fun i => ?_
        simp only [hD]
        exact (cd i).mul ((continuous_apply i).comp continuous_snd)
      have c₂ : Continuous fun p : unitInterval × (Fin s → ℝ) => (D p.1).symm p.2 := by
        refine continuous_pi fun i => ?_
        simp only [symmApply _ _ (hD _) (mix _)]
        exact ((cd i).inv₀ fun p => mix p.1 i).mul ((continuous_apply i).comp continuous_snd)
      have e1 : D 1 = B := by
        refine ContinuousLinearEquiv.ext (funext fun c => funext fun i => ?_)
        rw [hD, hB', Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      have e0 (c : Fin s → ℝ) (i) : D 0 c i =
          if i ∈ Finset.univ.filter (fun i => ¬0 < d i) then -(c i) else c i := by
        rw [hD, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
        by_cases h : 0 < d i <;> simp [e, h]
      rw [← e1]
      exact (signs _ (D 0) e0 G).trans (path G D c₁ c₂)
    · have tv (τ : ℝ) : ∃ T : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ),
          (∀ c, T c = c + Pi.single t.i (τ * t.c * c t.j)) ∧
          ∀ c, T.symm c = c - Pi.single t.i (τ * t.c * c t.j) := by
        let L : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ) :=
          (LinearMap.single ℝ (fun _ : Fin s => ℝ) t.i).comp
            ((τ * t.c) • LinearMap.proj t.j)
        have hL (c) : L c = Pi.single t.i (τ * t.c * c t.j) := rfl
        have LL (c) : L (L c) = 0 := by
          rw [hL, hL, Pi.single_eq_of_ne t.hij.symm, mul_zero, Pi.single_zero]
        refine ⟨(LinearEquiv.ofLinearMap (LinearMap.id + L) (LinearMap.id - L) ?_ ?_
          ).toContinuousLinearEquiv, fun c => rfl, fun c => rfl⟩
        · refine LinearMap.ext fun c => ?_
          change (c - L c) + L (c - L c) = c
          rw [map_sub, LL, sub_zero, sub_add_cancel]
        · refine LinearMap.ext fun c => ?_
          change (c + L c) - L (c + L c) = c
          rw [map_add, LL, add_zero, add_sub_cancel_right]
      choose D hD hD' using fun τ : unitInterval => tv τ
      have cs : Continuous fun p : unitInterval × (Fin s → ℝ) =>
          (Pi.single t.i ((p.1 : ℝ) * t.c * p.2 t.j) : Fin s → ℝ) :=
        (continuous_single t.i).comp (by fun_prop)
      have c₁ : Continuous fun p : unitInterval × (Fin s → ℝ) => D p.1 p.2 := by
        simp only [hD]
        exact continuous_snd.add cs
      have c₂ : Continuous fun p : unitInterval × (Fin s → ℝ) => (D p.1).symm p.2 := by
        simp only [hD']
        exact continuous_snd.sub cs
      have e1 : D 1 = B := by
        refine ContinuousLinearEquiv.ext (funext fun c => ?_)
        rw [hD, hB, Set.Icc.coe_one, one_mul, TransvectionStruct.toMatrix, transvection,
          add_mulVec, one_mulVec, single_mulVec]
        rfl
      have e0 : G.conj (D 0) = G := conjId G _ fun c => by
        rw [hD, Set.Icc.coe_zero, zero_mul, zero_mul, Pi.single_zero, add_zero]
      rw [← e1]
      have := path G D c₁ c₂
      rwa [e0] at this
    · obtain ⟨B₂, hB₂⟩ : ∃ B₂ : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ), ∀ c, B₂ c = A₂ *ᵥ c :=
        ⟨(Matrix.toLinearEquiv' A₂ (invertibleOfIsUnitDet A₂
          (Ne.isUnit h₂))).toContinuousLinearEquiv, fun _ => rfl⟩
      obtain ⟨B₁, hB₁⟩ : ∃ B₁ : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ), ∀ c, B₁ c = A₁ *ᵥ c :=
        ⟨(Matrix.toLinearEquiv' A₁ (invertibleOfIsUnitDet A₁
          (Ne.isUnit h₁))).toContinuousLinearEquiv, fun _ => rfl⟩
      have e : B₂.trans B₁ = B := by
        refine ContinuousLinearEquiv.ext (funext fun c => ?_)
        change B₁ (B₂ c) = B c
        rw [hB₁, hB₂, hB, mulVec_mulVec]
      rw [← e, ← comp]
      exact (ih₂ B₂ hB₂ G).trans (ih₁ B₁ hB₁ _)
  let m : Matrix (Fin s) (Fin s) ℝ := LinearMap.toMatrix' A.toLinearEquiv.toLinearMap
  have hm : m.det ≠ 0 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  exact key m hm A (fun c => (LinearMap.toMatrix'_mulVec _ c).symm) F

theorem exists_inverse_on_fibres {X : Type*} [TopologicalSpace X] {a b : ℕ}
    (Q : C(X, (Fin a → ℝ) →L[ℝ] (Fin a → ℝ))) (Q' : C(X, (Fin b → ℝ) →L[ℝ] (Fin b → ℝ)))
    (hQ' : ∀ x v, Q' x (Q' x v) = Q' x v)
    (B : C(X, (Fin a → ℝ) →L[ℝ] (Fin b → ℝ)))
    (hB : ∀ x, BijOn (B x) {p | Q x p = p} {q | Q' x q = q}) :
    ∃ D : C(X, (Fin b → ℝ) →L[ℝ] (Fin a → ℝ)), (∀ x q, D x (Q' x q) = D x q) ∧
      (∀ x p, Q x p = p → D x (B x p) = p) ∧
      ∀ x q, Q' x q = q → Q x (D x q) = D x q ∧ B x (D x q) = q := by
  classical
  let q : X → Matrix (Fin a) (Fin a) ℝ := fun x => LinearMap.toMatrix' (Q x).toLinearMap
  let q' : X → Matrix (Fin b) (Fin b) ℝ := fun x => LinearMap.toMatrix' (Q' x).toLinearMap
  let bm : X → Matrix (Fin b) (Fin a) ℝ := fun x => LinearMap.toMatrix' (B x).toLinearMap
  have hq (x v) : q x *ᵥ v = Q x v := LinearMap.toMatrix'_mulVec _ _
  have hq' (x v) : q' x *ᵥ v = Q' x v := LinearMap.toMatrix'_mulVec _ _
  have hbm (x v) : bm x *ᵥ v = B x v := LinearMap.toMatrix'_mulVec _ _
  have cm {a b : ℕ} (L : C(X, (Fin a → ℝ) →L[ℝ] (Fin b → ℝ))) :
      Continuous fun x => LinearMap.toMatrix' (L x).toLinearMap := by
    refine continuous_matrix fun i j => ?_
    have h : Continuous fun x => L x (Pi.single j 1) i :=
      (continuous_apply i).comp (L.continuous.clm_apply continuous_const)
    refine h.congr fun x => ?_
    rw [LinearMap.toMatrix'_apply]
    exact congrArg (fun v => L x v i) (funext fun k => by
      simp [Pi.single_apply, eq_comm])
  have cq : Continuous q := cm Q
  have cq' : Continuous q' := cm Q'
  have cb : Continuous bm := cm B
  let T : X → Matrix (Fin b) (Fin a) ℝ := fun x => bm x * q x
  let R : X → Matrix (Fin a) (Fin a) ℝ := fun x => 1 - q x
  let A : X → Matrix (Fin a) (Fin a) ℝ := fun x => (T x)ᵀ * T x + (R x)ᵀ * R x
  have cT : Continuous T := cb.matrix_mul cq
  have cR : Continuous R := continuous_const.sub cq
  have cA : Continuous A := (cT.matrix_transpose.matrix_mul cT).add
    (cR.matrix_transpose.matrix_mul cR)
  have Ainj (x) : (A x).det ≠ 0 := by
    intro h
    obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h
    have sq : (T x *ᵥ v) ⬝ᵥ (T x *ᵥ v) + (R x *ᵥ v) ⬝ᵥ (R x *ᵥ v) = 0 := by
      have key {l : ℕ} (W : Matrix (Fin l) (Fin a) ℝ) :
          v ⬝ᵥ ((Wᵀ * W) *ᵥ v) = (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      have e : v ⬝ᵥ (A x *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
      change v ⬝ᵥ (((T x)ᵀ * T x + (R x)ᵀ * R x) *ᵥ v) = 0 at e
      rwa [add_mulVec, dotProduct_add, key, key] at e
    have nn (w : Fin b → ℝ) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have nn' (w : Fin a → ℝ) : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have h1 : T x *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith [nn (T x *ᵥ v), nn' (R x *ᵥ v)])
    have h2 : R x *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith [nn (T x *ᵥ v), nn' (R x *ᵥ v)])
    have fx : Q x v = v := by
      have e : (1 - q x) *ᵥ v = 0 := h2
      rw [sub_mulVec, one_mulVec, sub_eq_zero, hq] at e
      exact e.symm
    have bz : B x v = 0 := by
      have e : (bm x * q x) *ᵥ v = 0 := h1
      rwa [← mulVec_mulVec, hq, fx, hbm] at e
    exact v0 ((hB x).injOn (show Q x v = v from fx) (show Q x 0 = 0 from map_zero _)
      (bz.trans (map_zero _).symm))
  have cAi : Continuous fun x => (A x)⁻¹ := by
    have e : (fun x => (A x)⁻¹) = fun x => (A x).det⁻¹ • (A x).adjugate := by
      funext x
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact ((cA.matrix_det).inv₀ Ainj).smul cA.matrix_adjugate
  let dm : X → Matrix (Fin a) (Fin b) ℝ := fun x => q x * (A x)⁻¹ * (T x)ᵀ * q' x
  have cdm : Continuous dm :=
    ((cq.matrix_mul cAi).matrix_mul cT.matrix_transpose).matrix_mul cq'
  let D : X → (Fin b → ℝ) →L[ℝ] (Fin a → ℝ) := fun x =>
    LinearMap.toContinuousLinearMap (Matrix.toLin' (dm x))
  have Dapp (x v) : D x v = dm x *ᵥ v := rfl
  have cD : Continuous D := by
    refine continuous_clm_apply.2 fun v => ?_
    exact cdm.matrix_mulVec continuous_const
  have left (x : X) (p : Fin a → ℝ) (hp : Q x p = p) : D x (B x p) = p := by
    have h1 : Q' x (B x p) = B x p := (hB x).mapsTo hp
    have hqp : q x *ᵥ p = p := by rw [hq, hp]
    have hTp : T x *ᵥ p = B x p := by
      change (bm x * q x) *ᵥ p = _
      rw [← mulVec_mulVec, hqp, hbm]
    have hRp : R x *ᵥ p = 0 := by
      change (1 - q x) *ᵥ p = 0
      rw [sub_mulVec, one_mulVec, hqp, sub_self]
    have hAp : A x *ᵥ p = (T x)ᵀ *ᵥ (B x p) := by
      change ((T x)ᵀ * T x + (R x)ᵀ * R x) *ᵥ p = _
      have split {l : ℕ} (W : Matrix (Fin l) (Fin a) ℝ) : (Wᵀ * W) *ᵥ p = Wᵀ *ᵥ (W *ᵥ p) :=
        (mulVec_mulVec _ _ _).symm
      rw [add_mulVec, split, split, hTp, hRp, mulVec_zero, add_zero]
    rw [Dapp]
    change (q x * (A x)⁻¹ * (T x)ᵀ * q' x) *ᵥ (B x p) = p
    rw [← mulVec_mulVec, hq', h1, ← mulVec_mulVec, ← hAp, ← mulVec_mulVec,
      mulVec_mulVec p (A x)⁻¹, nonsing_inv_mul _ (Ne.isUnit (Ainj x)), one_mulVec, hqp]
  have proj (x : X) (v : Fin b → ℝ) : D x (Q' x v) = D x v := by
    rw [Dapp, Dapp]
    change (q x * (A x)⁻¹ * (T x)ᵀ * q' x) *ᵥ (Q' x v) =
      (q x * (A x)⁻¹ * (T x)ᵀ * q' x) *ᵥ v
    rw [← mulVec_mulVec, hq', hQ', ← hq' x v, mulVec_mulVec]
  refine ⟨⟨D, cD⟩, proj, left, fun x v hv => ?_⟩
  obtain ⟨p, hp, rfl⟩ := (hB x).surjOn (show Q' x v = v from hv)
  change Q x (D x (B x p)) = D x (B x p) ∧ B x (D x (B x p)) = B x p
  rw [left x p hp]
  exact ⟨hp, rfl⟩

structure TransportData {X : Type*} [TopologicalSpace X] (ξ η : ProjectionBundle X)
    (fold : C(X, X)) (s t : ℕ) where
  coefficient : ProjectionBundle X
  bundleMap : C(X, ((Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
    ((Fin coefficient.amb → ℝ) × (Fin t → ℝ)))
  bijOn_bundleMap : ∀ x, BijOn (bundleMap x) {p | ξ.proj x p.1 = p.1}
    {p | coefficient.proj x p.1 = p.1}
  rank_add : ξ.rank + s = coefficient.rank + t
  shift : C(X, (Fin η.amb → ℝ) →L[ℝ] (Fin coefficient.amb → ℝ))
  bijOn_shift : ∀ x, BijOn (shift x) {v | η.proj (fold x) v = v} {v | coefficient.proj x v = v}
  proj_shift : ∀ x v, coefficient.proj x (shift x v) = shift x (η.proj (fold x) v)
  rank_eq : η.rank = coefficient.rank

namespace TransportData

variable {X : Type*} [TopologicalSpace X] {ξ η : ProjectionBundle X} {fold : C(X, X)} {s t : ℕ}
  (T : TransportData ξ η fold s t)

theorem exists_inverse : ∃ D : C(X, ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
    ((Fin ξ.amb → ℝ) × (Fin s → ℝ))),
    (∀ x w u, D x (T.coefficient.proj x w, u) = D x (w, u)) ∧
    (∀ x p, ξ.proj x p.1 = p.1 → D x (T.bundleMap x p) = p) ∧
    ∀ x q, T.coefficient.proj x q.1 = q.1 →
      ξ.proj x (D x q).1 = (D x q).1 ∧ T.bundleMap x (D x q) = q := by
  let E₁ := appendStab ξ.amb s
  let E₂ := appendStab T.coefficient.amb t
  let Q : C(X, (Fin (ξ.amb + s) → ℝ) →L[ℝ] (Fin (ξ.amb + s) → ℝ)) :=
    ⟨fun x => (E₁ : ((Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] (Fin (ξ.amb + s) → ℝ)).comp
      (((ξ.proj x).prodMap (ContinuousLinearMap.id ℝ (Fin s → ℝ))).comp
        (E₁.symm : (Fin (ξ.amb + s) → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) × (Fin s → ℝ))), by
      refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
      exact (ContinuousLinearMap.prodMapL ℝ (Fin ξ.amb → ℝ) (Fin ξ.amb → ℝ) (Fin s → ℝ)
        (Fin s → ℝ)).continuous.comp (ξ.proj.continuous.prodMk continuous_const)⟩
  let Q' : C(X, (Fin (T.coefficient.amb + t) → ℝ) →L[ℝ] (Fin (T.coefficient.amb + t) → ℝ)) :=
    ⟨fun x => (E₂ : ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        (Fin (T.coefficient.amb + t) → ℝ)).comp
      (((T.coefficient.proj x).prodMap (ContinuousLinearMap.id ℝ (Fin t → ℝ))).comp
        (E₂.symm : (Fin (T.coefficient.amb + t) → ℝ) →L[ℝ]
          (Fin T.coefficient.amb → ℝ) × (Fin t → ℝ))), by
      refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
      exact (ContinuousLinearMap.prodMapL ℝ (Fin T.coefficient.amb → ℝ)
        (Fin T.coefficient.amb → ℝ) (Fin t → ℝ) (Fin t → ℝ)).continuous.comp
          (T.coefficient.proj.continuous.prodMk continuous_const)⟩
  have Qa (x p) : Q x (E₁ p) = E₁ (ξ.proj x p.1, p.2) := by
    change E₁ (((ξ.proj x).prodMap (ContinuousLinearMap.id ℝ (Fin s → ℝ)))
      (E₁.symm (E₁ p))) = _
    rw [E₁.symm_apply_apply]
    rfl
  have Qa' (x p) : Q' x (E₂ p) = E₂ (T.coefficient.proj x p.1, p.2) := by
    change E₂ (((T.coefficient.proj x).prodMap (ContinuousLinearMap.id ℝ (Fin t → ℝ)))
      (E₂.symm (E₂ p))) = _
    rw [E₂.symm_apply_apply]
    rfl
  have Qfix (x p) : Q x (E₁ p) = E₁ p ↔ ξ.proj x p.1 = p.1 := by
    rw [Qa, E₁.injective.eq_iff, Prod.ext_iff, and_iff_left rfl]
  have Qfix' (x p) : Q' x (E₂ p) = E₂ p ↔ T.coefficient.proj x p.1 = p.1 := by
    rw [Qa', E₂.injective.eq_iff, Prod.ext_iff, and_iff_left rfl]
  have idem' (x v) : Q' x (Q' x v) = Q' x v := by
    obtain ⟨p, rfl⟩ := E₂.surjective v
    rw [Qa', Qa']
    exact congrArg (fun w => E₂ (w, p.2)) (DFunLike.congr_fun (T.coefficient.idem x) p.1)
  let B : C(X, (Fin (ξ.amb + s) → ℝ) →L[ℝ] (Fin (T.coefficient.amb + t) → ℝ)) :=
    ⟨fun x => (E₂ : ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        (Fin (T.coefficient.amb + t) → ℝ)).comp ((T.bundleMap x).comp
      (E₁.symm : (Fin (ξ.amb + s) → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) × (Fin s → ℝ))),
      continuous_const.clm_comp (T.bundleMap.continuous.clm_comp continuous_const)⟩
  have Ba (x p) : B x (E₁ p) = E₂ (T.bundleMap x p) := by
    change E₂ (T.bundleMap x (E₁.symm (E₁ p))) = _
    rw [E₁.symm_apply_apply]
  have hB (x) : BijOn (B x) {p | Q x p = p} {q | Q' x q = q} := by
    refine ⟨fun p hp => ?_, fun p hp p' hp' h => ?_, fun q hq => ?_⟩
    · obtain ⟨p, rfl⟩ := E₁.surjective p
      change Q' x (B x (E₁ p)) = B x (E₁ p)
      rw [Ba, Qfix']
      exact (T.bijOn_bundleMap x).mapsTo ((Qfix x p).1 hp)
    · obtain ⟨p, rfl⟩ := E₁.surjective p
      obtain ⟨p', rfl⟩ := E₁.surjective p'
      rw [Ba, Ba] at h
      exact congrArg E₁ ((T.bijOn_bundleMap x).injOn ((Qfix x p).1 hp) ((Qfix x p').1 hp')
        (E₂.injective h))
    · obtain ⟨q, rfl⟩ := E₂.surjective q
      obtain ⟨p, hp, hpq⟩ := (T.bijOn_bundleMap x).surjOn ((Qfix' x q).1 hq)
      exact ⟨E₁ p, (Qfix x p).2 hp, by rw [Ba, hpq]⟩
  obtain ⟨D, h1, h2, h3⟩ := exists_inverse_on_fibres Q Q' idem' B hB
  refine ⟨⟨fun x => (E₁.symm : (Fin (ξ.amb + s) → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) × (Fin s → ℝ)).comp
      ((D x).comp (E₂ : ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
        (Fin (T.coefficient.amb + t) → ℝ))),
      continuous_const.clm_comp (D.continuous.clm_comp continuous_const)⟩,
    fun x w u => ?_, fun x p hp => ?_, fun x q hq => ?_⟩
  · change E₁.symm (D x (E₂ (T.coefficient.proj x w, u))) = E₁.symm (D x (E₂ (w, u)))
    rw [← Qa' x (w, u), h1]
  · change E₁.symm (D x (E₂ (T.bundleMap x p))) = p
    rw [← Ba, h2 x _ ((Qfix x p).2 hp), E₁.symm_apply_apply]
  · change ξ.proj x (E₁.symm (D x (E₂ q))).1 = (E₁.symm (D x (E₂ q))).1 ∧
      T.bundleMap x (E₁.symm (D x (E₂ q))) = q
    obtain ⟨h4, h5⟩ := h3 x (E₂ q) ((Qfix' x q).2 hq)
    obtain ⟨p, hp⟩ := E₁.surjective (D x (E₂ q))
    rw [← hp] at h4 h5 ⊢
    rw [E₁.symm_apply_apply]
    exact ⟨(Qfix x p).1 h4, E₂.injective ((Ba x p).symm.trans h5)⟩

def inverse : C(X, ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
    ((Fin ξ.amb → ℝ) × (Fin s → ℝ))) := T.exists_inverse.choose

theorem inverse_proj (x : X) (w : Fin T.coefficient.amb → ℝ) (u : Fin t → ℝ) :
    T.inverse x (T.coefficient.proj x w, u) = T.inverse x (w, u) :=
  T.exists_inverse.choose_spec.1 x w u

theorem inverse_bundleMap (x : X) (p : (Fin ξ.amb → ℝ) × (Fin s → ℝ)) (hp : ξ.proj x p.1 = p.1) :
    T.inverse x (T.bundleMap x p) = p :=
  T.exists_inverse.choose_spec.2.1 x p hp

theorem bundleMap_inverse (x : X) (q : (Fin T.coefficient.amb → ℝ) × (Fin t → ℝ))
    (hq : T.coefficient.proj x q.1 = q.1) :
    ξ.proj x (T.inverse x q).1 = (T.inverse x q).1 ∧ T.bundleMap x (T.inverse x q) = q :=
  T.exists_inverse.choose_spec.2.2 x q hq

def regroup : ((Fin ξ.rank → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (Fin T.coefficient.rank → ℝ) × (Fin t → ℝ) :=
  (shiftRegroup T.rank_add).toContinuousLinearEquiv

def rankCast : (Fin T.coefficient.rank → ℝ) ≃L[ℝ] (Fin η.rank → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr T.rank_eq)).toContinuousLinearEquiv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (f : C(M, X))

def framingMap (F : StableFraming I (ξ.pullback f) s) (m : M) :
    (TangentSpace I m × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
  F.toFun m

def coefficientMap (F : StableFraming I (ξ.pullback f) s) (m : M) :
    (TangentSpace I m × (Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      E × (Fin T.coefficient.rank → ℝ) × (Fin t → ℝ) :=
  ((ContinuousLinearMap.fst ℝ E ((Fin ξ.rank → ℝ) × (Fin s → ℝ))).prod
      (T.regroup.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ E ((Fin ξ.rank → ℝ) × (Fin s → ℝ))))).comp
    ((framingMap f F m).comp
      ((ContinuousLinearMap.fst ℝ (TangentSpace I m)
          ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ))).prod
        ((T.inverse (f m)).comp (ContinuousLinearMap.snd ℝ (TangentSpace I m)
          ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ))))))

theorem coefficientMap_apply (F : StableFraming I (ξ.pullback f) s) (m : M)
    (v : TangentSpace I m) (w : Fin T.coefficient.amb → ℝ) (u : Fin t → ℝ) :
    T.coefficientMap f F m (v, w, u) =
      ((framingMap f F m (v, T.inverse (f m) (w, u))).1,
        T.regroup (framingMap f F m (v, T.inverse (f m) (w, u))).2) :=
  rfl

theorem framingMap_proj (F : StableFraming I (ξ.pullback f) s) (m : M) (v : TangentSpace I m)
    (w : Fin ξ.amb → ℝ) (u : Fin s → ℝ) :
    framingMap f F m (v, ξ.proj (f m) w, u) = framingMap f F m (v, w, u) :=
  F.apply_proj m v w u

theorem coefficientMap_proj (F : StableFraming I (ξ.pullback f) s) (m : M) (v : TangentSpace I m)
    (w : Fin T.coefficient.amb → ℝ) (u : Fin t → ℝ) :
    T.coefficientMap f F m (v, T.coefficient.proj (f m) w, u) =
      T.coefficientMap f F m (v, w, u) := by
  rw [coefficientMap_apply, coefficientMap_apply, T.inverse_proj]

theorem coefficientMap_bundleMap (F : StableFraming I (ξ.pullback f) s) (m : M)
    (v : TangentSpace I m) (w : Fin ξ.amb → ℝ) (u : Fin s → ℝ) :
    T.coefficientMap f F m (v, T.bundleMap (f m) (ξ.proj (f m) w, u)) =
      ((framingMap f F m (v, w, u)).1, T.regroup (framingMap f F m (v, w, u)).2) := by
  have hp : ξ.proj (f m) (ξ.proj (f m) w) = ξ.proj (f m) w :=
    DFunLike.congr_fun (ξ.idem (f m)) w
  have h := coefficientMap_apply T f F m v (T.bundleMap (f m) (ξ.proj (f m) w, u)).1
    (T.bundleMap (f m) (ξ.proj (f m) w, u)).2
  rw [Prod.mk.eta, T.inverse_bundleMap (f m) _ hp, framingMap_proj] at h
  exact h

def coefficientFraming (F : StableFraming I (ξ.pullback f) s) :
    StableFraming I (T.coefficient.pullback f) t where
  toFun m := T.coefficientMap f F m
  continuous := by
    have hb : Continuous fun p : TangentBundle I M × (Fin T.coefficient.amb → ℝ) × (Fin t → ℝ) =>
        T.inverse (f p.1.proj) p.2 :=
      (T.inverse.continuous.comp (f.continuous.comp
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_fst))).clm_apply
          continuous_snd
    have h : Continuous fun p : TangentBundle I M × (Fin T.coefficient.amb → ℝ) × (Fin t → ℝ) =>
        framingMap f F p.1.proj (p.1.2, T.inverse (f p.1.proj) p.2) :=
      F.continuous.comp (continuous_fst.prodMk hb)
    exact (continuous_fst.comp h).prodMk (T.regroup.continuous.comp (continuous_snd.comp h))
  apply_proj m v w u := T.coefficientMap_proj f F m v w u
  bijOn m := by
    have h1 : BijOn (fun p : TangentSpace I m × (Fin T.coefficient.amb → ℝ) × (Fin t → ℝ) =>
        (p.1, T.inverse (f m) p.2))
        {p | T.coefficient.proj (f m) p.2.1 = p.2.1}
        {p | ξ.proj (f m) p.2.1 = p.2.1} := by
      refine ⟨fun p hp => (T.bundleMap_inverse (f m) p.2 hp).1, fun p hp q hq h => ?_,
        fun q hq => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
        refine Prod.ext e1 ?_
        rw [← (T.bundleMap_inverse (f m) p.2 hp).2, ← (T.bundleMap_inverse (f m) q.2 hq).2]
        exact congrArg _ e2
      · refine ⟨(q.1, T.bundleMap (f m) q.2), (T.bijOn_bundleMap (f m)).mapsTo hq,
          Prod.ext rfl (T.inverse_bundleMap (f m) q.2 hq)⟩
    have h2 : BijOn (fun p : E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) => (p.1, T.regroup p.2))
        univ univ :=
      ((Equiv.refl E).prodCongr T.regroup.toLinearEquiv.toEquiv).bijective.bijOn_univ
    have h3 : BijOn (framingMap f F m) {p | ξ.proj (f m) p.2.1 = p.2.1} univ := F.bijOn m
    exact h2.comp (h3.comp h1)

def shiftMap (F : StableFraming I (ξ.pullback f) s) (frame : M → (E →L[ℝ] E)) (m : M) :
    (TangentSpace I m × (Fin η.amb → ℝ) × (Fin t → ℝ)) →L[ℝ]
      E × (Fin η.rank → ℝ) × (Fin t → ℝ) :=
  ((frame m).prodMap (T.rankCast.toContinuousLinearMap.prodMap
      (ContinuousLinearMap.id ℝ (Fin t → ℝ)))).comp
    ((T.coefficientMap f F m).comp
      ((ContinuousLinearMap.id ℝ (TangentSpace I m)).prodMap
        ((T.shift (f m)).prodMap (ContinuousLinearMap.id ℝ (Fin t → ℝ)))))

theorem shiftMap_apply (F : StableFraming I (ξ.pullback f) s) (frame : M → (E →L[ℝ] E)) (m : M)
    (v : TangentSpace I m) (b : Fin η.amb → ℝ) (u : Fin t → ℝ) :
    T.shiftMap f F frame m (v, b, u) =
      (frame m (T.coefficientMap f F m (v, T.shift (f m) b, u)).1,
        T.rankCast (T.coefficientMap f F m (v, T.shift (f m) b, u)).2.1,
        (T.coefficientMap f F m (v, T.shift (f m) b, u)).2.2) :=
  rfl

def shiftFraming (F : StableFraming I (ξ.pullback f) s) (frame : M → (E →L[ℝ] E))
    (frame_cont : Continuous frame) (frame_bij : ∀ m, Bijective (frame m)) :
    StableFraming I (η.pullback (fold.comp f)) t where
  toFun m := T.shiftMap f F frame m
  continuous := by
    have hb : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
        (p.1, T.shift (f p.1.proj) p.2.1, p.2.2) := by
      refine continuous_fst.prodMk (((T.shift.continuous.comp (f.continuous.comp
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_fst))).clm_apply
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
    have h : Continuous fun p : TangentBundle I M × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
        T.coefficientMap f F p.1.proj (p.1.2, T.shift (f p.1.proj) p.2.1, p.2.2) :=
      (T.coefficientFraming f F).continuous.comp hb
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact (frame_cont.comp ((FiberBundle.continuous_proj E (TangentSpace I)).comp
        continuous_fst)).clm_apply (continuous_fst.comp h)
    · exact T.rankCast.continuous.comp (continuous_fst.comp (continuous_snd.comp h))
    · exact continuous_snd.comp (continuous_snd.comp h)
  apply_proj m v w u := by
    have e : T.shift (f m) (η.proj (fold (f m)) w) =
        T.coefficient.proj (f m) (T.shift (f m) w) := (T.proj_shift (f m) w).symm
    change T.shiftMap f F frame m (v, η.proj (fold (f m)) w, u) =
      T.shiftMap f F frame m (v, w, u)
    refine (shiftMap_apply T f F frame m v (η.proj (fold (f m)) w) u).trans ?_
    refine Eq.trans ?_ (shiftMap_apply T f F frame m v w u).symm
    rw [e, coefficientMap_proj]
  bijOn m := by
    have h1 : BijOn (fun p : TangentSpace I m × (Fin η.amb → ℝ) × (Fin t → ℝ) =>
        (p.1, T.shift (f m) p.2.1, p.2.2))
        {p | η.proj (fold (f m)) p.2.1 = p.2.1}
        {p | T.coefficient.proj (f m) p.2.1 = p.2.1} := by
      refine ⟨fun p hp => (T.bijOn_shift (f m)).mapsTo hp, fun p hp q hq h => ?_,
        fun q hq => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
        obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e2
        exact Prod.ext e1 (Prod.ext ((T.bijOn_shift (f m)).injOn hp hq e2) e3)
      · obtain ⟨w, hw, e⟩ := (T.bijOn_shift (f m)).surjOn hq
        exact ⟨(q.1, w, q.2.2), hw, Prod.ext rfl (Prod.ext e rfl)⟩
    have h2 : BijOn (fun p : E × (Fin T.coefficient.rank → ℝ) × (Fin t → ℝ) =>
        (frame m p.1, T.rankCast p.2.1, p.2.2)) univ univ :=
      (Bijective.prodMap (frame_bij m)
        (T.rankCast.bijective.prodMap (bijective_id (α := Fin t → ℝ)))).bijOn_univ
    have h3 : BijOn (T.coefficientMap f F m) {p | T.coefficient.proj (f m) p.2.1 = p.2.1} univ :=
      (T.coefficientFraming f F).bijOn m
    exact h2.comp (h3.comp h1)

def stabJoin (a s j : ℕ) : (((Fin a → ℝ) × (Fin s → ℝ)) × (Fin j → ℝ)) ≃L[ℝ]
    (Fin a → ℝ) × (Fin (s + j) → ℝ) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Fin a → ℝ) (Fin s → ℝ) (Fin j → ℝ)).trans
    ((ContinuousLinearEquiv.refl ℝ (Fin a → ℝ)).prodCongr (appendStab s j))

def stabilize (j : ℕ) : TransportData ξ η fold (s + j) (t + j) where
  coefficient := T.coefficient
  bundleMap := ⟨fun x => (stabJoin T.coefficient.amb t j).toContinuousLinearMap.comp
    (((T.bundleMap x).prodMap (ContinuousLinearMap.id ℝ (Fin j → ℝ))).comp
      (stabJoin ξ.amb s j).symm.toContinuousLinearMap),
    continuous_const.clm_comp (Continuous.clm_comp
      ((ContinuousLinearMap.prodMapL ℝ ((Fin ξ.amb → ℝ) × (Fin s → ℝ))
        ((Fin T.coefficient.amb → ℝ) × (Fin t → ℝ)) (Fin j → ℝ) (Fin j → ℝ)).continuous.comp
          (T.bundleMap.continuous.prodMk continuous_const)) continuous_const)⟩
  bijOn_bundleMap x := by
    have h1 : BijOn (stabJoin ξ.amb s j).symm {p | ξ.proj x p.1 = p.1}
        {p | ξ.proj x p.1.1 = p.1.1} := by
      refine ⟨fun p hp => hp, (stabJoin ξ.amb s j).symm.injective.injOn, fun p hp =>
        ⟨stabJoin ξ.amb s j p, hp, (stabJoin ξ.amb s j).symm_apply_apply p⟩⟩
    have h2 : BijOn (fun p => (T.bundleMap x p.1, p.2))
        {p : ((Fin ξ.amb → ℝ) × (Fin s → ℝ)) × (Fin j → ℝ) | ξ.proj x p.1.1 = p.1.1}
        {p | T.coefficient.proj x p.1.1 = p.1.1} := by
      refine ⟨fun p hp => (T.bijOn_bundleMap x).mapsTo hp, fun p hp q hq h => ?_, fun q hq => ?_⟩
      · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
        exact Prod.ext ((T.bijOn_bundleMap x).injOn hp hq e1) e2
      · obtain ⟨p, hp, e⟩ := (T.bijOn_bundleMap x).surjOn hq
        exact ⟨(p, q.2), hp, Prod.ext e rfl⟩
    have h3 : BijOn (stabJoin T.coefficient.amb t j)
        {p | T.coefficient.proj x p.1.1 = p.1.1} {p | T.coefficient.proj x p.1 = p.1} := by
      refine ⟨fun p hp => hp, (stabJoin T.coefficient.amb t j).injective.injOn, fun p hp =>
        ⟨(stabJoin T.coefficient.amb t j).symm p, hp,
          (stabJoin T.coefficient.amb t j).apply_symm_apply p⟩⟩
    exact h3.comp (h2.comp h1)
  rank_add := by
    have := T.rank_add
    omega
  shift := T.shift
  bijOn_shift := T.bijOn_shift
  proj_shift := T.proj_shift
  rank_eq := T.rank_eq

theorem stabilize_bundleMap (j : ℕ) (x : X) (w : Fin ξ.amb → ℝ) (u : Fin s → ℝ)
    (e : Fin j → ℝ) :
    (T.stabilize j).bundleMap x (w, appendStab s j (u, e)) =
      ((T.bundleMap x (w, u)).1, appendStab t j ((T.bundleMap x (w, u)).2, e)) := by
  change stabJoin T.coefficient.amb t j (((T.bundleMap x).prodMap
    (ContinuousLinearMap.id ℝ (Fin j → ℝ)))
      ((stabJoin ξ.amb s j).symm (stabJoin ξ.amb s j ((w, u), e)))) = _
  rw [(stabJoin ξ.amb s j).symm_apply_apply]
  rfl

theorem stabilize_inverse (j : ℕ) (x : X) (w : Fin T.coefficient.amb → ℝ) (u : Fin t → ℝ)
    (e : Fin j → ℝ) :
    (T.stabilize j).inverse x (w, appendStab t j (u, e)) =
      ((T.inverse x (w, u)).1, appendStab s j ((T.inverse x (w, u)).2, e)) := by
  have hfix : T.coefficient.proj x (T.coefficient.proj x w) = T.coefficient.proj x w :=
    DFunLike.congr_fun (T.coefficient.idem x) w
  obtain ⟨h1, h2⟩ := T.bundleMap_inverse x (T.coefficient.proj x w, u) hfix
  have h := (T.stabilize j).inverse_bundleMap x
    ((T.inverse x (T.coefficient.proj x w, u)).1,
      appendStab s j ((T.inverse x (T.coefficient.proj x w, u)).2, e)) h1
  rw [stabilize_bundleMap, Prod.mk.eta, h2] at h
  have h' := (T.stabilize j).inverse_proj x w (appendStab t j (u, e))
  change (T.stabilize j).inverse x (T.coefficient.proj x w, appendStab t j (u, e)) =
    (T.stabilize j).inverse x (w, appendStab t j (u, e)) at h'
  refine h'.symm.trans (h.trans ?_)
  rw [T.inverse_proj]

theorem stabilize_regroup (j : ℕ) (r : Fin ξ.rank → ℝ) (c : Fin s → ℝ) (e : Fin j → ℝ) :
    (T.stabilize j).regroup (r, appendStab s j (c, e)) =
      ((T.regroup (r, c)).1, appendStab t j ((T.regroup (r, c)).2, e)) := by
  have append (a b : ℕ) (x : Fin a → ℝ) (y : Fin b → ℝ) :
      appendStab a b (x, y) = Fin.append x y := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      change Sum.elim x y (finSumFinEquiv.symm (Fin.castAdd b i)) = x i
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
    | right i =>
      rw [Fin.append_right]
      change Sum.elim x y (finSumFinEquiv.symm (Fin.natAdd a i)) = y i
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
  have key {a b s t : ℕ} (h : a + s = b + t) (r : Fin a → ℝ) (c : Fin s → ℝ)
      (r' : Fin b → ℝ) (c' : Fin t → ℝ) :
      shiftRegroup h (r, c) = (r', c') ↔
        Fin.append r c = Fin.append r' c' ∘ Fin.cast h := by
    change (appendStab b t).symm (appendStab a s (r, c) ∘ Fin.cast h.symm) = (r', c') ↔ _
    refine ((appendStab b t).toLinearEquiv.symm_apply_eq).trans ?_
    change appendStab a s (r, c) ∘ Fin.cast h.symm = appendStab b t (r', c') ↔ _
    rw [append, append]
    constructor
    · intro e
      rw [← e]
      rfl
    · intro e
      rw [e]
      rfl
  change shiftRegroup (T.stabilize j).rank_add (r, appendStab s j (c, e)) = _
  refine (key _ _ _ _ _).2 ?_
  have h0 := (key T.rank_add r c (T.regroup (r, c)).1 (T.regroup (r, c)).2).1 rfl
  rw [append, append]
  funext i
  have left : Fin.append r (Fin.append c e) i = Fin.append (Fin.append r c) e
      (Fin.cast (Nat.add_assoc ξ.rank s j).symm i) := by
    rw [Fin.append_assoc]
    rfl
  have right : ∀ m : Fin (T.coefficient.rank + (t + j)),
      Fin.append (T.regroup (r, c)).1 (Fin.append (T.regroup (r, c)).2 e) m =
        Fin.append (Fin.append (T.regroup (r, c)).1 (T.regroup (r, c)).2) e
          (Fin.cast (Nat.add_assoc T.coefficient.rank t j).symm m) := fun m => by
    rw [Fin.append_assoc]
    rfl
  rw [left, h0, Fin.append_cast_left]
  refine Eq.trans ?_ (right _).symm
  exact congrArg _ (Fin.ext rfl)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (f : C(M, X))

theorem stabilize_coefficientMap (j : ℕ) (F : StableFraming I (ξ.pullback f) s) (m : M)
    (v : TangentSpace I m) (w : Fin T.coefficient.amb → ℝ) (u : Fin t → ℝ) (e : Fin j → ℝ) :
    (T.stabilize j).coefficientMap f (F.stabilize j) m (v, w, appendStab t j (u, e)) =
      ((T.coefficientMap f F m (v, w, u)).1, (T.coefficientMap f F m (v, w, u)).2.1,
        appendStab t j ((T.coefficientMap f F m (v, w, u)).2.2, e)) := by
  have h := coefficientMap_apply (T.stabilize j) f (F.stabilize j) m v w (appendStab t j (u, e))
  rw [stabilize_inverse] at h
  refine h.trans ?_
  set p := T.inverse (f m) (w, u) with hp
  have hF : framingMap f (F.stabilize j) m (v, p.1, appendStab s j (p.2, e)) =
      ((framingMap f F m (v, p.1, p.2)).1, (framingMap f F m (v, p.1, p.2)).2.1,
        appendStab s j ((framingMap f F m (v, p.1, p.2)).2.2, e)) := by
    change (splitStab E (Fin ξ.rank → ℝ) s j).symm
      (framingMap f F m (v, p.1, ((appendStab s j).symm (appendStab s j (p.2, e))).1),
        ((appendStab s j).symm (appendStab s j (p.2, e))).2) = _
    rw [(appendStab s j).symm_apply_apply]
    rfl
  rw [hF]
  have h2 := T.stabilize_regroup j (framingMap f F m (v, p.1, p.2)).2.1
    (framingMap f F m (v, p.1, p.2)).2.2 e
  have h3 := coefficientMap_apply T f F m v w u
  rw [h3]
  exact Prod.ext rfl h2

theorem stabilize_shiftFraming (j : ℕ) (F : StableFraming I (ξ.pullback f) s)
    (frame : M → (E →L[ℝ] E)) (frame_cont : Continuous frame)
    (frame_bij : ∀ m, Bijective (frame m)) :
    (T.stabilize j).shiftFraming f (F.stabilize j) frame frame_cont frame_bij =
      (T.shiftFraming f F frame frame_cont frame_bij).stabilize j := by
  refine Normal.StableFraming.ext_toFun fun m p => ?_
  obtain ⟨v, b, u⟩ := p
  obtain ⟨⟨u₁, e⟩, rfl⟩ := (appendStab t j).surjective u
  refine (shiftMap_apply (T.stabilize j) f (F.stabilize j) frame m v b _).trans ?_
  change (frame m ((T.stabilize j).coefficientMap f (F.stabilize j) m
      (v, T.shift (f m) b, appendStab t j (u₁, e))).1,
    T.rankCast ((T.stabilize j).coefficientMap f (F.stabilize j) m
      (v, T.shift (f m) b, appendStab t j (u₁, e))).2.1,
    ((T.stabilize j).coefficientMap f (F.stabilize j) m
      (v, T.shift (f m) b, appendStab t j (u₁, e))).2.2) = _
  rw [stabilize_coefficientMap]
  change _ = (splitStab E (Fin η.rank → ℝ) t j).symm
    (T.shiftMap f F frame m (v, b, ((appendStab t j).symm (appendStab t j (u₁, e))).1),
      ((appendStab t j).symm (appendStab t j (u₁, e))).2)
  rw [(appendStab t j).symm_apply_apply]
  rfl

theorem isBoundaryRestriction_shiftFraming {k : ℕ}
    {M : SmoothCobordism.CompactManifold.{v} (manifoldModel (k + 1))}
    {N : SmoothCobordism.CompactManifold.{v} (SmoothCobordism.cobordismModel (k + 1))}
    {φ : C(M, X)} {ψ : C(N, X)} (g : M → N) (hφ : ∀ x, φ x = ψ (g x))
    (G : StableFraming (SmoothCobordism.cobordismModel (k + 1)) (ξ.pullback ψ) s)
    (ν : (x : M) → TangentSpace (SmoothCobordism.cobordismModel (k + 1)) (g x))
    (F : StableFraming (manifoldModel (k + 1)) (ξ.pullback φ) (s + 1))
    (hFG : Normal.IsBoundaryRestriction G g ν F)
    (frameN : N → (((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
    (cN : Continuous frameN) (bN : ∀ x, Bijective (frameN x))
    (frameM : M → ((Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)))
    (cM : Continuous frameM) (bM : ∀ x, Bijective (frameM x))
    (hframe : ∀ x y, frameN (g x) y = (frameM x y.1, y.2)) :
    Normal.IsBoundaryRestriction (T.shiftFraming ψ G frameN cN bN) g ν
      ((T.stabilize 1).shiftFraming φ F frameM cM bM) := by
  intro x V b c
  obtain ⟨⟨c₀, l⟩, rfl⟩ := (appendStab t 1).surjective c
  have append (j : ℕ) (a : Fin j → ℝ) (l : Fin 1 → ℝ) :
      appendStab j 1 (a, l) = Fin.snoc (α := fun _ => ℝ) a (l 0) := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      change Sum.elim a l (finSumFinEquiv.symm (Fin.natAdd j 0)) = l 0
      rw [finSumFinEquiv_symm_apply_natAdd]
      rfl
    | cast i =>
      rw [Fin.snoc_castSucc]
      change Sum.elim a l (finSumFinEquiv.symm (Fin.castAdd 1 i)) = a i
      rw [finSumFinEquiv_symm_apply_castAdd]
      rfl
  have hlast : appendStab t 1 (c₀, l) (Fin.last t) = l 0 := by
    rw [append, Fin.snoc_last]
  have hinit : (fun i => appendStab t 1 (c₀, l) (Fin.castSucc i)) = c₀ := by
    funext i
    rw [append, Fin.snoc_castSucc]
  set w := T.shift (φ x) b with hw
  set p := T.inverse (φ x) (w, c₀) with hp
  set dgx := mfderiv (manifoldModel (k + 1)) (SmoothCobordism.cobordismModel (k + 1)) g x V
    + l 0 • ν x with hdgx
  set y := framingMap ψ G (g x) (dgx, p.1, p.2) with hy
  have hF : framingMap φ F x (V, p.1, appendStab s 1 (p.2, l)) =
      (y.1.1, y.2.1, appendStab s 1 (y.2.2, fun _ => y.1.2 0)) := by
    have h := hFG x V p.1 (appendStab s 1 (p.2, l))
    have e1 : appendStab s 1 (p.2, l) (Fin.last s) = l 0 := by
      rw [append, Fin.snoc_last]
    have e2 : (fun i => appendStab s 1 (p.2, l) (Fin.castSucc i)) = p.2 := by
      funext i
      rw [append, Fin.snoc_castSucc]
    refine h.trans ?_
    simp only [e1, e2, append s y.2.2]
    rfl
  have left : (T.stabilize 1).coefficientMap φ F x (V, w, appendStab t 1 (c₀, l)) =
      (y.1.1, (T.regroup y.2).1, appendStab t 1 ((T.regroup y.2).2, fun _ => y.1.2 0)) := by
    have h := coefficientMap_apply (T.stabilize 1) φ F x V w (appendStab t 1 (c₀, l))
    rw [stabilize_inverse] at h
    refine h.trans ?_
    change ((framingMap φ F x (V, p.1, appendStab s 1 (p.2, l))).1,
      (T.stabilize 1).regroup (framingMap φ F x (V, p.1, appendStab s 1 (p.2, l))).2) = _
    rw [hF]
    exact Prod.ext rfl (T.stabilize_regroup 1 y.2.1 y.2.2 fun _ => y.1.2 0)
  have right : T.coefficientMap ψ G (g x) (dgx, T.shift (ψ (g x)) b, c₀) =
      (y.1, (T.regroup y.2).1, (T.regroup y.2).2) := by
    have e : T.shift (ψ (g x)) b = w := by rw [hw, hφ]
    have h := coefficientMap_apply T ψ G (g x) dgx w c₀
    have e' : T.inverse (ψ (g x)) (w, c₀) = p := by rw [hp, hφ]
    rw [e'] at h
    rw [e]
    exact h
  refine (shiftMap_apply (T.stabilize 1) φ F frameM x V b _).trans ?_
  change (frameM x ((T.stabilize 1).coefficientMap φ F x (V, w, appendStab t 1 (c₀, l))).1,
      T.rankCast ((T.stabilize 1).coefficientMap φ F x (V, w, appendStab t 1 (c₀, l))).2.1,
      ((T.stabilize 1).coefficientMap φ F x (V, w, appendStab t 1 (c₀, l))).2.2) = _
  rw [left]
  have key : (T.shiftFraming ψ G frameN cN bN).toFun (g x)
      (mfderiv (manifoldModel (k + 1)) (SmoothCobordism.cobordismModel (k + 1)) g x V +
        appendStab t 1 (c₀, l) (Fin.last t) • ν x, b,
        fun i => appendStab t 1 (c₀, l) (Fin.castSucc i)) =
      (frameN (g x) y.1, T.rankCast (T.regroup y.2).1, (T.regroup y.2).2) := by
    rw [hlast, hinit]
    refine (shiftMap_apply T ψ G frameN (g x) dgx b c₀).trans ?_
    rw [right]
  change _ = (_, _, Fin.snoc (α := fun _ => ℝ) _ _)
  rw [show (T.shiftFraming ψ G frameN cN bN).toFun (g x)
      (mfderiv (manifoldModel (k + 1)) (SmoothCobordism.cobordismModel (k + 1)) g x V +
        appendStab t 1 (c₀, l) (Fin.last t) • ν x, b,
        fun i => appendStab t 1 (c₀, l) (Fin.castSucc i)) =
      (frameN (g x) y.1, T.rankCast (T.regroup y.2).1, (T.regroup y.2).2) from key]
  rw [hframe, append]

end TransportData

end Novikov.WallSurgery.Tori
