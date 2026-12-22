module

public import Novikov.FiberLinear
public import Novikov.GaussMapStabilization

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Novikov.ThomSpace

namespace Novikov.HomotopySphere

open Novikov

variable {q s k : ℕ}

def joinedMatrix (h : s + k = q) (B : Matrix (Fin q) (Fin s) ℝ) (A : Matrix (Fin q) (Fin k) ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  (fromCols B A).submatrix id (finSumFinEquiv.trans (finCongr h)).symm

structure IsOrientedComplement (h : s + k = q) (B : Matrix (Fin q) (Fin s) ℝ)
    (A : Frame q k) : Prop where
  orthogonal : Bᵀ * A.1 = 0
  det_pos : 0 < (joinedMatrix h B A.1).det

theorem joinedMatrix_mul (h : s + k = q) (B : Matrix (Fin q) (Fin s) ℝ)
    (A : Matrix (Fin q) (Fin k) ℝ) (G : Matrix (Fin s) (Fin s) ℝ)
    (g : Matrix (Fin k) (Fin k) ℝ) :
    (joinedMatrix h (B * G) (A * g)).det = (joinedMatrix h B A).det * (G.det * g.det) := by
  set e := finSumFinEquiv.trans (finCongr h) with he
  have hm : fromCols (B * G) (A * g) = fromCols B A * fromBlocks G 0 0 g := by
    rw [fromCols_mul_fromBlocks]
    simp
  have hj : joinedMatrix h (B * G) (A * g) =
      joinedMatrix h B A * (fromBlocks G 0 0 g).submatrix e.symm e.symm := by
    unfold joinedMatrix
    rw [← he, hm, submatrix_mul_equiv]
  rw [hj, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem det_transpose_mul_self_ne_zero {B : Matrix (Fin q) (Fin s) ℝ}
    (hB : Injective B.mulVec) : (Bᵀ * B).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine hv (hB ?_)
  rw [mulVec_zero]
  have h1 : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h0, zero_dotProduct]
  exact dotProduct_self_eq_zero.mp h1

theorem injective_mulVec_joinedMatrix (h : s + k = q) {B : Matrix (Fin q) (Fin s) ℝ}
    (hB : Injective B.mulVec) {A : Matrix (Fin q) (Fin k) ℝ} (hA : Aᵀ * A = 1)
    (ho : Bᵀ * A = 0) : (joinedMatrix h B A).det ≠ 0 := by
  set e := finSumFinEquiv.trans (finCongr h) with he
  intro h0
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr h0
  set w := v ∘ e with hw
  have h1 : B *ᵥ (w ∘ Sum.inl) + A *ᵥ (w ∘ Sum.inr) = 0 := by
    rw [← fromCols_mulVec]
    have h2 : joinedMatrix h B A *ᵥ v = fromCols B A *ᵥ w := by
      unfold joinedMatrix
      rw [← he, submatrix_mulVec_equiv]
      rfl
    rw [← h2, hz]
  have hAo : Aᵀ * B = 0 := by
    have := congrArg Matrix.transpose ho
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have hr : w ∘ Sum.inr = 0 := by
    have h2 := congrArg (fun u => Aᵀ *ᵥ u) h1
    rwa [mulVec_add, mulVec_mulVec, mulVec_mulVec, hAo, hA, zero_mulVec, one_mulVec, zero_add,
      mulVec_zero] at h2
  have hl : w ∘ Sum.inl = 0 := by
    rw [hr, mulVec_zero, add_zero] at h1
    exact hB (h1.trans (mulVec_zero B).symm)
  refine hv (funext fun i => ?_)
  obtain ⟨j, rfl⟩ := e.surjective i
  rcases j with j | j
  · exact congrFun hl j
  · exact congrFun hr j

theorem exists_complementColumns (h : s + k = q) {B : Matrix (Fin q) (Fin s) ℝ}
    (hB : Injective B.mulVec) : ∃ A : Frame q k, Bᵀ * A.1 = 0 := by
  set v : Fin s → EuclideanSpace ℝ (Fin q) := matrixColumns B with hv
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin q)) := Submodule.span ℝ (range v) with hS
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : B *ᵥ c = 0 := by
      funext a
      have e := congrArg (fun u : EuclideanSpace ℝ (Fin q) => u a) hc
      change (∑ i, c i • v i : EuclideanSpace ℝ (Fin q)) a = 0 at e
      rw [WithLp.ofLp_sum, Finset.sum_apply] at e
      refine Eq.trans ?_ e
      change ∑ i, B a i * c i = ∑ i, c i * B a i
      exact Finset.sum_congr rfl fun i _ => mul_comm (B a i) (c i)
    exact congrFun (hB (h0.trans (mulVec_zero B).symm))
  have hfin : Module.finrank ℝ Sᗮ = k := by
    have h1 := S.finrank_add_finrank_orthogonal
    rw [hS, finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin, ← hS] at h1
    omega
  let b := (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hfin)
  set u : Fin k → EuclideanSpace ℝ (Fin q) := fun i => (b i : EuclideanSpace ℝ (Fin q)) with hu
  have ho : Orthonormal ℝ u := b.orthonormal.comp_linearIsometry Sᗮ.subtypeₗᵢ
  refine ⟨⟨columnsMatrix u, columnsMatrix_frame ho⟩, ?_⟩
  ext i j
  have h1 : inner ℝ (v i) (u j) = 0 :=
    Submodule.mem_orthogonal _ _ |>.mp (b j).2 _ (Submodule.subset_span (mem_range_self i))
  rw [PiLp.inner_apply] at h1
  rw [mul_apply, Matrix.zero_apply, ← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact mul_comm (B a i) (u j a)

theorem exists_isOrientedComplement (h : s + k = q) (hk : 0 < k)
    {B : Matrix (Fin q) (Fin s) ℝ} (hB : Injective B.mulVec) :
    ∃ A : Frame q k, IsOrientedComplement h B A := by
  obtain ⟨A, hA⟩ := exists_complementColumns h hB
  have h0 := injective_mulVec_joinedMatrix h hB A.2 hA
  rcases lt_or_gt_of_ne h0 with hn | hp
  swap
  · exact ⟨A, hA, hp⟩
  set g : Matrix (Fin k) (Fin k) ℝ := diagonal fun i => if i = ⟨0, hk⟩ then -1 else 1 with hg
  have hgg : gᵀ * g = 1 := by
    rw [hg, diagonal_transpose, diagonal_mul_diagonal]
    refine (congrArg diagonal (funext fun i => ?_)).trans diagonal_one
    split_ifs <;> norm_num
  have hgd : g.det = -1 := by
    rw [hg, det_diagonal, Finset.prod_ite_eq' Finset.univ (⟨0, hk⟩ : Fin k) fun _ => (-1 : ℝ)]
    exact ite_eq_left (Finset.mem_univ _)
  refine ⟨⟨A.1 * g, ?_⟩, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᵀ, A.2, Matrix.one_mul, hgg]
  · rw [← Matrix.mul_assoc, hA, Matrix.zero_mul]
  · have e := joinedMatrix_mul h B A.1 1 g
    rw [Matrix.mul_one, det_one, one_mul] at e
    change 0 < (joinedMatrix h B (A.1 * g)).det
    rw [e, hgd]
    linarith

theorem exists_transition_of_isOrientedComplement (h : s + k = q)
    {B : Matrix (Fin q) (Fin s) ℝ} {A A' : Frame q k}
    (hA : IsOrientedComplement h B A) (hA' : Bᵀ * A'.1 = 0) :
    ∃ g : Matrix (Fin k) (Fin k) ℝ, A'.1 = A.1 * g ∧ gᵀ * g = 1 ∧
      (joinedMatrix h B A'.1).det = (joinedMatrix h B A.1).det * g.det := by
  set J := joinedMatrix h B A.1 with hJ
  have hJd : J.det ≠ 0 := hA.det_pos.ne'
  set g : Matrix (Fin k) (Fin k) ℝ := A.1ᵀ * A'.1 with hg
  have key : A'.1 = A.1 * g := by
    have h1 : Jᵀ * (A'.1 - A.1 * g) = 0 := by
      set e := finSumFinEquiv.trans (finCongr h) with he
      have hJt : Jᵀ = (fromRows Bᵀ A.1ᵀ).submatrix e.symm id := by
        rw [hJ]
        unfold joinedMatrix
        rw [← he, transpose_submatrix, transpose_fromCols]
      have hz : fromRows Bᵀ A.1ᵀ * (A'.1 - A.1 * g) = 0 := by
        rw [fromRows_mul]
        have h2 : Bᵀ * (A'.1 - A.1 * g) = 0 := by
          rw [Matrix.mul_sub, hA', ← Matrix.mul_assoc, hA.orthogonal, Matrix.zero_mul, sub_zero]
        have h3 : A.1ᵀ * (A'.1 - A.1 * g) = 0 := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, A.2, Matrix.one_mul, sub_self]
        rw [h2, h3, fromRows_zero]
      rw [hJt, show (fromRows Bᵀ A.1ᵀ).submatrix e.symm id * (A'.1 - A.1 * g) =
        (fromRows Bᵀ A.1ᵀ * (A'.1 - A.1 * g)).submatrix e.symm id from rfl, hz, submatrix_zero]
      rfl
    have h4 : (Jᵀ)⁻¹ * (Jᵀ * (A'.1 - A.1 * g)) = A'.1 - A.1 * g := by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ (by rw [det_transpose]; exact hJd.isUnit),
        Matrix.one_mul]
    rw [h1, Matrix.mul_zero] at h4
    exact sub_eq_zero.mp h4.symm
  refine ⟨g, key, ?_, ?_⟩
  · have h1 := A'.2
    rw [key, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᵀ, A.2, Matrix.one_mul] at h1
    exact h1
  · have e := joinedMatrix_mul h B A.1 1 g
    rw [Matrix.mul_one, det_one, one_mul] at e
    rw [key]
    exact e

theorem quotient_eq_of_isOrientedComplement (h : s + k = q) {B : Matrix (Fin q) (Fin s) ℝ}
    {A A' : Frame q k} (hA : IsOrientedComplement h B A)
    (hA' : IsOrientedComplement h B A') :
    Quotient.mk (frameSetoid q k) A = Quotient.mk (frameSetoid q k) A' := by
  obtain ⟨g, hg, hgg, hd⟩ := exists_transition_of_isOrientedComplement h hA hA'.orthogonal
  have hgd : g.det * g.det = 1 := by
    have := congrArg det hgg
    rwa [det_mul, det_transpose, det_one] at this
  have hgp : 0 < g.det := by
    have h1 := hA'.det_pos
    rw [hd] at h1
    exact pos_of_mul_pos_right h1 hA.det_pos.le
  have h1 : g.det = 1 := by
    rcases mul_self_eq_one_iff.mp hgd with h1 | h1
    · exact h1
    · rw [h1] at hgp
      norm_num at hgp
  exact Quotient.sound ⟨g, mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr hgg, h1⟩, hg⟩

def orientedComplement (h : s + k = q) (hk : 0 < k) (B : Matrix (Fin q) (Fin s) ℝ)
    (hB : Injective B.mulVec) : OrientedPlane q k :=
  Quotient.mk (frameSetoid q k) (exists_isOrientedComplement h hk hB).choose

theorem orientedComplement_eq (h : s + k = q) (hk : 0 < k) {B : Matrix (Fin q) (Fin s) ℝ}
    (hB : Injective B.mulVec) {A : Frame q k} (hA : IsOrientedComplement h B A) :
    orientedComplement h hk B hB = Quotient.mk (frameSetoid q k) A :=
  quotient_eq_of_isOrientedComplement h (exists_isOrientedComplement h hk hB).choose_spec hA

theorem orientedComplement_mul (h : s + k = q) (hk : 0 < k) {B : Matrix (Fin q) (Fin s) ℝ}
    (hB : Injective B.mulVec) {G : Matrix (Fin s) (Fin s) ℝ} (hG : 0 < G.det)
    (hBG : Injective (B * G).mulVec) :
    orientedComplement h hk (B * G) hBG = orientedComplement h hk B hB := by
  obtain ⟨A, hA⟩ := exists_isOrientedComplement h hk hB
  rw [orientedComplement_eq h hk hB hA]
  refine orientedComplement_eq h hk hBG ⟨?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, hA.orthogonal, Matrix.mul_zero]
  · have e := joinedMatrix_mul h B A.1 G 1
    rw [Matrix.mul_one, det_one, mul_one] at e
    rw [e]
    exact mul_pos hA.det_pos hG

theorem continuous_orientedComplement {X : Type*} [TopologicalSpace X] (h : s + k = q)
    (hk : 0 < k) (B : X → Matrix (Fin q) (Fin s) ℝ) (hc : Continuous B)
    (hB : ∀ x, Injective (B x).mulVec) :
    Continuous fun x => orientedComplement h hk (B x) (hB x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨A₀, hA₀⟩ := exists_isOrientedComplement h hk (hB x₀)
  set P : X → Matrix (Fin q) (Fin q) ℝ := fun x => B x * (((B x)ᵀ * B x)⁻¹ * (B x)ᵀ) with hP
  have hPc : Continuous P := by
    have hG : Continuous fun x => (B x)ᵀ * B x := hc.matrix_transpose.matrix_mul hc
    have hi : Continuous fun x => ((B x)ᵀ * B x)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (hG.matrix_det.inv₀ fun x => det_transpose_mul_self_ne_zero (hB x)).smul
        hG.matrix_adjugate
    exact hc.matrix_mul (hi.matrix_mul hc.matrix_transpose)
  have hBP : ∀ x, (B x)ᵀ * (1 - P x) = 0 := by
    intro x
    have h1 : (B x)ᵀ * P x = (B x)ᵀ := by
      change (B x)ᵀ * (B x * (((B x)ᵀ * B x)⁻¹ * (B x)ᵀ)) = (B x)ᵀ
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        mul_nonsing_inv _ (det_transpose_mul_self_ne_zero (hB x)).isUnit, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_self]
  set C : X → Matrix (Fin q) (Fin k) ℝ := fun x => (1 - P x) * A₀.1 with hC
  have hCc : Continuous C := (continuous_const.sub hPc).matrix_mul continuous_const
  have hCB : ∀ x, (B x)ᵀ * C x = 0 := fun x => by
    rw [hC]
    dsimp only
    rw [← Matrix.mul_assoc, hBP, Matrix.zero_mul]
  have hC0 : C x₀ = A₀.1 := by
    have h1 : P x₀ * A₀.1 = 0 := by
      change B x₀ * (((B x₀)ᵀ * B x₀)⁻¹ * (B x₀)ᵀ) * A₀.1 = 0
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hA₀.orthogonal, Matrix.mul_zero, Matrix.mul_zero]
    rw [hC]
    dsimp only
    rw [Matrix.sub_mul, Matrix.one_mul, h1, sub_zero]
  set U : Set X := {x | ((C x)ᵀ * C x).det ≠ 0} with hU
  have hUo : IsOpen U :=
    isOpen_ne.preimage (hCc.matrix_transpose.matrix_mul hCc).matrix_det
  have hx₀ : x₀ ∈ U := by
    change ((C x₀)ᵀ * C x₀).det ≠ 0
    rw [hC0, A₀.2, det_one]
    exact one_ne_zero
  have hind : ∀ x : U, LinearIndependent ℝ (matrixColumns (C x.1)) := by
    intro x
    rw [Fintype.linearIndependent_iff]
    intro c hc0
    have h0 : C x.1 *ᵥ c = 0 := by
      funext a
      have e := congrArg (fun u : EuclideanSpace ℝ (Fin q) => u a) hc0
      change (∑ i, c i • matrixColumns (C x.1) i : EuclideanSpace ℝ (Fin q)) a = 0 at e
      rw [WithLp.ofLp_sum, Finset.sum_apply] at e
      refine Eq.trans ?_ e
      change ∑ i, C x.1 a i * c i = ∑ i, c i * C x.1 a i
      exact Finset.sum_congr rfl fun i _ => mul_comm (C x.1 a i) (c i)
    have h1 : ((C x.1)ᵀ * C x.1) *ᵥ c = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
    exact congrFun (eq_zero_of_mulVec_eq_zero x.2 h1)
  set F : U → Frame q k := fun x => orthonormalize (C x.1) (hind x) with hF
  have hFc : Continuous F :=
    continuous_orthonormalize (fun x : U => C x.1) (hCc.comp continuous_subtype_val) hind
  have hFB : ∀ x : U, (B x.1)ᵀ * (F x).1 = 0 := by
    intro x
    ext i j
    set w : EuclideanSpace ℝ (Fin q) := matrixColumns (B x.1) i with hw
    have h1 : ∀ v ∈ Submodule.span ℝ (range (matrixColumns (C x.1))), inner ℝ w v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨l, rfl⟩ := hv
        have e := congrFun (congrFun (hCB x.1) i) l
        rw [mul_apply, Matrix.zero_apply] at e
        rw [PiLp.inner_apply, ← e]
        exact Finset.sum_congr rfl fun a _ => mul_comm (C x.1 a l) (B x.1 a i)
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul r a _ ha => rw [inner_smul_right, ha, mul_zero]
    have h2 : matrixColumns (F x).1 j ∈
        Submodule.span ℝ (range (matrixColumns (C x.1))) := by
      have e : matrixColumns (F x).1 j =
          InnerProductSpace.gramSchmidtNormed ℝ (matrixColumns (C x.1)) j := rfl
      rw [e, ← InnerProductSpace.span_gramSchmidt ℝ (matrixColumns (C x.1))]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
    have h3 := h1 _ h2
    rw [PiLp.inner_apply] at h3
    rw [mul_apply, Matrix.zero_apply, ← h3]
    exact Finset.sum_congr rfl fun a _ => mul_comm (B x.1 a i) ((F x).1 a j)
  set d : U → ℝ := fun x => (joinedMatrix h (B x.1) (F x).1).det with hd
  have hdc : Continuous d := by
    refine Continuous.matrix_det (Continuous.matrix_submatrix ?_ _ _)
    refine continuous_matrix fun i j => ?_
    rcases j with j | j
    · exact (hc.comp continuous_subtype_val).matrix_elem i j
    · exact (continuous_subtype_val.comp hFc).matrix_elem i j
  have hd0 : 0 < d ⟨x₀, hx₀⟩ := by
    have e : F ⟨x₀, hx₀⟩ = A₀ := by
      have hA₀i : LinearIndependent ℝ (matrixColumns A₀.1) :=
        (matrixColumns_orthonormal A₀.2).linearIndependent
      have h1 : ∀ (M : Matrix (Fin q) (Fin k) ℝ) (hM : LinearIndependent ℝ (matrixColumns M)),
          M = A₀.1 → orthonormalize M hM = A₀ := by
        rintro M hM rfl
        exact orthonormalize_frame A₀ hM
      exact h1 _ _ hC0
    change 0 < (joinedMatrix h (B x₀) (F ⟨x₀, hx₀⟩).1).det
    rw [e]
    exact hA₀.det_pos
  have hev : ∀ᶠ x : U in 𝓝 ⟨x₀, hx₀⟩, 0 < d x :=
    hdc.continuousAt.eventually (lt_mem_nhds hd0)
  have hres : ContinuousAt (fun x : U => orientedComplement h hk (B x.1) (hB x.1))
      ⟨x₀, hx₀⟩ := by
    refine (continuous_quotient_mk'.comp hFc).continuousAt.congr (hev.mono fun x hx => ?_)
    exact (orientedComplement_eq h hk (hB x.1) ⟨hFB x, hx⟩).symm
  exact (hUo.isOpenEmbedding_subtypeVal.continuousAt_iff
    (x := (⟨x₀, hx₀⟩ : U))).mp hres

end Novikov.HomotopySphere
