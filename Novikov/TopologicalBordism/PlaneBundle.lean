module

public import Novikov.GaussMapClasses
public import Novikov.FiberLinear
public import Novikov.SerreClass.Projection.PlaneSeparation
public import Novikov.SerreClass.Sphere.Grassmann
public import Novikov.TopologicalBordism.NormalBundle

@[expose] public section

noncomputable section

open Set Topology Matrix Function
open scoped InnerProductSpace

namespace Novikov

theorem det_of_mem_special {k : ℕ} {g : Matrix (Fin k) (Fin k) ℝ}
    (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ) : g.det = 1 :=
  (mem_specialOrthogonalGroup_iff.mp hg).2

variable {q e p : ℕ}

def planeDomain (A : Frame q e) : Set (OrientedPlane q e) :=
  Quotient.mk (frameSetoid q e) '' {B : Frame q e | 0 < (A.1ᵀ * B.1).det}

theorem mk_mem_planeDomain {A B : Frame q e} :
    Quotient.mk (frameSetoid q e) B ∈ planeDomain A ↔ 0 < (A.1ᵀ * B.1).det := by
  constructor
  · rintro ⟨B', hB', h⟩
    obtain ⟨g, hg, hA⟩ := Quotient.exact h
    have e1 : (A.1ᵀ * B.1).det = (A.1ᵀ * B'.1).det := by
      rw [hA, ← Matrix.mul_assoc, det_mul, det_of_mem_special hg, mul_one]
    exact e1 ▸ hB'
  · exact fun h => ⟨B, h, rfl⟩

theorem isOpen_planeDomain (A : Frame q e) : IsOpen (planeDomain A) := by
  refine isOpenQuotientMap_orientedPlane.isOpenMap _ (isOpen_lt continuous_const ?_)
  exact (continuous_const.matrix_mul continuous_subtype_val).matrix_det

theorem mem_planeDomain_self (A : Frame q e) : Quotient.mk (frameSetoid q e) A ∈ planeDomain A := by
  refine mk_mem_planeDomain.mpr ?_
  rw [A.2, det_one]
  exact one_pos

structure PlaneComplement (A : Frame q e) (p : ℕ) where
  C : Matrix (Fin q) (Fin p) ℝ
  orthonormal : Cᵀ * C = 1
  sum : A.1 * A.1ᵀ + C * Cᵀ = 1
  orthogonal : Cᵀ * A.1 = 0

theorem nonempty_planeComplement (hq : q = e + p) (A : Frame q e) : Nonempty (PlaneComplement A p) := by
  obtain ⟨C, hC, hCC⟩ := exists_complementFrame hq (Quotient.mk (frameSetoid q e) A)
  change C * Cᵀ = 1 - A.1 * A.1ᵀ at hCC
  refine ⟨⟨C, hC, ?_, ?_⟩⟩
  · rw [hCC]
    abel
  · have h : C * (Cᵀ * A.1) = 0 := by
      rw [← Matrix.mul_assoc, hCC, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, A.2,
        Matrix.mul_one, sub_self]
    have h2 := congrArg (fun M => Cᵀ * M) h
    simpa [← Matrix.mul_assoc, hC] using h2

def planeComplement (hq : q = e + p) (A : Frame q e) : PlaneComplement A p :=
  Classical.choice (nonempty_planeComplement hq A)

def planeMatrix {A : Frame q e} (c : PlaneComplement A p) (Y : Matrix (Fin p) (Fin e) ℝ) :
    Matrix (Fin q) (Fin e) ℝ := A.1 + c.C * Y

theorem transpose_mul_planeMatrix {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) : A.1ᵀ * planeMatrix c Y = 1 := by
  have h : A.1ᵀ * c.C = 0 := by
    have h := congrArg transpose c.orthogonal
    simpa using h
  rw [planeMatrix, Matrix.mul_add, A.2, ← Matrix.mul_assoc, h, Matrix.zero_mul, add_zero]

theorem linearIndependent_planeMatrix {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) : LinearIndependent ℝ (matrixColumns (planeMatrix c Y)) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have h : planeMatrix c Y *ᵥ w = 0 := by
    funext a
    have h' := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v a) hw
    change (∑ i, w i • matrixColumns (planeMatrix c Y) i : EuclideanSpace ℝ (Fin q)) a = 0 at h'
    rw [WithLp.ofLp_sum, Finset.sum_apply] at h'
    refine Eq.trans ?_ h'
    change ∑ i, planeMatrix c Y a i * w i = ∑ i, w i * planeMatrix c Y a i
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := congrArg (fun v => A.1ᵀ *ᵥ v) h
  rw [mulVec_mulVec, transpose_mul_planeMatrix, one_mulVec, mulVec_zero] at h2
  exact congrFun h2

def planeFrame {A : Frame q e} (c : PlaneComplement A p) (Y : Matrix (Fin p) (Fin e) ℝ) :
    Frame q e := orthonormalize (planeMatrix c Y) (linearIndependent_planeMatrix c Y)

theorem continuous_planeFrame {A : Frame q e} (c : PlaneComplement A p) :
    Continuous (planeFrame c) :=
  continuous_orthonormalize (planeMatrix c)
    (continuous_const.add (continuous_const.matrix_mul continuous_id)) _

theorem exists_planeFrame_eq_mul {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) :
    ∃ T : Matrix (Fin e) (Fin e) ℝ, (planeFrame c Y).1 = planeMatrix c Y * T := by
  let M := planeMatrix c Y
  have hmem (i : Fin e) : InnerProductSpace.gramSchmidtNormed ℝ (matrixColumns M) i ∈
      Submodule.span ℝ (range (matrixColumns M)) := by
    rw [← InnerProductSpace.span_gramSchmidt ℝ (matrixColumns M),
      ← InnerProductSpace.span_gramSchmidtNormed_range]
    exact Submodule.subset_span (mem_range_self i)
  choose w hw using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem i)
  refine ⟨Matrix.of fun j i => w i j, ?_⟩
  ext a i
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin q) => v a) (hw i)
  change (∑ j, w i j • matrixColumns M j : EuclideanSpace ℝ (Fin q)) a =
    InnerProductSpace.gramSchmidtNormed ℝ (matrixColumns M) i a at h
  rw [WithLp.ofLp_sum, Finset.sum_apply] at h
  change InnerProductSpace.gramSchmidtNormed ℝ (matrixColumns M) i a = ∑ j, M a j * w i j
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem transpose_mul_planeFrame {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) {T : Matrix (Fin e) (Fin e) ℝ}
    (hT : (planeFrame c Y).1 = planeMatrix c Y * T) : A.1ᵀ * (planeFrame c Y).1 = T := by
  rw [hT, ← Matrix.mul_assoc, transpose_mul_planeMatrix, Matrix.one_mul]

theorem det_transpose_mul_planeFrame_ne {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) : (A.1ᵀ * (planeFrame c Y).1).det ≠ 0 := by
  obtain ⟨T, hT⟩ := exists_planeFrame_eq_mul c Y
  rw [transpose_mul_planeFrame c Y hT]
  intro h0
  have h := (planeFrame c Y).2
  have h2 := congrArg det h
  nth_rewrite 2 [hT] at h2
  rw [det_one, ← Matrix.mul_assoc, det_mul, h0, mul_zero] at h2
  exact zero_ne_one h2

theorem det_transpose_mul_planeFrame_pos {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) : 0 < (A.1ᵀ * (planeFrame c Y).1).det := by
  let δ : Matrix (Fin p) (Fin e) ℝ → ℝ := fun Z => (A.1ᵀ * (planeFrame c Z).1).det
  have hδ : Continuous δ := (continuous_const.matrix_mul
    (continuous_subtype_val.comp (continuous_planeFrame c))).matrix_det
  have h0 : δ 0 = 1 := by
    have hM : planeMatrix c 0 = A.1 := by rw [planeMatrix, Matrix.mul_zero, add_zero]
    have hF : planeFrame c 0 = A := by
      have hl : LinearIndependent ℝ (matrixColumns A.1) := hM ▸ linearIndependent_planeMatrix c 0
      have e : planeFrame c 0 = orthonormalize A.1 hl := by
        unfold planeFrame
        congr 1
      rw [e, orthonormalize_frame A hl]
    change (A.1ᵀ * (planeFrame c 0).1).det = 1
    rw [hF, A.2, det_one]
  by_contra hn
  have : PreconnectedSpace (Matrix (Fin p) (Fin e) ℝ) :=
    inferInstanceAs (PreconnectedSpace (Fin p → Fin e → ℝ))
  obtain ⟨Z, hZ⟩ : ∃ Z, δ Z = 0 :=
    intermediate_value_univ Y 0 hδ ⟨not_lt.mp hn, h0 ▸ zero_le_one⟩
  exact det_transpose_mul_planeFrame_ne c Z hZ

def planeOfMatrix {A : Frame q e} (c : PlaneComplement A p) (Y : Matrix (Fin p) (Fin e) ℝ) :
    OrientedPlane q e := Quotient.mk _ (planeFrame c Y)

theorem planeOfMatrix_mem {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) : planeOfMatrix c Y ∈ planeDomain A :=
  mk_mem_planeDomain.mpr (det_transpose_mul_planeFrame_pos c Y)

def planeMatrixCoordinate {A : Frame q e} (c : PlaneComplement A p) :
    OrientedPlane q e → Matrix (Fin p) (Fin e) ℝ :=
  Quotient.lift (fun B => c.Cᵀ * B.1 * (A.1ᵀ * B.1)⁻¹) fun B B' h => by
    obtain ⟨g, hg, h⟩ := h
    have hg1 : g * g⁻¹ = 1 := mul_nonsing_inv g (by rw [det_of_mem_special hg]; exact isUnit_one)
    change c.Cᵀ * B.1 * (A.1ᵀ * B.1)⁻¹ = c.Cᵀ * B'.1 * (A.1ᵀ * B'.1)⁻¹
    rw [h, ← Matrix.mul_assoc A.1ᵀ, Matrix.mul_inv_rev, ← Matrix.mul_assoc c.Cᵀ,
      Matrix.mul_assoc (c.Cᵀ * B.1) g, ← Matrix.mul_assoc g, hg1, Matrix.one_mul]

theorem planeMatrixCoordinate_planeOfMatrix {A : Frame q e} (c : PlaneComplement A p)
    (Y : Matrix (Fin p) (Fin e) ℝ) : planeMatrixCoordinate c (planeOfMatrix c Y) = Y := by
  obtain ⟨T, hT⟩ := exists_planeFrame_eq_mul c Y
  have hAF := transpose_mul_planeFrame c Y hT
  have hTu : IsUnit T.det := by
    rw [← hAF]
    exact isUnit_iff_ne_zero.mpr (det_transpose_mul_planeFrame_ne c Y)
  change c.Cᵀ * (planeFrame c Y).1 * (A.1ᵀ * (planeFrame c Y).1)⁻¹ = Y
  rw [hAF, hT, ← Matrix.mul_assoc, Matrix.mul_assoc (c.Cᵀ * planeMatrix c Y),
    mul_nonsing_inv T hTu, Matrix.mul_one, planeMatrix, Matrix.mul_add, c.orthogonal,
    ← Matrix.mul_assoc, c.orthonormal, Matrix.one_mul, zero_add]

theorem planeOfMatrix_planeMatrixCoordinate {A : Frame q e} (c : PlaneComplement A p)
    {P : OrientedPlane q e} (hP : P ∈ planeDomain A) :
    planeOfMatrix c (planeMatrixCoordinate c P) = P := by
  obtain ⟨B, rfl⟩ := Quotient.exists_rep P
  have hd := mk_mem_planeDomain.mp hP
  let G := (A.1ᵀ * B.1)⁻¹
  have hu : IsUnit (A.1ᵀ * B.1).det := isUnit_iff_ne_zero.mpr hd.ne'
  have hG : A.1ᵀ * B.1 * G = 1 := mul_nonsing_inv _ hu
  have hGd : 0 < G.det := by
    change 0 < ((A.1ᵀ * B.1)⁻¹).det
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.mpr hd
  let Y := c.Cᵀ * B.1 * G
  change planeOfMatrix c Y = Quotient.mk _ B
  have hM : planeMatrix c Y = B.1 * G := by
    have h1 : c.C * c.Cᵀ = 1 - A.1 * A.1ᵀ := eq_sub_of_add_eq' c.sum
    have h2 : c.C * Y = B.1 * G - A.1 := by
      change c.C * (c.Cᵀ * B.1 * G) = _
      rw [Matrix.mul_assoc c.Cᵀ, ← Matrix.mul_assoc c.C, h1, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_assoc A.1, ← Matrix.mul_assoc A.1ᵀ, hG, Matrix.mul_one]
    rw [planeMatrix, h2]
    abel
  obtain ⟨T, hT⟩ := exists_planeFrame_eq_mul c Y
  have hTd : 0 < T.det := by
    rw [← transpose_mul_planeFrame c Y hT]
    exact det_transpose_mul_planeFrame_pos c Y
  have hF : (planeFrame c Y).1 = B.1 * (G * T) := by rw [hT, hM, Matrix.mul_assoc]
  have ho : (G * T)ᵀ * (G * T) = 1 := by
    have h := (planeFrame c Y).2
    rw [hF, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B.1ᵀ, B.2, Matrix.one_mul] at h
    exact h
  have hmem : G * T ∈ specialOrthogonalGroup (Fin e) ℝ := by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' (Fin e) ℝ).mpr ho, ?_⟩
    have h := congrArg det ho
    rw [det_mul, det_transpose, det_one] at h
    have hp : 0 < (G * T).det := by
      rw [det_mul]
      exact mul_pos hGd hTd
    nlinarith
  exact (Quotient.sound (s := frameSetoid q e)
    (show B ≈ planeFrame c Y from ⟨G * T, hmem, hF⟩)).symm

theorem continuousOn_planeMatrixCoordinate {A : Frame q e} (c : PlaneComplement A p) :
    ContinuousOn (planeMatrixCoordinate c) (planeDomain A) := by
  have hq : IsQuotientMap (Quotient.mk (frameSetoid q e)) := isQuotientMap_quot_mk
  refine (hq.continuousOn_isOpen_iff (isOpen_planeDomain A)).mpr ?_
  intro B hB
  have hd := mk_mem_planeDomain.mp hB
  refine ContinuousAt.continuousWithinAt ?_
  change ContinuousAt (fun B : Frame q e => c.Cᵀ * B.1 * (A.1ᵀ * B.1)⁻¹) B
  have h1 : Continuous fun B : Frame q e => c.Cᵀ * B.1 :=
    continuous_const.matrix_mul continuous_subtype_val
  have h2 : Continuous fun B : Frame q e => A.1ᵀ * B.1 :=
    continuous_const.matrix_mul continuous_subtype_val
  have h3 : ContinuousAt (fun B : Frame q e => (A.1ᵀ * B.1)⁻¹) B :=
    (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd.ne')).comp h2.continuousAt
  exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
    (h1.continuousAt.prodMk h3)

def planeMatrixHomeomorph (p e : ℕ) : Matrix (Fin p) (Fin e) ℝ ≃ₜ (Fin (p * e) → ℝ) where
  toFun M i := M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  invFun v := Matrix.of fun a b => v (finProdFinEquiv (a, b))
  left_inv M := by
    ext a b
    simp
  right_inv v := funext fun i => congrArg v (finProdFinEquiv.apply_symm_apply i)
  continuous_toFun := continuous_pi fun i =>
    (continuous_apply (finProdFinEquiv.symm i).2).comp (continuous_apply (finProdFinEquiv.symm i).1)
  continuous_invFun := continuous_matrix fun a b => continuous_apply (finProdFinEquiv (a, b))

def orientedPlaneChart (hq : q = e + p) (A : Frame q e) :
    OpenPartialHomeomorph (OrientedPlane q e) (Fin (p * e) → ℝ) where
  toFun P := planeMatrixHomeomorph p e (planeMatrixCoordinate (planeComplement hq A) P)
  invFun v := planeOfMatrix (planeComplement hq A) ((planeMatrixHomeomorph p e).symm v)
  source := planeDomain A
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := planeOfMatrix_mem _ _
  left_inv' P hP := by
    rw [Homeomorph.symm_apply_apply]
    exact planeOfMatrix_planeMatrixCoordinate _ hP
  right_inv' v _ := by
    rw [planeMatrixCoordinate_planeOfMatrix, Homeomorph.apply_symm_apply]
  open_source := isOpen_planeDomain A
  open_target := isOpen_univ
  continuousOn_toFun := (planeMatrixHomeomorph p e).continuous.comp_continuousOn
    (continuousOn_planeMatrixCoordinate _)
  continuousOn_invFun := (continuous_quotient_mk'.comp ((continuous_planeFrame _).comp
    (planeMatrixHomeomorph p e).symm.continuous)).continuousOn

theorem isEuclideanNeighborhoodRetract_orientedPlane (hq : q = e + p) :
    IsEuclideanNeighborhoodRetract (OrientedPlane q e) := by
  have : CompactSpace (Frame q e) := Serre.compactSpace_frame q e
  have : CompactSpace (OrientedPlane q e) := Quotient.compactSpace
  have : ChartedSpace (Fin (p * e) → ℝ) (OrientedPlane q e) :=
    { atlas := range (orientedPlaneChart hq)
      chartAt := fun P => orientedPlaneChart hq P.out
      mem_chart_source := fun P => by
        have h := mem_planeDomain_self P.out
        rwa [P.out_eq] at h
      chart_mem_atlas := fun _ => mem_range_self _ }
  exact isEuclideanNeighborhoodRetract_of_compactManifold (p * e) _

theorem exists_planeSection (hq : q = e + p) (A : Frame q e) :
    ∃ s : OrientedPlane q e → Frame q e, ContinuousOn s (planeDomain A) ∧
      ∀ P ∈ planeDomain A, Quotient.mk (frameSetoid q e) (s P) = P :=
  ⟨fun P => planeFrame (planeComplement hq A) (planeMatrixCoordinate (planeComplement hq A) P),
    (continuous_planeFrame _).comp_continuousOn (continuousOn_planeMatrixCoordinate _),
    fun _ hP => planeOfMatrix_planeMatrixCoordinate _ hP⟩

def planeSection (hq : q = e + p) (A : Frame q e) : OrientedPlane q e → Frame q e :=
  Classical.choose (exists_planeSection hq A)

theorem mk_planeSection (hq : q = e + p) (A : Frame q e) {P : OrientedPlane q e}
    (hP : P ∈ planeDomain A) : Quotient.mk (frameSetoid q e) (planeSection hq A P) = P :=
  (Classical.choose_spec (exists_planeSection hq A)).2 P hP

theorem continuousOn_planeSection (hq : q = e + p) (A : Frame q e) :
    ContinuousOn (planeSection hq A) (planeDomain A) :=
  (Classical.choose_spec (exists_planeSection hq A)).1

end Novikov
