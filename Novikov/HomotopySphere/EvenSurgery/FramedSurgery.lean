module

public import Novikov.HomotopySphere.EvenSurgery.RotationDestabilization
public import Novikov.HomotopySphere.EvenSurgery.Closing.BoundaryMatrix
public import Novikov.WallSurgery.Normal.CanSurger
public import Novikov.FiberLinear

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module InnerProductSpace unitInterval
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere CompactManifold IsSmoothOpenEmbedding SurgeryTube Surgery)
open WallSurgery.Normal (ProjectionBundle StableFraming NormalMap SphereDatum tubeModel
  FramingExtends InImmersionClass sphereToBall appendStab)
open Closing

universe u

theorem exists_rotation_homotopy_of_det_pos {X : Type*} [TopologicalSpace X] {N : ℕ}
    (θ : C(X, Matrix (Fin N) (Fin N) ℝ)) (pos : ∀ x, 0 < (θ x).det) :
    ∃ (Q : C(X, Matrix.specialOrthogonalGroup (Fin N) ℝ))
      (H : C(I × X, Matrix (Fin N) (Fin N) ℝ)), (∀ x, H (0, x) = θ x) ∧
        (∀ x, H (1, x) = Q x) ∧ ∀ p, (H p).det ≠ 0 := by
  have independent (x : X) : LinearIndependent ℝ (matrixColumns (θ x)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : θ x *ᵥ c = 0 := by
      funext a
      have e := congrArg (fun u : EuclideanSpace ℝ (Fin N) => u a) hc
      change (∑ i, c i • matrixColumns (θ x) i : EuclideanSpace ℝ (Fin N)) a = 0 at e
      rw [WithLp.ofLp_sum, Finset.sum_apply] at e
      refine Eq.trans ?_ e
      change ∑ i, θ x a i * c i = ∑ i, c i * θ x a i
      exact Finset.sum_congr rfl fun i _ => mul_comm (θ x a i) (c i)
    exact congrFun (eq_zero_of_mulVec_eq_zero (pos x).ne' h0)
  set q : X → Matrix (Fin N) (Fin N) ℝ := fun x => (orthonormalize (θ x) (independent x)).1
    with hq
  have qc : Continuous q :=
    continuous_subtype_val.comp (continuous_orthonormalize θ θ.continuous independent)
  have orth (x) : (q x)ᵀ * q x = 1 := (orthonormalize (θ x) (independent x)).2
  set R : X → Matrix (Fin N) (Fin N) ℝ := fun x => (q x)ᵀ * θ x with hR
  have Rc : Continuous R := qc.matrix_transpose.matrix_mul θ.continuous
  have entry (x i j) : R x i j =
      ⟪gramSchmidtNormed ℝ (matrixColumns (θ x)) i, matrixColumns (θ x) j⟫ := by
    change ∑ a, q x a i * θ x a j = _
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact mul_comm _ _
  have upper (x i j) (h : j < i) : R x i j = 0 := by
    rw [entry, gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℝ _ h, mul_zero]
  have diagonal_ (x i) : 0 < R x i i := by
    have ne : gramSchmidt ℝ (matrixColumns (θ x)) i ≠ 0 := gramSchmidt_ne_zero i (independent x)
    have self : ⟪gramSchmidt ℝ (matrixColumns (θ x)) i, matrixColumns (θ x) i⟫ =
        ‖gramSchmidt ℝ (matrixColumns (θ x)) i‖ ^ 2 := by
      conv_lhs => arg 3; rw [gramSchmidt_def'' ℝ (matrixColumns (θ x)) i]
      rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum, add_eq_left]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [inner_smul_right,
        gramSchmidt_orthogonal ℝ _ (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
    rw [entry, gramSchmidtNormed, inner_smul_left, self]
    have np : 0 < ‖gramSchmidt ℝ (matrixColumns (θ x)) i‖ := norm_pos_iff.mpr ne
    change 0 < (‖gramSchmidt ℝ (matrixColumns (θ x)) i‖ : ℝ)⁻¹ * _
    positivity
  set L : I × X → Matrix (Fin N) (Fin N) ℝ :=
    fun p => (1 - (p.1 : ℝ)) • R p.2 + (p.1 : ℝ) • 1 with hL
  have Lc : Continuous L :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (Rc.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have Ldet (p) : 0 < (L p).det := by
    have tri : (L p).BlockTriangular id := fun i j h => by
      change (1 - (p.1 : ℝ)) * R p.2 i j + (p.1 : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i j = 0
      have off : (1 : Matrix (Fin N) (Fin N) ℝ) i j = 0 := Matrix.one_apply_ne (ne_of_gt h)
      rw [upper p.2 i j h, off, mul_zero, mul_zero, add_zero]
    rw [det_of_isUpperTriangular tri]
    refine Finset.prod_pos fun i _ => ?_
    change 0 < (1 - (p.1 : ℝ)) * R p.2 i i + (p.1 : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i i
    rw [one_apply_eq, mul_one]
    rcases p.1.2.1.eq_or_lt with h0 | h0
    · rw [← h0, sub_zero, one_mul, add_zero]
      exact diagonal_ _ _
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [p.1.2.2]) (diagonal_ _ _).le) h0
  have split (x) : θ x = q x * R x := by
    rw [hR]
    change θ x = q x * ((q x)ᵀ * θ x)
    rw [← Matrix.mul_assoc, mul_eq_one_comm.mp (orth x), Matrix.one_mul]
  have qdet (x) : (q x).det = 1 := by
    have square : (q x).det * (q x).det = 1 := by
      have := congrArg det (orth x)
      rwa [det_mul, det_transpose, det_one] at this
    have Rpos : 0 < (R x).det := by
      have := Ldet (0, x)
      have e : L (0, x) = R x := by
        change (1 - (0 : ℝ)) • R x + (0 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) = R x
        rw [sub_zero, one_smul, zero_smul, add_zero]
      rwa [e] at this
    have qpos : 0 < (q x).det := by
      have h := pos x
      rw [split, det_mul] at h
      exact pos_of_mul_pos_left h Rpos.le
    rcases mul_self_eq_one_iff.mp square with h | h
    · exact h
    · rw [h] at qpos
      norm_num at qpos
  refine ⟨⟨fun x => ⟨q x, mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin N) ℝ).mpr (orth x), qdet x⟩⟩, qc.subtype_mk _⟩,
    ⟨fun p => q p.2 * L p, (qc.comp continuous_snd).matrix_mul Lc⟩, fun x => ?_, fun x => ?_,
    fun p => ?_⟩
  · change q x * ((1 - (0 : ℝ)) • R x + (0 : ℝ) • 1) = θ x
    rw [sub_zero, one_smul, zero_smul, add_zero, ← split]
  · change q x * ((1 - (1 : ℝ)) • R x + (1 : ℝ) • 1) = q x
    rw [sub_self, zero_smul, one_smul, zero_add, Matrix.mul_one]
  · change (q p.2 * L p).det ≠ 0
    rw [det_mul, qdet, one_mul]
    exact (Ldet p).ne'

section Twist

variable {a n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (a + 1))

def fiberAction (α : C(HandleSphere (a + 2), Matrix.specialOrthogonalGroup (Fin (a + 1)) ℝ))
    (z : HandleSphere (a + 2)) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin (α z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)).toContinuousLinearMap

theorem contMDiff_fiberAction
    (M : HandleSphere (a + 2) → Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)
    (hM : ∀ i j, ContMDiff (𝓡 (a + 1)) 𝓘(ℝ, ℝ) ∞ fun u => M u i j) :
    ContMDiff (tubeModel (a + 2) a) 𝓘(ℝ, E) ∞
      fun p : HandleSphere (a + 2) × E => WithLp.toLp 2 (M p.1 *ᵥ WithLp.ofLp p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).contMDiff.comp (contMDiff_pi_module_iff.2 fun i => ?_)
  change ContMDiff _ 𝓘(ℝ, ℝ) ∞ fun p : HandleSphere (a + 2) × E => ∑ j, M p.1 i j * p.2 j
  refine contMDiff_finsetSum fun j _ => ?_
  exact ((hM i j).comp contMDiff_fst).mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (a + 1) => ℝ) j).contDiff.contMDiff.comp contMDiff_snd)

variable (α : C(HandleSphere (a + 2), Matrix.specialOrthogonalGroup (Fin (a + 1)) ℝ))
  (smooth : ∀ i j, ContMDiff (𝓡 (a + 1)) 𝓘(ℝ, ℝ) ∞ fun u =>
    (α u : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) i j)

def fiberTwist : (HandleSphere (a + 2) × E) ≃ₘ⟮tubeModel (a + 2) a, tubeModel (a + 2) a⟯
    (HandleSphere (a + 2) × E) where
  toFun p := (p.1, WithLp.toLp 2
    ((α p.1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) *ᵥ WithLp.ofLp p.2))
  invFun p := (p.1, WithLp.toLp 2
    ((α p.1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)ᵀ *ᵥ WithLp.ofLp p.2))
  left_inv p := by
    refine Prod.ext rfl (WithLp.ofLp_injective 2 ?_)
    change (α p.1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)ᵀ *ᵥ
      ((α p.1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) *ᵥ WithLp.ofLp p.2) = WithLp.ofLp p.2
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin (a + 1)) ℝ).mp
      (mem_specialOrthogonalGroup_iff.mp (α p.1).2).1, one_mulVec]
  right_inv p := by
    refine Prod.ext rfl (WithLp.ofLp_injective 2 ?_)
    change (α p.1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) *ᵥ
      ((α p.1 : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)ᵀ *ᵥ WithLp.ofLp p.2) = WithLp.ofLp p.2
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin (a + 1)) ℝ).mp
      (mem_specialOrthogonalGroup_iff.mp (α p.1).2).1, one_mulVec]
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_fiberAction _ smooth)
  contMDiff_invFun := contMDiff_fst.prodMk
    (contMDiff_fiberAction _ fun i j => smooth j i)

theorem fiberTwist_zero (z : HandleSphere (a + 2)) : fiberTwist α smooth (z, 0) = (z, 0) := by
  refine Prod.ext rfl (WithLp.ofLp_injective 2 ?_)
  exact mulVec_zero (α z : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ)

theorem mfderiv_fiberTwist_zero (z : HandleSphere (a + 2))
    (v : EuclideanSpace ℝ (Fin (a + 2 - 1))) (e : E) :
    mfderiv (tubeModel (a + 2) a) (tubeModel (a + 2) a) (fiberTwist α smooth) (z, 0) (v, e) =
      (v, fiberAction α z e) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine (mfderiv_prod_eq_add_apply ((fiberTwist α smooth).contMDiff.mdifferentiableAt hne)).trans ?_
  have h1 : (fun y : HandleSphere (a + 2) => fiberTwist α smooth (y, (0 : E))) = fun y => (y, 0) :=
    funext fun y => fiberTwist_zero α smooth y
  have h2 : (fun w : E => fiberTwist α smooth (z, w)) = fun w => (z, fiberAction α z w) := rfl
  dsimp only
  rw [h1, h2, mfderiv_prod_left, mfderiv_prodMk mdifferentiableAt_const
    (fiberAction α z).differentiableAt.mdifferentiableAt, mfderiv_const, mfderiv_eq_fderiv,
    (fiberAction α z).fderiv]
  change (v + 0, 0 + fiberAction α z e) = (v, fiberAction α z e)
  rw [add_zero, zero_add]

def fiberTwistTube {V : CompactManifold.{u} (manifoldModel n)} (T : SurgeryTube V (a + 2) a) :
    SurgeryTube V (a + 2) a where
  dim_eq := T.dim_eq
  toFun := T.toFun ∘ fiberTwist α smooth
  isSmoothOpenEmbedding :=
    ⟨T.isSmoothOpenEmbedding.isOpenEmbedding.comp
        (fiberTwist α smooth).toHomeomorph.isOpenEmbedding,
      fun p => IsLocalDiffeomorphAt.comp (hf := (fiberTwist α smooth).isLocalDiffeomorph p)
        (hg := T.isSmoothOpenEmbedding.isLocalDiffeomorph _)⟩

theorem fiberTwistTube_zero {V : CompactManifold.{u} (manifoldModel n)}
    (T : SurgeryTube V (a + 2) a) (z : HandleSphere (a + 2)) :
    (fiberTwistTube α smooth T).toFun (z, 0) = T.toFun (z, 0) :=
  congrArg T.toFun (fiberTwist_zero α smooth z)

theorem mfderiv_fiberTwistTube {V : CompactManifold.{u} (manifoldModel n)}
    (T : SurgeryTube V (a + 2) a) (z : HandleSphere (a + 2))
    (v : EuclideanSpace ℝ (Fin (a + 2 - 1))) (e : E) :
    (show Fin n → ℝ from mfderiv (tubeModel (a + 2) a) (manifoldModel n)
      (fiberTwistTube α smooth T).toFun (z, 0) (v, e)) =
      mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0) (v, fiberAction α z e) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have c := mfderiv_comp_of_eq (I' := tubeModel (a + 2) a) (I'' := manifoldModel n) (g := T.toFun) (f := fiberTwist α smooth) (x := (z, 0))
    (y := (z, 0))
    ((T.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff).mdifferentiableAt hne)
    ((fiberTwist α smooth).contMDiff.mdifferentiableAt hne) (fiberTwist_zero α smooth z)
  have base : ∀ p q : HandleSphere (a + 2) × E, p = q →
      ∀ w : EuclideanSpace ℝ (Fin (a + 2 - 1)) × E,
      (show Fin n → ℝ from mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun p w) =
        mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun q w := by
    rintro p _ rfl w
    rfl
  exact (DFunLike.congr_fun c (v, e)).trans ((base _ _ (fiberTwist_zero α smooth z) _).trans
    (congrArg (mfderiv (tubeModel (a + 2) a) (manifoldModel n) T.toFun (z, 0))
      (mfderiv_fiberTwist_zero α smooth z v e)))

end Twist

end Novikov.HomotopySphere.EvenSurgery
