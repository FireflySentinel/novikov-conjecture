module

public import Novikov.HomotopySphere.EvenSurgery.Closing.FrameHomotopy
public import Novikov.HomotopySphere.EvenSurgery.Closing.Clutching
public import Novikov.FiberLinear
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module InnerProductSpace
open Novikov.Serre
open scoped unitInterval RealInnerProductSpace Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem contDiffAt_gramSchmidt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (v₀ : Fin k → E) (h : LinearIndependent ℝ v₀) (i : Fin k) :
    ContDiffAt ℝ ∞ (fun v : Fin k → E => gramSchmidt ℝ v i) v₀ := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have e : (fun v : Fin k → E => gramSchmidt ℝ v i) = fun v => v i - ∑ j ∈ Finset.Iio i,
        (⟪gramSchmidt ℝ v j, v i⟫ / ⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫) •
          gramSchmidt ℝ v j := by
      funext v
      rw [gramSchmidt_def]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [Submodule.starProjection_singleton, real_inner_self_eq_norm_sq]
      rfl
    rw [e]
    have at_ : ContDiffAt ℝ ∞ (fun v : Fin k → E => v i) v₀ :=
      (contDiff_pi.mp contDiff_id i).contDiffAt
    refine at_.sub (ContDiffAt.sum fun j hj => ?_)
    have hj' := ih j (Finset.mem_Iio.mp hj)
    exact ((hj'.inner ℝ at_).div (hj'.inner ℝ hj')
      (inner_self_ne_zero.mpr (gramSchmidt_ne_zero j h))).smul hj'

theorem contDiffAt_gramSchmidtNormed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v₀ : Fin k → E) (h : LinearIndependent ℝ v₀) (i : Fin k) :
    ContDiffAt ℝ ∞ (fun v : Fin k → E => gramSchmidtNormed ℝ v i) v₀ := by
  have g := contDiffAt_gramSchmidt v₀ h i
  have ne : gramSchmidt ℝ v₀ i ≠ 0 := gramSchmidt_ne_zero i h
  exact ((g.norm ℝ ne).inv (norm_ne_zero_iff.mpr ne)).smul g

theorem det_line_ne_zero {K : ℕ} (A N : Matrix (Fin K) (Fin K) ℝ)
    (hA : A ∈ orthogonalGroup (Fin K) ℝ) (ε : ℝ) (hε : (K : ℝ) * K * ε < 1)
    (close : ∀ i j, |N i j - A i j| ≤ ε) (t : ℝ) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (A + t • (N - A)).det ≠ 0 := by
  intro zero
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.mpr zero
  have : Nonempty (Fin K) := by
    by_contra empty
    exact v0 (funext fun i => absurd ⟨i⟩ empty)
  obtain ⟨i0, -, max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K))
    (fun i : Fin K => (|v i| : ℝ)) Finset.univ_nonempty
  have pos : 0 < |v i0| := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp v0
    exact (abs_pos.mpr hi).trans_le (max i (Finset.mem_univ i))
  set E := t • (N - A) with hE
  have Eb (j l : Fin K) : |E j l| ≤ ε := by
    change |t * (N j l - A j l)| ≤ ε
    rw [abs_mul, abs_of_nonneg t0]
    exact (mul_le_of_le_one_left (abs_nonneg _) t1).trans (close j l)
  have Ev (j : Fin K) : |(E *ᵥ v) j| ≤ K * (ε * |v i0|) := by
    change |∑ l : Fin K, E j l * v l| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin K)) (fun l => |E j l * v l|)
      (ε * |v i0|) fun l _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [abs_mul]
    exact mul_le_mul (Eb j l) (max l (Finset.mem_univ l)) (abs_nonneg _)
      ((abs_nonneg _).trans (Eb j l))
  have back : v = -(Aᵀ *ᵥ (E *ᵥ v)) := by
    have q : A *ᵥ v = -(E *ᵥ v) := by
      rw [add_mulVec] at hv
      exact eq_neg_of_add_eq_zero_left hv
    have o : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' (Fin K) ℝ).mp hA
    calc v = (Aᵀ * A) *ᵥ v := by rw [o, one_mulVec]
      _ = -(Aᵀ *ᵥ (E *ᵥ v)) := by rw [← mulVec_mulVec, q, mulVec_neg]
  have bound : |v i0| ≤ K * (K * (ε * |v i0|)) := by
    conv_lhs => rw [back]
    rw [Pi.neg_apply, abs_neg]
    change |∑ j : Fin K, Aᵀ i0 j * (E *ᵥ v) j| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin K))
      (fun j => |Aᵀ i0 j * (E *ᵥ v) j|) (K * (ε * |v i0|)) fun j _ => ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [abs_mul]
    have one : |Aᵀ i0 j| ≤ 1 := by
      rw [transpose_apply, ← Real.norm_eq_abs]
      exact entry_norm_bound_of_unitary hA j i0
    exact (mul_le_of_le_one_left (abs_nonneg _) one).trans (Ev j)
  have := mul_lt_of_lt_one_left pos hε
  exact absurd bound (not_le.mpr (by linear_combination this))

theorem exists_smooth_rotation_homotopy (s K : ℕ) (hs : 0 < s)
    (a : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin K) ℝ))
    (b0 : HandleSphere (s + 1)) (ha : a b0 = 1) :
    ∃ H : C(I × HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin K) ℝ),
      (∀ u, H (0, u) = a u) ∧ (∀ t, H (t, b0) = 1) ∧
      ∀ i j, ContMDiff (𝓡 s) 𝓘(ℝ, ℝ) ∞ fun u => (H (1, u) : Matrix (Fin K) (Fin K) ℝ) i j := by
  let A (u : HandleSphere (s + 1)) : Matrix (Fin K) (Fin K) ℝ := (a u).1
  have Ac : Continuous A := continuous_subtype_val.comp a.continuous
  let f : C(HandleSphere (s + 1), Fin K → Fin K → ℝ) :=
    ⟨fun u i j => A u i j, continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp Ac)⟩
  set ε : ℝ := 1 / ((K : ℝ) * K + 1) with hε
  have εpos : 0 < ε := by positivity
  have εsmall : (K : ℝ) * K * ε < 1 := by
    rw [hε, mul_one_div, div_lt_one (by positivity)]
    exact lt_add_one _
  obtain ⟨g, hg, -⟩ := f.continuous.exists_contMDiff_approx (𝓡 s) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const fun _ => εpos
  have close (u : HandleSphere (s + 1)) (i j : Fin K) : |g u i j - f u i j| ≤ ε := by
    have h : dist (g u) (f u) < ε := hg u
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (g u i) (f u i) j).trans (dist_le_pi_dist (g u) (f u) i)).trans h.le
  let N (z : I × HandleSphere (s + 1)) : Matrix (Fin K) (Fin K) ℝ :=
    (a z.2 : Matrix (Fin K) (Fin K) ℝ) +
      (z.1 : ℝ) • (Matrix.of (g z.2) - (a z.2 : Matrix (Fin K) (Fin K) ℝ))
  have Ndet (z : I × HandleSphere (s + 1)) : (N z).det ≠ 0 :=
    det_line_ne_zero _ _ (mem_specialOrthogonalGroup_iff.mp (a z.2).2).1 ε εsmall
      (fun i j => close z.2 i j) _ z.1.2.1 z.1.2.2
  have Nc : Continuous N := by
    have ac : Continuous fun z : I × HandleSphere (s + 1) =>
        (a z.2 : Matrix (Fin K) (Fin K) ℝ) := Ac.comp continuous_snd
    have gc : Continuous fun z : I × HandleSphere (s + 1) => Matrix.of (g z.2) :=
      g.contMDiff.continuous.comp continuous_snd
    exact ac.add ((continuous_subtype_val.comp continuous_fst).smul (gc.sub ac))
  have indep (z : I × HandleSphere (s + 1)) : LinearIndependent ℝ (matrixColumns (N z)) := by
    have h := linearIndependent_matrixColumns_mul (M := (1 : Matrix (Fin K) (Fin K) ℝ))
      (by rw [transpose_one, Matrix.one_mul]) (Ndet z)
    rwa [Matrix.mul_one] at h
  let Q (z : I × HandleSphere (s + 1)) : Matrix (Fin K) (Fin K) ℝ :=
    (orthonormalize (N z) (indep z)).1
  have Qc : Continuous Q :=
    continuous_subtype_val.comp (continuous_orthonormalize N Nc indep)
  have Qo (z : I × HandleSphere (s + 1)) : Q z ∈ orthogonalGroup (Fin K) ℝ :=
    (mem_orthogonalGroup_iff' (Fin K) ℝ).mpr (orthonormalize (N z) (indep z)).2
  have Q0 (u : HandleSphere (s + 1)) : Q (0, u) = (a u : Matrix (Fin K) (Fin K) ℝ) := by
    have o : (a u : Matrix (Fin K) (Fin K) ℝ)ᵀ * (a u : Matrix (Fin K) (Fin K) ℝ) = 1 :=
      (mem_orthogonalGroup_iff' (Fin K) ℝ).mp (mem_specialOrthogonalGroup_iff.mp (a u).2).1
    have e : N (0, u) = (a u : Matrix (Fin K) (Fin K) ℝ) := by
      change _ + ((0 : I) : ℝ) • _ = _
      rw [Set.Icc.coe_zero, zero_smul, add_zero]
    have i' : LinearIndependent ℝ (matrixColumns (a u : Matrix (Fin K) (Fin K) ℝ)) :=
      e ▸ indep (0, u)
    have q := orthonormalize_frame (⟨_, o⟩ : Frame K K) i'
    have congr : ∀ (X Y : Matrix (Fin K) (Fin K) ℝ) (hX : LinearIndependent ℝ (matrixColumns X))
        (hY : LinearIndependent ℝ (matrixColumns Y)), X = Y →
        orthonormalize X hX = orthonormalize Y hY := by
      rintro X _ hX hY rfl
      rfl
    exact congrArg Subtype.val ((congr _ _ (indep (0, u)) i' e).trans q)
  have : PathConnectedSpace (HandleSphere (s + 1)) := Novikov.Serre.pathConnectedSpace_sphere hs
  have Qdet (z : I × HandleSphere (s + 1)) : (Q z).det = 1 := by
    have sq (w : I × HandleSphere (s + 1)) : (Q w).det * (Q w).det = 1 := by
      have := congrArg det ((mem_orthogonalGroup_iff' (Fin K) ℝ).mp (Qo w))
      rwa [det_mul, det_transpose, det_one] at this
    have : Nonempty (I × HandleSphere (s + 1)) := ⟨z⟩
    obtain ⟨δ, -, pos⟩ := exists_sign_of_continuous (X := I × HandleSphere (s + 1))
      (f := fun w => (Q w).det) Qc.matrix_det fun w h => by
        have := sq w
        rw [h, mul_zero] at this
        exact zero_ne_one this
    have p1 := pos z
    have p2 := pos (0, z.2)
    rw [Q0, (mem_specialOrthogonalGroup_iff.mp (a z.2).2).2, mul_one] at p2
    have p3 : 0 < (Q z).det := pos_of_mul_pos_right p1 p2.le
    rcases mul_self_eq_one_iff.mp (sq z) with h | h
    · exact h
    · rw [h] at p3
      linarith
  let q (z : I × HandleSphere (s + 1)) : specialOrthogonalGroup (Fin K) ℝ :=
    ⟨Q z, mem_specialOrthogonalGroup_iff.mpr ⟨Qo z, Qdet z⟩⟩
  have qc : Continuous q := Qc.subtype_mk _
  have inv_value (z w : I × HandleSphere (s + 1)) :
      (((q z)⁻¹ * q w : specialOrthogonalGroup (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ) =
        (Q z)ᵀ * Q w := rfl
  have Hc : Continuous fun z : I × HandleSphere (s + 1) => (Q (z.1, b0))ᵀ * Q z :=
    (Qc.comp (continuous_fst.prodMk continuous_const)).matrix_transpose.matrix_mul Qc
  let H : C(I × HandleSphere (s + 1), specialOrthogonalGroup (Fin K) ℝ) :=
    ⟨fun z => ⟨(Q (z.1, b0))ᵀ * Q z, inv_value (z.1, b0) z ▸ ((q (z.1, b0))⁻¹ * q z).2⟩,
      Hc.subtype_mk _⟩
  refine ⟨H, fun u => ?_, fun t => ?_, fun i j => ?_⟩
  · refine Subtype.ext ?_
    change (Q (0, b0))ᵀ * Q (0, u) = (a u : Matrix (Fin K) (Fin K) ℝ)
    rw [Q0, Q0, ha]
    change (1 : Matrix (Fin K) (Fin K) ℝ)ᵀ * (a u : Matrix (Fin K) (Fin K) ℝ) = _
    rw [transpose_one, Matrix.one_mul]
  · exact Subtype.ext ((mem_orthogonalGroup_iff' (Fin K) ℝ).mp (Qo (t, b0)))
  have smooth (l m : Fin K) : ContMDiff (𝓡 s) 𝓘(ℝ, ℝ) ∞ fun u => Q (1, u) l m := by
    have N1 (u : HandleSphere (s + 1)) : N (1, u) = Matrix.of (g u) := by
      change _ + ((1 : I) : ℝ) • _ = _
      rw [Set.Icc.coe_one, one_smul, add_sub_cancel]
    let cols : HandleSphere (s + 1) → Fin K → EuclideanSpace ℝ (Fin K) := fun u =>
      matrixColumns (N (1, u))
    have colsc : ContMDiff (𝓡 s) 𝓘(ℝ, Fin K → EuclideanSpace ℝ (Fin K)) ∞ cols := by
      refine contMDiff_pi_module_iff.mpr fun i => ?_
      have entries : ContMDiff (𝓡 s) 𝓘(ℝ, Fin K → ℝ) ∞ fun u => fun a' => g u a' i :=
        contMDiff_pi_module_iff.mpr fun a' =>
          contMDiff_pi_module_iff.mp (contMDiff_pi_module_iff.mp g.contMDiff a') i
      have e : (fun u => cols u i) = fun u => WithLp.toLp 2 fun a' => g u a' i := by
        funext u
        change matrixColumns (N (1, u)) i = _
        rw [N1]
        rfl
      rw [e]
      exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).symm.contDiff.contMDiff.comp
        entries
    intro u
    have gs := contDiffAt_gramSchmidtNormed (cols u) (indep (1, u)) m
    have coord : ContDiffAt ℝ ∞
        (fun v : Fin K → EuclideanSpace ℝ (Fin K) => gramSchmidtNormed ℝ v m l) (cols u) :=
      (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin K => ℝ) (i := l)).contDiffAt.comp
        (cols u) gs
    exact coord.contMDiffAt.comp u (colsc u)
  have e : (fun u => (H (1, u) : Matrix (Fin K) (Fin K) ℝ) i j) =
      fun u => ∑ l, Q (1, b0) l i * Q (1, u) l j := rfl
  rw [e]
  exact contMDiff_finsetSum fun l _ => contMDiff_const.mul (smooth l j)

end Novikov.HomotopySphere.EvenSurgery.Closing
