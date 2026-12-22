module

public import OAI.DifferentialTopology.LinearIsomorphisms
public import OAI.DifferentialTopology.Homotopies
public import OAI.LinearAlgebra.PositiveDeterminant

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section
def detSign (A:E→L[ℝ] E):ℤˣ:= if 0 ≤ A.det then 1 else -1

variable {A B:E→L[ℝ] E}
omit [FiniteDimensional ℝ E] in
lemma detSign_plus (a : 0<A.det) : detSign A = 1 := ite_eq_left a.le
omit [FiniteDimensional ℝ E] in
lemma detSign_minus (a : A.det<0) : detSign A = -1 := ite_eq_right a.not_ge

lemma detSign_split (a : A.IsInvertible) : (detSign A = 1 ∧ 0<A.det) ∨ (detSign A = -1 ∧ A.det<0) :=
 (iso_det.mp a).symm.lt_or_gt.imp (fun i => ⟨detSign_plus i, i⟩) (fun i => ⟨detSign_minus i, i⟩)
lemma detSign_one_iff_det_pos (a : A.IsInvertible) : detSign A = 1 ↔ 0<A.det := by
 rcases detSign_split a with ⟨r, s⟩|⟨r, s⟩
 · exact iff_of_true r s
 rw[r]; exact iff_of_false (by decide) (not_lt.2 s.le)

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
lemma detSign_join {B:F→L[ℝ] F}{D:H→L[ℝ] H}
    (a : A.IsInvertible) (b : B.IsInvertible) (e : D.det = A.det*B.det) :
    detSign D = detSign A*detSign B := by
 rcases detSign_split a with ⟨r, s⟩|⟨r, s⟩ <;>
   rcases detSign_split b with ⟨i, j⟩|⟨i, j⟩
 · rw[detSign_plus (A := D) (e.symm ▸ mul_pos s j), r, i, one_mul]
 · rw[detSign_minus (A := D) (e.symm ▸ mul_neg_of_pos_of_neg s j), r, i, one_mul]
 · rw[detSign_minus (A := D) (e.symm ▸ mul_neg_of_neg_of_pos s j), r, i, mul_one]
 rw[detSign_plus (A := D) (e.symm ▸ mul_pos_of_neg_of_neg s j), r, i]; decide

lemma detSign_comp (a:A.IsInvertible)(b:B.IsInvertible): detSign (A ∘L B)= detSign A*detSign B:=
 detSign_join a b (LinearMap.det_comp ..)

@[simp] lemma detSign_one (E : Type) [NormedAddCommGroup E][NormedSpace ℝ E] :
   detSign (1:E→L[ℝ] E)=1:=detSign_plus (show 0<LinearMap.det (1:E→ₗ[ℝ]E) by simp)

lemma detSign_inv (a : A.IsInvertible) : detSign A.inverse = detSign A := by
 have r := detSign_comp a.inverse a
 rw[a.inverse_comp_self, show ContinuousLinearMap.id ℝ E = 1 from rfl, detSign_one] at r
 exact mul_right_cancel (r.symm.trans (Int.units_mul_self _).symm)

end

variable {X : Type*}[TopologicalSpace X] {K : Set X}

variable {A:E→L[ℝ] E}

lemma exists_path_positive_det (d : 0 < A.det) :
    ∃ a : ℝ → E →L[ℝ] E, Continuous a ∧ a 0 = 1 ∧ a 1 = A ∧ ∀ t, 0 < (a t).det := by
  obtain ⟨p, hp⟩ := (LinearAlgebra.PositiveDeterminant.joinedIn_one d).symm
  exact ⟨p.extend, p.continuous_extend, p.extend_zero, p.extend_one, fun t => hp _⟩

omit [FiniteDimensional ℝ E] in
lemma detSign_path {L N:E→L[ℝ] F}
    (a:L.IsInvertible)(b:N.IsInvertible)(h:detSign (N ∘L L.inverse)=1):
    ∃p:ℝ→E→L[ℝ] F, Continuous p ∧ p 0=L ∧ p 1=N ∧∀t,(p t).IsInvertible:=by
 obtain ⟨u, z, i, j, v⟩ := exists_path_positive_det ((detSign_one_iff_det_pos (b.comp a.inverse)).mp h)
 refine ⟨fun t=>u t ∘L L,z.clm_comp continuous_const,
   by dsimp only; rw[i]; rfl, ?_, fun t => (iso_det.mpr (v t).ne').comp a⟩
 apply ContinuousLinearMap.ext; intro x
 dsimp only; rw[j, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a.inverse_apply_self]

lemma exists_path_invertible {L N:E→L[ℝ] E}
    (a : L.IsInvertible) (b : N.IsInvertible) (h : detSign N = detSign L) :
    ∃p:ℝ→E→L[ℝ] E, Continuous p ∧ p 0=L ∧ p 1=N ∧∀t,(p t).IsInvertible:=
 detSign_path a b (by rw[detSign_comp b a.inverse, detSign_inv a, h, Int.units_mul_self])

lemma detSign_homotopicOn {L N:E→L[ℝ] E}
    (a : L.IsInvertible) (b : N.IsInvertible) (h : detSign N = detSign L) :
    HomotopicOn (fun _ : X => L) (fun _ => N) K (isomorphismLocus E E) :=
 let ⟨p, c, r, s, v⟩ := exists_path_invertible a b h
 ⟨p ∘ Prod.fst, (c.comp continuous_fst).continuousOn,
    fun _ _ => v _, fun _ _ => r, fun _ _ => s, fun _ _ _ _ i => i.elim⟩

end DifferentialTopology

end

end

end OAI
