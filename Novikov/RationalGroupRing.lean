module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

noncomputable section

namespace Novikov

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

def realCoefficientGroupInvolution (a : MonoidAlgebra R G) : MonoidAlgebra R G :=
  MonoidAlgebra.ofCoeff (Finsupp.equivMapDomain (Equiv.inv G) a.coeff)

@[simp] theorem realCoefficientGroupInvolution_coeff (a : MonoidAlgebra R G) (g : G) :
    (realCoefficientGroupInvolution a).coeff g = a.coeff g⁻¹ := rfl

@[simp] theorem realCoefficientGroupInvolution_single (g : G) (a : R) :
    realCoefficientGroupInvolution (MonoidAlgebra.single g a) = MonoidAlgebra.single g⁻¹ a := by
  classical
  ext k
  rw [realCoefficientGroupInvolution_coeff,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single,
    Finsupp.single_apply,Finsupp.single_apply]
  by_cases h : g=k⁻¹
  · subst g
    simp
  · have h' : g⁻¹≠k := fun e=>h (by rw [← e,inv_inv])
    simp [h,h']

theorem realCoefficientGroupInvolution_add (a b : MonoidAlgebra R G) :
    realCoefficientGroupInvolution (a+b)=realCoefficientGroupInvolution a+realCoefficientGroupInvolution b := by
  ext g
  simp

theorem realCoefficientGroupInvolution_mul (a b : MonoidAlgebra R G) :
    realCoefficientGroupInvolution (a*b)=realCoefficientGroupInvolution b * realCoefficientGroupInvolution a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    have hz : realCoefficientGroupInvolution (0 : MonoidAlgebra R G)=0 := by ext g; simp
    rw [zero_mul,hz,mul_zero]
  | add a a' h h' => rw [add_mul,realCoefficientGroupInvolution_add,h,h',realCoefficientGroupInvolution_add,mul_add]
  | single g a =>
    induction b using MonoidAlgebra.induction_linear with
    | zero =>
      have hz : realCoefficientGroupInvolution (0 : MonoidAlgebra R G)=0 := by ext k; simp
      rw [mul_zero,hz,zero_mul]
    | add b b' h h' => rw [mul_add,realCoefficientGroupInvolution_add,h,h',realCoefficientGroupInvolution_add,add_mul]
    | single h b => simp [MonoidAlgebra.single_mul_single,mul_inv_rev,mul_comm a b]

instance realCoefficientGroupStar [Star R] [TrivialStar R] : StarRing (MonoidAlgebra R G) where
  star := realCoefficientGroupInvolution
  star_involutive a := by
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro g
    simp
  star_mul := realCoefficientGroupInvolution_mul
  star_add := realCoefficientGroupInvolution_add

@[simp] theorem realCoefficientGroupStar_single [Star R] [TrivialStar R] (g : G) (a : R) :
    star (MonoidAlgebra.single g a)=MonoidAlgebra.single g⁻¹ a :=
  realCoefficientGroupInvolution_single g a

theorem integralToRationalGroupRing_star (a : MonoidAlgebra ℤ G) :
    MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) (star a) =
      star (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) a) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  change (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) (realCoefficientGroupInvolution a)).coeff g =
    (realCoefficientGroupInvolution (MonoidAlgebra.mapRingHom G (Int.castRingHom ℚ) a)).coeff g
  simp

end Novikov
