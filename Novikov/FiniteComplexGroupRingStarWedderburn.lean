module

public import Novikov.GroupRing
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section

open scoped Classical BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix

namespace Novikov

section Unitarize

variable {G : Type*} [Group G] [Fintype G]
  {d : Type*} [Fintype d] [DecidableEq d]

def groupRingMatrixRep (f : MonoidAlgebra ℂ G →ₐ[ℂ] Matrix d d ℂ) :
    G →* Matrix d d ℂ where
  toFun g := f (MonoidAlgebra.single g 1)
  map_one' := by rw [← MonoidAlgebra.one_def,map_one]
  map_mul' g h := by rw [← map_mul,MonoidAlgebra.single_mul_single,mul_one]

def matrixRepGram (ρ : G →* Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ g, star (ρ g)*ρ g

omit [Fintype G] in
theorem matrixRep_isUnit (ρ : G →* Matrix d d ℂ) (g : G) : IsUnit (ρ g) :=
  ⟨⟨ρ g,ρ g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩,rfl⟩

theorem matrixRepGram_posDef (ρ : G →* Matrix d d ℂ) : (matrixRepGram ρ).PosDef := by
  apply Matrix.posDef_sum Finset.univ_nonempty
  intro g _
  have h := (matrixRep_isUnit ρ g).posDef_star_left_conjugate_iff (x := (1 : Matrix d d ℂ))
  simpa only [mul_one] using h.mpr Matrix.PosDef.one

theorem matrixRepGram_invariant (ρ : G →* Matrix d d ℂ) (g : G) :
    star (ρ g)*matrixRepGram ρ*ρ g = matrixRepGram ρ := by
  unfold matrixRepGram
  rw [Finset.mul_sum,Finset.sum_mul]
  have he (h : G) : star (ρ g)*(star (ρ h)*ρ h)*ρ g = star (ρ (h*g))*ρ (h*g) := by
    rw [map_mul,star_mul]
    simp only [mul_assoc]
  simp only [he]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h => star (ρ h)*ρ h)

def matrixRepGramUnit (ρ : G →* Matrix d d ℂ) : (Matrix d d ℂ)ˣ :=
  ((CFC.isUnit_sqrt_iff (matrixRepGram ρ) (matrixRepGram_posDef ρ).posSemidef.nonneg).2
    (matrixRepGram_posDef ρ).isUnit).unit

theorem matrixRepGramUnit_val (ρ : G →* Matrix d d ℂ) :
    (matrixRepGramUnit ρ : Matrix d d ℂ) = CFC.sqrt (matrixRepGram ρ) := by
  exact IsUnit.unit_spec _

theorem matrixRepGramUnit_star_mul (ρ : G →* Matrix d d ℂ) :
    star (matrixRepGramUnit ρ : Matrix d d ℂ) * (matrixRepGramUnit ρ : Matrix d d ℂ) = matrixRepGram ρ := by
  rw [matrixRepGramUnit_val,(CFC.sqrt_nonneg (matrixRepGram ρ)).isSelfAdjoint.star_eq]
  exact CFC.sqrt_mul_sqrt_self _ (matrixRepGram_posDef ρ).posSemidef.nonneg

def matrixConjugationAlgEquiv (u : (Matrix d d ℂ)ˣ) : Matrix d d ℂ ≃ₐ[ℂ] Matrix d d ℂ where
  toFun a := (u : Matrix d d ℂ)*a*(↑u⁻¹ : Matrix d d ℂ)
  invFun a := (↑u⁻¹ : Matrix d d ℂ)*a*(u : Matrix d d ℂ)
  left_inv a := by simp only [mul_assoc,Units.inv_mul_cancel_left,Units.inv_mul, mul_one]
  right_inv a := by simp only [mul_assoc,Units.mul_inv_cancel_left,Units.mul_inv, mul_one]
  map_mul' a b := by simp only [mul_assoc,Units.inv_mul_cancel_left]
  map_add' a b := by rw [mul_add,add_mul]
  commutes' r := by
    rw [← Algebra.commutes r (u : Matrix d d ℂ),mul_assoc,Units.mul_inv, mul_one]

theorem matrixConjugationAlgEquiv_apply (u : (Matrix d d ℂ)ˣ) (a : Matrix d d ℂ) :
    matrixConjugationAlgEquiv u a = (u : Matrix d d ℂ)*a*(↑u⁻¹ : Matrix d d ℂ) := rfl

theorem unitarizedMatrixRep_unitary (ρ : G →* Matrix d d ℂ) (g : G) :
    star (matrixConjugationAlgEquiv (matrixRepGramUnit ρ) (ρ g)) *
      matrixConjugationAlgEquiv (matrixRepGramUnit ρ) (ρ g) = 1 := by
  let u := matrixRepGramUnit ρ
  change star ((u : Matrix d d ℂ)*ρ g*(↑u⁻¹ : Matrix d d ℂ)) *
      ((u : Matrix d d ℂ)*ρ g*(↑u⁻¹ : Matrix d d ℂ)) = 1
  have hstar : star (↑u⁻¹ : Matrix d d ℂ)*star (u : Matrix d d ℂ)=1 := by
    rw [← star_mul,Units.mul_inv,star_one]
  calc
    _ = star (↑u⁻¹ : Matrix d d ℂ) *
      (star (ρ g)*(star (u : Matrix d d ℂ)*↑u)*ρ g)*(↑u⁻¹ : Matrix d d ℂ) := by
      simp only [star_mul,mul_assoc]
    _ = star (↑u⁻¹ : Matrix d d ℂ) * (matrixRepGram ρ)*(↑u⁻¹ : Matrix d d ℂ) := by
      rw [matrixRepGramUnit_star_mul ρ,matrixRepGram_invariant]
    _ = 1 := by
      rw [← matrixRepGramUnit_star_mul ρ,← mul_assoc, hstar,one_mul,Units.mul_inv]

def unitarizeMatrixAlgHom (f : MonoidAlgebra ℂ G →ₐ[ℂ] Matrix d d ℂ) :
    MonoidAlgebra ℂ G →ₐ[ℂ] Matrix d d ℂ :=
  (matrixConjugationAlgEquiv (matrixRepGramUnit (groupRingMatrixRep f))).toAlgHom.comp f

theorem unitarizeMatrixAlgHom_star (f : MonoidAlgebra ℂ G →ₐ[ℂ] Matrix d d ℂ)
    (a : MonoidAlgebra ℂ G) :
    unitarizeMatrixAlgHom f (star a) = star (unitarizeMatrixAlgHom f a) := by
  let ρ := groupRingMatrixRep f
  let u := matrixRepGramUnit ρ
  let F := unitarizeMatrixAlgHom f
  have hstar (g : G) : F (MonoidAlgebra.single g⁻¹ 1) = star (F (MonoidAlgebra.single g 1)) := by
    have hleft : star (F (MonoidAlgebra.single g 1))*F (MonoidAlgebra.single g 1)=1 :=
      unitarizedMatrixRep_unitary ρ g
    have hright : F (MonoidAlgebra.single g 1)*F (MonoidAlgebra.single g⁻¹ 1)=1 := by
      rw [← map_mul,MonoidAlgebra.single_mul_single,mul_inv_cancel,mul_one,← MonoidAlgebra.one_def,map_one]
    calc
      F (MonoidAlgebra.single g⁻¹ 1) = (star (F (MonoidAlgebra.single g 1))*F (MonoidAlgebra.single g 1)) *
          F (MonoidAlgebra.single g⁻¹ 1) := by rw [hleft,one_mul]
      _ = star (F (MonoidAlgebra.single g 1)) := by rw [mul_assoc,hright,mul_one]
  change F (star a) = star (F a)
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [star_add,map_add,map_add,star_add,ha,hb]
  | single g r =>
    have hs : star (MonoidAlgebra.single g r) = MonoidAlgebra.single g⁻¹ (star r) := by
      ext h
      change (groupRingInvolution G (MonoidAlgebra.single g r)).coeff h = _
      rw [groupRingInvolution_apply,MonoidAlgebra.coeff_single,MonoidAlgebra.coeff_single,
        Finsupp.single_apply,Finsupp.single_apply]
      by_cases he : g=h⁻¹
      · simp [he]
      · have hn : g⁻¹ ≠ h := fun h' => he (by rw [← h',inv_inv])
        simp [he,hn]
    rw [hs,← show (star r) • MonoidAlgebra.single g⁻¹ 1 = MonoidAlgebra.single g⁻¹ (star r) by simp,
      ← show r • MonoidAlgebra.single g 1 = MonoidAlgebra.single g r by simp,
      map_smul,map_smul,star_smul,hstar]

end Unitarize

section Wedderburn

variable (G : Type*) [Group G] [Fintype G]

def matrixProductUnitaryAlgEquiv {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    MonoidAlgebra ℂ G ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  e.trans (AlgEquiv.piCongrRight fun i =>
    matrixConjugationAlgEquiv (matrixRepGramUnit (groupRingMatrixRep
      ((Pi.evalAlgHom ℂ _ i).comp e.toAlgHom))))
def matrixProductUnitaryEquiv {n : ℕ} {d : Fin n → ℕ}
    (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    MonoidAlgebra ℂ G ≃⋆ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ where
  __ := (matrixProductUnitaryAlgEquiv G e).toRingEquiv
  map_smul' r a := map_smul (matrixProductUnitaryAlgEquiv G e) r a
  map_star' a := by
    funext i
    exact unitarizeMatrixAlgHom_star ((Pi.evalAlgHom ℂ _ i).comp e.toAlgHom) a

theorem exists_finiteComplexGroupRingStarWedderburn :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (MonoidAlgebra ℂ G ≃⋆ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  obtain ⟨n,d,hd,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  exact ⟨n,d,hd,⟨matrixProductUnitaryEquiv G e⟩⟩

end Wedderburn

end Novikov
