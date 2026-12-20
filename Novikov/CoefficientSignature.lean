module

public import Novikov.WittMorita
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.NumberTheory.SumFourSquares

@[expose] public section

noncomputable section

open Matrix
open scoped Classical

namespace Novikov

universe u v

section DiagonalForms

variable {R : Type u} [Field R] [StarRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]

def diagonalHermitianForm (w : ι → R) (hw : ∀ i, star (w i) = w i) : HermitianFormData R ι where
  projection := diagonal (fun i => if w i = 0 then 0 else 1)
  gram := diagonal w
  inverse := diagonal (fun i => (w i)⁻¹)
  projection_sq := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp
  gram_corner := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : w i = 0 <;> simp [hi]
  gram_selfAdjoint := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    exact hw i
  inverse_corner := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : w i = 0 <;> simp [hi]
  inverse_gram := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : w i = 0 <;> simp [hi]
  gram_inverse := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : w i = 0 <;> simp [hi]

lemma diagonalHermitianForm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : ι → R) (hw : ∀ i, star (w i) = w i) (e : ι ≃ κ) :
    (diagonalHermitianForm w hw).reindex e = diagonalHermitianForm (w ∘ e.symm) (fun i => hw (e.symm i)) := by
  apply HermitianFormData.ext' <;> ext i j <;>
    simp [diagonalHermitianForm,HermitianFormData.reindex,diagonal_apply,Function.comp_def]

end DiagonalForms

section ComplexForms

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

def complexDiagonalForm (w : ι → ℝ) : HermitianFormData ℂ ι :=
  diagonalHermitianForm (fun i => (w i : ℂ)) (by simp)

def complexFormDiagonalIsometry (a : HermitianFormData ℂ ι) :
    a.Isometry (complexDiagonalForm (show a.gram.IsHermitian from a.gram_selfAdjoint).eigenvalues) := by
  let hA : a.gram.IsHermitian := a.gram_selfAdjoint
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let b := complexDiagonalForm hA.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : a.gram = U * b.gram * Uᴴ := by
    simpa [b, complexDiagonalForm, diagonalHermitianForm, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hGU : a.gram * U = U * b.gram := by
    rw [hdiag, Matrix.mul_assoc, Matrix.mul_assoc, hUU', Matrix.mul_one]
  have hUG : Uᴴ * a.gram = b.gram * Uᴴ := by
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU', Matrix.one_mul]
  have hPUQ : a.projection * U * b.projection = a.projection * U := by
    calc
      a.projection * U * b.projection = a.inverse * (a.gram * U) * b.projection := by
        rw [← a.inverse_gram, Matrix.mul_assoc a.inverse a.gram U]
      _ = a.inverse * U * (b.gram * b.projection) := by rw [hGU]; simp only [Matrix.mul_assoc]
      _ = a.inverse * U * b.gram := by rw [b.gram_projection]
      _ = a.inverse * (a.gram * U) := by rw [hGU, Matrix.mul_assoc]
      _ = a.projection * U := by rw [← Matrix.mul_assoc, a.inverse_gram]
  have hQUP : b.projection * Uᴴ * a.projection = b.projection * Uᴴ := by
    calc
      b.projection * Uᴴ * a.projection = b.inverse * (b.gram * Uᴴ) * a.projection := by
        rw [← b.inverse_gram, Matrix.mul_assoc b.inverse b.gram Uᴴ]
      _ = b.inverse * Uᴴ * (a.gram * a.projection) := by rw [← hUG]; simp only [Matrix.mul_assoc]
      _ = b.inverse * Uᴴ * a.gram := by rw [a.gram_projection]
      _ = b.inverse * (b.gram * Uᴴ) := by rw [← hUG, Matrix.mul_assoc]
      _ = b.projection * Uᴴ := by rw [← Matrix.mul_assoc, b.inverse_gram]
  change a.Isometry b
  refine
    { forward := b.projection * Uᴴ
      backward := a.projection * U
      forward_corner := ?_
      backward_corner := ?_
      backward_forward := ?_
      forward_backward := ?_
      preserves_gram := ?_ }
  · rw [← Matrix.mul_assoc, b.projection_sq, hQUP]
  · rw [← Matrix.mul_assoc, a.projection_sq, hPUQ]
  · rw [← Matrix.mul_assoc, hPUQ, Matrix.mul_assoc, hUU, Matrix.mul_one]
  · rw [← Matrix.mul_assoc, hQUP, Matrix.mul_assoc, hUU', Matrix.mul_one]
  · calc
      (b.projection * Uᴴ)ᴴ * b.gram * (b.projection * Uᴴ) =
        U * (b.projectionᴴ * b.gram * b.projection) * Uᴴ := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose]
          simp only [Matrix.mul_assoc]
      _ = a.gram := by rw [b.gram_corner, ← hdiag]

end ComplexForms


section ComplexSignature

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def hermitianValue (A : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ := (dotProduct (star x) (A *ᵥ x)).re

omit [DecidableEq ι] in
@[simp] lemma hermitianValue_zero (A : Matrix ι ι ℂ) : hermitianValue A 0 = 0 := by
  simp [hermitianValue]

omit [DecidableEq ι] in
@[simp] lemma hermitianValue_neg (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    hermitianValue (-A) x = -hermitianValue A x := by
  simp [hermitianValue, neg_mulVec, dotProduct_neg]

omit [DecidableEq ι] [DecidableEq κ] in
lemma hermitianValue_congruence (F : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) (x : ι → ℂ) :
    hermitianValue (Fᴴ * B * F) x = hermitianValue B (F *ᵥ x) := by
  unfold hermitianValue
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

lemma hermitianValue_diagonal (w : ι → ℝ) (x : ι → ℂ) :
    hermitianValue (diagonal fun i => (w i : ℂ)) x = ∑ i, w i * Complex.normSq (x i) := by
  simp only [hermitianValue, dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm (star (x i)) (w i : ℂ)]
  change ((w i : ℂ) * ((starRingEnd ℂ) (x i) * x i)).re = _
  rw [← Complex.normSq_eq_conj_mul_self]
  simp

def PositiveSubspace (A : Matrix ι ι ℂ) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ x ∈ V, x ≠ 0 → 0 < hermitianValue A x

lemma positiveSubspace_diagonal (w : ι → ℝ) :
    PositiveSubspace (diagonal fun i => (w i : ℂ)) (Pi.spanSubset ℂ {i | 0 < w i}) := by
  intro x hx hx0
  rw [hermitianValue_diagonal]
  apply Finset.sum_pos'
  · intro i _
    by_cases hi : 0 < w i
    · exact mul_nonneg hi.le (Complex.normSq_nonneg _)
    · have hxi : x i = 0 := Pi.mem_spanSubset_iff.mp hx i hi
      simp [hxi]
  · have hex : ∃ i, x i ≠ 0 := by
      by_contra! hn
      apply hx0
      exact funext hn
    obtain ⟨i,hi⟩ := hex
    refine ⟨i,Finset.mem_univ _,mul_pos ?_ (Complex.normSq_pos.mpr hi)⟩
    by_contra hn
    exact hi (Pi.mem_spanSubset_iff.mp hx i hn)

lemma positiveSubspace_diagonal_dimension_le (w : ι → ℝ) (V : Submodule ℂ (ι → ℂ))
    (hV : PositiveSubspace (diagonal fun i => (w i : ℂ)) V) :
    Module.finrank ℂ V ≤ Fintype.card {i // 0 < w i} := by
  let F : V →ₗ[ℂ] ({i // 0 < w i} → ℂ) := (LinearMap.funLeft ℂ ℂ Subtype.val).comp V.subtype
  have hF : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hp := hV x.1 x.2 (by simpa using hx0)
    rw [hermitianValue_diagonal] at hp
    have hn : ∑ i, w i * Complex.normSq (x.1 i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      by_cases hi : 0 < w i
      · have hxi : x.1 i = 0 := congrFun hx ⟨i,hi⟩
        simp [hxi]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (Complex.normSq_nonneg _)
    exact (not_lt_of_ge hn) hp
  simpa using LinearMap.finrank_le_finrank_of_injective hF

omit [DecidableEq ι] [DecidableEq κ] in
lemma positiveSubspace_map_dimension (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (F : Matrix κ ι ℂ) (hF : A = Fᴴ * B * F) (V : Submodule ℂ (ι → ℂ))
    (hV : PositiveSubspace A V) :
    ∃ W : Submodule ℂ (κ → ℂ), PositiveSubspace B W ∧ Module.finrank ℂ W = Module.finrank ℂ V := by
  let f : V →ₗ[ℂ] (κ → ℂ) := F.mulVecLin.comp V.subtype
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hp := hV x.1 x.2 (by simpa using hx0)
    rw [hF, hermitianValue_congruence] at hp
    change F *ᵥ x.1 = 0 at hx
    rw [hx, hermitianValue_zero] at hp
    exact (lt_irrefl 0 hp)
  refine ⟨LinearMap.range f, ?_, LinearMap.finrank_range_of_inj hinj⟩
  rintro y ⟨x,rfl⟩ hy
  have hne : x.1 ≠ 0 := by
    intro hz
    have hx : x = 0 := Subtype.ext hz
    rw [hx,map_zero] at hy
    exact hy rfl
  have hp := hV x.1 x.2 hne
  rw [hF,hermitianValue_congruence] at hp
  exact hp


def hermitianPositiveIndex (A : Matrix ι ι ℂ) (hA : A.IsHermitian) : ℕ :=
  Fintype.card {i // 0 < hA.eigenvalues i}

lemma hermitianPositiveIndex_spectral (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    (∀ V : Submodule ℂ (ι → ℂ), PositiveSubspace A V → Module.finrank ℂ V ≤ hermitianPositiveIndex A hA) ∧
    ∃ V : Submodule ℂ (ι → ℂ), PositiveSubspace A V ∧ Module.finrank ℂ V = hermitianPositiveIndex A hA := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hAD : A = U * D * Uᴴ := by
    simpa [D,U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using hA.spectral_theorem
  have hDA : D = Uᴴ * A * U := by
    simpa [D,U, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.conjStarAlgAut_star_eigenvectorUnitary.symm
  constructor
  · intro V hV
    obtain ⟨W, hW, hdim⟩ := positiveSubspace_map_dimension A D Uᴴ (by simpa using hAD) V hV
    rw [← hdim]
    exact positiveSubspace_diagonal_dimension_le _ W hW
  · let V := Pi.spanSubset ℂ {i | 0 < hA.eigenvalues i}
    obtain ⟨W, hW, hdim⟩ := positiveSubspace_map_dimension D A U hDA V
      (positiveSubspace_diagonal hA.eigenvalues)
    refine ⟨W,hW,?_⟩
    rw [hdim]
    change Module.finrank ℂ (Pi.spanSubset ℂ {i | 0 < hA.eigenvalues i}) = Fintype.card {i // 0 < hA.eigenvalues i}
    rw [Pi.dim_spanSubset]
    exact Nat.card_eq_fintype_card

lemma hermitianPositiveIndex_congruence_le (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (F : Matrix κ ι ℂ) (hF : A = Fᴴ * B * F) :
    hermitianPositiveIndex A hA ≤ hermitianPositiveIndex B hB := by
  obtain ⟨V,hV,hVdim⟩ := (hermitianPositiveIndex_spectral A hA).2
  obtain ⟨W,hW,hWdim⟩ := positiveSubspace_map_dimension A B F hF V hV
  rw [← hVdim, ← hWdim]
  exact (hermitianPositiveIndex_spectral B hB).1 W hW

lemma hermitianPositiveIndex_congruence (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (F : Matrix κ ι ℂ) (G : Matrix ι κ ℂ)
    (hF : A = Fᴴ * B * F) (hG : B = Gᴴ * A * G) :
    hermitianPositiveIndex A hA = hermitianPositiveIndex B hB :=
  le_antisymm (hermitianPositiveIndex_congruence_le A B hA hB F hF)
    (hermitianPositiveIndex_congruence_le B A hB hA G hG)

lemma hermitianPositiveIndex_diagonal (w : ι → ℝ)
    (h : IsHermitian (diagonal fun i => (w i : ℂ))) :
    hermitianPositiveIndex (diagonal fun i => (w i : ℂ)) h = Fintype.card {i // 0 < w i} := by
  obtain ⟨V,hV,hdim⟩ := (hermitianPositiveIndex_spectral _ h).2
  apply le_antisymm
  · rw [← hdim]
    exact positiveSubspace_diagonal_dimension_le w V hV
  · have h₁ := (hermitianPositiveIndex_spectral _ h).1 _ (positiveSubspace_diagonal w)
    rw [Pi.dim_spanSubset] at h₁
    change Nat.card {i // 0 < w i} ≤ _ at h₁
    rwa [Nat.card_eq_fintype_card] at h₁

omit [DecidableEq ι] [DecidableEq κ] in
lemma hermitianForm_isometry_reverse {a : HermitianFormData ℂ ι} {b : HermitianFormData ℂ κ}
    (h : a.Isometry b) : b.gram = h.backwardᴴ * a.gram * h.backward := by
  calc
    b.gram = b.projectionᴴ * b.gram * b.projection := b.gram_corner.symm
    _ = (h.forward * h.backward)ᴴ * b.gram * (h.forward * h.backward) := by rw [h.forward_backward]
    _ = h.backwardᴴ * (h.forwardᴴ * b.gram * h.forward) * h.backward := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h.preserves_gram]

def complexFormSignature (a : HermitianFormData ℂ ι) : ℤ :=
  (hermitianPositiveIndex a.gram a.gram_selfAdjoint : ℤ) -
    (hermitianPositiveIndex (-a.gram) (by simpa [Matrix.IsHermitian] using a.gram_selfAdjoint) : ℤ)


lemma complexFormSignature_congruence (a : HermitianFormData ℂ ι) (b : HermitianFormData ℂ κ)
    (F : Matrix κ ι ℂ) (G : Matrix ι κ ℂ) (hF : a.gram = Fᴴ * b.gram * F)
    (hG : b.gram = Gᴴ * a.gram * G) : complexFormSignature a = complexFormSignature b := by
  have hp := hermitianPositiveIndex_congruence a.gram b.gram
    (show a.gram.IsHermitian from a.gram_selfAdjoint) (show b.gram.IsHermitian from b.gram_selfAdjoint)
    F G hF hG
  have hn := hermitianPositiveIndex_congruence (-a.gram) (-b.gram)
    (show (-a.gram).IsHermitian by simpa [Matrix.IsHermitian] using a.gram_selfAdjoint)
    (show (-b.gram).IsHermitian by simpa [Matrix.IsHermitian] using b.gram_selfAdjoint)
    F G (by rw [Matrix.mul_neg, Matrix.neg_mul, ← hF]) (by rw [Matrix.mul_neg, Matrix.neg_mul, ← hG])
  exact congrArg₂ (fun m n : ℕ => (m : ℤ) - (n : ℤ)) hp hn

lemma complexFormSignature_isometry {a : HermitianFormData ℂ ι} {b : HermitianFormData ℂ κ}
    (h : a.Isometry b) : complexFormSignature a = complexFormSignature b :=
  complexFormSignature_congruence a b h.forward h.backward h.preserves_gram.symm (hermitianForm_isometry_reverse h)

lemma complexDiagonalForm_orthogonalSum (w : ι → ℝ) (v : κ → ℝ) :
    (complexDiagonalForm w).orthogonalSum (complexDiagonalForm v) = complexDiagonalForm (Sum.elim w v) := by
  apply HermitianFormData.ext' <;> ext (i|i) (j|j) <;>
    simp [complexDiagonalForm, diagonalHermitianForm, HermitianFormData.orthogonalSum, diagonal_apply] <;>
      split_ifs <;> simp_all

lemma complexFormSignature_diagonal (w : ι → ℝ) : complexFormSignature (complexDiagonalForm w) =
    (Fintype.card {i // 0 < w i} : ℤ) - (Fintype.card {i // w i < 0} : ℤ) := by
  have hp := hermitianPositiveIndex_diagonal w (show (complexDiagonalForm w).gram.IsHermitian from
    (complexDiagonalForm w).gram_selfAdjoint)
  have hd : (diagonal fun i => ((-w i : ℝ) : ℂ)).IsHermitian :=
    (complexDiagonalForm (fun i => -w i)).gram_selfAdjoint
  have hn := hermitianPositiveIndex_diagonal (fun i => -w i) hd
  have hm : -(complexDiagonalForm w).gram = diagonal (fun i => ((-w i : ℝ) : ℂ)) := by
    simp [complexDiagonalForm, diagonalHermitianForm, ← diagonal_neg]
  have hc : Fintype.card {i // 0 < -w i} = Fintype.card {i // w i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivProp (by funext i; exact propext neg_pos))
  let A : {A : Matrix ι ι ℂ // A.IsHermitian} :=
    ⟨-(complexDiagonalForm w).gram, by simp [Matrix.IsHermitian, complexDiagonalForm, diagonalHermitianForm, diagonal_conjTranspose]⟩
  let B : {A : Matrix ι ι ℂ // A.IsHermitian} := ⟨diagonal fun i => ((-w i : ℝ) : ℂ), hd⟩
  have he : A = B := Subtype.ext hm
  have hn' := congrArg (fun T : {A : Matrix ι ι ℂ // A.IsHermitian} => hermitianPositiveIndex T.1 T.2) he
  change hermitianPositiveIndex (-(complexDiagonalForm w).gram) _ = hermitianPositiveIndex _ hd at hn'
  rw [hn, hc] at hn'
  exact congrArg₂ (fun m n : ℕ => (m : ℤ)-(n : ℤ)) hp hn'

omit [DecidableEq ι] [DecidableEq κ] in
lemma subtypeCard_sum (w : ι → ℝ) (v : κ → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    Fintype.card {i // P (Sum.elim w v i)} = Fintype.card {i // P (w i)} + Fintype.card {i // P (v i)} := by
  classical
  rw [← Fintype.card_sum]
  exact Fintype.card_congr Equiv.subtypeSum

lemma complexFormSignature_sum (a : HermitianFormData ℂ ι) (b : HermitianFormData ℂ κ) :
    complexFormSignature (a.orthogonalSum b) = complexFormSignature a + complexFormSignature b := by
  let w := (show a.gram.IsHermitian from a.gram_selfAdjoint).eigenvalues
  let v := (show b.gram.IsHermitian from b.gram_selfAdjoint).eigenvalues
  have ha := complexFormSignature_isometry (complexFormDiagonalIsometry a)
  have hb := complexFormSignature_isometry (complexFormDiagonalIsometry b)
  let ia := complexFormDiagonalIsometry a
  let ib := complexFormDiagonalIsometry b
  have hab := complexFormSignature_congruence (a.orthogonalSum b)
    ((complexDiagonalForm w).orthogonalSum (complexDiagonalForm v))
    (fromBlocks ia.forward 0 0 ib.forward) (fromBlocks ia.backward 0 0 ib.backward)
    (by simp [HermitianFormData.orthogonalSum,fromBlocks_conjTranspose,fromBlocks_multiply,
        w, v, ia.preserves_gram, ib.preserves_gram])
    (by simp [HermitianFormData.orthogonalSum,fromBlocks_conjTranspose,fromBlocks_multiply,
      w, v, ← hermitianForm_isometry_reverse ia, ← hermitianForm_isometry_reverse ib])
  change complexFormSignature a = complexFormSignature (complexDiagonalForm w) at ha
  change complexFormSignature b = complexFormSignature (complexDiagonalForm v) at hb
  change complexFormSignature (a.orthogonalSum b) = complexFormSignature
    ((complexDiagonalForm w).orthogonalSum (complexDiagonalForm v)) at hab
  rw [ha,hb,hab,complexDiagonalForm_orthogonalSum,complexFormSignature_diagonal,
    complexFormSignature_diagonal,complexFormSignature_diagonal,
    subtypeCard_sum w v (fun t => 0 < t), subtypeCard_sum w v (fun t => t < 0)]
  push_cast
  ring

lemma complexFormSignature_hyperbolic (p : Matrix ι ι ℂ) (hp : p*p=p) :
    complexFormSignature (HermitianFormData.hyperbolic p hp) = 0 := by
  let a := HermitianFormData.hyperbolic p hp
  let J : Matrix (ι⊕ι) (ι⊕ι) ℂ := fromBlocks 1 0 0 (-1)
  have hJ : Jᴴ = J := by simp [J,fromBlocks_conjTranspose]
  have hcong : a.gram = Jᴴ * (-a.gram) * J := by
    rw [hJ]
    simp [a,J,HermitianFormData.hyperbolic,fromBlocks_neg,fromBlocks_multiply]
  have hcong' : -a.gram = Jᴴ * a.gram * J := by
    calc
      -a.gram = -(Jᴴ * (-a.gram) * J) := congrArg Neg.neg hcong
      _ = _ := by simp
  have hs := hermitianPositiveIndex_congruence a.gram (-a.gram)
    (show a.gram.IsHermitian from a.gram_selfAdjoint)
    (show (-a.gram).IsHermitian by simpa [Matrix.IsHermitian] using a.gram_selfAdjoint) J J hcong hcong'
  exact sub_eq_zero.mpr (congrArg Int.ofNat hs)


def complexSignatureAux : FreeAbelianGroup (HermitianForm ℂ) →+ ℤ :=
  FreeAbelianGroup.lift (fun a => complexFormSignature a.data)

lemma complexSignatureAux_relations : HermitianForm.relations ℂ ≤ complexSignatureAux.ker := by
  apply (AddSubgroup.closure_le _).mpr
  intro x hx
  change HermitianForm.WittRelation ℂ x at hx
  change complexSignatureAux x = 0
  cases hx with
  | isometry a b h =>
    simp only [map_sub, complexSignatureAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    exact sub_eq_zero.mpr (complexFormSignature_isometry h)
  | sum a b c h =>
    simp only [map_sub, complexSignatureAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    rw [← complexFormSignature_isometry h, complexFormSignature_sum]
    ring
  | hyperbolic b n p hp h =>
    simp only [complexSignatureAux, HermitianForm.generator, FreeAbelianGroup.lift_apply_of]
    rw [← complexFormSignature_isometry h, complexFormSignature_hyperbolic]

def complexWittSignature : Witt ℂ →+ ℤ :=
  QuotientAddGroup.lift _ complexSignatureAux complexSignatureAux_relations

@[simp] theorem complexWittSignature_of (a : HermitianForm ℂ) :
    complexWittSignature (Witt.of a) = complexFormSignature a.data :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] theorem complexWittSignature_ofData (a : HermitianFormData ℂ ι) :
    complexWittSignature (Witt.ofData a) = complexFormSignature a := by
  rw [Witt.ofData, complexWittSignature_of]
  exact (complexFormSignature_isometry (a.reindexIsometry (Fintype.equivFin ι))).symm


def complexWittUnit : Witt ℂ := Witt.ofData (complexDiagonalForm (fun _ : Fin 1 => 1))

@[simp] theorem complexWittSignature_unit : complexWittSignature complexWittUnit = 1 := by
  rw [complexWittUnit, complexWittSignature_ofData, complexFormSignature_diagonal]
  norm_num

def complexScalarForm (r : ℝ) : HermitianFormData ℂ (Fin 1) := complexDiagonalForm (fun _ => r)

def complexScalarForm_rescale (r v t : ℝ) (hr : r ≠ 0) (hv : v ≠ 0) (ht : t ≠ 0)
    (h : t*t*v=r) : (complexScalarForm r).Isometry (complexScalarForm v) := by
  let F : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (t : ℂ)
  let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => ((t⁻¹ : ℝ) : ℂ)
  have hrP : (complexScalarForm r).projection = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [complexScalarForm, complexDiagonalForm, diagonalHermitianForm, hr]
  have hvP : (complexScalarForm v).projection = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [complexScalarForm, complexDiagonalForm, diagonalHermitianForm, hv]
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  refine
    { forward := F
      backward := B
      forward_corner := by rw [hrP, hvP, Matrix.one_mul, Matrix.mul_one]
      backward_corner := by rw [hrP, hvP, Matrix.one_mul, Matrix.mul_one]
      backward_forward := ?_
      forward_backward := ?_
      preserves_gram := ?_ }
  · rw [hrP]
    ext i j
    fin_cases i
    fin_cases j
    simp [F, B, Matrix.mul_apply, htC]
  · rw [hvP]
    ext i j
    fin_cases i
    fin_cases j
    simp [F, B, Matrix.mul_apply, htC]
  · ext i j
    fin_cases i
    fin_cases j
    simp [F, complexScalarForm, complexDiagonalForm, diagonalHermitianForm, Matrix.mul_apply,
      Matrix.conjTranspose_apply, ← Complex.ofReal_mul, h, mul_right_comm]

lemma complexScalarForm_zero : complexScalarForm 0 = HermitianFormData.zeroForm (R := ℂ) (Fin 1) := by
  apply HermitianFormData.ext' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [complexScalarForm, complexDiagonalForm, diagonalHermitianForm, HermitianFormData.zeroForm]

lemma complexScalarForm_neg_one : complexScalarForm (-1) = (complexScalarForm 1).negative := by
  apply HermitianFormData.ext' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [complexScalarForm, complexDiagonalForm, diagonalHermitianForm, HermitianFormData.negative]

lemma complexScalarForm_class (r : ℝ) : ∃ k : ℤ, Witt.ofData (complexScalarForm r) = k • complexWittUnit := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · let t := Real.sqrt (-r)
    have ht : t ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hn)).ne'
    have hi := complexScalarForm_rescale r (-1) t hn.ne (by norm_num) ht (by
      have hs := Real.sq_sqrt (show 0 ≤ -r from neg_nonneg.mpr hn.le)
      dsimp [t]
      nlinarith)
    refine ⟨-1, ?_⟩
    rw [Witt.ofData_isometry _ _ hi, complexScalarForm_neg_one, Witt.ofData_negative]
    simp [complexWittUnit, complexScalarForm]
  · exact ⟨0, by rw [complexScalarForm_zero, Witt.ofData_zeroForm, zero_zsmul]⟩
  · let t := Real.sqrt r
    have ht : t ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    have hi := complexScalarForm_rescale r 1 t hp.ne' one_ne_zero ht (by
      have hs := Real.sq_sqrt hp.le
      dsimp [t]
      nlinarith)
    exact ⟨1, by rw [Witt.ofData_isometry _ _ hi, one_zsmul]; rfl⟩

lemma complexDiagonalForm_reindex (w : ι → ℝ) (e : ι ≃ κ) :
    (complexDiagonalForm w).reindex e = complexDiagonalForm (w ∘ e.symm) := by
  apply HermitianFormData.ext' <;> ext i j <;>
    simp [complexDiagonalForm, diagonalHermitianForm, HermitianFormData.reindex, diagonal_apply, Function.comp_def]

lemma complexDiagonalForm_class_fin (n : ℕ) (w : Fin n → ℝ) :
    ∃ k : ℤ, Witt.ofData (complexDiagonalForm w) = k • complexWittUnit := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [zero_zsmul]
    have h : complexDiagonalForm w = HermitianFormData.zeroForm (R := ℂ) (Fin 0) := by
      apply HermitianFormData.ext' <;> ext i j <;> exact Fin.elim0 i
    rw [h, Witt.ofData_zeroForm]
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
    let w' : Fin n → ℝ := fun i => w (e (Sum.inl i))
    let r : ℝ := w (e (Sum.inr 0))
    have hr : w ∘ e = Sum.elim w' (fun _ : Fin 1 => r) := by
      funext x
      rcases x with i|i
      · rfl
      · fin_cases i
        rfl
    have h := Witt.ofData_isometry _ _ ((complexDiagonalForm w).reindexIsometry e.symm)
    rw [complexDiagonalForm_reindex, Equiv.symm_symm, hr, ← complexDiagonalForm_orthogonalSum, Witt.ofData_sum] at h
    obtain ⟨k,hk⟩ := ih w'
    obtain ⟨l,hl⟩ := complexScalarForm_class r
    refine ⟨k+l, ?_⟩
    rw [h,hk,show complexDiagonalForm (fun _ : Fin 1 => r) = complexScalarForm r from rfl,hl,add_zsmul]

lemma complexForm_class (a : HermitianFormData ℂ ι) : ∃ k : ℤ, Witt.ofData a = k • complexWittUnit := by
  let e := Fintype.equivFin ι
  let w := (show a.gram.IsHermitian from a.gram_selfAdjoint).eigenvalues
  have hd := Witt.ofData_isometry _ _ (complexFormDiagonalIsometry a)
  have hr := Witt.ofData_isometry _ _ ((complexDiagonalForm w).reindexIsometry e)
  rw [complexDiagonalForm_reindex] at hr
  change Witt.ofData a = Witt.ofData (complexDiagonalForm w) at hd
  rw [hd,hr]
  exact complexDiagonalForm_class_fin _ _

end ComplexSignature



def complexWittGeneratorMap : ℤ →+ Witt ℂ where
  toFun z := z • complexWittUnit
  map_zero' := zero_zsmul _
  map_add' a b := add_zsmul _ a b

theorem complexWittGeneratorMap_leftInverse : Function.LeftInverse complexWittGeneratorMap complexWittSignature := by
  have h : complexWittGeneratorMap.comp complexWittSignature = AddMonoidHom.id (Witt ℂ) := by
    apply Witt.hom_ext
    intro a
    obtain ⟨k,hk⟩ := complexForm_class a.data
    have hData : Witt.ofData a.data = Witt.of a :=
      (Witt.of_isometry a a.data.toFin (a.data.reindexIsometry (Fintype.equivFin (Fin a.size)))).symm
    rw [hData] at hk
    change complexWittSignature (Witt.of a) • complexWittUnit = Witt.of a
    rw [hk,map_zsmul,complexWittSignature_unit, zsmul_eq_mul, mul_one]
    simp
  intro a
  exact DFunLike.congr_fun h a

theorem complexWittGeneratorMap_rightInverse : Function.RightInverse complexWittGeneratorMap complexWittSignature := by
  intro k
  change complexWittSignature (k • complexWittUnit) = k
  rw [map_zsmul,complexWittSignature_unit,zsmul_eq_mul,mul_one]
  simp

def complexWittEquivInt : Witt ℂ ≃+ ℤ :=
  AddEquiv.ofBijective complexWittSignature
    ⟨complexWittGeneratorMap_leftInverse.injective, complexWittGeneratorMap_rightInverse.surjective⟩

open scoped TensorProduct

def rationalComplexWittEquivRat : RationalWitt ℂ ≃ₗ[ℤ] ℚ :=
  (TensorProduct.congr (LinearEquiv.refl ℤ ℚ) complexWittEquivInt.toIntLinearEquiv).trans (TensorProduct.rid ℤ ℚ)


section RationalFourSquares

open scoped Matrix

theorem rational_sum_four_squares (r : ℚ) (hr : 0 < r) :
    ∃ a b c d : ℚ, a^2+b^2+c^2+d^2 = r := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hr.le)
  obtain ⟨a,b,c,d,hs⟩ := Nat.sum_four_squares (m*r.den)
  have hq : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 = (m : ℚ) * r.den := by
    exact_mod_cast hs
  have hn : (r.den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz r
  have hr' : (m : ℚ)/(r.den : ℚ) = r := by rw [← Int.cast_natCast,←hm,Rat.num_div_den]
  refine ⟨(a : ℚ)/r.den, (b : ℚ)/r.den, (c : ℚ)/r.den, (d : ℚ)/r.den, ?_⟩
  calc
    _ = ((a : ℚ)^2+(b : ℚ)^2+(c : ℚ)^2+(d : ℚ)^2)/(r.den : ℚ)^2 := by field_simp
    _ = (m : ℚ)/(r.den : ℚ) := by rw [hq]; field_simp
    _ = r := hr'

def rationalFourSquareMatrix (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, -b, -c, -d; b, a, -d, c; c,d,a,-b; d,-c,b,a]

theorem rationalFourSquareMatrix_transpose_mul (a b c d : ℚ) :
    (rationalFourSquareMatrix a b c d)ᵀ * rationalFourSquareMatrix a b c d =
      (a^2+b^2+c^2+d^2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rationalFourSquareMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem rationalFourSquareMatrix_mul_transpose (a b c d : ℚ) :
    rationalFourSquareMatrix a b c d * (rationalFourSquareMatrix a b c d)ᵀ =
      (a^2+b^2+c^2+d^2) • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rationalFourSquareMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

def rationalFourScalarForm (r : ℚ) : HermitianFormData ℚ (Fin 4) :=
  diagonalHermitianForm (fun _ => r) (by simp)

lemma rationalFourScalarForm_projection (r : ℚ) (hr : r ≠ 0) : (rationalFourScalarForm r).projection = 1 := by
  simp [rationalFourScalarForm, diagonalHermitianForm, hr]

lemma rationalFourScalarForm_gram (r : ℚ) : (rationalFourScalarForm r).gram = r • 1 := by
  ext i j
  simp [rationalFourScalarForm, diagonalHermitianForm, diagonal_apply, Matrix.one_apply]

theorem rationalFourPositiveIsometry_nonempty (r : ℚ) (hr : 0 < r) :
    Nonempty ((rationalFourScalarForm r).Isometry (rationalFourScalarForm 1)) := by
  obtain ⟨a,b,c,d,h⟩ := rational_sum_four_squares r hr
  let Q := rationalFourSquareMatrix a b c d
  have hQ : Qᴴ * Q = r • 1 := by rw [conjTranspose_eq_transpose_of_trivial]; exact (rationalFourSquareMatrix_transpose_mul a b c d).trans (by rw [h])
  have hQ' : Q * Qᴴ = r • 1 := by rw [conjTranspose_eq_transpose_of_trivial]; exact (rationalFourSquareMatrix_mul_transpose a b c d).trans (by rw [h])
  refine ⟨
    { forward := Q
      backward := r⁻¹ • Qᴴ
      forward_corner := ?_
      backward_corner := ?_
      backward_forward := ?_
      forward_backward := ?_
      preserves_gram := ?_ }⟩
  · rw [rationalFourScalarForm_projection 1 one_ne_zero, rationalFourScalarForm_projection r hr.ne', Matrix.one_mul, Matrix.mul_one]
  · rw [rationalFourScalarForm_projection 1 one_ne_zero, rationalFourScalarForm_projection r hr.ne', Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.smul_mul,hQ,smul_smul,inv_mul_cancel₀ hr.ne',one_smul,rationalFourScalarForm_projection r hr.ne']
  · rw [Matrix.mul_smul,hQ',smul_smul,inv_mul_cancel₀ hr.ne',one_smul,rationalFourScalarForm_projection 1 one_ne_zero]
  · rw [rationalFourScalarForm_gram 1,one_smul,Matrix.mul_one,hQ,rationalFourScalarForm_gram]


def rationalFourPositiveIsometry (r : ℚ) (hr : 0 < r) :
    (rationalFourScalarForm r).Isometry (rationalFourScalarForm 1) :=
  Classical.choice (rationalFourPositiveIsometry_nonempty r hr)

end RationalFourSquares


section IntegralLattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped nonZeroDivisors

def integerVectorCast : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by ext i; simp
  map_smul' k x := by ext i; simp [Int.cast_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma integerVectorCast_injective : Function.Injective (integerVectorCast (ι := ι)) := by
  intro x y h
  ext i
  exact Int.cast_injective (α := ℚ) (congrFun h i)

theorem rationalVector_integerMultiple (x : ι → ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ y : ι → ℤ, integerVectorCast y = (m : ℚ) • x := by
  let n : ℕ := ∏ i, (x i).den
  let y (i : ι) : ℤ := (∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) * (x i).num
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => Rat.den_nz _)
  refine ⟨(n : ℤ), by exact_mod_cast hn, y, ?_⟩
  ext i
  change (y i : ℚ) = (n : ℚ) * x i
  have hp : (∏ j ∈ Finset.univ.erase i, (x j).den) * (x i).den = n :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hpq : ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℚ) * (x i).den = (n : ℚ) := by exact_mod_cast hp
  have hden : ((x i).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz (x i)
  change (↑(((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℤ) * (x i).num : ℤ) : ℚ) = _
  push_cast
  rw [← hpq]
  calc _ = ((∏ j ∈ Finset.univ.erase i, (x j).den : ℕ) : ℚ) *
      ((x i).den * ((x i).num / (x i).den : ℚ)) := by field_simp; push_cast; ring
    _ = _ := by rw [Rat.num_div_den]; ring

def rationalIntegralLattice (W : Submodule ℚ (ι → ℚ)) : Submodule ℤ (ι → ℤ) :=
  (W.restrictScalars ℤ).comap integerVectorCast

def rationalIntegralLatticeMap (W : Submodule ℚ (ι → ℚ)) : rationalIntegralLattice W →ₗ[ℤ] W where
  toFun y := ⟨integerVectorCast y.1, y.2⟩
  map_add' a b := Subtype.ext (map_add integerVectorCast a.1 b.1)
  map_smul' r a := Subtype.ext (map_smul integerVectorCast r a.1)

omit [Fintype ι] [DecidableEq ι] in
lemma rationalIntegralLatticeMap_injective (W : Submodule ℚ (ι → ℚ)) :
    Function.Injective (rationalIntegralLatticeMap W) := by
  intro a b h
  exact Subtype.ext (integerVectorCast_injective (congrArg Subtype.val h))

theorem rationalIntegralLattice_localization (W : Submodule ℚ (ι → ℚ)) :
    IsLocalizedModule ℤ⁰ (rationalIntegralLatticeMap W) where
  map_units s := by
    rw [Module.End.isUnit_iff]
    have hs : (s.val : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
    change Function.Bijective (fun z : W => s.val • z)
    constructor
    · intro a b h
      have h' := congrArg ((s.val : ℚ)⁻¹ • ·) h
      simpa [← Int.cast_smul_eq_zsmul ℚ, smul_smul, hs] using h'
    · intro z
      refine ⟨(s.val : ℚ)⁻¹ • z, ?_⟩
      change s.val • ((s.val : ℚ)⁻¹ • z) = z
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ hs, one_smul]
  surj z := by
    obtain ⟨m,hm,y,hy⟩ := rationalVector_integerMultiple z.1
    have hL : y ∈ rationalIntegralLattice W := by
      change integerVectorCast y ∈ W
      rw [hy]
      exact W.smul_mem _ z.2
    refine ⟨(⟨y,hL⟩,⟨m,mem_nonZeroDivisors_iff_ne_zero.mpr hm⟩), ?_⟩
    apply Subtype.ext
    change m • z.1 = integerVectorCast y
    rw [← Int.cast_smul_eq_zsmul ℚ, hy]
  exists_of_eq h := by
    rw [rationalIntegralLatticeMap_injective W h]
    exact ⟨1,rfl⟩

theorem rationalIntegralLattice_rank (W : Submodule ℚ (ι → ℚ)) :
    Module.finrank ℤ (rationalIntegralLattice W) = Module.finrank ℚ W := by
  let := rationalIntegralLattice_localization W
  exact (Module.finrank_of_isLocalizedModule_of_free ℚ ℤ⁰ (rationalIntegralLatticeMap W)).symm

omit [DecidableEq ι] in
theorem rationalIntegralLattice_split (W : Submodule ℚ (ι → ℚ)) :
    ∃ K : Submodule ℤ (ι → ℤ), IsCompl (rationalIntegralLattice W) K := by
  let L := rationalIntegralLattice W
  let f : (ι → ℤ) →ₗ[ℤ] ((ι → ℚ) ⧸ W) := (W.mkQ.restrictScalars ℤ).comp integerVectorCast
  have hker : LinearMap.ker f = L := by
    ext x
    change f x = 0 ↔ integerVectorCast x ∈ W
    exact Submodule.Quotient.mk_eq_zero W
  let j := L.liftQ f hker.ge
  have hj : Function.Injective j := LinearMap.ker_eq_bot.mp (L.ker_liftQ_eq_bot' f hker.symm)
  let : Module.IsTorsionFree ℤ ((ι → ℚ) ⧸ W) :=
    Module.IsTorsionFree.comap (fun z : ℤ => (z : ℚ))
      (fun r hr => isRegular_iff_ne_zero.mpr (by exact_mod_cast (isRegular_iff_ne_zero.mp hr)))
      (fun r z => Int.cast_smul_eq_zsmul ℚ r z)
  let : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ L) :=
    Function.Injective.moduleIsTorsionFree j hj (fun r z => map_smul j r z)
  obtain ⟨s,hs⟩ := L.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective L))
  let t := s.comp L.mkQ
  have ht : IsIdempotentElem t := by
    change t*t=t
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun hs (L.mkQ x)
    change s (L.mkQ (s (L.mkQ x))) = s (L.mkQ x)
    exact congrArg s hx
  have htker : LinearMap.ker t = L := by
    ext x
    constructor
    · intro hx
      have h : s (L.mkQ x) = 0 := LinearMap.mem_ker.mp hx
      have hsx := LinearMap.congr_fun hs (L.mkQ x)
      change L.mkQ (s (L.mkQ x)) = L.mkQ x at hsx
      rw [h,map_zero] at hsx
      exact Submodule.Quotient.mk_eq_zero L |>.mp hsx.symm
    · intro hx
      apply LinearMap.mem_ker.mpr
      change s (L.mkQ x) = 0
      rw [show L.mkQ x = 0 from Submodule.Quotient.mk_eq_zero L |>.mpr hx,map_zero]
  refine ⟨LinearMap.range t, ?_⟩
  change IsCompl L (LinearMap.range t)
  rw [← htker]
  exact (LinearMap.IsIdempotentElem.isCompl ht).symm

end IntegralLattice


section FreeProjectives

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [StarRing R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem form_isometry_free_range (a : HermitianFormData R ι) :
    ∃ n : ℕ, ∃ b : HermitianFormData R (Fin n), b.projection = 1 ∧ Nonempty (a.Isometry b) := by
  let V := LinearMap.range a.projection.mulVecLin
  let basis := (Module.basisOfFiniteTypeTorsionFree' (R := R) (M := V))
  let n := basis.1
  let e : V ≃ₗ[R] (Fin n → R) := basis.2.equivFun
  let π : (ι → R) →ₗ[R] V := a.projection.mulVecLin.codRestrict V (fun x => LinearMap.mem_range_self _ x)
  let F₀ : (Fin n → R) →ₗ[R] (ι → R) := V.subtype.comp e.symm.toLinearMap
  let B₀ : (ι → R) →ₗ[R] (Fin n → R) := e.toLinearMap.comp π
  let F := LinearMap.toMatrix' F₀
  let B := LinearMap.toMatrix' B₀
  have hπ (x : V) : π x.1 = x := by
    obtain ⟨y,hy⟩ := x.2
    apply Subtype.ext
    change a.projection *ᵥ x.1 = x.1
    change a.projection *ᵥ y = x.1 at hy
    rw [← hy, mulVec_mulVec, a.projection_sq]
  have hBF : B * F = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    apply LinearMap.ext
    intro x
    change e (π (e.symm x).1) = x
    rw [hπ, e.apply_symm_apply]
  have hFB : F * B = a.projection := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change (e.symm (e (π x))).1 = a.projection *ᵥ x
    rw [e.symm_apply_apply]
    rfl
  have hPF : a.projection * F = F := by rw [← hFB, Matrix.mul_assoc, hBF, Matrix.mul_one]
  have hBP : B * a.projection = B := by rw [← hFB, ← Matrix.mul_assoc, hBF, Matrix.one_mul]
  let D := Fᴴ * a.gram * F
  let E := B * a.inverse * Bᴴ
  have hED : E*D=1 := by
    calc
      E*D = B * a.inverse * ((F*B)ᴴ * a.gram) * F := by
        simp only [E,D,conjTranspose_mul,Matrix.mul_assoc]
      _ = B * a.inverse * a.gram * F := by rw [hFB,a.projection_star_gram]
      _ = B*F := by rw [Matrix.mul_assoc B a.inverse a.gram, a.inverse_gram, hBP]
      _ = 1 := hBF
  have hDE : D*E=1 := by
    calc
      D*E = Fᴴ * (a.gram * (F*B) * a.inverse) * Bᴴ := by
        simp only [D,E,Matrix.mul_assoc]
      _ = Fᴴ * a.projectionᴴ * Bᴴ := by rw [hFB,a.gram_projection,a.gram_inverse]
      _ = (B * a.projection * F)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hBP,hBF,conjTranspose_one]
  let b : HermitianFormData R (Fin n) :=
    { projection := 1
      gram := D
      inverse := E
      projection_sq := by simp
      gram_corner := by simp
      gram_selfAdjoint := by simp [D,Matrix.conjTranspose_mul,a.gram_selfAdjoint,Matrix.mul_assoc]
      inverse_corner := by simp
      inverse_gram := hED
      gram_inverse := by simpa using hDE }
  refine ⟨n,b,rfl,⟨
    { forward := B
      backward := F
      forward_corner := ?_
      backward_corner := ?_
      backward_forward := hFB
      forward_backward := hBF
      preserves_gram := ?_ }⟩⟩
  · change 1 * B * a.projection = B
    rw [Matrix.one_mul,hBP]
  · change a.projection * F * 1 = F
    rw [Matrix.mul_one,hPF]
  · change Bᴴ * (Fᴴ * a.gram * F) * B = a.gram
    calc
      _ = (F*B)ᴴ * a.gram * (F*B) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hFB,a.gram_corner]

end FreeProjectives

section IntegralMetabolic

open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integralMetabolicCorrection (D : Matrix ι ι ℤ) (hD : Dᴴ = D) :
    ∃ S V : Matrix ι ι ℤ, S + Sᴴ + D + Vᴴ * V = 0 := by
  classical
  let := Fintype.equivFin ι |>.linearOrder
  let V := diagonal (fun i => D i i)
  let S : Matrix ι ι ℤ := fun i j => if i = j then -(D i i * (D i i + 1) / 2)
    else if i < j then -D i j else 0
  refine ⟨S,V,?_⟩
  have hV : Vᴴ * V = diagonal (fun i => D i i * D i i) := by
    simp [V, diagonal_mul_diagonal]
  have hDs (i j : ι) : D j i = D i j := by
    simpa using congrFun (congrFun hD i) j
  rw [hV]
  ext i j
  simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.conjTranspose_apply, star_trivial]
  by_cases hij : i = j
  · subst j
    simp only [S, ite_eq_left rfl, diagonal_apply_eq]
    obtain ⟨k,hk⟩ := Int.even_mul_succ_self (D i i)
    rw [hk]
    have h : (k+k)/2 = k := by omega
    rw [h]
    nlinarith
  · rw [diagonal_apply_ne _ hij]
    by_cases hlt : i < j
    · have hn : ¬j < i := not_lt_of_ge hlt.le
      simp [S,hij,Ne.symm hij,hlt,hn]
    · have hgt : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      simp [S,hij,Ne.symm hij,hlt,hgt,hDs i j]

variable {R : Type*} [Ring R] [StarRing R]

def metabolicFormFin2 (D : R) (hD : star D = D) : HermitianFormData R (Fin 2) where
  projection := 1
  gram := !![0,1;1,D]
  inverse := !![-D,1;1,0]
  projection_sq := by simp
  gram_corner := by simp
  gram_selfAdjoint := by ext i j; fin_cases i <;> fin_cases j <;> simp [hD]
  inverse_corner := by simp
  inverse_gram := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  gram_inverse := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

def identityForm (ι : Type*) [Fintype ι] [DecidableEq ι] : HermitianFormData R ι :=
  HermitianFormData.projectionForm 1 1 (by simp) (by simp) (by simp) (by simp)

lemma metabolicFormFin2_zero_class : Witt.ofData (metabolicFormFin2 (R := R) 0 (by simp)) = 0 := by
  let H := HermitianFormData.hyperbolic (1 : Matrix (Fin 1) (Fin 1) R) (by simp)
  have h : H.reindex (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) = metabolicFormFin2 0 (by simp) := by
    apply HermitianFormData.ext' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      first | rfl | change star (1 : R) = 1; simp | change (0 : R) = -0; simp
  rw [←h,Witt.ofData_reindex,Witt.ofData_hyperbolic]

lemma metabolicFormFin2_stable (D S V : R) (hD : star D = D)
    (hS : S + star S + D + star V * V = 0) :
    Witt.ofData (metabolicFormFin2 D hD) = 0 := by
  let a := (metabolicFormFin2 D hD).orthogonalSum (identityForm (R := R) (Fin 1))
  let b := (metabolicFormFin2 (R := R) 0 (by simp)).orthogonalSum (identityForm (R := R) (Fin 1))
  let e : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv
  have haP : (a.reindex e).projection = 1 := by
    simp [a,HermitianFormData.reindex,HermitianFormData.orthogonalSum,metabolicFormFin2,identityForm,
      HermitianFormData.projectionForm,fromBlocks_one]
  have hbP : (b.reindex e).projection = 1 := by
    simp [b,HermitianFormData.reindex,HermitianFormData.orthogonalSum,metabolicFormFin2,identityForm,
      HermitianFormData.projectionForm,fromBlocks_one]
  have haG : (a.reindex e).gram = !![0,1,0;1,D,0;0,0,1] := by
    simp only [a,HermitianFormData.reindex,HermitianFormData.orthogonalSum,identityForm,
      HermitianFormData.projectionForm,Matrix.one_mul,metabolicFormFin2]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hbG : (b.reindex e).gram = !![0,1,0;1,0,0;0,0,1] := by
    simp only [b,HermitianFormData.reindex,HermitianFormData.orthogonalSum,identityForm,
      HermitianFormData.projectionForm,Matrix.one_mul,metabolicFormFin2]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  let F : Matrix (Fin 3) (Fin 3) R := !![1,S,star V;0,1,0;0,-V,1]
  let B : Matrix (Fin 3) (Fin 3) R := !![1,-S-star V*V,-star V;0,1,0;0,V,1]
  have hIso : (b.reindex e).Isometry (a.reindex e) :=
    { forward := F
      backward := B
      forward_corner := by simp [haP,hbP]
      backward_corner := by simp [haP,hbP]
      backward_forward := by
        rw [hbP]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F,B,Matrix.mul_apply,Fin.sum_univ_three]
        abel
      forward_backward := by
        rw [haP]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F,B,Matrix.mul_apply,Fin.sum_univ_three]
        abel
      preserves_gram := by
        rw [haG,hbG]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F,Matrix.mul_apply,Fin.sum_univ_three]
        abel_nf at hS ⊢
        exact hS }
  have h := Witt.ofData_isometry _ _ hIso
  rw [Witt.ofData_reindex,Witt.ofData_reindex] at h
  change Witt.ofData ((metabolicFormFin2 0 (by simp)).orthogonalSum _) =
    Witt.ofData ((metabolicFormFin2 D hD).orthogonalSum _) at h
  rw [Witt.ofData_sum,Witt.ofData_sum,metabolicFormFin2_zero_class,zero_add] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

def metabolicIntegralForm (D : Matrix ι ι ℤ) (hD : Dᴴ = D) : HermitianFormData ℤ (ι ⊕ ι) where
  projection := 1
  gram := fromBlocks 0 1 1 D
  inverse := fromBlocks (-D) 1 1 0
  projection_sq := by simp
  gram_corner := by simp
  gram_selfAdjoint := by rw [fromBlocks_conjTranspose,hD]; simp
  inverse_corner := by simp
  inverse_gram := by simp [fromBlocks_multiply,fromBlocks_one]
  gram_inverse := by simp [fromBlocks_multiply,fromBlocks_one]

def finTwoProdEquivSum (ι : Type*) : Fin 2 × ι ≃ ι ⊕ ι where
  toFun x := if x.1 = 0 then Sum.inl x.2 else Sum.inr x.2
  invFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  left_inv x := by rcases x with ⟨i,j⟩; fin_cases i <;> rfl
  right_inv x := by cases x <;> rfl

theorem metabolicIntegralForm_class (D : Matrix ι ι ℤ) (hD : Dᴴ = D) :
    Witt.ofData (metabolicIntegralForm D hD) = 0 := by
  obtain ⟨S,V,h⟩ := integralMetabolicCorrection D hD
  let a := metabolicFormFin2 D (show star D = D from hD)
  have hz : Witt.ofData a = 0 := metabolicFormFin2_stable D S V hD h
  let b : HermitianForm (Matrix ι ι ℤ) := ⟨2,a⟩
  have hz' : Witt.of b = 0 := (Witt.ofData_fin b).symm.trans hz
  have hf := congrArg (Witt.flatten ℤ ι) hz'
  rw [Witt.flatten_of,map_zero] at hf
  change Witt.ofData a.flatten = 0 at hf
  have he : a.flatten.reindex (finTwoProdEquivSum ι) = metabolicIntegralForm D hD := by
    apply HermitianFormData.ext' <;> ext (i|i) (j|j) <;>
      simp [a,metabolicFormFin2,metabolicIntegralForm,HermitianFormData.flatten,HermitianFormData.reindex,
        finTwoProdEquivSum,Matrix.comp_apply,Matrix.one_apply]
  rw [←he,Witt.ofData_reindex,hf]

end IntegralMetabolic

section RationalDiagonalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rationalForm_diagonal (a : HermitianFormData ℚ ι) (hp : a.projection = 1) :
    ∃ w : Fin (Fintype.card ι) → ℚ, (∀ i, w i ≠ 0) ∧
      Nonempty (a.Isometry (diagonalHermitianForm w (by simp))) := by
  let B : LinearMap.BilinForm ℚ (ι → ℚ) := Matrix.toLinearMap₂' ℚ a.gram
  have hA : a.gram.IsSymm := by
    change a.gramᵀ = a.gram
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact a.gram_selfAdjoint
  have hB : B.IsSymm := by
    constructor
    intro x y
    simp only [B,Matrix.toLinearMap₂'_apply']
    exact hA.dotProduct_mulVec_comm
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hB)
  let τ : Fin (Module.finrank ℚ (ι → ℚ)) ≃ Fin (Fintype.card ι) := finCongr (by simp)
  let c := b.reindex τ
  let w := fun i => B (c i) (c i)
  have hO : B.IsOrthoᵢ c := by
    rw [LinearMap.isOrthoᵢ_def] at hb ⊢
    intro i j hij
    simpa only [c,Module.Basis.reindex_apply] using hb (τ.symm i) (τ.symm j) (fun h => hij (τ.symm.injective h))
  have hB' : B.SeparatingLeft := by
    apply (LinearMap.separatingLeft_toLinearMap₂'_iff_det_ne_zero).mpr
    exact Matrix.det_ne_zero_of_left_inverse (a.inverse_gram.trans hp)
  have hw : ∀ i, w i ≠ 0 := hO.not_isOrtho_basis_self_of_separatingLeft hB'
  let d := diagonalHermitianForm w (by simp)
  let e := Pi.basisFun ℚ ι
  let F := e.toMatrix c
  let G := c.toMatrix e
  have hFG : F*G=1 := Module.Basis.toMatrix_mul_toMatrix_flip e c
  have hGF : G*F=1 := Module.Basis.toMatrix_mul_toMatrix_flip c e
  have hD : Fᴴ * a.gram * F = diagonal w := by
    rw [conjTranspose_eq_transpose_of_trivial]
    have hM : LinearMap.BilinForm.toMatrix e B = a.gram := by
      rw [LinearMap.BilinForm.toMatrix_basisFun]
      exact (Matrix.toLinearMap₂' ℚ).symm_apply_apply _
    rw [←hM]
    change (e.toMatrix c)ᵀ * LinearMap.BilinForm.toMatrix e B * e.toMatrix c = _
    rw [LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply,Matrix.diagonal_apply]
    split_ifs with hij
    · subst j; rfl
    · exact hO hij
  have hd : d.projection = 1 := by simp [d,diagonalHermitianForm,hw]
  refine ⟨w,hw,⟨{
    forward := G
    backward := F
    forward_corner := by change d.projection * G * a.projection = G; rw [hp,hd,Matrix.one_mul,Matrix.mul_one]
    backward_corner := by change a.projection * F * d.projection = F; rw [hp,hd,Matrix.one_mul,Matrix.mul_one]
    backward_forward := hFG.trans hp.symm
    forward_backward := hGF.trans hd.symm
    preserves_gram := ?_ }⟩⟩
  change Gᴴ * diagonal w * G = a.gram
  rw [←hD]
  calc
    _ = (F*G)ᴴ * a.gram * (F*G) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hFG,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]

end RationalDiagonalization

section IntegralLagrangian

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def integralRationalStarHom : ℤ →⋆ₙ+* ℚ :=
  { (Int.castRingHom ℚ).toNonUnitalRingHom with map_star' := fun _ => by simp }

def rationalComplexStarHom : ℚ →⋆ₙ+* ℂ :=
  { (Rat.castHom ℂ).toNonUnitalRingHom with map_star' := fun _ => by simp }

def integralComplexStarHom : ℤ →⋆ₙ+* ℂ := rationalComplexStarHom.comp integralRationalStarHom

theorem integralForm_isotropic_halfRank (a : HermitianFormData ℤ ι) (hp : a.projection = 1)
    (W : Submodule ℚ (ι → ℚ)) (hW : 2 * Module.finrank ℚ W = Fintype.card ι)
    (hiso : ∀ x ∈ W, ∀ y ∈ W,
      x ⬝ᵥ (a.map integralRationalStarHom).gram *ᵥ y = 0) : Witt.ofData a = 0 := by
  let L := rationalIntegralLattice W
  obtain ⟨K,hK⟩ := rationalIntegralLattice_split W
  let n := Module.finrank ℚ W
  have hL : Module.finrank ℤ L = n := rationalIntegralLattice_rank W
  let e := L.prodEquivOfIsCompl K hK
  have hr := e.finrank_eq
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,hL] at hr
  have hK' : Module.finrank ℤ K = n := by omega
  let b := ((Module.finBasisOfFinrankEq ℤ L hL).prod (Module.finBasisOfFinrankEq ℤ K hK')).map e
  let c := Pi.basisFun ℤ ι
  let F := c.toMatrix b
  let G := b.toMatrix c
  have hFG : F*G=1 := Module.Basis.toMatrix_mul_toMatrix_flip c b
  have hGF : G*F=1 := Module.Basis.toMatrix_mul_toMatrix_flip b c
  let A := Fᴴ * a.gram * F
  let E := G * a.inverse * Gᴴ
  have hAE : A*E=1 := by
    calc
      _ = Fᴴ * a.gram * (F*G) * a.inverse * Gᴴ := by simp only [A,E,Matrix.mul_assoc]
      _ = (G*F)ᴴ := by rw [hFG,Matrix.mul_one,Matrix.mul_assoc Fᴴ a.gram a.inverse,
        a.gram_inverse,hp,conjTranspose_one,Matrix.mul_one,conjTranspose_mul]
      _ = 1 := by rw [hGF,conjTranspose_one]
  have hEA : E*A=1 := by
    calc
      _ = G * a.inverse * (F*G)ᴴ * a.gram * F := by simp only [E,A,conjTranspose_mul,Matrix.mul_assoc]
      _ = G*F := by rw [hFG,conjTranspose_one,Matrix.mul_one,Matrix.mul_assoc G a.inverse a.gram,
        a.inverse_gram,hp,Matrix.mul_one]
      _ = 1 := hGF
  have hA : Aᴴ = A := by
    change (Fᴴ * a.gram * F)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_mul,a.gram_selfAdjoint,conjTranspose_conjTranspose,←Matrix.mul_assoc]
  have hA₀ : A.toBlocks₁₁ = 0 := by
    let B : LinearMap.BilinForm ℤ (ι → ℤ) := Matrix.toLinearMap₂' ℤ a.gram
    have hM : A = LinearMap.BilinForm.toMatrix b B := by
      change Fᴴ * a.gram * F = _
      rw [conjTranspose_eq_transpose_of_trivial]
      have hMc : LinearMap.BilinForm.toMatrix c B = a.gram := by
        rw [LinearMap.BilinForm.toMatrix_basisFun]
        exact (Matrix.toLinearMap₂' ℤ).symm_apply_apply _
      rw [←hMc]
      exact LinearMap.BilinForm.toMatrix_mul_basis_toMatrix _ _ _
    have hb (i : Fin n) : b (Sum.inl i) ∈ L := by
      change e (((Module.finBasisOfFinrankEq ℤ L hL).prod (Module.finBasisOfFinrankEq ℤ K hK')) (Sum.inl i)) ∈ L
      rw [Submodule.coe_prodEquivOfIsCompl',Module.Basis.prod_apply_inl_fst,Module.Basis.prod_apply_inl_snd]
      simp
    ext i j
    change A (Sum.inl i) (Sum.inl j) = 0
    rw [hM,LinearMap.BilinForm.toMatrix_apply]
    have h := hiso (integerVectorCast (b (Sum.inl i))) (hb i)
      (integerVectorCast (b (Sum.inl j))) (hb j)
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_zero]
    rw [show B (b (Sum.inl i)) (b (Sum.inl j)) =
      b (Sum.inl i) ⬝ᵥ a.gram *ᵥ b (Sum.inl j) from Matrix.toLinearMap₂'_apply' _ _ _]
    simp only [dotProduct,Matrix.mulVec]
    push_cast
    exact h
  let B := A.toBlocks₁₂
  let D := A.toBlocks₂₂
  let Z := E.toBlocks₂₁
  have hB : A.toBlocks₂₁ = Bᴴ := by
    ext i j
    exact (congrFun (congrFun hA (Sum.inr i)) (Sum.inl j)).symm
  have hD : Dᴴ = D := by
    ext i j
    exact congrFun (congrFun hA (Sum.inr i)) (Sum.inr j)
  have hAb : A = fromBlocks 0 B Bᴴ D := by
    rw [← Matrix.fromBlocks_toBlocks A,hA₀,hB]
  have hBZ : B*Z=1 := by
    have h := congrArg Matrix.toBlocks₁₁ hAE
    rw [hAb,←Matrix.fromBlocks_toBlocks E,Matrix.fromBlocks_multiply] at h
    have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ).toBlocks₁₁ = 1 := by
      rw [←Matrix.fromBlocks_one (l := Fin n) (m := Fin n),Matrix.toBlocks_fromBlocks₁₁]
    rw [h1] at h
    simpa [B,Z] using h
  have hZB : Z*B=1 := mul_eq_one_comm.mp hBZ
  let T := fromBlocks Zᴴ 0 0 (1 : Matrix (Fin n) (Fin n) ℤ)
  let U := fromBlocks Bᴴ 0 0 (1 : Matrix (Fin n) (Fin n) ℤ)
  have hTU : T*U=1 := by
    change fromBlocks Zᴴ 0 0 1 * fromBlocks Bᴴ 0 0 1 = _
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [←conjTranspose_mul,hBZ,conjTranspose_one,fromBlocks_one]
  have hUT : U*T=1 := by
    change fromBlocks Bᴴ 0 0 1 * fromBlocks Zᴴ 0 0 1 = _
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    rw [←conjTranspose_mul,hZB,conjTranspose_one,fromBlocks_one]
  have hT : Tᴴ * A * T = (metabolicIntegralForm D hD).gram := by
    rw [hAb]
    have h₁ : Bᴴ*Zᴴ=1 := by rw [←conjTranspose_mul,hZB,conjTranspose_one]
    simp only [T,metabolicIntegralForm,fromBlocks_conjTranspose,conjTranspose_conjTranspose,
      conjTranspose_zero,conjTranspose_one,fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
      Matrix.mul_one,Matrix.one_mul,add_zero,zero_add,hZB,h₁]
  let m := metabolicIntegralForm D hD
  have hIso : m.Isometry a :=
    { forward := F*T
      backward := U*G
      forward_corner := by simp [hp,m,metabolicIntegralForm]
      backward_corner := by simp [hp,m,metabolicIntegralForm]
      backward_forward := by
        change U*G*(F*T)=1
        rw [Matrix.mul_assoc U G,←Matrix.mul_assoc G F,hGF,Matrix.one_mul,hUT]
      forward_backward := by
        rw [hp,Matrix.mul_assoc F T,←Matrix.mul_assoc T U,hTU,Matrix.one_mul,hFG]
      preserves_gram := by
        change (F*T)ᴴ*a.gram*(F*T) = m.gram
        calc
          _ = Tᴴ*A*T := by simp only [A,conjTranspose_mul,Matrix.mul_assoc]
          _ = _ := hT }
  exact (Witt.ofData_isometry _ _ hIso).symm.trans (metabolicIntegralForm_class D hD)

end IntegralLagrangian

section IndexedForms

variable {R : Type*} [Ring R] [StarRing R]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ν]

def indexedForm (a : ν → HermitianFormData R ι) : HermitianFormData R (ι × ν) where
  projection := blockDiagonal (fun j => (a j).projection)
  gram := blockDiagonal (fun j => (a j).gram)
  inverse := blockDiagonal (fun j => (a j).inverse)
  projection_sq := by rw [←blockDiagonal_mul]; simp [(a _).projection_sq]
  gram_corner := by rw [blockDiagonal_conjTranspose,←blockDiagonal_mul,←blockDiagonal_mul]; simp [(a _).gram_corner]
  gram_selfAdjoint := by rw [blockDiagonal_conjTranspose]; simp [(a _).gram_selfAdjoint]
  inverse_corner := by rw [blockDiagonal_conjTranspose,←blockDiagonal_mul,←blockDiagonal_mul]; simp [(a _).inverse_corner]
  inverse_gram := by rw [←blockDiagonal_mul]; simp [(a _).inverse_gram]
  gram_inverse := by rw [←blockDiagonal_mul,blockDiagonal_conjTranspose]; simp [(a _).gram_inverse]

def indexedFormIsometry {a : ν → HermitianFormData R ι} {b : ν → HermitianFormData R κ}
    (h : ∀ j, (a j).Isometry (b j)) : (indexedForm a).Isometry (indexedForm b) where
  forward := blockDiagonal (fun j => (h j).forward)
  backward := blockDiagonal (fun j => (h j).backward)
  forward_corner := by simp only [indexedForm,←blockDiagonal_mul]; simp [(h _).forward_corner]
  backward_corner := by simp only [indexedForm,←blockDiagonal_mul]; simp [(h _).backward_corner]
  backward_forward := by simp only [indexedForm,←blockDiagonal_mul]; simp [(h _).backward_forward]
  forward_backward := by simp only [indexedForm,←blockDiagonal_mul]; simp [(h _).forward_backward]
  preserves_gram := by simp only [indexedForm,blockDiagonal_conjTranspose,←blockDiagonal_mul]; simp [(h _).preserves_gram]

lemma indexedForm_projection_one [DecidableEq ι] {a : ν → HermitianFormData R ι}
    (h : ∀ j, (a j).projection = 1) : (indexedForm a).projection = 1 := by
  simp [indexedForm,h,show (fun _ : ν => (1 : Matrix ι ι R)) = 1 from rfl]

lemma indexedForm_map {S : Type*} [Ring S] [StarRing S] (f : R →⋆ₙ+* S)
    (a : ν → HermitianFormData R ι) : (indexedForm a).map f = indexedForm (fun j => (a j).map f) := by
  apply HermitianFormData.ext' <;> ext ⟨i,k⟩ ⟨j,l⟩ <;>
    simp [indexedForm,HermitianFormData.map,Matrix.blockDiagonal_apply] <;> split_ifs <;> simp_all

def fourCopiesEquiv (ι : Type*) : ι × Fin 4 ≃ (ι ⊕ ι) ⊕ (ι ⊕ ι) where
  toFun x := if x.2 = 0 then Sum.inl (Sum.inl x.1) else if x.2 = 1 then Sum.inl (Sum.inr x.1)
    else if x.2 = 2 then Sum.inr (Sum.inl x.1) else Sum.inr (Sum.inr x.1)
  invFun := Sum.elim (Sum.elim (fun i => (i,0)) (fun i => (i,1)))
    (Sum.elim (fun i => (i,2)) (fun i => (i,3)))
  left_inv x := by rcases x with ⟨i,j⟩; fin_cases j <;> rfl
  right_inv x := by rcases x with (i|i)|(i|i) <;> rfl

lemma fourCopies_class (a : HermitianFormData R ι) :
    Witt.ofData (indexedForm (fun _ : Fin 4 => a)) = 4 • Witt.ofData a := by
  have h : (indexedForm (fun _ : Fin 4 => a)).reindex (fourCopiesEquiv ι) =
    (a.orthogonalSum a).orthogonalSum (a.orthogonalSum a) := by
    apply HermitianFormData.ext' <;> ext ((i|i)|(i|i)) ((j|j)|(j|j)) <;> rfl
  rw [←Witt.ofData_reindex _ (fourCopiesEquiv ι),h,Witt.ofData_sum,Witt.ofData_sum]
  abel

end IndexedForms

section RationalIsotropicSubspace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def HasHalfRankIsotropicSubspace (a : HermitianFormData ℚ ι) : Prop :=
  ∃ W : Submodule ℚ (ι → ℚ), 2 * Module.finrank ℚ W = Fintype.card ι ∧
    ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ a.gram *ᵥ y = 0

theorem isometry_pullback_halfIsotropic {a : HermitianFormData ℚ ι} {b : HermitianFormData ℚ κ}
    (ha : a.projection = 1) (hb : b.projection = 1) (f : a.Isometry b)
    (h : HasHalfRankIsotropicSubspace b) : HasHalfRankIsotropicSubspace a := by
  obtain ⟨W,hW,hiso⟩ := h
  have hf : f.backward * f.forward = 1 := f.backward_forward.trans ha
  have hg : f.forward * f.backward = 1 := f.forward_backward.trans hb
  let e : (ι → ℚ) ≃ₗ[ℚ] (κ → ℚ) := LinearEquiv.ofLinearMap
    f.forward.mulVecLin f.backward.mulVecLin
    (by ext x; simp only [LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hg,Matrix.one_mulVec,LinearMap.id_apply])
    (by ext x; simp only [LinearMap.comp_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,hf,Matrix.one_mulVec,LinearMap.id_apply])
  let V := W.map e.symm.toLinearMap
  refine ⟨V,?_ ,?_⟩
  · rw [show Module.finrank ℚ V = Module.finrank ℚ W from e.symm.finrank_map_eq W,hW]
    simpa only [Module.finrank_fintype_fun_eq_card] using e.symm.finrank_eq
  · intro x hx y hy
    obtain ⟨x',hx',rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y',hy',rfl⟩ := Submodule.mem_map.mp hy
    change (f.backward *ᵥ x') ⬝ᵥ a.gram *ᵥ (f.backward *ᵥ y') = 0
    rw [←f.preserves_gram,conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec (f.backward *ᵥ y') f.forwardᵀ (b.gram*f.forward),
      ← Matrix.mulVec_mulVec (f.backward *ᵥ y') b.gram f.forward,Matrix.mulVec_mulVec y' f.forward f.backward,hg,Matrix.one_mulVec,
      Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec x' f.forward f.backward,hg,Matrix.one_mulVec,dotProduct_comm]
    exact hiso x' hx' y' hy'

end RationalIsotropicSubspace

section RationalBalance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rationalFourSignIsometry (r : ℚ) (hr : r ≠ 0) :
    Nonempty ((rationalFourScalarForm r).Isometry (rationalFourScalarForm (if 0 < r then 1 else -1))) := by
  by_cases h : 0 < r
  · simpa [h] using rationalFourPositiveIsometry_nonempty r h
  · have hneg : 0 < -r := by linarith [lt_of_le_of_ne (le_of_not_gt h) hr]
    let f := rationalFourPositiveIsometry (-r) hneg
    have hpr : (rationalFourScalarForm r).projection = 1 := rationalFourScalarForm_projection r hr
    have hpn : (rationalFourScalarForm (-r)).projection = 1 := rationalFourScalarForm_projection (-r) hneg.ne'
    have hp1 : (rationalFourScalarForm 1).projection = 1 := rationalFourScalarForm_projection 1 one_ne_zero
    have hpm : (rationalFourScalarForm (-1)).projection = 1 := rationalFourScalarForm_projection (-1) (by norm_num)
    simp only [ite_eq_right h]
    refine ⟨{
      forward := f.forward
      backward := f.backward
      forward_corner := by simp [hpr,hpm]
      backward_corner := by simp [hpr,hpm]
      backward_forward := by rw [hpr,←hpn]; exact f.backward_forward
      forward_backward := by rw [hpm,←hp1]; exact f.forward_backward
      preserves_gram := ?_ }⟩
    have hp := f.preserves_gram
    rw [rationalFourScalarForm_gram,rationalFourScalarForm_gram,one_smul,Matrix.mul_one] at hp
    rw [rationalFourScalarForm_gram,rationalFourScalarForm_gram,neg_smul,one_smul,mul_neg,Matrix.mul_one,
      neg_mul,hp,neg_smul,neg_neg]

def pairedSignForm (ι : Type*) [Fintype ι] [DecidableEq ι] : HermitianFormData ℚ (ι ⊕ ι) :=
  diagonalHermitianForm (Sum.elim (fun _ => 1) (fun _ => -1)) (by simp)

lemma pairedSignForm_projection : (pairedSignForm ι).projection = 1 := by
  change diagonal _ = _
  rw [←Matrix.diagonal_one]
  congr 1
  funext i; cases i <;> simp

theorem pairedSignForm_halfIsotropic : HasHalfRankIsotropicSubspace (pairedSignForm ι) := by
  let f : (ι → ℚ) →ₗ[ℚ] (ι ⊕ ι → ℚ) :=
    { toFun := fun v => Sum.elim v v
      map_add' := by intro x y; ext i; cases i <;> rfl
      map_smul' := by intro r x; ext i; cases i <;> rfl }
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact congrFun h (Sum.inl i)
  refine ⟨LinearMap.range f,?_,?_⟩
  · rw [←(LinearEquiv.ofInjective f hf).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
    omega
  · intro x hx y hy
    obtain ⟨x',rfl⟩ := hx
    obtain ⟨y',rfl⟩ := hy
    have hG : (pairedSignForm ι).gram = fromBlocks 1 0 0 (-1) := by
      ext (i|i) (j|j) <;> simp [pairedSignForm,diagonalHermitianForm,diagonal_apply,Matrix.one_apply]
      split_ifs <;> simp
    rw [hG]
    simp [dotProduct,Matrix.fromBlocks_mulVec,f,Fintype.sum_sum_type,Matrix.one_mulVec,Matrix.neg_mulVec]

@[simp] lemma rationalComplexStarHom_apply (r : ℚ) : rationalComplexStarHom r = (r : ℂ) := rfl

theorem rationalDiagonal_map_complex (w : ι → ℚ) :
    (diagonalHermitianForm w (by simp)).map rationalComplexStarHom = complexDiagonalForm (fun i => (w i : ℝ)) := by
  apply HermitianFormData.ext' <;> ext i j <;>
    simp [HermitianFormData.map,diagonalHermitianForm,complexDiagonalForm,diagonal_apply]
  split_ifs <;> simp_all

lemma indexedFourScalarForm_eq_diagonal (w : ι → ℚ) :
    indexedForm (fun i => rationalFourScalarForm (w i)) =
      diagonalHermitianForm (fun x : Fin 4 × ι => w x.2) (by simp) := by
  apply HermitianFormData.ext' <;>
    simp [indexedForm,rationalFourScalarForm,diagonalHermitianForm,Matrix.blockDiagonal_diagonal]

theorem balancedSignIndexed_halfIsotropic (w : ι → ℚ) (hw : ∀ i, w i ≠ 0)
    (hc : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0}) :
    HasHalfRankIsotropicSubspace (indexedForm (fun i => rationalFourScalarForm (if 0 < w i then 1 else -1))) := by
  let P := {i // 0 < w i}
  let N := {i // ¬0 < w i}
  have hn : Fintype.card N = Fintype.card {i // w i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivProp (by
      funext i
      apply propext
      exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (hw i),fun h => not_lt_of_ge h.le⟩))
  let e : P ≃ N := Fintype.equivOfCardEq (hc.trans hn.symm)
  let σ : P ⊕ P ≃ ι := (Equiv.sumCongr (Equiv.refl P) e).trans (Equiv.sumCompl (fun i => 0 < w i))
  let τ : (Fin 4 × P) ⊕ (Fin 4 × P) ≃ Fin 4 × ι :=
    (Equiv.prodSumDistrib (Fin 4) P P).symm.trans (Equiv.prodCongr (Equiv.refl (Fin 4)) σ)
  let a := indexedForm (fun i => rationalFourScalarForm (if 0 < w i then 1 else -1))
  have hG : a.reindex τ.symm = pairedSignForm (Fin 4 × P) := by
    rw [show a = diagonalHermitianForm (fun x : Fin 4 × ι => if 0 < w x.2 then 1 else -1) (by simp) from
      indexedFourScalarForm_eq_diagonal _]
    have hweights (i : (Fin 4 × P) ⊕ (Fin 4 × P)) :
        (if 0 < w (τ i).2 then (1 : ℚ) else -1) = Sum.elim (fun _ => 1) (fun _ => -1) i := by
      rcases i with ⟨j,i⟩|⟨j,i⟩
      · change (if 0 < w i.1 then (1 : ℚ) else -1) = 1
        simp [i.2]
      · change (if 0 < w (e i).1 then (1 : ℚ) else -1) = -1
        simp [(e i).2]
    apply HermitianFormData.ext' <;> ext i j <;>
      simp [HermitianFormData.reindex,pairedSignForm,diagonalHermitianForm,diagonal_apply,hweights]
    split_ifs <;> simp_all
  have hPa : a.projection = 1 := indexedForm_projection_one (fun i =>
    rationalFourScalarForm_projection _ (by split_ifs <;> norm_num))
  have f := a.reindexIsometry τ.symm
  rw [hG] at f
  exact isometry_pullback_halfIsotropic hPa pairedSignForm_projection f pairedSignForm_halfIsotropic

theorem rationalFourCopies_halfIsotropic (a : HermitianFormData ℚ ι) (hp : a.projection = 1)
    (hs : complexFormSignature (a.map rationalComplexStarHom) = 0) :
    HasHalfRankIsotropicSubspace (indexedForm (fun _ : Fin 4 => a)) := by
  obtain ⟨w,hw,⟨f⟩⟩ := rationalForm_diagonal a hp
  let d := diagonalHermitianForm w (by simp)
  have hSig := complexFormSignature_isometry (f.map rationalComplexStarHom)
  rw [hs,rationalDiagonal_map_complex,complexFormSignature_diagonal] at hSig
  have hPos : Fintype.card {i // 0 < (w i : ℝ)} = Fintype.card {i // 0 < w i} :=
    Fintype.card_congr (Equiv.subtypeEquivProp (by funext i; exact propext (by exact_mod_cast Iff.rfl)))
  have hNeg : Fintype.card {i // (w i : ℝ) < 0} = Fintype.card {i // w i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivProp (by funext i; exact propext (by exact_mod_cast Iff.rfl)))
  rw [hPos,hNeg] at hSig
  have hCard : Fintype.card {i // 0 < w i} = Fintype.card {i // w i < 0} := by omega
  let a4 := indexedForm (fun _ : Fin 4 => a)
  let d4 := indexedForm (fun _ : Fin 4 => d)
  let e4 := indexedForm (fun i => rationalFourScalarForm (w i))
  let s4 := indexedForm (fun i => rationalFourScalarForm (if 0 < w i then 1 else -1))
  have hd : d.projection = 1 := by simp [d,diagonalHermitianForm,hw]
  have hpa : a4.projection = 1 := indexedForm_projection_one (fun _ => hp)
  have hpd : d4.projection = 1 := indexedForm_projection_one (fun _ => hd)
  have hpe : e4.projection = 1 := indexedForm_projection_one (fun i => rationalFourScalarForm_projection _ (hw i))
  have hps : s4.projection = 1 := indexedForm_projection_one (fun i => rationalFourScalarForm_projection _ (by split_ifs <;> norm_num))
  have hswap : d4.reindex (Equiv.prodComm _ _) = e4 := by
    have hd4 : d4 = diagonalHermitianForm (fun x : Fin (Fintype.card ι) × Fin 4 => w x.1) (by simp) := by
      apply HermitianFormData.ext' <;> simp [d4,d,indexedForm,diagonalHermitianForm]
    rw [hd4,show e4 = diagonalHermitianForm (fun x : Fin 4 × Fin (Fintype.card ι) => w x.2) (by simp) from
      indexedFourScalarForm_eq_diagonal w]
    rw [diagonalHermitianForm_reindex]
    rfl
  have hde := d4.reindexIsometry (Equiv.prodComm _ _)
  rw [hswap] at hde
  let h := fun i => Classical.choice (rationalFourSignIsometry (w i) (hw i))
  have hS := balancedSignIndexed_halfIsotropic w hw hCard
  have hE := isometry_pullback_halfIsotropic hpe hps (indexedFormIsometry h) hS
  have hD := isometry_pullback_halfIsotropic hpd hpe hde hE
  exact isometry_pullback_halfIsotropic hpa hpd (indexedFormIsometry (fun _ : Fin 4 => f)) hD

end RationalBalance

section IntegralCoefficient

open scoped TensorProduct nonZeroDivisors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integralForm_four_torsion (a : HermitianFormData ℤ ι)
    (h : complexWittSignature (Witt.map integralComplexStarHom (Witt.ofData a)) = 0) :
    4 • Witt.ofData a = 0 := by
  obtain ⟨n,b,hb,⟨f⟩⟩ := form_isometry_free_range a
  rw [Witt.ofData_isometry _ _ f] at h ⊢
  have hbQ : (b.map integralRationalStarHom).projection = 1 := by
    change b.projection.map integralRationalStarHom = 1
    rw [hb]
    ext i j
    simp [Matrix.one_apply,integralRationalStarHom]
    split_ifs <;> rfl
  have hs : complexFormSignature ((b.map integralRationalStarHom).map rationalComplexStarHom) = 0 := by
    rw [←complexWittSignature_ofData,←Witt.map_ofData,←Witt.map_ofData]
    change complexWittSignature (((Witt.map rationalComplexStarHom).comp (Witt.map integralRationalStarHom)) (Witt.ofData b)) = 0
    rw [←Witt.map_comp]
    exact h
  obtain ⟨W,hW,hiso⟩ := rationalFourCopies_halfIsotropic (b.map integralRationalStarHom) hbQ hs
  let b4 := indexedForm (fun _ : Fin 4 => b)
  have hp : b4.projection = 1 := indexedForm_projection_one (fun _ => hb)
  have hW' : HasHalfRankIsotropicSubspace (b4.map integralRationalStarHom) := by
    rw [indexedForm_map]
    exact ⟨W,hW,hiso⟩
  obtain ⟨V,hV,hV'⟩ := hW'
  have hz := integralForm_isotropic_halfRank b4 hp V hV hV'
  exact (fourCopies_class b).symm.trans hz

theorem integralForm_negative_class (a : HermitianFormData ℤ ι) : Witt.ofData a.negative = - Witt.ofData a := by
  obtain ⟨n,b,hb,⟨f⟩⟩ := form_isometry_free_range a
  let g : a.negative.Isometry b.negative :=
    { forward := f.forward
      backward := f.backward
      forward_corner := f.forward_corner
      backward_corner := f.backward_corner
      backward_forward := f.backward_forward
      forward_backward := f.forward_backward
      preserves_gram := by
        change f.forwardᴴ * (-b.gram) * f.forward = -a.gram
        rw [Matrix.mul_neg,Matrix.neg_mul,f.preserves_gram] }
  rw [Witt.ofData_isometry _ _ g,Witt.ofData_isometry _ _ f]
  have hb' : (b.orthogonalSum b.negative).projection = 1 := by
    simp [HermitianFormData.orthogonalSum,HermitianFormData.negative,hb,fromBlocks_one]
  let u : (Fin n → ℚ) →ₗ[ℚ] ((Fin n ⊕ Fin n) → ℚ) :=
    { toFun := fun v => Sum.elim v v
      map_add' := by intro x y; ext i; cases i <;> rfl
      map_smul' := by intro r x; ext i; cases i <;> rfl }
  have hu : Function.Injective u := by
    intro x y h
    funext i
    exact congrFun h (Sum.inl i)
  have hW : 2 * Module.finrank ℚ (LinearMap.range u) = Fintype.card (Fin n ⊕ Fin n) := by
    rw [←(LinearEquiv.ofInjective u hu).finrank_eq,Module.finrank_fintype_fun_eq_card,Fintype.card_sum]
    omega
  have hz := integralForm_isotropic_halfRank (b.orthogonalSum b.negative) hb' (LinearMap.range u) hW
  have hiso : ∀ x ∈ LinearMap.range u, ∀ y ∈ LinearMap.range u,
      x ⬝ᵥ ((b.orthogonalSum b.negative).map integralRationalStarHom).gram *ᵥ y = 0 := by
    intro x hx y hy
    obtain ⟨x',rfl⟩ := hx
    obtain ⟨y',rfl⟩ := hy
    let A := (b.map integralRationalStarHom).gram
    have hA : ((b.orthogonalSum b.negative).map integralRationalStarHom).gram = fromBlocks A 0 0 (-A) := by
      rw [HermitianFormData.map_orthogonalSum]
      ext (i|i) (j|j) <;> simp [HermitianFormData.orthogonalSum,HermitianFormData.map,HermitianFormData.negative,A]
    rw [hA]
    simp [dotProduct,Matrix.fromBlocks_mulVec,u,Fintype.sum_sum_type,Matrix.neg_mulVec]
  have hzero := hz hiso
  rw [Witt.ofData_sum] at hzero
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hzero)

theorem integralWitt_exists_form (x : Witt ℤ) : ∃ a : HermitianForm ℤ, Witt.of a = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (HermitianForm.relations ℤ) x
  let q := QuotientAddGroup.mk' (HermitianForm.relations ℤ)
  change ∃ a : HermitianForm ℤ, Witt.of a = q z
  induction z using FreeAbelianGroup.induction_on with
  | zero => exact ⟨(HermitianFormData.zeroForm (R := ℤ) (Fin 0)).toFin, by rw [map_zero]; exact Witt.ofData_zeroForm⟩
  | of a => exact ⟨a,rfl⟩
  | neg a ha =>
    obtain ⟨b,hb⟩ := ha
    refine ⟨b.data.negative.toFin,?_⟩
    change Witt.ofData b.data.negative = q (-FreeAbelianGroup.of a)
    rw [integralForm_negative_class,Witt.ofData_fin,hb,map_neg]
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨(a.data.orthogonalSum b.data).toFin,?_⟩
    change Witt.ofData (a.data.orthogonalSum b.data) = q (x+y)
    rw [Witt.ofData_sum,Witt.ofData_fin,Witt.ofData_fin,ha,hb,map_add]

theorem integralWitt_four_torsion (x : Witt ℤ) (h : complexWittSignature (Witt.map integralComplexStarHom x) = 0) :
    4 • x = 0 := by
  obtain ⟨a,ha⟩ := integralWitt_exists_form x
  rw [←ha,←Witt.ofData_fin] at h ⊢
  exact integralForm_four_torsion a.data h

theorem integralRationalWitt_to_complex_injective :
    Function.Injective (RationalWitt.map integralComplexStarHom) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let f : Witt ℤ →ₗ[ℤ] RationalWitt ℤ := TensorProduct.mk ℤ ℚ (Witt ℤ) 1
  let : IsLocalizedModule ℤ⁰ f := IsLocalization.tensorProduct_isLocalizedModule ℤ⁰ ℚ
  obtain ⟨⟨y,m⟩,h⟩ := IsLocalizedModule.surj (S := ℤ⁰) (f := f) x
  have h' : m.val • x = (1 : ℚ) ⊗ₜ[ℤ] y := h
  have hm : (m.val : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp m.2)
  have hy : (1 : ℚ) ⊗ₜ[ℤ] Witt.map integralComplexStarHom y = 0 := by
    rw [←RationalWitt.map_tmul,←h',map_smul,hx,smul_zero]
  have hz := congrArg rationalComplexWittEquivRat hy
  have hsig : complexWittSignature (Witt.map integralComplexStarHom y) = 0 := by
    change (complexWittSignature (Witt.map integralComplexStarHom y) : ℤ) • (1 : ℚ) = 0 at hz
    rw [←Int.cast_smul_eq_zsmul ℚ,smul_eq_mul,mul_one] at hz
    exact_mod_cast hz
  have ht : (4 : ℤ) • y = 0 := integralWitt_four_torsion y hsig
  have hty : (4 : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] y) = 0 := by
    rw [←TensorProduct.tmul_smul,ht,TensorProduct.tmul_zero]
  have hy0 : (1 : ℚ) ⊗ₜ[ℤ] y = 0 := by
    rw [←Int.cast_smul_eq_zsmul ℚ] at hty
    exact (smul_eq_zero.mp hty).resolve_left (by norm_num)
  have hx0 : m.val • x = 0 := h'.trans hy0
  rw [←Int.cast_smul_eq_zsmul ℚ] at hx0
  exact (smul_eq_zero.mp hx0).resolve_left hm

theorem integralUnit_map_complex :
    Witt.map integralComplexStarHom (Witt.ofData (identityForm (R := ℤ) (Fin 1))) = complexWittUnit := by
  rw [Witt.map_ofData,complexWittUnit]
  congr 1
  apply HermitianFormData.ext' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [HermitianFormData.map,identityForm,HermitianFormData.projectionForm,complexDiagonalForm,diagonalHermitianForm,
      integralComplexStarHom,rationalComplexStarHom,integralRationalStarHom]
  all_goals change (((1 : ℤ) : ℚ) : ℂ) = 1; norm_num

theorem integralWitt_to_complex_surjective : Function.Surjective (Witt.map integralComplexStarHom) := by
  intro y
  refine ⟨complexWittSignature y • Witt.ofData (identityForm (R := ℤ) (Fin 1)),?_⟩
  apply complexWittEquivInt.injective
  change complexWittSignature ((Witt.map integralComplexStarHom)
      (complexWittSignature y • Witt.ofData (identityForm (R := ℤ) (Fin 1)))) = complexWittSignature y
  rw [map_zsmul,integralUnit_map_complex,map_zsmul,complexWittSignature_unit]
  simp

theorem integralRationalWitt_to_complex_surjective : Function.Surjective (RationalWitt.map integralComplexStarHom) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul q y =>
    obtain ⟨z,rfl⟩ := integralWitt_to_complex_surjective y
    exact ⟨q ⊗ₜ[ℤ] z,RationalWitt.map_tmul _ _ _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add _ _ _⟩

def integralRationalWittEquivComplex : RationalWitt ℤ ≃ₗ[ℤ] RationalWitt ℂ :=
  LinearEquiv.ofBijective (RationalWitt.map integralComplexStarHom)
    ⟨integralRationalWitt_to_complex_injective,integralRationalWitt_to_complex_surjective⟩

def rationalIntegralWittEquivRat : RationalWitt ℤ ≃ₗ[ℤ] ℚ :=
  integralRationalWittEquivComplex.trans rationalComplexWittEquivRat

end IntegralCoefficient

end Novikov
