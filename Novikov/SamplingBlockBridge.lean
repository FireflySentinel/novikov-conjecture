module

public import NovikovDefinitions.SamplePairing
public import Novikov.SampleTheorems
public import Novikov.WittMorita

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

def fourSplit (S d : Type*) : S × FourIndex d ≃ FourIndex (S × d) :=
  (Equiv.prodSumDistrib S ((d ⊕ d) ⊕ d) d).trans
    (((Equiv.prodSumDistrib S (d ⊕ d) d).trans
      ((Equiv.prodSumDistrib S d d).sumCongr (Equiv.refl (S × d)))).sumCongr (Equiv.refl (S × d)))

@[simp] theorem fourSplit_symm₁ {S d : Type*} (x : S) (i : d) :
    (fourSplit S d).symm (Sum.inl (Sum.inl (Sum.inl (x,i)))) = (x, Sum.inl (Sum.inl (Sum.inl i))) := rfl

@[simp] theorem fourSplit_symm₂ {S d : Type*} (x : S) (i : d) :
    (fourSplit S d).symm (Sum.inl (Sum.inl (Sum.inr (x,i)))) = (x, Sum.inl (Sum.inl (Sum.inr i))) := rfl

@[simp] theorem fourSplit_symm₃ {S d : Type*} (x : S) (i : d) :
    (fourSplit S d).symm (Sum.inl (Sum.inr (x,i))) = (x, Sum.inl (Sum.inr i)) := rfl

@[simp] theorem fourSplit_symm₄ {S d : Type*} (x : S) (i : d) :
    (fourSplit S d).symm (Sum.inr (x,i)) = (x, Sum.inr i) := rfl

variable {R S d : Type*} [Ring R] [StarRing R] [Fintype S] [DecidableEq S]
  [Fintype d] [DecidableEq d]

def flatFour : Matrix S S (Matrix (FourIndex d) (FourIndex d) R) ≃+*
      Matrix (FourIndex (S × d)) (FourIndex (S × d)) R :=
  (Matrix.compRingEquiv S (FourIndex d) R).trans (Matrix.reindexRingEquiv R (fourSplit S d))

omit [DecidableEq S] [DecidableEq d] in
theorem flatFour_star (a : Matrix S S (Matrix (FourIndex d) (FourIndex d) R)) :
    flatFour (aᴴ) = (flatFour a)ᴴ := rfl

omit [StarRing R] [DecidableEq S] [DecidableEq d] in
theorem continuous_flatFour [TopologicalSpace R] :
    Continuous (flatFour (R := R) (S := S) (d := d)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun a :
    Matrix S S (Matrix (FourIndex d) (FourIndex d) R) =>
      a ((fourSplit S d).symm i).1 ((fourSplit S d).symm j).1
        ((fourSplit S d).symm i).2 ((fourSplit S d).symm j).2)
  fun_prop

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [StarRing R] in
theorem flatFour_pair (deg : X → ZMod 2) (Jp : Matrix d d R) :
    flatFour (Cut.pair deg (fourPairing Jp)) =
      fourPairing (Matrix.compRingEquiv (X × X) d R (Cut.pair deg Jp)) := by
  classical
  ext (((x | x) | x) | x) (((y | y) | y) | y) <;>
    rcases x with ⟨x, i⟩ <;> rcases y with ⟨y, j⟩ <;>
    by_cases hs : x.swap = y <;> by_cases hg : Cut.oddPair deg x <;>
    simp [flatFour, fourPairing, Cut.pair, exchangeForm, Cut.signed, Matrix.compRingEquiv,
      Matrix.reindexRingEquiv, Matrix.reindex, Matrix.submatrix, Matrix.neg_apply, hs, hg]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

variable {R S d : Type*} [NormedRing R] [StarRing R] [Fintype S] [DecidableEq S]
  [Fintype d] [DecidableEq d]

theorem blockClass_flatFour (p J : Matrix S S (Matrix (FourIndex d) (FourIndex d) R))
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (ho : star p*J=J*p) :
    blockClass (ι := S) (d := FourIndex d) (R := R) p J hp hJ hJJ ho =
      Witt.ofData (HermitianFormData.projectionForm (flatFour p) (flatFour J) (by rw [← map_mul,hp])
        (by rw [← flatFour_star]; exact congrArg flatFour hJ) (by rw [← map_mul,hJJ,map_one])
        (by rw [← flatFour_star, ← map_mul, ← map_mul]; exact congrArg flatFour ho)) := by
  unfold blockClass
  change Jᴴ=J at hJ
  change pᴴ*J=J*p at ho
  let f := Matrix.compRingEquiv S (FourIndex d) R
  let a : HermitianFormData R (S × FourIndex d) := HermitianFormData.projectionForm (f p) (f J)
    (by rw [← map_mul,hp]) (congrArg f hJ) (by rw [← map_mul,hJJ,map_one])
    ((map_mul f _ _).symm.trans ((congrArg f ho).trans (map_mul f _ _)))
  have heq : a.reindex (fourSplit S d) =
      HermitianFormData.projectionForm (flatFour p) (flatFour J) (by rw [← map_mul,hp])
        (by rw [← flatFour_star]; exact congrArg flatFour hJ) (by rw [← map_mul,hJJ,map_one])
        (by rw [← flatFour_star, ← map_mul, ← map_mul]; exact congrArg flatFour ho) := by
    apply HermitianFormData.ext'
    · rfl
    · change Matrix.reindexRingEquiv _ (fourSplit S d) (f J * f p) = _
      rw [map_mul]
      rfl
    · change Matrix.reindexRingEquiv _ (fourSplit S d) (f p * f J) = _
      rw [map_mul]
      rfl
  change Witt.ofData a = _
  rw [← heq]
  exact Witt.ofData_isometry _ _ (a.reindexIsometry _)

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

variable {R d S : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  [Fintype d] [DecidableEq d] [Fintype S] [DecidableEq S]

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem flatFour_initialRaw (J : Matrix (S × d) (S × d) R) (hJ : Jᴴ=J) (hJJ : J*J=1) :
    flatFour (initialRaw (R := R) (S := S) (d := d)) = (initialProjectionData J hJ hJJ).projection := by
  classical
  ext (((x | x) | x) | x) (((y | y) | y) | y) <;>
    rcases x with ⟨x,i⟩ <;> rcases y with ⟨y,j⟩ <;>
    simp [flatFour, initialRaw, Matrix.compRingEquiv, Matrix.reindexRingEquiv, Matrix.reindex,
      Matrix.submatrix, initialProjectionData, orthogonalSum, zeroForm, negative, HermitianFormData.projectionForm,
      Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq] <;> split_ifs <;> simp_all [Matrix.one_apply]

omit [Algebra ℝ R] [StarModule ℝ R] in
theorem initialProjection_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1) :
    (initialProjectionData J hJ hJJ).projectionᴴ * fourPairing J =
      fourPairing J * (initialProjectionData J hJ hJJ).projection := by
  simp [initialProjectionData, fourPairing, orthogonalSum, zeroForm, negative, HermitianFormData.projectionForm,
    fromBlocks_conjTranspose, fromBlocks_multiply]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

def sampleSplit (S d : Type*) : FourIndex S × d ≃ FourIndex (S × d) :=
  (Equiv.sumProdDistrib ((S ⊕ S) ⊕ S) S d).trans
    (((Equiv.sumProdDistrib (S ⊕ S) S d).trans
      ((Equiv.sumProdDistrib S S d).sumCongr (Equiv.refl (S × d)))).sumCongr
        (Equiv.refl (S × d)))

variable {R S d : Type*} [Ring R] [StarRing R] [Fintype S] [DecidableEq S]
  [Fintype d] [DecidableEq d]

def flattenSampleFour :
    Matrix (FourIndex S) (FourIndex S) (Matrix d d R) ≃+*
    Matrix (FourIndex (S × d)) (FourIndex (S × d)) R :=
  (Matrix.compRingEquiv (FourIndex S) d R).trans (Matrix.reindexRingEquiv R (sampleSplit S d))

def rearrangeFour :
    Matrix S S (Matrix (FourIndex d) (FourIndex d) R) ≃+*
      Matrix (FourIndex S) (FourIndex S) (Matrix d d R) :=
  flatFour.trans flattenSampleFour.symm

omit [DecidableEq S] [DecidableEq d] in
theorem flattenSampleFour_star (a : Matrix (FourIndex S) (FourIndex S) (Matrix d d R)) :
    flattenSampleFour (aᴴ) = (flattenSampleFour a)ᴴ := rfl

omit [DecidableEq S] [DecidableEq d] in
theorem rearrangeFour_star (a : Matrix S S (Matrix (FourIndex d) (FourIndex d) R)) :
    rearrangeFour (aᴴ) = (rearrangeFour a)ᴴ := by
  apply flattenSampleFour.injective
  have h : ∀ x : Matrix S S (Matrix (FourIndex d) (FourIndex d) R),
      flattenSampleFour (rearrangeFour x) = flatFour x :=
    fun x => by simp [rearrangeFour, RingEquiv.trans_apply]
  rw [h,flattenSampleFour_star,h,flatFour_star]

omit [StarRing R] [DecidableEq S] [DecidableEq d] in
@[simp] theorem flattenSampleFour_rearrangeFour (a : Matrix S S (Matrix (FourIndex d) (FourIndex d) R)) :
    flattenSampleFour (rearrangeFour a) = flatFour a :=
  by simp [rearrangeFour, RingEquiv.trans_apply]

omit [StarRing R] [DecidableEq S] in
theorem flattenSampleFour_pairing (J : Matrix S S (Matrix d d R)) :
    flattenSampleFour (fourPairing J) =
      fourPairing (Matrix.compRingEquiv S d R J) := by
  classical
  ext (((x | x) | x) | x) (((y | y) | y) | y) <;>
    rcases x with ⟨x,i⟩ <;> rcases y with ⟨y,j⟩ <;>
    simp [flattenSampleFour, sampleSplit, fourPairing, exchangeForm, Matrix.compRingEquiv,
      Matrix.reindexRingEquiv, Matrix.reindex, Matrix.submatrix, Matrix.neg_apply]

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [StarRing R] in
theorem rearrangeFour_pairing (deg : X → ZMod 2) (Jp : Matrix d d R) :
    rearrangeFour (Cut.pair deg (fourPairing Jp)) = fourPairing (Cut.pair deg Jp) := by
  apply flattenSampleFour.injective
  rw [flattenSampleFour_rearrangeFour,flattenSampleFour_pairing,flatFour_pair]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix HermitianFormData
open scoped Matrix.Norms.Operator

variable {R S d : Type*} [NormedRing R] [StarRing R] [Fintype S] [DecidableEq S]
  [Fintype d] [DecidableEq d]

theorem blockClass_rearrangeFour (p J : Matrix S S (Matrix (FourIndex d) (FourIndex d) R))
    (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (ho : star p*J=J*p) :
    blockClass (ι := S) (d := FourIndex d) (R := R) p J hp hJ hJJ ho =
      Witt.flatten R d (Witt.ofData
        (HermitianFormData.projectionForm (rearrangeFour p) (rearrangeFour J) (by rw [← map_mul,hp])
          (by rw [← rearrangeFour_star]; exact congrArg rearrangeFour hJ) (by rw [← map_mul,hJJ,map_one])
          (by rw [← rearrangeFour_star,← map_mul,← map_mul]; exact congrArg rearrangeFour ho))) := by
  rw [blockClass_flatFour, Witt.flatten_ofData]
  change Jᴴ=J at hJ
  change pᴴ*J=J*p at ho
  let a := HermitianFormData.projectionForm (rearrangeFour p) (rearrangeFour J)
    (by rw [← map_mul,hp]) (by rw [← rearrangeFour_star]; exact congrArg rearrangeFour hJ)
    (by rw [← map_mul,hJJ,map_one]) (by rw [← rearrangeFour_star,← map_mul,← map_mul]; exact congrArg rearrangeFour ho)
  have h : a.flatten.reindex (sampleSplit S d) =
      HermitianFormData.projectionForm (flatFour p) (flatFour J) (by rw [← map_mul,hp])
        (by rw [← flatFour_star]; exact congrArg flatFour hJ) (by rw [← map_mul,hJJ,map_one])
        (by rw [← flatFour_star,← map_mul,← map_mul]; exact congrArg flatFour ho) := by
    apply HermitianFormData.ext'
    · change flattenSampleFour (rearrangeFour p) = _
      simp [HermitianFormData.projectionForm]
    · change flattenSampleFour (rearrangeFour J * rearrangeFour p) = _
      simp [HermitianFormData.projectionForm]
    · change flattenSampleFour (rearrangeFour p * rearrangeFour J) = _
      simp [HermitianFormData.projectionForm]
  rw [← h, Witt.ofData_reindex]

end Novikov.Sampling
