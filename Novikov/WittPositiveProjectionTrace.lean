module

public import Novikov.WittMorita
public import Novikov.CoefficientSignature

@[expose] public section

noncomputable section

open scoped Classical BigOperators Matrix
open Matrix

namespace Novikov

namespace HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] {ι : Type*} [Fintype ι]

def positiveProjection (p : Matrix ι ι R) (hp : p*p=p) (hs : pᴴ=p) :
    HermitianFormData R ι where
  projection := p
  gram := p
  inverse := p
  projection_sq := hp
  gram_corner := by rw [hs,hp,hp]
  gram_selfAdjoint := hs
  inverse_corner := by rw [hs,hp,hp]
  inverse_gram := hp
  gram_inverse := hp.trans hs.symm

variable {S : Type*} [Ring S] [StarRing S]

theorem map_positiveProjection (f : R →⋆ₙ+* S) (p : Matrix ι ι R)
    (hp : p*p=p) (hs : pᴴ=p) :
    (positiveProjection p hp hs).map f =
      positiveProjection (p.map f) (by rw [← Matrix.map_mul,hp])
        (by rw [← map_conjTranspose,hs]) :=
  HermitianFormData.ext' rfl rfl rfl

def singletonPositiveProjection (p : R) (hp : p*p=p) (hs : star p=p) :
    HermitianFormData R (Fin 1) :=
  positiveProjection (Matrix.of (fun _ _ => p) : Matrix (Fin 1) (Fin 1) R)
    (by
      ext i j
      rw [Matrix.mul_apply,Fin.sum_univ_one]
      exact hp)
    (by ext i j; exact hs)

theorem map_singletonPositiveProjection (f : R →⋆ₙ+* S) (p : R)
    (hp : p*p=p) (hs : star p=p) :
    (singletonPositiveProjection p hp hs).map f =
      singletonPositiveProjection (f p) (by rw [← map_mul,hp])
        (by rw [← map_star,hs]) :=
  HermitianFormData.ext' rfl rfl rfl

end HermitianFormData

open HermitianFormData

section Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem projection_eigenvalue_zero_or_one (p : Matrix ι ι ℂ)
    (hp : p*p=p) (hs : p.IsHermitian) (i : ι) :
    hs.eigenvalues i=0 ∨ hs.eigenvalues i=1 := by
  let e := Unitary.conjStarAlgAut ℂ _ (star hs.eigenvectorUnitary)
  have hd : e p = diagonal (fun i => (hs.eigenvalues i : ℂ)) :=
    hs.conjStarAlgAut_star_eigenvectorUnitary
  have hmul : e p*e p=e p := by rw [← map_mul,hp]
  rw [hd,diagonal_mul_diagonal] at hmul
  have h := congrArg (fun A : Matrix ι ι ℂ => A i i) hmul
  simp only [diagonal_apply_eq] at h
  have hr : hs.eigenvalues i*hs.eigenvalues i=hs.eigenvalues i := by exact_mod_cast h
  exact (mul_eq_zero.mp (show hs.eigenvalues i*(hs.eigenvalues i-1)=0 by rw [mul_sub,hr,mul_one,sub_self])).imp
    id sub_eq_zero.mp

theorem complexWittSignature_positiveProjection_trace (p : Matrix ι ι ℂ)
    (hp : p*p=p) (hs : pᴴ=p) :
    (complexWittSignature (Witt.ofData (positiveProjection p hp hs)) : ℂ) = Matrix.trace p := by
  let a := positiveProjection p hp hs
  let h : p.IsHermitian := hs
  let w := h.eigenvalues
  have hw (i : ι) : w i=0 ∨ w i=1 := projection_eigenvalue_zero_or_one p hp h i
  have hneg : IsEmpty {i // w i<0} := ⟨fun i => by
    have hi := i.property
    rcases hw i.val with h0|h1
    · rw [h0] at hi
      linarith
    · rw [h1] at hi
      linarith⟩
  have hn : Fintype.card {i // w i<0}=0 := Fintype.card_of_isEmpty
  have he := complexFormSignature_isometry (complexFormDiagonalIsometry a)
  change complexFormSignature a = complexFormSignature (complexDiagonalForm w) at he
  rw [complexWittSignature_ofData,he,complexFormSignature_diagonal,
    hn,Int.natCast_zero,sub_zero,h.trace_eq_sum_eigenvalues]
  have hw' (i : ι) : (w i : ℂ) = if 0<w i then 1 else 0 := by
    rcases hw i with h0|h1
    · simp [h0]
    · simp [h1]
  change (((Fintype.card {i // 0<w i} : ℕ) : ℤ) : ℂ) = ∑ i, (w i : ℂ)
  simp_rw [hw']
  rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,Fintype.card_subtype]
  simp

end Complex

end Novikov
