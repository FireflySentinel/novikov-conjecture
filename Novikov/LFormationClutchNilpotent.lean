module

public import Novikov.LFormationProjectiveClutchWitt
public import Novikov.LFormationElementary

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open Banach BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint HermitianFormData

section MatrixPath

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    [StarModule ℝ R] {ι : Type} [Fintype ι] (a : HermitianFormData R ι)
    (N : Matrix ι ι R) (hL : a.projection*N=N) (hR : N*a.projection=N)
    (hN : N*N=0) (hs : Nᴴ*a.gram= -(a.gram*N))

def nilpotentClutchAt (r : ℝ) : a.Isometry a where
  forward := a.projection+r•N
  backward := a.projection-r•N
  forward_corner := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      a.projection_sq,hL,hR]
  backward_corner := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      a.projection_sq,hL,hR]
  backward_forward := by
    simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
      a.projection_sq,hL,hR,hN,smul_zero]
    abel
  forward_backward := by
    simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
      a.projection_sq,hL,hR,hN,smul_zero]
    abel
  preserves_gram := by
    have h₁ : (a.projection+r•N)ᴴ*a.gram=a.gram-r•(a.gram*N) := by
      rw [conjTranspose_add,Matrix.conjTranspose_smul,star_trivial,Matrix.add_mul,Matrix.smul_mul,
        a.projection_star_gram,hs,smul_neg,sub_eq_add_neg]
    have h₂ : a.gram*(a.projection+r•N)=a.gram+r•(a.gram*N) := by
      rw [Matrix.mul_add,a.gram_projection,Matrix.mul_smul]
    have h₃ : (a.gram*N)*(a.projection+r•N)=a.gram*N := by
      rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_assoc a.gram N a.projection,hR,
        Matrix.mul_assoc a.gram N N,hN,Matrix.mul_zero,smul_zero,add_zero]
    rw [h₁,Matrix.sub_mul,h₂,Matrix.smul_mul,h₃,add_sub_cancel_right]

def nilpotentClutchForward : Matrix ι ι C(I,R) :=
  fun i j => ⟨fun t => (a.projection+(t:ℝ)•N) i j,
    continuous_const.add (continuous_subtype_val.smul continuous_const)⟩

def nilpotentClutchBackward : Matrix ι ι C(I,R) :=
  fun i j => ⟨fun t => (a.projection-(t:ℝ)•N) i j,
    continuous_const.sub (continuous_subtype_val.smul continuous_const)⟩

def nilpotentClutchInterval : ((a.map (constantStar I R)).Isometry (a.map (constantStar I R))) where
  forward := nilpotentClutchForward a N
  backward := nilpotentClutchBackward a N
  forward_corner := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (nilpotentClutchAt a N hL hR hN hs t).forward_corner
  backward_corner := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul]
    exact (nilpotentClutchAt a N hL hR hN hs t).backward_corner
  backward_forward := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul]
    exact (nilpotentClutchAt a N hL hR hN hs t).backward_forward
  forward_backward := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul]
    exact (nilpotentClutchAt a N hL hR hN hs t).forward_backward
  preserves_gram := by
    apply intervalMatrix_eval_injective
    intro t
    rw [Matrix.map_mul,Matrix.map_mul,
      HermitianFormData.map_conjTranspose (torusEvaluation t) (nilpotentClutchForward a N)]
    exact (nilpotentClutchAt a N hL hR hN hs t).preserves_gram

include hL hR hN hs in
theorem nilpotentClutch_zero (U : a.Isometry a) (hU : U.forward=a.projection+N) :
    automorphismClutchWitt a U=0 := by
  let G := nilpotentClutchInterval a N hL hR hN hs
  have h₀ : G.forward.map (torusEvaluation (0:I))=(Isometry.refl a).forward := by
    change a.projection+(0:ℝ)•N=a.projection
    rw [zero_smul,add_zero]
  have h₁ : G.forward.map (torusEvaluation (1:I))=U.forward := by
    change a.projection+(1:ℝ)•N=U.forward
    rw [one_smul,hU]
  exact (automorphismClutchWitt_homotopy (actualClutchDatum a (Isometry.refl a)) G h₀ h₁).symm.trans
    (automorphismClutchWitt_identity a)

end MatrixPath

section Projective

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [ContinuousStar R]
    [StarModule ℝ R]

local notation "d" => ringAdjoint R

theorem projectiveNilpotent_clutch_zero
    {P : Karoubi (RingFree R)} (J : projectiveDualObj d P≅P)
    (hJ : pairingTranspose d J.hom=J.hom)
    (n : P⟶P) (hn : n≫n=0)
    (hU : projectiveAdjoint d (nilpotentShearIso n hn).hom≫J.hom≫(nilpotentShearIso n hn).hom=J.hom) :
    projectiveAutomorphismClutch J hJ (nilpotentShearIso n hn) hU=0 := by
  let a := projectivePairingForm J hJ
  let N := projectiveMorphismMatrix n
  let U := projectivePairingFormIso J hJ J hJ (nilpotentShearIso n hn) hU
  have hL : a.projection*N=N := projectiveMorphismMatrix_left n
  have hR : N*a.projection=N := projectiveMorphismMatrix_right n
  have hN : N*N=0 := congrArg projectiveMorphismMatrix hn
  have hF : U.forward=a.projection+N := rfl
  have hG : U.backward=a.projection-N := by
    ext i j
    change a.projection i j + -(N i j)=a.projection i j-N i j
    rw [sub_eq_add_neg]
  have h : U.forwardᴴ*a.gram*U.forward=a.gram := U.preserves_gram
  have h' : U.forwardᴴ*a.gram=a.gram*U.backward := by
    calc
      _ = U.forwardᴴ*(a.gram*a.projection) := by rw [a.gram_projection]
      _ = U.forwardᴴ*a.gram*(U.forward*U.backward) := by rw [U.forward_backward,Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc,h]
  have hs : Nᴴ*a.gram= -(a.gram*N) := by
    rw [hF,hG,conjTranspose_add,Matrix.add_mul,Matrix.mul_sub,a.projection_star_gram,a.gram_projection] at h'
    exact add_left_cancel (h'.trans (sub_eq_add_neg _ _))
  exact nilpotentClutch_zero a N hL hR hN hs U hF

end Projective

end Novikov
