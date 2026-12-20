module

public import Novikov.BottStableIndexComparison

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

universe u

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} {ι μ : Type} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

local instance stableDataMatrixTopology (d : Type*) [Fintype d] [DecidableEq d] : TopologicalSpace (Matrix d d R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix d d R))))))

local instance stableDataMatrixStar (d : Type*) [Fintype d] [DecidableEq d] : ContinuousStar (Matrix d d R) :=
  inferInstanceAs (@ContinuousStar (Matrix d d R) instTopologicalSpaceMatrix inferInstance)

theorem compareStableClutchData_sampledIndex
    (J : Matrix ι ι R) (L : Matrix μ μ R)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hL : Lᴴ=L) (hLL : L*L=1)
    (x : RelativePair (ContinuousMap.const LoopCircle J))
    (z : RelativePair (ContinuousMap.const LoopCircle L))
    (h : StableClutchData J L x z) (extra : List IndexLoopFamily.{u}) :
    ∃ (r N m : ℕ) (F : Finset LoopCircle) (c : ↥F → ℤ →₀ ℂ), 1 ≤ N ∧ 4*N ≤ m ∧
      (∀ s∈extra,s.Good r F c N) ∧
      ∃ (hx : indexAdmissible m J (sampledLaurent F c N J x.u))
        (hz : indexAdmissible m L (sampledLaurent F c N L z.u)),
        sampledMatrixIndex m N F c J hJ hJJ x.u hx=sampledMatrixIndex m N F c L hL hLL z.u hz := by
  obtain ⟨r,s,S,hS,hSJ,y,w,hyu,_,hwu,_,⟨H⟩⟩ := h
  let : DecidableEq (Fin r⊕Fin r) := instDecidableEqSum
  let : DecidableEq (Fin s⊕Fin s) := instDecidableEqSum
  let : DecidableEq (GeneralStableIndex ι μ r s) := instDecidableEqSum
  let K : Matrix (Fin r⊕Fin r) (Fin r⊕Fin r) R := freeHyperbolicPairing
  let M : Matrix (Fin s⊕Fin s) (Fin s⊕Fin s) R := freeHyperbolicPairing
  let Fy : Matrix (Fin r⊕Fin r) (Fin r⊕Fin r) R := hyperbolicFlip
  let Fw : Matrix (Fin s⊕Fin s) (Fin s⊕Fin s) R := hyperbolicFlip
  have hFy : Fy*Fy=1 := by
    refine (hyperbolicFlip_sq (A:=R) (ι:=Fin r)).trans ?_
    ext i j; simp [Matrix.one_apply]
  have hFw : Fw*Fw=1 := by
    refine (hyperbolicFlip_sq (A:=R) (ι:=Fin s)).trans ?_
    ext i j; simp [Matrix.one_apply]
  have hFyStar : Fyᴴ=Fy := by simp [Fy,hyperbolicFlip,Matrix.fromBlocks_conjTranspose]
  have hFwStar : Fwᴴ=Fw := by simp [Fw,hyperbolicFlip,Matrix.fromBlocks_conjTranspose]
  have hFyJ : star Fy*K*Fy=-K := by
    change Fyᴴ*K*Fy=-K
    simp [Fy,K,hyperbolicFlip,freeHyperbolicPairing,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,
      Matrix.fromBlocks_neg]
    ext i j
    simp [Matrix.one_apply]
  have hFwJ : star Fw*M*Fw=-M := by
    change Fwᴴ*M*Fw=-M
    simp [Fw,M,hyperbolicFlip,freeHyperbolicPairing,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,
      Matrix.fromBlocks_neg]
    ext i j
    simp [Matrix.one_apply]
  have hK : Kᴴ=K := freeHyperbolicPairing_star
  have hKK : K*K=1 := by
    simp [K,freeHyperbolicPairing,Matrix.fromBlocks_multiply]
  have hM : Mᴴ=M := freeHyperbolicPairing_star
  have hMM : M*M=1 := by
    simp [M,freeHyperbolicPairing,Matrix.fromBlocks_multiply]
  have hS' : S*S=1 := hS
  have hSJ' : star S*blockPair (blockPair J K) (blockPair L M)*S=blockPair (blockPair J K) (blockPair L M) := hSJ
  exact compareStableClutch_sampledIndex J K L M hJ hJJ hK hKK
    hL hLL hM hMM S hS' hSJ' x y z w
    Fy Fw hFy hFyStar hFyJ hyu hFw hFwStar hFwJ hwu H extra

end Novikov.BottIndex
