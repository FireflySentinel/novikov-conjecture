module

public import Novikov.LFormationUnitaryMap
public import Novikov.WittIsometryContinuity

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator

namespace Novikov

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  {I : Type*} {κ : Type} [Nonempty I] [Fintype κ]
  (S : I → StarSubalgebra ℝ R) (hD : Directed (· ≤ ·) S)
  (hDense : Dense (⋃ i, (S i : Set R))) (hClosed : ∀ i, IsClosed (S i : Set R))

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] in
theorem MatrixHyperbolicUnitary.relativeAdjoint_eq (a : MatrixHyperbolicUnitary R κ) :
    (freeHyperbolicPairing : Matrix (κ⊕κ) (κ⊕κ) R)*a.forwardᴴ*freeHyperbolicPairing=a.backward := by
  let J : Matrix (κ⊕κ) (κ⊕κ) R := freeHyperbolicPairing
  have hJ : J*J=1 := freeHyperbolicPairing_sq
  calc
    _ = (a.backward*a.forward)*J*a.forwardᴴ*J := by rw [a.inv_mul,one_mul]
    _ = a.backward*(a.forward*J*a.forwardᴴ)*J := by noncomm_ring
    _ = _ := by rw [show a.forward*J*a.forwardᴴ=J from a.pairing,mul_assoc,hJ,mul_one]

include hD hDense hClosed in
theorem exists_stage_hyperbolic_unitary_close (a : MatrixHyperbolicUnitary R κ) (ε : ℝ) (hε : 0<ε) :
    ∃ (j : I) (b : MatrixHyperbolicUnitary (S j) κ),
      ‖(b.map (stageInclusion S j) rfl).forward-a.forward‖<ε := by
  let i := Classical.arbitrary I
  let J : Matrix (κ⊕κ) (κ⊕κ) R := freeHyperbolicPairing
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := freeHyperbolicPairing_sq
  have h1m (j k : κ⊕κ) : (1 : Matrix (κ⊕κ) (κ⊕κ) R) j k ∈ S i := by
    rw [Matrix.one_apply]
    split <;> simp
  have hJm (j k : κ⊕κ) : J j k ∈ S i := by
    rcases j with j|j <;> rcases k with k|k <;> simp [J,freeHyperbolicPairing,Matrix.one_apply]
    all_goals split <;> simp
  have hAdj : relativeAdjoint J a.forward=a.backward := a.relativeAdjoint_eq
  obtain ⟨j,u,v,_,huMem,hvMem,_,_,hvu,huv,huJ,hclose⟩ :=
    exists_stage_projection_isometry_close S hD hDense hClosed i 1 1 J a.forward h1m h1m hJm
      (one_mul _) (one_mul _) hJ hJJ (by simp) (by simp) (by simp)
      (by rw [hAdj,a.inv_mul]) (by rw [hAdj,a.mul_inv]) ε hε
  let u₀ : Matrix (κ⊕κ) (κ⊕κ) (S j) := fun r s => ⟨u r s,huMem r s⟩
  let v₀ : Matrix (κ⊕κ) (κ⊕κ) (S j) := fun r s => ⟨v r s,hvMem r s⟩
  let f := stageInclusion S j
  have hf : Function.Injective f := Subtype.val_injective
  have h₁ : v₀*u₀=1 := by
    apply Matrix.map_injective hf
    change (v₀*u₀).map f=(1 : Matrix (κ⊕κ) (κ⊕κ) (S j)).map f
    rw [Matrix.map_mul,formationMatrix_map_one f rfl]
    exact hvu
  have h₂ : u₀*v₀=1 := by
    apply Matrix.map_injective hf
    change (u₀*v₀).map f=(1 : Matrix (κ⊕κ) (κ⊕κ) (S j)).map f
    rw [Matrix.map_mul,formationMatrix_map_one f rfl]
    exact huv
  have h₃ : u₀ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*v₀ := by
    apply Matrix.map_injective hf
    let J₀ : Matrix (κ⊕κ) (κ⊕κ) (S j) := freeHyperbolicPairing
    change (u₀ᴴ*J₀).map f=(J₀*v₀).map f
    rw [Matrix.map_mul,Matrix.map_mul,formationMatrix_map_hyperbolic f rfl,Matrix.conjTranspose_map f (map_star f)]
    exact huJ
  let b : MatrixHyperbolicUnitary (S j) κ := ⟨u₀,v₀,h₁,h₂,matrixHyperbolicUnitary_of_adjoint u₀ v₀ h₂ h₃⟩
  exact ⟨j,b,hclose⟩

end Novikov
