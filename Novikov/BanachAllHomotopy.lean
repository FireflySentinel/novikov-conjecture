module

public import Novikov.BanachEven
public import Novikov.ReducedFormationHomotopy

@[expose] public section

noncomputable section

namespace Novikov.Banach

theorem forall_int_even_odd {P : ℤ → Prop} (h₀ : ∀ k : ℤ, P (2*k)) (h₁ : ∀ k : ℤ, P (2*k+1)) (n : ℤ) : P n := by
  by_cases h : n%2=0
  · have hn : n=2*(n/2) := by omega
    exact hn.symm ▸ h₀ (n/2)
  · have hn : n=2*(n/2)+1 := by omega
    exact hn.symm ▸ h₁ (n/2)

variable {A B : Type} {X : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [StarRing B] [CompleteSpace B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B] [ContinuousStar B]
  [TopologicalSpace X] [PreconnectedSpace X]

set_option backward.isDefEq.respectTransparency false in
theorem reducedProjectiveRationalLMap_homotopy (f : X → A →⋆ₙₐ[ℂ] B)
    (hc : ∀ a, Continuous fun t => f t a) (x y : X) (n : ℤ) :
    reducedProjectiveRationalLMap (f x) n=reducedProjectiveRationalLMap (f y) n := by
  let P (j : ℤ) : Prop := reducedProjectiveRationalLMap (f x) j=reducedProjectiveRationalLMap (f y) j
  have h₀ (k : ℤ) : P (2*k) := reducedProjectiveRationalLMap_even_homotopy (A:=A) (B:=B) (X:=X) f hc x y k
  have h₁ (k : ℤ) : P (2*k+1) := reducedProjectiveRationalLMap_odd_eq_of_homotopy (A:=A) (B:=B) (X:=X) f hc x y k
  exact forall_int_even_odd h₀ h₁ n

end Novikov.Banach
