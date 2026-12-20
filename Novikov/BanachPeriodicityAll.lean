module

public import Novikov.BanachEven

@[expose] public section

noncomputable section

namespace Novikov.Banach

variable {A B : Type} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [NonUnitalRing B] [StarRing B] [Module ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]

def reducedComplexProjectiveLOddEquiv (A : Type) [NonUnitalRing A] [StarRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] (k : ℤ) :
    ReducedProjectiveRationalL A 1 ≃ₗ[ℤ] ReducedProjectiveRationalL A (1+2*k) :=
  linearPeriodicityIterate (fun n => ↥(ReducedProjectiveRationalL A n)) (reducedComplexProjectiveLPeriodicity A) 1 k

theorem reducedComplexProjectiveLIterate_natural (f : A →⋆ₙₐ[ℂ] B) (n k : ℤ) (x : ReducedProjectiveRationalL A n) :
    reducedProjectiveRationalLMap f (n+2*k)
      (linearPeriodicityIterate (fun j => ↥(ReducedProjectiveRationalL A j)) (reducedComplexProjectiveLPeriodicity A) n k x)=
    linearPeriodicityIterate (fun j => ↥(ReducedProjectiveRationalL B j)) (reducedComplexProjectiveLPeriodicity B) n k
      (reducedProjectiveRationalLMap f n x) := by
  let W (j : ℤ) := ↥(ReducedProjectiveRationalL A j)
  let V (j : ℤ) := ↥(ReducedProjectiveRationalL B j)
  let m (j : ℤ) : W j →ₗ[ℤ] V j := reducedProjectiveRationalLMap f j
  have hn (j : ℤ) (z : W j) : m (j+2) (reducedComplexProjectiveLPeriodicity A j z)=
      reducedComplexProjectiveLPeriodicity B j (m j z) :=
    DFunLike.congr_fun (reducedComplexProjectiveLPeriodicity_natural A f j) z
  exact linearPeriodicityIterate_natural m _ _ hn n k x

theorem reducedComplexProjectiveLOddEquiv_natural (f : A →⋆ₙₐ[ℂ] B) (k : ℤ) (x : ReducedProjectiveRationalL A 1) :
    reducedProjectiveRationalLMap f (1+2*k) (reducedComplexProjectiveLOddEquiv A k x)=
      reducedComplexProjectiveLOddEquiv B k (reducedProjectiveRationalLMap f 1 x) :=
  reducedComplexProjectiveLIterate_natural f 1 k x

end Novikov.Banach
