module

public import Novikov.RationalWittLComparison
public import Novikov.CoefficientSignature
public import Novikov.SemisimpleOddL

@[expose] public section

noncomputable section

namespace Novikov

open scoped TensorProduct

def integerScalarProjectiveLZeroEquiv : RingProjectiveL ℂ 0 ≃+ ℤ :=
  (wittSymmetricLEquiv ℂ).symm.trans complexWittEquivInt

def rationalScalarProjectiveLZeroEquiv : rationalProjectiveRingL ℂ 0 ≃ₗ[ℤ] ℚ :=
  (rationalWittSymmetricLEquiv ℂ).symm.trans rationalComplexWittEquivRat

def rationalScalarProjectiveLEvenEquiv (k : ℤ) : rationalProjectiveRingL ℂ (2*k) ≃ₗ[ℤ] ℚ :=
  let W (n : ℤ) := rationalProjectiveRingL ℂ n
  let e := (linearPeriodicityIterate W (complexRationalRingLPeriodicity ℂ) 0 k).trans
    (linearPeriodicityTransport W (zero_add _))
  e.symm.trans rationalScalarProjectiveLZeroEquiv

theorem rationalScalarProjectiveL_odd_subsingleton (n : ℤ) (h : Odd n) : Subsingleton (rationalProjectiveRingL ℂ n) := by
  let : Subsingleton (RingProjectiveL ℂ n) := semisimpleProjectiveL_odd_subsingleton n h
  exact inferInstanceAs (Subsingleton (ℚ ⊗[ℤ] RingProjectiveL ℂ n))

theorem finiteGroupRationalProjectiveL_odd_subsingleton (G : Type*) [Group G] [Finite G] (n : ℤ) (h : Odd n) :
    Subsingleton (rationalProjectiveRingL (MonoidAlgebra ℂ G) n) := by
  let : Subsingleton (RingProjectiveL (MonoidAlgebra ℂ G) n) := finiteGroupProjectiveL_odd_subsingleton G n h
  exact inferInstanceAs (Subsingleton (ℚ ⊗[ℤ] RingProjectiveL (MonoidAlgebra ℂ G) n))

end Novikov
