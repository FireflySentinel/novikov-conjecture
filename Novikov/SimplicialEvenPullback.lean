module

public import Novikov.SimplicialEvenRing

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite HomologicalComplex
open scoped Simplicial DirectSum

variable {S T : SSet.{0}}

theorem cochainPullback_cocycle (f : S⟶T) {n : ℕ} (a : simplicialCochains T n) (ha : simplicialCoboundary a=0) :
    simplicialCoboundary (cochainPullback f a)=0 := by
  unfold cochainPullback
  rw [simplicialCochainPullback_coboundary,ha]
  rfl

theorem cochainPullback_cupAt (f : S⟶T) {p q r : ℕ} (h : p+q=r) (a : simplicialCochains T p) (b : simplicialCochains T q) :
    cochainPullback f (simplicialCupAt h a b)=simplicialCupAt h (cochainPullback f a) (cochainPullback f b) := by
  subst r
  exact cochainPullback_cup f a b

def simplicialClassPullback (f : S⟶T) (n : ℕ) (a : simplicialFreeCohomology T n) : simplicialFreeCohomology S n :=
  simplicialFreeCohomologyClass (cochainPullback f (simplicialCohomologyRepresentative a))

theorem simplicialClassPullback_classes (f : S⟶T) {n : ℕ} (a : simplicialCochains T n) (ha : simplicialCoboundary a=0) :
    simplicialClassPullback f n (simplicialFreeCohomologyClass a)=simplicialFreeCohomologyClass (cochainPullback f a) := by
  unfold simplicialClassPullback
  cases n with
  | zero =>
    exact congrArg (fun c => simplicialFreeCohomologyClass (cochainPullback f c)) (simplicialRepresentative_zeroDegree a ha).symm
  | succ n =>
    obtain ⟨c,hc⟩ := simplicialRepresentative_difference a ha
    have h : cochainPullback f a-cochainPullback f (simplicialCohomologyRepresentative (simplicialFreeCohomologyClass a))=
        simplicialCoboundary (cochainPullback f c) := by
      change cochainPullback f (a-simplicialCohomologyRepresentative (simplicialFreeCohomologyClass a))=_
      rw [hc]
      exact (simplicialCochainPullback_coboundary f c).symm
    exact (simplicialClass_eq_of_sub_coboundary _ h).symm

theorem simplicialClassPullback_add (f : S⟶T) (n : ℕ) (a b : simplicialFreeCohomology T n) :
    simplicialClassPullback f n (a+b)=simplicialClassPullback f n a+simplicialClassPullback f n b := by
  unfold simplicialClassPullback
  rw [←simplicialClass_add]
  rfl

theorem simplicialClassPullback_zero (f : S⟶T) (n : ℕ) : simplicialClassPullback f n 0=0 := by
  unfold simplicialClassPullback
  exact simplicialClass_zero S n

theorem simplicialClassPullback_unit (f : S⟶T) : simplicialClassPullback f 0 (simplicialClassUnit T)=simplicialClassUnit S := by
  unfold simplicialClassUnit
  rw [simplicialClassPullback_classes f _ (simplicialUnitCochain_closed T)]
  rfl

theorem simplicialClassPullback_cup (f : S⟶T) {p q r : ℕ} (h : p+q=r) (a : simplicialFreeCohomology T p) (b : simplicialFreeCohomology T q) :
    simplicialClassPullback f r (simplicialClassCupAt h a b)=
      simplicialClassCupAt h (simplicialClassPullback f p a) (simplicialClassPullback f q b) := by
  unfold simplicialClassCupAt
  let φ := simplicialCohomologyRepresentative a
  let ψ := simplicialCohomologyRepresentative b
  have hφ := simplicialCohomologyRepresentative_cocycle a
  have hψ := simplicialCohomologyRepresentative_cocycle b
  rw [simplicialClassPullback_classes f _ (simplicialCupAt_cocycle h φ ψ hφ hψ),cochainPullback_cupAt]
  change simplicialFreeCohomologyClass (simplicialCupAt h (cochainPullback f φ) (cochainPullback f ψ))=
    simplicialClassCupAt h (simplicialFreeCohomologyClass (cochainPullback f φ)) (simplicialFreeCohomologyClass (cochainPullback f ψ))
  exact (simplicialClassCupAt_classes h _ _ (cochainPullback_cocycle f φ hφ) (cochainPullback_cocycle f ψ hψ)).symm

def simplicialEvenPullbackGrade (f : S⟶T) (n : ℕ) : simplicialEvenCohomology T n →+ simplicialEvenCohomologyRing S :=
  (DirectSum.of (simplicialEvenCohomology S) n).comp
    { toFun := simplicialClassPullback f (2*n)
      map_zero' := simplicialClassPullback_zero f (2*n)
      map_add' := simplicialClassPullback_add f (2*n) }

def simplicialEvenPullback (f : S⟶T) : simplicialEvenCohomologyRing T →+* simplicialEvenCohomologyRing S :=
  DirectSum.toSemiring (simplicialEvenPullbackGrade f)
    (by
      change DirectSum.of (simplicialEvenCohomology S) 0 (simplicialClassPullback f 0 (simplicialClassUnit T))=_
      rw [simplicialClassPullback_unit]
      rfl)
    (by
      intro i j a b
      change DirectSum.of (simplicialEvenCohomology S) (i+j)
        (simplicialClassPullback f (2*(i+j)) (simplicialClassCupAt (by omega:2*i+2*j=2*(i+j)) a b))=
        DirectSum.of (simplicialEvenCohomology S) i (simplicialClassPullback f (2*i) a)*
        DirectSum.of (simplicialEvenCohomology S) j (simplicialClassPullback f (2*j) b)
      rw [simplicialClassPullback_cup,DirectSum.of_mul_of]
      rfl)

theorem simplicialEvenPullback_of (f : S⟶T) (n : ℕ) (a : simplicialEvenCohomology T n) :
    simplicialEvenPullback f (DirectSum.of _ n a)=DirectSum.of _ n (simplicialClassPullback f (2*n) a) :=
  DirectSum.toSemiring_of _ _ _ _ _

def simplicialEvenEval (S : SSet.{0}) (n : ℕ) (z : (freeSimplicialComplex S).homology (2*n)) :
    simplicialEvenCohomologyRing S →+ ℚ where
  toFun a := a n z
  map_zero' := rfl
  map_add' a b := by
    change (a+b) n z=a n z+b n z
    rfl

theorem simplicialEvenEval_of (S : SSet.{0}) (n : ℕ) (z : (freeSimplicialComplex S).homology (2*n))
    (a : simplicialEvenCohomology S n) : simplicialEvenEval S n z (DirectSum.of _ n a)=a z := by
  change (DirectSum.of (simplicialEvenCohomology S) n a) n z=a z
  rw [DirectSum.of_eq_same]

end Novikov
