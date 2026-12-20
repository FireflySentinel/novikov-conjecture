module

public import NovikovDefinitions.ParityTests

public import Novikov.OperatorProducts

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Novikov.IntegratedWords

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance instRealOperatorMultiplication : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

variable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)

theorem ofSeries_rawPerm (a b : AdmissibleSeries) (h : RawPerm a.1 b.1) :
    ofSeries R τ α p a = ofSeries R τ α p b :=
  (ofSeries_eq_iff _ _ _ _ _ _).2 (evaluateSeries_rawPerm _ α p h)

theorem ofSeries_zero : ofSeries R τ α p AdmissibleSeries.zero = 0 := by
  apply Subtype.ext
  funext x y h
  simp [ofSeries,AdmissibleSeries.zero,evaluateSeries,zeroRaw]

def seriesRep (x : OperatorAlgebra R τ α p) : AdmissibleSeries :=
  (ofSeries_surjective R τ α p x).choose

theorem ofSeries_rep (x : OperatorAlgebra R τ α p) :
    ofSeries R τ α p (seriesRep R τ α p x) = x :=
  (ofSeries_surjective R τ α p x).choose_spec

instance operatorOne : One (OperatorAlgebra R τ α p) := ⟨ofSeries R τ α p AdmissibleSeries.one⟩

instance operatorMul : Mul (OperatorAlgebra R τ α p) :=
  ⟨fun x y => ofSeries R τ α p ((seriesRep R τ α p x).mul (seriesRep R τ α p y))⟩

instance operatorStar : Star (OperatorAlgebra R τ α p) :=
  ⟨fun x => ofSeries R τ α p (seriesRep R τ α p x).star⟩

theorem ofSeries_one : ofSeries R τ α p AdmissibleSeries.one = 1 := rfl

variable {R τ α p}

theorem ofSeries_mul (hc : TestMulCongruence R τ α p) (a b : AdmissibleSeries) :
    ofSeries R τ α p (a.mul b) = ofSeries R τ α p a * ofSeries R τ α p b := by
  apply (ofSeries_eq_iff _ _ _ _ _ _).2
  apply hc
  · exact (ofSeries_eq_iff _ _ _ _ _ _).1 (ofSeries_rep _ _ _ _ _).symm
  · exact (ofSeries_eq_iff _ _ _ _ _ _).1 (ofSeries_rep _ _ _ _ _).symm

theorem ofSeries_star (hs : TestStarCongruence R τ α p) (a : AdmissibleSeries) :
    ofSeries R τ α p a.star = star (ofSeries R τ α p a) := by
  apply (ofSeries_eq_iff _ _ _ _ _ _).2
  apply hs
  exact (ofSeries_eq_iff _ _ _ _ _ _).1 (ofSeries_rep _ _ _ _ _).symm

@[instance_reducible] def operatorRing (hc : TestMulCongruence R τ α p) : Ring (OperatorAlgebra R τ α p) where
  __ := (inferInstance : AddCommGroup (OperatorAlgebra R τ α p))
  mul := (· * ·)
  one := 1
  mul_assoc x y z := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    obtain ⟨c,rfl⟩ := ofSeries_surjective R τ α p z
    rw [← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_mul hc]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_mul_assoc _ _ _)
  one_mul x := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    rw [← ofSeries_one,← ofSeries_mul hc]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_one_mul _)
  mul_one x := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    rw [← ofSeries_one,← ofSeries_mul hc]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_mul_one _)
  zero_mul x := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    rw [← ofSeries_zero R τ α p,← ofSeries_mul hc]
    apply ofSeries_rawPerm
    intro n
    simp [AdmissibleSeries.zero,AdmissibleSeries.mul,mulRaw,zeroRaw]
  mul_zero x := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    rw [← ofSeries_zero R τ α p,← ofSeries_mul hc]
    apply ofSeries_rawPerm
    intro n
    simp [AdmissibleSeries.zero,AdmissibleSeries.mul,mulRaw,zeroRaw]
  left_distrib x y z := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    obtain ⟨c,rfl⟩ := ofSeries_surjective R τ α p z
    rw [← ofSeries_add,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_add]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_mul_add_right _ _ _)
  right_distrib x y z := by
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    obtain ⟨c,rfl⟩ := ofSeries_surjective R τ α p z
    rw [← ofSeries_add,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_add]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_mul_add_left _ _ _)

@[instance_reducible] def operatorRealAlgebra (hc : TestMulCongruence R τ α p) :
    letI := operatorRing hc
    Algebra ℝ (OperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  apply Algebra.ofModule
  · intro r x y
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    rw [← ofSeries_smul,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_smul]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_smul_mul _ _ _).symm
  · intro r x y
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    rw [← ofSeries_smul,← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_smul]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_mul_smul _ _ _).symm

@[instance_reducible] def operatorStarRing (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) :
    letI := operatorRing hc
    StarRing (OperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  refine { star_involutive := ?_, star_mul := ?_, star_add := ?_ }
  · intro x
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    rw [← ofSeries_star hs,← ofSeries_star hs]
    exact congrArg (ofSeries R τ α p) (Subtype.ext (starRaw_starRaw _))
  · intro x y
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    rw [← ofSeries_mul hc,← ofSeries_star hs,← ofSeries_star hs,← ofSeries_star hs,← ofSeries_mul hc]
    exact ofSeries_rawPerm _ _ _ _ _ _ (rawPerm_star_mul _ _)
  · intro x y
    obtain ⟨a,rfl⟩ := ofSeries_surjective R τ α p x
    obtain ⟨b,rfl⟩ := ofSeries_surjective R τ α p y
    rw [← ofSeries_add,← ofSeries_star hs,← ofSeries_star hs,← ofSeries_star hs,← ofSeries_add]
    apply congrArg (ofSeries R τ α p)
    apply Subtype.ext
    funext n
    exact List.map_append

end Novikov.PathCalculus
