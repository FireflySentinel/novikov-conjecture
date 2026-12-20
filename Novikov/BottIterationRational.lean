module

public import Novikov.BottCoordinateReduction
public import Novikov.WittEquiv

@[expose] public section

noncomputable section

open scoped Classical TensorProduct Matrix

namespace Novikov.Cut

open BottPeriodicity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R]
  [ContinuousStar R] [NormedStarGroup R]

def mergeLast (n : ℕ) (p : Sphere × Sigma n) : Sigma (n+1) := Fin.snoc p.2 p.1

theorem continuous_mergeLast (n : ℕ) : Continuous (mergeLast n) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa [mergeLast] using (continuous_fst : Continuous (Prod.fst : Sphere × Sigma n → Sphere))
  · simpa [mergeLast,Function.comp_def] using (continuous_apply k).comp (continuous_snd : Continuous (Prod.snd : Sphere × Sigma n → Sigma n))

@[simp] theorem splitLast_mergeLast (n : ℕ) (p : Sphere × Sigma n) : splitLast n (mergeLast n p)=p := by
  apply Prod.ext
  · simp [splitLast,mergeLast]
  · funext j
    simp [splitLast,mergeLast]

@[simp] theorem mergeLast_splitLast (n : ℕ) (p : Sigma (n+1)) : mergeLast n (splitLast n p)=p := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [mergeLast,splitLast]

def joinStarEquiv (n : ℕ) : C(Sphere,C(Sigma n,R)) ≃⋆+* C(Sigma (n+1),R) where
  toFun := joinStar n
  invFun f := (f.comp ⟨mergeLast n,continuous_mergeLast n⟩).curry
  left_inv f := by
    apply ContinuousMap.ext
    intro x
    apply ContinuousMap.ext
    intro y
    change f (splitLast n (mergeLast n (x,y))).1 (splitLast n (mergeLast n (x,y))).2=f x y
    rw [splitLast_mergeLast]
  right_inv f := by
    apply ContinuousMap.ext
    intro x
    change f (mergeLast n (splitLast n x))=f x
    rw [mergeLast_splitLast]
  map_add' := map_add (joinStar n)
  map_mul' := map_mul (joinStar n)
  map_star' := map_star (joinStar n)

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem rationalWitt_joinStar_injective (n : ℕ) :
    Function.Injective (RationalWitt.map (joinStar (R:=R) n)) := by
  have he : (joinStarEquiv (R:=R) n).toNonUnitalStarRingHom = joinStar n := by
    apply NonUnitalStarRingHom.ext
    intro a
    rfl
  rw [← he]
  exact (rationalWittEquiv (joinStarEquiv (R:=R) n)).injective

def betaIterationRational {δ : ℝ} (hδ : 0<δ) (n : ℕ) : RationalWitt R →ₗ[ℤ] RationalWitt C(Sigma n,R) :=
  TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (betaIteration hδ n).toIntLinearMap

@[simp] theorem betaIterationRational_tmul {δ : ℝ} (hδ : 0<δ) (n : ℕ) (q : ℚ) (x : Witt R) :
    betaIterationRational hδ n (q ⊗ₜ[ℤ] x)=q ⊗ₜ[ℤ] betaIteration hδ n x :=
  TensorProduct.map_tmul _ _ _ _

theorem betaIterationRational_zero {δ : ℝ} (hδ : 0<δ) :
    betaIterationRational (R:=R) hδ 0 = RationalWitt.map (constantStar (Sigma 0) R) := rfl

theorem betaIterationRational_succ {δ : ℝ} (hδ : 0<δ) (n : ℕ) :
    betaIterationRational (R:=R) hδ (n+1) =
      (RationalWitt.map (joinStar n)).comp ((betaRational C(Sigma n,R) hδ).comp (betaIterationRational hδ n)) := by
  apply TensorProduct.ext'
  intro q x
  change betaIterationRational hδ (n+1) (q ⊗ₜ[ℤ] x) =
    RationalWitt.map (joinStar n) (betaRational C(Sigma n,R) hδ
      (betaIterationRational hδ n (q ⊗ₜ[ℤ] x)))
  rw [betaIterationRational_tmul,betaIterationRational_tmul,betaRational_tmul,RationalWitt.map_tmul]
  rfl

theorem betaIterationRational_zero_injective {δ : ℝ} (hδ : 0<δ) :
    Function.Injective (betaIterationRational (R:=R) hδ 0) := by
  rw [betaIterationRational_zero]
  let e := evaluationStar (Sigma 0) R (fun _ => OnePoint.infty)
  have h : e.comp (constantStar (Sigma 0) R)=NonUnitalStarRingHom.id R := by
    apply NonUnitalStarRingHom.ext
    intro r
    rfl
  apply Function.LeftInverse.injective (g := RationalWitt.map e)
  intro a
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,h,RationalWitt.map_id,LinearMap.id_apply]

theorem betaIterationRational_injective_of_steps {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n : ℕ, Function.Injective (betaRational C(Sigma n,R) hδ)) :
    ∀ n : ℕ, Function.Injective (betaIterationRational (R:=R) hδ n) := by
  intro n
  induction n with
  | zero => exact betaIterationRational_zero_injective hδ
  | succ n ih =>
    rw [betaIterationRational_succ]
    exact (rationalWitt_joinStar_injective n).comp ((h n).comp ih)

end Novikov.Cut
