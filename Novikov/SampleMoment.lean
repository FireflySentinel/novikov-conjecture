module

public import Novikov.Moment
public import Novikov.FlatColumn

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Filter Matrix Bost
open scoped Matrix.Norms.Operator Topology BigOperators

variable {G A d : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [Fintype d] [DecidableEq d]

abbrev CoefficientAlgebra (α : IsometricAction ℂ G A) (d : Type*) :=
  Matrix d d (Cut.CutAlgebra α)

def projectionCoefficient (p : CoefficientAlgebra α d) (ℓ : G) : CoefficientAlgebra α d :=
  p * Novikov.Moment.coefficientTerm p ℓ⁻¹

omit [DecidableEq d] in
theorem projectionCoefficient_hasSum (p : CoefficientAlgebra α d) (hp : p*p=p) :
    HasSum (projectionCoefficient p) p := by
  have hinv : HasSum (fun ℓ : G => Novikov.Moment.coefficientTerm p ℓ⁻¹) p :=
    (Equiv.inv G).hasSum_iff.mpr (Novikov.Moment.coefficientExpansion p)
  have h := hinv.mul_left p
  rw [hp] at h
  exact h

omit [DecidableEq d] in
theorem projectionCoefficient_corner (p : CoefficientAlgebra α d) (hp : p*p=p) (ℓ : G) :
    p * projectionCoefficient p ℓ = projectionCoefficient p ℓ := by
  rw [projectionCoefficient, ← mul_assoc, hp]

omit [DecidableEq d] in
theorem truncatedProjectionCoefficient_tendsto (p : CoefficientAlgebra α d) (hp : p*p=p)
    (L : ℕ → Finset G) (hL : ∀ g, ∀ᶠ n in atTop, g ∈ L n) :
    Tendsto (fun n => ∑ ℓ ∈ L n, projectionCoefficient p ℓ) atTop (𝓝 p) := by
  have hLf : Tendsto L atTop atTop := tendsto_atTop.2 fun s => by
    filter_upwards [Filter.eventually_all_finset s |>.mpr (fun g _ => hL g)] with n hn
    exact hn
  exact (projectionCoefficient_hasSum p hp).comp hLf

end Novikov.Sampling

namespace Novikov.Sampling

open Set Filter
open scoped BigOperators

variable {A L X : Type*} [AddCommMonoid A]

def extendColumnCoefficients (e : L ↪ X) (c : L → A) (x : X) : A := by
  classical
  exact if hx : ∃ l, e l=x then c hx.choose else 0

theorem extendColumnCoefficients_at (e : L ↪ X) (c : L → A) (l : L) :
    extendColumnCoefficients e c (e l)=c l := by
  classical
  unfold extendColumnCoefficients
  have h : ∃ k, e k=e l := ⟨l,rfl⟩
  rw [dite_eq_left h]
  exact congrArg c (e.injective h.choose_spec)

theorem extendColumnCoefficients_outside (e : L ↪ X) (c : L → A) {x : X}
    (hx : x ∉ Set.range e) : extendColumnCoefficients e c x=0 := by
  classical
  unfold extendColumnCoefficients
  exact dite_eq_right hx

variable [Fintype L] [Fintype X]

theorem sum_extendColumnCoefficients (e : L ↪ X) (c : L → A) :
    (∑ x, extendColumnCoefficients e c x)=∑ l,c l := by
  classical
  calc
    _ = ∑ x ∈ Finset.univ.map e, extendColumnCoefficients e c x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x hx hn
      apply extendColumnCoefficients_outside
      rintro ⟨l,rfl⟩
      exact hn (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩)
    _ = _ := by rw [Finset.sum_map]; simp [extendColumnCoefficients_at]

end Novikov.Sampling
