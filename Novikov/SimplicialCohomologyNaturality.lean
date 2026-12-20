module

public import Novikov.ChainClassNaturality
public import Novikov.ChernEvaluation
public import Novikov.SimplicialEvenPullback

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Simplicial

namespace Novikov.PontryaginDef

theorem simplicialClassPullback_apply_homology {S T : SSet.{0}} (f : S ⟶ T) (q : ℕ)
    (a : simplicialFreeCohomology T q) (z : (freeSimplicialComplex S).homology q) :
    simplicialClassPullback f q a z=a (homologyMap (freeSimplicialComplexMap f) q z) := by
  obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex S) q z
  unfold simplicialClassPullback
  rw [chainClass_natural,simplicialFreeCohomologyClass_eval _
    (cochainPullback_cocycle f _ (simplicialCohomologyRepresentative_cocycle a))]
  have he := simplicialFreeCohomologyClass_eval (simplicialCohomologyRepresentative a)
    (simplicialCohomologyRepresentative_cocycle a)
    (shortComplexCycleMap ((shortComplexFunctor' (ModuleCat.{0} ℚ) (ComplexShape.down ℕ)
      (q+1) q (q-1)).map (freeSimplicialComplexMap f)) w)
  rw [simplicialFreeCohomologyClass_representative] at he
  rw [he]
  exact (simplicialFreeEval_pullback f q (simplicialCohomologyRepresentative a) w.val).symm

theorem exists_coboundary_of_equal_simplicialClass {S : SSet.{0}} {q : ℕ}
    (a b : simplicialCochains S (q+1)) (ha : simplicialCoboundary a=0)
    (hb : simplicialCoboundary b=0) (he : simplicialFreeCohomologyClass a=simplicialFreeCohomologyClass b) :
    ∃ c : simplicialCochains S q, a-b=simplicialCoboundary c := by
  obtain ⟨u,hu⟩ := simplicialRepresentative_difference a ha
  obtain ⟨v,hv⟩ := simplicialRepresentative_difference b hb
  refine ⟨u-v,?_⟩
  rw [he] at hu
  have hs (x : S _⦋q+1⦌) :
      simplicialCoboundary (u-v) x=simplicialCoboundary u x-simplicialCoboundary v x := by
    unfold simplicialCoboundary
    simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  funext x
  rw [hs,←hu,←hv]
  simp only [Pi.sub_apply]
  abel

end Novikov.PontryaginDef

namespace Novikov

theorem simplicialClass_sum_cochain {S : SSet.{0}} {n : ℕ} {ι : Type} (s : Finset ι) (c : ι→simplicialCochains S n) :
    simplicialFreeCohomologyClass (∑ i∈s,c i)=∑ i∈s,simplicialFreeCohomologyClass (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [simplicialClass_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,simplicialClass_add,ih]

end Novikov
