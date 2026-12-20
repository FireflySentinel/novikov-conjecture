module

public import Novikov.TupleSubdivision

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Classical BigOperators

namespace Novikov

universe u

inductive BarycentricTuple {A : Type u} (b : TupleBarycenter A) :
    (n : ℕ) → (Fin (n+1) → A) → (Fin (n+1) → A) → Prop where
  | base (x : Fin 1 → A) : BarycentricTuple b 0 x x
  | step {n : ℕ} (x : Fin (n+2) → A) (i : Fin (n+2)) (y : Fin (n+1) → A) (h : BarycentricTuple b n (x ∘ i.succAbove) y) : BarycentricTuple b (n+1) x (Fin.cons (b (n+1) x) y)

open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
def tuplePrepend {A : Type u} (a : A) (n : ℕ) :
    (tupleSimplicial A) _⦋n⦌ → (tupleSimplicial A) _⦋n+1⦌ := fun x => Fin.cons a x

lemma tupleChainCone_eq_mapDomain {A : Type u} (a : A) (n : ℕ) (c : freeSimplicialChain (tupleSimplicial A) n) :
    tupleChainCone a n c = c.mapDomain (tuplePrepend a n) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,Finsupp.mapDomain_zero]
  | add x y hx hy => rw [map_add,Finsupp.mapDomain_add,hx,hy]
  | single x r => rw [tupleChainCone_single,Finsupp.mapDomain_single]; rfl

lemma tupleChainCone_support {A : Type u} (a : A) (n : ℕ) (c : freeSimplicialChain (tupleSimplicial A) n)
    (x : (tupleSimplicial A) _⦋n+1⦌) (hx : x ∈ (tupleChainCone a n c).support) :
    ∃ y ∈ c.support, Fin.cons a y = x := by
  rw [tupleChainCone_eq_mapDomain] at hx
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact ⟨y,hy,he⟩

theorem tupleSubdivision_support {A : Type u} (b : TupleBarycenter A) (n : ℕ)
    (x : (tupleSimplicial A) _⦋n⦌) (a : ℚ)
    (y : (tupleSimplicial A) _⦋n⦌) (hy : y ∈ (tupleSubdivision b n (Finsupp.single x a)).support) :
    BarycentricTuple b n x y := by
  induction n with
  | zero =>
    simp only [tupleSubdivision_zero,Finsupp.mem_support_iff,Finsupp.single_apply] at hy
    split_ifs at hy with h
    · subst y
      exact BarycentricTuple.base x
    · contradiction
  | succ n ih =>
    rw [tupleSubdivision_succ_single] at hy
    obtain ⟨z,hz,rfl⟩ := tupleChainCone_support _ _ _ _ hy
    rw [freeSimplicialBoundary_single,map_sum] at hz
    simp only [map_smul,Finsupp.mem_support_iff,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul] at hz
    have he : ∃ i : Fin (n+2), (tupleSubdivision b n (Finsupp.single ((tupleSimplicial A).δ i x) a)) z ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hz
    obtain ⟨i,hi⟩ := he
    exact BarycentricTuple.step x i z (ih _ z (Finsupp.mem_support_iff.mpr hi))

end Novikov
