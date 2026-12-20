module

public import Novikov.SimplicialFreeChains
public import Novikov.VectorChainSplitting

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open scoped Simplicial Classical

namespace Novikov

structure ChainHomologyBasis (T : SSet.{0}) (ι : Type) [Fintype ι] where
  degree : ι → ℕ
  cycle : ∀ (_ : ι) (n : ℕ), freeSimplicialChain T n
  coord : ∀ (_ : ι) (n : ℕ), freeSimplicialChain T n →ₗ[ℚ] ℚ
  cycle_degree : ∀ i n, n≠degree i → cycle i n=0
  coord_degree : ∀ i n, n≠degree i → coord i n=0
  cycle_closed : ∀ i n, freeSimplicialBoundary T n (cycle i (n+1))=0
  coord_boundary : ∀ i n x, coord i n (freeSimplicialBoundary T n x)=0
  coord_cycle : ∀ i j, degree j=degree i → coord i (degree i) (cycle j (degree i))=if i=j then 1 else 0
  homotopy : ∀ n, freeSimplicialChain T n →ₗ[ℚ] freeSimplicialChain T (n+1)
  homotopy_zero : ∀ x : freeSimplicialChain T 0,
    freeSimplicialBoundary T 0 (homotopy 0 x) = x-∑ i, coord i 0 x • cycle i 0
  homotopy_succ : ∀ (n : ℕ) (x : freeSimplicialChain T (n+1)),
    freeSimplicialBoundary T (n+1) (homotopy (n+1) x)+homotopy n (freeSimplicialBoundary T n x) =
      x-∑ i, coord i (n+1) x • cycle i (n+1)

def chainHomologyBasisOf (T : SSet.{0}) {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (b : ∀ n, Module.Basis {i : ι // deg i=n} ℚ ((freeSimplicialComplex T).homology n)) :
    ChainHomologyBasis T ι := by
  let C := freeSimplicialComplex T
  let cyc (i : ι) (n : ℕ) : C.X n :=
    if h : deg i=n then chainSplitInclusion C n (b n ⟨i,h⟩) else 0
  let co (i : ι) (n : ℕ) : C.X n →ₗ[ℚ] ℚ :=
    if h : deg i=n then ((b n).coord ⟨i,h⟩).comp (chainSplitProjection C n) else 0
  have hsum (n : ℕ) (x : C.X n) : ∑ i : ι, co i n x • cyc i n =
      chainSplitInclusion C n (chainSplitProjection C n x) := by
    have h0 : ∑ i : ι, co i n x • cyc i n = ∑ i ∈ Finset.univ.filter (fun i => deg i=n), co i n x • cyc i n := by
      refine (Finset.sum_filter_of_ne fun i _ hi => ?_).symm
      by_contra h
      exact hi (by simp only [cyc,dite_eq_right h,smul_zero])
    have he (j : {i : ι // deg i=n}) :
        co j.1 n x • cyc j.1 n = chainSplitInclusion C n ((b n).coord j (chainSplitProjection C n x) • b n j) := by
      simp only [co,cyc,dite_eq_left j.2,map_smul]
      rfl
    rw [h0,Finset.sum_subtype (p := fun i => deg i=n) _ (fun i => by simp)]
    refine (Finset.sum_congr rfl (fun j _ => he j)).trans ?_
    rw [←map_sum]
    exact congrArg _ ((b n).sum_repr _)
  have hbd (n : ℕ) (x : freeSimplicialChain T (n+1)) : C.d (n+1) n x=freeSimplicialBoundary T n x :=
    congrArg (fun g => g.hom x) (freeSimplicialComplex_d T n)
  refine {
    degree := deg
    cycle := cyc
    coord := co
    cycle_degree := fun i n h => dite_eq_right (fun e => h e.symm)
    coord_degree := fun i n h => dite_eq_right (fun e => h e.symm)
    cycle_closed := fun i n => ?_
    coord_boundary := fun i n x => ?_
    coord_cycle := fun i j h => ?_
    homotopy := chainSplitHomotopy C
    homotopy_zero := fun x => ?_
    homotopy_succ := fun n x => ?_ }
  · refine (hbd n _).symm.trans ?_
    by_cases h : deg i=n+1
    · simp only [cyc,dite_eq_left h]
      exact chainSplitInclusion_boundary C n _
    · exact (congrArg (C.d (n+1) n) (dite_eq_right h)).trans (map_zero _)
  · by_cases h : deg i=n
    · simp only [co,dite_eq_left h]
      have h0 : chainSplitProjection C n (freeSimplicialBoundary T n x)=0 :=
        (congrArg (chainSplitProjection C n) (hbd n x).symm).trans (chainSplitProjection_boundary C n x)
      exact (congrArg ((b n).coord ⟨i,h⟩) h0).trans (map_zero _)
    · exact congrArg (fun φ : C.X n →ₗ[ℚ] ℚ => φ (freeSimplicialBoundary T n x)) (dite_eq_right h)
  · have e : co i (deg i) (cyc j (deg i)) = (b (deg i)).coord ⟨i,rfl⟩ (b (deg i) ⟨j,h⟩) := by
      refine (congrArg₂ (fun (φ : C.X (deg i) →ₗ[ℚ] ℚ) y => φ y) (dite_eq_left rfl) (dite_eq_left h)).trans ?_
      exact congrArg ((b (deg i)).coord ⟨i,rfl⟩) (chainSplitProjection_inclusion C (deg i) (b (deg i) ⟨j,h⟩))
    refine e.trans ?_
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
    by_cases hij : i=j
    · subst hij
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right hij,ite_eq_right]
      exact fun e => hij (congrArg Subtype.val e).symm
  · refine (hbd 0 _).symm.trans ((chainSplitHomotopy_contract_zero C x).trans ?_)
    exact congrArg (x - ·) (hsum 0 x).symm
  · refine Eq.trans ?_ ((chainSplitHomotopy_contract_succ C n x).trans (congrArg (x - ·) (hsum (n+1) x).symm))
    exact congrArg₂ (fun u v => u+v) (hbd (n+1) _).symm
      (congrArg (chainSplitHomotopy C n) (hbd n x).symm)

theorem chainHomologyBasisOf_coord (T : SSet.{0}) {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (b : ∀ n, Module.Basis {i : ι // deg i=n} ℚ ((freeSimplicialComplex T).homology n)) (i : ι)
    (z : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex T) (deg i)).g.hom) :
    (chainHomologyBasisOf T deg b).coord i (deg i) z.1 =
      (b (deg i)).coord ⟨i,rfl⟩ (chainClass (freeSimplicialComplex T) (deg i) z) := by
  have e : (chainHomologyBasisOf T deg b).coord i (deg i) =
      ((b (deg i)).coord ⟨i,rfl⟩).comp (chainSplitProjection (freeSimplicialComplex T) (deg i)) :=
    dite_eq_left rfl
  let y : chainCycleSubmodule (freeSimplicialComplex T) (deg i) := ⟨z.1,z.2⟩
  rw [e]
  exact congrArg (fun c : chainCycleSubmodule (freeSimplicialComplex T) (deg i) =>
    (b (deg i)).coord ⟨i,rfl⟩ (chainClass (freeSimplicialComplex T) (deg i) c))
    (chainCycleRetract_apply (freeSimplicialComplex T) (deg i) y)

end Novikov
