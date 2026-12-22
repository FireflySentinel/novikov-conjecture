module

public import Novikov.HomotopySphere.Framed.Additive.Main
public import Novikov.HomotopySphere.Framed.Additive.Negation
public import Novikov.HomotopySphere.Framed.Obstruction.Closure
public import Novikov.HomotopySphere.Framed.Obstruction.Torsion

@[expose] public section

noncomputable section

open Set Function

namespace Novikov.HomotopySphere

universe u

theorem exists_finiteIndex_isSParallelizable (n : ℕ) (hn : 5 ≤ n) :
    letI := thetaAddCommGroup.{u} n hn
    ∃ H : AddSubgroup (Theta.{u} n), H.FiniteIndex ∧
      ∀ c ∈ H, IsSParallelizable c.out.toCompactManifold := by
  let := thetaAddCommGroup.{u} n hn
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have h2 : 2 ≤ n := by omega
  refine ⟨sParallelizableSubgroup.{u} n hn, ?_, fun c hc => hc⟩
  choose α hα using fun M : OrientedHomotopySphere.{u} n => exists_good hn M
  set o : OrientedHomotopySphere.{u} n →
      HomotopyGroup (Fin n) (ObstructionPlane n) (gaussBase n) := fun M =>
    obstructionClass M (α M) with ho
  have add : ∀ M₁ M₂ P : OrientedHomotopySphere.{u} n, Nonempty (ConnectedSum M₁ M₂ P) →
      o P = o M₁ * o M₂ := by
    rintro M₁ M₂ P ⟨S⟩
    obtain ⟨a, ha, e⟩ := exists_good_obstructionClass_eq_mul hn S (hα M₁) (hα M₂)
    exact (Good.obstructionClass_eq hn (hα P) ha).trans e
  have spar : ∀ M, o M = 1 → IsSParallelizable M.toCompactManifold := by
    intro M h
    obtain ⟨e, he⟩ := Good.exists_homotopyEquiv hn (hα M)
    exact isSParallelizable_of_obstructionClass_eq_one h2 e (by rw [he]; exact h)
  have neg : ∀ M : OrientedHomotopySphere.{u} n, o M * o M.neg = 1 := by
    intro M
    obtain ⟨a, ha, e⟩ := exists_good_neg_obstructionClass_eq_inv (hα M)
    have h : o M.neg = (o M)⁻¹ := (Good.obstructionClass_eq hn (hα M.neg) ha).trans e
    rw [h, mul_inv_cancel]
  have tors : ∀ M, IsOfFinOrder (o M) := by
    intro M
    obtain ⟨e, he⟩ := Good.exists_homotopyEquiv hn (hα M)
    have h := isOfFinOrder_obstructionClass h2 M e
    rwa [he] at h
  have fin : (range o).Finite :=
    (finite_isOfFinOrder_obstructionGroup n h2).subset (range_subset_iff.2 tors)
  have key : ∀ M M' : OrientedHomotopySphere.{u} n, o M = o M' →
      Theta.mk M - Theta.mk M' ∈ sParallelizableSubgroup.{u} n hn := by
    intro M M' h
    obtain ⟨P, hP⟩ := exists_connectedSum hn M M'.neg
    have e : Theta.mk M - Theta.mk M' = Theta.mk P := by
      rw [sub_eq_add_neg, theta_neg_mk hn, theta_mk_connectedSum hn hP]
    rw [e, theta_mk_mem_sParallelizableSubgroup]
    refine spar P ?_
    rw [add _ _ _ hP, h]
    exact neg M'
  have : Finite (range o) := fin.to_subtype
  have : Finite (Theta.{u} n ⧸ sParallelizableSubgroup.{u} n hn) := by
    choose rep hrep using fun t : range o => t.2
    refine Finite.of_surjective (fun t => QuotientAddGroup.mk (Theta.mk (rep t))) fun q => ?_
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨⟨o c.out, mem_range_self _⟩, QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    have h := key (rep ⟨o c.out, mem_range_self _⟩) c.out (hrep _)
    rwa [show Theta.mk c.out = c from Quotient.out_eq c] at h
  exact AddSubgroup.finiteIndex_of_finite_quotient

end Novikov.HomotopySphere
