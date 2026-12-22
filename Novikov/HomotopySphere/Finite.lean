module

public import Novikov.HomotopySphere.EvenSurgery.Theorem
public import Novikov.HomotopySphere.OddSurgery.Theorem
public import Novikov.HomotopySphere.Framed.Algebra
public import Novikov.HomotopySphere.Framed.Obstruction
public import Novikov.HomotopySphere.Framed.Cobordant.Main
public import Novikov.HomotopySphere.Framed.Parallelizable.StableStem
public import Novikov.HomotopySphere.Framed.Parallelizable.Lemma33
public import Novikov.HomotopySphere.Framed.Parallelizable.Lemma42
public import Novikov.HomotopySphere.Framed.SumLemma.Main

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

variable {n : ℕ}

def boundingParallelizable (n : ℕ) (hn : 5 ≤ n) :
    letI := thetaAddCommGroup.{u} n hn
    AddSubgroup (Theta.{u} n) :=
  letI := thetaAddCommGroup.{u} n hn
  AddSubgroup.closure {c | ∃ M, Theta.mk M = c ∧ BoundsParallelizable M}

theorem finite_quotient_boundingParallelizable (n : ℕ) (hn : 5 ≤ n) :
    letI := thetaAddCommGroup.{u} n hn
    Finite (Theta.{u} n ⧸ boundingParallelizable.{u} n hn) := by
  let := thetaAddCommGroup.{u} n hn
  have := finite_stableStem n (by omega)
  have : Nontrivial (Fin (n + (n + 2))) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hmk : ∀ c : Theta.{u} n, Theta.mk c.out = c := fun c => Quotient.out_eq c
  have hout : ∀ M : OrientedHomotopySphere.{u} n,
      pontryaginThomSet (Theta.mk M).out = pontryaginThomSet M := fun M =>
    pontryaginThomSet_eq_of_hCobordant _ _ (Quotient.mk_out (s := hCobordismSetoid n) M)
  obtain ⟨H, _, hH⟩ := exists_finiteIndex_isSParallelizable.{u} n hn
  refine finite_quotient_of_classSets (P := Additive (StableStem n)) H
    (boundingParallelizable.{u} n hn)
    (fun c => Additive.toMul ⁻¹' pontryaginThomSet c.out) (fun c hc => ?_)
    (fun a b x y hx hy => ?_) fun c h => ?_
  · obtain ⟨F⟩ := nonempty_framedEmbedding (by omega) c.out (hH c hc) (k := n + 2) (by omega)
    exact ⟨Additive.ofMul (Quotient.mk _ (pontryaginThomLoop F)), F, rfl⟩
  · obtain ⟨M, hM⟩ := exists_connectedSum hn a.out b.out
    have h := (exists_addCommGroup_theta.{u} n hn).choose_spec _ _ _ hM
    have e : Theta.mk M = a + b := by
      refine h.trans ?_
      rw [hmk, hmk]
    change x.toMul * y.toMul ∈ pontryaginThomSet (a + b).out
    rw [← e, hout]
    exact mul_mem_pontryaginThomSet (by omega) hM hx hy
  · exact AddSubgroup.subset_closure
      ⟨c.out, hmk c, (one_mem_pontryaginThomSet_iff (by omega) _).1 h⟩

theorem boundingParallelizable_eq_bot (n k : ℕ) (hn : 5 ≤ n) (h : n = 2 * k) :
    letI := thetaAddCommGroup.{u} n hn
    boundingParallelizable.{u} n hn = ⊥ := by
  subst h
  let := thetaAddCommGroup.{u} (2 * k) hn
  refine AddSubgroup.closure_eq_bot_iff.2 ?_
  rintro c ⟨M, rfl, hM⟩
  exact OddSurgery.theta_mk_eq_zero_of_boundsParallelizable hn hM

theorem finite_isAddCyclic_boundingParallelizable (n m : ℕ) (hn : 5 ≤ n) (hm : 1 < m)
    (h : n + 1 = 4 * m) :
    letI := thetaAddCommGroup.{u} n hn
    Finite (boundingParallelizable.{u} n hn) ∧
      IsAddCyclic (boundingParallelizable.{u} n hn) :=
  EvenSurgery.finite_isAddCyclic_closure (k := 2 * m) (by have := hm; omega) (by omega) hn
    (even_two_mul m)

theorem card_boundingParallelizable (n k : ℕ) (hn : 5 ≤ n) (hk : Odd k) (h : n + 1 = 2 * k) :
    letI := thetaAddCommGroup.{u} n hn
    Nat.card (boundingParallelizable.{u} n hn) = 1 ∨
      Nat.card (boundingParallelizable.{u} n hn) = 2 :=
  EvenSurgery.card_closure (by have := hk.pos; omega) (by omega) hn hk

theorem finite_boundingParallelizable (n : ℕ) (hn : 5 ≤ n) :
    letI := thetaAddCommGroup.{u} n hn
    Finite (boundingParallelizable.{u} n hn) := by
  let := thetaAddCommGroup.{u} n hn
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' n
  · rw [boundingParallelizable_eq_bot n j hn hj]
    infer_instance
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
    · have h := card_boundingParallelizable.{u} n (2 * m + 1) hn (odd_two_mul_add_one m) (by omega)
      exact Nat.finite_of_card_ne_zero (by omega)
    · exact (finite_isAddCyclic_boundingParallelizable.{u} n (m + 1) hn (by omega) (by omega)).1

theorem finite_theta {n : ℕ} (h5 : 5 ≤ n) : Finite (Theta.{u} n) := by
  let := thetaAddCommGroup.{u} n h5
  have := finite_quotient_boundingParallelizable.{u} n h5
  have := finite_boundingParallelizable.{u} n h5
  exact Finite.of_equiv ((Theta.{u} n ⧸ boundingParallelizable.{u} n h5) ×
      boundingParallelizable.{u} n h5)
    AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm

end Novikov.HomotopySphere
