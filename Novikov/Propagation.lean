module

public import NovikovDefinitions.Propagation

public import Novikov.Positions
public import Novikov.BottSupport
public import Novikov.Truncation

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Matrix.Norms.Operator

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  {α : IsometricAction ℂ G A}
  {ι : Type*}

theorem entrySupported_iff {a : CutAlgebra α} {S : Set G} :
    EntrySupported S a ↔ ∀ g, entryActive a g → g ∈ S := by
  constructor
  · rintro ⟨h₁,h₂⟩ g (⟨rfl,h⟩|h)
    · exact h₁ h
    · exact by_contra fun hn => h (h₂ g hn)
  · intro h
    refine ⟨fun ha => h _ (.inl ⟨rfl,ha⟩), fun g hg => ?_⟩
    by_contra ha
    exact hg (h g (.inr ha))

theorem displacements_bdd (z : ι → EFin G) (a : Matrix ι ι (CutAlgebra α)) :
    BddAbove (displacements z a) := by
  refine ⟨2, ?_⟩
  rintro d (rfl|⟨i,k,g,_,rfl⟩)
  · norm_num
  · exact dist1_le_two _ _

theorem propagation_nonneg (z : ι → EFin G) (a : Matrix ι ι (CutAlgebra α)) :
    0 ≤ propagation z a :=
  le_csSup (displacements_bdd z a) (Set.mem_insert _ _)

theorem propagation_le_iff {z : ι → EFin G} {a : Matrix ι ι (CutAlgebra α)} {r : ℝ}
    (hr : 0 ≤ r) : propagation z a ≤ r ↔ Propagates z r a := by
  constructor
  · intro h i k
    rw [entrySupported_iff]
    exact fun g hg => (le_csSup (displacements_bdd z a)
      (show dist1 (z i) (translate g (z k)) ∈ displacements z a from
        .inr ⟨i,k,g,hg,rfl⟩)).trans h
  · intro h
    refine csSup_le (show (displacements z a).Nonempty from ⟨0, Set.mem_insert _ _⟩) ?_
    rintro d (rfl|⟨i,k,g,hg,rfl⟩)
    · exact hr
    · exact entrySupported_iff.mp (h i k) g hg

theorem propagates_propagation (z : ι → EFin G) (a : Matrix ι ι (CutAlgebra α)) :
    Propagates z (propagation z a) a :=
  (propagation_le_iff (propagation_nonneg z a)).mp le_rfl

variable [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [Fintype ι]

omit [Fintype ι] in
theorem propagates_nat_smul {z : ι → EFin G} {a : Matrix ι ι (CutAlgebra α)} {r : ℝ}
    (h : Propagates z r a) (n : ℕ) : Propagates z r (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact matrixSupported_zero _
  | succ n ih => rw [succ_nsmul]; exact propagates_add ih h

omit [Fintype ι] in
theorem propagates_sum {β : Type*} {z : ι → EFin G} {r : ℝ}
    (s : Finset β) {f : β → Matrix ι ι (CutAlgebra α)}
    (h : ∀ b ∈ s, Propagates z r (f b)) : Propagates z r (∑ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact matrixSupported_zero _
  | @insert b s hbs ih =>
    rw [Finset.sum_insert hbs]
    exact propagates_add (h b (Finset.mem_insert_self _ _)) (ih fun c hc =>
      h c (Finset.mem_insert_of_mem hc))

variable [DecidableEq ι]

theorem propagates_pow {z : ι → EFin G} {a : Matrix ι ι (CutAlgebra α)} {r : ℝ}
    (h : Propagates z r a) (n : ℕ) : Propagates z (n * r) (a ^ n) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact propagates_one _
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact propagates_mul ih h

theorem propagates_idemTrunc {z : ι → EFin G} {a : Matrix ι ι (CutAlgebra α)}
    {r : ℝ} (hr : 0 ≤ r) (ha : Propagates z r a) (k : ℕ) :
    Propagates z ((2 * k + 1) * r) (idemTrunc k a) := by
  have hd := propagates_sub (propagates_mono (le_add_of_nonneg_right hr) ha) (propagates_mul ha ha)
  have hf := propagates_sub (propagates_add ha ha) (propagates_mono hr (propagates_one z))
  have hs : Propagates z (k * (r + r))
      (∑ i ∈ Finset.range (k+1), tc i • (a - a * a) ^ i) := by
    apply propagates_sum
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine propagates_mono ?_ (propagates_nat_smul (propagates_pow hd i) (tc i))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  rw [idemTrunc, show (2 * (k:ℝ) + 1) * r = r + k * (r + r) by ring]
  exact propagates_add (propagates_mono (le_add_of_nonneg_right (by positivity)) ha)
    (propagates_mul hf hs)

theorem compRingEquiv_idemTrunc {β : Type*} [Fintype β] [DecidableEq β]
    (a : Matrix ι ι (Matrix β β (CutAlgebra α))) (k : ℕ) :
    Matrix.compRingEquiv ι β _ (idemTrunc k a) =
      idemTrunc k (Matrix.compRingEquiv ι β _ a) := by
  simp only [idemTrunc, map_add, map_mul, map_sub, map_one, map_sum, map_nsmul, map_pow]

theorem propagation_trunc {β : Type*} [Fintype β] [DecidableEq β]
    {z : ι × β → EFin G} {a : Matrix ι ι (Matrix β β (CutAlgebra α))} {r : ℝ}
    (hr : 0 ≤ r) (ha : Propagates z r (Matrix.compRingEquiv ι β _ a)) (k : ℕ) :
    propagation z (Matrix.compRingEquiv ι β _ (idemTrunc k a)) ≤ (2 * k + 1) * r := by
  rw [compRingEquiv_idemTrunc, propagation_le_iff (by positivity)]
  exact propagates_idemTrunc hr ha k

end Novikov.Cut
