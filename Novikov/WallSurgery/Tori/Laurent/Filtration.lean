module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace Novikov.WallSurgery.Tori

structure WeightFiltration (G : Type*) [AddCommGroup G] {J : Type*} (T : J → G →+ G)
    (c : {l : ℕ // l ≠ 0} → J) where
  length : ℕ
  M : ℕ → AddSubgroup G
  w : ℕ → ℕ
  length_pos : 0 < length
  M_zero : M 0 = ⊤
  M_length : M length = ⊥
  antitone : Antitone M
  stable : ∀ j a, ∀ x ∈ M a, T j x ∈ M a
  graded : ∀ (l : {l : ℕ // l ≠ 0}) a, ∀ x ∈ M a, T (c l) x - l.1 ^ w a • x ∈ M (a + 1)
  one_le_weight : ∀ a, 1 ≤ a → 1 ≤ w a

namespace WeightFiltration

variable {G : Type*} [AddCommGroup G] {J : Type*} {T : J → G →+ G} {c : {l : ℕ // l ≠ 0} → J}

theorem exists_iterate_mem (F : WeightFiltration G T c) (hF : F.M 1 = ⊤) (I : AddSubgroup G)
    [I.FiniteIndex] : ∃ l : {l : ℕ // l ≠ 0}, ∃ r : ℕ, ∀ x, (T (c l))^[r] x ∈ I := by
  set l : {l : ℕ // l ≠ 0} := ⟨I.index, AddSubgroup.FiniteIndex.index_ne_zero⟩ with hl
  set K : AddSubgroup G := (nsmulAddMonoidHom l.1).range with hK
  have KI : K ≤ I := by
    rintro _ ⟨y, rfl⟩
    exact I.nsmul_index_mem y
  have step : ∀ (j : ℕ) (x : G), (T (c l))^[j] x ∈ K ⊔ F.M (1 + j) := by
    intro j x
    induction j with
    | zero => exact AddSubgroup.mem_sup_right (by simp [hF])
    | succ j ih =>
      obtain ⟨k, ⟨g, hg⟩, y, hy, h⟩ := AddSubgroup.mem_sup.1 ih
      rw [Function.iterate_succ_apply', ← h, map_add, ← hg, nsmulAddMonoidHom_apply, map_nsmul]
      refine add_mem (AddSubgroup.mem_sup_left ⟨_, rfl⟩) ?_
      rw [← sub_add_cancel (T (c l) y) (l.1 ^ F.w (1 + j) • y)]
      refine add_mem (AddSubgroup.mem_sup_right (F.graded l (1 + j) y hy))
        (AddSubgroup.mem_sup_left ⟨l.1 ^ (F.w (1 + j) - 1) • y, ?_⟩)
      have hw := F.one_le_weight (1 + j) (by omega)
      rw [nsmulAddMonoidHom_apply, smul_smul, ← pow_succ', Nat.sub_add_cancel hw]
  refine ⟨l, F.length, fun x => KI ?_⟩
  have h : F.M (1 + F.length) = ⊥ :=
    le_bot_iff.1 (F.M_length ▸ F.antitone (Nat.le_add_left _ _))
  simpa [h] using step F.length x

section Extension

variable {P Q L : Type*} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup L] {JL J : Type*}
  {TL : JL → L →+ L} {TP : J → P →+ P} {TQ : J → Q →+ Q} {cL : {l : ℕ // l ≠ 0} → JL}
  {c : {l : ℕ // l ≠ 0} → J} (i : P →+ L) (B : L →+ Q) (ρ : JL → J) (k : JL → ℕ)

def extensionTerm (FP : WeightFiltration P TP c) (FQ : WeightFiltration Q TQ c) (a : ℕ) :
    AddSubgroup L :=
  if a < FQ.length then (FQ.M a).comap B else B.ker ⊓ (FP.M (a - FQ.length)).map i

theorem extensionTerm_of_le (hex : ∀ x, B x = 0 → x ∈ i.range) (FP : WeightFiltration P TP c)
    (FQ : WeightFiltration Q TQ c) {a : ℕ} (ha : a ≤ FQ.length) :
    extensionTerm i B FP FQ a = (FQ.M a).comap B := by
  unfold extensionTerm
  split_ifs with h
  · rfl
  · obtain rfl : a = FQ.length := by omega
    rw [Nat.sub_self, FP.M_zero, FQ.M_length, ← AddMonoidHom.range_eq_map]
    exact inf_of_le_left hex

theorem extensionTerm_of_ge (FP : WeightFiltration P TP c) (FQ : WeightFiltration Q TQ c)
    {a : ℕ} (ha : FQ.length ≤ a) :
    extensionTerm i B FP FQ a = B.ker ⊓ (FP.M (a - FQ.length)).map i :=
  ite_eq_right (by omega)

def extension (hex : ∀ x, B x = 0 → x ∈ i.range) (hB : ∀ j x, B (TL j x) = TQ (ρ j) (B x))
    (hi : ∀ j a, TL j (i a) = k j • i (TP (ρ j) a)) (hρ : ∀ l, ρ (cL l) = c l)
    (hk : ∀ l, k (cL l) = l.1) (FP : WeightFiltration P TP c) (FQ : WeightFiltration Q TQ c) :
    WeightFiltration L TL cL where
  length := FQ.length + FP.length
  M := extensionTerm i B FP FQ
  w a := if a < FQ.length then FQ.w a else FP.w (a - FQ.length) + 1
  length_pos := Nat.add_pos_left FQ.length_pos _
  M_zero := by
    rw [extensionTerm_of_le i B hex FP FQ (Nat.zero_le _), FQ.M_zero, AddSubgroup.comap_top]
  M_length := by
    rw [extensionTerm_of_ge i B FP FQ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      FP.M_length, AddSubgroup.map_bot, inf_bot_eq]
  antitone a b hab := by
    by_cases hb : b ≤ FQ.length
    · rw [extensionTerm_of_le i B hex FP FQ hb,
        extensionTerm_of_le i B hex FP FQ (hab.trans hb)]
      exact AddSubgroup.comap_mono (FQ.antitone hab)
    · rw [extensionTerm_of_ge i B FP FQ (a := b) (by omega)]
      by_cases ha : a ≤ FQ.length
      · rw [extensionTerm_of_le i B hex FP FQ ha]
        exact inf_le_left.trans fun x (hx : B x = 0) => by
          rw [AddSubgroup.mem_comap, hx]
          exact zero_mem _
      · rw [extensionTerm_of_ge i B FP FQ (a := a) (by omega)]
        exact inf_le_inf_left _ (AddSubgroup.map_mono (FP.antitone (Nat.sub_le_sub_right hab _)))
  stable j a x hx := by
    by_cases ha : a ≤ FQ.length
    · rw [extensionTerm_of_le i B hex FP FQ ha, AddSubgroup.mem_comap] at hx ⊢
      rw [hB]
      exact FQ.stable _ _ _ hx
    · rw [extensionTerm_of_ge i B FP FQ (a := a) (by omega)] at hx ⊢
      obtain ⟨h0, y, hy, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · change B (TL j (i y)) = 0
        rw [hB, show B (i y) = 0 from h0, map_zero]
      · rw [hi]
        exact nsmul_mem (AddSubgroup.mem_map_of_mem i (FP.stable _ _ _ hy)) _
  graded l a x hx := by
    by_cases ha : a < FQ.length
    · rw [extensionTerm_of_le i B hex FP FQ ha.le, AddSubgroup.mem_comap] at hx
      rw [ite_eq_left ha, extensionTerm_of_le i B hex FP FQ ha, AddSubgroup.mem_comap, map_sub,
        map_nsmul, hB, hρ]
      exact FQ.graded l a _ hx
    · rw [extensionTerm_of_ge i B FP FQ (a := a) (by omega)] at hx
      rw [ite_eq_right ha, extensionTerm_of_ge i B FP FQ (a := a + 1) (by omega),
        Nat.sub_add_comm (by omega : FQ.length ≤ a)]
      obtain ⟨h0, y, hy, rfl⟩ := hx
      refine ⟨?_, ?_⟩
      · change B (TL (cL l) (i y) - l.1 ^ (FP.w (a - FQ.length) + 1) • i y) = 0
        rw [map_sub, map_nsmul, hB, show B (i y) = 0 from h0, map_zero, smul_zero, sub_zero]
      · refine ⟨l.1 • (TP (c l) y - l.1 ^ FP.w (a - FQ.length) • y),
          nsmul_mem (FP.graded l _ y hy) _, ?_⟩
        rw [map_nsmul, map_sub, map_nsmul, smul_sub, smul_smul, ← pow_succ', hi, hρ, hk]
  one_le_weight a ha := by
    split_ifs
    · exact FQ.one_le_weight a ha
    · omega

theorem extension_one (hex : ∀ x, B x = 0 → x ∈ i.range) (hB : ∀ j x, B (TL j x) = TQ (ρ j) (B x))
    (hi : ∀ j a, TL j (i a) = k j • i (TP (ρ j) a)) (hρ : ∀ l, ρ (cL l) = c l)
    (hk : ∀ l, k (cL l) = l.1) (FP : WeightFiltration P TP c) (FQ : WeightFiltration Q TQ c) :
    (extension i B ρ k hex hB hi hρ hk FP FQ).M 1 = (FQ.M 1).comap B :=
  extensionTerm_of_le i B hex FP FQ FQ.length_pos

end Extension

end WeightFiltration

theorem finite_and_finrank_le_of_exact {P Q L : Type*} [AddCommGroup P] [AddCommGroup Q]
    [AddCommGroup L] (i : P →+ L) (B : L →+ Q) (hex : ∀ x, B x = 0 → x ∈ i.range)
    [Module.Finite ℤ P] [Module.Finite ℤ Q] :
    Module.Finite ℤ L ∧ Module.finrank ℤ L ≤ Module.finrank ℤ Q + Module.finrank ℤ P := by
  set f := B.toIntLinearMap with hf
  set g := i.toIntLinearMap with hg
  have le : LinearMap.ker f ≤ LinearMap.range g := fun x hx => hex x hx
  have : IsNoetherian ℤ (LinearMap.range g) := inferInstance
  have : IsNoetherian ℤ (LinearMap.ker f) := isNoetherian_of_le le
  have : Module.Finite ℤ (L ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  have fin : Module.Finite ℤ L := Module.Finite.of_submodule_quotient (LinearMap.ker f)
  refine ⟨fin, ?_⟩
  rw [← (LinearMap.ker f).finrank_quotient_add_finrank, f.quotKerEquivRange.finrank_eq]
  exact add_le_add (Submodule.finrank_le _)
    ((Submodule.finrank_mono le).trans (LinearMap.finrank_range_le g))

end Novikov.WallSurgery.Tori
