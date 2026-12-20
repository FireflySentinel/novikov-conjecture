module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.RawFamilyNormalForm
public import Novikov.KernelMajorant

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords
open scoped ContinuousMap Matrix.Norms.Operator

def NormalProjectionTerms (L : List ProjectionTerm) : Prop :=
  ∀ b ∈ L, (∀ m q, q ∈ b.2.2.1 m → NormalWord q.word) ∧
    ∀ s, HasSideSupport b.2.2.1 s 2

theorem weightedGrade_admissible (v : ProjectionPathTime) (g : ParityIndex) (L : List ProjectionTerm) :
    IsAdmissible (weightedGrade v g L) := by
  induction L with
  | nil => exact zeroRaw_admissible
  | cons b L ih =>
    rw [weightedGrade]
    split
    · exact sumRaw_admissible (smulRaw_admissible _ b.2.2.2) ih
    · exact ih

theorem weightedGrade_normal (v : ProjectionPathTime) (g : ParityIndex)
    {L : List ProjectionTerm} (h : NormalProjectionTerms L) :
    ∀ m q, q ∈ weightedGrade v g L m → NormalWord q.word := by
  induction L with
  | nil => simp [weightedGrade,zeroRaw]
  | cons b L ih =>
    have hb := (h b (List.mem_cons_self ..)).1
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [weightedGrade]
    split
    · intro m q hq
      rcases List.mem_append.mp hq with hq|hq
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
        exact hb m z hz
      · exact ht m q hq
    · exact ht

theorem KernelSyntax.sublist {D T : ℝ} {s : ℕ} {a b : RawSeries}
    (h : KernelSyntax D T s b) (hab : ∀ m, (a m).Sublist (b m)) : KernelSyntax D T s a where
  count m := le_trans (Nat.cast_le.mpr (hab m).length_le) (h.count m)
  words m q hq := h.words m q ((hab m).subset hq)
  support m q hq := h.support m q ((hab m).subset hq)
  size m q hq := h.size m q ((hab m).subset hq)

private theorem addFamily_admissible {a b : RawFamily ProjectionPathTime}
    (ha : IsAdmissibleFamily a) (hb : IsAdmissibleFamily b) :
    IsAdmissibleFamily (fun m => a m ++ b m) := by
  obtain ⟨Ta,ca,Ca,hta,hCa,hcountA,hwordA⟩ := ha
  obtain ⟨Tb,cb,Cb,htb,hCb,hcountB,hwordB⟩ := hb
  let C := fun j => 2*max (Ca j) (Cb j)
  have hC (j : ℕ) : 0 ≤ C j := by dsimp [C]; exact mul_nonneg (by norm_num) ((hCa j).trans (le_max_left _ _))
  have hA (j : ℕ) : Ca j ≤ C j := by dsimp [C]; linarith [le_max_left (Ca j) (Cb j), hCa j]
  have hB (j : ℕ) : Cb j ≤ C j := by dsimp [C]; linarith [le_max_right (Ca j) (Cb j), hCb j]
  refine ⟨max Ta Tb,max ca cb,C,hta.trans (le_max_left _ _),hC,?_,?_⟩
  · intro m j
    simp only [List.length_append,Nat.cast_add]
    calc _ ≤ Ca j^(m+1)+Cb j^(m+1) := add_le_add (hcountA m j) (hcountB m j)
      _ ≤ 2*(max (Ca j) (Cb j))^(m+1) := by
        linarith [pow_le_pow_left₀ (hCa j) (le_max_left (Ca j) (Cb j)) (m+1),pow_le_pow_left₀ (hCb j) (le_max_right (Ca j) (Cb j)) (m+1)]
      _ ≤ C j^(m+1) := by
        unfold C; rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ m+1 by omega)) (pow_nonneg ((hCa j).trans (le_max_left _ _)) _)
  · intro m q hq
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨hshape,hsmooth,hsup,hbound,hcont⟩ := hwordA m q hq
      exact ⟨⟨hshape.1.trans (le_max_left _ _),by have := hshape.2; omega⟩,hsmooth,
        fun t u hu ht => hsup t u hu ((le_max_left _ _).trans_lt ht),
        fun t l u hu => (hbound t l u hu).trans (pow_le_pow_left₀ (hCa _) (hA _) _),hcont⟩
    · obtain ⟨hshape,hsmooth,hsup,hbound,hcont⟩ := hwordB m q hq
      exact ⟨⟨hshape.1.trans (le_max_right _ _),by have := hshape.2; omega⟩,hsmooth,
        fun t u hu ht => hsup t u hu ((le_max_right _ _).trans_lt ht),
        fun t l u hu => (hbound t l u hu).trans (pow_le_pow_left₀ (hCb _) (hB _) _),hcont⟩

def weightedGradeFamily (g : ParityIndex) : List ProjectionTerm → RawFamily ProjectionPathTime
  | [] => constantFamily ProjectionPathTime zeroRaw
  | b::L => if b.1 = g then fun m => weightedRawFamily b.2.1 b.2.2.1 m ++
      weightedGradeFamily g L m else weightedGradeFamily g L

theorem weightedGradeFamily_admissible (g : ParityIndex) (L : List ProjectionTerm) :
    IsAdmissibleFamily (weightedGradeFamily g L) := by
  induction L with
  | nil => exact constantFamily_admissible _ zeroRaw_admissible
  | cons b L ih =>
    rw [weightedGradeFamily]
    split
    · exact addFamily_admissible (weightedRawFamily_admissible _ b.2.2.2) ih
    · exact ih

theorem familyAt_constant (L : RawSeries) (v : ProjectionPathTime) :
    familyAt (constantFamily ProjectionPathTime L) v = L := by
  funext m
  simp [familyAt,constantFamily,List.map_map,Function.comp_def,FamilyWord.atParam]

theorem familyAt_weightedGrade (g : ParityIndex) (L : List ProjectionTerm) (v : ProjectionPathTime) :
    familyAt (weightedGradeFamily g L) v = weightedGrade v g L := by
  induction L with
  | nil => exact familyAt_constant _ _
  | cons b L ih =>
    rw [weightedGradeFamily,weightedGrade]
    split
    · rw [← familyAt_weightedRawFamily,← ih]
      funext m
      exact List.map_append
    · exact ih

end Novikov.PathCalculus
