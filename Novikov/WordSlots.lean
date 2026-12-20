module

public import Novikov.FormalDerivativeWords
public import Novikov.WordExpansion

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open Novikov.PathCalculus

structure WordSlot where
  leftWord : OperatorWord
  letter : OperatorLetter
  rightWord : OperatorWord
  sign : ℝ

def WordSlot.prepend (s : WordSlot) (a : OperatorLetter) : WordSlot :=
  ⟨a::s.leftWord,s.letter,s.rightWord,Novikov.IntegratedWords.paritySign a*s.sign⟩

def wordSlots : OperatorWord → List WordSlot
  | [] => []
  | a::w => ⟨[],a,w,1⟩ :: (wordSlots w).map (fun s => s.prepend a)

def WordSlot.replace (r : OperatorLetter → List (ℝ×OperatorWord)) (s : WordSlot) : List (ℝ×OperatorWord) :=
  (r s.letter).map (fun q => (s.sign*q.1,s.leftWord++q.2++s.rightWord))

theorem wordSlots_word (w : OperatorWord) (s : WordSlot) (hs : s∈wordSlots w) :
    s.leftWord++s.letter::s.rightWord=w := by
  induction w generalizing s with
  | nil => simp [wordSlots] at hs
  | cons a w ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s; rfl
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      simp [WordSlot.prepend,ih t ht]

theorem wordSlots_length (w : OperatorWord) : (wordSlots w).length=w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [wordSlots,ih]

theorem wordSlots_replace (r : OperatorLetter → List (ℝ×OperatorWord)) (w : OperatorWord) :
    (wordSlots w).flatMap (WordSlot.replace r) = signedReplacements r w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [wordSlots,List.flatMap_cons,WordSlot.replace,List.flatMap_map,signedReplacements,
      List.nil_append,one_mul]
    rw [← ih]
    congr 1
    rw [List.map_flatMap]
    apply congrArg (fun f => (wordSlots w).flatMap f)
    funext s
    simp [WordSlot.replace,WordSlot.prepend,List.map_map,Function.comp_def,mul_assoc]

theorem replacements_eq_slots (w : OperatorWord) :
    replacements w = (wordSlots w).flatMap (WordSlot.replace (fun a => (replacement a).map (fun q => (q.1,[q.2])))) := by
  rw [wordSlots_replace]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [replacements,signedReplacements,List.map_map,Function.comp_def,ih]

theorem WordSlot.sign_eq (s : WordSlot) (w : OperatorWord) (hs : s∈wordSlots w) :
    s.sign = (s.leftWord.map Novikov.IntegratedWords.paritySign).prod := by
  induction w generalizing s with
  | nil => simp [wordSlots] at hs
  | cons a w ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s; rfl
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      simp [WordSlot.prepend,ih t ht]

end Novikov.IntegratedWords
