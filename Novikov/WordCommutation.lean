module

public import Novikov.PathCore

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

def atomWordSign (w : AtomWord) : ℤ := (w.map Atom.sign).prod

def bracketWord (s : Side) : AtomWord → List (ℤ × AtomWord)
  | [] => []
  | a::w => (Atom.bracket s a).map (fun q => (q.1,q.2++w)) ++ (bracketWord s w).map (fun q => (a.sign*q.1,a::q.2))

theorem atomSign_sq (a : Atom) : a.sign*a.sign = 1 := by unfold Atom.sign; split_ifs <;> norm_num

theorem evaluateTerms_scale {R : Type*} [Ring R] (f : Atom → R) (r : ℤ) (l : List (ℤ × AtomWord)) :
    evaluateTerms f (l.map fun q => (r*q.1,q.2)) = r • evaluateTerms f l := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons a l ih =>
    change (r*a.1) • evaluateWord f a.2 + evaluateTerms f (l.map fun q => (r*q.1,q.2)) = r • (a.1 • evaluateWord f a.2 + evaluateTerms f l)
    rw [ih,smul_add,mul_smul]

theorem evaluateTerms_cons {R : Type*} [Ring R] (f : Atom → R) (q : ℤ × AtomWord) (l : List (ℤ × AtomWord)) :
    evaluateTerms f (q::l) = q.1 • evaluateWord f q.2 + evaluateTerms f l := rfl

theorem evaluateTerms_append {R : Type*} [Ring R] (f : Atom → R) (l k : List (ℤ × AtomWord)) :
    evaluateTerms f (l++k) = evaluateTerms f l + evaluateTerms f k := by simp [evaluateTerms]

theorem evaluateTerms_rightContext {R : Type*} [Ring R] (f : Atom → R) (w : AtomWord) (l : List (ℤ × AtomWord)) :
    evaluateTerms f (l.map fun q => (q.1,q.2++w)) = evaluateTerms f l * evaluateWord f w := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons q l ih =>
    change q.1 • evaluateWord f (q.2++w) + evaluateTerms f (l.map fun r => (r.1,r.2++w)) = (q.1 • evaluateWord f q.2 + evaluateTerms f l)*evaluateWord f w
    rw [ih,evaluateWord_append,add_mul,smul_mul_assoc]

theorem evaluateTerms_leftContext {R : Type*} [Ring R] (f : Atom → R) (a : Atom) (l : List (ℤ × AtomWord)) :
    evaluateTerms f (l.map fun q => (q.1,a::q.2)) = f a * evaluateTerms f l := by
  induction l with
  | nil => simp [evaluateTerms]
  | cons q l ih =>
    change q.1 • (f a*evaluateWord f q.2) + evaluateTerms f (l.map fun r => (r.1,a::r.2)) = f a*(q.1 • evaluateWord f q.2 + evaluateTerms f l)
    rw [ih,mul_add,mul_smul_comm]

theorem atom_bracket_identity (s : Side) (a : Atom) (ha : a.rank = 1) :
    atomValue (Atom.D s)*atomValue a - a.sign • (atomValue a * atomValue (Atom.D s)) =
      evaluateTerms atomValue (Atom.bracket s a) := by
  cases s
  · have hr : (Atom.D .x).rank < a.rank := by rw [ha]; decide
    have h := pairReduction_context [] [] a (Atom.D .x) hr
    have h' : atomValue a * atomValue (Atom.D .x) = evaluateTerms atomValue (pairReduction a (Atom.D .x)) := by
      simpa only [List.nil_append,List.append_nil,List.map_id',evaluateWord_cons,evaluateWord_nil,mul_one] using h
    rw [pairReduction,ite_eq_left (show (Atom.D .x).rank = 0 by rfl),evaluateTerms_cons,evaluateWord_cons,evaluateWord_cons,evaluateWord_nil,mul_one] at h'
    change atomValue a * atomValue (Atom.D .x) =
      a.sign • (atomValue (Atom.D .x) * atomValue a) + evaluateTerms atomValue ((Atom.bracket .x a).map (fun p => (-a.sign*p.1,p.2))) at h'
    rw [evaluateTerms_scale] at h'
    rw [h']
    cases hs : a.odd <;> simp [Atom.sign,hs]
  · have hr : a.rank < (Atom.D .y).rank := by rw [ha]; decide
    have h := pairReduction_context [] [] (Atom.D .y) a hr
    have h' : atomValue (Atom.D .y) * atomValue a = evaluateTerms atomValue (pairReduction (Atom.D .y) a) := by
      simpa only [List.nil_append,List.append_nil,List.map_id',evaluateWord_cons,evaluateWord_nil,mul_one] using h
    rw [pairReduction,ite_eq_right (show a.rank ≠ 0 by omega),evaluateTerms_cons,evaluateWord_cons,evaluateWord_cons,evaluateWord_nil,mul_one] at h'
    change atomValue (Atom.D .y) * atomValue a = a.sign • (atomValue a * atomValue (Atom.D .y)) + evaluateTerms atomValue (Atom.bracket .y a) at h'
    rw [h']; abel

theorem word_bracket_identity (s : Side) (w : AtomWord) (hw : ∀ a ∈ w, a.rank=1) :
    atomValue (Atom.D s)*evaluateWord atomValue w - atomWordSign w • (evaluateWord atomValue w * atomValue (Atom.D s)) =
      evaluateTerms atomValue (bracketWord s w) := by
  induction w with
  | nil => simp [atomWordSign,bracketWord,evaluateTerms]
  | cons a w ih =>
    have ha := atom_bracket_identity s a (hw a (List.mem_cons_self ..))
    have ht := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    have he : evaluateTerms atomValue (bracketWord s (a::w)) =
      evaluateTerms atomValue (Atom.bracket s a) * evaluateWord atomValue w +
      a.sign • (atomValue a * evaluateTerms atomValue (bracketWord s w)) := by
      rw [bracketWord,evaluateTerms_append,evaluateTerms_rightContext]
      have hmap : (bracketWord s w).map (fun q => (a.sign*q.1,a::q.2)) =
        (((bracketWord s w).map fun q => (q.1,a::q.2)).map fun q => (a.sign*q.1,q.2)) := by simp [List.map_map,Function.comp_def]
      rw [hmap,evaluateTerms_scale,evaluateTerms_leftContext]
    rw [he,← ha,← ht]
    simp only [evaluateWord_cons,atomWordSign,List.map_cons,List.prod_cons]
    cases hs : a.odd <;> simp [Atom.sign,hs,sub_mul,mul_sub,mul_assoc]
    all_goals
      have hc : (List.map ((Int.cast : ℤ→WordAlgebra) ∘ Atom.sign) w).prod * atomValue a = atomValue a * (List.map ((Int.cast : ℤ→WordAlgebra) ∘ Atom.sign) w).prod := by
        rw [← List.map_map]
        change (((w.map Atom.sign).map (Int.castRingHom WordAlgebra)).prod)*atomValue a = atomValue a*(((w.map Atom.sign).map (Int.castRingHom WordAlgebra)).prod)
        rw [← map_list_prod]
        exact (Int.cast_commute ((w.map Atom.sign).prod) (atomValue a)).eq
      simp only [← mul_assoc]
      rw [hc]
      all_goals noncomm_ring

end Novikov.PathCalculus
