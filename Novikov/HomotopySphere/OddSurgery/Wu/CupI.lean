module

public import Novikov.HomotopySphere.OddSurgery.Wu.Diagonal

@[expose] public section

noncomputable section

open Set Function OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality

namespace Novikov.HomotopySphere.OddSurgery.Wu

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def simplexOfList (p n : ℕ) (a : List ℕ) : C(Simplex p, Simplex n) :=
  vertexMap fun i => ⟨min (a.getD i.val 0) n, by omega⟩

def term (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X n) (ab : List ℕ × List ℕ) : ZMod 2 :=
  if ab.1.length = p + 1 ∧ ab.2.length = q + 1 then
    u (generator (s.comp (simplexOfList p n ab.1))) *
      v (generator (s.comp (simplexOfList q n ab.2)))
  else 0

def evaluate (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X n) : VertexChain →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) (term p q n u v s)

lemma evaluate_single (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X n) (a b : List ℕ) :
    evaluate p q n u v s (Finsupp.single (a, b) 1) = term p q n u v s (a, b) := by
  rw [evaluate, Finsupp.linearCombination_single, one_smul]

def cup (i p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q) :
    Cochain (ZMod 2) X n :=
  linearExtend fun s => evaluate p q n u v s (diagonal i n)

def lowerCup (i p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q) :
    Cochain (ZMod 2) X n :=
  linearExtend fun s => evaluate p q n u v s (lower i n)

lemma lowerCup_zero (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q) :
    lowerCup 0 p q n u v = 0 :=
  Chains.hom_ext fun s => by
    rw [lowerCup, linearExtend_generator, LinearMap.zero_apply]
    exact map_zero _

lemma evaluate_flip (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X n) (x : VertexChain) :
    evaluate p q n u v s (flip x) = evaluate q p n v u s x := by
  refine LinearMap.congr_fun (show (evaluate p q n u v s).comp flip = evaluate q p n v u s from
    linear_ext_pair fun a b => ?_) x
  rw [LinearMap.comp_apply, flip_single, evaluate_single, evaluate_single, term, term, mul_comm]
  exact if_congr and_comm rfl rfl

lemma lowerCup_succ (i p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q) :
    lowerCup (i + 1) p q n u v = cup i p q n u v + cup i q p n v u :=
  Chains.hom_ext fun s => by
    rw [LinearMap.add_apply, lowerCup, cup, cup, linearExtend_generator, linearExtend_generator,
      linearExtend_generator]
    change evaluate p q n u v s (diagonal i n + flip (diagonal i n)) = _
    rw [map_add, evaluate_flip]

lemma vertexMap_comp_facet (p n : ℕ) (a : List ℕ) (i : Fin (p + 2)) :
    (simplexOfList (p + 1) n a).comp (facet i) = simplexOfList p n (a.eraseIdx i.val) := by
  change (vertexMap _).comp (vertexMap i.succAbove) = vertexMap _
  rw [vertexMap_comp]
  refine congrArg vertexMap (funext fun l => Fin.ext ?_)
  change min (a.getD (i.succAbove l).val 0) n = min ((a.eraseIdx i.val).getD l.val 0) n
  congr 1
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  congr 2
  rw [Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

lemma coboundary_apply_generator (p n : ℕ) (u : Cochain (ZMod 2) X p) (a : List ℕ)
    (s : SingularSimplex X n) :
    coboundary (ZMod 2) p u (generator (s.comp (simplexOfList (p + 1) n a))) =
      ∑ i ∈ Finset.range (p + 2),
        u (generator (s.comp (simplexOfList p n (a.eraseIdx i)))) := by
  change u (boundary (ZMod 2) p (generator _)) = _
  rw [boundary_generator, map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (-1 : ZMod 2) = 1 := by decide
  rw [e, one_pow, one_smul, ContinuousMap.comp_assoc, vertexMap_comp_facet p n a i]

lemma evaluate_boundary_left (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X n) (a b : List ℕ) :
    evaluate p q n u v s (Finsupp.mapDomain (fun a => (a, b)) (listBoundary a)) =
      term (p + 1) q n (coboundary (ZMod 2) p u) v s (a, b) := by
  unfold listBoundary term
  split_ifs with h1 h2 h2
  · obtain ⟨h3, -⟩ := h2
    dsimp only at h3
    omega
  · rw [Finsupp.mapDomain_zero, map_zero]
  · obtain ⟨h2, h3⟩ := h2
    dsimp only at h2 h3
    rw [coboundary_apply_generator p n u a s, Finset.sum_mul, Finsupp.mapDomain_finsetSum,
      map_sum, h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hl : (a.eraseIdx i).length = p + 1 := by
      rw [List.length_eraseIdx_of_lt (h2 ▸ Finset.mem_range.1 hi), h2]
      rfl
    rw [Finsupp.mapDomain_single, evaluate_single, term, ite_eq_left ⟨hl, h3⟩]
  · rw [Finsupp.mapDomain_finsetSum, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Finsupp.mapDomain_single, evaluate_single, term, ite_eq_right]
    rintro ⟨hl, h3⟩
    dsimp only at hl h3 h2
    rw [List.length_eraseIdx_of_lt hi'] at hl
    exact h2 ⟨by omega, h3⟩

lemma evaluate_boundary (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X n) (x : VertexChain) :
    evaluate p q n u v s (pairBoundary x) =
      evaluate (p + 1) q n (coboundary (ZMod 2) p u) v s x +
        evaluate p (q + 1) n u (coboundary (ZMod 2) q v) s x := by
  refine LinearMap.congr_fun (show (evaluate p q n u v s).comp pairBoundary =
    evaluate (p + 1) q n (coboundary (ZMod 2) p u) v s +
      evaluate p (q + 1) n u (coboundary (ZMod 2) q v) s from
    linear_ext_pair fun a b => ?_) x
  rw [LinearMap.comp_apply, pairBoundary_single, map_add, LinearMap.add_apply, evaluate_single,
    evaluate_single, evaluate_boundary_left]
  congr 1
  have e : (fun b : List ℕ => (a, b)) = Prod.swap ∘ fun b => (b, a) := rfl
  rw [e, Finsupp.mapDomain_comp]
  change evaluate p q n u v s (flip (Finsupp.mapDomain (fun b => (b, a)) (listBoundary b))) = _
  rw [evaluate_flip, evaluate_boundary_left, term, term, mul_comm]
  exact if_congr and_comm rfl rfl

lemma simplexOfList_facet (p n : ℕ) (a : List ℕ) (ha : ∀ v ∈ a, v ≤ n) (j : Fin (n + 2))
    (hp : a.length = p + 1) :
    (facet j).comp (simplexOfList p n a) = simplexOfList p (n + 1) (a.map (shift j.val)) := by
  change (vertexMap j.succAbove).comp (vertexMap _) = vertexMap _
  rw [vertexMap_comp]
  refine congrArg vertexMap (funext fun l => Fin.ext ?_)
  have hl : l.val < a.length := by
    rw [hp]
    exact l.isLt
  have hv : a[l.val] ≤ n := ha _ (List.getElem_mem hl)
  have e1 : a.getD l.val 0 = a[l.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  have e2 : (a.map (shift j.val)).getD l.val 0 = shift j.val a[l.val] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
      Option.map_some, Option.getD_some]
  have e3 : shift j.val a[l.val] ≤ n + 1 := by
    unfold shift
    split_ifs <;> omega
  change (j.succAbove ⟨min (a.getD l.val 0) n, _⟩).val =
    min ((a.map (shift j.val)).getD l.val 0) (n + 1)
  rw [e2, Nat.min_eq_left e3]
  have e4 : min (a.getD l.val 0) n = a[l.val] := by rw [e1, Nat.min_eq_left hv]
  rw [Fin.succAbove]
  unfold shift
  split_ifs with h1 h2 h2
  · exact e4
  · refine absurd ?_ h2
    rw [← e4]
    exact h1
  · refine absurd ?_ h1
    change min (a.getD l.val 0) n < j.val
    rw [e4]
    exact h2
  · exact congrArg (· + 1) e4

lemma evaluate_facet (p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q)
    (s : SingularSimplex X (n + 1)) (j : Fin (n + 2)) {t : ℕ} {x : VertexChain}
    (hx : x ∈ Admissible n t) :
    evaluate p q n u v (s.comp (facet j)) x = evaluate p q (n + 1) u v s (face j.val x) := by
  have h : evaluate p q n u v (s.comp (facet j)) x -
      evaluate p q (n + 1) u v s (face j.val x) = 0 := by
    have : Admissible n t ≤ LinearMap.ker (evaluate p q n u v (s.comp (facet j)) -
        (evaluate p q (n + 1) u v s).comp (face j.val)) := by
      rw [Admissible, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨⟨a, b⟩, ⟨-, -, -, ha, hb⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
        face_single, evaluate_single, evaluate_single, sub_eq_zero]
      unfold term
      simp only [List.length_map]
      split_ifs with h
      · rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
          simplexOfList_facet p n a ha j h.1, simplexOfList_facet q n b hb j h.2]
      · rfl
    exact this hx
  exact sub_eq_zero.1 h

theorem coboundary_cup (i p q n : ℕ) (u : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q) :
    coboundary (ZMod 2) n (cup i p q n u v) =
      cup i (p + 1) q (n + 1) (coboundary (ZMod 2) p u) v +
        cup i p (q + 1) (n + 1) u (coboundary (ZMod 2) q v) +
          lowerCup i p q (n + 1) u v := by
  refine Chains.hom_ext fun s => ?_
  change cup i p q n u v (boundary (ZMod 2) n (generator s)) = _
  simp only [boundary_generator, map_sum, map_smul, LinearMap.add_apply, cup, lowerCup,
    linearExtend_generator]
  rw [← evaluate_boundary, ← map_add, pairBoundary_diagonal, add_assoc (faces i (n + 1))]
  have e : ∀ i n, lower i n + lower i n = 0 := fun _ _ => two_eq_zero' _
  rw [e, add_zero]
  change _ = evaluate p q (n + 1) u v s (∑ j ∈ Finset.range (n + 2), face j (diagonal i n))
  rw [map_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : (-1 : ZMod 2) = 1 := by decide
  rw [e1, one_pow, one_smul]
  exact evaluate_facet p q n u v s j (diagonal_admissible i n)

lemma cup_add_left (i p q n : ℕ) (u u' : Cochain (ZMod 2) X p) (v : Cochain (ZMod 2) X q) :
    cup i p q n (u + u') v = cup i p q n u v + cup i p q n u' v := by
  refine Chains.hom_ext fun s => ?_
  rw [LinearMap.add_apply, cup, cup, cup, linearExtend_generator, linearExtend_generator,
    linearExtend_generator]
  refine LinearMap.congr_fun (show evaluate p q n (u + u') v s =
    evaluate p q n u v s + evaluate p q n u' v s from linear_ext_pair fun a b => ?_) _
  rw [LinearMap.add_apply, evaluate_single, evaluate_single, evaluate_single, term, term, term]
  split_ifs
  · rw [LinearMap.add_apply, add_mul]
  · rw [add_zero]

lemma cup_add_right (i p q n : ℕ) (u : Cochain (ZMod 2) X p) (v v' : Cochain (ZMod 2) X q) :
    cup i p q n u (v + v') = cup i p q n u v + cup i p q n u v' := by
  refine Chains.hom_ext fun s => ?_
  rw [LinearMap.add_apply, cup, cup, cup, linearExtend_generator, linearExtend_generator,
    linearExtend_generator]
  refine LinearMap.congr_fun (show evaluate p q n u (v + v') s =
    evaluate p q n u v s + evaluate p q n u v' s from linear_ext_pair fun a b => ?_) _
  rw [LinearMap.add_apply, evaluate_single, evaluate_single, evaluate_single, term, term, term]
  split_ifs
  · rw [LinearMap.add_apply, mul_add]
  · rw [add_zero]

lemma cup_zero_left (i p q n : ℕ) (v : Cochain (ZMod 2) X q) : cup i p q n 0 v = 0 := by
  have h := cup_add_left i p q n 0 0 v
  rw [add_zero] at h
  exact h.trans (two_eq_zero' _)

lemma cup_zero_right (i p q n : ℕ) (u : Cochain (ZMod 2) X p) : cup i p q n u 0 = 0 := by
  have h := cup_add_right i p q n u 0 0
  rw [add_zero] at h
  exact h.trans (two_eq_zero' _)

lemma cup_push (f : C(X, Y)) (i p q n : ℕ) (u : Cochain (ZMod 2) Y p)
    (v : Cochain (ZMod 2) Y q) :
    cup i p q n (u ∘ₗ push (ZMod 2) f p) (v ∘ₗ push (ZMod 2) f q) =
      cup i p q n u v ∘ₗ push (ZMod 2) f n := by
  refine Chains.hom_ext fun s => ?_
  rw [LinearMap.comp_apply, push_generator, cup, cup, linearExtend_generator,
    linearExtend_generator]
  refine LinearMap.congr_fun (show evaluate p q n _ _ s = evaluate p q n u v (f.comp s) from
    linear_ext_pair fun a b => ?_) _
  rw [evaluate_single, evaluate_single, term, term]
  simp only [LinearMap.comp_apply, push_generator, ContinuousMap.comp_assoc]

lemma cup_vanishes (A : Set X) (i p q n : ℕ) (u : Cochain (ZMod 2) X p)
    (v : Cochain (ZMod 2) X q) (hu : ∀ c ∈ supportedIn (ZMod 2) A p, u c = 0) :
    ∀ c ∈ supportedIn (ZMod 2) A n, cup i p q n u v c = 0 := by
  intro c hc
  have : supportedIn (ZMod 2) A n ≤ LinearMap.ker (cup i p q n u v) := by
    refine supported_le fun s hs => ?_
    rw [LinearMap.mem_ker, cup, linearExtend_generator]
    refine LinearMap.congr_fun (show evaluate p q n u v s = 0 from
      linear_ext_pair fun a b => ?_) _
    rw [evaluate_single, term, LinearMap.zero_apply]
    split_ifs
    · rw [hu _ (generator_mem_supported fun t => hs _), zero_mul]
    · rfl
  exact this hc

def square (i q n : ℕ) (u : Cochain (ZMod 2) X q) : Cochain (ZMod 2) X n :=
  cup i q q n u u + cup (i + 1) q (q + 1) n u (coboundary (ZMod 2) q u)

lemma coboundary_coboundary' (q : ℕ) (u : Cochain (ZMod 2) X q) :
    coboundary (ZMod 2) (q + 1) (coboundary (ZMod 2) q u) = 0 :=
  LinearMap.ext fun c => by
    change u (boundary (ZMod 2) q (boundary (ZMod 2) (q + 1) c)) = 0
    rw [show boundary (ZMod 2) q (boundary (ZMod 2) (q + 1) c) = 0 from
      (singularComplex (ZMod 2) X).d_sq q c, map_zero]

theorem coboundary_square (i q n : ℕ) (u : Cochain (ZMod 2) X q) :
    coboundary (ZMod 2) n (square i q n u) =
      square (i + 1) (q + 1) (n + 1) (coboundary (ZMod 2) q u) := by
  have hself (j : ℕ) : lowerCup j q q (n + 1) u u = 0 := by
    cases j with
    | zero => exact lowerCup_zero _ _ _ _ _
    | succ j => rw [lowerCup_succ, two_eq_zero']
  unfold square
  rw [map_add, coboundary_cup, coboundary_cup, hself, lowerCup_succ, coboundary_coboundary',
    cup_zero_right, cup_zero_right, add_zero, add_zero]
  have h (a b c : Cochain (ZMod 2) X (n + 1)) : a + b + (c + (b + a)) = c := by
    have e : a + b + (c + (b + a)) = c + ((a + a) + (b + b)) := by abel
    rw [e, two_eq_zero', two_eq_zero', add_zero, add_zero]
  exact h _ _ _

lemma square_push (f : C(X, Y)) (i q n : ℕ) (u : Cochain (ZMod 2) Y q) :
    square i q n (u ∘ₗ push (ZMod 2) f q) = square i q n u ∘ₗ push (ZMod 2) f n := by
  have h : coboundary (ZMod 2) q (u ∘ₗ push (ZMod 2) f q) =
      coboundary (ZMod 2) q u ∘ₗ push (ZMod 2) f (q + 1) := by
    refine LinearMap.ext fun c => ?_
    change u (push (ZMod 2) f q (boundary (ZMod 2) q c)) =
      u (boundary (ZMod 2) q (push (ZMod 2) f (q + 1) c))
    rw [push_boundary]
  rw [square, square, h, cup_push, cup_push, LinearMap.add_comp]

lemma square_vanishes (A : Set X) (i q n : ℕ) (u : Cochain (ZMod 2) X q)
    (hu : ∀ c ∈ supportedIn (ZMod 2) A q, u c = 0) :
    ∀ c ∈ supportedIn (ZMod 2) A n, square i q n u c = 0 := by
  intro c hc
  rw [square, LinearMap.add_apply, cup_vanishes A _ _ _ _ u u hu c hc,
    cup_vanishes A _ _ _ _ u _ hu c hc, add_zero]

end Novikov.HomotopySphere.OddSurgery.Wu
