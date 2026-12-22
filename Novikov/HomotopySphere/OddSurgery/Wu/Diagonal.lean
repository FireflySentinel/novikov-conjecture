module

public import Novikov.LefschetzDuality.Cap

@[expose] public section

noncomputable section

open Set Function OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality

namespace Novikov.HomotopySphere.OddSurgery.Wu

universe u

abbrev VertexChain := (List ℕ × List ℕ) →₀ ZMod 2

lemma two_eq_zero' {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h, zero_smul]

def shift (j v : ℕ) : ℕ := if v < j then v else v + 1

lemma shift_shift {j l : ℕ} (h : j ≤ l) (v : ℕ) :
    shift j (shift l v) = shift (l + 1) (shift j v) := by
  simp only [shift]
  split_ifs <;> omega

def face (j : ℕ) : VertexChain →ₗ[ZMod 2] VertexChain :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.map (List.map (shift j)) (List.map (shift j)))

def flip : VertexChain →ₗ[ZMod 2] VertexChain :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Prod.swap

def listBoundary (a : List ℕ) : List ℕ →₀ ZMod 2 :=
  if a.length ≤ 1 then 0 else ∑ i ∈ Finset.range a.length, Finsupp.single (a.eraseIdx i) 1

def pairBoundary : VertexChain →ₗ[ZMod 2] VertexChain :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.mapDomain (fun a => (a, p.2)) (listBoundary p.1) +
      Finsupp.mapDomain (fun b => (p.1, b)) (listBoundary p.2)

def cone : VertexChain →ₗ[ZMod 2] VertexChain :=
  Finsupp.linearCombination (ZMod 2) fun p =>
    Finsupp.single (0 :: p.1, p.2) 1 +
      if p.1.length = 1 then Finsupp.single ([0], 0 :: p.2) 1 else 0

lemma face_single (j : ℕ) (a b : List ℕ) (r : ZMod 2) :
    face j (Finsupp.single (a, b) r) = Finsupp.single (a.map (shift j), b.map (shift j)) r :=
  Finsupp.mapDomain_single

lemma flip_single (a b : List ℕ) (r : ZMod 2) :
    flip (Finsupp.single (a, b) r) = Finsupp.single (b, a) r :=
  Finsupp.mapDomain_single

lemma pairBoundary_single (a b : List ℕ) :
    pairBoundary (Finsupp.single (a, b) 1) =
      Finsupp.mapDomain (fun a => (a, b)) (listBoundary a) +
        Finsupp.mapDomain (fun b => (a, b)) (listBoundary b) := by
  simp [pairBoundary]

lemma cone_single (a b : List ℕ) :
    cone (Finsupp.single (a, b) 1) = Finsupp.single (0 :: a, b) 1 +
      if a.length = 1 then Finsupp.single ([0], 0 :: b) 1 else 0 := by
  simp [cone]

lemma flip_flip (x : VertexChain) : flip (flip x) = x := by
  change Finsupp.mapDomain Prod.swap (Finsupp.mapDomain Prod.swap x) = x
  rw [← Finsupp.mapDomain_comp, Prod.swap_swap_eq, Finsupp.mapDomain_id]

lemma linear_ext_pair {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {f g : VertexChain →ₗ[ZMod 2] M}
    (h : ∀ a b, f (Finsupp.single (a, b) 1) = g (Finsupp.single (a, b) 1)) : f = g :=
  Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p.1 p.2)

lemma listBoundary_map (f : ℕ → ℕ) (a : List ℕ) :
    listBoundary (a.map f) = Finsupp.mapDomain (List.map f) (listBoundary a) := by
  unfold listBoundary
  rw [List.length_map]
  split_ifs with h
  · rw [Finsupp.mapDomain_zero]
  · rw [Finsupp.mapDomain_finsetSum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.mapDomain_single, List.eraseIdx_map]

lemma pairBoundary_face (j : ℕ) (x : VertexChain) :
    pairBoundary (face j x) = face j (pairBoundary x) := by
  refine LinearMap.congr_fun (show pairBoundary.comp (face j) = (face j).comp pairBoundary from
    linear_ext_pair fun a b => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, face_single, pairBoundary_single,
    pairBoundary_single, map_add, listBoundary_map, listBoundary_map]
  simp only [face, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

lemma pairBoundary_flip (x : VertexChain) : pairBoundary (flip x) = flip (pairBoundary x) := by
  refine LinearMap.congr_fun (show pairBoundary.comp flip = flip.comp pairBoundary from
    linear_ext_pair fun a b => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, flip_single, pairBoundary_single,
    pairBoundary_single, map_add, add_comm]
  simp only [flip, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  rfl

lemma face_flip (j : ℕ) (x : VertexChain) : face j (flip x) = flip (face j x) := by
  refine LinearMap.congr_fun (show (face j).comp flip = flip.comp (face j) from
    linear_ext_pair fun a b => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, flip_single, face_single, face_single,
    flip_single]

lemma cone_face (j : ℕ) (x : VertexChain) : cone (face (j + 1) x) = face (j + 1) (cone x) := by
  refine LinearMap.congr_fun (show cone.comp (face (j + 1)) = (face (j + 1)).comp cone from
    linear_ext_pair fun a b => ?_) x
  have h0 : shift (j + 1) 0 = 0 := ite_eq_left (Nat.succ_pos j)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, face_single, cone_single, cone_single, map_add,
    face_single, List.length_map, apply_ite (face (j + 1)), face_single, map_zero]
  simp only [List.map_cons, h0, List.map_nil]

lemma listBoundary_cons (v : ℕ) (a : List ℕ) (ha : 2 ≤ a.length) :
    listBoundary (v :: a) =
      Finsupp.single a 1 + Finsupp.mapDomain (v :: ·) (listBoundary a) := by
  unfold listBoundary
  rw [List.length_cons, ite_eq_right (by omega), ite_eq_right (by omega), Finset.sum_range_succ',
    Finsupp.mapDomain_finsetSum, add_comm]
  exact congrArg (Finsupp.single a 1 + ·) (Finset.sum_congr rfl fun i _ => by
    rw [Finsupp.mapDomain_single, List.eraseIdx_cons_succ])

lemma listBoundary_pair (v w : ℕ) :
    listBoundary [v, w] = Finsupp.single [w] 1 + Finsupp.single [v] 1 := by
  simp [listBoundary, Finset.sum_range_succ]

lemma listBoundary_singleton (v : ℕ) : listBoundary [v] = 0 := rfl

lemma cone_boundary_left (a b : List ℕ) (ha : 2 ≤ a.length) :
    cone (Finsupp.mapDomain (fun a => (a, b)) (listBoundary a)) =
      Finsupp.mapDomain (fun a => (0 :: a, b)) (listBoundary a) := by
  have h1 : cone (Finsupp.mapDomain (fun a => (a, b)) (listBoundary a)) =
      Finsupp.mapDomain (fun a => (0 :: a, b)) (listBoundary a) +
        ∑ i ∈ Finset.range a.length,
          if (a.eraseIdx i).length = 1 then Finsupp.single ([0], 0 :: b) 1 else 0 := by
    rw [listBoundary, ite_eq_right (by omega), Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_finsetSum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, cone_single]
  have h2 : (∑ i ∈ Finset.range a.length,
      if (a.eraseIdx i).length = 1 then Finsupp.single (([0] : List ℕ), 0 :: b) (1 : ZMod 2)
      else 0) = 0 := by
    rcases eq_or_lt_of_le ha with h | h
    · rw [← h, Finset.sum_range_succ, Finset.sum_range_one, ite_eq_left, ite_eq_left, two_eq_zero']
      · rw [List.length_eraseIdx_of_lt (by omega)]
        omega
      · rw [List.length_eraseIdx_of_lt (by omega)]
        omega
    · refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
      rw [List.length_eraseIdx_of_lt (Finset.mem_range.1 hi)]
      omega
  rw [h1, h2, add_zero]

lemma contraction_single (a b : List ℕ) (ha : a ≠ []) (hb : b ≠ [])
    (h : 3 ≤ a.length + b.length) :
    pairBoundary (cone (Finsupp.single (a, b) 1)) + cone (pairBoundary (Finsupp.single (a, b) 1)) =
      Finsupp.single (a, b) 1 := by
  have hbl : 0 < b.length := List.length_pos_iff.2 hb
  have h2 (y : List ℕ →₀ ZMod 2) : cone (Finsupp.mapDomain (fun b => (a, b)) y) =
      Finsupp.mapDomain (fun b => (0 :: a, b)) y +
        if a.length = 1 then Finsupp.mapDomain (fun b => ([0], 0 :: b)) y else 0 := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      simp only [Finsupp.mapDomain_add, map_add, hy, hz]
      split_ifs <;> abel
    | single c r =>
      rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one (a, c), map_smul, cone_single,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, smul_add,
        Finsupp.smul_single_one]
      split_ifs
      · rw [Finsupp.smul_single_one]
      · rw [smul_zero]
  have h3 (y : List ℕ →₀ ZMod 2) : pairBoundary (Finsupp.mapDomain (fun b => ([0], b)) y) =
      Finsupp.mapDomain (fun c => (([0] : List ℕ), c))
        (Finsupp.linearCombination (ZMod 2) listBoundary y) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [Finsupp.mapDomain_add, map_add, hy, hz]
    | single c r =>
      rw [Finsupp.mapDomain_single, ← Finsupp.smul_single_one ([0], c), map_smul,
        pairBoundary_single, listBoundary_singleton, Finsupp.mapDomain_zero, zero_add,
        Finsupp.linearCombination_single, Finsupp.mapDomain_smul]
  match a, ha, h with
  | [v], _, h =>
    have hb2 : 2 ≤ b.length := by
      simp only [List.length_singleton] at h
      omega
    rw [cone_single, pairBoundary_single, listBoundary_singleton, Finsupp.mapDomain_zero,
      zero_add, h2, ite_eq_left List.length_singleton, List.length_singleton, ite_eq_left rfl, map_add,
      pairBoundary_single, pairBoundary_single, listBoundary_pair, listBoundary_singleton,
      Finsupp.mapDomain_zero, zero_add, listBoundary_cons 0 b hb2, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
    change (Finsupp.single ([v], b) 1 + Finsupp.single ([0], b) 1 +
        Finsupp.mapDomain (fun c => ([0, v], c)) (listBoundary b) +
        (Finsupp.single ([0], b) 1 +
          Finsupp.mapDomain (fun c => ([0], 0 :: c)) (listBoundary b))) +
      (Finsupp.mapDomain (fun c => ([0, v], c)) (listBoundary b) +
        Finsupp.mapDomain (fun c => ([0], 0 :: c)) (listBoundary b)) = _
    have e1 := two_eq_zero' (Finsupp.single (([0] : List ℕ), b) (1 : ZMod 2))
    have e2 := two_eq_zero' (Finsupp.mapDomain (fun c => ([0, v], c)) (listBoundary b))
    have e3 := two_eq_zero'
      (Finsupp.mapDomain (fun c => (([0] : List ℕ), 0 :: c)) (listBoundary b))
    calc _ = Finsupp.single ([v], b) 1 +
          (Finsupp.single ([0], b) 1 + Finsupp.single ([0], b) 1) +
          (Finsupp.mapDomain (fun c => ([0, v], c)) (listBoundary b) +
            Finsupp.mapDomain (fun c => ([0, v], c)) (listBoundary b)) +
          (Finsupp.mapDomain (fun c => ([0], 0 :: c)) (listBoundary b) +
            Finsupp.mapDomain (fun c => ([0], 0 :: c)) (listBoundary b)) := by abel
      _ = _ := by rw [e1, e2, e3, add_zero, add_zero, add_zero]
  | v :: w :: l, _, _ =>
    have ha2 : 2 ≤ (v :: w :: l).length := by simp
    have ha1 : (v :: w :: l).length ≠ 1 := by simp
    rw [cone_single, ite_eq_right ha1, add_zero, pairBoundary_single, pairBoundary_single, map_add,
      cone_boundary_left _ _ ha2, h2, ite_eq_right ha1, add_zero, listBoundary_cons 0 _ ha2,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, ← Finsupp.mapDomain_comp]
    have e1 := two_eq_zero' (Finsupp.mapDomain (fun c => (0 :: c, b)) (listBoundary (v :: w :: l)))
    have e2 := two_eq_zero'
      (Finsupp.mapDomain (fun c => (0 :: v :: w :: l, c)) (listBoundary b))
    change Finsupp.single (v :: w :: l, b) 1 +
        Finsupp.mapDomain (fun c => (0 :: c, b)) (listBoundary (v :: w :: l)) +
        Finsupp.mapDomain (fun c => (0 :: v :: w :: l, c)) (listBoundary b) +
      (Finsupp.mapDomain (fun c => (0 :: c, b)) (listBoundary (v :: w :: l)) +
        Finsupp.mapDomain (fun c => (0 :: v :: w :: l, c)) (listBoundary b)) = _
    calc _ = Finsupp.single (v :: w :: l, b) 1 +
          (Finsupp.mapDomain (fun c => (0 :: c, b)) (listBoundary (v :: w :: l)) +
            Finsupp.mapDomain (fun c => (0 :: c, b)) (listBoundary (v :: w :: l))) +
          (Finsupp.mapDomain (fun c => (0 :: v :: w :: l, c)) (listBoundary b) +
            Finsupp.mapDomain (fun c => (0 :: v :: w :: l, c)) (listBoundary b)) := by abel
      _ = _ := by rw [e1, e2, add_zero, add_zero]

def admissible (n s : ℕ) : Set (List ℕ × List ℕ) :=
  {p | p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1.length + p.2.length = s ∧ (∀ v ∈ p.1, v ≤ n) ∧ ∀ v ∈ p.2, v ≤ n}

abbrev Admissible (n s : ℕ) : Submodule (ZMod 2) VertexChain :=
  Finsupp.supported (ZMod 2) (ZMod 2) (admissible n s)

lemma map_admissible {n s : ℕ} {M : Submodule (ZMod 2) VertexChain}
    (f : VertexChain →ₗ[ZMod 2] VertexChain)
    (h : ∀ p ∈ admissible n s, f (Finsupp.single p 1) ∈ M) {x : VertexChain}
    (hx : x ∈ Admissible n s) : f x ∈ M := by
  have : Admissible n s ≤ M.comap f := by
    rw [Admissible, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact h p hp
  exact this hx

lemma single_admissible {n s : ℕ} {p : List ℕ × List ℕ} (h : p ∈ admissible n s) :
    Finsupp.single p (1 : ZMod 2) ∈ Admissible n s :=
  Finsupp.single_mem_supported _ _ h

lemma face_admissible {n s : ℕ} (j : ℕ) {x : VertexChain} (hx : x ∈ Admissible n s) :
    face j x ∈ Admissible (n + 1) s := by
  refine map_admissible _ (fun p hp => ?_) hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [face_single]
  have hs (l : List ℕ) (hl : ∀ v ∈ l, v ≤ n) : ∀ v ∈ l.map (shift j), v ≤ n + 1 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have := hl w hw
    unfold shift
    split_ifs <;> omega
  exact single_admissible ⟨by simpa using h1, by simpa using h2, by simpa using h3, hs _ h4,
    hs _ h5⟩

lemma flip_admissible {n s : ℕ} {x : VertexChain} (hx : x ∈ Admissible n s) :
    flip x ∈ Admissible n s := by
  refine map_admissible _ (fun p hp => ?_) hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [flip_single]
  exact single_admissible ⟨h2, h1, (Nat.add_comm _ _).trans h3, h5, h4⟩

lemma cone_admissible {n s : ℕ} {x : VertexChain} (hx : x ∈ Admissible n s) :
    cone x ∈ Admissible n (s + 1) := by
  refine map_admissible _ (fun p hp => ?_) hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [cone_single]
  have h0 (l : List ℕ) (hl : ∀ v ∈ l, v ≤ n) : ∀ v ∈ 0 :: l, v ≤ n := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Nat.zero_le n
    · exact hl v hv
  refine add_mem (single_admissible ⟨List.cons_ne_nil _ _, h2,
    by simp only [List.length_cons]; omega, h0 _ h4, h5⟩) ?_
  split_ifs with h
  · exact single_admissible ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _,
      by simp only [List.length_cons, List.length_nil]; omega,
      h0 [] (by simp), h0 _ h5⟩
  · exact zero_mem _

lemma contraction {n s : ℕ} (hs : 3 ≤ s) {x : VertexChain} (hx : x ∈ Admissible n s) :
    pairBoundary (cone x) + cone (pairBoundary x) = x := by
  have h : pairBoundary (cone x) + cone (pairBoundary x) - x = 0 := by
    have := map_admissible (M := ⊥) (pairBoundary.comp cone + cone.comp pairBoundary -
      LinearMap.id) (fun p hp => ?_) hx
    · simpa using this
    obtain ⟨h1, h2, h3, -, -⟩ := hp
    rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.id_apply, sub_eq_zero]
    exact contraction_single p.1 p.2 h1 h2 (h3 ▸ hs)
  exact sub_eq_zero.1 h

def alexanderWhitney : ℕ → VertexChain
  | 0 => Finsupp.single ([0], [0]) 1
  | n + 1 => cone (face 0 (alexanderWhitney n))

def diagonal : ℕ → ℕ → VertexChain
  | 0 => alexanderWhitney
  | i + 1 => fun n => Nat.rec (motive := fun _ => VertexChain) 0
      (fun n x => cone ((∑ j ∈ Finset.range (n + 2), face j x) +
        (diagonal i (n + 1) + flip (diagonal i (n + 1))))) n

def faces (i : ℕ) : ℕ → VertexChain
  | 0 => 0
  | n + 1 => ∑ j ∈ Finset.range (n + 2), face j (diagonal i n)

def lower : ℕ → ℕ → VertexChain
  | 0 => fun _ => 0
  | i + 1 => fun n => diagonal i n + flip (diagonal i n)

lemma diagonal_succ_zero (i : ℕ) : diagonal (i + 1) 0 = 0 := rfl

lemma diagonal_succ_succ (i n : ℕ) :
    diagonal (i + 1) (n + 1) = cone (faces (i + 1) (n + 1) + lower (i + 1) (n + 1)) := rfl

lemma diagonal_admissible (i : ℕ) : ∀ n, diagonal i n ∈ Admissible n (n + i + 2) := by
  induction i with
  | zero =>
    intro n
    induction n with
    | zero => exact single_admissible ⟨by simp, by simp, rfl, by simp, by simp⟩
    | succ n ih => exact cone_admissible (face_admissible 0 ih)
  | succ i ih =>
    intro n
    induction n with
    | zero => exact zero_mem _
    | succ n ihn =>
      rw [diagonal_succ_succ]
      have e : n + 1 + (i + 1) + 2 = n + (i + 1) + 2 + 1 := by omega
      rw [e]
      refine cone_admissible (add_mem (Submodule.sum_mem _ fun j _ => face_admissible j ihn) ?_)
      have e' : n + (i + 1) + 2 = n + 1 + i + 2 := by omega
      rw [e']
      exact add_mem (ih (n + 1)) (flip_admissible (ih (n + 1)))

lemma sum_faces_faces (n : ℕ) (x : VertexChain) :
    ∑ j ∈ Finset.range (n + 2), ∑ l ∈ Finset.range (n + 1), face j (face l x) = 0 := by
  have h {j l : ℕ} (h : j ≤ l) : face j (face l x) = face (l + 1) (face j x) := by
    have e : (face j).comp (face l) = (face (l + 1)).comp (face j) := by
      refine linear_ext_pair fun a b => ?_
      have hm (c : List ℕ) : (c.map (shift l)).map (shift j) =
          (c.map (shift j)).map (shift (l + 1)) := by
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun v _ => shift_shift h v
      simp only [LinearMap.comp_apply, face_single, hm]
    exact LinearMap.congr_fun e x
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => if p.1 ≤ p.2 then (p.2 + 1, p.1) else (p.2, p.1 - 1))
    (fun p _ => ?_) (fun p _ _ => ?_) (fun p hp => ?_) (fun p _ => ?_)
  · split_ifs with hp
    · rw [← h hp, two_eq_zero']
    · have h' := h (j := p.2) (l := p.1 - 1) (by omega)
      rw [show p.1 - 1 + 1 = p.1 by omega] at h'
      rw [h', two_eq_zero']
  · split_ifs with hp <;> simp only [ne_eq, Prod.ext_iff] <;> omega
  · simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    split_ifs <;> constructor <;> dsimp only <;> omega
  · by_cases hp : p.1 ≤ p.2
    · rw [ite_eq_left hp, ite_eq_right (by dsimp only; omega)]
      exact Prod.ext rfl (Nat.add_sub_cancel _ _)
    · rw [ite_eq_right hp, ite_eq_left (by dsimp only; omega)]
      exact Prod.ext (by dsimp only; omega) rfl

lemma pairBoundary_alexanderWhitney (n : ℕ) :
    pairBoundary (alexanderWhitney n) = faces 0 n := by
  induction n with
  | zero =>
    change pairBoundary (Finsupp.single ([0], [0]) 1) = 0
    rw [pairBoundary_single, listBoundary_singleton, Finsupp.mapDomain_zero,
      Finsupp.mapDomain_zero, add_zero]
  | succ n ih =>
    cases n with
    | zero =>
      have e : alexanderWhitney 1 =
          Finsupp.single ([0, 1], [1]) 1 + Finsupp.single ([0], [0, 1]) 1 := by
        change cone (face 0 (Finsupp.single ([0], [0]) 1)) = _
        rw [face_single, cone_single]
        rfl
      have e' : faces 0 1 = Finsupp.single ([1], [1]) 1 + Finsupp.single ([0], [0]) 1 := by
        change ∑ j ∈ Finset.range 2, face j (Finsupp.single ([0], [0]) 1) = _
        rw [Finset.sum_range_succ, Finset.sum_range_one, face_single, face_single]
        rfl
      rw [e, e', map_add, pairBoundary_single, pairBoundary_single, listBoundary_pair,
        listBoundary_singleton, listBoundary_singleton]
      simp only [Finsupp.mapDomain_zero, add_zero, zero_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_single]
      have h2 := two_eq_zero' (Finsupp.single (([0] : List ℕ), ([1] : List ℕ)) (1 : ZMod 2))
      linear_combination (norm := module) h2
    | succ n =>
      have ha : face 0 (alexanderWhitney (n + 1)) ∈ Admissible (n + 2) (n + 3) :=
        face_admissible 0 (diagonal_admissible 0 (n + 1))
      have hc := contraction (by omega) ha
      change pairBoundary (alexanderWhitney (n + 2)) +
        cone (pairBoundary (face 0 (alexanderWhitney (n + 1)))) =
        face 0 (alexanderWhitney (n + 1)) at hc
      have hrest : cone (pairBoundary (face 0 (alexanderWhitney (n + 1)))) =
          ∑ j ∈ Finset.range (n + 2), face (j + 1) (alexanderWhitney (n + 1)) := by
        rw [pairBoundary_face, ih]
        change cone (face 0 (∑ j ∈ Finset.range (n + 2), face j (alexanderWhitney n))) = _
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : face 0 (face j (alexanderWhitney n)) =
            face (j + 1) (face 0 (alexanderWhitney n)) := by
          have e : (face 0).comp (face j) = (face (j + 1)).comp (face 0) := by
            refine linear_ext_pair fun a b => ?_
            have hm (c : List ℕ) : (c.map (shift j)).map (shift 0) =
                (c.map (shift 0)).map (shift (j + 1)) := by
              rw [List.map_map, List.map_map]
              exact List.map_congr_left fun v _ => shift_shift (Nat.zero_le j) v
            simp only [LinearMap.comp_apply, face_single, hm]
          exact LinearMap.congr_fun e _
        rw [e, cone_face]
        rfl
      rw [hrest] at hc
      change pairBoundary (alexanderWhitney (n + 2)) =
        ∑ j ∈ Finset.range (n + 3), face j (alexanderWhitney (n + 1))
      rw [Finset.sum_range_succ']
      have h2 := two_eq_zero'
        (∑ j ∈ Finset.range (n + 2), face (j + 1) (alexanderWhitney (n + 1)))
      calc pairBoundary (alexanderWhitney (n + 2))
          = pairBoundary (alexanderWhitney (n + 2)) +
              ((∑ j ∈ Finset.range (n + 2), face (j + 1) (alexanderWhitney (n + 1))) +
                ∑ j ∈ Finset.range (n + 2), face (j + 1) (alexanderWhitney (n + 1))) := by
            rw [h2, add_zero]
        _ = _ := by rw [← add_assoc, hc, add_comm]

lemma pairBoundary_diagonal (i : ℕ) :
    ∀ n, pairBoundary (diagonal i n) = faces i n + lower i n := by
  induction i with
  | zero => exact fun n => (pairBoundary_alexanderWhitney n).trans (add_zero _).symm
  | succ i ih =>
    intro n
    induction n with
    | zero =>
      change pairBoundary 0 = 0 + (diagonal i 0 + flip (diagonal i 0))
      cases i with
      | zero =>
        change pairBoundary 0 = 0 + (Finsupp.single ([0], [0]) 1 +
          flip (Finsupp.single ([0], [0]) 1))
        rw [flip_single, map_zero, two_eq_zero', add_zero]
      | succ i => rw [diagonal_succ_zero, map_zero, map_zero, add_zero, add_zero]
    | succ n ihn =>
      set X := faces (i + 1) (n + 1) + lower (i + 1) (n + 1) with hX
      have hmem : X ∈ Admissible (n + 1) (n + (i + 1) + 2) := by
        refine add_mem (Submodule.sum_mem _ fun j _ =>
          face_admissible j (diagonal_admissible (i + 1) n)) ?_
        have e' : n + (i + 1) + 2 = n + 1 + i + 2 := by omega
        rw [e']
        exact add_mem (diagonal_admissible i (n + 1))
          (flip_admissible (diagonal_admissible i (n + 1)))
      have hflip (y : VertexChain) : pairBoundary (y + flip y) =
          pairBoundary y + flip (pairBoundary y) := by
        rw [map_add, pairBoundary_flip]
      have hD : pairBoundary X = 0 := by
        have h1 : pairBoundary (faces (i + 1) (n + 1)) =
            ∑ j ∈ Finset.range (n + 2), face j (lower (i + 1) n) := by
          change pairBoundary (∑ j ∈ Finset.range (n + 2), face j (diagonal (i + 1) n)) = _
          rw [map_sum]
          simp only [pairBoundary_face, ihn, map_add]
          rw [Finset.sum_add_distrib]
          have h0 : ∑ j ∈ Finset.range (n + 2), face j (faces (i + 1) n) = 0 := by
            cases n with
            | zero => exact Finset.sum_eq_zero fun j _ => map_zero _
            | succ n =>
              change ∑ j ∈ Finset.range (n + 3), face j
                (∑ l ∈ Finset.range (n + 2), face l (diagonal (i + 1) n)) = 0
              simp only [map_sum]
              exact sum_faces_faces (n + 1) _
          rw [h0, zero_add]
        have h2 : pairBoundary (lower (i + 1) (n + 1)) =
            faces i (n + 1) + flip (faces i (n + 1)) := by
          change pairBoundary (diagonal i (n + 1) + flip (diagonal i (n + 1))) = _
          rw [hflip, ih (n + 1), map_add]
          have hl : lower i (n + 1) + flip (lower i (n + 1)) = 0 := by
            cases i with
            | zero =>
              change (0 : VertexChain) + flip 0 = 0
              rw [map_zero, add_zero]
            | succ i =>
              change diagonal i (n + 1) + flip (diagonal i (n + 1)) +
                flip (diagonal i (n + 1) + flip (diagonal i (n + 1))) = 0
              rw [map_add, flip_flip, add_comm (flip (diagonal i (n + 1))), two_eq_zero']
          rw [add_add_add_comm, hl, add_zero]
        have h3 : ∑ j ∈ Finset.range (n + 2), face j (lower (i + 1) n) =
            faces i (n + 1) + flip (faces i (n + 1)) := by
          change ∑ j ∈ Finset.range (n + 2), face j (diagonal i n + flip (diagonal i n)) =
            (∑ j ∈ Finset.range (n + 2), face j (diagonal i n)) +
              flip (∑ j ∈ Finset.range (n + 2), face j (diagonal i n))
          simp only [map_add, map_sum, face_flip, Finset.sum_add_distrib]
        rw [hX, map_add, h1, h2, h3, two_eq_zero']
      have hc := contraction (by omega) hmem
      rw [hD, map_zero, add_zero] at hc
      exact hc

end Novikov.HomotopySphere.OddSurgery.Wu
