module

public import Novikov.SerreClass.CHurewicz
public import Novikov.SphereSum

@[expose] public section

noncomputable section

open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup Novikov.Serre
open scoped Classical unitInterval

namespace Novikov

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def chainBoundaries (X : Type) [TopologicalSpace X] (N : ℕ) : Submodule ℚ (Chains ℚ X N) :=
  LinearMap.range (Chains.boundary ℚ N)

theorem sum_neg_one_pow_smul_const (x : X) (N : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V]
    (h : Chains ℚ X N →ₗ[ℚ] V) :
    ∑ j : Fin (N + 2), (-1 : ℚ) ^ j.val • h (Chains.generator (BasedSimplex.const x N).simplex) =
      h (Chains.boundary ℚ N (Chains.generator (BasedSimplex.const x (N + 1)).simplex)) := by
  rw [Chains.boundary_generator, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul h _ _).symm

theorem sphereChain_filling (x : X) (n : ℕ) (G : Fin (n + 4) → BasedSimplex x (n + 2))
    (W : SingularSimplex X (n + 3)) (hW : ∀ j, W.comp (facet j) = (G j).simplex) :
    ∑ j : Fin (n + 4), (-1 : ℚ) ^ j.val • sphereChain x (n + 2) (G j) ∈
      chainBoundaries X (n + 2) := by
  refine ⟨Chains.generator W - Chains.generator (BasedSimplex.const x (n + 3)).simplex, ?_⟩
  have e : Chains.boundary ℚ (n + 2) (Chains.generator W) =
      ∑ j : Fin (n + 4), (-1 : ℚ) ^ j.val • Chains.generator (G j).simplex := by
    rw [Chains.boundary_generator]
    exact Finset.sum_congr rfl fun j _ => by rw [hW j]
  have hc := sum_neg_one_pow_smul_const x (n + 2) (Chains ℚ X (n + 2)) LinearMap.id
  simp only [LinearMap.id_apply] at hc
  rw [map_sub, e, ← hc, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sphereChain, smul_sub]

def sphereClassChain (x : X) (n : ℕ) (f : BasedSimplex x (n + 2)) :
    Chains ℚ X (n + 2) ⧸ chainBoundaries X (n + 2) :=
  Submodule.Quotient.mk (sphereChain x (n + 2) f)

theorem sphereChain_const (x : X) (N : ℕ) : sphereChain x N (BasedSimplex.const x N) = 0 :=
  sub_self _

theorem sphereClassChain_homotopic (x : X) (n : ℕ) (f g : BasedSimplex x (n + 2))
    (h : f.homotopyClass = g.homotopyClass) :
    sphereClassChain x n f = sphereClassChain x n g := by
  let i : Fin (n + 3) := 0
  let v : Fin (n + 4) → BasedSimplex x (n + 2) :=
    fun j => if j = i.castSucc ∨ j = i.succ then f else BasedSimplex.const x (n + 2)
  let w : Fin (n + 4) → BasedSimplex x (n + 2) :=
    fun j => if j = i.castSucc then g else v j
  have hv : BasedSimplex.HasFilling v := BasedSimplex.Degeneracy.hasFilling_adjacent i f
  have hw : BasedSimplex.HasFilling w := by
    refine BasedSimplex.hasFilling_of_homotopic hv fun j => ?_
    by_cases hj : j = i.castSucc
    · simp only [v, w, hj, true_or, ite_true]
      exact h
    · simp only [w, ite_eq_right hj]
  obtain ⟨V, hV⟩ := hv
  obtain ⟨W, hW⟩ := hw
  have h₁ := sphereChain_filling x n v V hV
  have h₂ := sphereChain_filling x n w W hW
  have h₃ := (chainBoundaries X (n + 2)).sub_mem h₂ h₁
  rw [← Finset.sum_sub_distrib] at h₃
  rw [Finset.sum_eq_single i.castSucc] at h₃
  · have e₁ : w i.castSucc = g := ite_eq_left rfl
    have e₂ : v i.castSucc = f := ite_eq_left (Or.inl rfl)
    rw [e₁, e₂, ← smul_sub] at h₃
    have h₄ : sphereChain x (n + 2) g - sphereChain x (n + 2) f ∈ chainBoundaries X (n + 2) := by
      simpa only [i, Fin.castSucc_zero, Fin.val_zero, pow_zero, one_smul] using h₃
    exact ((Submodule.Quotient.eq _).mpr h₄).symm
  · intro j _ hj
    rw [show w j = v j from ite_eq_right hj, sub_self]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem exists_sum_filling (x : X) (n : ℕ) (a b : BasedSimplex x (n + 2)) :
    ∃ (c : BasedSimplex x (n + 2)) (W : SingularSimplex X (n + 3)),
      c.homotopyClass = a.homotopyClass + b.homotopyClass ∧
      ∀ j : Fin (n + 4), W.comp (facet j) =
        (if j = ⟨n + 1, by omega⟩ then a else if j = ⟨n + 2, by omega⟩ then c
          else if j = ⟨n + 3, by omega⟩ then b else BasedSimplex.const x (n + 2)).simplex := by
  let low : Fin (n + 4) := ⟨n + 1, by omega⟩
  let mid : Fin (n + 4) := ⟨n + 2, by omega⟩
  let high : Fin (n + 4) := ⟨n + 3, by omega⟩
  have lm : low ≠ mid := fun h => by
    have := congrArg Fin.val h
    simp only [low, mid] at this
    omega
  have hm : high ≠ mid := fun h => by
    have := congrArg Fin.val h
    simp only [high, mid] at this
    omega
  have hl : high ≠ low := fun h => by
    have := congrArg Fin.val h
    simp only [high, low] at this
    omega
  let F : Fin (n + 4) → BasedSimplex x (n + 2) := fun j =>
    if j = low then a else if j = high then b else BasedSimplex.const x (n + 2)
  have compat : ∀ j w, j ≠ mid → w ≠ mid → ∀ u v : Simplex (n + 2),
      facet j u = facet w v → (F j).simplex u = (F w).simplex v := by
    intro j w _ _ u v e
    by_cases h : j = w
    · subst h
      rw [(SimplexBoundary.isClosedEmbedding_facet j).injective e]
    · rw [(F j).boundary_eq u (SimplexBoundary.mem_boundary_of_overlap h e),
        (F w).boundary_eq v (SimplexBoundary.mem_boundary_of_overlap (Ne.symm h) e.symm)]
  obtain ⟨W, hW⟩ := SimplexBoundary.exists_horn_filler mid (fun j => (F j).simplex) compat
  have two : ∀ (p : Simplex (n + 3)) (j k : Fin (n + 4)), j ≠ k → p j = 0 → p k = 0 → j ≠ mid →
      W p = x := by
    intro p j k jk hj hk jm
    obtain ⟨u, hu⟩ := (SimplexBoundary.mem_range_facet p j).2 hj
    obtain ⟨l, hl'⟩ := Fin.exists_succAbove_eq (Ne.symm jk)
    have ub : u ∈ SimplexBoundary.boundary (n + 2) := by
      refine ⟨l, ?_⟩
      rw [← SimplexCone.facet_apply_succAbove j u l, hl', hu]
      exact hk
    rw [← hu]
    exact (DFunLike.congr_fun (hW j jm) u).trans ((F j).boundary_eq u ub)
  have double : ∀ (p : Simplex (n + 3)) (j k : Fin (n + 4)), j ≠ k → p j = 0 → p k = 0 →
      W p = x := by
    intro p j k jk hj hk
    by_cases h : j = mid
    · exact two p k j jk.symm hk hj fun e => jk (h.trans e.symm)
    · exact two p j k jk hj hk h
  let c : BasedSimplex x (n + 2) := ⟨W.comp (facet mid), fun u hu => by
    obtain ⟨l, hl'⟩ := hu
    refine double _ mid (mid.succAbove l) (Fin.succAbove_ne mid l).symm
      (SimplexCone.facet_apply_self mid u) ?_
    rw [SimplexCone.facet_apply_succAbove]
    exact hl'⟩
  let G : Fin (n + 4) → BasedSimplex x (n + 2) := fun j => if j = mid then c else F j
  have filling : ∀ j, W.comp (facet j) = (G j).simplex := by
    intro j
    by_cases h : j = mid
    · subst h
      simp only [G, ite_true]
      rfl
    · simp only [G, ite_eq_right h]
      exact hW j h
  have sum := BasedSimplex.alternating_sum_eq_zero x (n + 2) (by omega) G ⟨W, filling⟩
  have gl : G low = a := by simp only [G, F, ite_eq_right lm, ite_true]
  have gm : G mid = c := by simp only [G, ite_true]
  have gh : G high = b := by simp only [G, F, ite_eq_right hm, ite_eq_right hl, ite_true]
  have others : ∀ j ∈ (Finset.univ : Finset (Fin (n + 4))), j ∉ ({low, mid, high} : Finset _) →
      (-1 : ℤ) ^ j.val • (G j).homotopyClass = 0 := by
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have : G j = BasedSimplex.const x (n + 2) := by
      simp only [G, F, ite_eq_right hj.1, ite_eq_right hj.2.1, ite_eq_right hj.2.2]
    rw [this]
    exact smul_zero _
  have three : ∑ j ∈ ({low, mid, high} : Finset _), (-1 : ℤ) ^ j.val • (G j).homotopyClass = 0 :=
    (Finset.sum_subset (Finset.subset_univ _) others).trans sum
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨lm, hl.symm⟩),
    Finset.sum_insert (by
      rw [Finset.mem_singleton]
      exact hm.symm), Finset.sum_singleton, gl, gm, gh] at three
  have value : c.homotopyClass = a.homotopyClass + b.homotopyClass := by
    have e1 : (-1 : ℤ) ^ mid.val = -(-1 : ℤ) ^ low.val := by
      change (-1 : ℤ) ^ (n + 2) = -(-1 : ℤ) ^ (n + 1)
      rw [pow_succ _ (n + 1), mul_neg_one]
    have e2 : (-1 : ℤ) ^ high.val = (-1 : ℤ) ^ low.val := by
      change (-1 : ℤ) ^ (n + 3) = (-1 : ℤ) ^ (n + 1)
      rw [pow_succ _ (n + 2), pow_succ _ (n + 1), mul_neg_one, mul_neg_one, neg_neg]
    rw [e1, e2, neg_smul] at three
    have h : (-1 : ℤ) ^ low.val • (a.homotopyClass + b.homotopyClass - c.homotopyClass) = 0 := by
      rw [smul_sub, smul_add, ← three]
      abel
    have h' := congrArg (fun z => (-1 : ℤ) ^ low.val • z) h
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, smul_zero] at h'
    exact (sub_eq_zero.mp h').symm
  refine ⟨c, W, value, fun j => ?_⟩
  rw [filling j]
  change (G j).simplex = (if j = low then a else if j = mid then c
    else if j = high then b else BasedSimplex.const x (n + 2)).simplex
  by_cases hmid : j = mid
  · subst hmid
    rw [gm, ite_eq_right lm.symm, ite_eq_left rfl]
  · simp only [G, F, ite_eq_right hmid]

theorem sphereClassChain_add (x : X) (n : ℕ) (a b c : BasedSimplex x (n + 2))
    (h : c.homotopyClass = a.homotopyClass + b.homotopyClass) :
    sphereClassChain x n c = sphereClassChain x n a + sphereClassChain x n b := by
  obtain ⟨d, W, hd, hW⟩ := exists_sum_filling x n a b
  rw [sphereClassChain_homotopic x n c d (h.trans hd.symm)]
  let low : Fin (n + 4) := ⟨n + 1, by omega⟩
  let mid : Fin (n + 4) := ⟨n + 2, by omega⟩
  let high : Fin (n + 4) := ⟨n + 3, by omega⟩
  have lm : low ≠ mid := fun h => by
    have := congrArg Fin.val h
    simp only [low, mid] at this
    omega
  have hm : high ≠ mid := fun h => by
    have := congrArg Fin.val h
    simp only [high, mid] at this
    omega
  have hl : high ≠ low := fun h => by
    have := congrArg Fin.val h
    simp only [high, low] at this
    omega
  have hs := sphereChain_filling x n _ W hW
  rw [← Finset.sum_subset (Finset.subset_univ ({low, mid, high} : Finset (Fin (n + 4))))] at hs
  swap
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [ite_eq_right (show j ≠ ⟨n + 1, _⟩ from hj.1), ite_eq_right (show j ≠ ⟨n + 2, _⟩ from hj.2.1),
      ite_eq_right (show j ≠ ⟨n + 3, _⟩ from hj.2.2), sphereChain_const, smul_zero]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨lm, hl.symm⟩),
    Finset.sum_insert (by
      rw [Finset.mem_singleton]
      exact hm.symm), Finset.sum_singleton] at hs
  have el : (if low = ⟨n + 1, by omega⟩ then a else if low = ⟨n + 2, by omega⟩ then d
      else if low = ⟨n + 3, by omega⟩ then b else BasedSimplex.const x (n + 2)) = a := ite_eq_left rfl
  have em : (if mid = ⟨n + 1, by omega⟩ then a else if mid = ⟨n + 2, by omega⟩ then d
      else if mid = ⟨n + 3, by omega⟩ then b else BasedSimplex.const x (n + 2)) = d := by
    rw [ite_eq_right (show mid ≠ ⟨n + 1, _⟩ from lm.symm), ite_eq_left (show mid = ⟨n + 2, _⟩ from rfl)]
  have eh : (if high = ⟨n + 1, by omega⟩ then a else if high = ⟨n + 2, by omega⟩ then d
      else if high = ⟨n + 3, by omega⟩ then b else BasedSimplex.const x (n + 2)) = b := by
    rw [ite_eq_right (show high ≠ ⟨n + 1, _⟩ from hl), ite_eq_right (show high ≠ ⟨n + 2, _⟩ from hm),
      ite_eq_left (show high = ⟨n + 3, _⟩ from rfl)]
  rw [el, em, eh] at hs
  have h₁ := (chainBoundaries X (n + 2)).smul_mem ((-1 : ℚ) ^ (n + 1)) hs
  have s₁ : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have s₂ : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 2) = -1 := by
    rw [pow_succ (-1 : ℚ) (n + 1), ← mul_assoc, s₁, one_mul]
  have s₃ : (-1 : ℚ) ^ (n + 1) * (-1 : ℚ) ^ (n + 3) = 1 := by
    rw [pow_succ (-1 : ℚ) (n + 2), ← mul_assoc, s₂, neg_mul_neg, one_mul]
  change (-1 : ℚ) ^ (n + 1) • ((-1 : ℚ) ^ (n + 1) • sphereChain x (n + 2) a +
    ((-1 : ℚ) ^ (n + 2) • sphereChain x (n + 2) d +
      (-1 : ℚ) ^ (n + 3) • sphereChain x (n + 2) b)) ∈ chainBoundaries X (n + 2) at h₁
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, s₁, s₂, s₃, one_smul, one_smul,
    neg_one_smul] at h₁
  have h₂ : sphereChain x (n + 2) d -
      (sphereChain x (n + 2) a + sphereChain x (n + 2) b) ∈ chainBoundaries X (n + 2) := by
    have := (chainBoundaries X (n + 2)).neg_mem h₁
    convert this using 1
    abel
  exact (Submodule.Quotient.eq _).mpr h₂

def basedMap (f : C(X, Y)) (x : X) {N : ℕ} (a : BasedSimplex x N) : BasedSimplex (f x) N :=
  ⟨f.comp a.simplex, fun p hp => congrArg f (a.boundary_eq p hp)⟩

def sphereHom (x : X) (n : ℕ) :
    BasedSimplex.HomotopyClasses x (n + 2) →+ Chains ℚ X (n + 2) ⧸ chainBoundaries X (n + 2) :=
  AddMonoidHom.mk' (Quotient.lift (sphereClassChain x n)
    fun a b h => sphereClassChain_homotopic x n a b (Quotient.sound h)) fun p q => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    obtain ⟨c, hc⟩ := Quotient.exists_rep
      ((Quotient.mk _ a : BasedSimplex.HomotopyClasses x (n + 2)) + Quotient.mk _ b)
    rw [← hc]
    exact sphereClassChain_add x n a b c hc

def basedClassMap (f : C(X, Y)) (x : X) (n : ℕ) :
    BasedSimplex.HomotopyClasses x (n + 2) →+ BasedSimplex.HomotopyClasses (f x) (n + 2) :=
  AddMonoidHom.mk' (Quotient.map (basedMap f x) fun a b h =>
    h.map fun H => (H.compContinuousMap f)) fun p q => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q
    obtain ⟨c, W, hc, hW⟩ := exists_sum_filling x n a b
    rw [show (Quotient.mk _ a : BasedSimplex.HomotopyClasses x (n + 2)) + Quotient.mk _ b =
      c.homotopyClass from hc.symm]
    change (basedMap f x c).homotopyClass =
      (basedMap f x a).homotopyClass + (basedMap f x b).homotopyClass
    obtain ⟨d, V, hd, hV⟩ := exists_sum_filling (f x) n (basedMap f x a) (basedMap f x b)
    rw [← hd]
    let mid : Fin (n + 4) := ⟨n + 2, by omega⟩
    let G (e : BasedSimplex (f x) (n + 2)) (j : Fin (n + 4)) : BasedSimplex (f x) (n + 2) :=
      if j = ⟨n + 1, by omega⟩ then basedMap f x a else if j = ⟨n + 2, by omega⟩ then e
        else if j = ⟨n + 3, by omega⟩ then basedMap f x b else BasedSimplex.const (f x) (n + 2)
    have h₁ : BasedSimplex.HasFilling (G d) := ⟨V, hV⟩
    have h₂ : BasedSimplex.HasFilling (G (basedMap f x c)) := by
      refine ⟨f.comp W, fun j => ?_⟩
      refine (congrArg f.comp (hW j)).trans ?_
      simp only [G]
      split_ifs <;> rfl
    have gmid (e : BasedSimplex (f x) (n + 2)) : G e mid = e := by
      simp only [G]
      rw [ite_eq_right (show mid ≠ ⟨n + 1, by omega⟩ from fun h => by
        have := congrArg Fin.val h
        simp only [mid] at this
        omega), ite_eq_left (show mid = ⟨n + 2, by omega⟩ from rfl)]
    have gne (e e' : BasedSimplex (f x) (n + 2)) (j : Fin (n + 4)) (hj : j ≠ mid) : G e j = G e' j := by
      simp only [G, mid] at hj ⊢
      simp only [ite_eq_right hj]
    let κ : Fin (n + 4) → BasedSimplex.HomotopyClasses (f x) (n + 2) := fun j => (G d j).homotopyClass
    have key (e : BasedSimplex (f x) (n + 2)) (he : BasedSimplex.HasFilling (G e)) :
        BasedSimplex.ClassesFill (f x) (Function.update κ mid e.homotopyClass) := by
      refine ⟨G e, fun j => ?_, he⟩
      by_cases hj : j = mid
      · rw [hj, Function.update_self, gmid]
      · rw [Function.update_of_ne hj]
        exact congrArg BasedSimplex.homotopyClass (gne e d j hj)
    exact (BasedSimplex.exists_unique_filler (f x) κ mid).unique (key _ h₂) (key _ h₁)

theorem push_sphereChain (f : C(X, Y)) (x : X) (N : ℕ) (a : BasedSimplex x N) :
    Chains.push ℚ f N (sphereChain x N a) = sphereChain (f x) N (basedMap f x a) := by
  rw [sphereChain, sphereChain, map_sub, Chains.push_generator, Chains.push_generator]
  rfl

theorem exists_zsmul_eq_of_surjective_rationalHomology (f : C(X, Y)) (x : X) (r n : ℕ)
    (hr : 2 ≤ r) (hn : n + 3 < 2 * r) (hX : ∀ i < r, Hurewicz.Vanishes x i)
    (hY : ∀ i < r, Hurewicz.Vanishes (f x) i)
    (α : BasedSimplex (f x) (n + 2))
    (hH : ∃ c : Chains ℚ X (n + 2), Chains.boundary ℚ (n + 1) c = 0 ∧
      Chains.push ℚ f (n + 2) c - sphereChain (f x) (n + 2) α ∈ chainBoundaries Y (n + 2)) :
    ∃ M : ℤ, M ≠ 0 ∧ ∃ b : BasedSimplex.HomotopyClasses x (n + 2),
      basedClassMap f x n b = M • α.homotopyClass := by
  obtain ⟨c, hc, hcz⟩ := hH
  obtain ⟨d, w, hw⟩ := exists_sphere_cycle x r hr hX (n + 1) (by omega) c hc
  obtain ⟨M, hM, m, hm⟩ : ∃ M : ℤ, M ≠ 0 ∧ ∃ m : BasedSimplex x (n + 2) →₀ ℤ,
      ∀ g, ((m g : ℤ) : ℚ) = (M : ℚ) * d g := by
    have h (e : BasedSimplex x (n + 2) →₀ ℚ) : ∃ M : ℤ, M ≠ 0 ∧
        ∃ m : BasedSimplex x (n + 2) →₀ ℤ, ∀ g, ((m g : ℤ) : ℚ) = (M : ℚ) * e g := by
      induction e using Finsupp.induction_linear with
      | zero => exact ⟨1, one_ne_zero, 0, fun _ => by simp⟩
      | add p q hp hq =>
        obtain ⟨M, hM, a, ha⟩ := hp
        obtain ⟨N, hN, b, hb⟩ := hq
        refine ⟨M * N, mul_ne_zero hM hN, N • a + M • b, fun g => ?_⟩
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
          ha, hb]
        ring
      | single s q =>
        refine ⟨q.den, by exact_mod_cast q.den_nz, Finsupp.single s q.num, fun g => ?_⟩
        by_cases h : s = g
        · subst h
          rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          exact_mod_cast (mul_comm q q.den ▸ Rat.mul_den_eq_num q).symm
        · rw [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h, Int.cast_zero, mul_zero]
    exact h d
  let γ : BasedSimplex.HomotopyClasses x (n + 2) := m.sum fun g k => k • g.homotopyClass
  let δ := M • (α.homotopyClass : BasedSimplex.HomotopyClasses (f x) (n + 2)) - basedClassMap f x n γ
  let H := sphereHom (f x) n
  let Q := (chainBoundaries Y (n + 2)).mkQ
  have hγ : H (basedClassMap f x n γ) = Q (Chains.push ℚ f (n + 2) ((M : ℚ) •
      Finsupp.linearCombination ℚ (sphereChain x (n + 2)) d)) := by
    have e : (M : ℚ) • Finsupp.linearCombination ℚ (sphereChain x (n + 2)) d =
        m.sum fun g k => (k : ℚ) • sphereChain x (n + 2) g := by
      have hmd : m.mapRange (fun k : ℤ => (k : ℚ)) Int.cast_zero = (M : ℚ) • d :=
        Finsupp.ext fun g => by
          rw [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, hm]
      rw [← map_smul, ← hmd, Finsupp.linearCombination_apply]
      exact Finsupp.sum_mapRange_index fun _ => zero_smul ℚ _
    rw [e]
    change H (basedClassMap f x n (m.sum fun g k => k • g.homotopyClass)) =
      Q (Chains.push ℚ f (n + 2) (m.sum fun g k => (k : ℚ) • sphereChain x (n + 2) g))
    rw [map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun g _ => ?_
    rw [map_zsmul, map_zsmul]
    change m g • Q (sphereChain (f x) (n + 2) (basedMap f x g)) =
      Q (Chains.push ℚ f (n + 2) ((m g : ℚ) • sphereChain x (n + 2) g))
    rw [map_smul, push_sphereChain, map_smul, Int.cast_smul_eq_zsmul]
  have hδ : H δ = 0 := by
    have hα : H α.homotopyClass = Q (sphereChain (f x) (n + 2) α) := rfl
    have h₁ : Q (Chains.push ℚ f (n + 2) (Finsupp.linearCombination ℚ (sphereChain x (n + 2)) d)) =
        Q (sphereChain (f x) (n + 2) α) := by
      have h₂ : Q (Chains.push ℚ f (n + 2) c) = Q (sphereChain (f x) (n + 2) α) :=
        (Submodule.Quotient.eq _).mpr hcz
      rw [← h₂]
      change Submodule.Quotient.mk (p := chainBoundaries Y (n + 2)) _ = Submodule.Quotient.mk _
      refine ((Submodule.Quotient.eq (chainBoundaries Y (n + 2))).mpr
        (LinearMap.mem_range.mpr ⟨Chains.push ℚ f (n + 3) w, ?_⟩)).symm
      rw [← map_sub, hw, Chains.push_boundary]
    change H (M • α.homotopyClass - basedClassMap f x n γ) = 0
    rw [map_sub, map_zsmul, hα, hγ, map_smul, map_smul, h₁, Int.cast_smul_eq_zsmul, sub_self]
  obtain ⟨β, hβ⟩ := Quotient.exists_rep δ
  have hbd : sphereChain (f x) (n + 2) β ∈ chainBoundaries Y (n + 2) := by
    have h : H β.homotopyClass = 0 := (congrArg H hβ).trans hδ
    exact (Submodule.Quotient.mk_eq_zero _).mp h
  obtain ⟨w', hw'⟩ := hbd
  obtain ⟨k, hk, hkβ⟩ := sphere_torsion_of_boundary (f x) r stableExactness hr hY n hn β w' hw'
  refine ⟨k * M, mul_ne_zero hk hM, k • γ, ?_⟩
  have h₀ : k • δ = 0 := (congrArg (k • ·) hβ).symm.trans hkβ
  change k • (M • α.homotopyClass - basedClassMap f x n γ) = 0 at h₀
  rw [smul_sub, sub_eq_zero] at h₀
  rw [map_zsmul, mul_smul]
  exact h₀.symm

end Novikov
