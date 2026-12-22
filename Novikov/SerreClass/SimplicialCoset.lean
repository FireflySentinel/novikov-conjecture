module

public import Novikov.StableSmoothing.Fibration

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.Serre.Coset

variable {G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}}

def pull {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) : G.obj (op ⦋b⦌) →* G.obj (op ⦋a⦌) := (G.map f.op).hom

theorem pull_pull {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (x : G.obj (op ⦋c⦌)) :
    pull f (pull g x) = pull (f ≫ g) x := by
  unfold pull
  rw [op_comp, G.map_comp]
  rfl

theorem pull_id {a : ℕ} (x : G.obj (op ⦋a⦌)) : pull (𝟙 ⦋a⦌) x = x := by
  unfold pull
  rw [op_id, G.map_id]
  rfl

abbrev d {m : ℕ} (i : Fin (m + 2)) : G.obj (op ⦋m + 1⦌) →* G.obj (op ⦋m⦌) :=
  pull (SimplexCategory.δ i)

abbrev s {m : ℕ} (i : Fin (m + 1)) : G.obj (op ⦋m⦌) →* G.obj (op ⦋m + 1⦌) :=
  pull (SimplexCategory.σ i)

theorem d_d {m : ℕ} {i j : Fin (m + 2)} (h : i ≤ j) (x : G.obj (op ⦋m + 2⦌)) :
    d i (d j.succ x) = d j (d i.castSucc x) := by
  rw [pull_pull, pull_pull, SimplexCategory.δ_comp_δ h]

theorem d_s_of_le {m : ℕ} {i : Fin (m + 2)} {j : Fin (m + 1)} (h : i ≤ j.castSucc)
    (x : G.obj (op ⦋m + 1⦌)) : d i.castSucc (s j.succ x) = s j (d i x) := by
  rw [pull_pull, pull_pull, SimplexCategory.δ_comp_σ_of_le h]

theorem d_s_self {m : ℕ} (i : Fin (m + 1)) (x : G.obj (op ⦋m⦌)) : d i.castSucc (s i x) = x := by
  rw [pull_pull, SimplexCategory.δ_comp_σ_self, pull_id]

theorem d_s_succ {m : ℕ} (i : Fin (m + 1)) (x : G.obj (op ⦋m⦌)) : d i.succ (s i x) = x := by
  rw [pull_pull, SimplexCategory.δ_comp_σ_succ, pull_id]

theorem d_s_of_gt {m : ℕ} {i : Fin (m + 2)} {j : Fin (m + 1)} (h : j.castSucc < i)
    (x : G.obj (op ⦋m + 1⦌)) : d i.succ (s j.castSucc x) = s j (d i x) := by
  rw [pull_pull, pull_pull, SimplexCategory.δ_comp_σ_of_gt h]

structure SubS (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) where
  S : ∀ n : ℕ, Subgroup (G.obj (op ⦋n⦌))
  closed : ∀ {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (x : G.obj (op ⦋b⦌)), x ∈ S b → pull f x ∈ S a

instance : LE (SubS G) := ⟨fun K L => ∀ n, K.S n ≤ L.S n⟩

theorem moore_fill (H : SubS G) (m : ℕ) (k : Fin (m + 3)) (Q : Fin (m + 3) → Prop) (hk : ¬Q k)
    (z : Fin (m + 3) → G.obj (op ⦋m + 1⦌)) (hz : ∀ i, Q i → z i ∈ H.S (m + 1))
    (compat : ∀ i j : Fin (m + 2), i ≤ j → Q i.castSucc → Q j.succ →
      d i (z j.succ) = d j (z i.castSucc)) :
    ∃ x ∈ H.S (m + 2), ∀ i, Q i → d i x = z i := by
  have low : ∀ t : ℕ, t ≤ k.val → ∃ x ∈ H.S (m + 2), ∀ i : Fin (m + 3), Q i → i.val < t →
      d i x = z i := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨1, one_mem _, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨x, hx, faces⟩ := ih (by omega)
      have htm : t < m + 2 := by have := k.isLt; omega
      let t' : Fin (m + 2) := ⟨t, htm⟩
      by_cases hQ : Q t'.castSucc
      swap
      · refine ⟨x, hx, fun i hi h => ?_⟩
        refine faces i hi (lt_of_le_of_ne (by omega) fun e => hQ ?_)
        have : i = t'.castSucc := Fin.ext e
        exact this ▸ hi
      let w := (d t'.castSucc x)⁻¹ * z t'.castSucc
      have hw : w ∈ H.S (m + 1) := mul_mem (inv_mem (H.closed _ _ hx)) (hz _ hQ)
      refine ⟨x * s t' w, mul_mem hx (H.closed _ _ hw), fun i hi h => ?_⟩
      by_cases he : i.val = t
      · have : i = t'.castSucc := Fin.ext he
        subst this
        rw [map_mul, d_s_self]
        exact mul_inv_cancel_left _ _
      have hit : i.val < t := by omega
      have t0 : 0 < t := by omega
      let j : Fin (m + 2) := ⟨t - 1, by omega⟩
      let i' : Fin (m + 2) := ⟨i.val, by omega⟩
      have e1 : j.succ = t'.castSucc := Fin.ext (by change t - 1 + 1 = t; omega)
      have e2 : i'.castSucc = i := Fin.ext rfl
      have hij : i' ≤ j := by
        change i.val ≤ t - 1
        omega
      have dw : d i' w = 1 := by
        have c := compat i' j hij (e2.symm ▸ hi) (e1.symm ▸ hQ)
        rw [e1, e2] at c
        have dd := d_d (i := i') (j := j) hij x
        rw [e1, e2, faces i hi hit] at dd
        change d i' ((d t'.castSucc x)⁻¹ * z t'.castSucc) = 1
        rw [map_mul, map_inv, dd, c, inv_mul_cancel]
      let j0 : Fin (m + 1) := ⟨t - 1, by omega⟩
      have e3 : j0.succ = t' := Fin.ext (by change t - 1 + 1 = t; omega)
      have le : i' ≤ j0.castSucc := by
        change i.val ≤ t - 1
        omega
      have ds := d_s_of_le (i := i') (j := j0) le w
      rw [e3, e2, dw, map_one] at ds
      rw [map_mul, ds, mul_one]
      exact faces i hi hit
  have high : ∀ t : ℕ, k.val + t ≤ m + 2 → ∃ x ∈ H.S (m + 2), ∀ i : Fin (m + 3), Q i →
      (i.val < k.val ∨ m + 2 - t < i.val) → d i x = z i := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨x, hx, faces⟩ := low k.val le_rfl
      refine ⟨x, hx, fun i hi h => faces i hi ?_⟩
      have := i.isLt
      omega
    | succ t ih =>
      intro ht
      obtain ⟨x, hx, faces⟩ := ih (by omega)
      let u : Fin (m + 3) := ⟨m + 2 - t, by omega⟩
      by_cases hQ : Q u
      swap
      · refine ⟨x, hx, fun i hi h => faces i hi ?_⟩
        rcases h with h | h
        · exact Or.inl h
        refine Or.inr (lt_of_le_of_ne (by omega) fun e => hQ ?_)
        have : i = u := Fin.ext e.symm
        exact this ▸ hi
      have uk : k.val < u.val := by
        change k.val < m + 2 - t
        omega
      let u' : Fin (m + 2) := ⟨m + 1 - t, by omega⟩
      have eu : u'.succ = u := Fin.ext (by change m + 1 - t + 1 = m + 2 - t; omega)
      let w := (d u x)⁻¹ * z u
      have hw : w ∈ H.S (m + 1) := mul_mem (inv_mem (H.closed _ _ hx)) (hz _ hQ)
      refine ⟨x * s u' w, mul_mem hx (H.closed _ _ hw), fun i hi h => ?_⟩
      by_cases he : i = u
      · subst he
        have ds := d_s_succ u' w
        rw [eu] at ds
        rw [map_mul, ds]
        exact mul_inv_cancel_left _ _
      have cases : i.val < k.val ∨ u.val < i.val := by
        rcases h with h | h
        · exact Or.inl h
        refine Or.inr (lt_of_le_of_ne ?_ fun e => he (Fin.ext e.symm))
        change m + 2 - t ≤ i.val
        omega
      have old : d i x = z i := by
        refine faces i hi ?_
        rcases cases with c | c
        · exact Or.inl c
        · exact Or.inr c
      rcases cases with c | c
      · have iu : i.val < u.val := by omega
        have iu' : i.val < m + 2 - t := iu
        let i' : Fin (m + 2) := ⟨i.val, by omega⟩
        have e2 : i'.castSucc = i := Fin.ext rfl
        have hij : i' ≤ u' := by
          change i.val ≤ m + 1 - t
          omega
        have dw : d i' w = 1 := by
          have cp := compat i' u' hij (e2.symm ▸ hi) (eu.symm ▸ hQ)
          rw [eu, e2] at cp
          have dd := d_d (i := i') (j := u') hij x
          rw [eu, e2, old] at dd
          change d i' ((d u x)⁻¹ * z u) = 1
          rw [map_mul, map_inv, dd, cp, inv_mul_cancel]
        have um : 0 < m + 1 - t := by omega
        let j0 : Fin (m + 1) := ⟨m - t, by omega⟩
        have e3 : j0.succ = u' := Fin.ext (by change m - t + 1 = m + 1 - t; omega)
        have le : i' ≤ j0.castSucc := by
          change i.val ≤ m - t
          omega
        have ds := d_s_of_le (i := i') (j := j0) le w
        rw [e3, e2, dw, map_one] at ds
        rw [map_mul, ds, mul_one, old]
      · have ci : m + 2 - t < i.val := c
        have := i.isLt
        have tm : m + 1 - t < m + 1 := by omega
        let j0 : Fin (m + 1) := ⟨m + 1 - t, tm⟩
        have e3 : j0.castSucc = u' := Fin.ext rfl
        let i' : Fin (m + 2) := ⟨i.val - 1, by omega⟩
        have e2 : i'.succ = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
        have gt : j0.castSucc < i' := by
          change m + 1 - t < i.val - 1
          omega
        have uj : u ≤ i'.castSucc := by
          change m + 2 - t ≤ i.val - 1
          omega
        have ule : u'.succ ≤ i'.castSucc := eu ▸ uj
        have uile : u' ≤ i' := by
          change m + 1 - t ≤ i.val - 1
          omega
        have dw : d i' w = 1 := by
          let a : Fin (m + 2) := ⟨m + 2 - t, by omega⟩
          have ea : a.castSucc = u := Fin.ext rfl
          have ai : a ≤ i' := by
            change m + 2 - t ≤ i.val - 1
            omega
          have cp := compat a i' ai (ea.symm ▸ hQ) (e2.symm ▸ hi)
          rw [ea, e2] at cp
          have dd := d_d (i := a) (j := i') ai x
          rw [ea, e2, old] at dd
          change d i' ((d u x)⁻¹ * z u) = 1
          rw [map_mul, map_inv, ← dd, cp, inv_mul_cancel]
        have ds := d_s_of_gt (i := i') (j := j0) gt w
        rw [e3, e2, dw, map_one] at ds
        rw [map_mul, ds, mul_one, old]
  obtain ⟨x, hx, faces⟩ := high (m + 2 - k.val) (by have := k.isLt; omega)
  refine ⟨x, hx, fun i hi => faces i hi ?_⟩
  have : i.val ≠ k.val := fun e => hk ((Fin.ext e : i = k) ▸ hi)
  have := k.isLt
  omega

end Novikov.Serre.Coset
