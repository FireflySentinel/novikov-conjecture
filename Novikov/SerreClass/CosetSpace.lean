module

public import Novikov.SerreClass.SimplicialCoset

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.Serre.Coset

variable {G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}}

def restrictPull (K : SubS G) {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) : K.S b →* K.S a :=
  ((pull (G := G) f).comp (K.S b).subtype).codRestrict (K.S a) fun x => K.closed f x.1 x.2

theorem restrictPull_rel (K L : SubS G) {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (x y : K.S b)
    (h : QuotientGroup.leftRel ((L.S b).subgroupOf (K.S b)) x y) :
    QuotientGroup.leftRel ((L.S a).subgroupOf (K.S a)) (restrictPull K f x) (restrictPull K f y) := by
  rw [QuotientGroup.leftRel_apply] at h ⊢
  change (pull f x.1)⁻¹ * pull f y.1 ∈ L.S a
  rw [← map_inv, ← map_mul]
  exact L.closed f _ h

def cos (K L : SubS G) : SSet.{0} where
  obj n := K.S n.unop.len ⧸ (L.S n.unop.len).subgroupOf (K.S n.unop.len)
  map θ := TypeCat.ofHom (Quotient.map' (restrictPull K θ.unop) (restrictPull_rel K L θ.unop))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      refine congrArg QuotientGroup.mk (Subtype.ext ?_)
      exact pull_id a.1
  map_comp {n m l} θ φ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      refine congrArg QuotientGroup.mk (Subtype.ext ?_)
      exact (pull_pull φ.unop θ.unop a.1).symm

variable {K L M : SubS G}

def pt (K L : SubS G) (n : ℕ) : (cos K L) _⦋n⦌ := (QuotientGroup.mk (1 : K.S n))

def mk (K L : SubS G) {n : ℕ} (g : G.obj (op ⦋n⦌)) (hg : g ∈ K.S n) : (cos K L) _⦋n⦌ :=
  (QuotientGroup.mk (⟨g, hg⟩ : K.S n))

theorem mk_surjective {n : ℕ} (x : (cos K L) _⦋n⦌) : ∃ g, ∃ hg : g ∈ K.S n, x = mk K L g hg := by
  induction x using Quotient.inductionOn' with
  | h a => exact ⟨a.1, a.2, rfl⟩

theorem mk_eq_mk {n : ℕ} {g g' : G.obj (op ⦋n⦌)} (hg : g ∈ K.S n) (hg' : g' ∈ K.S n) :
    mk K L g hg = mk K L g' hg' ↔ g⁻¹ * g' ∈ L.S n :=
  QuotientGroup.eq

theorem mk_eq_pt {n : ℕ} {g : G.obj (op ⦋n⦌)} (hg : g ∈ K.S n) (h : g ∈ L.S n) :
    mk K L g hg = pt K L n := by
  refine QuotientGroup.eq.mpr ?_
  change g⁻¹ * 1 ∈ L.S n
  rw [mul_one]
  exact inv_mem h

theorem map_mk {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : G.obj (op ⦋b⦌)) (hg : g ∈ K.S b) :
    (cos K L).map f.op (mk K L g hg) = mk K L (pull f g) (K.closed f g hg) :=
  rfl

theorem δ_mk {n : ℕ} (i : Fin (n + 2)) (g : G.obj (op ⦋n + 1⦌)) (hg : g ∈ K.S (n + 1)) :
    (cos K L).δ i (mk K L g hg) = mk K L (d i g) (K.closed _ g hg) :=
  rfl

theorem δ_pt {n : ℕ} (i : Fin (n + 2)) : (cos K L).δ i (pt K L (n + 1)) = pt K L n := by
  refine congrArg QuotientGroup.mk (Subtype.ext ?_)
  change d i (1 : G.obj (op ⦋n + 1⦌)) = 1
  exact map_one _

theorem coset_fill (hL : L ≤ K) (m : ℕ) (k : Fin (m + 3)) (y : Fin (m + 3) → G.obj (op ⦋m + 1⦌))
    (hy : ∀ i, i ≠ k → y i ∈ K.S (m + 1))
    (compat : ∀ i j : Fin (m + 2), i ≤ j → i.castSucc ≠ k → j.succ ≠ k →
      (d i (y j.succ))⁻¹ * d j (y i.castSucc) ∈ L.S m) :
    ∃ x ∈ K.S (m + 2), ∀ i, i ≠ k → (d i x)⁻¹ * y i ∈ L.S (m + 1) := by
  have adjust : ∀ t : ℕ, t ≤ m + 3 → ∃ z : Fin (m + 3) → G.obj (op ⦋m + 1⦌),
      (∀ i, i ≠ k → z i ∈ K.S (m + 1)) ∧ (∀ i, i ≠ k → (z i)⁻¹ * y i ∈ L.S (m + 1)) ∧
      ∀ i j : Fin (m + 2), i ≤ j → i.castSucc ≠ k → j.succ ≠ k → j.val + 1 < t →
        d i (z j.succ) = d j (z i.castSucc) := by
    intro t
    induction t with
    | zero =>
      refine fun _ => ⟨y, hy, fun i _ => ?_, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      rw [inv_mul_cancel]
      exact one_mem _
    | succ t ih =>
      intro ht
      obtain ⟨z, zK, zL, zc⟩ := ih (by omega)
      let T : Fin (m + 3) := ⟨t, by omega⟩
      have keep : T = k → ∀ i j : Fin (m + 2), i ≤ j → i.castSucc ≠ k → j.succ ≠ k →
          j.val + 1 < t + 1 → d i (z j.succ) = d j (z i.castSucc) := by
        intro e i j hij hi hj h
        refine zc i j hij hi hj (lt_of_le_of_ne (by omega) fun c => hj ?_)
        rw [← e]
        exact Fin.ext c
      by_cases hT : T = k
      · exact ⟨z, zK, zL, keep hT⟩
      have zTK := zK T hT
      have cmem : ∀ (i : Fin (m + 2)), i.val < t → i.castSucc ≠ k → ∀ (p : Fin (m + 2)),
          p.val + 1 = t → (d i (z T))⁻¹ * d p (z i.castSucc) ∈ L.S m := by
        intro i hi hik p hp
        have hij : i ≤ p := by
          change i.val ≤ p.val
          omega
        have ep : p.succ = T := Fin.ext hp
        have c := compat i p hij hik (ep.symm ▸ hT)
        have l1 := zL T hT
        have l2 := zL i.castSucc hik
        have a1 : (d i (z T))⁻¹ * d i (y T) ∈ L.S m := by
          rw [← map_inv, ← map_mul]
          exact L.closed _ _ l1
        have a2 : (d p (z i.castSucc))⁻¹ * d p (y i.castSucc) ∈ L.S m := by
          rw [← map_inv, ← map_mul]
          exact L.closed _ _ l2
        rw [ep] at c
        have e : (d i (z T))⁻¹ * d p (z i.castSucc) =
            ((d i (z T))⁻¹ * d i (y T)) * ((d i (y T))⁻¹ * d p (y i.castSucc)) *
              ((d p (z i.castSucc))⁻¹ * d p (y i.castSucc))⁻¹ := by group
        rw [e]
        exact mul_mem (mul_mem a1 c) (inv_mem a2)
      have fill : ∃ h ∈ L.S (m + 1), ∀ i : Fin (m + 2), i.val < t → i.castSucc ≠ k →
          ∀ p : Fin (m + 2), p.val + 1 = t → d i h = (d i (z T))⁻¹ * d p (z i.castSucc) := by
        by_cases t0 : t = 0
        · exact ⟨1, one_mem _, fun i hi => absurd hi (by omega)⟩
        let p0 : Fin (m + 2) := ⟨t - 1, by omega⟩
        have hp0 : p0.val + 1 = t := by
          change t - 1 + 1 = t
          omega
        have peq : ∀ p : Fin (m + 2), p.val + 1 = t → p = p0 := fun p hp =>
          Fin.ext (by change p.val = t - 1; omega)
        cases m with
        | zero =>
          by_cases ex : ∃ i : Fin 2, i.val < t ∧ i.castSucc ≠ k
          swap
          · exact ⟨1, one_mem _, fun i hi hik => absurd ⟨i, hi, hik⟩ ex⟩
          obtain ⟨i, hi, hik⟩ := ex
          have uniq : ∀ i' : Fin 2, i'.val < t → i'.castSucc ≠ k → i' = i := by
            intro i' hi' hik'
            by_contra ne
            have v : i'.val ≠ i.val := fun e => ne (Fin.ext e)
            have := i'.isLt
            have := i.isLt
            have : t = 2 := by
              have : t < 3 := by
                have h1 : t ≤ 2 := by omega
                omega
              omega
            have kv : k.val = 2 := by
              have a : i.val ≠ k.val := fun e => hik (Fin.ext e)
              have b : i'.val ≠ k.val := fun e => hik' (Fin.ext e)
              have := k.isLt
              omega
            exact hT (Fin.ext (by change t = k.val; omega))
          let c := (d i (z T))⁻¹ * d p0 (z i.castSucc)
          have cL : c ∈ L.S 0 := cmem i hi hik p0 hp0
          refine ⟨s 0 c, L.closed _ _ cL, fun i' hi' hik' p hp => ?_⟩
          rw [peq p hp]
          obtain rfl := uniq i' hi' hik'
          fin_cases i'
          · exact d_s_self (0 : Fin 1) c
          · exact d_s_succ (0 : Fin 1) c
        | succ m =>
          let k' : Fin (m + 3) := if h : t < m + 3 then ⟨t, h⟩ else
            ⟨k.val % (m + 3), Nat.mod_lt _ (by omega)⟩
          have hk' : ¬(k'.val < t ∧ k'.castSucc ≠ k) := by
            rintro ⟨a, b⟩
            simp only [k'] at a b
            split_ifs at a b with h
            · exact lt_irrefl _ a
            have : t = m + 3 := by
              have : t ≠ m + 4 := by
                intro e
                have := T.isLt
                change t < m + 4 at this
                omega
              omega
            have kl : k.val < m + 3 := by
              have := k.isLt
              have : k.val ≠ t := fun e => hT (Fin.ext e.symm)
              omega
            exact b (Fin.ext (Nat.mod_eq_of_lt kl))
          obtain ⟨h, hL', faces⟩ := moore_fill L m k' (fun i => i.val < t ∧ i.castSucc ≠ k) hk'
            (fun i => (d i (z T))⁻¹ * d p0 (z i.castSucc))
            (fun i hi => cmem i hi.1 hi.2 p0 hp0)
            (fun i j hij hi hj => by
              have jt : j.val + 1 < t := hj.1
              have ij : i.val ≤ j.val := hij
              let pm : Fin (m + 2) := ⟨t - 2, by
                have h1 : t < m + 4 := T.isLt
                omega⟩
              have p0e : p0 = pm.succ := Fin.ext (by change t - 1 = t - 2 + 1; omega)
              have ipm : i ≤ pm := by
                change i.val ≤ t - 2
                omega
              have jpm : j ≤ pm := by
                change j.val ≤ t - 2
                omega
              have jk : j.castSucc.succ ≠ k := by
                rw [Fin.succ_castSucc]
                exact hj.2
              have c := zc i.castSucc j.castSucc hij hi.2 jk (by change j.val + 1 < t; exact jt)
              rw [Fin.succ_castSucc] at c
              change d i ((d j.succ (z T))⁻¹ * d p0 (z j.succ.castSucc)) =
                d j ((d i.castSucc (z T))⁻¹ * d p0 (z i.castSucc.castSucc))
              rw [map_mul, map_mul, map_inv, map_inv, d_d hij (z T), p0e,
                d_d ipm (z j.succ.castSucc), c, d_d jpm (z i.castSucc.castSucc)])
          exact ⟨h, hL', fun i hi hik p hp => by rw [faces i ⟨hi, hik⟩, peq p hp]⟩
      obtain ⟨h, hLm, faces⟩ := fill
      let z' := Function.update z T (z T * h)
      have z'T : z' T = z T * h := Function.update_self _ _ _
      have z'o : ∀ i, i ≠ T → z' i = z i := fun i hi => Function.update_of_ne hi _ _
      refine ⟨z', fun i hi => ?_, fun i hi => ?_, fun i j hij hi hj hlt => ?_⟩
      · by_cases e : i = T
        · rw [e, z'T]
          exact mul_mem zTK (hL _ hLm)
        · rw [z'o i e]
          exact zK i hi
      · by_cases e : i = T
        · rw [e, z'T, mul_inv_rev, mul_assoc]
          exact mul_mem (inv_mem hLm) (zL T hT)
        · rw [z'o i e]
          exact zL i hi
      have iv : i.val ≤ j.val := hij
      have iT : i.castSucc ≠ T := fun e => by
        have : i.val = t := congrArg Fin.val e
        omega
      rw [z'o _ iT]
      by_cases e : j.succ = T
      · have jt : j.val + 1 = t := congrArg Fin.val e
        have it : i.val < t := by omega
        rw [e, z'T, map_mul, faces i it hi j jt, mul_inv_cancel_left]
      · rw [z'o _ e]
        refine zc i j hij hi hj (lt_of_le_of_ne (by omega) fun c => e (Fin.ext c))
  obtain ⟨z, zK, zL, zc⟩ := adjust (m + 3) le_rfl
  obtain ⟨x, xK, faces⟩ := moore_fill K m k (fun i => i ≠ k) (fun h => h rfl) z zK
    (fun i j hij hi hj => zc i j hij hi hj (by have := j.isLt; omega))
  exact ⟨x, xK, fun i hi => by rw [faces i hi]; exact zL i hi⟩

end Novikov.Serre.Coset
