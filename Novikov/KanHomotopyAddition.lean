module

public import Mathlib

@[expose] public section

noncomputable section

namespace Novikov

universe u

def hornRow {S : Type u} (r : ℕ) (f : ℕ → ℕ → S) (k : ℕ) : Fin (r+2) → S :=
  fun i => if i.val < k then f i.val k else f k (i.val+1)

structure HornSystem (r : ℕ) (S : Type u) where
  base : S
  Fills : (Fin (r+2) → S) → Prop
  fills_base : Fills (fun _ => base)
  exists_fills : ∀ (j : Fin (r+2)) (t : Fin (r+2) → S), ∃ a, Fills (Function.update t j a)
  fills_row : ∀ (f : ℕ → ℕ → S) (k₀ : ℕ), k₀ ≤ r+2 →
    (∀ k, k ≤ r+2 → k ≠ k₀ → Fills (hornRow r f k)) → Fills (hornRow r f k₀)

namespace HornSystem

variable {r : ℕ} {S : Type u} (H : HornSystem r S)

def tri (j : ℕ) (a b c : S) : Fin (r+2) → S :=
  fun i => if i.val = j then a else if i.val = j+1 then b else if i.val = j+2 then c else H.base

def quad (j : ℕ) (a b c e : S) : Fin (r+2) → S :=
  fun i => if i.val = j then a else if i.val = j+1 then b else if i.val = j+2 then c
    else if i.val = j+3 then e else H.base

def Q (j : ℕ) (a b c : S) : Prop := H.Fills (H.tri j a b c)

theorem tri_base (j : ℕ) : H.tri j H.base H.base H.base = fun _ => H.base := by
  funext i
  simp only [tri,ite_self]

theorem Q_base (j : ℕ) : H.Q j H.base H.base H.base := by
  unfold Q
  rw [tri_base]
  exact H.fills_base

theorem exists_left (j : ℕ) (hj : j+3 ≤ r+2) (b c : S) : ∃ a, H.Q j a b c := by
  obtain ⟨a,ha⟩ := H.exists_fills ⟨j,by omega⟩ (H.tri j H.base b c)
  refine ⟨a,?_⟩
  have he : Function.update (H.tri j H.base b c) ⟨j,by omega⟩ a = H.tri j a b c := by
    funext i
    simp only [Function.update_apply,tri,Fin.ext_iff]
    split_ifs <;> rfl
  unfold Q
  rwa [he] at ha

theorem exists_mid (j : ℕ) (hj : j+3 ≤ r+2) (a c : S) : ∃ b, H.Q j a b c := by
  obtain ⟨b,hb⟩ := H.exists_fills ⟨j+1,by omega⟩ (H.tri j a H.base c)
  refine ⟨b,?_⟩
  have he : Function.update (H.tri j a H.base c) ⟨j+1,by omega⟩ b = H.tri j a b c := by
    funext i
    simp only [Function.update_apply,tri,Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  unfold Q
  rwa [he] at hb

theorem exists_right (j : ℕ) (hj : j+3 ≤ r+2) (a b : S) : ∃ c, H.Q j a b c := by
  obtain ⟨c,hc⟩ := H.exists_fills ⟨j+2,by omega⟩ (H.tri j a b H.base)
  refine ⟨c,?_⟩
  have he : Function.update (H.tri j a b H.base) ⟨j+2,by omega⟩ c = H.tri j a b c := by
    funext i
    simp only [Function.update_apply,tri,Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  unfold Q
  rwa [he] at hc

def shiftLabel (j : ℕ) (T : ℕ → ℕ → S) (p q : ℕ) : S :=
  if j ≤ p then T (p-j) (q-j) else H.base

theorem hornRow_shiftLabel_base (j N : ℕ) (T : ℕ → ℕ → S) (hT : ∀ a b, N ≤ b → T a b = H.base)
    (k : ℕ) (hk : k < j ∨ j+N ≤ k) : hornRow r (H.shiftLabel j T) k = fun _ => H.base := by
  funext i
  unfold hornRow shiftLabel
  by_cases h1 : i.val < k
  · rw [ite_eq_left h1]
    by_cases h2 : j ≤ i.val
    · rw [ite_eq_left h2]
      exact hT _ _ (by omega)
    · rw [ite_eq_right h2]
  · rw [ite_eq_right h1]
    by_cases h2 : j ≤ k
    · rw [ite_eq_left h2]
      exact hT _ _ (by omega)
    · rw [ite_eq_right h2]

theorem hornRow_shiftLabel (j m : ℕ) (T : ℕ → ℕ → S) (v : ℕ → S)
    (hv : ∀ d, (if d < m then T d m else T m (d+1)) = v d) (u : Fin (r+2) → S)
    (h0 : ∀ i : Fin (r+2), i.val < j → u i = H.base)
    (h1 : ∀ (i : Fin (r+2)) (d : ℕ), i.val = j+d → u i = v d) :
    hornRow r (H.shiftLabel j T) (j+m) = u := by
  funext i
  unfold hornRow shiftLabel
  by_cases hi : i.val < j
  · rw [h0 i hi,ite_eq_left (show i.val < j+m by omega),ite_eq_right (show ¬j ≤ i.val by omega)]
  obtain ⟨d,hd⟩ : ∃ d, i.val = j+d := ⟨i.val-j,by omega⟩
  rw [h1 i d hd,← hv d,hd]
  by_cases hdm : d < m
  · rw [ite_eq_left hdm,ite_eq_left (show j+d < j+m by omega),ite_eq_left (Nat.le_add_right j d),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  · rw [ite_eq_right hdm,ite_eq_right (show ¬j+d < j+m by omega),ite_eq_left (Nat.le_add_right j m),
      Nat.add_sub_cancel_left,show j+d+1-j = d+1 by omega]

def triVec (a b c : S) : ℕ → S
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => H.base

theorem tri_below (j : ℕ) (a b c : S) (i : Fin (r+2)) (hi : i.val < j) :
    H.tri j a b c i = H.base := by
  unfold tri
  rw [ite_eq_right (show ¬i.val = j by omega),ite_eq_right (show ¬i.val = j+1 by omega),
    ite_eq_right (show ¬i.val = j+2 by omega)]

theorem tri_off (j : ℕ) (a b c : S) (i : Fin (r+2)) (d : ℕ) (h : i.val = j+d) :
    H.tri j a b c i = H.triVec a b c d := by
  unfold tri
  rw [h]
  rcases d with _|_|_|d <;> split_ifs <;> first | rfl | (exfalso; omega)

def tetTable (v01 v02 v03 v12 v13 v23 : S) : ℕ → ℕ → S
  | 0, 1 => v01
  | 0, 2 => v02
  | 0, 3 => v03
  | 1, 2 => v12
  | 1, 3 => v13
  | 2, 3 => v23
  | _, _ => H.base

theorem tetTable_base (v01 v02 v03 v12 v13 v23 : S) (a b : ℕ) (hb : 4 ≤ b) :
    H.tetTable v01 v02 v03 v12 v13 v23 a b = H.base := by
  obtain ⟨c,rfl⟩ : ∃ c, b = c+4 := ⟨b-4,by omega⟩
  rcases a with _|_|_|a <;> rfl

def tetLabel (j : ℕ) (v01 v02 v03 v12 v13 v23 : S) : ℕ → ℕ → S :=
  H.shiftLabel j (H.tetTable v01 v02 v03 v12 v13 v23)

theorem tetLabel_row (j : ℕ) (v01 v02 v03 v12 v13 v23 : S) (k : ℕ) :
    hornRow r (H.tetLabel j v01 v02 v03 v12 v13 v23) k =
      if k = j then H.tri j v01 v02 v03 else if k = j+1 then H.tri j v01 v12 v13
      else if k = j+2 then H.tri j v02 v12 v23 else if k = j+3 then H.tri j v03 v13 v23
      else fun _ => H.base := by
  unfold tetLabel
  by_cases hk : k < j ∨ j+4 ≤ k
  · rw [H.hornRow_shiftLabel_base j 4 _ (H.tetTable_base v01 v02 v03 v12 v13 v23) k hk]
    split_ifs <;> first | rfl | (exfalso; omega)
  have row : ∀ (m : ℕ) (a b c : S),
      (∀ d, (if d < m then H.tetTable v01 v02 v03 v12 v13 v23 d m
        else H.tetTable v01 v02 v03 v12 v13 v23 m (d+1)) = H.triVec a b c d) →
      hornRow r (H.shiftLabel j (H.tetTable v01 v02 v03 v12 v13 v23)) (j+m) = H.tri j a b c :=
    fun m a b c hv => H.hornRow_shiftLabel j m _ _ hv _ (H.tri_below j a b c) (H.tri_off j a b c)
  by_cases h0 : k = j
  · rw [ite_eq_left h0,h0]
    exact row 0 _ _ _ (fun d => by rcases d with _|_|_|d <;> rfl)
  by_cases h1 : k = j+1
  · rw [ite_eq_right h0,ite_eq_left h1,h1]
    exact row 1 _ _ _ (fun d => by rcases d with _|_|_|d <;> rfl)
  by_cases h2 : k = j+2
  · rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2,h2]
    exact row 2 _ _ _ (fun d => by rcases d with _|_|_|d <;> rfl)
  have h3 : k = j+3 := by omega
  rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,h3]
  exact row 3 _ _ _ (fun d => by rcases d with _|_|_|d <;> rfl)

theorem tet (j : ℕ) (hj : j+3 ≤ r+2) (v01 v02 v03 v12 v13 v23 : S) :
    (H.Q j v01 v12 v13 → H.Q j v02 v12 v23 → H.Q j v03 v13 v23 → H.Q j v01 v02 v03) ∧
    (H.Q j v01 v02 v03 → H.Q j v02 v12 v23 → H.Q j v03 v13 v23 → H.Q j v01 v12 v13) ∧
    (H.Q j v01 v02 v03 → H.Q j v01 v12 v13 → H.Q j v03 v13 v23 → H.Q j v02 v12 v23) ∧
    (H.Q j v01 v02 v03 → H.Q j v01 v12 v13 → H.Q j v02 v12 v23 → H.Q j v03 v13 v23) := by
  have key := H.tetLabel_row j v01 v02 v03 v12 v13 v23
  refine ⟨fun h1 h2 h3 => ?_,fun h0 h2 h3 => ?_,fun h0 h1 h3 => ?_,fun h0 h1 h2 => ?_⟩
  · have h := H.fills_row (H.tetLabel j v01 v02 v03 v12 v13 v23) j (by omega) (fun k _ hne => by
      rw [key k]
      split_ifs <;> first | exact h1 | exact h2 | exact h3 | exact H.fills_base | (exfalso; omega))
    rw [key j,ite_eq_left rfl] at h
    exact h
  · have h := H.fills_row (H.tetLabel j v01 v02 v03 v12 v13 v23) (j+1) (by omega)
      (fun k _ hne => by
      rw [key k]
      split_ifs <;> first | exact h0 | exact h2 | exact h3 | exact H.fills_base)
    rw [key (j+1),ite_eq_right (by omega),ite_eq_left rfl] at h
    exact h
  · have h := H.fills_row (H.tetLabel j v01 v02 v03 v12 v13 v23) (j+2) (by omega)
      (fun k _ hne => by
      rw [key k]
      split_ifs <;> first | exact h0 | exact h1 | exact h3 | exact H.fills_base)
    rw [key (j+2),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl] at h
    exact h
  · have h := H.fills_row (H.tetLabel j v01 v02 v03 v12 v13 v23) (j+3) (by omega)
      (fun k _ hne => by
      rw [key k]
      split_ifs <;> first | exact h0 | exact h1 | exact h2 | exact H.fills_base)
    rw [key (j+3),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left rfl] at h
    exact h

theorem Q_congr_mid_zero (j : ℕ) (hj : j+3 ≤ r+2) {a b : S} (h : H.Q j a b H.base) (c : S) :
    H.Q j c a H.base ↔ H.Q j c b H.base := by
  have t := H.tet j hj c a H.base b H.base H.base
  exact ⟨fun h0 => t.2.1 h0 h (H.Q_base j),fun h1 => t.1 h1 h (H.Q_base j)⟩

theorem rel_refl (j : ℕ) (hj : j+3 ≤ r+2) (a : S) : H.Q j a a H.base := by
  obtain ⟨b,hb⟩ := H.exists_mid j hj a H.base
  exact (H.Q_congr_mid_zero j hj hb a).mpr hb

theorem rel_symm (j : ℕ) (hj : j+3 ≤ r+2) {a b : S} (h : H.Q j a b H.base) :
    H.Q j b a H.base :=
  (H.Q_congr_mid_zero j hj h b).mpr (H.rel_refl j hj b)

theorem rel_trans (j : ℕ) (hj : j+3 ≤ r+2) {a b c : S} (h : H.Q j a b H.base)
    (h' : H.Q j b c H.base) : H.Q j a c H.base :=
  (H.Q_congr_mid_zero j hj h' a).mp h

theorem Q_congr_mid_right (j : ℕ) (hj : j+3 ≤ r+2) {b b' c c' : S} (hb : H.Q j b b' H.base)
    (hc : H.Q j c c' H.base) (a : S) : H.Q j a b c ↔ H.Q j a b' c' := by
  have t := H.tet j hj a b c b' c' H.base
  exact ⟨fun h0 => t.2.1 h0 hb hc,fun h1 => t.1 h1 hb hc⟩

theorem Q_mid_unique (j : ℕ) (hj : j+3 ≤ r+2) {a b b' c : S} (h : H.Q j a b c)
    (h' : H.Q j a b' c) : H.Q j b b' H.base :=
  (H.tet j hj a b c b' c H.base).2.2.1 h h' (H.rel_refl j hj c)

theorem Q_congr_left (j : ℕ) (hj : j+3 ≤ r+2) {a a' b c : S} (ha : H.Q j a a' H.base)
    (h : H.Q j a b c) : H.Q j a' b c := by
  obtain ⟨x13,h13⟩ := H.exists_mid j hj H.base c
  obtain ⟨x01,h01⟩ := H.exists_left j hj b x13
  have h0 : H.Q j x01 a H.base := (H.tet j hj x01 a H.base b x13 c).1 h01 h h13
  have h0' : H.Q j x01 a' H.base := (H.Q_congr_mid_zero j hj ha x01).mp h0
  exact (H.tet j hj x01 a' H.base b x13 c).2.2.1 h0' h01 h13

def relSetoid (j : ℕ) (hj : j+3 ≤ r+2) : Setoid S :=
  ⟨fun a b => H.Q j a b H.base,
    ⟨H.rel_refl j hj,fun h => H.rel_symm j hj h,fun h h' => H.rel_trans j hj h h'⟩⟩

def mulRep (j : ℕ) (hj : j+3 ≤ r+2) (a c : S) : S := (H.exists_mid j hj a c).choose

theorem mulRep_spec (j : ℕ) (hj : j+3 ≤ r+2) (a c : S) : H.Q j a (H.mulRep j hj a c) c :=
  (H.exists_mid j hj a c).choose_spec

def invRep (j : ℕ) (hj : j+3 ≤ r+2) (a : S) : S := (H.exists_right j hj a H.base).choose

theorem invRep_spec (j : ℕ) (hj : j+3 ≤ r+2) (a : S) : H.Q j a H.base (H.invRep j hj a) :=
  (H.exists_right j hj a H.base).choose_spec

def classMul (j : ℕ) (hj : j+3 ≤ r+2) :
    Quotient (H.relSetoid j hj) → Quotient (H.relSetoid j hj) → Quotient (H.relSetoid j hj) :=
  Quotient.lift₂ (fun a c => Quotient.mk (H.relSetoid j hj) (H.mulRep j hj a c))
    (fun a c a' c' ha hc => by
      apply Quotient.sound
      have h1 : H.Q j a' (H.mulRep j hj a c) c :=
        H.Q_congr_left j hj ha (H.mulRep_spec j hj a c)
      have h2 : H.Q j a' (H.mulRep j hj a c) c' :=
        (H.Q_congr_mid_right j hj (H.rel_refl j hj _) hc a').mp h1
      exact H.Q_mid_unique j hj h2 (H.mulRep_spec j hj a' c'))

def classInv (j : ℕ) (hj : j+3 ≤ r+2) :
    Quotient (H.relSetoid j hj) → Quotient (H.relSetoid j hj) :=
  fun x => Quotient.mk (H.relSetoid j hj) (H.invRep j hj x.out)

theorem classMul_eq_iff (j : ℕ) (hj : j+3 ≤ r+2) (a b c : S) :
    H.classMul j hj (Quotient.mk (H.relSetoid j hj) a) (Quotient.mk (H.relSetoid j hj) c) =
      Quotient.mk (H.relSetoid j hj) b ↔ H.Q j a b c := by
  constructor
  · intro h
    have h' : H.Q j (H.mulRep j hj a c) b H.base := Quotient.exact h
    exact (H.Q_congr_mid_right j hj h' (H.rel_refl j hj c) a).mp (H.mulRep_spec j hj a c)
  · intro h
    exact Quotient.sound (H.Q_mid_unique j hj (H.mulRep_spec j hj a c) h)

@[reducible]
def classGroup (j : ℕ) (hj : j+3 ≤ r+2) : Group (Quotient (H.relSetoid j hj)) :=
  letI : Mul (Quotient (H.relSetoid j hj)) := ⟨H.classMul j hj⟩
  letI : One (Quotient (H.relSetoid j hj)) := ⟨Quotient.mk (H.relSetoid j hj) H.base⟩
  letI : Inv (Quotient (H.relSetoid j hj)) := ⟨H.classInv j hj⟩
  Group.ofRightAxioms
    (fun x y w => by
      induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ c =>
      induction w using Quotient.inductionOn with | _ e =>
      obtain ⟨b,hb⟩ := H.exists_mid j hj a c
      obtain ⟨f,hf⟩ := H.exists_mid j hj c e
      obtain ⟨g,hg⟩ := H.exists_mid j hj b e
      have h1 : H.Q j a g f := (H.tet j hj a b c g f e).2.1 hb hg hf
      change H.classMul j hj (H.classMul j hj (Quotient.mk _ a) (Quotient.mk _ c))
          (Quotient.mk _ e) =
        H.classMul j hj (Quotient.mk _ a) (H.classMul j hj (Quotient.mk _ c) (Quotient.mk _ e))
      rw [(H.classMul_eq_iff j hj a b c).mpr hb,(H.classMul_eq_iff j hj b g e).mpr hg,
        (H.classMul_eq_iff j hj c f e).mpr hf,(H.classMul_eq_iff j hj a g f).mpr h1])
    (fun x => by
      induction x using Quotient.inductionOn with | _ a =>
      exact (H.classMul_eq_iff j hj a a H.base).mpr (H.rel_refl j hj a))
    (fun x => by
      have h := (H.classMul_eq_iff j hj x.out H.base (H.invRep j hj x.out)).mpr
        (H.invRep_spec j hj x.out)
      rw [Quotient.out_eq] at h
      exact h)

theorem Q_base_left (j : ℕ) (hj : j+3 ≤ r+2) (a : S) : H.Q j H.base a a := by
  let := H.classGroup j hj
  apply (H.classMul_eq_iff j hj H.base a a).mp
  exact one_mul (Quotient.mk (H.relSetoid j hj) a)

theorem quad_eq_tri (j : ℕ) (a b c : S) : H.quad j a b c H.base = H.tri j a b c := by
  funext i
  simp only [quad,tri]
  split_ifs <;> rfl

theorem quad_eq_tri_succ (j : ℕ) (a b c : S) : H.quad j H.base a b c = H.tri (j+1) a b c := by
  funext i
  simp only [quad,tri]
  split_ifs <;> first | rfl | (exfalso; omega)

def quadVec (a b c e : S) : ℕ → S
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => e
  | _ => H.base

theorem quad_below (j : ℕ) (a b c e : S) (i : Fin (r+2)) (hi : i.val < j) :
    H.quad j a b c e i = H.base := by
  unfold quad
  rw [ite_eq_right (show ¬i.val = j by omega),ite_eq_right (show ¬i.val = j+1 by omega),
    ite_eq_right (show ¬i.val = j+2 by omega),ite_eq_right (show ¬i.val = j+3 by omega)]

theorem quad_off (j : ℕ) (a b c e : S) (i : Fin (r+2)) (d : ℕ) (h : i.val = j+d) :
    H.quad j a b c e i = H.quadVec a b c e d := by
  unfold quad
  rw [h]
  rcases d with _|_|_|_|d <;> split_ifs <;> first | rfl | (exfalso; omega)

def pentaTable (v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 : S) : ℕ → ℕ → S
  | 0, 1 => v01
  | 0, 2 => v02
  | 0, 3 => v03
  | 0, 4 => v04
  | 1, 2 => v12
  | 1, 3 => v13
  | 1, 4 => v14
  | 2, 3 => v23
  | 2, 4 => v24
  | 3, 4 => v34
  | _, _ => H.base

theorem pentaTable_base (v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 : S) (a b : ℕ) (hb : 5 ≤ b) :
    H.pentaTable v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 a b = H.base := by
  obtain ⟨c,rfl⟩ : ∃ c, b = c+5 := ⟨b-5,by omega⟩
  rcases a with _|_|_|_|a <;> rfl

def pentaLabel (j : ℕ) (v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 : S) : ℕ → ℕ → S :=
  H.shiftLabel j (H.pentaTable v01 v02 v03 v04 v12 v13 v14 v23 v24 v34)

theorem pentaLabel_row (j : ℕ) (v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 : S) (k : ℕ) :
    hornRow r (H.pentaLabel j v01 v02 v03 v04 v12 v13 v14 v23 v24 v34) k =
      if k = j then H.quad j v01 v02 v03 v04 else if k = j+1 then H.quad j v01 v12 v13 v14
      else if k = j+2 then H.quad j v02 v12 v23 v24 else if k = j+3 then H.quad j v03 v13 v23 v34
      else if k = j+4 then H.quad j v04 v14 v24 v34 else fun _ => H.base := by
  unfold pentaLabel
  by_cases hk : k < j ∨ j+5 ≤ k
  · rw [H.hornRow_shiftLabel_base j 5 _
      (H.pentaTable_base v01 v02 v03 v04 v12 v13 v14 v23 v24 v34) k hk]
    split_ifs <;> first | rfl | (exfalso; omega)
  have row : ∀ (m : ℕ) (a b c e : S),
      (∀ d, (if d < m then H.pentaTable v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 d m
        else H.pentaTable v01 v02 v03 v04 v12 v13 v14 v23 v24 v34 m (d+1)) = H.quadVec a b c e d) →
      hornRow r (H.shiftLabel j (H.pentaTable v01 v02 v03 v04 v12 v13 v14 v23 v24 v34)) (j+m) =
        H.quad j a b c e :=
    fun m a b c e hv =>
      H.hornRow_shiftLabel j m _ _ hv _ (H.quad_below j a b c e) (H.quad_off j a b c e)
  by_cases h0 : k = j
  · rw [ite_eq_left h0,h0]
    exact row 0 _ _ _ _ (fun d => by rcases d with _|_|_|_|d <;> rfl)
  by_cases h1 : k = j+1
  · rw [ite_eq_right h0,ite_eq_left h1,h1]
    exact row 1 _ _ _ _ (fun d => by rcases d with _|_|_|_|d <;> rfl)
  by_cases h2 : k = j+2
  · rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left h2,h2]
    exact row 2 _ _ _ _ (fun d => by rcases d with _|_|_|_|d <;> rfl)
  by_cases h3 : k = j+3
  · rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3,h3]
    exact row 3 _ _ _ _ (fun d => by rcases d with _|_|_|_|d <;> rfl)
  have h4 : k = j+4 := by omega
  rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4,h4]
  exact row 4 _ _ _ _ (fun d => by rcases d with _|_|_|_|d <;> rfl)

theorem Q_succ_iff (j : ℕ) (hj : j+4 ≤ r+2) (a b c : S) : H.Q (j+1) a b c ↔ H.Q j c b a := by
  have key := H.pentaLabel_row j H.base H.base c c a b c a H.base H.base
  have h0 : H.Fills (H.quad j H.base H.base c c) := by
    rw [quad_eq_tri_succ]
    exact H.Q_base_left (j+1) (by omega) c
  have h2 : H.Fills (H.quad j H.base a a H.base) := by
    rw [quad_eq_tri]
    exact H.Q_base_left j (by omega) a
  have h4 : H.Fills (H.quad j c c H.base H.base) := by
    rw [quad_eq_tri]
    exact H.rel_refl j (by omega) c
  constructor
  · intro h
    have h1 : H.Fills (H.quad j H.base a b c) := by
      rw [quad_eq_tri_succ]
      exact h
    have g := H.fills_row (H.pentaLabel j H.base H.base c c a b c a H.base H.base) (j+3) (by omega)
      (fun k _ hne => by
        rw [key k]
        split_ifs <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact H.fills_base)
    rw [key (j+3),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,
      quad_eq_tri] at g
    exact g
  · intro h
    have h3 : H.Fills (H.quad j c b a H.base) := by
      rw [quad_eq_tri]
      exact h
    have g := H.fills_row (H.pentaLabel j H.base H.base c c a b c a H.base H.base) (j+1) (by omega)
      (fun k _ hne => by
        rw [key k]
        split_ifs <;> first | exact h0 | exact h2 | exact h3 | exact h4 | exact H.fills_base)
    rw [key (j+1),ite_eq_right (by omega),ite_eq_left rfl,quad_eq_tri_succ] at g
    exact g

theorem fills_quad (hr : 2 ≤ r) (t0 t1 t2 t3 y w : S) (hy : H.Q 0 y H.base t0)
    (hw : H.Q 0 y w t1) (h2 : H.Q 1 w t2 t3) : H.Fills (H.quad 0 t0 t1 t2 t3) := by
  have key := H.pentaLabel_row 0 y H.base t0 H.base w t1 H.base t2 t3 t3
  have g0 : H.Fills (H.quad 0 y H.base t0 H.base) := by
    rw [quad_eq_tri]
    exact hy
  have g1 : H.Fills (H.quad 0 y w t1 H.base) := by
    rw [quad_eq_tri]
    exact hw
  have g2 : H.Fills (H.quad 0 H.base w t2 t3) := by
    rw [quad_eq_tri_succ]
    exact h2
  have g4 : H.Fills (H.quad 0 H.base H.base t3 t3) := by
    rw [quad_eq_tri_succ]
    exact (H.Q_succ_iff 0 (by omega) H.base t3 t3).mpr (H.rel_refl 0 (by omega) t3)
  have g := H.fills_row (H.pentaLabel 0 y H.base t0 H.base w t1 H.base t2 t3 t3) 3 (by omega)
    (fun k _ hne => by
      rw [key k]
      split_ifs <;> first | exact g0 | exact g1 | exact g2 | exact g4 | exact H.fills_base)
  rw [key 3,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (show 3 = 0+3 from rfl)] at g
  exact g

@[reducible]
def classCommGroup (hr : 2 ≤ r) : CommGroup (Quotient (H.relSetoid 0 (by omega))) :=
  letI := H.classGroup 0 (by omega)
  { H.classGroup 0 (by omega) with
    mul_comm := fun x y => by
      have hj : 0+3 ≤ r+2 := by omega
      have mul_iff : ∀ a b c : S, Quotient.mk (H.relSetoid 0 hj) a *
          Quotient.mk (H.relSetoid 0 hj) c = Quotient.mk (H.relSetoid 0 hj) b ↔
          H.Q 0 a b c := H.classMul_eq_iff 0 hj
      induction x using Quotient.inductionOn with | _ u =>
      induction y using Quotient.inductionOn with | _ q =>
      let m : S → Quotient (H.relSetoid 0 hj) := Quotient.mk _
      change m u * m q = m q * m u
      have rep : ∀ z : Quotient (H.relSetoid 0 hj), ∃ a, m a = z := Quotient.exists_rep
      have hbase : m H.base = 1 := rfl
      obtain ⟨s,hs⟩ := rep (m u * m q)
      obtain ⟨f,hf⟩ := rep (m u)⁻¹
      obtain ⟨e,he⟩ := rep ((m u)⁻¹ * (m q)⁻¹)
      obtain ⟨y,hy⟩ := rep (m q)⁻¹
      have h0 : H.Fills (H.quad 0 H.base q s u) := by
        rw [quad_eq_tri_succ]
        exact (H.Q_succ_iff 0 (by omega) q s u).mpr ((mul_iff u s q).mp hs.symm)
      have h2 : H.Fills (H.quad 0 q H.base e f) := by
        refine H.fills_quad hr q H.base e f y y ?_ ?_ ?_
        · apply (mul_iff y H.base q).mp
          change m y * m q = m H.base
          rw [hy,hbase,inv_mul_cancel]
        · apply (mul_iff y y H.base).mp
          change m y * m H.base = m y
          rw [hbase,mul_one]
        · apply (H.Q_succ_iff 0 (by omega) y e f).mpr
          apply (mul_iff f e y).mp
          change m f * m y = m e
          rw [hf,hy,he]
      have h4 : H.Fills (H.quad 0 u H.base f H.base) := by
        rw [quad_eq_tri]
        apply (mul_iff u H.base f).mp
        change m u * m f = m H.base
        rw [hf,hbase,mul_inv_cancel]
      have h1 : H.Fills (H.quad 0 H.base H.base H.base H.base) := by
        rw [quad_eq_tri]
        exact H.Q_base 0
      have key := H.pentaLabel_row 0 H.base q s u H.base H.base H.base e f H.base
      have g := H.fills_row (H.pentaLabel 0 H.base q s u H.base H.base H.base e f H.base) 3 (by omega)
        (fun k _ hne => by
          rw [key k]
          split_ifs <;> first | exact h0 | exact h1 | exact h2 | exact h4 | exact H.fills_base)
      rw [key 3,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl,
        quad_eq_tri] at g
      have g' : m s * m e = m H.base := (mul_iff s H.base e).mpr g
      rw [hs,he,hbase] at g'
      have g'' := congrArg (fun z => z * (m q * m u)) g'
      simpa only [mul_assoc,inv_mul_cancel_left,one_mul,inv_mul_cancel,mul_one] using g'' }

abbrev HGroup (hr : 2 ≤ r) : Type u := Additive (Quotient (H.relSetoid 0 (by omega)))

@[reducible]
def hGroupInstance (hr : 2 ≤ r) : AddCommGroup (H.HGroup hr) :=
  letI := H.classCommGroup hr
  inferInstanceAs (AddCommGroup (Additive (Quotient (H.relSetoid 0 (by omega)))))

def cl (hr : 2 ≤ r) (a : S) : H.HGroup hr :=
  Additive.ofMul (Quotient.mk (H.relSetoid 0 (by omega)) a)

theorem cl_surjective (hr : 2 ≤ r) : Function.Surjective (H.cl hr) := by
  intro x
  obtain ⟨a,ha⟩ := Quotient.exists_rep (Additive.toMul x)
  exact ⟨a,congrArg Additive.ofMul ha⟩

theorem cl_base (hr : 2 ≤ r) : letI := H.hGroupInstance hr
    H.cl hr H.base = 0 := rfl

theorem cl_add_iff (hr : 2 ≤ r) (a b c : S) : letI := H.hGroupInstance hr
    H.cl hr a + H.cl hr c = H.cl hr b ↔ H.Q 0 a b c :=
  H.classMul_eq_iff 0 (by omega) a b c

theorem Q_iff_zero (hr : 2 ≤ r) (j : ℕ) (hj : j+3 ≤ r+2) (a b c : S) :
    H.Q j a b c ↔ H.Q 0 a b c := by
  let := H.hGroupInstance hr
  induction j generalizing a b c with
  | zero => exact Iff.rfl
  | succ j ih =>
    refine (H.Q_succ_iff j (by omega) a b c).trans ((ih (by omega) c b a).trans ?_)
    rw [← H.cl_add_iff hr,← H.cl_add_iff hr,add_comm]

def altSum (hr : 2 ≤ r) (t : Fin (r+2) → S) : H.HGroup hr :=
  letI := H.hGroupInstance hr
  ∑ i : Fin (r+2), (-1:ℤ)^i.val • H.cl hr (t i)

theorem altSum_trunc (hr : 2 ≤ r) (h : ℕ → S) (M : ℕ) (hM : M ≤ r+2)
    (hz : ∀ i, M ≤ i → h i = H.base) : letI := H.hGroupInstance hr
    H.altSum hr (fun i => h i.val) = ∑ i ∈ Finset.range M, (-1:ℤ)^i • H.cl hr (h i) := by
  let := H.hGroupInstance hr
  unfold altSum
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1:ℤ)^i • H.cl hr (h i)) (r+2)]
  symm
  apply Finset.sum_subset (Finset.range_mono hM)
  intro i _ hi
  rw [hz i (by simpa using hi),cl_base,smul_zero]

def lowLabel (g : ℕ → S) (y : ℕ → S) (w : S) (L p q : ℕ) : S :=
  if q = L+3 then g p else if p = L+3 ∧ q = L+4 then g (L+3)
  else if p = L+1 ∧ q = L+2 then w else if p = L+2 ∧ q = L+4 then g (L+3)
  else if q = L+1 then y p else H.base

theorem fills_of_altSum (hr : 2 ≤ r) (N : ℕ) (hN : N ≤ r+1) (t : Fin (r+2) → S)
    (ht : ∀ i : Fin (r+2), N < i.val → t i = H.base)
    (hs : letI := H.hGroupInstance hr
      H.altSum hr t = 0) : H.Fills t := by
  let := H.hGroupInstance hr
  induction N using Nat.strong_induction_on generalizing t with
  | h N ih =>
    let g : ℕ → S := fun i => if h : i < r+2 then t ⟨i,h⟩ else H.base
    have htg : t = fun i => g i.val := by
      funext i
      exact (dite_eq_left (t := fun h => t ⟨i.val,h⟩) (e := fun _ => H.base) i.isLt).symm
    have hg : ∀ i, N < i → g i = H.base := by
      intro i hi
      by_cases h : i < r+2
      · exact (dite_eq_left h).trans (ht ⟨i,h⟩ hi)
      · exact dite_eq_right h
    by_cases hsmall : N ≤ 2
    · have he : t = H.tri 0 (g 0) (g 1) (g 2) := by
        rw [htg]
        funext i
        simp only [tri]
        split_ifs with h0 h1 h2
        · rw [h0]
        · rw [h1]
        · rw [h2]
        · exact hg _ (by omega)
      rw [htg,H.altSum_trunc hr g 3 (by omega) (fun i hi => hg i (by omega))] at hs
      rw [he]
      apply (H.cl_add_iff hr (g 0) (g 1) (g 2)).mp
      simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
        neg_one_sq,one_smul,neg_smul] at hs
      rw [← sub_eq_zero,← hs]
      abel
    obtain ⟨L,rfl⟩ : ∃ L, N = L+3 := ⟨N-3,by omega⟩
    have choose_cl : ∀ x : H.HGroup hr, ∃ a, H.cl hr a = x := H.cl_surjective hr
    let y : ℕ → S := fun p => (choose_cl (-H.cl hr (g p))).choose
    have hy : ∀ p, H.cl hr (y p) = -H.cl hr (g p) := fun p =>
      (choose_cl (-H.cl hr (g p))).choose_spec
    obtain ⟨w,hw⟩ := choose_cl (H.cl hr (g (L+2)) - H.cl hr (g (L+3)))
    let f := H.lowLabel g y w L
    have hsum : ∑ i ∈ Finset.range (L+4), (-1:ℤ)^i • H.cl hr (g i) = 0 := by
      rw [← H.altSum_trunc hr g (L+4) (by omega) (fun i hi => hg i (by omega)),← htg]
      exact hs
    have hsmaller : ∀ u : ℕ → S, (∀ i, L+3 ≤ i → u i = H.base) →
        ∑ i ∈ Finset.range (L+3), (-1:ℤ)^i • H.cl hr (u i) = 0 →
        H.Fills (fun i => u i.val) := by
      intro u hu hsu
      refine ih (L+2) (by omega) (by omega) (fun i => u i.val) (fun i hi => hu _ (by omega)) ?_
      rw [H.altSum_trunc hr u (L+3) (by omega) hu]
      exact hsu
    have hlow : ∀ k, k < L+1 → H.Fills (hornRow r f k) := by
      intro k hk
      let u : ℕ → S := fun i => if i = L then y k else if i = L+2 then g k else H.base
      have he : hornRow r f k = fun i => u i.val := by
        funext i
        simp only [hornRow,f,lowLabel,u]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [he]
      apply hsmaller u
      · intro i hi
        simp only [u]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      · have h0 : ∑ i ∈ Finset.range L, (-1:ℤ)^i • H.cl hr (u i) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have := Finset.mem_range.mp hi
          simp only [u]
          rw [ite_eq_right (by omega),ite_eq_right (by omega),cl_base,smul_zero]
        have e1 : u L = y k := ite_eq_left rfl
        have e2 : u (L+1) = H.base :=
          (ite_eq_right (by omega : ¬L+1 = L)).trans (ite_eq_right (by omega : ¬L+1 = L+2))
        have e3 : u (L+2) = g k := (ite_eq_right (by omega : ¬L+2 = L)).trans (ite_eq_left rfl)
        rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,h0,e1,e2,e3,
          cl_base,smul_zero,hy,pow_add (-1:ℤ) L 2,neg_one_sq,mul_one,smul_neg]
        abel
    have hmid : H.Fills (hornRow r f (L+1)) := by
      let u : ℕ → S := fun i => if i < L+1 then y i else if i = L+1 then w
        else if i = L+2 then g (L+1) else H.base
      have he : hornRow r f (L+1) = fun i => u i.val := by
        funext i
        simp only [hornRow,f,lowLabel,u,true_and]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [he]
      apply hsmaller u
      · intro i hi
        simp only [u]
        rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
      · have h0 : ∑ i ∈ Finset.range (L+1), (-1:ℤ)^i • H.cl hr (u i) =
            -∑ i ∈ Finset.range (L+1), (-1:ℤ)^i • H.cl hr (g i) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have e : u i = y i := ite_eq_left hi'
          rw [e,hy,smul_neg]
        have e1 : u (L+1) = w := (ite_eq_right (by omega : ¬L+1 < L+1)).trans (ite_eq_left rfl)
        have e2 : u (L+2) = g (L+1) := (ite_eq_right (by omega : ¬L+2 < L+1)).trans
          ((ite_eq_right (by omega : ¬L+2 = L+1)).trans (ite_eq_left rfl))
        rw [Finset.sum_range_succ _ (L+2),Finset.sum_range_succ _ (L+1),h0,e1,e2,hw]
        rw [Finset.sum_range_succ _ (L+3),Finset.sum_range_succ _ (L+2),
          Finset.sum_range_succ _ (L+1)] at hsum
        rw [← neg_eq_zero,← hsum]
        simp only [pow_succ,mul_neg,mul_one,neg_neg,neg_smul,smul_sub]
        abel
    have htop : H.Fills (hornRow r f (L+2)) := by
      have he : hornRow r f (L+2) = H.tri (L+1) w (g (L+2)) (g (L+3)) := by
        funext i
        simp only [hornRow,f,lowLabel,tri,true_and,and_true]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [he]
      apply (H.Q_iff_zero hr (L+1) (by omega) _ _ _).mpr
      apply (H.cl_add_iff hr _ _ _).mp
      rw [hw,sub_add_cancel]
    have hlast : H.Fills (hornRow r f (L+4)) := by
      have he : hornRow r f (L+4) = H.tri (L+1) H.base (g (L+3)) (g (L+3)) := by
        funext i
        simp only [hornRow,f,lowLabel,tri,and_true]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [he]
      exact H.Q_base_left (L+1) (by omega) (g (L+3))
    have htarget : hornRow r f (L+3) = t := by
      rw [htg]
      funext i
      simp only [hornRow,f,lowLabel,true_and]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega) |
        exact (hg _ (by omega)).symm
    rw [← htarget]
    apply H.fills_row f (L+3) (by omega)
    intro k hk hne
    by_cases h1 : k < L+1
    · exact hlow k h1
    by_cases h2 : k = L+1
    · rw [h2]
      exact hmid
    by_cases h3 : k = L+2
    · rw [h3]
      exact htop
    by_cases h4 : k = L+4
    · rw [h4]
      exact hlast
    have he : hornRow r f k = fun _ => H.base := by
      funext i
      simp only [hornRow,f,lowLabel]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [he]
    exact H.fills_base

theorem rel_of_fills_eq_below (hr : 2 ≤ r) (t u : Fin (r+2) → S) (ht : H.Fills t)
    (hu : H.Fills u) (he : ∀ i : Fin (r+2), i.val < r+1 → t i = u i) :
    H.cl hr (t ⟨r+1,by omega⟩) = H.cl hr (u ⟨r+1,by omega⟩) := by
  let := H.hGroupInstance hr
  obtain ⟨L,rfl⟩ : ∃ L, r = L+1 := ⟨r-1,by omega⟩
  let g : ℕ → S := fun i => if h : i < L+3 then t ⟨i,h⟩ else H.base
  let g' : ℕ → S := fun i => if h : i < L+3 then u ⟨i,h⟩ else H.base
  have htg : t = fun i => g i.val := by
    funext i
    exact (dite_eq_left (c := i.val < L+3) (t := fun h => t ⟨i.val,h⟩) (e := fun _ => H.base)
      i.isLt).symm
  have hug : u = fun i => g' i.val := by
    funext i
    exact (dite_eq_left (c := i.val < L+3) (t := fun h => u ⟨i.val,h⟩) (e := fun _ => H.base)
      i.isLt).symm
  have hgg : ∀ i, i < L+2 → g i = g' i := by
    intro i hi
    have h3 : i < L+3 := by omega
    change (if h : i < L+3 then t ⟨i,h⟩ else H.base) = (if h : i < L+3 then u ⟨i,h⟩ else H.base)
    rw [dite_eq_left h3,dite_eq_left h3]
    exact he ⟨i,h3⟩ (show i < L+1+1 from hi)
  let f : ℕ → ℕ → S := fun p q =>
    if q = L+1 then g p else if p = L+1 ∧ q = L+2 then g (L+1)
    else if p = L+1 ∧ q = L+3 then g (L+2) else if q = L+2 ∧ p < L+1 then g p
    else if p = L+2 ∧ q = L+3 then g' (L+2) else H.base
  have h1 : hornRow (L+1) f (L+1) = t := by
    rw [htg]
    funext i
    have := i.isLt
    simp only [hornRow,f,true_and]
    split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
  have h2 : hornRow (L+1) f (L+2) = u := by
    rw [hug]
    funext i
    have := i.isLt
    simp only [hornRow,f,true_and,and_true]
    split_ifs <;> first | (exfalso; omega) | (congr 1; omega) | exact hgg i.val (by omega) |
      exact (hgg (L+1) (by omega)).trans (congrArg g' (by omega))
  have h3 : hornRow (L+1) f (L+3) = H.tri L H.base (g (L+2)) (g' (L+2)) := by
    funext i
    have := i.isLt
    simp only [hornRow,f,tri,and_true]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hall : ∀ k, k ≤ L+3 → k ≠ L+3 → H.Fills (hornRow (L+1) f k) := by
    intro k hk0 hk
    by_cases hk1 : k = L+1
    · rw [hk1,h1]
      exact ht
    by_cases hk2 : k = L+2
    · rw [hk2,h2]
      exact hu
    by_cases hk3 : k < L+1
    · have e : hornRow (L+1) f k = H.tri L (g k) (g k) H.base := by
        funext i
        have := i.isLt
        simp only [hornRow,f,tri]
        split_ifs <;> first | rfl | (exfalso; omega)
      rw [e]
      exact H.rel_refl L (by omega) (g k)
    exact (by omega : False).elim
  have h := H.fills_row f (L+3) (by omega) hall
  rw [h3] at h
  have hz := (H.cl_add_iff hr _ _ _).mpr ((H.Q_iff_zero hr L (by omega) _ _ _).mp h)
  rw [cl_base,zero_add] at hz
  have e1 : g (L+2) = t ⟨L+1+1,by omega⟩ := dite_eq_left (by omega)
  have e2 : g' (L+2) = u ⟨L+1+1,by omega⟩ := dite_eq_left (by omega)
  rw [← e1,← e2]
  exact hz.symm

theorem fills_iff (hr : 2 ≤ r) (t : Fin (r+2) → S) : letI := H.hGroupInstance hr
    H.Fills t ↔ H.altSum hr t = 0 := by
  let := H.hGroupInstance hr
  have suff : ∀ u : Fin (r+2) → S, H.altSum hr u = 0 → H.Fills u := by
    intro u hu
    exact H.fills_of_altSum hr (r+1) le_rfl u (fun i hi => (by have := i.isLt; omega : False).elim) hu
  refine ⟨fun ht => ?_,suff t⟩
  let last : Fin (r+2) := ⟨r+1,by omega⟩
  obtain ⟨a,ha⟩ := H.cl_surjective hr
    (H.cl hr (t last) - (-1:ℤ)^(r+1) • H.altSum hr t)
  let u := Function.update t last a
  have hsq : ((-1:ℤ)^(r+1)) * ((-1:ℤ)^(r+1)) = 1 := by
    rw [← mul_pow,neg_one_mul,neg_neg,one_pow]
  have hdiff : H.altSum hr u = H.altSum hr t +
      ((-1:ℤ)^(r+1) • H.cl hr a - (-1:ℤ)^(r+1) • H.cl hr (t last)) := by
    unfold altSum
    rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single last]
    · exact congrArg (fun z => (-1:ℤ)^(r+1) • H.cl hr z - (-1:ℤ)^(r+1) • H.cl hr (t last))
        (Function.update_self ..)
    · intro i _ hi
      simp only [u,Function.update_of_ne hi,sub_self]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hu0 : H.altSum hr u = 0 := by
    rw [hdiff,ha,smul_sub,smul_smul,hsq,one_smul]
    abel
  have hu := suff u hu0
  have hc := H.rel_of_fills_eq_below hr t u ht hu (fun i hi => by
    have hne : i ≠ last := fun h => by
      have := congrArg Fin.val h
      simp only [last] at this
      omega
    simp only [u,Function.update_of_ne hne])
  have hl : u last = a := Function.update_self ..
  change H.cl hr (t last) = H.cl hr (u last) at hc
  rw [hl,ha,eq_comm,sub_eq_self] at hc
  have := congrArg (fun z => (-1:ℤ)^(r+1) • z) hc
  simpa only [smul_smul,hsq,one_smul,smul_zero] using this

end HornSystem

end Novikov
