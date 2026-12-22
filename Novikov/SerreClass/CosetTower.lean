module

public import Novikov.SerreClass.CosetBundle

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.Serre.Coset

open Novikov.PontryaginDef

variable {G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} {K L : SubS G}

theorem SubS.le_apply {K L : SubS G} (h : K ≤ L) {n : ℕ} {x : G.obj (op ⦋n⦌)} (hx : x ∈ K.S n) :
    x ∈ L.S n :=
  h n hx

theorem pull_mem_of_miss {m : ℕ} {w : G.obj (op ⦋m + 1⦌)} (i : Fin (m + 2)) (h : d i w ∈ L.S m)
    {a : ℕ} (f : ⦋a⦌ ⟶ ⦋m + 1⦌) (miss : ∀ t, f.toOrderHom t ≠ i) : pull f w ∈ L.S a := by
  obtain ⟨g, hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f i miss
  rw [hg, ← pull_pull]
  exact L.closed g _ h

theorem exists_miss {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (h : a < b) : ∃ i, ∀ t, f.toOrderHom t ≠ i := by
  by_contra c
  have surj : Function.Surjective fun t : Fin (a + 1) => (f.toOrderHom t : Fin (b + 1)) := by
    intro i
    by_contra hi
    exact c ⟨i, fun t e => hi ⟨t, e⟩⟩
  have := Fintype.card_le_of_surjective _ surj
  simp at this
  omega

def E (K L : SubS G) (n : ℕ) : SubS G where
  S m :=
    { carrier := {g | g ∈ K.S m ∧ ∀ a < n, ∀ f : ⦋a⦌ ⟶ ⦋m⦌, pull f g ∈ L.S a}
      one_mem' := ⟨one_mem _, fun a _ f => by rw [map_one]; exact one_mem _⟩
      mul_mem' := fun hx hy => ⟨mul_mem hx.1 hy.1, fun a ha f => by
        rw [map_mul]
        exact mul_mem (hx.2 a ha f) (hy.2 a ha f)⟩
      inv_mem' := fun hx => ⟨inv_mem hx.1, fun a ha f => by
        rw [map_inv]
        exact inv_mem (hx.2 a ha f)⟩ }
  closed f x hx := ⟨K.closed f x hx.1, fun a ha g => by
    rw [pull_pull]
    exact hx.2 a ha _⟩

theorem mem_E {n m : ℕ} {g : G.obj (op ⦋m⦌)} :
    g ∈ (E K L n).S m ↔ g ∈ K.S m ∧ ∀ a < n, ∀ f : ⦋a⦌ ⟶ ⦋m⦌, pull f g ∈ L.S a :=
  Iff.rfl

theorem le_E (hL : L ≤ K) (n : ℕ) : L ≤ E K L n := fun _ _ h =>
  ⟨SubS.le_apply hL h, fun _ _ f => L.closed f _ h⟩

theorem SubS.ext_S {K L : SubS G} (h : K.S = L.S) : K = L := by
  cases K
  cases L
  subst h
  rfl

theorem E_zero : E K L 0 = K := by
  refine SubS.ext_S (funext fun m => SetLike.ext fun g => ?_)
  rw [mem_E]
  exact ⟨fun h => h.1, fun h => ⟨h, fun a ha => absurd ha (Nat.not_lt_zero a)⟩⟩

theorem mem_of_mem_E {n a : ℕ} (ha : a < n) {g : G.obj (op ⦋a⦌)} (h : g ∈ (E K L n).S a) :
    g ∈ L.S a := by
  have := h.2 a ha (𝟙 ⦋a⦌)
  rwa [pull_id] at this

def Null (K L : SubS G) (k : ℕ) : Subgroup (G.obj (op ⦋k⦌)) where
  carrier := {g | ∃ w ∈ K.S (k + 1),
    (∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → d i w ∈ L.S k) ∧ d (Fin.last (k + 1)) w = g}
  one_mem' := ⟨1, one_mem _, fun i _ => by rw [map_one]; exact one_mem _, map_one _⟩
  mul_mem' := by
    rintro a b ⟨u, hu, ul, ea⟩ ⟨v, hv, vl, eb⟩
    refine ⟨u * v, mul_mem hu hv, fun i hi => ?_, by rw [map_mul, ea, eb]⟩
    rw [map_mul]
    exact mul_mem (ul i hi) (vl i hi)
  inv_mem' := by
    rintro a ⟨u, hu, ul, ea⟩
    refine ⟨u⁻¹, inv_mem hu, fun i hi => ?_, by rw [map_inv, ea]⟩
    rw [map_inv]
    exact inv_mem (ul i hi)

theorem null_of_mem (hL : L ≤ K) {k : ℕ} {g : G.obj (op ⦋k⦌)} (hg : g ∈ L.S k) :
    g ∈ Null K L k := by
  refine ⟨s (Fin.last k) g, K.closed _ _ (SubS.le_apply hL hg), fun i _ => ?_, ?_⟩
  · rw [pull_pull]
    exact L.closed _ _ hg
  · rw [← Fin.succ_last]
    exact d_s_succ (Fin.last k) g

theorem face_degen_mem {m : ℕ} {w : G.obj (op ⦋m + 1⦌)} (j : Fin (m + 1)) (i c : Fin (m + 2))
    (h1 : i ≠ j.castSucc) (h2 : i ≠ j.succ) (hc : c = j.castSucc ∨ c = j.succ)
    (hi : d i w ∈ L.S m) : d i (s j (d c w)) ∈ L.S m := by
  rw [pull_pull, pull_pull]
  refine pull_mem_of_miss i hi _ fun t => ?_
  change c.succAbove (j.predAbove (i.succAbove t)) ≠ i
  have hit : i.succAbove t ≠ i := Fin.succAbove_ne i t
  have v1 : i.val ≠ j.val := fun e => h1 (Fin.ext e)
  have v2 : i.val ≠ j.val + 1 := fun e => h2 (Fin.ext e)
  have vc : c.val = j.val ∨ c.val = j.val + 1 := by
    rcases hc with e | e <;> subst e
    · exact Or.inl rfl
    · exact Or.inr rfl
  set x := i.succAbove t with hx
  have xi : x.val ≠ i.val := fun e => hit (Fin.ext e)
  have p : (j.predAbove x).val = if x.val ≤ j.val then x.val else x.val - 1 := by
    by_cases h : j.castSucc < x
    · rw [Fin.predAbove_of_castSucc_lt j x h, Fin.val_pred]
      have : j.val < x.val := h
      rw [ite_eq_right (by omega)]
    · rw [Fin.predAbove_of_le_castSucc j x (not_lt.mp h), Fin.coe_castPred]
      have : x.val ≤ j.val := not_lt.mp h
      rw [ite_eq_left this]
  intro e
  have ev := congrArg Fin.val e
  have q : (c.succAbove (j.predAbove x)).val =
      if (j.predAbove x).val < c.val then (j.predAbove x).val else (j.predAbove x).val + 1 := by
    by_cases h : (j.predAbove x).castSucc < c
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
      have : (j.predAbove x).val < c.val := h
      rw [ite_eq_left this]
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ]
      have : c.val ≤ (j.predAbove x).val := not_lt.mp h
      rw [ite_eq_right (by omega)]
  rw [q, p] at ev
  split_ifs at ev <;> omega

theorem swap_faces {m : ℕ} {w : G.obj (op ⦋m + 1⦌)} (hw : w ∈ K.S (m + 1)) (j : Fin (m + 1))
    (other : ∀ i : Fin (m + 2), i ≠ j.castSucc → i ≠ j.succ → d i w ∈ L.S m)
    (a b : Fin (m + 2)) (ha : a = j.castSucc ∨ a = j.succ) (hb : b = j.castSucc ∨ b = j.succ) :
    ∃ v ∈ K.S (m + 1), (∀ i : Fin (m + 2), i ≠ j.castSucc → i ≠ j.succ → d i v ∈ L.S m) ∧
      d b v = d a w ∧ d a v = d b w := by
  have self : ∀ c : Fin (m + 2), c = j.castSucc ∨ c = j.succ → ∀ y : G.obj (op ⦋m⦌),
      d c (s j y) = y := by
    rintro c (e | e) y <;> subst e
    · exact d_s_self j y
    · exact d_s_succ j y
  refine ⟨s j (d b w) * w⁻¹ * s j (d a w), ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · exact mul_mem (mul_mem (K.closed _ _ (K.closed _ _ hw)) (inv_mem hw))
      (K.closed _ _ (K.closed _ _ hw))
  · rw [map_mul, map_mul, map_inv]
    exact mul_mem (mul_mem (face_degen_mem j i b h1 h2 hb (other i h1 h2))
      (inv_mem (other i h1 h2))) (face_degen_mem j i a h1 h2 ha (other i h1 h2))
  · rw [map_mul, map_mul, map_inv, self b hb, self b hb, mul_inv_cancel, one_mul]
  · rw [map_mul, map_mul, map_inv, self a ha, self a ha, inv_mul_cancel_right]

def T (K L : SubS G) (n : ℕ) : SubS G where
  S m :=
    { carrier := {g | g ∈ (E K L n).S m ∧ ∀ f : ⦋n⦌ ⟶ ⦋m⦌, pull f g ∈ Null K L n}
      one_mem' := ⟨one_mem _, fun f => by rw [map_one]; exact one_mem _⟩
      mul_mem' := fun hx hy => ⟨mul_mem hx.1 hy.1, fun f => by
        rw [map_mul]
        exact mul_mem (hx.2 f) (hy.2 f)⟩
      inv_mem' := fun hx => ⟨inv_mem hx.1, fun f => by
        rw [map_inv]
        exact inv_mem (hx.2 f)⟩ }
  closed f x hx := ⟨(E K L n).closed f x hx.1, fun g => by
    rw [pull_pull]
    exact hx.2 _⟩

theorem T_le_E (n : ℕ) : T K L n ≤ E K L n := fun _ _ h => h.1

theorem E_succ_le_T (hL : L ≤ K) (n : ℕ) : E K L (n + 1) ≤ T K L n := fun _ _ h =>
  ⟨⟨h.1, fun a ha => h.2 a (by omega)⟩, fun f => null_of_mem hL (h.2 n (Nat.lt_succ_self n) f)⟩

theorem le_T (hL : L ≤ K) (n : ℕ) : L ≤ T K L n := fun m _ h =>
  E_succ_le_T hL n m (le_E hL (n + 1) m h)

def TrivPi (K L : SubS G) (k : ℕ) : Prop := ∀ g ∈ (E K L k).S k, g ∈ Null K L k

def FinPi (K L : SubS G) (k : ℕ) : Prop :=
  Finite ((E K L k).S k ⧸ (Null K L k).subgroupOf ((E K L k).S k))

theorem finite_quotient_of_le {Γ : Type*} [Group Γ] {S S' N N' : Subgroup Γ} (hS : S' ≤ S)
    (hN : ∀ x ∈ S', x ∈ N → x ∈ N') [Finite (S ⧸ N.subgroupOf S)] :
    Finite (S' ⧸ N'.subgroupOf S') := by
  classical
  let f : S ⧸ N.subgroupOf S → S' ⧸ N'.subgroupOf S' := fun q =>
    if h : ∃ y : S', (QuotientGroup.mk (⟨y.1, hS y.2⟩ : S) : S ⧸ N.subgroupOf S) = q then
      QuotientGroup.mk h.choose else QuotientGroup.mk 1
  refine Finite.of_surjective f fun q => ?_
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have h : ∃ z : S', (QuotientGroup.mk (⟨z.1, hS z.2⟩ : S) : S ⧸ N.subgroupOf S) =
      QuotientGroup.mk (⟨y.1, hS y.2⟩ : S) := ⟨y, rfl⟩
  refine ⟨QuotientGroup.mk (⟨y.1, hS y.2⟩ : S), ?_⟩
  simp only [f, dite_eq_left h]
  refine QuotientGroup.eq.mpr ?_
  have e := QuotientGroup.eq.mp h.choose_spec
  exact hN _ (mul_mem (inv_mem h.choose.2) y.2) e

theorem conn_cos (h : TrivPi K L 0) : Conn (cos K L) := by
  have path : ∀ a : (cos K L) _⦋0⦌, ∃ c : freeSimplicialChain (cos K L) 1,
      freeSimplicialBoundary (cos K L) 0 c =
        Finsupp.single (pt K L 0) 1 - Finsupp.single a 1 := by
    intro a
    obtain ⟨g, hg, rfl⟩ := mk_surjective a
    obtain ⟨w, hw, low, top⟩ := h g ⟨hg, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
    refine ⟨Finsupp.single (mk K L w hw) 1, ?_⟩
    rw [freeSimplicialBoundary_single, Fin.sum_univ_two, δ_mk, δ_mk]
    have e0 : mk K L (d 0 w) (K.closed _ _ hw) = pt K L 0 :=
      mk_eq_pt _ (low 0 (by decide))
    have e1 : mk K L (d 1 w) (K.closed _ _ hw) = mk K L g hg :=
      (mk_eq_mk _ _).mpr (by
        change (d (Fin.last 1) w)⁻¹ * g ∈ L.S 0
        rw [top, inv_mul_cancel]
        exact one_mem _)
    rw [e0, e1]
    simp [sub_eq_add_neg]
  intro a b
  obtain ⟨c, hc⟩ := path a
  obtain ⟨c', hc'⟩ := path b
  refine ⟨c' - c, ?_⟩
  rw [map_sub, hc, hc']
  abel

theorem eq_pt_of_le (h : ∀ n, ∀ x ∈ K.S n, x ∈ L.S n) {n : ℕ} (x : (cos K L) _⦋n⦌) :
    x = pt K L n := by
  obtain ⟨g, hg, rfl⟩ := mk_surjective x
  exact mk_eq_pt hg (h n g hg)

theorem acy_of_le (h : K ≤ L) (N : ℕ) : Acy N (cos K L) := by
  have one : ∀ {n : ℕ} (x : (cos K L) _⦋n⦌), x = pt K L n := eq_pt_of_le fun n x hx => h n hx
  exact acy_of_top_cone (fun m _ => pt K L (m + 1)) (fun m x => (δ_pt _).trans (one x).symm)
    (fun m x i => (δ_pt _).trans rfl) N

theorem acy_of_low (N : ℕ) (h : ∀ n < N, ∀ x ∈ K.S n, x ∈ L.S n) : Acy N (cos K L) := by
  intro j hj z hz
  have one : ∀ x : (cos K L) _⦋j + 1⦌, x = pt K L (j + 1) := fun x => by
    obtain ⟨g, hg, rfl⟩ := mk_surjective x
    exact mk_eq_pt hg (h _ hj g hg)
  have zs : z = Finsupp.single (pt K L (j + 1)) (z (pt K L (j + 1))) :=
    Finsupp.ext fun x => by
      rw [one x, Finsupp.single_eq_same]
  set c := z (pt K L (j + 1)) with hc
  have bd : ∀ (m : ℕ), freeSimplicialBoundary (cos K L) m (Finsupp.single (pt K L (m + 1)) c) =
      (if Even (m + 2) then (0 : ℚ) else 1) • Finsupp.single (pt K L m) c := by
    intro m
    rw [freeSimplicialBoundary_single]
    simp only [δ_pt]
    rw [← Finset.sum_smul, Fin.sum_neg_one_pow]
  rw [zs, bd] at hz
  by_cases he : Even (j + 2)
  · have odd : ¬Even (j + 1 + 2) := by
      rw [Nat.even_add_one]
      exact not_not.mpr he
    refine ⟨Finsupp.single (pt K L (j + 2)) c, ?_⟩
    rw [bd, ite_eq_right odd, one_smul]
    exact zs.symm
  · rw [ite_eq_right he, one_smul, Finsupp.single_eq_zero] at hz
    refine ⟨0, ?_⟩
    rw [map_zero, zs, hz, Finsupp.single_zero]

section Cone

variable {n : ℕ} (hL : L ≤ K)

include hL

theorem tower_pt_of_lt {m : ℕ} (hm : m < n) (x : (cos (T K L n) (E K L (n + 1))) _⦋m⦌) :
    x = pt (T K L n) (E K L (n + 1)) m := by
  obtain ⟨g, hg, rfl⟩ := mk_surjective x
  exact mk_eq_pt hg (le_E hL (n + 1) m (mem_of_mem_E hm hg.1))

omit hL in
theorem tower_ext {m : ℕ} (hm : n < m + 1) (x y : (cos (T K L n) (E K L (n + 1))) _⦋m + 1⦌)
    (h : ∀ i, (cos (T K L n) (E K L (n + 1))).δ i x =
      (cos (T K L n) (E K L (n + 1))).δ i y) : x = y := by
  obtain ⟨g, hg, rfl⟩ := mk_surjective x
  obtain ⟨g', hg', rfl⟩ := mk_surjective y
  rw [mk_eq_mk]
  have face : ∀ i, d i (g⁻¹ * g') ∈ (E K L (n + 1)).S m := by
    intro i
    have e := h i
    rw [δ_mk, δ_mk, mk_eq_mk] at e
    rwa [map_mul, map_inv]
  refine ⟨mul_mem (inv_mem hg.1.1) hg'.1.1, fun a ha f => ?_⟩
  obtain ⟨i, hi⟩ := exists_miss f (by omega : a < m + 1)
  obtain ⟨t, ht⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f i hi
  rw [ht, ← pull_pull]
  exact (face i).2 a ha t

theorem tower_null_filler (w g' : G.obj (op ⦋n + 1⦌)) (hw : w ∈ K.S (n + 1))
    (low : ∀ i : Fin (n + 2), i ≠ Fin.last (n + 1) → d i w ∈ L.S n)
    (top : d (Fin.last (n + 1)) w ∈ Null K L n)
    (sphere : d (Fin.last (n + 1)) w ∈ (E K L n).S n) : w ∈ (T K L n).S (n + 1) := by
  have lower : ∀ a < n, ∀ f : ⦋a⦌ ⟶ ⦋n + 1⦌, pull f w ∈ L.S a := by
    intro a ha f
    have miss2 : ∃ i : Fin (n + 2), i ≠ Fin.last (n + 1) ∧ ∀ t, f.toOrderHom t ≠ i := by
      by_contra c
      have cover : ∀ i : Fin (n + 1), ∃ t, f.toOrderHom t = i.castSucc := by
        intro i
        by_contra hi
        exact c ⟨i.castSucc, (Fin.castSucc_lt_last i).ne, fun t e => hi ⟨t, e⟩⟩
      choose r hr using cover
      have inj : Function.Injective r := fun a b e => by
        have h := hr a
        rw [e, hr b] at h
        exact (Fin.castSucc_injective _ h).symm
      have := Fintype.card_le_of_injective r inj
      simp at this
      omega
    obtain ⟨i, hi, miss⟩ := miss2
    exact pull_mem_of_miss i (low i hi) f miss
  refine ⟨⟨hw, lower⟩, fun f => ?_⟩
  by_cases c : ∃ i : Fin (n + 2), i ≠ Fin.last (n + 1) ∧ ∀ t, f.toOrderHom t ≠ i
  · obtain ⟨i, hi, miss⟩ := c
    exact null_of_mem hL (pull_mem_of_miss i (low i hi) f miss)
  have missl : ∀ t, f.toOrderHom t ≠ Fin.last (n + 1) := by
    obtain ⟨i, hi⟩ := exists_miss f (Nat.lt_succ_self n)
    by_cases e : i = Fin.last (n + 1)
    · exact e ▸ hi
    · exact absurd ⟨i, e, hi⟩ c
  obtain ⟨t, ht⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f _ missl
  rw [ht, ← pull_pull]
  change pull t (d (Fin.last (n + 1)) w) ∈ Null K L n
  by_cases surj : ∀ i, ∃ u, t.toOrderHom u = i
  · have : t = 𝟙 ⦋n⦌ := by
      have : CategoryTheory.Epi t := (SimplexCategory.epi_iff_surjective).mpr surj
      exact SimplexCategory.eq_id_of_epi t
    rw [this, pull_id]
    exact top
  obtain ⟨i, hi⟩ := not_forall.mp surj
  refine null_of_mem hL ?_
  cases n with
  | zero =>
    have : Subsingleton (Fin (⦋0⦌.len + 1)) := by
      change Subsingleton (Fin 1)
      infer_instance
    exact absurd ⟨0, Subsingleton.elim _ _⟩ hi
  | succ n =>
    obtain ⟨v, hv⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' t i fun u e => hi ⟨u, e⟩
    rw [hv, ← pull_pull]
    refine L.closed v _ ?_
    exact sphere.2 n (Nat.lt_succ_self n) (SimplexCategory.δ i)

end Cone

theorem tower_contractible (hL : L ≤ K) (n N : ℕ) :
    Acy N (cos (T K L n) (E K L (n + 1))) := by
  have hLT : E K L (n + 1) ≤ T K L n := E_succ_le_T hL n
  let C := cos (T K L n) (E K L (n + 1))
  let p : ∀ m, C _⦋m⦌ := fun m => pt (T K L n) (E K L (n + 1)) m
  let Top : ∀ m, (C _⦋m⦌ → C _⦋m + 1⦌) → Prop := fun m s =>
    ∀ x, C.δ (Fin.last (m + 1)) (s x) = x
  let Small : ∀ m, (C _⦋m⦌ → C _⦋m + 1⦌) → Prop := fun m s => m < n → ∀ x, s x = p (m + 1)
  let Comp : ∀ m, (C _⦋m⦌ → C _⦋m + 1⦌) → Prop := fun m s =>
    ∀ (x : C _⦋m + 1⦌) (i j : Fin (m + 1)), i ≤ j →
      C.δ i.castSucc (s (C.δ j.succ x)) = C.δ j.succ (s (C.δ i.castSucc x)) ∨
        C.δ i.castSucc (s (C.δ j.succ x)) = C.δ j.castSucc (s (C.δ i.castSucc x))
  have nullStep : ∀ (x : C _⦋n⦌), ∃ z : C _⦋n + 1⦌, C.δ (Fin.last (n + 1)) z = x ∧
      ∀ i : Fin (n + 1), C.δ i.castSucc z = p n := by
    intro x
    obtain ⟨g, hg, rfl⟩ := mk_surjective x
    have gn : g ∈ Null K L n := by
      have := hg.2 (𝟙 ⦋n⦌)
      rwa [pull_id] at this
    obtain ⟨w, hw, low, top⟩ := gn
    have wT := tower_null_filler hL w w hw low (by
      rw [top]
      have := hg.2 (𝟙 ⦋n⦌)
      rwa [pull_id] at this) (by rw [top]; exact hg.1)
    refine ⟨mk _ _ w wT, ?_, fun i => ?_⟩
    · rw [δ_mk, mk_eq_mk, top, inv_mul_cancel]
      exact one_mem _
    · rw [δ_mk]
      exact mk_eq_pt _ (le_E hL (n + 1) n (low _ (Fin.castSucc_lt_last i).ne))
  have δp : ∀ (m : ℕ) (i : Fin (m + 2)), C.δ i (p (m + 1)) = p m := fun m i => δ_pt i
  have allpt : ∀ m, m < n → ∀ x : C _⦋m⦌, x = p m := fun m hm x => tower_pt_of_lt hL hm x
  have dd : ∀ (m : ℕ) (i j : Fin (m + 2)) (_ : i ≤ j) (x : C _⦋m + 2⦌),
      C.δ i (C.δ j.succ x) = C.δ j (C.δ i.castSucc x) := by
    intro m i j h x
    exact ConcreteCategory.congr_hom (C.δ_comp_δ h) x
  let Good : ∀ m, (C _⦋m⦌ → C _⦋m + 1⦌) → Prop := fun m s =>
    Top m s ∧ Small m s ∧ ∀ (x : C _⦋m + 1⦌) (i j : Fin (m + 1)), i ≤ j →
      C.δ i.castSucc (s (C.δ j.succ x)) = C.δ j.castSucc (s (C.δ i.castSucc x))
  have next : ∀ (m : ℕ) (s : C _⦋m⦌ → C _⦋m + 1⦌), Good m s →
      ∃ s' : C _⦋m + 1⦌ → C _⦋m + 2⦌, Top (m + 1) s' ∧ Small (m + 1) s' ∧
        ∀ (x : C _⦋m + 1⦌) (i : Fin (m + 2)), C.δ i.castSucc (s' x) = s (C.δ i x) := by
    rintro m s ⟨top, small, comp⟩
    by_cases h1 : m + 1 < n
    · refine ⟨fun _ => p (m + 2), fun x => ?_, fun _ _ => rfl, fun x i => ?_⟩
      · exact (δp _ _).trans (allpt _ h1 x).symm
      · exact (δp _ _).trans (small (by omega) _).symm
    by_cases h2 : m + 1 = n
    · subst h2
      choose z z1 z2 using nullStep
      refine ⟨z, z1, fun h => absurd h (lt_irrefl _), fun x i => ?_⟩
      exact (z2 x i).trans (small (Nat.lt_succ_self m) _).symm
    have big : n < m + 1 := by omega
    have fill : ∀ x : C _⦋m + 1⦌, ∃ z : C _⦋m + 2⦌,
        ∀ i : Fin (m + 2), C.δ i.castSucc z = s (C.δ i x) := by
      intro x
      have rep : ∀ t : Fin (m + 3), ∃ g : G.obj (op ⦋m + 1⦌), ∀ i : Fin (m + 2), t = i.castSucc →
          ∃ hg : g ∈ (T K L n).S (m + 1), mk _ _ g hg = s (C.δ i x) := by
        intro t
        induction t using Fin.lastCases with
        | last => exact ⟨1, fun i e => absurd e.symm (Fin.castSucc_lt_last i).ne⟩
        | cast i =>
          obtain ⟨g, hg, e⟩ := mk_surjective (s (C.δ i x))
          refine ⟨g, fun i' e' => ?_⟩
          obtain rfl := Fin.castSucc_injective _ e'
          exact ⟨hg, e.symm⟩
      choose y hy using rep
      have yK : ∀ t, t ≠ Fin.last (m + 2) → y t ∈ (T K L n).S (m + 1) := by
        intro t ht
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ht
        exact (hy _ i rfl).choose
      have val : ∀ (i : Fin (m + 2)) (h : y i.castSucc ∈ (T K L n).S (m + 1)),
          mk _ (E K L (n + 1)) (y i.castSucc) h = s (C.δ i x) :=
        fun i _ => (hy _ i rfl).choose_spec
      obtain ⟨g, hg, faces⟩ := coset_fill (K := T K L n) (L := E K L (n + 1))
        (E_succ_le_T hL n) m (Fin.last (m + 2)) y yK (by
          intro i j hij _ hj
          obtain ⟨j0, rfl⟩ : ∃ j0 : Fin (m + 1), j0.castSucc = j := by
            refine Fin.exists_castSucc_eq.mpr fun e => hj ?_
            rw [e, Fin.succ_last]
          obtain ⟨i0, rfl⟩ : ∃ i0 : Fin (m + 1), i0.castSucc = i := by
            refine Fin.exists_castSucc_eq.mpr fun e => ?_
            have h1 : (i : ℕ) ≤ j0 := hij
            rw [e, Fin.val_last] at h1
            have := j0.isLt
            omega
          have c := comp x i0 j0 hij
          have e1 : j0.castSucc.succ = j0.succ.castSucc := Fin.succ_castSucc j0
          have k1 := yK j0.succ.castSucc (Fin.castSucc_lt_last _).ne
          have k2 := yK i0.castSucc.castSucc (Fin.castSucc_lt_last _).ne
          rw [← val j0.succ k1, ← val i0.castSucc k2, δ_mk, δ_mk, mk_eq_mk] at c
          rw [e1]
          exact c)
      refine ⟨mk _ _ g hg, fun i => ?_⟩
      have ne : i.castSucc ≠ Fin.last (m + 2) := (Fin.castSucc_lt_last _).ne
      rw [← val i (yK _ ne), δ_mk, mk_eq_mk]
      exact faces _ ne
    choose z hz using fill
    refine ⟨z, fun x => ?_, fun h => absurd h (by omega), hz⟩
    refine tower_ext big _ _ fun j => ?_
    have e : (Fin.last (m + 1) : Fin (m + 2)).succ = Fin.last (m + 2) := Fin.succ_last _
    have h := dd m j (Fin.last (m + 1)) (Fin.le_last _) (z x)
    rw [e] at h
    refine h.trans ?_
    rw [hz]
    exact top _
  have compOf : ∀ (m : ℕ) (s : C _⦋m⦌ → C _⦋m + 1⦌) (s' : C _⦋m + 1⦌ → C _⦋m + 2⦌),
      (∀ (x : C _⦋m + 1⦌) (i : Fin (m + 2)), C.δ i.castSucc (s' x) = s (C.δ i x)) →
      ∀ (x : C _⦋m + 2⦌) (i j : Fin (m + 2)), i ≤ j →
        C.δ i.castSucc (s' (C.δ j.succ x)) = C.δ j.castSucc (s' (C.δ i.castSucc x)) := by
    intro m s s' low x i j hij
    rw [low, low, dd m i j hij]
  have base : ∃ s : C _⦋0⦌ → C _⦋1⦌, Good 0 s := by
    by_cases h : 0 < n
    · exact ⟨fun _ => p 1, fun x => (δp _ _).trans (allpt 0 h x).symm, fun _ _ => rfl,
        fun x i j _ => (δp _ _).trans (δp _ _).symm⟩
    · obtain rfl : n = 0 := by omega
      choose z z1 z2 using nullStep
      refine ⟨z, z1, fun h' => absurd h' (lt_irrefl _), fun x i j _ => ?_⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      obtain rfl : j = 0 := Fin.ext (by omega)
      rw [z2, z2]
  let Seq : ∀ m, Type := fun m => { s : C _⦋m⦌ → C _⦋m + 1⦌ // Good m s }
  have step : ∀ (m : ℕ) (a : Seq m), ∃ b : Seq (m + 1),
      ∀ (x : C _⦋m + 1⦌) (i : Fin (m + 2)), C.δ i.castSucc (b.1 x) = a.1 (C.δ i x) := by
    intro m a
    obtain ⟨s', t, sm, low⟩ := next m a.1 a.2
    exact ⟨⟨s', t, sm, compOf m a.1 s' low⟩, low⟩
  obtain ⟨s0, hs0⟩ := base
  let seq : ∀ m, Seq m := fun m => Nat.rec ⟨s0, hs0⟩ (fun m a => (step m a).choose) m
  exact acy_of_top_cone (fun m => (seq m).1) (fun m x => (seq m).2.1 x)
    (fun m x i => (step m (seq m)).choose_spec x i) N

theorem core (hL : L ≤ K) (N : ℕ)
    (h : ∀ n < N, Acy N (cos (E K L n) (T K L n))) : Acy N (cos K L) := by
  have down : ∀ e n, n + e = N → Acy N (cos (E K L n) L) := by
    intro e
    induction e with
    | zero =>
      intro n hn
      exact acy_of_low N fun a ha x hx => mem_of_mem_E (by omega : a < n) hx
    | succ e ih =>
      intro n hn
      have P := ih (n + 1) (by omega)
      have c1 : Conn (cos (E K L (n + 1)) L) := conn_cos fun g hg =>
        null_of_mem (le_E hL (n + 1)) (mem_of_mem_E (Nat.succ_pos n) hg.1)
      have aT : Acy N (cos (T K L n) L) :=
        acy_total (le_E hL (n + 1)) (E_succ_le_T hL n) P c1 (tower_contractible hL n N)
      have c2 : Conn (cos (T K L n) L) := by
        refine conn_cos fun g hg => ?_
        have gT : g ∈ (T K L n).S 0 := hg.1
        cases n with
        | zero =>
          have gn : g ∈ Null K L 0 := by
            have := gT.2 (𝟙 ⦋0⦌)
            rwa [pull_id] at this
          obtain ⟨w, hw, low, top⟩ := gn
          have wT : w ∈ (T K L 0).S 1 := by
            refine ⟨⟨hw, fun a ha => absurd ha (Nat.not_lt_zero a)⟩, fun f => ?_⟩
            by_cases c : ∀ t, f.toOrderHom t ≠ (0 : Fin 2)
            · obtain ⟨u, hu⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f 0 c
              rw [hu, ← pull_pull]
              have : u = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
                (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
              rw [this, pull_id]
              exact null_of_mem hL (low 0 (by decide))
            · obtain ⟨t, ht⟩ := not_forall.mp c
              have c1 : ∀ t, f.toOrderHom t ≠ (1 : Fin 2) := by
                intro u e
                have : u = t := by
                  have : Subsingleton (Fin (⦋0⦌.len + 1)) := by
                    change Subsingleton (Fin 1)
                    infer_instance
                  exact Subsingleton.elim _ _
                rw [this, not_not.mp ht] at e
                exact absurd e (by decide)
              obtain ⟨u, hu⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f 1 c1
              rw [hu, ← pull_pull]
              have : u = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
                (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))
              rw [this, pull_id]
              change d (Fin.last 1) w ∈ Null K L 0
              rw [top]
              have := gT.2 (𝟙 ⦋0⦌)
              rwa [pull_id] at this
          refine ⟨w, wT, fun i hi => ?_, top⟩
          exact low i hi
        | succ n =>
          exact null_of_mem (le_T hL (n + 1))
            (mem_of_mem_E (Nat.succ_pos n) (T_le_E (n + 1) 0 gT))
      exact acy_total (le_T hL n) (T_le_E n) aT c2 (h n (by omega))
  have := down N 0 (by omega)
  rwa [E_zero] at this

theorem acy_of_trivPi (hL : L ≤ K) (h : ∀ k, TrivPi K L k) (N : ℕ) : Acy N (cos K L) := by
  refine core hL N fun n _ => acy_of_le (fun m g hg => ?_) N
  refine ⟨hg, fun f => h n _ ⟨K.closed f g hg.1, fun a ha f' => ?_⟩⟩
  rw [pull_pull]
  exact hg.2 a ha _

end Novikov.Serre.Coset
