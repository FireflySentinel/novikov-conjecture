module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

noncomputable section

open Function LinearMap

namespace Novikov.Fibering.Finiteness

universe u

variable {Λ : Type u} [Ring Λ]

variable (Λ) in
structure Cx where
  X : ℕ → Type u
  [group : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module Λ (X n)]
  d : ∀ n, X (n + 1) →ₗ[Λ] X n
  d_d : ∀ n x, d n (d (n + 1) x) = 0

attribute [instance] Cx.group Cx.module

namespace Cx

def cyc (C : Cx Λ) : ∀ n, Submodule Λ (C.X n)
  | 0 => ⊤
  | n + 1 => ker (C.d n)

theorem d_mem_cyc (C : Cx Λ) (n : ℕ) (x : C.X (n + 1)) : C.d n x ∈ C.cyc n := by
  cases n with
  | zero => trivial
  | succ n => exact C.d_d n x

structure Hom (C D : Cx Λ) where
  f : ∀ n, C.X n →ₗ[Λ] D.X n
  comm : ∀ n x, f n (C.d n x) = D.d n (f (n + 1) x)

variable {C D E F G : Cx Λ}

theorem Hom.map_cyc (a : Hom C D) {n : ℕ} {x : C.X n} (hx : x ∈ C.cyc n) : a.f n x ∈ D.cyc n := by
  cases n with
  | zero => trivial
  | succ n =>
    change D.d n (a.f (n + 1) x) = 0
    rw [← a.comm, show C.d n x = 0 from hx, map_zero]

def Hom.comp (b : Hom D E) (a : Hom C D) : Hom C E where
  f n := b.f n ∘ₗ a.f n
  comm n x := by
    change b.f n (a.f n (C.d n x)) = E.d n (b.f (n + 1) (a.f (n + 1) x))
    rw [a.comm, b.comm]

structure IsQuasiIso (a : Hom C D) : Prop where
  surj : ∀ n, ∀ y ∈ D.cyc n, ∃ x ∈ C.cyc n, y - a.f n x ∈ range (D.d n)
  inj : ∀ n, ∀ x ∈ C.cyc n, a.f n x ∈ range (D.d n) → x ∈ range (C.d n)

theorem IsQuasiIso.comp {b : Hom D E} {a : Hom C D} (hb : IsQuasiIso b) (ha : IsQuasiIso a) :
    IsQuasiIso (b.comp a) := by
  refine ⟨fun n z hz => ?_, fun n x hx h => ha.inj n x hx (hb.inj n _ (a.map_cyc hx) h)⟩
  obtain ⟨y, hy, w, hw⟩ := hb.surj n z hz
  obtain ⟨x, hx, v, hv⟩ := ha.surj n y hy
  refine ⟨x, hx, w + b.f (n + 1) v, ?_⟩
  change E.d n (w + b.f (n + 1) v) = z - b.f n (a.f n x)
  rw [map_add, hw, ← b.comm, hv, map_sub]
  abel

theorem exists_lift [∀ n, Module.Projective Λ (G.X n)] {a : Hom C D} (ha : IsQuasiIso a)
    (g : Hom G D) : ∃ (h : Hom G C) (H : ∀ n, G.X n →ₗ[Λ] D.X (n + 1)),
      (∀ x, g.f 0 x = a.f 0 (h.f 0 x) + D.d 0 (H 0 x)) ∧
        ∀ n x, g.f (n + 1) x = a.f (n + 1) (h.f (n + 1) x) + D.d (n + 1) (H (n + 1) x) +
          H n (G.d n x) := by
  have lift : ∀ {P M N : Type u} [AddCommGroup P] [Module Λ P] [AddCommGroup M] [Module Λ M]
      [AddCommGroup N] [Module Λ N] [Module.Projective Λ P] (Φ : M →ₗ[Λ] N) (t : P →ₗ[Λ] N),
      (∀ x, t x ∈ range Φ) → ∃ s : P →ₗ[Λ] M, ∀ x, Φ (s x) = t x := by
    intro P M N _ _ _ _ _ _ _ Φ t ht
    obtain ⟨s, hs⟩ := Module.projective_lifting_property Φ.rangeRestrict
      (t.codRestrict (range Φ) ht) Φ.surjective_rangeRestrict
    exact ⟨s, fun x => congrArg Subtype.val (LinearMap.congr_fun hs x)⟩
  let Φ₀ : C.X 0 × D.X 1 →ₗ[Λ] D.X 0 := (a.f 0).coprod (D.d 0)
  obtain ⟨s₀, hs₀⟩ : ∃ s : G.X 0 →ₗ[Λ] C.X 0 × D.X 1, ∀ x, Φ₀ (s x) = g.f 0 x := by
    refine lift Φ₀ (g.f 0) fun x => ?_
    obtain ⟨c, -, w, hw⟩ := ha.surj 0 (g.f 0 x) trivial
    refine ⟨(c, w), ?_⟩
    change a.f 0 c + D.d 0 w = _
    rw [hw, add_sub_cancel]
  let Φ (n : ℕ) : C.X (n + 1) × D.X (n + 2) →ₗ[Λ] C.X n × D.X (n + 1) :=
    ((C.d n) ∘ₗ fst Λ _ _).prod ((a.f (n + 1)).coprod (D.d (n + 1)))
  let P (n : ℕ) (s : G.X n →ₗ[Λ] C.X n × D.X (n + 1))
      (s' : G.X (n + 1) →ₗ[Λ] C.X (n + 1) × D.X (n + 2)) : Prop :=
    ∀ x, C.d n (s' x).1 = (s (G.d n x)).1 ∧
      a.f (n + 1) (s' x).1 + D.d (n + 1) (s' x).2 = g.f (n + 1) x - (s (G.d n x)).2
  have first : ∃ s₁, P 0 s₀ s₁ := by
    have ht (x : G.X 1) :
        ((s₀ (G.d 0 x)).1, g.f 1 x - (s₀ (G.d 0 x)).2) ∈ range (Φ 0) := by
      have e : a.f 0 (s₀ (G.d 0 x)).1 = D.d 0 (g.f 1 x - (s₀ (G.d 0 x)).2) := by
        have : a.f 0 (s₀ (G.d 0 x)).1 + D.d 0 (s₀ (G.d 0 x)).2 = g.f 0 (G.d 0 x) := hs₀ _
        rw [map_sub, ← g.comm, ← this, add_sub_cancel_right]
      obtain ⟨c', hc'⟩ := ha.inj 0 (s₀ (G.d 0 x)).1 trivial ⟨_, e.symm⟩
      have hz : g.f 1 x - (s₀ (G.d 0 x)).2 - a.f 1 c' ∈ D.cyc 1 := by
        change D.d 0 _ = 0
        rw [map_sub, ← a.comm, hc', e, sub_self]
      obtain ⟨c'', hc'', w, hw⟩ := ha.surj 1 _ hz
      refine ⟨(c' + c'', w), Prod.ext ?_ ?_⟩
      · change C.d 0 (c' + c'') = _
        rw [map_add, hc', show C.d 0 c'' = 0 from hc'', add_zero]
      · change a.f 1 (c' + c'') + D.d 1 w = _
        rw [map_add, hw]
        abel_nf
    obtain ⟨s₁, hs₁⟩ := lift (Φ 0)
      (((fst Λ _ _ ∘ₗ s₀) ∘ₗ G.d 0).prod (g.f 1 - (snd Λ _ _ ∘ₗ s₀) ∘ₗ G.d 0)) ht
    exact ⟨s₁, fun x => ⟨congrArg Prod.fst (hs₁ x), congrArg Prod.snd (hs₁ x)⟩⟩
  have step : ∀ n s s', P n s s' → ∃ s'', P (n + 1) s' s'' := by
    intro n s s' h
    have ht (x : G.X (n + 2)) : ((s' (G.d (n + 1) x)).1,
        g.f (n + 2) x - (s' (G.d (n + 1) x)).2) ∈ range (Φ (n + 1)) := by
      have hc : (s' (G.d (n + 1) x)).1 ∈ C.cyc (n + 1) := by
        change C.d n _ = 0
        rw [(h _).1, G.d_d, map_zero, Prod.fst_zero]
      have e : a.f (n + 1) (s' (G.d (n + 1) x)).1 =
          D.d (n + 1) (g.f (n + 2) x - (s' (G.d (n + 1) x)).2) := by
        have := (h (G.d (n + 1) x)).2
        rw [G.d_d, map_zero, Prod.snd_zero, sub_zero] at this
        rw [map_sub, ← g.comm, ← this, add_sub_cancel_right]
      obtain ⟨c', hc'⟩ := ha.inj (n + 1) _ hc ⟨_, e.symm⟩
      have hz : g.f (n + 2) x - (s' (G.d (n + 1) x)).2 - a.f (n + 2) c' ∈ D.cyc (n + 2) := by
        change D.d (n + 1) _ = 0
        rw [map_sub, ← a.comm, hc', e, sub_self]
      obtain ⟨c'', hc'', w, hw⟩ := ha.surj (n + 2) _ hz
      refine ⟨(c' + c'', w), Prod.ext ?_ ?_⟩
      · change C.d (n + 1) (c' + c'') = _
        rw [map_add, hc', show C.d (n + 1) c'' = 0 from hc'', add_zero]
      · change a.f (n + 2) (c' + c'') + D.d (n + 2) w = _
        rw [map_add, hw]
        abel_nf
    obtain ⟨s'', hs⟩ := lift (Φ (n + 1))
      (((fst Λ _ _ ∘ₗ s') ∘ₗ G.d (n + 1)).prod
        (g.f (n + 2) - (snd Λ _ _ ∘ₗ s') ∘ₗ G.d (n + 1))) ht
    exact ⟨s'', fun x => ⟨congrArg Prod.fst (hs x), congrArg Prod.snd (hs x)⟩⟩
  choose s₁ hs₁ using first
  choose next hnext using step
  let T : ∀ n, {p : (G.X n →ₗ[Λ] C.X n × D.X (n + 1)) ×
      (G.X (n + 1) →ₗ[Λ] C.X (n + 1) × D.X (n + 2)) // P n p.1 p.2} :=
    Nat.rec ⟨(s₀, s₁), hs₁⟩ fun n p =>
      ⟨(p.1.2, next n p.1.1 p.1.2 p.2), hnext n p.1.1 p.1.2 p.2⟩
  have hsucc (n : ℕ) : (T (n + 1)).1.1 = (T n).1.2 := rfl
  refine ⟨⟨fun n => fst Λ _ _ ∘ₗ (T n).1.1, fun n x => ?_⟩, fun n => snd Λ _ _ ∘ₗ (T n).1.1,
    fun x => (hs₀ x).symm, fun n x => ?_⟩
  · change ((T n).1.1 (G.d n x)).1 = C.d n ((T (n + 1)).1.1 x).1
    rw [hsucc]
    exact ((T n).2 x).1.symm
  · change g.f (n + 1) x = a.f (n + 1) ((T (n + 1)).1.1 x).1 +
      D.d (n + 1) ((T (n + 1)).1.1 x).2 + ((T n).1.1 (G.d n x)).2
    rw [hsucc, ((T n).2 x).2, sub_add_cancel]

def shiftX (F : Cx Λ) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => F.X n

instance shiftGroup (F : Cx Λ) : ∀ n, AddCommGroup (shiftX F n)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | n + 1 => inferInstanceAs (AddCommGroup (F.X n))

instance shiftModule (F : Cx Λ) : ∀ n, Module Λ (shiftX F n)
  | 0 => inferInstanceAs (Module Λ PUnit.{u + 1})
  | n + 1 => inferInstanceAs (Module Λ (F.X n))

def coneD (h : Hom F G) : ∀ n, shiftX F (n + 1) × G.X (n + 1) →ₗ[Λ] shiftX F n × G.X n
  | 0 => (0 : F.X 0 × G.X 1 →ₗ[Λ] PUnit.{u + 1}).prod ((h.f 0).coprod (G.d 0))
  | n + 1 => ((-F.d n) ∘ₗ fst Λ (F.X (n + 1)) (G.X (n + 2))).prod
      ((h.f (n + 1)).coprod (G.d (n + 1)))

def cone (h : Hom F G) : Cx Λ where
  X n := shiftX F n × G.X n
  d := coneD h
  d_d n z := by
    cases n with
    | zero =>
      obtain ⟨x, y⟩ := z
      change F.X 1 at x
      change G.X 2 at y
      refine Prod.ext (Subsingleton.elim (α := PUnit) _ _) ?_
      change h.f 0 (-F.d 0 x) + G.d 0 (h.f 1 x + G.d 1 y) = 0
      rw [map_add, G.d_d, add_zero, map_neg, h.comm, neg_add_cancel]
    | succ n =>
      obtain ⟨x, y⟩ := z
      change F.X (n + 2) at x
      change G.X (n + 3) at y
      refine Prod.ext ?_ ?_
      · change -F.d n (-F.d (n + 1) x) = 0
        rw [map_neg, neg_neg, F.d_d]
      · change h.f (n + 1) (-F.d (n + 1) x) + G.d (n + 1) (h.f (n + 2) x + G.d (n + 2) y) = 0
        rw [map_add, G.d_d, add_zero, map_neg, h.comm, neg_add_cancel]

structure IsShortExact (i : Hom C D) (q : Hom D E) : Prop where
  injective : ∀ n, Injective (i.f n)
  surjective : ∀ n, Surjective (q.f n)
  exact : ∀ n, Exact (i.f n) (q.f n)

def coneMapF (b : Hom G D) (q : Hom D E) (H : ∀ n, F.X n →ₗ[Λ] D.X (n + 1)) :
    ∀ n, shiftX F n × G.X n →ₗ[Λ] E.X n
  | 0 => (q.f 0 ∘ₗ b.f 0) ∘ₗ snd Λ PUnit.{u + 1} (G.X 0)
  | n + 1 => (-(q.f (n + 1) ∘ₗ H n)).coprod (q.f (n + 1) ∘ₗ b.f (n + 1))

theorem exists_quasiIso_cone {i : Hom C D} {q : Hom D E} (s : IsShortExact i q) {a : Hom F C}
    (ha : IsQuasiIso a) {b : Hom G D} (hb : IsQuasiIso b) (h : Hom F G)
    (H : ∀ n, F.X n →ₗ[Λ] D.X (n + 1))
    (H₀ : ∀ x, i.f 0 (a.f 0 x) = b.f 0 (h.f 0 x) + D.d 0 (H 0 x))
    (H₁ : ∀ n x, i.f (n + 1) (a.f (n + 1) x) =
      b.f (n + 1) (h.f (n + 1) x) + D.d (n + 1) (H (n + 1) x) + H n (F.d n x)) :
    ∃ φ : Hom (cone h) E, IsQuasiIso φ := by
  have qi (n : ℕ) (c : C.X n) : q.f n (i.f n c) = 0 := (s.exact n).apply_apply_eq_zero c
  have comm : ∀ n (z : shiftX F (n + 1) × G.X (n + 1)),
      coneMapF b q H n (coneD h n z) = E.d n (coneMapF b q H (n + 1) z) := by
    intro n z
    cases n with
    | zero =>
      obtain ⟨x, y⟩ := z
      change F.X 0 at x
      change G.X 1 at y
      change q.f 0 (b.f 0 (h.f 0 x + G.d 0 y)) = E.d 0 (-q.f 1 (H 0 x) + q.f 1 (b.f 1 y))
      have e : b.f 0 (h.f 0 x) = i.f 0 (a.f 0 x) - D.d 0 (H 0 x) := by
        rw [H₀, add_sub_cancel_right]
      rw [map_add (b.f 0), map_add (q.f 0), map_add (E.d 0), map_neg, b.comm, q.comm, e,
        map_sub, qi, zero_sub, q.comm]
    | succ n =>
      obtain ⟨x, y⟩ := z
      change F.X (n + 1) at x
      change G.X (n + 2) at y
      change -q.f (n + 1) (H n (-F.d n x)) + q.f (n + 1) (b.f (n + 1) (h.f (n + 1) x +
        G.d (n + 1) y)) = E.d (n + 1) (-q.f (n + 2) (H (n + 1) x) + q.f (n + 2) (b.f (n + 2) y))
      have e : b.f (n + 1) (h.f (n + 1) x) =
          i.f (n + 1) (a.f (n + 1) x) - D.d (n + 1) (H (n + 1) x) - H n (F.d n x) := by
        rw [H₁]
        abel
      rw [map_neg (H n), map_neg (q.f (n + 1)), neg_neg, map_add (b.f (n + 1)),
        map_add (q.f (n + 1)), map_add (E.d (n + 1)), map_neg (E.d (n + 1)), e, map_sub, map_sub,
        qi, b.comm, q.comm, q.comm]
      abel
  refine ⟨⟨coneMapF b q H, comm⟩, ?_, ?_⟩
  · intro n z hz
    cases n with
    | zero =>
      obtain ⟨w, hw⟩ := s.surjective 0 z
      obtain ⟨y, -, v, hv⟩ := hb.surj 0 w trivial
      refine ⟨(PUnit.unit, y), trivial, q.f 1 v, ?_⟩
      change E.d 0 (q.f 1 v) = z - q.f 0 (b.f 0 y)
      rw [← q.comm, hv, map_sub, hw]
    | succ n =>
      obtain ⟨w, hw⟩ := s.surjective (n + 1) z
      obtain ⟨c, hc⟩ := (s.exact n (D.d n w)).1 (by
        rw [q.comm, hw]
        exact hz)
      have hcc : c ∈ C.cyc n := by
        cases n with
        | zero => trivial
        | succ n =>
          refine s.injective n ?_
          rw [map_zero, i.comm, hc, D.d_d]
      obtain ⟨x, hx, c', hc'⟩ := ha.surj n c hcc
      set w' := w - i.f (n + 1) c' with hw'
      have hqw : q.f (n + 1) w' = z := by rw [hw', map_sub, qi, sub_zero, hw]
      have hdw : D.d n w' = i.f n (a.f n x) := by
        rw [hw', map_sub, ← i.comm, hc', map_sub, hc, sub_sub_cancel]
      have hbh : D.d n (w' - H n x) = b.f n (h.f n x) := by
        cases n with
        | zero =>
          rw [map_sub, hdw, H₀, add_sub_cancel_right]
        | succ n =>
          rw [map_sub, hdw, H₁, show F.d n x = 0 from hx, map_zero, add_zero,
            add_sub_cancel_right]
      obtain ⟨y₀, hy₀⟩ := hb.inj n (h.f n x) (h.map_cyc hx) ⟨_, hbh⟩
      have hcy : w' - H n x - b.f (n + 1) y₀ ∈ D.cyc (n + 1) := by
        change D.d n _ = 0
        rw [map_sub, hbh, ← b.comm, hy₀, sub_self]
      obtain ⟨y₁, hy₁, v, hv⟩ := hb.surj (n + 1) _ hcy
      refine ⟨(-x, y₀ + y₁), ?_, q.f (n + 2) v, ?_⟩
      · change coneD h n (-x, y₀ + y₁) = 0
        have h1 : h.f n (-x) + G.d n (y₀ + y₁) = 0 := by
          rw [map_add, show G.d n y₁ = 0 from hy₁, add_zero, hy₀, map_neg, neg_add_cancel]
        cases n with
        | zero => exact Prod.ext (Subsingleton.elim (α := PUnit) _ _) h1
        | succ n =>
          refine Prod.ext ?_ h1
          change -F.d n (-x) = 0
          rw [map_neg, neg_neg]
          exact hx
      · change E.d (n + 1) (q.f (n + 2) v) =
          z - (-q.f (n + 1) (H n (-x)) + q.f (n + 1) (b.f (n + 1) (y₀ + y₁)))
        rw [← q.comm, hv, map_sub, map_sub, map_sub, hqw, map_neg (H n), map_neg (q.f (n + 1)),
          neg_neg, map_add (b.f (n + 1)), map_add (q.f (n + 1))]
        abel
  · rintro n z hz ⟨e, he⟩
    obtain ⟨v, rfl⟩ := s.surjective (n + 1) e
    cases n with
    | zero =>
      obtain ⟨p, y⟩ := z
      change G.X 0 at y
      change E.d 0 (q.f 1 v) = q.f 0 (b.f 0 y) at he
      obtain ⟨c, hc⟩ := (s.exact 0 (b.f 0 y - D.d 0 v)).1 (by
        rw [map_sub, q.comm, he, sub_self])
      obtain ⟨x₁, -, c'', hc''⟩ := ha.surj 0 c trivial
      have hic : i.f 0 c = b.f 0 (h.f 0 x₁) + D.d 0 (H 0 x₁ + i.f 1 c'') := by
        rw [map_add, ← add_assoc, ← H₀, ← i.comm, hc'', map_sub, add_sub_cancel]
      have hb' : b.f 0 (y - h.f 0 x₁) = D.d 0 (v + H 0 x₁ + i.f 1 c'') := by
        rw [map_sub, add_assoc v, map_add (D.d 0), sub_eq_iff_eq_add, add_assoc,
          add_comm (D.d 0 (H 0 x₁ + i.f 1 c'')), ← hic, hc, add_sub_cancel]
      obtain ⟨y₂, hy₂⟩ := hb.inj 0 (y - h.f 0 x₁) trivial ⟨_, hb'.symm⟩
      refine ⟨(x₁, y₂), Prod.ext (Subsingleton.elim (α := PUnit) _ _) ?_⟩
      change h.f 0 x₁ + G.d 0 y₂ = y
      rw [hy₂, add_sub_cancel]
    | succ n =>
      obtain ⟨x, y⟩ := z
      change F.X n at x
      change G.X (n + 1) at y
      change E.d (n + 1) (q.f (n + 2) v) = -q.f (n + 1) (H n x) + q.f (n + 1) (b.f (n + 1) y) at he
      have hz' : coneD h n (x, y) = 0 := hz
      have hxc : x ∈ F.cyc n := by
        cases n with
        | zero => trivial
        | succ n => exact neg_eq_zero.1 (congrArg Prod.fst hz')
      have hxy : h.f n x + G.d n y = 0 := by
        cases n with
        | zero => exact congrArg Prod.snd hz'
        | succ n => exact congrArg Prod.snd hz'
      obtain ⟨c, hc⟩ := (s.exact (n + 1) (b.f (n + 1) y - H n x - D.d (n + 1) v)).1 (by
        rw [map_sub, map_sub, q.comm, he]
        abel)
      have hH : i.f n (a.f n x) = b.f n (h.f n x) + D.d n (H n x) := by
        cases n with
        | zero => exact H₀ x
        | succ n => rw [H₁, show F.d n x = 0 from hxc, map_zero, add_zero]
      have hdc : C.d n c = -a.f n x := by
        refine s.injective n ?_
        rw [i.comm, hc, map_neg, map_sub, map_sub, D.d_d, sub_zero, ← b.comm,
          show G.d n y = -h.f n x from eq_neg_of_add_eq_zero_right hxy, map_neg, hH]
        abel
      obtain ⟨x₀, hx₀⟩ := ha.inj n x hxc ⟨-c, by rw [map_neg, hdc, neg_neg]⟩
      have hcx : c + a.f (n + 1) x₀ ∈ C.cyc (n + 1) := by
        change C.d n _ = 0
        rw [map_add, hdc, ← a.comm, hx₀, neg_add_cancel]
      obtain ⟨x₁, hx₁, c'', hc''⟩ := ha.surj (n + 1) _ hcx
      set t := x₁ - x₀ with ht
      have hdt : F.d n t = -x := by
        rw [ht, map_sub, show F.d n x₁ = 0 from hx₁, hx₀, zero_sub]
      have hct : C.d (n + 1) c'' = c - a.f (n + 1) t := by
        rw [hc'', ht, map_sub (a.f (n + 1))]
        abel
      have hic : i.f (n + 1) c = b.f (n + 1) (h.f (n + 1) t) + D.d (n + 1) (H (n + 1) t) - H n x +
          D.d (n + 1) (i.f (n + 2) c'') := by
        rw [← i.comm, hct, map_sub (i.f (n + 1)), H₁, hdt, map_neg]
        abel
      have hb' : b.f (n + 1) (y - h.f (n + 1) t) =
          D.d (n + 1) (v + H (n + 1) t + i.f (n + 2) c'') := by
        have e : b.f (n + 1) y = i.f (n + 1) c + H n x + D.d (n + 1) v := by
          rw [hc]
          abel
        rw [map_sub, e, hic, map_add, map_add]
        abel
      have hcy : y - h.f (n + 1) t ∈ G.cyc (n + 1) := by
        change G.d n _ = 0
        rw [map_sub, ← h.comm, hdt, map_neg, sub_neg_eq_add, add_comm, hxy]
      obtain ⟨y₂, hy₂⟩ := hb.inj (n + 1) _ hcy ⟨_, hb'.symm⟩
      refine ⟨(t, y₂), Prod.ext ?_ ?_⟩
      · change -F.d n t = x
        rw [hdt, neg_neg]
      · change h.f (n + 1) t + G.d (n + 1) y₂ = y
        rw [hy₂, add_sub_cancel]

structure HasFiniteModel (C : Cx Λ) : Prop where
  exists_model : ∃ (F : Cx Λ), (∀ n, Module.Free Λ (F.X n)) ∧ (∀ n, Module.Finite Λ (F.X n)) ∧
    (∃ N, ∀ n, N ≤ n → Subsingleton (F.X n)) ∧ ∃ a : Hom F C, IsQuasiIso a

theorem HasFiniteModel.of_quasiIso {C D : Cx Λ} (h : HasFiniteModel C) {a : Hom C D}
    (ha : IsQuasiIso a) : HasFiniteModel D := by
  obtain ⟨F, h₁, h₂, h₃, b, hb⟩ := h.exists_model
  exact ⟨F, h₁, h₂, h₃, a.comp b, ha.comp hb⟩

theorem HasFiniteModel.of_shortExact {i : Hom C D} {q : Hom D E} (s : IsShortExact i q)
    (hC : HasFiniteModel C) (hD : HasFiniteModel D) : HasFiniteModel E := by
  obtain ⟨F, hF, hF', ⟨M, hM⟩, a, ha⟩ := hC.exists_model
  obtain ⟨G, hG, hG', ⟨N, hN⟩, b, hb⟩ := hD.exists_model
  obtain ⟨h, H, H₀, H₁⟩ := exists_lift hb (i.comp a)
  obtain ⟨φ, hφ⟩ := exists_quasiIso_cone s ha hb h H H₀ H₁
  have free : ∀ n, Module.Free Λ (shiftX F n) := fun
    | 0 => inferInstanceAs (Module.Free Λ PUnit.{u + 1})
    | n + 1 => hF n
  have fin : ∀ n, Module.Finite Λ (shiftX F n) := fun
    | 0 => inferInstanceAs (Module.Finite Λ PUnit.{u + 1})
    | n + 1 => hF' n
  refine ⟨cone h, fun n => ?_, fun n => ?_, ⟨max (M + 1) N, fun n hn => ?_⟩, φ, hφ⟩
  · exact inferInstanceAs (Module.Free Λ (shiftX F n × G.X n))
  · exact inferInstanceAs (Module.Finite Λ (shiftX F n × G.X n))
  · have h₁ : Subsingleton (shiftX F n) := by
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact hM n (by omega)
    have h₂ := hN n (by omega)
    exact inferInstanceAs (Subsingleton (shiftX F n × G.X n))

def sum (C D : Cx Λ) : Cx Λ where
  X n := C.X n × D.X n
  d n := (C.d n).prodMap (D.d n)
  d_d n x := Prod.ext (C.d_d n x.1) (D.d_d n x.2)

theorem mem_cyc_sum {C D : Cx Λ} {n : ℕ} {z : C.X n × D.X n} :
    z ∈ (C.sum D).cyc n ↔ z.1 ∈ C.cyc n ∧ z.2 ∈ D.cyc n := by
  cases n with
  | zero => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  | succ n => exact Prod.ext_iff

theorem HasFiniteModel.sum {C D : Cx Λ} (hC : HasFiniteModel C) (hD : HasFiniteModel D) :
    HasFiniteModel (C.sum D) := by
  obtain ⟨F, _, _, ⟨M, hM⟩, a, ha⟩ := hC.exists_model
  obtain ⟨G, _, _, ⟨N, hN⟩, b, hb⟩ := hD.exists_model
  let c : Hom (F.sum G) (C.sum D) :=
    ⟨fun n => (a.f n).prodMap (b.f n), fun n x => Prod.ext (a.comm n x.1) (b.comm n x.2)⟩
  refine ⟨F.sum G, fun n => inferInstanceAs (Module.Free Λ (F.X n × G.X n)),
    fun n => inferInstanceAs (Module.Finite Λ (F.X n × G.X n)), ⟨max M N, fun n hn => ?_⟩, c, ?_, ?_⟩
  · have := hM n (by omega)
    have := hN n (by omega)
    exact inferInstanceAs (Subsingleton (F.X n × G.X n))
  · intro n z hz
    obtain ⟨h₁, h₂⟩ := mem_cyc_sum.1 hz
    obtain ⟨x, hx, v, hv⟩ := ha.surj n z.1 h₁
    obtain ⟨y, hy, w, hw⟩ := hb.surj n z.2 h₂
    exact ⟨(x, y), mem_cyc_sum.2 ⟨hx, hy⟩, (v, w), Prod.ext hv hw⟩
  · rintro n z hz ⟨w, hw⟩
    obtain ⟨h₁, h₂⟩ := mem_cyc_sum.1 hz
    obtain ⟨v, hv⟩ := ha.inj n z.1 h₁ ⟨w.1, congrArg Prod.fst hw⟩
    obtain ⟨v', hv'⟩ := hb.inj n z.2 h₂ ⟨w.2, congrArg Prod.snd hw⟩
    exact ⟨(v, v'), Prod.ext hv hv'⟩

structure IsDominated (C : Cx Λ) : Prop where
  exists_domination : ∃ (F : Cx Λ), (∀ n, Module.Free Λ (F.X n)) ∧
    (∀ n, Module.Finite Λ (F.X n)) ∧ (∃ N, ∀ n, N ≤ n → Subsingleton (F.X n)) ∧
    ∃ (h : Hom C F) (r : Hom F C) (H : ∀ n, C.X n →ₗ[Λ] C.X (n + 1)),
      (∀ x, x = r.f 0 (h.f 0 x) + C.d 0 (H 0 x)) ∧
        ∀ n x, x = r.f (n + 1) (h.f (n + 1) x) + C.d (n + 1) (H (n + 1) x) + H n (C.d n x)

theorem HasFiniteModel.isDominated_of_retract {C D : Cx Λ} [∀ n, Module.Projective Λ (C.X n)]
    (hD : HasFiniteModel D) (i : Hom C D) (r : Hom D C) (P : ∀ n, C.X n →ₗ[Λ] C.X (n + 1))
    (P₀ : ∀ x, x = r.f 0 (i.f 0 x) + C.d 0 (P 0 x))
    (P₁ : ∀ n x, x = r.f (n + 1) (i.f (n + 1) x) + C.d (n + 1) (P (n + 1) x) + P n (C.d n x)) :
    IsDominated C := by
  obtain ⟨F, hF, hF', hN, a, ha⟩ := hD.exists_model
  obtain ⟨h, H, H₀, H₁⟩ := exists_lift ha i
  refine ⟨F, hF, hF', hN, h, r.comp a, fun n => P n + r.f (n + 1) ∘ₗ H n, fun x => ?_,
    fun n x => ?_⟩
  · change x = r.f 0 (a.f 0 (h.f 0 x)) + C.d 0 (P 0 x + r.f 1 (H 0 x))
    conv_lhs => rw [P₀ x, H₀ x]
    rw [map_add (r.f 0), r.comm, map_add (C.d 0)]
    abel
  · change x = r.f (n + 1) (a.f (n + 1) (h.f (n + 1) x)) +
      C.d (n + 1) (P (n + 1) x + r.f (n + 2) (H (n + 1) x)) +
        (P n (C.d n x) + r.f (n + 1) (H n (C.d n x)))
    conv_lhs => rw [P₁ n x, H₁ n x]
    rw [map_add (r.f (n + 1)), map_add (r.f (n + 1)), r.comm, map_add (C.d (n + 1))]
    abel

end Cx

end Novikov.Fibering.Finiteness
