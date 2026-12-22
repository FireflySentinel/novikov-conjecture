module

public import Novikov.HomotopySphere.OddSurgery.Wu.CupI
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality

namespace Novikov.HomotopySphere.OddSurgery.Wu

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

local notation "F" => ZMod 2

def cycles (A : Set X) : (d : ℕ) → Submodule F (Chains F X d)
  | 0 => ⊤
  | d + 1 => (supportedIn F A d).comap (boundary F d)

def boundaries (A : Set X) (d : ℕ) : Submodule F (Chains F X d) :=
  LinearMap.range (boundary F d) ⊔ supportedIn F A d

lemma mem_cycles_succ {A : Set X} {d : ℕ} {c : Chains F X (d + 1)} :
    c ∈ cycles A (d + 1) ↔ boundary F d c ∈ supportedIn F A d := Iff.rfl

lemma boundary_boundary (d : ℕ) (c : Chains F X (d + 2)) :
    boundary F d (boundary F (d + 1) c) = 0 :=
  (singularComplex F X).d_sq d c

lemma boundary_supported {A : Set X} {d : ℕ} {c : Chains F X (d + 1)}
    (hc : c ∈ supportedIn F A (d + 1)) : boundary F d c ∈ supportedIn F A d :=
  (supportedComplex F A).d_mem hc

lemma boundary_mem_cycles (A : Set X) (d : ℕ) (c : Chains F X (d + 1)) :
    boundary F d c ∈ cycles A d := by
  cases d with
  | zero => exact Submodule.mem_top
  | succ d =>
    rw [mem_cycles_succ, boundary_boundary]
    exact zero_mem _

lemma supported_le_cycles (A : Set X) (d : ℕ) : supportedIn F A d ≤ cycles A d := by
  cases d with
  | zero => exact le_top
  | succ d => exact fun c hc => boundary_supported hc

lemma boundaries_le_cycles (A : Set X) (d : ℕ) : boundaries A d ≤ cycles A d :=
  sup_le (fun _ ⟨e, he⟩ => he ▸ boundary_mem_cycles A d e) (supported_le_cycles A d)

lemma boundary_mem_boundaries (A : Set X) (d : ℕ) (c : Chains F X (d + 1)) :
    boundary F d c ∈ boundaries A d :=
  Submodule.mem_sup_left ⟨c, rfl⟩

lemma supported_mem_boundaries {A : Set X} {d : ℕ} {c : Chains F X d}
    (hc : c ∈ supportedIn F A d) : c ∈ boundaries A d :=
  Submodule.mem_sup_right hc

lemma mem_boundaries {A : Set X} {d : ℕ} {c : Chains F X d} :
    c ∈ boundaries A d ↔ ∃ e : Chains F X (d + 1), ∃ a ∈ supportedIn F A d,
      boundary F d e + a = c := by
  rw [boundaries, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨e, rfl⟩, a, ha, h⟩
    exact ⟨e, a, ha, h⟩
  · rintro ⟨e, a, ha, h⟩
    exact ⟨_, ⟨e, rfl⟩, a, ha, h⟩

lemma push_supported (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) {d : ℕ}
    {c : Chains F X d} (hc : c ∈ supportedIn F A d) : push F f d c ∈ supportedIn F B d :=
  push_supportedIn F f h d hc

lemma push_mem_cycles (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) {d : ℕ}
    {c : Chains F X d} (hc : c ∈ cycles A d) : push F f d c ∈ cycles B d := by
  cases d with
  | zero => exact Submodule.mem_top
  | succ d =>
    rw [mem_cycles_succ, ← push_boundary]
    exact push_supported f h hc

lemma push_mem_boundaries (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) {d : ℕ}
    {c : Chains F X d} (hc : c ∈ boundaries A d) : push F f d c ∈ boundaries B d := by
  obtain ⟨e, a, ha, rfl⟩ := mem_boundaries.1 hc
  rw [map_add, push_boundary]
  exact add_mem (boundary_mem_boundaries B d _) (supported_mem_boundaries (push_supported f h ha))

def RelInj (f : C(X, Y)) (A : Set X) (B : Set Y) : Prop :=
  ∀ d, ∀ x ∈ cycles A d, push F f d x ∈ boundaries B d → x ∈ boundaries A d

def RelSurj (f : C(X, Y)) (A : Set X) (B : Set Y) : Prop :=
  ∀ d, ∀ y ∈ cycles B d, ∃ x ∈ cycles A d, y - push F f d x ∈ boundaries B d

def IsRelCocycle (A : Set X) (q : ℕ) (u : Cochain F X q) : Prop :=
  ∀ c ∈ boundaries A q, u c = 0

lemma IsRelCocycle.coboundary_eq_zero {A : Set X} {q : ℕ} {u : Cochain F X q}
    (h : IsRelCocycle A q u) : coboundary F q u = 0 :=
  LinearMap.ext fun c => h _ (boundary_mem_boundaries A q c)

lemma IsRelCocycle.vanishes {A : Set X} {q : ℕ} {u : Cochain F X q} (h : IsRelCocycle A q u) :
    ∀ c ∈ supportedIn F A q, u c = 0 :=
  fun c hc => h c (supported_mem_boundaries hc)

lemma isRelCocycle_of {A : Set X} {q : ℕ} {u : Cochain F X q} (h : coboundary F q u = 0)
    (hA : ∀ c ∈ supportedIn F A q, u c = 0) : IsRelCocycle A q u := by
  intro c hc
  obtain ⟨e, a, ha, rfl⟩ := mem_boundaries.1 hc
  rw [map_add, hA a ha, add_zero]
  exact LinearMap.congr_fun h e

lemma exists_factor {V W Z : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z] (T : V →ₗ[F] W) (g : V →ₗ[F] Z)
    (h : LinearMap.ker T ≤ LinearMap.ker g) : ∃ v : W →ₗ[F] Z, v ∘ₗ T = g := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨v, hv⟩ := LinearMap.exists_extend (g ∘ₗ s)
  refine ⟨v, LinearMap.ext fun x => ?_⟩
  have h1 := LinearMap.congr_fun hv ⟨T x, LinearMap.mem_range_self T x⟩
  change v (T x) = g (s ⟨T x, _⟩) at h1
  have h2 : T (s ⟨T x, LinearMap.mem_range_self T x⟩) = T x :=
    congrArg Subtype.val (LinearMap.congr_fun hs ⟨T x, LinearMap.mem_range_self T x⟩)
  have h3 : s ⟨T x, LinearMap.mem_range_self T x⟩ - x ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, h2, sub_self]
  have h4 := h h3
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h4
  rw [LinearMap.comp_apply, h1, h4]

lemma exists_coboundary_of_cycles {A : Set X} {q : ℕ} {u : Cochain F X (q + 1)}
    (h : ∀ c ∈ cycles A (q + 1), u c = 0) :
    ∃ ψ : Cochain F X q, (∀ c ∈ supportedIn F A q, ψ c = 0) ∧ coboundary F q ψ = u := by
  let T : Chains F X (q + 1) × supportedIn F A q →ₗ[F] Chains F X q :=
    (boundary F q).coprod (supportedIn F A q).subtype
  obtain ⟨ψ, hψ⟩ := exists_factor (V := Chains F X (q + 1) × supportedIn F A q) T
    (u ∘ₗ LinearMap.fst F (Chains F X (q + 1)) (supportedIn F A q)) fun p hp => by
    have h0 : boundary F q p.1 + p.2.1 = 0 := hp
    refine h p.1 ?_
    rw [mem_cycles_succ, eq_neg_of_add_eq_zero_left h0]
    exact neg_mem p.2.2
  refine ⟨ψ, fun c hc => ?_, LinearMap.ext fun c => ?_⟩
  · have := LinearMap.congr_fun hψ (0, ⟨c, hc⟩)
    change ψ (boundary F q 0 + c) = u 0 at this
    rwa [map_zero, zero_add, map_zero] at this
  · have := LinearMap.congr_fun hψ (c, 0)
    change ψ (boundary F q c + 0) = u c at this
    rwa [add_zero] at this

lemma square_isRelCocycle {A : Set X} {i q n : ℕ} {u : Cochain F X q} (h : IsRelCocycle A q u) :
    IsRelCocycle A n (square i q n u) := by
  refine isRelCocycle_of ?_ (square_vanishes A i q n u h.vanishes)
  have h0 : square (i + 1) (q + 1) (n + 1) (0 : Cochain F X (q + 1)) = 0 := by
    rw [square, cup_zero_left, map_zero, cup_zero_left, add_zero]
  rw [coboundary_square, h.coboundary_eq_zero, h0]

lemma square_add_coboundary {A : Set X} {i q n : ℕ} {v : Cochain F X (q + 1)}
    {ψ : Cochain F X q} (hv : IsRelCocycle A (q + 1) v)
    (hψ : ∀ c ∈ supportedIn F A q, ψ c = 0) {x : Chains F X (n + 1)} (hx : x ∈ cycles A (n + 1)) :
    square i (q + 1) (n + 1) (v + coboundary F q ψ) x = square i (q + 1) (n + 1) v x := by
  set w := coboundary F q ψ with hw
  have hwco : coboundary F (q + 1) w = 0 := by rw [hw, coboundary_coboundary']
  have hsq (z : Cochain F X (q + 1)) (hz : coboundary F (q + 1) z = 0) :
      square i (q + 1) (n + 1) z = cup i (q + 1) (q + 1) (n + 1) z z := by
    rw [square, hz, cup_zero_right, add_zero]
  have hvw : coboundary F (q + 1) (v + w) = 0 := by
    rw [map_add, hv.coboundary_eq_zero, hwco, add_zero]
  have hcross : cup i (q + 1) (q + 1) (n + 1) v w + cup i (q + 1) (q + 1) (n + 1) w v =
      coboundary F n (cup (i + 1) (q + 1) (q + 1) n v w) := by
    rw [coboundary_cup, hv.coboundary_eq_zero, hwco, cup_zero_left, cup_zero_right, add_zero,
      zero_add, lowerCup_succ]
  obtain ⟨η, hηA, hη⟩ : ∃ η : Cochain F X n, (∀ c ∈ supportedIn F A n, η c = 0) ∧
      square i (q + 1) (n + 1) w = coboundary F n η := by
    cases i with
    | zero =>
      refine ⟨cup 0 q (q + 1) n ψ w, cup_vanishes A _ _ _ _ _ _ hψ, ?_⟩
      rw [hsq w hwco, coboundary_cup, hwco, cup_zero_right, lowerCup_zero, add_zero, add_zero]
    | succ i =>
      exact ⟨square i q n ψ, square_vanishes A _ _ _ _ hψ, (coboundary_square i q n ψ).symm⟩
  have e : square i (q + 1) (n + 1) (v + w) = square i (q + 1) (n + 1) v +
      coboundary F n (η + cup (i + 1) (q + 1) (q + 1) n v w) := by
    rw [map_add, ← hη, ← hcross, hsq _ hvw, hsq v hv.coboundary_eq_zero, hsq w hwco,
      cup_add_left, cup_add_right, cup_add_right]
    abel
  have h0 : (η + cup (i + 1) (q + 1) (q + 1) n v w) (boundary F n x) = 0 := by
    rw [LinearMap.add_apply, hηA _ hx, cup_vanishes A _ _ _ _ v w hv.vanishes _ hx, add_zero]
  rw [e, LinearMap.add_apply]
  exact (congrArg (square i (q + 1) (n + 1) v x + ·) h0).trans (add_zero _)

def Vanishing (A : Set X) (q s : ℕ) : Prop :=
  ∀ u : Cochain F X q, IsRelCocycle A q u → ∀ n, q + s = n → ∀ x ∈ cycles A n,
    square (q - s) q n u x = 0

lemma isRelCocycle_comp_push {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B) {q : ℕ}
    {v : Cochain F Y q} (hv : IsRelCocycle B q v) : IsRelCocycle A q (v ∘ₗ push F f q) :=
  fun _ hc => hv _ (push_mem_boundaries f h hc)

lemma square_eq_of_eq_on_cycles {A : Set X} {i q n : ℕ} {u v : Cochain F X (q + 1)}
    (hv : IsRelCocycle A (q + 1) v) (h : ∀ c ∈ cycles A (q + 1), u c = v c)
    {x : Chains F X (n + 1)} (hx : x ∈ cycles A (n + 1)) :
    square i (q + 1) (n + 1) u x = square i (q + 1) (n + 1) v x := by
  obtain ⟨ψ, hψ, e⟩ := exists_coboundary_of_cycles (u := u - v) (A := A)
    fun c hc => by rw [LinearMap.sub_apply, h c hc, sub_self]
  have eu : u = v + coboundary F q ψ := by
    rw [e]
    abel
  rw [eu, square_add_coboundary hv hψ hx]

lemma exists_cocycle_lift {f : C(X, Y)} {A : Set X} {B : Set Y} (hf : RelInj f A B) {q : ℕ}
    {u : Cochain F X q} (hu : IsRelCocycle A q u) :
    ∃ v : Cochain F Y q, IsRelCocycle B q v ∧ ∀ c ∈ cycles A q, v (push F f q c) = u c := by
  let T : cycles A q × boundaries B q →ₗ[F] Chains F Y q :=
    (push F f q ∘ₗ (cycles A q).subtype).coprod (boundaries B q).subtype
  obtain ⟨v, hv⟩ := exists_factor (V := cycles A q × boundaries B q) T (u ∘ₗ (cycles A q).subtype ∘ₗ
      LinearMap.fst F (cycles A q) (boundaries B q)) fun p hp => by
    have h0 : push F f q p.1.1 + p.2.1 = 0 := hp
    refine hu _ (hf _ _ p.1.2 ?_)
    change push F f q p.1.1 ∈ boundaries B q
    rw [eq_neg_of_add_eq_zero_left h0]
    exact neg_mem p.2.2
  refine ⟨v, fun b hb => ?_, fun c hc => ?_⟩
  · have := LinearMap.congr_fun hv (0, ⟨b, hb⟩)
    change v (push F f q 0 + b) = u 0 at this
    rwa [map_zero, zero_add, map_zero] at this
  · have := LinearMap.congr_fun hv (⟨c, hc⟩, 0)
    change v (push F f q c + 0) = u c at this
    rwa [add_zero] at this

lemma Vanishing.of_relInj {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B)
    (hf : RelInj f A B) {q s : ℕ} (hv : Vanishing B (q + 1) s) : Vanishing A (q + 1) s := by
  intro u hu n hn x hx
  obtain ⟨v, hvc, huv⟩ := exists_cocycle_lift hf hu
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨q + s, by omega⟩
  rw [square_eq_of_eq_on_cycles (isRelCocycle_comp_push h hvc) (fun c hc => (huv c hc).symm) hx,
    square_push, LinearMap.comp_apply]
  exact hv v hvc _ hn _ (push_mem_cycles f h hx)

lemma Vanishing.of_relSurj {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B)
    {q s : ℕ} (hf : ∀ y ∈ cycles B (q + s), ∃ x ∈ cycles A (q + s),
      y - push F f (q + s) x ∈ boundaries B (q + s))
    (hv : Vanishing A q s) : Vanishing B q s := by
  intro v hvc n hn y hy
  subst hn
  obtain ⟨x, hx, hxy⟩ := hf y hy
  have h0 := square_isRelCocycle (i := q - s) (n := q + s) hvc _ hxy
  rw [map_sub, sub_eq_zero] at h0
  rw [h0]
  have := hv _ (isRelCocycle_comp_push h hvc) _ rfl x hx
  rwa [square_push] at this

def Small (A : Set X) (d : ℕ) : Prop :=
  ∀ z ∈ cycles A d, ∀ z' ∈ cycles A d,
    z ∈ boundaries A d ∨ z' ∈ boundaries A d ∨ z - z' ∈ boundaries A d

lemma Small.of_relSurj {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B)
    (hf : RelSurj f A B) {d : ℕ} (hs : Small A d) : Small B d := by
  intro z hz z' hz'
  obtain ⟨x, hx, e⟩ := hf d z hz
  obtain ⟨x', hx', e'⟩ := hf d z' hz'
  rcases hs x hx x' hx' with h1 | h1 | h1
  · refine Or.inl ?_
    have := add_mem e (push_mem_boundaries f h h1)
    rwa [sub_add_cancel] at this
  · refine Or.inr (Or.inl ?_)
    have := add_mem e' (push_mem_boundaries f h h1)
    rwa [sub_add_cancel] at this
  · refine Or.inr (Or.inr ?_)
    have := add_mem (sub_mem e e') (push_mem_boundaries f h h1)
    have e1 : z - push F f d x - (z' - push F f d x') + push F f d (x - x') = z - z' := by
      rw [map_sub]
      abel
    rwa [e1] at this

lemma Small.of_relInj {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B)
    (hf : RelInj f A B) {d : ℕ} (hs : Small B d) : Small A d := by
  intro z hz z' hz'
  rcases hs _ (push_mem_cycles f h hz) _ (push_mem_cycles f h hz') with h1 | h1 | h1
  · exact Or.inl (hf d z hz h1)
  · exact Or.inr (Or.inl (hf d z' hz' h1))
  · refine Or.inr (Or.inr (hf d _ (sub_mem hz hz') ?_))
    rwa [map_sub]

lemma relSurj_comp {Z : Type u} [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {A : Set X}
    {B : Set Y} {C : Set Z} (hg : MapsTo g B C) (h1 : RelSurj f A B) (h2 : RelSurj g B C) :
    RelSurj (g.comp f) A C := by
  intro d z hz
  obtain ⟨y, hy, e⟩ := h2 d z hz
  obtain ⟨x, hx, e'⟩ := h1 d y hy
  refine ⟨x, hx, ?_⟩
  have := add_mem e (push_mem_boundaries g hg e')
  rwa [map_sub, sub_add_sub_cancel, push_comp] at this

lemma relInj_comp {Z : Type u} [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {A : Set X}
    {B : Set Y} {C : Set Z} (hf : MapsTo f A B) (h1 : RelInj f A B) (h2 : RelInj g B C) :
    RelInj (g.comp f) A C := by
  intro d x hx h
  rw [← push_comp] at h
  exact h1 d x hx (h2 d _ (push_mem_cycles f hf hx) h)

lemma exists_of_quasiIso {f : C(X, Y)} (hf : (inducedMap F f).QuasiIso) :
    (∀ d, ∀ y ∈ cycles (∅ : Set Y) d, ∃ x ∈ cycles (∅ : Set X) d,
      ∃ β : Chains F Y (d + 1), y - push F f d x = boundary F d β) ∧
    ∀ d, ∀ x ∈ cycles (∅ : Set X) d, (∃ β : Chains F Y (d + 1), push F f d x = boundary F d β) →
      ∃ e : Chains F X (d + 1), x = boundary F d e := by
  have hcyc {Z : Type u} [TopologicalSpace Z] (d : ℕ) (c : Chains F Z d) :
      c ∈ cycles (∅ : Set Z) d ↔ c ∈ (singularComplex F Z).cycles d := by
    cases d with
    | zero => exact Iff.rfl
    | succ d =>
      rw [mem_cycles_succ]
      have h0 : supportedIn F (∅ : Set Z) d = ⊥ := eq_bot_iff.2
        (supported_le fun σ hσ => (hσ (vertex 0)).elim)
      rw [h0, Submodule.mem_bot]
      exact Iff.rfl
  constructor
  · intro d y hy
    have hy' := (hcyc d y).1 hy
    obtain ⟨a, ha⟩ := (hf d).2 ((singularComplex F Y).cycleClass y hy')
    obtain ⟨x, hx, rfl⟩ := (singularComplex F X).exists_representative d a
    refine ⟨x, (hcyc d x).2 hx, ?_⟩
    obtain ⟨β, hβ⟩ := ((singularComplex F Y).cycleClass_eq_iff _ _).1 ha
    change boundary F d β = push F f d x - y at hβ
    exact ⟨-β, (neg_sub _ _).symm.trans ((congrArg Neg.neg hβ.symm).trans (map_neg _ _).symm)⟩
  · intro d x hx ⟨β, hβ⟩
    have hx' := (hcyc d x).1 hx
    have h0 : (inducedMap F f).homologyMap d ((singularComplex F X).cycleClass x hx') = 0 := by
      exact ((singularComplex F Y).cycleClass_eq_zero_iff
        ((inducedMap F f).maps_cycles hx')).2 ⟨β, hβ.symm⟩
    rw [← map_zero ((inducedMap F f).homologyMap d)] at h0
    obtain ⟨e, he⟩ := ((singularComplex F X).cycleClass_eq_zero_iff hx').1 ((hf d).1 h0)
    exact ⟨e, he.symm⟩

lemma relIso_of_quasiIso {f : C(X, Y)} {A : Set X} {B : Set Y} (h : MapsTo f A B)
    (hf : (inducedMap F f).QuasiIso) {g : C(A, B)} (hg : (inducedMap F g).QuasiIso)
    (hfg : (Chains.inclusion B).comp g = f.comp (Chains.inclusion A)) :
    RelSurj f A B ∧ RelInj f A B := by
  obtain ⟨hs, hi⟩ := exists_of_quasiIso hf
  obtain ⟨hsA, hiA⟩ := exists_of_quasiIso hg
  have hzero {Z : Type u} [TopologicalSpace Z] (W : Set Z) (d : ℕ) (c : Chains F W d)
      (hc : push F (Chains.inclusion W) d c ∈ cycles (∅ : Set Z) d) :
      c ∈ cycles (∅ : Set W) d := by
    cases d with
    | zero => exact Submodule.mem_top
    | succ d =>
      have h0 : supportedIn F (∅ : Set Z) d = ⊥ := eq_bot_iff.2
        (supported_le fun σ hσ => (hσ (vertex 0)).elim)
      rw [mem_cycles_succ, h0, Submodule.mem_bot, ← push_boundary] at hc
      rw [mem_cycles_succ]
      have h1 : boundary F d c = 0 :=
        injective_push F (Chains.inclusion W) Subtype.val_injective d (hc.trans (map_zero _).symm)
      rw [h1]
      exact zero_mem _
  have hcomp (d : ℕ) (c : Chains F A d) :
      push F (Chains.inclusion B) d (push F g d c) =
        push F f d (push F (Chains.inclusion A) d c) := by
    rw [push_comp, push_comp, hfg]
  have surjA : ∀ d, ∀ b ∈ supportedIn F B d, b ∈ cycles (∅ : Set Y) d →
      ∃ a ∈ supportedIn F A d, a ∈ cycles (∅ : Set X) d ∧
        ∃ β ∈ supportedIn F B (d + 1), b - push F f d a = boundary F d β := by
    intro d b hb hbz
    rw [← range_push_inclusion] at hb
    obtain ⟨b', rfl⟩ := hb
    obtain ⟨x, hx, β, hβ⟩ := hsA d b' (hzero B d b' hbz)
    refine ⟨_, push_inclusion_mem F A x,
      push_mem_cycles (Chains.inclusion A) (mapsTo_empty _ _) hx,
      _, push_inclusion_mem F B β, ?_⟩
    rw [← hcomp, ← map_sub, hβ, push_boundary]
  have injA : ∀ d, ∀ a ∈ supportedIn F A d, a ∈ cycles (∅ : Set X) d →
      (∃ β ∈ supportedIn F B (d + 1), push F f d a = boundary F d β) →
        ∃ α ∈ supportedIn F A (d + 1), a = boundary F d α := by
    intro d a ha haz ⟨β, hβ, e⟩
    rw [← range_push_inclusion] at ha hβ
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨β', rfl⟩ := hβ
    obtain ⟨e', he'⟩ := hiA d a' (hzero A d a' haz) ⟨β', by
      refine injective_push F (Chains.inclusion B) Subtype.val_injective d ?_
      rw [hcomp, e, push_boundary]⟩
    exact ⟨_, push_inclusion_mem F A e', by rw [he', push_boundary]⟩
  have hpush {d : ℕ} {a : Chains F X d} (ha : a ∈ supportedIn F A d) :
      push F f d a ∈ supportedIn F B d := push_supported f h ha
  constructor
  · intro d y hy
    cases d with
    | zero =>
      obtain ⟨x, -, γ, e⟩ := hs 0 y Submodule.mem_top
      exact ⟨x, Submodule.mem_top, e ▸ boundary_mem_boundaries B 0 γ⟩
    | succ d =>
      obtain ⟨a, ha, haz, β, hβ, e⟩ := surjA d _ hy (boundary_mem_cycles ∅ d y)
      have e1 : push F f d a = boundary F d (y - β) := by
        rw [map_sub, ← e, sub_sub_cancel]
      obtain ⟨w, hw⟩ := hi d a haz ⟨_, e1⟩
      have hz : y - β - push F f (d + 1) w ∈ cycles (∅ : Set Y) (d + 1) := by
        rw [mem_cycles_succ, map_sub, ← push_boundary, ← hw, e1, sub_self]
        exact zero_mem _
      obtain ⟨z, hz', γ, eγ⟩ := hs (d + 1) _ hz
      refine ⟨w + z, ?_, ?_⟩
      · rw [mem_cycles_succ, map_add, ← hw]
        have h0 : supportedIn F (∅ : Set X) d = ⊥ := eq_bot_iff.2
          (supported_le fun σ hσ => (hσ (vertex 0)).elim)
        rw [mem_cycles_succ, h0, Submodule.mem_bot] at hz'
        rw [hz', add_zero]
        exact ha
      · have ey : y - push F f (d + 1) (w + z) = boundary F (d + 1) γ + β := by
          rw [← eγ, map_add]
          abel
        rw [ey]
        exact add_mem (boundary_mem_boundaries B _ _) (supported_mem_boundaries hβ)
  · intro d x hx hb
    obtain ⟨γ, β, hβ, e⟩ := mem_boundaries.1 hb
    cases d with
    | zero =>
      obtain ⟨a, ha, -, β', -, e'⟩ := surjA 0 β hβ Submodule.mem_top
      have e1 : push F f 0 (x - a) = boundary F 0 (γ + β') := by
        rw [map_sub, map_add, ← e, ← e']
        abel
      obtain ⟨w, hw⟩ := hi 0 (x - a) Submodule.mem_top ⟨_, e1⟩
      have ex : x = boundary F 0 w + a := by
        rw [← hw, sub_add_cancel]
      rw [ex]
      exact add_mem (boundary_mem_boundaries A 0 _) (supported_mem_boundaries ha)
    | succ d =>
      have hdx : push F f d (boundary F d x) = boundary F d β := by
        rw [push_boundary, ← e, map_add, boundary_boundary, zero_add]
      obtain ⟨α, hα, e1⟩ := injA d _ hx (boundary_mem_cycles ∅ d x) ⟨β, hβ, hdx⟩
      have h0 : boundary F d (β - push F f (d + 1) α) = 0 := by
        rw [map_sub, ← hdx, ← push_boundary, ← e1, sub_self]
      obtain ⟨a, ha, haz, β', -, e'⟩ := surjA (d + 1) (β - push F f (d + 1) α)
        (sub_mem hβ (hpush hα)) (by
          rw [mem_cycles_succ, h0]
          exact zero_mem _)
      have e2 : push F f (d + 1) (x - α - a) = boundary F (d + 1) (γ + β') := by
        rw [map_sub, map_sub, map_add, ← e, ← e']
        abel
      have hcyc : x - α - a ∈ cycles (∅ : Set X) (d + 1) := by
        have h1 : boundary F d a = 0 := by
          have h2 : supportedIn F (∅ : Set X) d = ⊥ := eq_bot_iff.2
            (supported_le fun σ hσ => (hσ (vertex 0)).elim)
          rw [mem_cycles_succ, h2, Submodule.mem_bot] at haz
          exact haz
        rw [mem_cycles_succ, map_sub, map_sub, ← e1, sub_self, h1, sub_zero]
        exact zero_mem _
      obtain ⟨w, hw⟩ := hi (d + 1) _ hcyc ⟨_, e2⟩
      have ex : x = boundary F (d + 1) w + (α + a) := by
        rw [← hw]
        abel
      rw [ex]
      exact add_mem (boundary_mem_boundaries A _ _)
        (supported_mem_boundaries (add_mem hα ha))

lemma excision_relSurj_relInj {f : C(X, Y)} {U : Set Y} (hU : IsOpen U) (hf : IsOpenEmbedding f)
    (hc : range f ∪ U = univ) : RelSurj f (f ⁻¹' U) U ∧ RelInj f (f ⁻¹' U) U := by
  have hq := Relative.excision F f hU hf hc
  have hcyc {Z : Type u} [TopologicalSpace Z] (A : Set Z) (d : ℕ) (c : Chains F Z d) :
      (supportedComplex F A).projection.f d c ∈ (Relative.complex F A).cycles d ↔
        c ∈ cycles A d := by
    cases d with
    | zero => exact iff_of_true Submodule.mem_top Submodule.mem_top
    | succ d => exact (supportedComplex F A).projection_mem_cycles
  have hbd {Z : Type u} [TopologicalSpace Z] (A : Set Z) (d : ℕ) (c : Chains F Z d) :
      (supportedComplex F A).projection.f d c ∈ (Relative.complex F A).boundaries d ↔
        c ∈ boundaries A d := by
    refine (supportedComplex F A).projection_mem_boundaries.trans ?_
    rw [mem_boundaries]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨e, _, he, add_sub_cancel _ _⟩
    · rintro ⟨e, a, ha, rfl⟩
      exact ⟨e, (add_sub_cancel_left (boundary F d e) a).symm ▸ ha⟩
  have hmap (d : ℕ) (x : Chains F X d) :
      (Relative.inducedMap F (f ⁻¹' U) U f fun _ h => h).f d
        ((supportedComplex F (f ⁻¹' U)).projection.f d x) =
      (supportedComplex F U).projection.f d (push F f d x) := rfl
  constructor
  · intro d y hy
    have hy' := (hcyc U d y).2 hy
    obtain ⟨a, ha⟩ := (hq d).2 ((Relative.complex F U).cycleClass _ hy')
    obtain ⟨z, hz, rfl⟩ := (Relative.complex F (f ⁻¹' U)).exists_representative d a
    obtain ⟨x, rfl⟩ := (supportedComplex F (f ⁻¹' U)).shortExact.surjective d z
    refine ⟨x, (hcyc _ d x).1 hz, (hbd U d _).1 ?_⟩
    have h1 := neg_mem (((Relative.complex F U).cycleClass_eq_iff _ _).1 ha)
    rw [neg_sub] at h1
    have e : (supportedComplex F U).projection.f d (y - push F f d x) =
        (supportedComplex F U).projection.f d y -
          (supportedComplex F U).projection.f d (push F f d x) := map_sub _ _ _
    exact Eq.mpr (congrArg (· ∈ (Relative.complex F U).boundaries d) e) h1
  · intro d x hx hb
    have hx' := (hcyc _ d x).2 hx
    have h0 : (Relative.inducedMap F (f ⁻¹' U) U f fun _ h => h).homologyMap d
        ((Relative.complex F (f ⁻¹' U)).cycleClass _ hx') = 0 := by
      rw [ChainMap.homologyMap_cycleClass, (Relative.complex F U).cycleClass_eq_zero_iff]
      exact (hbd U d _).2 hb
    rw [← map_zero ((Relative.inducedMap F (f ⁻¹' U) U f fun _ h => h).homologyMap d)] at h0
    exact (hbd _ d x).1
      (((Relative.complex F (f ⁻¹' U)).cycleClass_eq_zero_iff hx').1 ((hq d).1 h0))

end Novikov.HomotopySphere.OddSurgery.Wu
