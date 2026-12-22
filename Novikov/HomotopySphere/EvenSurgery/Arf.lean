module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Set

@[expose] public section

namespace Novikov.HomotopySphere.EvenSurgery

open Submodule Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

structure QuadraticRefinement (B : LinearMap.BilinForm (ZMod 2) V) where
  toFun : V → ZMod 2
  isAlt : B.IsAlt
  map_add : ∀ x y, toFun (x + y) = toFun x + toFun y + B x y

variable {B : LinearMap.BilinForm (ZMod 2) V}

theorem zmodTwo_eq_one {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  revert h
  revert a
  decide

theorem add_self_eq_zero_of_zmodTwo (x : V) : x + x = 0 :=
  ZModModule.add_self x

theorem symm_of_isAlt (hB : B.IsAlt) (x y : V) : B x y = B y x := by
  rw [← hB.neg_eq x y, CharTwo.neg_eq]

def planeSpan (p : V × V) : Submodule (ZMod 2) V :=
  span (ZMod 2) {p.1, p.2}

def frameSpan : List (V × V) → Submodule (ZMod 2) V
  | [] => ⊥
  | p :: L => planeSpan p ⊔ frameSpan L

def Orthogonal (B : LinearMap.BilinForm (ZMod 2) V) (p s : V × V) : Prop :=
  B p.1 s.1 = 0 ∧ B p.1 s.2 = 0 ∧ B p.2 s.1 = 0 ∧ B p.2 s.2 = 0

structure IsFrame (B : LinearMap.BilinForm (ZMod 2) V) (L : List (V × V)) : Prop where
  hyperbolic : ∀ p ∈ L, B p.1 p.2 = 1
  orthogonal : L.Pairwise (Orthogonal B)

def planeProj (B : LinearMap.BilinForm (ZMod 2) V) (p : V × V) : V →ₗ[ZMod 2] V :=
  (B.flip p.2).smulRight p.1 + (B.flip p.1).smulRight p.2

def frameProj (B : LinearMap.BilinForm (ZMod 2) V) : List (V × V) → V →ₗ[ZMod 2] V
  | [] => 0
  | p :: L => planeProj B p + frameProj B L

def arfSum (q : QuadraticRefinement B) (L : List (V × V)) : ZMod 2 :=
  (L.map fun p => q.toFun p.1 * q.toFun p.2).sum

theorem planeProj_apply (p : V × V) (x : V) :
    planeProj B p x = B x p.2 • p.1 + B x p.1 • p.2 := rfl

theorem frameProj_cons (p : V × V) (L : List (V × V)) (x : V) :
    frameProj B (p :: L) x = planeProj B p x + frameProj B L x := rfl

theorem frameProj_append (L M : List (V × V)) (x : V) :
    frameProj B (L ++ M) x = frameProj B L x + frameProj B M x := by
  induction L with
  | nil => simp [frameProj]
  | cons p L ih => rw [List.cons_append, frameProj_cons, frameProj_cons, ih, add_assoc]

theorem fst_mem_planeSpan (p : V × V) : p.1 ∈ planeSpan p :=
  subset_span (Set.mem_insert _ _)

theorem snd_mem_planeSpan (p : V × V) : p.2 ∈ planeSpan p :=
  subset_span (Set.mem_insert_of_mem _ rfl)

theorem planeSpan_le_iff (p : V × V) (W : Submodule (ZMod 2) V) :
    planeSpan p ≤ W ↔ p.1 ∈ W ∧ p.2 ∈ W := by
  simp [planeSpan, span_le, Set.insert_subset_iff]

theorem planeProj_mem (p : V × V) (x : V) : planeProj B p x ∈ planeSpan p :=
  add_mem (smul_mem _ _ (fst_mem_planeSpan p)) (smul_mem _ _ (snd_mem_planeSpan p))

theorem frameProj_mem (L : List (V × V)) (x : V) : frameProj B L x ∈ frameSpan L := by
  induction L with
  | nil => simp [frameProj, frameSpan]
  | cons p L ih => exact add_mem (mem_sup_left (planeProj_mem p x)) (mem_sup_right ih)

theorem frameSpan_append (L M : List (V × V)) :
    frameSpan (L ++ M) = frameSpan L ⊔ frameSpan M := by
  induction L with
  | nil => simp [frameSpan]
  | cons p L ih => rw [List.cons_append, frameSpan, frameSpan, ih, sup_assoc]

theorem frameSpan_perm {L M : List (V × V)} (h : L.Perm M) : frameSpan L = frameSpan M := by
  induction h with
  | nil => rfl
  | cons p _ ih => rw [frameSpan, frameSpan, ih]
  | swap p s L => simp only [frameSpan, sup_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem arfSum_perm (q : QuadraticRefinement B) {L M : List (V × V)} (h : L.Perm M) :
    arfSum q L = arfSum q M :=
  (h.map _).sum_eq

theorem arfSum_append (q : QuadraticRefinement B) (L M : List (V × V)) :
    arfSum q (L ++ M) = arfSum q L + arfSum q M := by
  simp [arfSum]

theorem isFrame_perm (hB : B.IsAlt) {L M : List (V × V)} (h : L.Perm M) (hL : IsFrame B L) :
    IsFrame B M :=
  ⟨fun p hp => hL.hyperbolic p (h.mem_iff.mpr hp),
    hL.orthogonal.perm h fun {_ _} ⟨h₁, h₂, h₃, h₄⟩ =>
      ⟨(symm_of_isAlt hB _ _).trans h₁, (symm_of_isAlt hB _ _).trans h₃,
        (symm_of_isAlt hB _ _).trans h₂, (symm_of_isAlt hB _ _).trans h₄⟩⟩

theorem isFrame_cons {p : V × V} {L : List (V × V)} :
    IsFrame B (p :: L) ↔ B p.1 p.2 = 1 ∧ (∀ s ∈ L, Orthogonal B p s) ∧ IsFrame B L := by
  constructor
  · intro h
    have h' := List.pairwise_cons.mp h.orthogonal
    exact ⟨h.hyperbolic p List.mem_cons_self, h'.1,
      fun s hs => h.hyperbolic s (List.mem_cons_of_mem _ hs), h'.2⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun s hs => ?_, List.pairwise_cons.mpr ⟨h₂, h₃.orthogonal⟩⟩
    obtain rfl | hs := List.mem_cons.mp hs
    exacts [h₁, h₃.hyperbolic s hs]

theorem orthogonal_planeSpan {p s : V × V} (h : Orthogonal B p s) {x y : V}
    (hx : x ∈ planeSpan p) (hy : y ∈ planeSpan s) : B x y = 0 := by
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
  obtain ⟨c, d, rfl⟩ := mem_span_pair.mp hy
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp [h₁, h₂, h₃, h₄]

theorem orthogonal_frameSpan {p : V × V} {L : List (V × V)} (h : ∀ s ∈ L, Orthogonal B p s)
    {x y : V} (hx : x ∈ planeSpan p) (hy : y ∈ frameSpan L) : B x y = 0 := by
  induction L generalizing y with
  | nil => simp [(mem_bot _).mp hy]
  | cons s L ih =>
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hy
    rw [map_add, orthogonal_planeSpan (h s List.mem_cons_self) hx hu,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) hv, add_zero]

theorem planeProj_eq_self (hB : B.IsAlt) {p : V × V} (hp : B p.1 p.2 = 1) {x : V}
    (hx : x ∈ planeSpan p) : planeProj B p x = x := by
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
  have hp' : B p.2 p.1 = 1 := (symm_of_isAlt hB _ _).trans hp
  simp [planeProj_apply, hp, hp', hB p.1, hB p.2]

theorem planeProj_eq_zero {p : V × V} {x : V} (h₁ : B x p.1 = 0) (h₂ : B x p.2 = 0) :
    planeProj B p x = 0 := by
  simp [planeProj_apply, h₁, h₂]

theorem frameProj_eq_zero {L : List (V × V)} {x : V} (h : ∀ y ∈ frameSpan L, B x y = 0) :
    frameProj B L x = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [frameProj_cons, planeProj_eq_zero (h _ (mem_sup_left (fst_mem_planeSpan p)))
      (h _ (mem_sup_left (snd_mem_planeSpan p))), ih fun y hy => h y (mem_sup_right hy),
      add_zero]

theorem frameProj_eq_self (hB : B.IsAlt) {L : List (V × V)} (hL : IsFrame B L) {x : V}
    (hx : x ∈ frameSpan L) : frameProj B L x = x := by
  induction L generalizing x with
  | nil => simp [(mem_bot _).mp hx, frameProj]
  | cons p L ih =>
    obtain ⟨hp, ho, hL'⟩ := isFrame_cons.mp hL
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
    have h₁ : planeProj B p v = 0 :=
      planeProj_eq_zero
        ((symm_of_isAlt hB _ _).trans (orthogonal_frameSpan ho (fst_mem_planeSpan p) hv))
        ((symm_of_isAlt hB _ _).trans (orthogonal_frameSpan ho (snd_mem_planeSpan p) hv))
    have h₂ : frameProj B L u = 0 := frameProj_eq_zero fun y hy => orthogonal_frameSpan ho hu hy
    rw [frameProj_cons, map_add, map_add, planeProj_eq_self hB hp hu, h₁, h₂, ih hL' hv,
      add_zero, zero_add]

theorem eq_zero_of_frame (hB : B.IsAlt) {L : List (V × V)} (hL : IsFrame B L) {x : V}
    (hx : x ∈ frameSpan L) (h : ∀ y ∈ frameSpan L, B x y = 0) : x = 0 := by
  rw [← frameProj_eq_self hB hL hx, frameProj_eq_zero h]

theorem exists_pairing_eq_one (hB : B.IsAlt) {L : List (V × V)} (hL : IsFrame B L) {x : V}
    (hx : x ∈ frameSpan L) (h : x ≠ 0) : ∃ y ∈ frameSpan L, B x y = 1 := by
  by_contra! hc
  exact h (eq_zero_of_frame hB hL hx fun y hy => by_contra fun h0 => hc y hy (zmodTwo_eq_one h0))

theorem isFrame_single {p : V × V} (hp : B p.1 p.2 = 1) : IsFrame B [p] :=
  isFrame_cons.mpr ⟨hp, by simp, ⟨by simp, List.Pairwise.nil⟩⟩

theorem frameSpan_single (p : V × V) : frameSpan [p] = planeSpan p := by
  simp [frameSpan]

theorem finrank_planeSpan (hB : B.IsAlt) {p : V × V} (hp : B p.1 p.2 = 1) :
    finrank (ZMod 2) (planeSpan p) = 2 := by
  have h : LinearIndependent (ZMod 2) ![p.1, p.2] := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    have hp' : B p.2 p.1 = 1 := (symm_of_isAlt hB _ _).trans hp
    have h₁ := congrArg (B p.1) hab
    have h₂ := congrArg (B p.2) hab
    simp [hp, hp', hB p.1, hB p.2] at h₁ h₂
    exact ⟨h₂, h₁⟩
  have h' := finrank_span_eq_card h
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at h'

theorem planeSpan_eq_of_le [FiniteDimensional (ZMod 2) V] (hB : B.IsAlt) {p s : V × V}
    (hp : B p.1 p.2 = 1) (hs : B s.1 s.2 = 1) (h₁ : p.1 ∈ planeSpan s)
    (h₂ : p.2 ∈ planeSpan s) : planeSpan p = planeSpan s :=
  eq_of_le_of_finrank_eq ((planeSpan_le_iff _ _).mpr ⟨h₁, h₂⟩)
    ((finrank_planeSpan hB hp).trans (finrank_planeSpan hB hs).symm)

theorem finrank_frameSpan [FiniteDimensional (ZMod 2) V] (hB : B.IsAlt) {L : List (V × V)}
    (hL : IsFrame B L) : finrank (ZMod 2) (frameSpan L) = 2 * L.length := by
  induction L with
  | nil => rw [frameSpan, finrank_bot, List.length_nil]
  | cons p L ih =>
    obtain ⟨hp, ho, hL'⟩ := isFrame_cons.mp hL
    have hd : planeSpan p ⊓ frameSpan L = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      rw [← planeProj_eq_self hB hp hx.1]
      exact planeProj_eq_zero
        ((symm_of_isAlt hB _ _).trans (orthogonal_frameSpan ho (fst_mem_planeSpan p) hx.2))
        ((symm_of_isAlt hB _ _).trans (orthogonal_frameSpan ho (snd_mem_planeSpan p) hx.2))
    have h := finrank_sup_add_finrank_inf_eq (planeSpan p) (frameSpan L)
    rw [hd, finrank_bot, add_zero, finrank_planeSpan hB hp, ih hL'] at h
    rw [frameSpan, h, List.length_cons]
    omega

theorem exists_frame [FiniteDimensional (ZMod 2) V] (hB : B.IsAlt)
    (W : Submodule (ZMod 2) V) (hW : ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0) :
    ∃ L, IsFrame B L ∧ frameSpan L = W := by
  induction hn : finrank (ZMod 2) W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases h0 : W = ⊥
    · exact ⟨[], ⟨by simp, List.Pairwise.nil⟩, h0.symm⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).mp h0
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ W, B x y = 1 := by
      by_contra! hc
      exact hx0 (hW x hx fun y hy => by_contra fun h => hc y hy (zmodTwo_eq_one h))
    have hyx : B y x = 1 := (symm_of_isAlt hB _ _).trans hxy
    let W' := W ⊓ LinearMap.ker (B x) ⊓ LinearMap.ker (B y)
    have hle : planeSpan (x, y) ≤ W := (planeSpan_le_iff _ _).mpr ⟨hx, hy⟩
    have hdec : ∀ w ∈ W, w + planeProj B (x, y) w ∈ W' := by
      intro w hw
      refine ⟨⟨add_mem hw (hle (planeProj_mem _ _)), ?_⟩, ?_⟩
      · change B x (w + planeProj B (x, y) w) = 0
        simp [planeProj_apply, hxy, hB x, symm_of_isAlt hB w x, CharTwo.add_self_eq_zero]
      · change B y (w + planeProj B (x, y) w) = 0
        simp [planeProj_apply, hyx, hB y, symm_of_isAlt hB w y, CharTwo.add_self_eq_zero]
    have horth : ∀ z ∈ W', ∀ a ∈ planeSpan (x, y), B z a = 0 := by
      intro z hz a ha
      obtain ⟨c, d, rfl⟩ := mem_span_pair.mp ha
      have h₁ : B z x = 0 := (symm_of_isAlt hB _ _).trans hz.1.2
      have h₂ : B z y = 0 := (symm_of_isAlt hB _ _).trans hz.2
      simp [h₁, h₂]
    have hreg : ∀ z ∈ W', (∀ w ∈ W', B z w = 0) → z = 0 := by
      intro z hz h
      refine hW z hz.1.1 fun w hw => ?_
      have e : w = (w + planeProj B (x, y) w) + planeProj B (x, y) w := by
        rw [add_assoc, add_self_eq_zero_of_zmodTwo, add_zero]
      rw [e, map_add, h _ (hdec w hw), horth z hz _ (planeProj_mem _ _), add_zero]
    have hlt : finrank (ZMod 2) W' < n := by
      rw [← hn]
      refine finrank_lt_finrank_of_lt (lt_of_le_of_ne (inf_le_left.trans inf_le_left) fun e => ?_)
      have hx' : x ∈ W' := e ▸ hx
      exact one_ne_zero (hyx.symm.trans hx'.2)
    obtain ⟨L, hL, hs⟩ := ih _ hlt W' hreg rfl
    have hLW : ∀ s ∈ L, s.1 ∈ W' ∧ s.2 ∈ W' := by
      intro s hs'
      have hsub : planeSpan s ≤ frameSpan L := by
        clear hs hL
        induction L with
        | nil => simp at hs'
        | cons t L ih' =>
          obtain rfl | h := List.mem_cons.mp hs'
          exacts [le_sup_left, (ih' h).trans le_sup_right]
      rw [hs] at hsub
      exact (planeSpan_le_iff _ _).mp hsub
    refine ⟨(x, y) :: L, isFrame_cons.mpr ⟨hxy, fun s hs' => ?_, hL⟩, ?_⟩
    · exact ⟨(hLW s hs').1.1.2, (hLW s hs').2.1.2, (hLW s hs').1.2, (hLW s hs').2.2⟩
    · rw [frameSpan, hs]
      refine le_antisymm (sup_le hle (inf_le_left.trans inf_le_left)) fun w hw => ?_
      have e : w = planeProj B (x, y) w + (w + planeProj B (x, y) w) := by
        rw [add_comm w, ← add_assoc, add_self_eq_zero_of_zmodTwo, zero_add]
      rw [e]
      exact add_mem (mem_sup_left (planeProj_mem _ _)) (mem_sup_right (hdec w hw))

theorem planeSpan_le_frameSpan {s : V × V} {L : List (V × V)} (h : s ∈ L) :
    planeSpan s ≤ frameSpan L := by
  induction L with
  | nil => simp at h
  | cons t L ih =>
    obtain rfl | h := List.mem_cons.mp h
    exacts [le_sup_left, (ih h).trans le_sup_right]

theorem exists_frame_append [FiniteDimensional (ZMod 2) V] (hB : B.IsAlt)
    {K A : List (V × V)} (hK : IsFrame B K) (hA : IsFrame B A)
    (hle : frameSpan A ≤ frameSpan K) :
    ∃ M, IsFrame B (A ++ M) ∧ frameSpan (A ++ M) = frameSpan K := by
  let W' := frameSpan K ⊓ ⨅ a ∈ frameSpan A, LinearMap.ker (B a)
  have hmem : ∀ z, z ∈ W' ↔ z ∈ frameSpan K ∧ ∀ a ∈ frameSpan A, B a z = 0 := by
    intro z
    simp [W', mem_iInf]
  have hdec : ∀ w ∈ frameSpan K, w + frameProj B A w ∈ W' := by
    intro w hw
    refine (hmem _).mpr ⟨add_mem hw (hle (frameProj_mem _ _)), fun a ha => ?_⟩
    have h : frameProj B A (w + frameProj B A w) = 0 := by
      rw [map_add, frameProj_eq_self hB hA (frameProj_mem _ _), add_self_eq_zero_of_zmodTwo]
    have key : ∀ (L : List (V × V)), IsFrame B L → ∀ z, frameProj B L z = 0 →
        ∀ a ∈ frameSpan L, B a z = 0 := by
      intro L
      induction L with
      | nil =>
        intro _ z _ a ha
        simp [(mem_bot _).mp ha]
      | cons p L ih =>
        intro hL z hz a ha
        obtain ⟨hp, ho, hL'⟩ := isFrame_cons.mp hL
        have hp' : B p.2 p.1 = 1 := (symm_of_isAlt hB _ _).trans hp
        have hzero : ∀ t ∈ planeSpan p, B t (frameProj B L z) = 0 :=
          fun t ht => orthogonal_frameSpan ho ht (frameProj_mem _ _)
        have h₁ := congrArg (B p.1) hz
        have h₂ := congrArg (B p.2) hz
        rw [frameProj_cons, map_add, hzero _ (fst_mem_planeSpan p), LinearMap.map_zero,
          add_zero, planeProj_apply] at h₁
        rw [frameProj_cons, map_add, hzero _ (snd_mem_planeSpan p), LinearMap.map_zero,
          add_zero, planeProj_apply] at h₂
        simp [hp, hp', hB p.1, hB p.2] at h₁ h₂
        have hpz : planeProj B p z = 0 := planeProj_eq_zero h₁ h₂
        rw [frameProj_cons, hpz, zero_add] at hz
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp ha
        obtain ⟨c, d, rfl⟩ := mem_span_pair.mp hu
        have e₁ : B p.1 z = 0 := (symm_of_isAlt hB _ _).trans h₁
        have e₂ : B p.2 z = 0 := (symm_of_isAlt hB _ _).trans h₂
        simp [e₁, e₂, ih hL' z hz v hv]
    exact key A hA _ h a ha
  have hreg : ∀ z ∈ W', (∀ w ∈ W', B z w = 0) → z = 0 := by
    intro z hz h
    obtain ⟨hzK, hzA⟩ := (hmem z).mp hz
    refine eq_zero_of_frame hB hK hzK fun w hw => ?_
    have e : w = (w + frameProj B A w) + frameProj B A w := by
      rw [add_assoc, add_self_eq_zero_of_zmodTwo, add_zero]
    rw [e, map_add, h _ (hdec w hw), symm_of_isAlt hB z, hzA _ (frameProj_mem _ _), add_zero]
  obtain ⟨M, hM, hs⟩ := exists_frame hB W' hreg
  have hMW : ∀ s ∈ M, s.1 ∈ W' ∧ s.2 ∈ W' := fun s hs' =>
    (planeSpan_le_iff _ _).mp (hs ▸ planeSpan_le_frameSpan hs')
  refine ⟨M, ⟨?_, List.pairwise_append.mpr ⟨hA.orthogonal, hM.orthogonal, fun a ha s hs' => ?_⟩⟩,
    ?_⟩
  · intro p hp
    obtain hp | hp := List.mem_append.mp hp
    exacts [hA.hyperbolic p hp, hM.hyperbolic p hp]
  · have h₁ := (hmem _).mp (hMW s hs').1
    have h₂ := (hmem _).mp (hMW s hs').2
    have ha₁ := planeSpan_le_frameSpan ha (fst_mem_planeSpan a)
    have ha₂ := planeSpan_le_frameSpan ha (snd_mem_planeSpan a)
    exact ⟨h₁.2 _ ha₁, h₂.2 _ ha₁, h₁.2 _ ha₂, h₂.2 _ ha₂⟩
  · rw [frameSpan_append, hs]
    refine le_antisymm (sup_le hle inf_le_left) fun w hw => ?_
    have e : w = frameProj B A w + (w + frameProj B A w) := by
      rw [add_comm w, ← add_assoc, add_self_eq_zero_of_zmodTwo, zero_add]
    rw [e]
    exact add_mem (mem_sup_left (frameProj_mem _ _)) (mem_sup_right (hdec w hw))

theorem arf_plane (q : QuadraticRefinement B) {p s : V × V} (hp : B p.1 p.2 = 1)
    (hs : B s.1 s.2 = 1) (h : planeSpan p = planeSpan s) :
    q.toFun p.1 * q.toFun p.2 = q.toFun s.1 * q.toFun s.2 := by
  obtain ⟨a, b, h₁⟩ := mem_span_pair.mp (show s.1 ∈ planeSpan p from h ▸ fst_mem_planeSpan s)
  obtain ⟨c, d, h₂⟩ := mem_span_pair.mp (show s.2 ∈ planeSpan p from h ▸ snd_mem_planeSpan s)
  have hp' : B p.2 p.1 = 1 := (symm_of_isAlt q.isAlt _ _).trans hp
  have e : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hsum : q.toFun (p.1 + p.2) = q.toFun p.1 + q.toFun p.2 + 1 := by rw [q.map_add, hp]
  rw [← h₁, ← h₂] at hs ⊢
  obtain h₃ | h₃ := e (q.toFun p.1) <;> obtain h₄ | h₄ := e (q.toFun p.2) <;>
    obtain rfl | rfl := e a <;> obtain rfl | rfl := e b <;> obtain rfl | rfl := e c <;>
    obtain rfl | rfl := e d <;>
    simp [hp, hp', q.isAlt p.1, q.isAlt p.2, CharTwo.add_self_eq_zero] at hs ⊢ <;>
    simp [hsum, h₃, h₄, CharTwo.add_self_eq_zero]

def ArfInvariantBelow (q : QuadraticRefinement B) (n : ℕ) : Prop :=
  ∀ L M : List (V × V), L.length < n → IsFrame B L → IsFrame B M →
    frameSpan L = frameSpan M → arfSum q L = arfSum q M

theorem length_eq_of_frameSpan_eq [FiniteDimensional (ZMod 2) V] (hB : B.IsAlt)
    {L M : List (V × V)} (hL : IsFrame B L) (hM : IsFrame B M) (h : frameSpan L = frameSpan M) :
    L.length = M.length := by
  have h₁ := finrank_frameSpan hB hL
  have h₂ := finrank_frameSpan hB hM
  rw [h] at h₁
  omega

theorem arfSum_eq_of_common_plane [FiniteDimensional (ZMod 2) V] (q : QuadraticRefinement B)
    {L M As Bs : List (V × V)} {a b : V × V} (ih : ArfInvariantBelow q L.length)
    (hL : IsFrame B L) (hM : IsFrame B M) (hW : frameSpan L = frameSpan M)
    (hLa : L.Perm (a :: As)) (hMb : M.Perm (b :: Bs)) (hne : As ≠ [])
    (h : planeSpan a = planeSpan b) : arfSum q L = arfSum q M := by
  have hB := q.isAlt
  have hL' := isFrame_perm hB hLa hL
  have hM' := isFrame_perm hB hMb hM
  obtain ⟨ha, hao, hAs⟩ := isFrame_cons.mp hL'
  obtain ⟨hb, hbo, hBs⟩ := isFrame_cons.mp hM'
  have hlen := hLa.length_eq
  rw [List.length_cons] at hlen
  have hpos : 0 < As.length := List.length_pos_of_ne_nil hne
  have hsplit : frameSpan (a :: As) = frameSpan (b :: Bs) :=
    (frameSpan_perm hLa).symm.trans (hW.trans (frameSpan_perm hMb))
  have half : ∀ {a b : V × V} {As Bs : List (V × V)}, IsFrame B (b :: Bs) →
      (∀ s ∈ As, Orthogonal B a s) → planeSpan a = planeSpan b →
      frameSpan (a :: As) = frameSpan (b :: Bs) → frameSpan As ≤ frameSpan Bs := by
    intro a b As Bs hM hao h hsplit x hx
    have hxW : x ∈ frameSpan (b :: Bs) := hsplit ▸ mem_sup_right hx
    have hxb : ∀ y ∈ planeSpan b, B x y = 0 := fun y hy =>
      (symm_of_isAlt hB _ _).trans (orthogonal_frameSpan hao (h ▸ hy) hx)
    have e := frameProj_eq_self hB hM hxW
    rw [frameProj_cons, planeProj_eq_zero (hxb _ (fst_mem_planeSpan b))
      (hxb _ (snd_mem_planeSpan b)), zero_add] at e
    exact e ▸ frameProj_mem _ _
  have hrest : frameSpan As = frameSpan Bs :=
    le_antisymm (half hM' hao h hsplit) (half hL' hbo h.symm hsplit.symm)
  have h₁ : arfSum q [a] = arfSum q [b] := by
    simpa [arfSum] using arf_plane q ha hb h
  have h₂ : arfSum q As = arfSum q Bs := ih As Bs (by omega) hAs hBs hrest
  rw [arfSum_perm q hLa, arfSum_perm q hMb]
  change arfSum q ([a] ++ As) = arfSum q ([b] ++ Bs)
  rw [arfSum_append, arfSum_append, h₁, h₂]

theorem isFrame_pair {p s : V × V} (hp : B p.1 p.2 = 1) (hs : B s.1 s.2 = 1)
    (h : Orthogonal B p s) : IsFrame B [p, s] :=
  isFrame_cons.mpr ⟨hp, by simpa using h, isFrame_single hs⟩

theorem arfSum_eq_of_length_two [FiniteDimensional (ZMod 2) V] (q : QuadraticRefinement B)
    {L M : List (V × V)} (ih : ArfInvariantBelow q L.length) (hn : L.length = 2)
    (hL : IsFrame B L) (hM : IsFrame B M) (hW : frameSpan L = frameSpan M) :
    arfSum q L = arfSum q M := by
  have hB := q.isAlt
  have hsymm := symm_of_isAlt hB
  obtain ⟨a, s, rfl⟩ := List.length_eq_two.mp hn
  obtain ⟨b, c, rfl⟩ :=
    List.length_eq_two.mp ((length_eq_of_frameSpan_eq hB hL hM hW).symm.trans hn)
  obtain ⟨ha, has, hs'⟩ := isFrame_cons.mp hL
  have hs := hs'.hyperbolic s (by simp)
  have haso : Orthogonal B a s := has s (by simp)
  have hb := hM.hyperbolic b (by simp)
  have glue : ∀ {N : List (V × V)} {t u : V × V}, IsFrame B N → frameSpan N = frameSpan [a, s] →
      N.Perm [t, u] → planeSpan t = planeSpan b → arfSum q N = arfSum q [b, c] := by
    intro N t u hN hNW hp h
    have hlen : N.length = [a, s].length := hp.length_eq
    exact arfSum_eq_of_common_plane q (hlen ▸ ih) hN hM (hNW.trans hW) hp
      (List.Perm.refl _) (List.cons_ne_nil _ _) h
  by_cases h₁ : planeSpan a = planeSpan b
  · exact glue hL rfl (List.Perm.refl _) h₁
  by_cases h₂ : planeSpan s = planeSpan b
  · exact glue hL rfl (List.Perm.swap _ _ _) h₂
  obtain ⟨w, hwb, hwa, hws⟩ : ∃ w ∈ planeSpan b, w ∉ planeSpan a ∧ w ∉ planeSpan s := by
    by_contra! hc
    have two : ∀ t : V × V, B t.1 t.2 = 1 → b.1 ∈ planeSpan t → b.2 ∈ planeSpan t →
        planeSpan t = planeSpan b := fun t ht h h' => (planeSpan_eq_of_le hB hb ht h h').symm
    have cases : ∀ w ∈ planeSpan b, w ∈ planeSpan a ∨ w ∈ planeSpan s := fun w hw =>
      or_iff_not_imp_left.mpr (hc w hw)
    have hsum : b.1 + b.2 ∈ planeSpan b :=
      add_mem (fst_mem_planeSpan b) (snd_mem_planeSpan b)
    have left : ∀ P : Submodule (ZMod 2) V, b.1 + b.2 ∈ P → b.2 ∈ P → b.1 ∈ P := by
      intro P h h'
      have := add_mem h h'
      rwa [add_assoc, add_self_eq_zero_of_zmodTwo, add_zero] at this
    have right : ∀ P : Submodule (ZMod 2) V, b.1 + b.2 ∈ P → b.1 ∈ P → b.2 ∈ P := by
      intro P h h'
      rw [add_comm] at h
      have := add_mem h h'
      rwa [add_assoc, add_self_eq_zero_of_zmodTwo, add_zero] at this
    obtain h | h := cases _ (fst_mem_planeSpan b) <;>
      obtain h' | h' := cases _ (snd_mem_planeSpan b)
    · exact h₁ (two a ha h h')
    · obtain h'' | h'' := cases _ hsum
      · exact h₁ (two a ha h (right _ h'' h))
      · exact h₂ (two s hs (left _ h'' h') h')
    · obtain h'' | h'' := cases _ hsum
      · exact h₁ (two a ha (left _ h'' h') h')
      · exact h₂ (two s hs h (right _ h'' h))
    · exact h₂ (two s hs h h')
  have hwW : w ∈ frameSpan [a, s] := by
    rw [hW]
    exact mem_sup_left hwb
  have hw : planeProj B a w + planeProj B s w = w := by
    have e := frameProj_eq_self hB hL hwW
    simpa [frameProj] using e
  set x := planeProj B a w with hxdef
  set y := planeProj B s w with hydef
  have hxa : x ∈ planeSpan a := planeProj_mem _ _
  have hys : y ∈ planeSpan s := planeProj_mem _ _
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_add] at hw
    exact hws (hw ▸ hys)
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, add_zero] at hw
    exact hwa (hw ▸ hxa)
  have complete : ∀ t : V × V, B t.1 t.2 = 1 → ∀ z ∈ planeSpan t, z ≠ 0 →
      ∃ v, B z v = 1 ∧ planeSpan (z, v) = planeSpan t := by
    intro t ht z hz hz0
    obtain ⟨v, hv, h⟩ := exists_pairing_eq_one hB (isFrame_single ht)
      (frameSpan_single t ▸ hz) hz0
    rw [frameSpan_single] at hv
    exact ⟨v, h, planeSpan_eq_of_le hB (p := (z, v)) h ht hz hv⟩
  obtain ⟨v₁, hv₁, hP₁⟩ := complete a ha x hxa hx0
  obtain ⟨v₂, hv₂, hP₂⟩ := complete s hs y hys hy0
  have hv₁a : v₁ ∈ planeSpan a := hP₁ ▸ snd_mem_planeSpan (x, v₁)
  have hv₂s : v₂ ∈ planeSpan s := hP₂ ▸ snd_mem_planeSpan (y, v₂)
  have o : ∀ {t u : V}, t ∈ planeSpan a → u ∈ planeSpan s → B t u = 0 ∧ B u t = 0 :=
    fun ht hu => ⟨orthogonal_planeSpan haso ht hu,
      (hsymm _ _).trans (orthogonal_planeSpan haso ht hu)⟩
  have hxy := o hxa hys
  have hxv₂ := o hxa hv₂s
  have hv₁y := o hv₁a hys
  have hv₁v₂ := o hv₁a hv₂s
  set t : V × V := (x + y, v₁) with htdef
  set u : V × V := (y, v₂ + v₁) with hudef
  have ht : B t.1 t.2 = 1 := by simp [t, hv₁, hv₁y.2]
  have hu : B u.1 u.2 = 1 := by simp [u, hv₂, hv₁y.2]
  have htu : Orthogonal B t u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [t, u, hxy.1, hB y]
    · simp [t, u, hxv₂.1, hv₁, hv₂, hv₁y.2, CharTwo.add_self_eq_zero]
    · simp [t, u, hv₁y.1]
    · simp [t, u, hv₁v₂.1, hB v₁]
  have htuF := isFrame_pair ht hu htu
  have hUW : frameSpan [a, s] = planeSpan (x, v₁) ⊔ planeSpan (y, v₂) := by
    rw [hP₁, hP₂]
    simp [frameSpan]
  have htuW : frameSpan [t, u] = frameSpan [a, s] := by
    have e : ∀ {m n : V}, m + n + n = m := fun {m n} => by
      rw [add_assoc, add_self_eq_zero_of_zmodTwo, add_zero]
    have hT : frameSpan [t, u] = planeSpan t ⊔ planeSpan u := by simp [frameSpan]
    rw [hUW, hT]
    refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_) <;> rw [planeSpan_le_iff]
    · exact ⟨add_mem (mem_sup_left (fst_mem_planeSpan _)) (mem_sup_right (fst_mem_planeSpan _)),
        mem_sup_left (snd_mem_planeSpan _)⟩
    · exact ⟨mem_sup_right (fst_mem_planeSpan _), add_mem
        (mem_sup_right (snd_mem_planeSpan (y, v₂))) (mem_sup_left (snd_mem_planeSpan (x, v₁)))⟩
    · have hx' : x ∈ planeSpan t ⊔ planeSpan u := by
        have h := add_mem (mem_sup_left (T := planeSpan u) (fst_mem_planeSpan t))
          (mem_sup_right (S := planeSpan t) (fst_mem_planeSpan u))
        rwa [show t.1 + u.1 = x from e] at h
      exact ⟨hx', mem_sup_left (snd_mem_planeSpan t)⟩
    · have hv₂' : v₂ ∈ planeSpan t ⊔ planeSpan u := by
        have h := add_mem (mem_sup_right (S := planeSpan t) (snd_mem_planeSpan u))
          (mem_sup_left (T := planeSpan u) (snd_mem_planeSpan t))
        rwa [show u.2 + t.2 = v₂ from e] at h
      exact ⟨mem_sup_right (fst_mem_planeSpan u), hv₂'⟩
  have hsum₁ : arfSum q [a, s] = arfSum q [t, u] := by
    have e₁ : q.toFun a.1 * q.toFun a.2 = q.toFun x * q.toFun v₁ :=
      arf_plane q ha (s := (x, v₁)) hv₁ hP₁.symm
    have e₂ : q.toFun s.1 * q.toFun s.2 = q.toFun y * q.toFun v₂ :=
      arf_plane q hs (s := (y, v₂)) hv₂ hP₂.symm
    simp only [arfSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, t, u,
      q.map_add, hxy.1, hv₁v₂.2, e₁, e₂]
    linear_combination (-(q.toFun y * q.toFun v₁)) * CharTwo.two_eq_zero (R := ZMod 2)
  rw [hsum₁]
  obtain ⟨z, hzb, hwz⟩ := exists_pairing_eq_one hB (isFrame_single hb)
    (frameSpan_single b ▸ hwb) (fun h => hwa (by rw [h]; exact zero_mem _))
  rw [frameSpan_single] at hzb
  have hwzb : planeSpan (w, z) = planeSpan b :=
    planeSpan_eq_of_le hB (p := (w, z)) hwz hb hwb hzb
  have htw : t.1 = w := hw
  have hzW : z ∈ frameSpan [t, u] := by
    rw [htuW, hW]
    exact mem_sup_left hzb
  have hz : planeProj B t z + planeProj B u z = z := by
    have e := frameProj_eq_self hB htuF hzW
    simpa [frameProj] using e
  set α := planeProj B t z with hαdef
  set β := planeProj B u z with hβdef
  have hαt : α ∈ planeSpan t := planeProj_mem _ _
  have hβu : β ∈ planeSpan u := planeProj_mem _ _
  have o' : ∀ {m n : V}, m ∈ planeSpan t → n ∈ planeSpan u → B m n = 0 ∧ B n m = 0 :=
    fun hm hn => ⟨orthogonal_planeSpan htu hm hn,
      (hsymm _ _).trans (orthogonal_planeSpan htu hm hn)⟩
  have hwt : w ∈ planeSpan t := htw ▸ fst_mem_planeSpan t
  have hwα : B w α = 1 := by
    rw [← hwz, ← hz, map_add, (o' hwt hβu).1, add_zero]
  by_cases hβ0 : β = 0
  · rw [hβ0, add_zero] at hz
    have h : planeSpan (w, z) = planeSpan t :=
      planeSpan_eq_of_le hB (p := (w, z)) hwz ht hwt (hz ▸ hαt)
    exact glue htuF htuW (List.Perm.refl _) (h.symm.trans hwzb)
  obtain ⟨γ, hγu, hγβ⟩ : ∃ γ ∈ planeSpan u, B γ β = 1 := by
    obtain ⟨γ, hγ, h⟩ := exists_pairing_eq_one hB (isFrame_single hu)
      (frameSpan_single u ▸ hβu) hβ0
    exact ⟨γ, frameSpan_single u ▸ hγ, (hsymm _ _).trans h⟩
  have hPt : planeSpan (w, α) = planeSpan t := planeSpan_eq_of_le hB (p := (w, α)) hwα ht hwt hαt
  have hPu : planeSpan (γ, β) = planeSpan u := planeSpan_eq_of_le hB (p := (γ, β)) hγβ hu hγu hβu
  set t' : V × V := (w, α + β) with ht'def
  set u' : V × V := (γ + w, β) with hu'def
  have hwβ := o' hwt hβu
  have hwγ := o' hwt hγu
  have hαγ := o' hαt hγu
  have hαβ := o' hαt hβu
  have ht' : B t'.1 t'.2 = 1 := by simp [t', hwα, hwβ.1]
  have hu' : B u'.1 u'.2 = 1 := by simp [u', hγβ, hwβ.1]
  have hαw : B α w = 1 := (hsymm _ _).trans hwα
  have hβγ : B β γ = 1 := (hsymm _ _).trans hγβ
  have htu' : Orthogonal B t' u' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [t', u', hwγ.1, hB w]
    · simp [t', u', hwβ.1]
    · simp [t', u', hαγ.1, hαw, hβγ, hwβ.2, CharTwo.add_self_eq_zero]
    · simp [t', u', hαβ.1, hB β]
  have htuF' := isFrame_pair ht' hu' htu'
  have htuW' : frameSpan [t', u'] = frameSpan [a, s] := by
    have e : ∀ {m n : V}, m + n + n = m := fun {m n} => by
      rw [add_assoc, add_self_eq_zero_of_zmodTwo, add_zero]
    have hT : frameSpan [t', u'] = planeSpan t' ⊔ planeSpan u' := by simp [frameSpan]
    have hTU : frameSpan [t, u] = planeSpan (w, α) ⊔ planeSpan (γ, β) := by
      rw [hPt, hPu]
      simp [frameSpan]
    rw [← htuW, hT, hTU]
    refine le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_) <;> rw [planeSpan_le_iff]
    · exact ⟨mem_sup_left (fst_mem_planeSpan (w, α)), add_mem
        (mem_sup_left (snd_mem_planeSpan (w, α))) (mem_sup_right (snd_mem_planeSpan (γ, β)))⟩
    · exact ⟨add_mem (mem_sup_right (fst_mem_planeSpan (γ, β)))
        (mem_sup_left (fst_mem_planeSpan (w, α))), mem_sup_right (snd_mem_planeSpan (γ, β))⟩
    · have hβ' : β ∈ planeSpan t' ⊔ planeSpan u' := mem_sup_right (snd_mem_planeSpan u')
      have hα' : α ∈ planeSpan t' ⊔ planeSpan u' := by
        have h := add_mem (mem_sup_left (T := planeSpan u') (snd_mem_planeSpan t')) hβ'
        rwa [show t'.2 + β = α from e] at h
      exact ⟨mem_sup_left (fst_mem_planeSpan t'), hα'⟩
    · have hγ' : γ ∈ planeSpan t' ⊔ planeSpan u' := by
        have h := add_mem (mem_sup_right (S := planeSpan t') (fst_mem_planeSpan u'))
          (mem_sup_left (T := planeSpan u') (fst_mem_planeSpan t'))
        rwa [show u'.1 + t'.1 = γ from e] at h
      exact ⟨hγ', mem_sup_right (snd_mem_planeSpan u')⟩
  have hsum₂ : arfSum q [t, u] = arfSum q [t', u'] := by
    have e₁ : q.toFun t.1 * q.toFun t.2 = q.toFun w * q.toFun α :=
      arf_plane q ht (s := (w, α)) hwα hPt.symm
    have e₂ : q.toFun u.1 * q.toFun u.2 = q.toFun γ * q.toFun β :=
      arf_plane q hu (s := (γ, β)) hγβ hPu.symm
    simp only [arfSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, t', u',
      q.map_add, hαβ.1, hwγ.2, e₁, e₂]
    linear_combination (-(q.toFun w * q.toFun β)) * CharTwo.two_eq_zero (R := ZMod 2)
  rw [hsum₂]
  have hfin : planeSpan t' = planeSpan b := by
    rw [ht'def, hz]
    exact hwzb
  exact glue htuF' htuW' (List.Perm.refl _) hfin

theorem arfSum_eq_of_three_le [FiniteDimensional (ZMod 2) V] (q : QuadraticRefinement B)
    {L M : List (V × V)} (ih : ArfInvariantBelow q L.length) (hn : 3 ≤ L.length)
    (hL : IsFrame B L) (hM : IsFrame B M) (hW : frameSpan L = frameSpan M) :
    arfSum q L = arfSum q M := by
  have hB := q.isAlt
  have hsymm := symm_of_isAlt hB
  have hlen := length_eq_of_frameSpan_eq hB hL hM hW
  obtain ⟨a, As, rfl⟩ := List.exists_cons_of_length_pos (l := L) (by omega)
  obtain ⟨b, Bs, rfl⟩ := List.exists_cons_of_length_pos (l := M) (by omega)
  obtain ⟨ha, hao, hAs⟩ := isFrame_cons.mp hL
  obtain ⟨hb, hbo, hBs⟩ := isFrame_cons.mp hM
  have hAs2 : 2 ≤ As.length := by simpa using hn
  have hBs0 : Bs ≠ [] := by
    rintro rfl
    rw [List.length_cons, List.length_cons, List.length_nil] at hlen
    omega
  have hb₁ : b.1 ∈ frameSpan (a :: As) := hW ▸ mem_sup_left (fst_mem_planeSpan b)
  have hb₂ : b.2 ∈ frameSpan (a :: As) := hW ▸ mem_sup_left (snd_mem_planeSpan b)
  have e₁ : planeProj B a b.1 + frameProj B As b.1 = b.1 := frameProj_eq_self hB hL hb₁
  have e₂ : planeProj B a b.2 + frameProj B As b.2 = b.2 := frameProj_eq_self hB hL hb₂
  set x₁ := planeProj B a b.1 with hx₁def
  set x₂ := planeProj B a b.2 with hx₂def
  set y₁ := frameProj B As b.1 with hy₁def
  set y₂ := frameProj B As b.2 with hy₂def
  have hx₁ : x₁ ∈ planeSpan a := planeProj_mem _ _
  have hx₂ : x₂ ∈ planeSpan a := planeProj_mem _ _
  have hy₁ : y₁ ∈ frameSpan As := frameProj_mem _ _
  have hy₂ : y₂ ∈ frameSpan As := frameProj_mem _ _
  have o : ∀ {m n : V}, m ∈ planeSpan a → n ∈ frameSpan As → B m n = 0 ∧ B n m = 0 :=
    fun hm hn => ⟨orthogonal_frameSpan hao hm hn,
      (hsymm _ _).trans (orthogonal_frameSpan hao hm hn)⟩
  have haAs : frameSpan [a] ≤ frameSpan (a :: As) := by
    rw [frameSpan_single]
    exact le_sup_left
  have finish : ∀ A N : List (V × V), IsFrame B A → IsFrame B N →
      frameSpan A = frameSpan (a :: As) → frameSpan N = frameSpan (a :: As) →
      arfSum q A = arfSum q N →
      (∃ a' As', A.Perm (a' :: As') ∧ planeSpan a' = planeSpan a) →
      (∃ b' Bs', N.Perm (b' :: Bs') ∧ planeSpan b' = planeSpan b) →
      arfSum q (a :: As) = arfSum q (b :: Bs) := by
    rintro A N hA hN hAW hNW hAN ⟨a', As', hpA, hPa⟩ ⟨b', Bs', hpN, hPb⟩
    have hAs0 : As ≠ [] := by
      rintro rfl
      simp at hAs2
    have h₁ : arfSum q (a :: As) = arfSum q A :=
      arfSum_eq_of_common_plane q ih hL hA hAW.symm (List.Perm.refl _) hpA hAs0 hPa.symm
    have hNlen : N.length = (a :: As).length :=
      length_eq_of_frameSpan_eq hB hN hL hNW
    have hBs' : Bs' ≠ [] := by
      rintro rfl
      have := hpN.length_eq
      rw [hNlen, List.length_cons, List.length_cons, List.length_nil] at this
      omega
    have h₂ : arfSum q N = arfSum q (b :: Bs) :=
      arfSum_eq_of_common_plane q (hNlen ▸ ih) hN hM (hNW.trans hW) hpN (List.Perm.refl _)
        hBs' hPb
    exact h₁.trans (hAN.trans h₂)
  have complete : ∀ z ∈ frameSpan As, z ≠ 0 →
      ∃ v ∈ frameSpan As, B z v = 1 := fun z hz hz0 => exists_pairing_eq_one hB hAs hz hz0
  by_cases hC : ∃ s : V × V, B s.1 s.2 = 1 ∧ planeSpan s ≤ frameSpan As ∧
      y₁ ∈ planeSpan s ∧ y₂ ∈ planeSpan s
  · obtain ⟨s, hs, hsAs, hys₁, hys₂⟩ := hC
    have has : Orthogonal B a s :=
      ⟨(o (fst_mem_planeSpan a) (hsAs (fst_mem_planeSpan s))).1,
        (o (fst_mem_planeSpan a) (hsAs (snd_mem_planeSpan s))).1,
        (o (snd_mem_planeSpan a) (hsAs (fst_mem_planeSpan s))).1,
        (o (snd_mem_planeSpan a) (hsAs (snd_mem_planeSpan s))).1⟩
    have hasF := isFrame_pair ha hs has
    have hT : frameSpan [a, s] = planeSpan a ⊔ planeSpan s := by simp [frameSpan]
    have hbT : frameSpan [b] ≤ frameSpan [a, s] := by
      rw [frameSpan_single, planeSpan_le_iff, hT]
      exact ⟨e₁ ▸ add_mem (mem_sup_left hx₁) (mem_sup_right hys₁),
        e₂ ▸ add_mem (mem_sup_left hx₂) (mem_sup_right hys₂)⟩
    obtain ⟨K, hbK, hbKs⟩ := exists_frame_append hB hasF (isFrame_single hb) hbT
    have hK : K.length = 1 := by
      have h := length_eq_of_frameSpan_eq hB hbK hasF hbKs
      simpa using h
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hK
    have hasW : frameSpan [a, s] ≤ frameSpan (a :: As) := by
      rw [hT]
      exact sup_le_sup_left hsAs _
    obtain ⟨T, hasT, hasTs⟩ := exists_frame_append hB hL hasF hasW
    have hbcT : IsFrame B ([b, c] ++ T) := by
      have h := List.pairwise_append.mp hasT.orthogonal
      refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨hbK.orthogonal, h.2.1, fun m hm n hn => ?_⟩⟩
      · obtain hp | hp := List.mem_append.mp hp
        exacts [hbK.hyperbolic p hp, hasT.hyperbolic p (List.mem_append_right _ hp)]
      · have key : ∀ z ∈ frameSpan [a, s], ∀ w ∈ planeSpan n, B z w = 0 := by
          intro z hz w hw
          rw [hT] at hz
          obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := mem_sup.mp hz
          rw [map_add, LinearMap.add_apply,
            orthogonal_planeSpan (h.2.2 a (by simp) n hn) hz₁ hw,
            orthogonal_planeSpan (h.2.2 s (by simp) n hn) hz₂ hw, add_zero]
        have hm' : planeSpan m ≤ frameSpan [a, s] := by
          rw [← hbKs]
          exact planeSpan_le_frameSpan (L := [b] ++ [c]) hm
        exact ⟨key _ (hm' (fst_mem_planeSpan m)) _ (fst_mem_planeSpan n),
          key _ (hm' (fst_mem_planeSpan m)) _ (snd_mem_planeSpan n),
          key _ (hm' (snd_mem_planeSpan m)) _ (fst_mem_planeSpan n),
          key _ (hm' (snd_mem_planeSpan m)) _ (snd_mem_planeSpan n)⟩
    have hbcTs : frameSpan ([b, c] ++ T) = frameSpan (a :: As) := by
      have h : frameSpan [b, c] = frameSpan [a, s] := hbKs
      rw [frameSpan_append, h, ← frameSpan_append]
      exact hasTs
    have h2 : arfSum q [a, s] = arfSum q [b, c] :=
      ih [a, s] [b, c] (by simp only [List.length_cons, List.length_nil]; omega) hasF hbK
        hbKs.symm
    refine finish ([a, s] ++ T) ([b, c] ++ T) hasT hbcT hasTs hbcTs ?_
      ⟨a, s :: T, List.Perm.refl _, rfl⟩ ⟨b, c :: T, List.Perm.refl _, rfl⟩
    rw [arfSum_append, arfSum_append, h2]
  have through : ∀ z ∈ frameSpan As, z ≠ 0 → ∃ s : V × V,
      B s.1 s.2 = 1 ∧ planeSpan s ≤ frameSpan As ∧ z ∈ planeSpan s := by
    intro z hz hz0
    obtain ⟨v, hv, h⟩ := complete z hz hz0
    exact ⟨(z, v), h, (planeSpan_le_iff _ _).mpr ⟨hz, hv⟩, fst_mem_planeSpan _⟩
  have hy₁0 : y₁ ≠ 0 := by
    intro h
    by_cases h' : y₂ = 0
    · obtain ⟨t, Ts, ht⟩ := List.exists_cons_of_length_pos (l := As) (by omega)
      have htAs : t ∈ As := ht ▸ List.mem_cons_self
      exact hC ⟨t, hAs.hyperbolic t htAs, planeSpan_le_frameSpan htAs, h ▸ zero_mem _,
        h' ▸ zero_mem _⟩
    · obtain ⟨s, hs, hsAs, hz⟩ := through y₂ hy₂ h'
      exact hC ⟨s, hs, hsAs, h ▸ zero_mem _, hz⟩
  have hy₂0 : y₂ ≠ 0 := by
    intro h
    obtain ⟨s, hs, hsAs, hz⟩ := through y₁ hy₁ hy₁0
    exact hC ⟨s, hs, hsAs, hz, h ▸ zero_mem _⟩
  have hy12 : y₁ ≠ y₂ := by
    intro h
    obtain ⟨s, hs, hsAs, hz⟩ := through y₁ hy₁ hy₁0
    exact hC ⟨s, hs, hsAs, hz, h ▸ hz⟩
  have hyy : B y₁ y₂ = 0 := by
    by_contra h
    exact hC ⟨(y₁, y₂), zmodTwo_eq_one h, (planeSpan_le_iff _ _).mpr ⟨hy₁, hy₂⟩,
      fst_mem_planeSpan (y₁, y₂), snd_mem_planeSpan (y₁, y₂)⟩
  have hxx : B x₁ x₂ = 1 := by
    have h := hb
    rw [← e₁, ← e₂] at h
    simpa [(o hx₁ hy₂).1, (o hx₂ hy₁).2, hyy] using h
  have hPa : planeSpan (x₁, x₂) = planeSpan a :=
    planeSpan_eq_of_le hB (p := (x₁, x₂)) hxx ha hx₁ hx₂
  obtain ⟨v, hv, hvy₁, hvy₂⟩ :
      ∃ v ∈ frameSpan As, B v y₁ = 1 ∧ B v y₂ = 0 := by
    have rep : ∀ z ∈ frameSpan As, z ≠ 0 → ∃ m ∈ frameSpan As, B m z = 1 := by
      intro z hz hz0
      obtain ⟨m, hm, h⟩ := complete z hz hz0
      exact ⟨m, hm, (hsymm _ _).trans h⟩
    obtain ⟨m, hm, hm₁⟩ := rep y₁ hy₁ hy₁0
    obtain ⟨n, hn, hn₂⟩ := rep y₂ hy₂ hy₂0
    have hsum0 : y₁ + y₂ ≠ 0 := by
      intro h
      apply hy12
      have := congrArg (· + y₂) h
      simpa [add_assoc, add_self_eq_zero_of_zmodTwo] using this
    obtain ⟨c, hc, hc'⟩ := rep (y₁ + y₂) (add_mem hy₁ hy₂) hsum0
    have zo : ∀ t : ZMod 2, t ≠ 0 → t = 1 := fun t => zmodTwo_eq_one
    by_cases h₁ : B m y₂ = 0
    · exact ⟨m, hm, hm₁, h₁⟩
    by_cases h₂ : B n y₁ = 0
    · exact ⟨m + n, add_mem hm hn, by simp [hm₁, h₂],
        by simp [zo _ h₁, hn₂, CharTwo.add_self_eq_zero]⟩
    by_cases h₃ : B c y₁ = 0
    · have h₄ : B c y₂ = 1 := by simpa [h₃] using hc'
      exact ⟨m + c, add_mem hm hc, by simp [hm₁, h₃],
        by simp [zo _ h₁, h₄, CharTwo.add_self_eq_zero]⟩
    · have h₄ : B c y₂ = 0 := by
        have := hc'
        rw [map_add, zo _ h₃] at this
        simpa using this
      exact ⟨c, hc, zo _ h₃, h₄⟩
  have huv : B y₁ v = 1 := (hsymm _ _).trans hvy₁
  have hvw : B v y₂ = 0 := hvy₂
  have hwv : B y₂ v = 0 := (hsymm _ _).trans hvy₂
  have hwy : B y₂ y₁ = 0 := (hsymm _ _).trans hyy
  have hxyF : IsFrame B [(x₁, x₂), (y₁, v)] := by
    refine isFrame_pair hxx huv ⟨(o hx₁ hy₁).1, (o hx₁ hv).1, (o hx₂ hy₁).1, (o hx₂ hv).1⟩
  have haxW : frameSpan [(x₁, x₂), (y₁, v)] ≤ frameSpan (a :: As) := by
    have h : frameSpan [(x₁, x₂), (y₁, v)] = planeSpan (x₁, x₂) ⊔ planeSpan (y₁, v) := by
      simp [frameSpan]
    rw [h, hPa]
    exact sup_le_sup_left ((planeSpan_le_iff _ _).mpr ⟨hy₁, hv⟩) _
  obtain ⟨R, hR, hRs⟩ := exists_frame_append hB hL hxyF haxW
  have hRsplit := List.pairwise_append.mp hR.orthogonal
  obtain ⟨z, hzR, hzw⟩ : ∃ z ∈ frameSpan R, B z y₂ = 1 := by
    have hyR : y₂ ∈ frameSpan R := by
      have hyS : y₂ ∈ frameSpan ([(x₁, x₂), (y₁, v)] ++ R) := by
        rw [hRs]
        exact mem_sup_right hy₂
      have h := frameProj_eq_self hB hR hyS
      rw [frameProj_append] at h
      have h0 : frameProj B [(x₁, x₂), (y₁, v)] y₂ = 0 := by
        have p₁ : planeProj B (x₁, x₂) y₂ = 0 :=
          planeProj_eq_zero (o hx₁ hy₂).2 (o hx₂ hy₂).2
        have p₂ : planeProj B (y₁, v) y₂ = 0 := planeProj_eq_zero hwy hwv
        simp [frameProj, p₁, p₂]
      rw [h0, zero_add] at h
      exact h ▸ frameProj_mem _ _
    have hRF : IsFrame B R :=
      ⟨fun p hp => hR.hyperbolic p (List.mem_append_right _ hp), hRsplit.2.1⟩
    obtain ⟨z, hz, h⟩ := exists_pairing_eq_one hB hRF hyR hy₂0
    exact ⟨z, hz, (hsymm _ _).trans h⟩
  have horthR : ∀ m ∈ frameSpan [(x₁, x₂), (y₁, v)], ∀ n ∈ frameSpan R, B m n = 0 := by
    intro m hm n hn
    have hF : IsFrame B ([(x₁, x₂), (y₁, v)] ++ R) := hR
    have key : ∀ t ∈ [(x₁, x₂), (y₁, v)], ∀ m ∈ planeSpan t, B m n = 0 :=
      fun t ht m hm => orthogonal_frameSpan (fun s hs => hRsplit.2.2 t ht s hs) hm hn
    have hT : frameSpan [(x₁, x₂), (y₁, v)] = planeSpan (x₁, x₂) ⊔ planeSpan (y₁, v) := by
      simp [frameSpan]
    rw [hT] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_sup.mp hm
    rw [map_add, LinearMap.add_apply, key _ (by simp) m₁ hm₁, key _ (by simp) m₂ hm₂, add_zero]
  have hT2 : frameSpan [(x₁, x₂), (y₁, v)] = planeSpan (x₁, x₂) ⊔ planeSpan (y₁, v) := by
    simp [frameSpan]
  have hzx : ∀ t ∈ frameSpan [(x₁, x₂), (y₁, v)], B t z = 0 ∧ B z t = 0 :=
    fun t ht => ⟨horthR t ht z hzR, (hsymm _ _).trans (horthR t ht z hzR)⟩
  have hx₁T : x₁ ∈ frameSpan [(x₁, x₂), (y₁, v)] := hT2 ▸ mem_sup_left (fst_mem_planeSpan (x₁, x₂))
  have hx₂T : x₂ ∈ frameSpan [(x₁, x₂), (y₁, v)] := hT2 ▸ mem_sup_left (snd_mem_planeSpan (x₁, x₂))
  have hy₁T : y₁ ∈ frameSpan [(x₁, x₂), (y₁, v)] := hT2 ▸ mem_sup_right (fst_mem_planeSpan (y₁, v))
  have hvT : v ∈ frameSpan [(x₁, x₂), (y₁, v)] := hT2 ▸ mem_sup_right (snd_mem_planeSpan (y₁, v))
  have hzx₁ := hzx x₁ hx₁T
  have hzx₂ := hzx x₂ hx₂T
  have hzy₁ := hzx y₁ hy₁T
  have hzv := hzx v hvT
  have hwz : B y₂ z = 1 := (hsymm _ _).trans hzw
  have hRle : frameSpan R ≤ frameSpan (a :: As) := by
    rw [← hRs, frameSpan_append]
    exact le_sup_right
  have hzW : z ∈ frameSpan (a :: As) := hRle hzR
  have hzy₂F : IsFrame B [(x₁, x₂), (y₁, v), (z, y₂)] := by
    have h₁ : IsFrame B ([(x₁, x₂), (y₁, v)] ++ [(z, y₂)]) := by
      refine ⟨fun p hp => ?_, List.pairwise_append.mpr
        ⟨hxyF.orthogonal, List.pairwise_singleton _ _, fun m hm n hn => ?_⟩⟩
      · obtain hp | hp := List.mem_append.mp hp
        · exact hxyF.hyperbolic p hp
        · rw [List.mem_singleton.mp hp]
          exact hzw
      · rw [List.mem_singleton.mp hn]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        obtain rfl | rfl := hm
        · exact ⟨hzx₁.1, (o hx₁ hy₂).1, hzx₂.1, (o hx₂ hy₂).1⟩
        · exact ⟨hzy₁.1, hyy, hzv.1, hvw⟩
    exact h₁
  have hsub : frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] ≤ frameSpan (a :: As) := by
    have h : frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] =
        frameSpan [(x₁, x₂), (y₁, v)] ⊔ planeSpan (z, y₂) := by
      simp [frameSpan, sup_assoc]
    rw [h]
    exact sup_le haxW ((planeSpan_le_iff _ _).mpr ⟨hzW, mem_sup_right hy₂⟩)
  obtain ⟨T, hAF, hAs'⟩ := exists_frame_append hB hL hzy₂F hsub
  set P₁ : V × V := (x₁ + y₁, x₂ + y₂) with hP₁def
  set P₂ : V × V := (y₁, v + x₂) with hP₂def
  set P₃ : V × V := (z + x₁ + y₁, y₂) with hP₃def
  have hx₂x₁ : B x₂ x₁ = 1 := (hsymm _ _).trans hxx
  have n₁ : B [(x₁, x₂), (y₁, v), (z, y₂)][0].1 [(x₁, x₂), (y₁, v), (z, y₂)][0].2 = 1 := hxx
  have p₁ : B P₁.1 P₁.2 = 1 := by
    simp [P₁, hxx, hyy, (o hx₁ hy₂).1, (o hx₂ hy₁).2]
  have p₂ : B P₂.1 P₂.2 = 1 := by
    simp [P₂, huv, (o hx₂ hy₁).2]
  have p₃ : B P₃.1 P₃.2 = 1 := by
    simp [P₃, hzw, hyy, (o hx₁ hy₂).1]
  have hvx₁ := o hx₁ hv
  have hvx₂ := o hx₂ hv
  have hy₁x₁ := o hx₁ hy₁
  have hy₁x₂ := o hx₂ hy₁
  have hy₂x₁ := o hx₁ hy₂
  have hy₂x₂ := o hx₂ hy₂
  have o₁₂ : Orthogonal B P₁ P₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [P₁, P₂, hy₁x₁.1, hB y₁]
    · simp [P₁, P₂, hvx₁.1, hxx, huv, hy₁x₂.2, CharTwo.add_self_eq_zero]
    · simp [P₁, P₂, hy₁x₂.1, hwy]
    · simp [P₁, P₂, hvx₂.1, hB x₂, hwv, hy₂x₂.2]
  have o₁₃ : Orthogonal B P₁ P₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [P₁, P₃, hzx₁.1, hzy₁.1, hB x₁, hB y₁, hy₁x₁.1, hy₁x₁.2]
    · simp [P₁, P₃, hy₂x₁.1, hyy]
    · simp [P₁, P₃, hzx₂.1, hx₂x₁, hwz, hy₂x₁.2, hy₁x₂.1, hwy, CharTwo.add_self_eq_zero]
    · simp [P₁, P₃, hy₂x₂.1, hB y₂]
  have o₂₃ : Orthogonal B P₂ P₃ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [P₂, P₃, hzy₁.1, hy₁x₁.2, hB y₁]
    · simp [P₂, P₃, hyy]
    · simp [P₂, P₃, hzv.1, hzx₂.1, hvx₁.2, hx₂x₁, hvy₁, hy₁x₂.1, CharTwo.add_self_eq_zero]
    · simp [P₂, P₃, hvw, hy₂x₂.1]
  have hNF : IsFrame B ([P₁, P₂, P₃] ++ T) := by
    have h := List.pairwise_append.mp hAF.orthogonal
    have hN3 : IsFrame B [P₁, P₂, P₃] :=
      isFrame_cons.mpr ⟨p₁, by simp [o₁₂, o₁₃], isFrame_pair p₂ p₃ o₂₃⟩
    have hle3 : ∀ m ∈ [P₁, P₂, P₃],
        planeSpan m ≤ frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] := by
      set S := frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] with hS
      have mem : ∀ t ∈ [(x₁, x₂), (y₁, v), (z, y₂)], t.1 ∈ S ∧ t.2 ∈ S := fun t ht =>
        (planeSpan_le_iff _ _).mp (planeSpan_le_frameSpan ht)
      have mx := mem (x₁, x₂) (by simp)
      have my := mem (y₁, v) (by simp)
      have mz := mem (z, y₂) (by simp)
      intro m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rw [planeSpan_le_iff]
      obtain rfl | rfl | rfl := hm
      · exact ⟨add_mem mx.1 my.1, add_mem mx.2 mz.2⟩
      · exact ⟨my.1, add_mem my.2 mx.2⟩
      · exact ⟨add_mem (add_mem mz.1 mx.1) my.1, mz.2⟩
    refine ⟨fun p hp => ?_, List.pairwise_append.mpr ⟨hN3.orthogonal, h.2.1, fun m hm n hn => ?_⟩⟩
    · obtain hp | hp := List.mem_append.mp hp
      exacts [hN3.hyperbolic p hp, hAF.hyperbolic p (List.mem_append_right _ hp)]
    · have key : ∀ c ∈ frameSpan [(x₁, x₂), (y₁, v), (z, y₂)], ∀ w ∈ planeSpan n, B c w = 0 := by
        intro c hc w hw
        have hT3 : frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] =
            planeSpan (x₁, x₂) ⊔ (planeSpan (y₁, v) ⊔ planeSpan (z, y₂)) := by
          simp [frameSpan]
        rw [hT3] at hc
        obtain ⟨c₁, hc₁, c', hc', rfl⟩ := mem_sup.mp hc
        obtain ⟨c₂, hc₂, c₃, hc₃, rfl⟩ := mem_sup.mp hc'
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
          orthogonal_planeSpan (h.2.2 _ (by simp) n hn) hc₁ hw,
          orthogonal_planeSpan (h.2.2 _ (by simp) n hn) hc₂ hw,
          orthogonal_planeSpan (h.2.2 _ (by simp) n hn) hc₃ hw, add_zero, add_zero]
      have hm' := hle3 m hm
      exact ⟨key _ (hm' (fst_mem_planeSpan m)) _ (fst_mem_planeSpan n),
        key _ (hm' (fst_mem_planeSpan m)) _ (snd_mem_planeSpan n),
        key _ (hm' (snd_mem_planeSpan m)) _ (fst_mem_planeSpan n),
        key _ (hm' (snd_mem_planeSpan m)) _ (snd_mem_planeSpan n)⟩
  have h3 : frameSpan [P₁, P₂, P₃] = frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] := by
    have hN3 : IsFrame B [P₁, P₂, P₃] :=
      isFrame_cons.mpr ⟨p₁, by simp [o₁₂, o₁₃], isFrame_pair p₂ p₃ o₂₃⟩
    refine eq_of_le_of_finrank_eq ?_ (by
      rw [finrank_frameSpan hB hN3, finrank_frameSpan hB hzy₂F]
      rfl)
    set S := frameSpan [(x₁, x₂), (y₁, v), (z, y₂)] with hS
    have mem : ∀ t ∈ [(x₁, x₂), (y₁, v), (z, y₂)], t.1 ∈ S ∧ t.2 ∈ S := fun t ht =>
      (planeSpan_le_iff _ _).mp (planeSpan_le_frameSpan ht)
    have mx := mem (x₁, x₂) (by simp)
    have my := mem (y₁, v) (by simp)
    have mz := mem (z, y₂) (by simp)
    have h : frameSpan [P₁, P₂, P₃] = planeSpan P₁ ⊔ (planeSpan P₂ ⊔ planeSpan P₃) := by
      simp [frameSpan]
    rw [h]
    refine sup_le ((planeSpan_le_iff _ _).mpr ⟨add_mem mx.1 my.1, add_mem mx.2 mz.2⟩)
      (sup_le ((planeSpan_le_iff _ _).mpr ⟨my.1, add_mem my.2 mx.2⟩)
        ((planeSpan_le_iff _ _).mpr ⟨add_mem (add_mem mz.1 mx.1) my.1, mz.2⟩))
  have hNs : frameSpan ([P₁, P₂, P₃] ++ T) = frameSpan (a :: As) := by
    rw [frameSpan_append, h3, ← frameSpan_append]
    exact hAs'
  have hsum : arfSum q ([(x₁, x₂), (y₁, v), (z, y₂)] ++ T) =
      arfSum q ([P₁, P₂, P₃] ++ T) := by
    rw [arfSum_append, arfSum_append]
    refine congrArg (· + arfSum q T) ?_
    simp only [arfSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      P₁, P₂, P₃, q.map_add, hy₁x₁.1, hy₂x₂.1, hvx₂.2, hzx₁.2, hzy₁.2,
      map_add, LinearMap.add_apply]
    linear_combination (-(q.toFun x₁ * q.toFun y₂ + q.toFun y₁ * q.toFun x₂ +
      q.toFun y₁ * q.toFun y₂)) * CharTwo.two_eq_zero (R := ZMod 2)
  have hfirst : planeSpan P₁ = planeSpan b := by
    rw [hP₁def, e₁, e₂]
  exact finish _ _ hAF hNF hAs' hNs hsum
    ⟨(x₁, x₂), (y₁, v) :: (z, y₂) :: T, List.Perm.refl _, hPa⟩
    ⟨P₁, P₂ :: P₃ :: T, List.Perm.refl _, hfirst⟩

theorem arfSum_eq_of_frameSpan_eq [FiniteDimensional (ZMod 2) V] (q : QuadraticRefinement B)
    {L M : List (V × V)} (hL : IsFrame B L) (hM : IsFrame B M) (hW : frameSpan L = frameSpan M) :
    arfSum q L = arfSum q M := by
  have hB := q.isAlt
  suffices H : ∀ n, ∀ L M : List (V × V), L.length = n → IsFrame B L → IsFrame B M →
      frameSpan L = frameSpan M → arfSum q L = arfSum q M from H _ L M rfl hL hM hW
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L M hn hL hM hW
    have below : ArfInvariantBelow q L.length :=
      fun L' M' h => ih L'.length (hn ▸ h) L' M' rfl
    have hlen := length_eq_of_frameSpan_eq hB hL hM hW
    obtain h0 | h1 | h2 | h3 : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 ∨ 3 ≤ L.length := by
      omega
    · obtain rfl := List.length_eq_zero_iff.mp h0
      obtain rfl := List.length_eq_zero_iff.mp (hlen.symm.trans h0)
      rfl
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (hlen ▸ h1)
      rw [frameSpan_single, frameSpan_single] at hW
      simpa [arfSum] using
        arf_plane q (hL.hyperbolic a (by simp)) (hM.hyperbolic b (by simp)) hW
    · exact arfSum_eq_of_length_two q below h2 hL hM hW
    · exact arfSum_eq_of_three_le q below h3 hL hM hW

end Novikov.HomotopySphere.EvenSurgery
