module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Novikov.CollarPinch

structure Sheet (A : Type) [TopologicalSpace A] where
  N : Type
  M : Type
  [topologyN : TopologicalSpace N]
  [compactN : CompactSpace N]
  [hausdorffN : T2Space N]
  [topologyM : TopologicalSpace M]
  [compactM : CompactSpace M]
  [hausdorffM : T2Space M]
  collar : C(A × I, N)
  injective_collar : Injective collar
  isOpen_collar : IsOpen (collar '' {z | z.2 < 1})
  glue : C(N, M)
  surjective_glue : Surjective glue
  of_glue_eq : ∀ p q, glue p = glue q →
    p = q ∨ (∃ a, p = collar (a, 0)) ∧ ∃ b, q = collar (b, 0)

attribute [instance] Sheet.topologyN Sheet.compactN Sheet.hausdorffN Sheet.topologyM
  Sheet.compactM Sheet.hausdorffM

namespace Sheet

variable {A : Type} [TopologicalSpace A] [CompactSpace A] (S : Sheet A)

theorem isClosedEmbedding_collar : IsClosedEmbedding S.collar :=
  S.collar.continuous.isClosedEmbedding S.injective_collar

theorem exists_extend {Z : Type} [TopologicalSpace Z] (g₁ : C(A × I, Z)) (g₂ : C(S.N, Z))
    (h : ∀ a, g₁ (a, 1) = g₂ (S.collar (a, 1))) :
    ∃ g : C(S.N, Z), (∀ z, g (S.collar z) = g₁ z) ∧
      ∀ x ∉ S.collar '' {z | z.2 < 1}, g x = g₂ x := by
  classical
  let e := S.isClosedEmbedding_collar.isEmbedding.toHomeomorph
  let g : S.N → Z := fun x => if hx : x ∈ range S.collar then g₁ (e.symm ⟨x, hx⟩) else g₂ x
  have h₁ : ∀ z, g (S.collar z) = g₁ z := fun z => by
    have hz : S.collar z ∈ range S.collar := mem_range_self z
    change dite _ _ _ = _
    rw [dite_eq_left hz]
    exact congrArg g₁ (e.symm_apply_apply z)
  have h₂ : ∀ x ∉ S.collar '' {z | z.2 < 1}, g x = g₂ x := fun x hx => by
    by_cases hr : x ∈ range S.collar
    · obtain ⟨⟨a, s⟩, rfl⟩ := hr
      obtain rfl : s = 1 := le_antisymm unitInterval.le_one' (le_of_not_gt fun hs => hx ⟨(a, s), hs, rfl⟩)
      rw [h₁, h]
    · exact dite_eq_right hr
  refine ⟨⟨g, ?_⟩, h₁, h₂⟩
  have hr : ContinuousOn g (range S.collar) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range S.collar).domRestrict g = g₁ ∘ e.symm := funext fun x => dite_eq_left x.2
    rw [this]
    exact g₁.continuous.comp e.symm.continuous
  have hc : ContinuousOn g (S.collar '' {z | z.2 < 1})ᶜ := g₂.continuous.continuousOn.congr h₂
  have hu : range S.collar ∪ (S.collar '' {z | z.2 < 1})ᶜ = univ :=
    eq_univ_of_forall fun x => by
      by_cases hx : x ∈ S.collar '' {z | z.2 < 1}
      · exact Or.inl (image_subset_range _ _ hx)
      · exact Or.inr hx
  rw [← continuousOn_univ, ← hu]
  exact hr.union_of_isClosed hc S.isClosedEmbedding_collar.isClosed_range
    S.isOpen_collar.isClosed_compl

theorem exists_height : ∃ g : C(S.N, I), (∀ z, g (S.collar z) = z.2) ∧
    ∀ x ∉ S.collar '' {z | z.2 < 1}, g x = 1 :=
  S.exists_extend ⟨Prod.snd, continuous_snd⟩ (ContinuousMap.const _ 1) fun _ => rfl

def height : C(S.N, I) := S.exists_height.choose

theorem height_collar (z : A × I) : S.height (S.collar z) = z.2 :=
  S.exists_height.choose_spec.1 z

theorem height_of_notMem {x : S.N} (hx : x ∉ S.collar '' {z | z.2 < 1}) : S.height x = 1 :=
  S.exists_height.choose_spec.2 x hx

theorem eq_collar_of_height_lt {x : S.N} (hx : S.height x < 1) :
    ∃ a, S.collar (a, S.height x) = x := by
  by_cases h : x ∈ S.collar '' {z | z.2 < 1}
  · obtain ⟨⟨a, s⟩, -, rfl⟩ := h
    exact ⟨a, by rw [height_collar]⟩
  · rw [S.height_of_notMem h] at hx
    exact absurd hx (lt_irrefl _)

theorem exists_reparam (f : C(I × I, I)) (hf : ∀ t, f (t, 1) = 1) :
    ∃ R : C(I × S.N, S.N), (∀ t a s, R (t, S.collar (a, s)) = S.collar (a, f (t, s))) ∧
      ∀ t, ∀ x ∉ S.collar '' {z | z.2 < 1}, R (t, x) = x := by
  let g₁ : C((A × I) × I, S.N) :=
    ⟨fun p => S.collar (p.1.1, f (p.2, p.1.2)), S.collar.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (f.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))⟩
  let g₂ : C(S.N × I, S.N) := ⟨Prod.fst, continuous_fst⟩
  obtain ⟨g, h₁, h₂⟩ := S.exists_extend g₁.curry g₂.curry fun a => ContinuousMap.ext fun t => by
    change S.collar (a, f (t, 1)) = S.collar (a, 1)
    rw [hf]
  refine ⟨⟨fun p => g p.2 p.1, continuous_eval.comp
    ((g.continuous.comp continuous_snd).prodMk continuous_fst)⟩, fun t a s => ?_, fun t x hx => ?_⟩
  · exact DFunLike.congr_fun (h₁ (a, s)) t
  · exact DFunLike.congr_fun (h₂ x hx) t

def reparam (f : C(I × I, I)) (hf : ∀ t, f (t, 1) = 1) : C(I × S.N, S.N) :=
  (S.exists_reparam f hf).choose

section Reparam

variable (f : C(I × I, I)) (hf : ∀ t, f (t, 1) = 1)

theorem reparam_collar (t : I) (a : A) (s : I) :
    S.reparam f hf (t, S.collar (a, s)) = S.collar (a, f (t, s)) :=
  (S.exists_reparam f hf).choose_spec.1 t a s

theorem reparam_of_notMem (t : I) {x : S.N} (hx : x ∉ S.collar '' {z | z.2 < 1}) :
    S.reparam f hf (t, x) = x :=
  (S.exists_reparam f hf).choose_spec.2 t x hx

theorem height_reparam (t : I) (x : S.N) :
    S.height (S.reparam f hf (t, x)) = f (t, S.height x) := by
  by_cases h : x ∈ S.collar '' {z | z.2 < 1}
  · obtain ⟨⟨a, s⟩, -, rfl⟩ := h
    rw [reparam_collar, height_collar, height_collar]
  · rw [S.reparam_of_notMem f hf t h, S.height_of_notMem h, hf]

theorem reparam_injective (t : I) {x y : S.N} (h : S.reparam f hf (t, x) = S.reparam f hf (t, y))
    (hh : S.height x = S.height y) : x = y := by
  rcases lt_or_eq_of_le (unitInterval.le_one' : S.height x ≤ 1) with hx | hx
  · obtain ⟨a, ha⟩ := S.eq_collar_of_height_lt hx
    obtain ⟨b, hb⟩ := S.eq_collar_of_height_lt (hh ▸ hx)
    rw [← ha, ← hb, reparam_collar, reparam_collar, hh] at h
    rw [← ha, ← hb, hh]
    exact congrArg (fun c => S.collar (c, S.height y)) (congrArg Prod.fst (S.injective_collar h))
  · have key : ∀ z : S.N, S.height z = 1 → S.reparam f hf (t, z) = z := fun z hz => by
      by_cases hm : z ∈ S.collar '' {z | z.2 < 1}
      · obtain ⟨⟨a, s⟩, hs, rfl⟩ := hm
        rw [height_collar] at hz
        exact absurd (show s < 1 from hs) (hz ▸ lt_irrefl _)
      · exact S.reparam_of_notMem f hf t hm
    rwa [key x hx, key y (hh ▸ hx)] at h

theorem exists_reparam_eq (t : I) {q : S.N} {s : I} (hs : f (t, s) = S.height q)
    (h1 : S.height q = 1 → s = 1) : ∃ p, S.height p = s ∧ S.reparam f hf (t, p) = q := by
  rcases lt_or_eq_of_le (unitInterval.le_one' : S.height q ≤ 1) with hq | hq
  · obtain ⟨a, ha⟩ := S.eq_collar_of_height_lt hq
    exact ⟨S.collar (a, s), S.height_collar _, by rw [reparam_collar, hs, ha]⟩
  · obtain rfl := h1 hq
    refine ⟨q, hq, ?_⟩
    by_cases hm : q ∈ S.collar '' {z | z.2 < 1}
    · obtain ⟨⟨a, u⟩, hu, rfl⟩ := hm
      rw [height_collar] at hq
      exact absurd (show u < 1 from hu) (hq ▸ lt_irrefl _)
    · exact S.reparam_of_notMem f hf t hm

end Reparam

theorem glue_injective_of_height_ne {p q : S.N} (hp : S.height p ≠ 0) (h : S.glue p = S.glue q) :
    p = q := by
  rcases S.of_glue_eq p q h with h | ⟨⟨a, rfl⟩, -⟩
  · exact h
  · exact absurd (S.height_collar (a, 0)) hp

omit [CompactSpace A] in
theorem isQuotientMap_glue : IsQuotientMap S.glue :=
  S.glue.continuous.isClosedMap.isQuotientMap S.glue.continuous S.surjective_glue

theorem height_factorsThrough : FactorsThrough S.height S.glue := fun p q h => by
  rcases S.of_glue_eq p q h with h | ⟨⟨a, rfl⟩, b, rfl⟩
  · rw [h]
  · rw [height_collar, height_collar]

def level : C(S.M, I) := S.isQuotientMap_glue.lift S.height S.height_factorsThrough

theorem level_glue (p : S.N) : S.level (S.glue p) = S.height p :=
  DFunLike.congr_fun (S.isQuotientMap_glue.lift_comp S.height S.height_factorsThrough) p

def lam : C(A × I, S.M) := S.glue.comp S.collar

theorem level_lam (z : A × I) : S.level (S.lam z) = z.2 :=
  (S.level_glue _).trans (S.height_collar z)

theorem eq_lam_of_level_lt {x : S.M} (hx : S.level x < 1) : ∃ a, S.lam (a, S.level x) = x := by
  obtain ⟨p, rfl⟩ := S.surjective_glue x
  rw [level_glue] at hx ⊢
  obtain ⟨a, ha⟩ := S.eq_collar_of_height_lt hx
  exact ⟨a, congrArg S.glue ha⟩

omit [CompactSpace A] in
theorem lam_eq {a b : A} {s u : I} (h : S.lam (a, s) = S.lam (b, u)) :
    (a, s) = (b, u) ∨ s = 0 ∧ u = 0 := by
  rcases S.of_glue_eq _ _ h with h | ⟨⟨c, hc⟩, d, hd⟩
  · exact Or.inl (S.injective_collar h)
  · exact Or.inr ⟨(Prod.ext_iff.mp (S.injective_collar hc)).2,
      (Prod.ext_iff.mp (S.injective_collar hd)).2⟩

omit [CompactSpace A] in
theorem dense_compl_range_lam : Dense (range fun a => S.lam (a, 0))ᶜ := by
  have hN : Dense (range fun a => S.collar (a, 0))ᶜ := by
    intro x
    by_cases hx : x ∈ range fun a => S.collar (a, 0)
    · obtain ⟨a, rfl⟩ := hx
      have h0 : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
        rw [closure_Ioo (zero_ne_one' I)]
        exact ⟨le_rfl, zero_le_one⟩
      have hc : Continuous fun s : I => S.collar (a, s) :=
        S.collar.continuous.comp (continuous_const.prodMk continuous_id)
      have h1 := mem_closure_image (x := (0 : I)) hc.continuousAt h0
      refine closure_mono ?_ h1
      rintro _ ⟨s, hs, rfl⟩ ⟨b, hb⟩
      exact hs.1.ne (Prod.ext_iff.mp (S.injective_collar hb)).2
    · exact subset_closure hx
  refine (S.surjective_glue.denseRange.dense_image S.glue.continuous hN).mono ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨a, ha⟩
  rcases S.of_glue_eq _ _ ha with e | ⟨-, b, hb⟩
  · exact hq ⟨a, e⟩
  · exact hq ⟨b, hb.symm⟩

end Sheet

end Novikov.CollarPinch
