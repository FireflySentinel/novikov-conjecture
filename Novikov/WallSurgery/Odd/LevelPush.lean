module

public import Novikov.WallSurgery.Realization.EndCollar
public import Novikov.SmoothCobordism.Slide.MorseReverse

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.SmoothCobordism.RelativeCobordism
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction
open Novikov.WallSurgery.Realization (exists_endCollar)

universe u

theorem exists_push_lower {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1))}
    {B : CompactManifold.{u} (closedModel n)} (c : RelativeCobordism V V' B) (f : c.MorseFunction)
    {a : ℝ} (ha : 0 < a) :
    ∃ H : I × c.total → c.total, Continuous H ∧ (∀ x, H (0, x) = x) ∧
      (∀ t x, a ≤ f x → H (t, x) = x) ∧ (∀ x, H (1, x) ∉ range c.lower) ∧
        ∀ x, x ∉ range c.upper → H (1, x) ∉ range c.upper := by
  classical
  obtain ⟨κ, δ, -, -, κc, κi, κ0, -, κl, κu, κlow⟩ := exists_endCollar c
  have Vo : IsOpen {p : V × I | f (κ p) < a} :=
    isOpen_lt (f.contMDiff.continuous.comp κc) continuous_const
  have V0 : (univ : Set V) ×ˢ ({0} : Set I) ⊆ {p : V × I | f (κ p) < a} := by
    rintro ⟨v, s⟩ ⟨-, hs⟩
    rw [mem_singleton_iff] at hs
    subst hs
    change f (κ (v, 0)) < a
    rw [κ0, (f.eq_zero_iff _).2 (mem_range_self v)]
    exact ha
  obtain ⟨u, w, -, wo, uu, w0, uw⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton Vo V0
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 wo 0 (w0 rfl)
  set ε : ℝ := min (r / 2) (1 / 2) with hε
  have ε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have ε1 : ε ≤ 1 / 2 := min_le_right _ _
  have low (p : V × I) (hp : (p.2 : ℝ) ≤ ε) : f (κ p) < a := by
    refine uw (show p ∈ u ×ˢ w from ⟨uu (mem_univ _), hr ?_⟩)
    have h₁ : ε ≤ r / 2 := min_le_left _ _
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
      abs_of_nonneg p.2.2.1]
    linarith
  let m (t : I) : I := ⟨t * ε, mul_nonneg t.2.1 ε0.le,
    (mul_le_of_le_one_left ε0.le t.2.2).trans (ε1.trans (by norm_num))⟩
  have mc : Continuous m := (continuous_subtype_val.mul continuous_const).subtype_mk _
  have mhalf (t : I) : (m t : ℝ) ≤ 1 / 2 := (mul_le_of_le_one_left ε0.le t.2.2).trans ε1
  set K : Set (V × I) := {p | (p.2 : ℝ) ≤ 1 / 2} with hK
  have Kc : IsCompact K :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 Kc
  have κK : IsClosedEmbedding fun p : K => κ p.1 :=
    (κc.comp continuous_subtype_val).isClosedEmbedding (κi.comp Subtype.val_injective)
  set C₁ : Set c.total := range fun p : K => κ p.1 with hC₁
  set O : Set c.total := κ '' {p | (p.2 : ℝ) < 1 / 2} with hO
  have Oo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    change (p.2 : ℝ) < 1 / 2 at hp
    have hl := κl p (hp.trans (by norm_num))
    set inv := hl.localInverse with hinv
    have hmem : κ p ∈ inv.source := hl.localInverse_mem_source
    have hia : inv (κ p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    have hc : ContinuousAt (fun y => ((inv y).2 : ℝ)) (κ p) :=
      continuous_subtype_val.continuousAt.comp
        (inv.toOpenPartialHomeomorph.continuousAt hmem).snd
    have h₁ : ∀ᶠ y in 𝓝 (κ p), ((inv y).2 : ℝ) < 1 / 2 := by
      refine hc.eventually (gt_mem_nhds ?_)
      change ((inv (κ p)).2 : ℝ) < 1 / 2
      rw [hia]
      exact hp
    filter_upwards [inv.open_source.mem_nhds hmem, h₁] with y hy hy'
    exact ⟨inv y, hy', hl.localInverse_right_inv hy⟩
  set e := κK.isEmbedding.toHomeomorph with he
  have ev (x : C₁) : κ (e.symm x).1 = x.1 :=
    congrArg Subtype.val (e.apply_symm_apply x)
  set H : I × c.total → c.total := fun q =>
    if h : q.2 ∈ C₁ then
      κ ((e.symm ⟨q.2, h⟩).1.1, max (e.symm ⟨q.2, h⟩).1.2 (m q.1)) else q.2 with hH
  have H₁ (t : I) (p : V × I) (hp : (p.2 : ℝ) ≤ 1 / 2) :
      H (t, κ p) = κ (p.1, max p.2 (m t)) := by
    have h : κ p ∈ C₁ := ⟨⟨p, hp⟩, rfl⟩
    have e₁ : (e.symm ⟨κ p, h⟩).1 = p := κi (ev ⟨κ p, h⟩)
    simp only [hH, dite_eq_left h, e₁]
  have Hout (t : I) (x) (hx : x ∉ C₁) : H (t, x) = x := dite_eq_right hx
  have H₂ (t : I) (x) (hx : x ∉ O) : H (t, x) = x := by
    by_cases h : x ∈ C₁
    swap
    · exact Hout t x h
    obtain ⟨⟨p, hp⟩, rfl⟩ := h
    have hp2 : (p.2 : ℝ) = 1 / 2 := le_antisymm hp (not_lt.1 fun h => hx ⟨p, h, rfl⟩)
    have hm : m t ≤ p.2 := Subtype.coe_le_coe.1 ((mhalf t).trans_eq hp2.symm)
    change H (t, κ p) = κ p
    rw [H₁ t p hp, max_eq_left hm]
  have Hc : Continuous H := by
    have c₁ : ContinuousOn H (Prod.snd ⁻¹' C₁) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hx : Continuous fun q : (Prod.snd ⁻¹' C₁ : Set (I × c.total)) =>
          (e.symm ⟨q.1.2, q.2⟩).1 :=
        continuous_subtype_val.comp (e.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
      have e' : (Prod.snd ⁻¹' C₁ : Set (I × c.total)).domRestrict H =
          fun q => κ ((e.symm ⟨q.1.2, q.2⟩).1.1,
            max (e.symm ⟨q.1.2, q.2⟩).1.2 (m q.1.1)) :=
        funext fun q => dite_eq_left q.2
      rw [e']
      exact κc.comp ((continuous_fst.comp hx).prodMk ((continuous_snd.comp hx).max
        (mc.comp (continuous_fst.comp continuous_subtype_val))))
    have c₂ : ContinuousOn H (Prod.snd ⁻¹' Oᶜ) :=
      continuous_snd.continuousOn.congr fun q hq => H₂ q.1 q.2 hq
    have h := c₁.union_of_isClosed c₂ (κK.isClosed_range.preimage continuous_snd)
      (Oo.isClosed_compl.preimage continuous_snd)
    refine continuousOn_univ.1 (h.mono fun q _ => ?_)
    by_cases hq : q.2 ∈ O
    · obtain ⟨p, hp, e₁⟩ := hq
      exact .inl ⟨⟨p, show (p.2 : ℝ) ≤ 1 / 2 from le_of_lt hp⟩, e₁⟩
    · exact .inr hq
  have H1 (x) (hx : x ∈ C₁) : ∃ p : V × I, 0 < (p.2 : ℝ) ∧ H (1, x) = κ p := by
    obtain ⟨⟨p, hp⟩, rfl⟩ := hx
    refine ⟨(p.1, max p.2 (m 1)), ?_, H₁ 1 p hp⟩
    refine lt_of_lt_of_le ?_ (Subtype.coe_le_coe.2 (le_max_right p.2 (m 1)))
    change 0 < ((1 : I) : ℝ) * ε
    rw [Set.Icc.coe_one, one_mul]
    exact ε0
  refine ⟨H, Hc, fun x => ?_, fun t x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ C₁
    swap
    · exact Hout 0 x h
    obtain ⟨⟨p, hp⟩, rfl⟩ := h
    have hm : m 0 ≤ p.2 := Subtype.coe_le_coe.1 (by
      change ((0 : I) : ℝ) * ε ≤ p.2
      rw [Set.Icc.coe_zero, zero_mul]
      exact p.2.2.1)
    change H (0, κ p) = κ p
    rw [H₁ 0 p hp, max_eq_left hm]
  · by_cases h : x ∈ C₁
    swap
    · exact Hout t x h
    obtain ⟨⟨p, hp⟩, rfl⟩ := h
    have hpε : ε < p.2 := not_le.1 fun h => (low p h).not_ge hx
    have hm : m t ≤ p.2 := Subtype.coe_le_coe.1
      ((mul_le_of_le_one_left ε0.le t.2.2).trans hpε.le)
    change H (t, κ p) = κ p
    rw [H₁ t p hp, max_eq_left hm]
  · by_cases h : x ∈ C₁
    · obtain ⟨p, hp, e₁⟩ := H1 x h
      rw [e₁]
      intro hl
      rw [κlow p hl] at hp
      exact lt_irrefl _ hp
    · rw [Hout 1 x h]
      rintro ⟨v, rfl⟩
      exact h ⟨⟨(v, 0), by
        change ((0 : I) : ℝ) ≤ 1 / 2
        rw [Set.Icc.coe_zero]
        norm_num⟩, κ0 v⟩
  · by_cases h : x ∈ C₁
    · obtain ⟨p, -, e₁⟩ := H1 x h
      rw [e₁]
      exact κu p
    · rwa [Hout 1 x h]

theorem exists_homotopicRel_interior {n : ℕ} {V V' : CompactManifold.{u} (manifoldModel (n + 1))}
    {B : CompactManifold.{u} (closedModel n)} (c : RelativeCobordism V V' B) (g : c.MorseFunction)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {Z : Type*} [TopologicalSpace Z] (d : C(Z, c.total))
    {S : Set Z} (hd : ∀ x ∈ S, g (d x) = a) :
    ∃ d' : C(Z, c.total), d.HomotopicRel d' S ∧ ∀ x, g (d' x) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨H₁, H₁c, H₁0, H₁fix, H₁low, -⟩ := exists_push_lower c g ha.1
  obtain ⟨H₂, H₂c, H₂0, H₂fix, H₂low, H₂up⟩ :=
    exists_push_lower c.reverse g.reverse (show (0 : ℝ) < 1 - a by linarith [ha.2])
  let d₁ : C(Z, c.total) := ⟨fun x => H₁ (1, d x), H₁c.comp (continuous_const.prodMk d.continuous)⟩
  have h₁ : d.HomotopicRel d₁ S :=
    ⟨{ toFun := fun w => H₁ (w.1, d w.2)
       continuous_toFun := H₁c.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))
       map_zero_left := fun x => H₁0 _
       map_one_left := fun _ => rfl
       prop' := fun t x hx => H₁fix t _ (hd x hx).ge }⟩
  have d₁S (x) (hx : x ∈ S) : g (d₁ x) = a := by
    obtain ⟨H⟩ := h₁
    rw [← H.fst_eq_snd hx]
    exact hd x hx
  let d₂ : C(Z, c.total) :=
    ⟨fun x => H₂ (1, d₁ x), H₂c.comp (continuous_const.prodMk d₁.continuous)⟩
  have h₂ : d₁.HomotopicRel d₂ S :=
    ⟨{ toFun := fun w => H₂ (w.1, d₁ w.2)
       continuous_toFun := H₂c.comp (continuous_fst.prodMk (d₁.continuous.comp continuous_snd))
       map_zero_left := fun x => H₂0 _
       map_one_left := fun _ => rfl
       prop' := fun t x hx => H₂fix t _ (show 1 - a ≤ 1 - g (d₁ x) by rw [d₁S x hx]) }⟩
  refine ⟨d₂, h₁.trans h₂, fun x => ?_⟩
  have low : d₂ x ∉ range c.lower := H₂up (d₁ x) (H₁low (d x))
  have up : d₂ x ∉ range c.upper := H₂low (d₁ x)
  have m := g.mem_Icc (d₂ x)
  exact ⟨m.1.lt_of_ne fun h => low ((g.eq_zero_iff _).1 h.symm),
    m.2.lt_of_ne fun h => up ((g.eq_one_iff _).1 h)⟩

end Novikov.WallSurgery.Odd
