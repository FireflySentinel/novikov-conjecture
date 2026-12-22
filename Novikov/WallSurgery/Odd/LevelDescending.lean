module

public import Novikov.WallSurgery.Odd.LevelAvoid
public import Novikov.SmoothCobordism.LevelGroup.Basic

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.SmoothCobordism.RelativeCobordism
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction
  Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
  Novikov.SmoothCobordism.Rearrange Novikov.SmoothCobordism.Slide
  Novikov.SmoothCobordism.LevelGroup

universe u

section Level

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V V' B}
  {f : c.MorseFunction} (ξ : f.GradientLikeField)

theorem isOpenEmbedding_flowBox {t : ℝ} (hreg : IsRegularLevel f t) (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsOpenEmbedding fun p : levelSet f t × ℝ => flow ξ p.2 p.1.1 := by
  set U : Set c.total := levelDomain ξ t ∩ (range c.side)ᶜ with hU
  have Uo : IsOpen U := (isOpen_levelDomain hreg).inter isClosed_range_side.isOpen_compl
  have val (y : levelSet f t) : f y.1 ∈ Ioo (0 : ℝ) 1 := y.2.1.symm ▸ ht
  have mem (p : levelSet f t × ℝ) : flow ξ p.2 p.1.1 ∈ U := by
    refine ⟨⟨value_flow_mem_Ioo ξ (val _) _, -p.2, ?_⟩, fun h => ?_⟩
    · rw [flow_neg_flow]
      exact p.1.2.1
    · exact p.1.2.2 ((flow_mem_side_iff ξ _ _).1 h)
  have back (x : U) : levelPush ξ t x.1 ∈ levelSet f t :=
    ⟨apply_levelPush x.2.1, fun h => x.2.2 ((flow_mem_side_iff ξ _ _).1 h)⟩
  let h : levelSet f t × ℝ ≃ₜ U :=
    { toFun := fun p => ⟨_, mem p⟩
      invFun := fun x => (⟨_, back x⟩, -levelTime ξ t x.1)
      left_inv := fun p => by
        have e₁ : levelTime ξ t (flow ξ p.2 p.1.1) = -p.2 := by
          refine levelTime_eq hreg (value_flow_mem_Ioo ξ (val _) _) ?_
          rw [flow_neg_flow]
          exact p.1.2.1
        refine Prod.ext (Subtype.ext ?_) ?_
        · change flow ξ (levelTime ξ t (flow ξ p.2 p.1.1)) (flow ξ p.2 p.1.1) = p.1.1
          rw [e₁, flow_neg_flow]
        · change -levelTime ξ t (flow ξ p.2 p.1.1) = p.2
          rw [e₁, neg_neg]
      right_inv := fun x => Subtype.ext (flow_neg_flow ξ _ _)
      continuous_toFun := ((continuous_flow ξ).comp
        (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
      continuous_invFun := by
        have c₁ : Continuous fun x : U => levelPush ξ t x.1 :=
          (continuousOn_levelPush hreg).comp_continuous continuous_subtype_val fun x => x.2.1
        have c₂ : Continuous fun x : U => levelTime ξ t x.1 :=
          (continuousOn_levelTime hreg).comp_continuous continuous_subtype_val fun x => x.2.1
        exact (c₁.subtype_mk _).prodMk c₂.neg }
  exact Uo.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

theorem exists_avoid_leftHandSet
    (hidx : ∀ p ∈ f.criticalPoints, p ∈ ξ.criticalOfIndex (k + 1)) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) {N : Set c.total} (hN : IsOpen N)
    (hNI : ∀ x ∈ N, f x ∈ Ioo (0 : ℝ) 1 ∧ x ∉ f.criticalPoints) {q : ℕ} (hq : q ≤ k)
    (f₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total)) (hf₀ : ∀ x, f₀ x ∈ N)
    {S : Set (closedBall (0 : EuclideanSpace ℝ (Fin q)) 1)} (hS : IsClosed S)
    (hfS : ∀ x ∈ S, f (f₀ x) = a) :
    IsOpen (N \ {x | ∃ p ∈ f.criticalPoints, f p < a ∧ x ∈ ξ.leftHandSet p}) ∧
      ∃ f' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total), f₀.HomotopicRel f' S ∧
        ∀ x, f' x ∈ N \ {x | ∃ p ∈ f.criticalPoints, f p < a ∧ x ∈ ξ.leftHandSet p} := by
  classical
  have hfin : (f '' f.criticalPoints).Finite := ξ.finite_criticalPoints.image _
  set W : Finset ℝ := hfin.toFinset with hW
  have memW (v) : v ∈ W ↔ ∃ p ∈ f.criticalPoints, f p = v := by
    rw [hW, hfin.mem_toFinset]
    rfl
  have valW (v) (hv : v ∈ W) : v ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨p, hp, rfl⟩ := (memW v).1 hv
    exact mem_Ioo_of_mem_criticalPoints hp
  set D : Finset ℝ → Set c.total :=
    fun s => {x | ∃ p ∈ f.criticalPoints, f p ∈ s ∧ x ∈ ξ.leftHandSet p} with hD
  have Do (s : Finset ℝ) (hsW : ∀ u ∈ s, u ∈ W ∧ u < a)
      (hlow : ∀ u ∈ s, ∀ w ∈ W, w ≤ u → w ∈ s) : IsOpen (N \ D s) := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have e : D ∅ = ∅ := eq_empty_of_forall_notMem fun x ⟨p, _, h, _⟩ =>
        Finset.notMem_empty _ h
      rwa [e, sdiff_empty]
    set u := s.max' hs with hu
    have us : u ∈ s := s.max'_mem hs
    set T : Finset ℝ := insert a (W.filter (u < ·)) with hT
    have Tne : T.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
    have ut : u < T.min' Tne := by
      refine (Finset.lt_min'_iff _ _).2 fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      exacts [(hsW u us).2, (Finset.mem_filter.1 hy).2]
    have ta : T.min' Tne ≤ a := T.min'_le _ (Finset.mem_insert_self _ _)
    set r := (u + T.min' Tne) / 2 with hr
    have ur : u < r := by linarith
    have rt : r < T.min' Tne := by linarith
    have r01 : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨(valW u (hsW u us).1).1.trans ur, rt.trans_le (ta.trans ha.2.le)⟩
    have gap (w) (hw : w ∈ W) (h : u < w) : r < w :=
      rt.trans_le (T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hw, h⟩)))
    have rreg : ∀ p ∈ f.criticalPoints, f p ≠ r := fun p hp h => by
      have hw : f p ∈ W := (memW _).2 ⟨p, hp, rfl⟩
      have := gap _ hw (h ▸ ur)
      exact this.ne h.symm
    have e : N \ D s = N ∩ (levelDomain ξ r ∪ {x | u < f x}) := by
      ext x
      constructor
      · rintro ⟨hx, hxD⟩
        refine ⟨hx, ?_⟩
        by_cases hux : u < f x
        · exact .inr hux
        rw [not_lt] at hux
        rcases mem_levelDomain_or (ξ := ξ) rreg r01 (hNI x hx).1 with
          h | ⟨p, hp, hpr, hxp⟩ | ⟨p, hp, hpr, hxp⟩
        · exact .inl h
        · have hw : f p ∈ W := (memW _).2 ⟨p, hp, rfl⟩
          have hpu : f p ≤ u := not_lt.1 fun h => (gap _ hw h).not_gt hpr
          exact (hxD ⟨p, hp, hlow u us _ hw hpu, hxp⟩).elim
        · have := Novikov.SmoothCobordism.LevelGroup.le_value_of_mem_rightHandSet ξ (hNI x hx).1 hp hxp
          linarith
      · rintro ⟨hx, h⟩
        refine ⟨hx, fun ⟨p, hp, hps, hxp⟩ => ?_⟩
        have hpu : f p ≤ u := s.le_max' _ hps
        rcases h with h | h
        · obtain ⟨t, ht⟩ := h.2
          have := Novikov.SmoothCobordism.LevelGroup.value_le_of_mem_leftHandSet ξ
            (value_flow_mem_Ioo ξ (hNI x hx).1 t) hp
            ((flow_mem_leftHandSet_iff ξ (hNI x hx).1 hp t).2 hxp)
          linarith
        · change u < f x at h
          have := Novikov.SmoothCobordism.LevelGroup.value_le_of_mem_leftHandSet ξ (hNI x hx).1 hp hxp
          linarith
    rw [e]
    exact hN.inter ((isOpen_levelDomain rreg).union
      (isOpen_lt continuous_const f.contMDiff.continuous))
  have step (s : Finset ℝ) : (∀ u ∈ s, u ∈ W ∧ u < a) → (∀ u ∈ s, ∀ w ∈ W, w ≤ u → w ∈ s) →
      ∃ f' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, c.total), f₀.HomotopicRel f' S ∧
        ∀ x, f' x ∈ N \ D s := by
    induction s using Finset.induction_on_max with
    | empty => exact fun _ _ => ⟨f₀, .refl _, fun x => ⟨hf₀ x, fun ⟨p, _, h, _⟩ =>
        Finset.notMem_empty _ h⟩⟩
    | insert v s hv ih =>
      intro hsW hlow
      have hsW' : ∀ u ∈ s, u ∈ W ∧ u < a := fun u hu => hsW u (Finset.mem_insert_of_mem hu)
      have hlow' : ∀ u ∈ s, ∀ w ∈ W, w ≤ u → w ∈ s := fun u hu w hw h => by
        rcases Finset.mem_insert.1 (hlow u (Finset.mem_insert_of_mem hu) w hw h) with rfl | h'
        · exact absurd h (not_le.2 (hv u hu))
        · exact h'
      obtain ⟨g, hfg, hg⟩ := ih hsW' hlow'
      have vW := hsW v (Finset.mem_insert_self _ _)
      have v01 := valW v vW.1
      set L : Set c.total := D {v} with hL
      have split : (N \ D s) \ L = N \ D (insert v s) := by
        ext x
        constructor
        · rintro ⟨⟨hx, h₁⟩, h₂⟩
          refine ⟨hx, fun ⟨p, hp, hps, hxp⟩ => ?_⟩
          rcases Finset.mem_insert.1 hps with h | h
          · exact h₂ ⟨p, hp, Finset.mem_singleton.2 h, hxp⟩
          · exact h₁ ⟨p, hp, h, hxp⟩
        · rintro ⟨hx, h⟩
          refine ⟨⟨hx, fun ⟨p, hp, hps, hxp⟩ => h ⟨p, hp, Finset.mem_insert_of_mem hps, hxp⟩⟩,
            fun ⟨p, hp, hps, hxp⟩ => h ⟨p, hp, ?_, hxp⟩⟩
          rw [Finset.mem_singleton.1 hps]
          exact Finset.mem_insert_self _ _
      have gS : ∀ x ∈ S, g x ∉ L := fun x hx ⟨p, hp, hps, hxp⟩ => by
        obtain ⟨H⟩ := hfg
        have e : g x = f₀ x := (H.fst_eq_snd hx).symm
        have h₁ := Novikov.SmoothCobordism.LevelGroup.value_le_of_mem_leftHandSet ξ
          (show f (g x) ∈ Ioo (0 : ℝ) 1 by rw [e, hfS x hx]; exact ha) hp hxp
        rw [e, hfS x hx, Finset.mem_singleton.1 hps] at h₁
        exact h₁.not_gt vW.2
      have charts : ∀ x ∈ (N \ D s) ∩ L, ∃ φ : (EuclideanSpace ℝ (Fin k) × ℝ) ×
          EuclideanSpace ℝ (Fin (k + 1)) → c.total, IsOpenEmbedding φ ∧ φ 0 = x ∧
            ∀ z, φ z ∈ N \ D s → (φ z ∈ L ↔ z.2 = 0) := by
        rintro x ⟨⟨hx, -⟩, p, hp, hpv, hxp⟩
        rw [Finset.mem_singleton] at hpv
        obtain ⟨hx01, hxc⟩ := hNI x hx
        have hxv : f x < v := by
          refine lt_of_lt_of_le (b := f (flow ξ 1 x)) ?_ ?_
          · have h := strictMono_value_flow ξ hx01 hxc (zero_lt_one' ℝ)
            simpa only [flow_zero] using h
          · exact hpv ▸ Novikov.SmoothCobordism.LevelGroup.value_le_of_mem_leftHandSet ξ
              (value_flow_mem_Ioo ξ hx01 1) hp ((flow_mem_leftHandSet_iff ξ hx01 hp 1).2 hxp)
        set T : Finset ℝ := insert 0 (insert (f x) (W.filter (· < v))) with hT
        have Tne : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
        have tv : T.max' Tne < v := by
          refine (Finset.max'_lt_iff _ _).2 fun y hy => ?_
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact v01.1
          rcases Finset.mem_insert.1 hy with rfl | hy
          exacts [hxv, (Finset.mem_filter.1 hy).2]
        have t0 : 0 ≤ T.max' Tne := T.le_max' _ (Finset.mem_insert_self _ _)
        have xt : f x ≤ T.max' Tne :=
          T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        set t := (T.max' Tne + v) / 2 with ht
        have Tt : T.max' Tne < t := by linarith
        have tlt : t < v := by linarith
        have t01 : t ∈ Ioo (0 : ℝ) 1 := ⟨t0.trans_lt Tt, tlt.trans v01.2⟩
        have gap (p') (hp' : p' ∈ f.criticalPoints) (h : t ≤ f p') : v ≤ f p' := by
          refine not_lt.1 fun h' => (Tt.trans_le h).not_ge (T.le_max' _ ?_)
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.2 ⟨(memW _).2 ⟨p', hp', rfl⟩, h'⟩))
        have treg : IsRegularLevel f t := fun p' hp' h => by
          have := gap p' hp' h.ge
          linarith
        obtain ⟨s₀, hs₀⟩ : ∃ s₀, f (flow ξ s₀ x) = t := by
          have hlim := (f.contMDiff.continuous.tendsto p).comp
            (tendsto_flow_of_mem_leftHandSet ξ hx01 hp hxp)
          rw [hpv] at hlim
          obtain ⟨s₁, hs₁, h0⟩ := ((hlim.eventually (lt_mem_nhds tlt)).and
            (eventually_ge_atTop 0)).exists
          have hc : Continuous fun s => f (flow ξ s x) :=
            f.contMDiff.continuous.comp (continuous_flow_time ξ x)
          obtain ⟨s, -, hs⟩ := intermediate_value_Icc h0 hc.continuousOn
            (show t ∈ Icc (f (flow ξ 0 x)) (f (flow ξ s₁ x)) from
              ⟨by rw [flow_zero]; exact xt.trans Tt.le, le_of_lt hs₁⟩)
          exact ⟨s, hs⟩
        set y := flow ξ s₀ x with hy
        have yp : y ∈ ξ.leftHandSet p := (flow_mem_leftHandSet_iff ξ hx01 hp s₀).2 hxp
        have yside : y ∉ range c.side := fun h => by
          have hxs : x ∈ range c.side := (flow_mem_side_iff ξ _ _).1 h
          have hps : p ∈ range c.side := isClosed_range_side.mem_of_tendsto
            (tendsto_flow_of_mem_leftHandSet ξ hx01 hp hxp)
            (Eventually.of_forall fun s => (flow_mem_side_iff ξ _ _).2 hxs)
          exact notMem_side_of_mem_criticalPoints hp hps
        obtain ⟨g₀, g₀o, g₀0, g₀z⟩ := exists_chart ξ (d := k) (m := k + 1) (by omega)
          (hidx p hp) t01.1 (hpv ▸ tlt) (fun p' hp' h => hpv ▸ gap p' hp' h)
          (show y ∈ levelSet f t from ⟨hs₀, yside⟩) yp
        set e₁ : (EuclideanSpace ℝ (Fin k) × ℝ) × EuclideanSpace ℝ (Fin (k + 1)) ≃ₜ
            (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) × ℝ :=
          (Homeomorph.prodAssoc _ _ _).trans (((Homeomorph.refl _).prodCongr
            (Homeomorph.prodComm _ _)).trans (Homeomorph.prodAssoc _ _ _).symm)
        set e₂ : (EuclideanSpace ℝ (Fin k) × ℝ) × EuclideanSpace ℝ (Fin (k + 1)) ≃ₜ
            (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1))) × ℝ :=
          e₁.trans ((Homeomorph.refl _).prodCongr (Homeomorph.addRight (-s₀)))
        set φ : (EuclideanSpace ℝ (Fin k) × ℝ) × EuclideanSpace ℝ (Fin (k + 1)) → c.total :=
          fun z => flow ξ (z.1.2 + -s₀) (g₀ (z.1.1, z.2)).1 with hφ
        refine ⟨φ, ?_, ?_, fun z _ => ?_⟩
        · exact (isOpenEmbedding_flowBox ξ treg t01).comp
            ((g₀o.prodMap IsOpenEmbedding.id).comp e₂.isOpenEmbedding)
        · change flow ξ (0 + -s₀) (g₀ 0).1 = x
          rw [zero_add, g₀0, hy, flow_neg_flow]
        have gv : f (g₀ (z.1.1, z.2)).1 ∈ Ioo (0 : ℝ) 1 := (g₀ (z.1.1, z.2)).2.1.symm ▸ t01
        have inv (p' : c.total) (hp' : p' ∈ f.criticalPoints) :
            φ z ∈ ξ.leftHandSet p' ↔ (g₀ (z.1.1, z.2)).1 ∈ ξ.leftHandSet p' := by
          constructor
          · exact (flow_mem_leftHandSet_iff ξ gv hp' _).1
          · exact (flow_mem_leftHandSet_iff ξ gv hp' _).2
        refine Iff.trans ?_ (g₀z (z.1.1, z.2)).symm
        constructor
        · rintro ⟨p', hp', h₁, h₂⟩
          refine ⟨p', hp', ?_, (inv p' hp').1 h₂⟩
          rw [Finset.mem_singleton.1 h₁, hpv]
        · rintro ⟨p', hp', h₁, h₂⟩
          exact ⟨p', hp', Finset.mem_singleton.2 (h₁.trans hpv), (inv p' hp').2 h₂⟩
      obtain ⟨g', hgg', hg'⟩ := exists_homotopicRel_compl (Do s hsW' hlow')
        (split ▸ Do (insert v s) hsW hlow) (show q < k + 1 by omega) charts g hg hS gS
      exact ⟨g', hfg.trans hgg', fun x => split ▸ hg' x⟩
  set s := W.filter (· < a) with hs
  have hsW : ∀ u ∈ s, u ∈ W ∧ u < a := fun u hu => Finset.mem_filter.1 hu
  have hlow : ∀ u ∈ s, ∀ w ∈ W, w ≤ u → w ∈ s := fun u hu w hw h =>
    Finset.mem_filter.2 ⟨hw, h.trans_lt (hsW u hu).2⟩
  have e : {x | ∃ p ∈ f.criticalPoints, f p < a ∧ x ∈ ξ.leftHandSet p} = D s := by
    ext x
    constructor
    · rintro ⟨p, hp, h, hx⟩
      exact ⟨p, hp, Finset.mem_filter.2 ⟨(memW _).2 ⟨p, hp, rfl⟩, h⟩, hx⟩
    · rintro ⟨p, hp, h, hx⟩
      exact ⟨p, hp, (hsW _ h).2, hx⟩
  rw [e]
  exact ⟨Do s hsW hlow, step s hsW hlow⟩

end Level

end Novikov.WallSurgery.Odd
