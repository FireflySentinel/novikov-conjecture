module

public import Novikov.SmoothStructure.Concordance.Face

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure

section Chart

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

theorem mem_frontier_manifold (q : ManifoldHalfSpace (n + 1)) :
    manifoldModel (n + 1) q ∈ frontier (range (manifoldModel (n + 1))) ↔ q.1 0 = 0 := by
  have fr : frontier (range (manifoldModel (n + 1))) = {w : Fin (n + 1) → ℝ | w 0 = 0} := by
    have := (isOpenMap_eval (X := fun _ : Fin (n + 1) => ℝ) 0).preimage_frontier_eq_frontier_preimage
      (continuous_apply (A := fun _ : Fin (n + 1) => ℝ) 0) (Ici (0 : ℝ))
    rw [frontier_Ici] at this
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    exact this.symm
  rw [fr]
  rfl

theorem mem_boundary_iff_coord {c : OpenPartialHomeomorph M (ManifoldHalfSpace (n + 1))}
    {x : M} (hx : x ∈ c.source) :
    x ∈ (manifoldModel (n + 1)).boundary M ↔ (c x).1 0 = 0 :=
  (mem_boundary_iff_of_chart hx).trans (mem_frontier_manifold (c x))

theorem isClosed_halfSpaceBoundary : IsClosed ((manifoldModel (n + 1)).boundary M) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  set c := chartAt (ManifoldHalfSpace (n + 1)) x with hc
  have cx : x ∈ c.source := mem_chart_source _ x
  have pos : 0 < (c x).1 0 :=
    ((c x).2 0 rfl).lt_of_ne fun h => hx ((mem_boundary_iff_coord cx).2 h.symm)
  have cont : ContinuousAt (fun y => (c y).1 0) x :=
    ((continuous_apply 0).comp continuous_subtype_val).continuousAt.comp (c.continuousAt cx)
  filter_upwards [c.open_source.mem_nhds cx, cont.eventually (lt_mem_nhds pos)] with y hy h
  exact fun k => h.ne' ((mem_boundary_iff_coord hy).1 k)

theorem mem_closure_compl_boundary (y : M) :
    y ∈ closure ((manifoldModel (n + 1)).boundary M)ᶜ := by
  by_cases hy : y ∈ (manifoldModel (n + 1)).boundary M
  swap
  · exact subset_closure hy
  set c := chartAt (ManifoldHalfSpace (n + 1)) y with hc
  have cy : y ∈ c.source := mem_chart_source _ y
  set v := manifoldModel (n + 1) (c y) with hv
  have v0 : v 0 = 0 := (mem_boundary_iff_coord cy).1 hy
  set γ : ℝ → Fin (n + 1) → ℝ := fun t => v + t • Pi.single 0 1 with hγ
  have γc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have γ0 : γ 0 = v := by simp [hγ]
  have back : (manifoldModel (n + 1)).symm v = c y := (manifoldModel (n + 1)).left_inv _
  have mc : Continuous fun t => (manifoldModel (n + 1)).symm (γ t) :=
    (manifoldModel (n + 1)).continuous_symm.comp γc
  have m0 : (manifoldModel (n + 1)).symm (γ 0) = c y := by rw [γ0, back]
  have lim : Tendsto (fun t => c.symm ((manifoldModel (n + 1)).symm (γ t))) (𝓝[>] 0) (𝓝 y) := by
    have a : ContinuousAt c.symm ((manifoldModel (n + 1)).symm (γ 0)) := by
      rw [m0]
      exact c.continuousAt_symm (c.map_source cy)
    have b := (ContinuousAt.comp (f := fun t => (manifoldModel (n + 1)).symm (γ t)) (x := 0)
      a mc.continuousAt).tendsto
    change Tendsto _ _ (𝓝 (c.symm ((manifoldModel (n + 1)).symm (γ 0)))) at b
    rw [m0, c.left_inv cy] at b
    exact b.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (manifoldModel (n + 1)).symm (γ t) ∈ c.target := by
    refine nhdsWithin_le_nhds (mc.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds ?_))
    rw [m0]
    exact c.map_source cy
  refine mem_closure_of_tendsto lim ?_
  filter_upwards [ev, self_mem_nhdsWithin] with t ht t0
  have t0' : (0 : ℝ) < t := t0
  have val : γ t 0 = t := by
    change v 0 + t * (Pi.single (M := fun _ : Fin (n + 1) => ℝ) 0 1) 0 = t
    rw [v0, Pi.single_eq_same, mul_one, zero_add]
  have inr : γ t ∈ range (manifoldModel (n + 1)) := by
    rw [SmoothCobordism.MorseExistence.range_manifoldModel]
    change 0 ≤ γ t 0
    rw [val]
    exact t0'.le
  intro k
  have k' := (mem_boundary_iff_coord (c.map_target ht)).1 k
  rw [c.right_inv ht] at k'
  have e : ((manifoldModel (n + 1)).symm (γ t)).1 = γ t := (manifoldModel (n + 1)).right_inv inr
  rw [e, val] at k'
  exact t0'.ne' k'

theorem interval_boundary : interval.boundary = {0, 1} := by
  rw [show interval.boundary = (𝓡∂ 1).boundary unitInterval from DiffStructure.boundary_eq _,
    boundary_Icc]
  rfl

theorem swap_extend {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1)))
    (p : X) : (e.transHomeomorph (swapBase n)).extend (slabModel n) p
      = swapVector n (e.extend (slabModel n) p) :=
  (slabModel n).right_inv (swapVector_range (mem_range_self _))

theorem spaceCoord_swap (v : SlabSpace n) : spaceCoord n (swapVector n v) = timeCoord n v := by
  change Function.update v.1 0 (v.2 0) 0 = v.2 0
  rw [Function.update_self]

theorem timeCoord_swap (v : SlabSpace n) : timeCoord n (swapVector n v) = spaceCoord n v := by
  change (EuclideanSpace.single (0 : Fin 1) (v.1 0)) 0 = v.1 0
  simp

theorem exists_corner_chart (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    {y : M} (hy : y ∈ (manifoldModel (n + 1)).boundary M) (s : unitInterval) :
    ∃ e ∈ Θ.atlas, (y, s) ∈ e.source ∧ ∀ p ∈ e.source,
      (spaceCoord n (e.extend (slabModel n) p) = 0 ↔
        p.1 ∈ (manifoldModel (n + 1)).boundary M) ∧
      (timeCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = 0 ∨ p.2 = 1) ∧
      (s ≠ 0 → p.2 ≠ 0) ∧ (s ≠ 1 → p.2 ≠ 1) := by
  set A := (manifoldModel (n + 1)).boundary M with hA
  have Ac : IsClosed A := isClosed_halfSpaceBoundary
  set z : M × unitInterval := (y, s) with hz
  have bdP : ∀ p : M × unitInterval, p ∈ (slabModel n).boundary (M × unitInterval)
      ↔ p.1 ∈ A ∨ p.2 = 0 ∨ p.2 = 1 := by
    intro p
    rw [ModelWithCorners.boundary_prod, boundary_Icc]
    constructor
    · rintro (h | h)
      · exact Or.inr h.2
      · exact Or.inl h.1
    · rintro (h | h)
      · exact Or.inr ⟨h, mem_univ _⟩
      · exact Or.inl ⟨mem_univ _, h⟩
  have bd : ∀ (e : OpenPartialHomeomorph (M × unitInterval)
      (ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1))) (p : M × unitInterval),
      p ∈ e.source → ((p.1 ∈ A ∨ p.2 = 0 ∨ p.2 = 1) ↔
        spaceCoord n (e.extend (slabModel n) p) = 0 ∨
          timeCoord n (e.extend (slabModel n) p) = 0) := by
    intro e p hp
    rw [← bdP, mem_boundary_iff_of_chart hp]
    exact mem_frontier_slab (mem_range_self (e p))
  have corner : ∀ e ∈ Θ.atlas, ∀ p ∈ e.source,
      (spaceCoord n (e.extend (slabModel n) p) = 0 ∧ timeCoord n (e.extend (slabModel n) p) = 0)
        ↔ p.1 ∈ A ∧ (p.2 = 0 ∨ p.2 = 1) := by
    intro e he p hp
    have k := hc e he p hp
    have ft : (𝓡∂ 1) (e p).2 ∈ frontier (range (𝓡∂ 1))
        ↔ timeCoord n (e.extend (slabModel n) p) = 0 := by
      rw [frontier_range_modelWithCornersEuclideanHalfSpace]
      exact eq_comm
    have fs : manifoldModel (n + 1) (e p).1 ∈ frontier (range (manifoldModel (n + 1)))
        ↔ spaceCoord n (e.extend (slabModel n) p) = 0 := mem_frontier_manifold (e p).1
    rw [fs, ft, interval_boundary] at k
    exact k
  set O : Set (M × unitInterval) := {p | (s ≠ 0 → p.2 ≠ 0) ∧ (s ≠ 1 → p.2 ≠ 1)} with hO
  have Oo : IsOpen O := by
    have key : ∀ a : unitInterval, IsOpen {p : M × unitInterval | s ≠ a → p.2 ≠ a} := by
      intro a
      by_cases h : s = a
      · have : {p : M × unitInterval | s ≠ a → p.2 ≠ a} = univ :=
          eq_univ_of_forall fun p k => (k h).elim
        rw [this]
        exact isOpen_univ
      · have : {p : M × unitInterval | s ≠ a → p.2 ≠ a} = Prod.snd ⁻¹' {a}ᶜ := by
          ext p
          exact ⟨fun k => k h, fun k _ => k⟩
        rw [this]
        exact isOpen_compl_singleton.preimage continuous_snd
    exact (key 0).inter (key 1)
  have Oz : z ∈ O := ⟨fun h => h, fun h => h⟩
  have small : ∀ a ∈ Θ.atlas, z ∈ a.source → ∀ Q : Set (SlabSpace n), IsOpen Q →
      a.extend (slabModel n) z ∈ Q → ∃ r > 0,
      ball (a.extend (slabModel n) z) r ∩ range (slabModel n) ⊆
        (a.extend (slabModel n)).target ∩ (a.extend (slabModel n)).symm ⁻¹' O ∩ Q := by
    intro a _ za Q Qo zQ
    refine Metric.mem_nhdsWithin_iff.1 (inter_mem (inter_mem
      (a.extend_target_mem_nhdsWithin za) ?_) (mem_nhdsWithin_of_mem_nhds (Qo.mem_nhds zQ)))
    refine mem_nhdsWithin_of_mem_nhds ((a.continuousAt_extend_symm za).preimage_mem_nhds ?_)
    rw [a.extend_left_inv za]
    exact Oo.mem_nhds Oz
  have shrink : ∀ a ∈ Θ.atlas, ∀ r : ℝ, IsOpen (a.source ∩
      a.extend (slabModel n) ⁻¹' ball (a.extend (slabModel n) z) r ∩ O) := by
    intro a _ r
    refine IsOpen.inter ?_ Oo
    have c : ContinuousOn (a.extend (slabModel n)) a.source := by
      have := a.continuousOn_extend (I := slabModel n)
      rwa [a.extend_source] at this
    exact c.isOpen_inter_preimage a.open_source isOpen_ball
  have finish : ∀ e ∈ Θ.atlas, z ∈ e.source → e.source ⊆ O →
      (∀ p ∈ e.source, (spaceCoord n (e.extend (slabModel n) p) = 0 →
        0 < timeCoord n (e.extend (slabModel n) p) → p.1 ∈ A) ∧
        (timeCoord n (e.extend (slabModel n) p) = 0 →
          0 < spaceCoord n (e.extend (slabModel n) p) → p.1 ∉ A)) →
      ∃ e ∈ Θ.atlas, z ∈ e.source ∧ ∀ p ∈ e.source,
        (spaceCoord n (e.extend (slabModel n) p) = 0 ↔ p.1 ∈ A) ∧
        (timeCoord n (e.extend (slabModel n) p) = 0 ↔ p.2 = 0 ∨ p.2 = 1) ∧
        (s ≠ 0 → p.2 ≠ 0) ∧ (s ≠ 1 → p.2 ≠ 1) := by
    intro e he ze eO P
    refine ⟨e, he, ze, fun p hp => ?_⟩
    have m := mem_range_self (f := slabModel n) (e p)
    rw [range_slabModel] at m
    have sn : 0 ≤ spaceCoord n (e.extend (slabModel n) p) := m.1
    have tn : 0 ≤ timeCoord n (e.extend (slabModel n) p) := m.2
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, eO hp⟩
    · rcases tn.lt_or_eq with t | t
      · exact (P p hp).1 h t
      · exact ((corner e he p hp).1 ⟨h, t.symm⟩).1
    · rcases (bd e p hp).1 (Or.inl h) with k | k
      · exact k
      · rcases sn.lt_or_eq with t | t
        · exact absurd h ((P p hp).2 k t)
        · exact t.symm
    · rcases sn.lt_or_eq with t | t
      · rcases (bd e p hp).2 (Or.inr h) with k | k
        · exact absurd k ((P p hp).2 h t)
        · exact k
      · exact ((corner e he p hp).1 ⟨t.symm, h⟩).2
    · rcases (bd e p hp).1 (Or.inr h) with k | k
      · rcases tn.lt_or_eq with t | t
        · exact ((corner e he p hp).2 ⟨(P p hp).1 k t, h⟩).2
        · exact t.symm
      · exact k
  obtain ⟨a₀, ha₀, za₀⟩ := Θ.cover z
  by_cases hs : s = 0 ∨ s = 1
  swap
  · rw [not_or] at hs
    have one : ∃ a ∈ Θ.atlas, z ∈ a.source ∧ spaceCoord n (a.extend (slabModel n) z) = 0 := by
      rcases (bd a₀ z za₀).1 (Or.inl hy) with h | h
      · exact ⟨a₀, ha₀, za₀, h⟩
      · refine ⟨a₀.transHomeomorph (swapBase n), swap_mem_atlas Θ ha₀, za₀, ?_⟩
        rw [swap_extend, spaceCoord_swap]
        exact h
    obtain ⟨a, ha, za, a0⟩ := one
    have tpos : 0 < timeCoord n (a.extend (slabModel n) z) := by
      have m := mem_range_self (f := slabModel n) (a z)
      rw [range_slabModel] at m
      refine lt_of_le_of_ne m.2 fun k => ?_
      have c := ((corner a ha z za).1 ⟨a0, k.symm⟩).2
      exact c.elim hs.1 hs.2
    obtain ⟨r, r0, sub⟩ := small a ha za {v | 0 < timeCoord n v}
      (isOpen_lt continuous_const (timeCoord n).continuous) tpos
    set W := a.source ∩ a.extend (slabModel n) ⁻¹' ball (a.extend (slabModel n) z) r ∩ O with hW
    have Wo : IsOpen W := shrink a ha r
    have zW : z ∈ W := ⟨⟨za, mem_ball_self r0⟩, Oz⟩
    have src : (a.restr W).source = a.source ∩ W := a.restr_source' _ Wo
    refine finish (a.restr W) (restr_mem_atlas Θ ha Wo) (src ▸ ⟨za, zW⟩)
      (fun p hp => (src ▸ hp : p ∈ a.source ∩ W).2.2) fun p hp => ?_
    rw [src] at hp
    have m : a.extend (slabModel n) p ∈ ball (a.extend (slabModel n) z) r ∩ range (slabModel n) :=
      ⟨hp.2.1.2, mem_range_self _⟩
    have t : 0 < timeCoord n (a.extend (slabModel n) p) := (sub m).2
    change (spaceCoord n (a.extend (slabModel n) p) = 0 →
      0 < timeCoord n (a.extend (slabModel n) p) → p.1 ∈ A) ∧
      (timeCoord n (a.extend (slabModel n) p) = 0 →
        0 < spaceCoord n (a.extend (slabModel n) p) → p.1 ∉ A)
    refine ⟨fun h _ => ?_, fun h => absurd h t.ne'⟩
    rcases (bd a p hp.1).2 (Or.inl h) with k | k | k
    · exact k
    · exact absurd k (hp.2.2.1 hs.1)
    · exact absurd k (hp.2.2.2 hs.2)
  obtain ⟨r, r0, sub⟩ := small a₀ ha₀ za₀ univ isOpen_univ (mem_univ _)
  set v₀ := a₀.extend (slabModel n) z with hv₀
  set W := a₀.source ∩ a₀.extend (slabModel n) ⁻¹' ball v₀ r ∩ O with hW
  have Wo : IsOpen W := shrink a₀ ha₀ r
  have zW : z ∈ W := ⟨⟨za₀, mem_ball_self r0⟩, Oz⟩
  set e := a₀.restr W with he'
  have he : e ∈ Θ.atlas := restr_mem_atlas Θ ha₀ Wo
  have src : e.source = a₀.source ∩ W := a₀.restr_source' _ Wo
  have ze : z ∈ e.source := src ▸ ⟨za₀, zW⟩
  set B : Set (SlabSpace n) := ball v₀ r ∩ range (slabModel n) with hB
  set back := (a₀.extend (slabModel n)).symm with hback
  have pre : ∀ v ∈ B, back v ∈ e.source ∧ e.extend (slabModel n) (back v) = v := by
    intro v hv
    have m := sub hv
    have t : v ∈ (a₀.extend (slabModel n)).target := m.1.1
    have s1 : back v ∈ a₀.source := by
      have := (a₀.extend (slabModel n)).map_target t
      rwa [a₀.extend_source] at this
    have r1 : a₀.extend (slabModel n) (back v) = v := (a₀.extend (slabModel n)).right_inv t
    refine ⟨src ▸ ⟨s1, ⟨s1, ?_⟩, m.1.2⟩, r1⟩
    change a₀.extend (slabModel n) (back v) ∈ ball v₀ r
    rw [r1]
    exact hv.1
  have inB : ∀ p ∈ e.source, e.extend (slabModel n) p ∈ B := by
    intro p hp
    rw [src] at hp
    exact ⟨hp.2.1.2, mem_range_self _⟩
  have facet : ∀ F ⊆ B, IsPreconnected F →
      (∀ v ∈ F, ¬(spaceCoord n v = 0 ∧ timeCoord n v = 0)) →
      (∀ v ∈ F, spaceCoord n v = 0 ∨ timeCoord n v = 0) →
      (∀ v ∈ F, (back v).1 ∈ A) ∨ (∀ v ∈ F, (back v).1 ∉ A) := by
    intro F FB Fc ncorner onface
    have data : ∀ v ∈ F, ((back v).1 ∈ A ∨ (back v).2 = 0 ∨ (back v).2 = 1) ∧
        ¬((back v).1 ∈ A ∧ ((back v).2 = 0 ∨ (back v).2 = 1)) := by
      intro v hv
      have p := pre v (FB hv)
      refine ⟨(bd e _ p.1).2 ?_, fun k => ncorner v hv ?_⟩
      · rw [p.2]
        exact onface v hv
      · have c := (corner e he _ p.1).2 k
        rwa [p.2] at c
    have cont : ContinuousOn back (a₀.extend (slabModel n)).target := a₀.continuousOn_extend_symm
    have o1 : IsOpen {p : M × unitInterval | ¬(p.2 = 0 ∨ p.2 = 1)} :=
      (((isClosed_singleton (x := (0 : unitInterval))).preimage continuous_snd).union
        ((isClosed_singleton (x := (1 : unitInterval))).preimage continuous_snd)).isOpen_compl
    have o2 : IsOpen {p : M × unitInterval | p.1 ∉ A} :=
      (Ac.preimage continuous_fst).isOpen_compl
    obtain ⟨u1, u1o, e1⟩ := continuousOn_iff'.1 cont _ o1
    obtain ⟨u2, u2o, e2⟩ := continuousOn_iff'.1 cont _ o2
    have tg : ∀ v ∈ F, v ∈ (a₀.extend (slabModel n)).target := fun v hv => (sub (FB hv)).1.1
    have m1 : ∀ v ∈ F, (v ∈ u1 ↔ ¬((back v).2 = 0 ∨ (back v).2 = 1)) := by
      intro v hv
      constructor
      · intro k
        have : v ∈ u1 ∩ (a₀.extend (slabModel n)).target := ⟨k, tg v hv⟩
        rw [← e1] at this
        exact this.1
      · intro k
        have : v ∈ back ⁻¹' {p : M × unitInterval | ¬(p.2 = 0 ∨ p.2 = 1)} ∩
          (a₀.extend (slabModel n)).target := ⟨k, tg v hv⟩
        rw [e1] at this
        exact this.1
    have m2 : ∀ v ∈ F, (v ∈ u2 ↔ (back v).1 ∉ A) := by
      intro v hv
      constructor
      · intro k
        have : v ∈ u2 ∩ (a₀.extend (slabModel n)).target := ⟨k, tg v hv⟩
        rw [← e2] at this
        exact this.1
      · intro k
        have : v ∈ back ⁻¹' {p : M × unitInterval | p.1 ∉ A} ∩
          (a₀.extend (slabModel n)).target := ⟨k, tg v hv⟩
        rw [e2] at this
        exact this.1
    by_contra k
    rw [not_or] at k
    obtain ⟨v, hv, nv⟩ : ∃ v ∈ F, (back v).1 ∉ A := by
      by_contra c
      exact k.1 fun v hv => by_contra fun h => c ⟨v, hv, h⟩
    obtain ⟨w, hw, nw⟩ : ∃ w ∈ F, (back w).1 ∈ A := by
      by_contra c
      exact k.2 fun v hv h => c ⟨v, hv, h⟩
    have cov : F ⊆ u1 ∪ u2 := by
      intro x hx
      by_cases h : (back x).1 ∈ A
      · exact Or.inl ((m1 x hx).2 fun j => (data x hx).2 ⟨h, j⟩)
      · exact Or.inr ((m2 x hx).2 h)
    obtain ⟨x, hx, x1, x2⟩ := Fc u1 u2 u1o u2o cov
      ⟨w, hw, (m1 w hw).2 fun j => (data w hw).2 ⟨nw, j⟩⟩ ⟨v, hv, (m2 v hv).2 nv⟩
    rcases (data x hx).1 with j | j
    · exact (m2 x hx).1 x2 j
    · exact (m1 x hx).1 x1 j
  set Fs : Set (SlabSpace n) := B ∩ {v | spaceCoord n v = 0} ∩ {v | 0 < timeCoord n v} with hFs
  set Ft : Set (SlabSpace n) := B ∩ {v | timeCoord n v = 0} ∩ {v | 0 < spaceCoord n v} with hFt
  have Bc : Convex ℝ B := (convex_ball _ _).inter convex_range_slabModel
  have Fsc : IsPreconnected Fs :=
    ((Bc.inter (convex_hyperplane (spaceCoord n).toLinearMap.isLinear 0)).inter
      (convex_halfSpace_gt (timeCoord n).toLinearMap.isLinear 0)).isPreconnected
  have Ftc : IsPreconnected Ft :=
    ((Bc.inter (convex_hyperplane (timeCoord n).toLinearMap.isLinear 0)).inter
      (convex_halfSpace_gt (spaceCoord n).toLinearMap.isLinear 0)).isPreconnected
  have Ts := facet Fs (fun v hv => hv.1.1) Fsc
    (fun v hv k => (ne_of_gt (show 0 < timeCoord n v from hv.2)) k.2) fun v hv => Or.inl hv.1.2
  have Tt := facet Ft (fun v hv => hv.1.1) Ftc
    (fun v hv k => (ne_of_gt (show 0 < spaceCoord n v from hv.2)) k.1) fun v hv => Or.inr hv.1.2
  have split : ∀ p ∈ e.source, (p.1 ∈ A ∨ p.2 = 0 ∨ p.2 = 1) →
      ¬(p.1 ∈ A ∧ (p.2 = 0 ∨ p.2 = 1)) →
      (e.extend (slabModel n) p ∈ Fs ∨ e.extend (slabModel n) p ∈ Ft) ∧
      back (e.extend (slabModel n) p) = p := by
    intro p hp h1 h2
    have m := mem_range_self (f := slabModel n) (e p)
    rw [range_slabModel] at m
    have sn : 0 ≤ spaceCoord n (e.extend (slabModel n) p) := m.1
    have tn : 0 ≤ timeCoord n (e.extend (slabModel n) p) := m.2
    have nc : ¬(spaceCoord n (e.extend (slabModel n) p) = 0 ∧
        timeCoord n (e.extend (slabModel n) p) = 0) := fun k => h2 ((corner e he p hp).1 k)
    have l : back (e.extend (slabModel n) p) = p := by
      rw [src] at hp
      exact a₀.extend_left_inv hp.1
    refine ⟨?_, l⟩
    rcases (bd e p hp).1 h1 with k | k
    · exact Or.inl ⟨⟨inB p hp, k⟩, lt_of_le_of_ne tn fun j => nc ⟨k, j.symm⟩⟩
    · exact Or.inr ⟨⟨inB p hp, k⟩, lt_of_le_of_ne sn fun j => nc ⟨j.symm, k⟩⟩
  have inner : ∃ t : unitInterval, (y, t) ∈ e.source ∧ ¬(t = 0 ∨ t = 1) := by
    have o : IsOpen {t : unitInterval | (y, t) ∈ e.source} :=
      e.open_source.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨ρ, ρ0, ρs⟩ := Metric.isOpen_iff.1 o s ze
    set d := min ρ 1 / 2 with hd
    have d0 : 0 < d := half_pos (lt_min ρ0 one_pos)
    have d1 : d ≤ 1 / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have dρ : d < ρ := (half_lt_self (lt_min ρ0 one_pos)).trans_le (min_le_left _ _)
    have key : ∀ t : unitInterval, |(t : ℝ) - s| = d → 0 < (t : ℝ) → (t : ℝ) < 1 →
        ∃ t : unitInterval, (y, t) ∈ e.source ∧ ¬(t = 0 ∨ t = 1) := by
      intro t h1 h2 h3
      refine ⟨t, ρs ?_, fun k => ?_⟩
      · rw [mem_ball, Subtype.dist_eq, Real.dist_eq, h1]
        exact dρ
      · rcases k with k | k
        · rw [k] at h2
          exact lt_irrefl _ h2
        · rw [k] at h3
          exact lt_irrefl _ h3
    rcases hs with hs | hs
    · refine key ⟨d, d0.le, by linarith⟩ ?_ d0 (by change d < 1; linarith)
      rw [hs]
      change |d - 0| = d
      rw [sub_zero, abs_of_pos d0]
    · refine key ⟨1 - d, by linarith, by linarith⟩ ?_ (by change 0 < 1 - d; linarith)
        (by change 1 - d < 1; linarith)
      rw [hs]
      change |1 - d - 1| = d
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos d0]
  have outer : ∃ x : M, (x, s) ∈ e.source ∧ x ∉ A := by
    have o : IsOpen {x : M | (x, s) ∈ e.source} :=
      e.open_source.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨x, hx, nx⟩ := mem_closure_iff.1 (mem_closure_compl_boundary (n := n) y) _ o ze
    exact ⟨x, hx, nx⟩
  have PQ : (∀ p ∈ e.source, (spaceCoord n (e.extend (slabModel n) p) = 0 →
        0 < timeCoord n (e.extend (slabModel n) p) → p.1 ∈ A) ∧
        (timeCoord n (e.extend (slabModel n) p) = 0 →
          0 < spaceCoord n (e.extend (slabModel n) p) → p.1 ∉ A)) ∨
      (∀ p ∈ e.source, (spaceCoord n (e.extend (slabModel n) p) = 0 →
        0 < timeCoord n (e.extend (slabModel n) p) → p.1 ∉ A) ∧
        (timeCoord n (e.extend (slabModel n) p) = 0 →
          0 < spaceCoord n (e.extend (slabModel n) p) → p.1 ∈ A)) := by
    have at_ : ∀ p ∈ e.source, back (e.extend (slabModel n) p) = p := by
      intro p hp
      rw [src] at hp
      exact a₀.extend_left_inv hp.1
    have memS : ∀ p ∈ e.source, spaceCoord n (e.extend (slabModel n) p) = 0 →
        0 < timeCoord n (e.extend (slabModel n) p) → e.extend (slabModel n) p ∈ Fs :=
      fun p hp h1 h2 => ⟨⟨inB p hp, h1⟩, h2⟩
    have memT : ∀ p ∈ e.source, timeCoord n (e.extend (slabModel n) p) = 0 →
        0 < spaceCoord n (e.extend (slabModel n) p) → e.extend (slabModel n) p ∈ Ft :=
      fun p hp h1 h2 => ⟨⟨inB p hp, h1⟩, h2⟩
    obtain ⟨t, ht, nt⟩ := inner
    obtain ⟨x, hx, nx⟩ := outer
    have sb : s = 0 ∨ s = 1 := hs
    have I1 := split (y, t) ht (Or.inl hy) fun k => nt k.2
    have O1 := split (x, s) hx (Or.inr sb) fun k => nx k.1
    have Ss : (∀ v ∈ Fs, (back v).1 ∈ A) → ∀ v ∈ Ft, (back v).1 ∉ A := by
      intro hFsA
      rcases Tt with h | h
      swap
      · exact h
      rcases O1.1 with m | m
      · have := hFsA _ m
        rw [O1.2] at this
        exact absurd this nx
      · have := h _ m
        rw [O1.2] at this
        exact absurd this nx
    have Sn : (∀ v ∈ Fs, (back v).1 ∉ A) → ∀ v ∈ Ft, (back v).1 ∈ A := by
      intro hFsA
      rcases Tt with h | h
      · exact h
      rcases I1.1 with m | m
      · have := hFsA _ m
        rw [I1.2] at this
        exact absurd hy this
      · have := h _ m
        rw [I1.2] at this
        exact absurd hy this
    rcases Ts with h | h
    · refine Or.inl fun p hp => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · have := h _ (memS p hp h1 h2)
        rwa [at_ p hp] at this
      · have := Ss h _ (memT p hp h1 h2)
        rwa [at_ p hp] at this
    · refine Or.inr fun p hp => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
      · have := h _ (memS p hp h1 h2)
        rwa [at_ p hp] at this
      · have := Sn h _ (memT p hp h1 h2)
        rwa [at_ p hp] at this
  have eO : e.source ⊆ O := fun p hp => (src ▸ hp : p ∈ a₀.source ∩ W).2.2
  rcases PQ with P | Q
  · exact finish e he ze eO P
  · refine finish (e.transHomeomorph (swapBase n)) (swap_mem_atlas Θ he) ze eO fun p hp => ?_
    rw [swap_extend, spaceCoord_swap, timeCoord_swap]
    exact ⟨fun h1 h2 => (Q p hp).2 h1 h2, fun h1 h2 => (Q p hp).1 h1 h2⟩

end Chart

end Novikov.Concordance
