module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Path
public import Novikov.SmoothCobordism.Fundamental.Point

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_birth_point [Nonempty c.total] (ξ : f.GradientLikeField)
    (h₀ : ξ.criticalOfIndex 0 = ∅) (htop : ξ.criticalOfIndex (k + 2) = ∅) (hk : 2 ≤ k)
    {a b lo hi : ℝ} (ha : 0 < a) (hal : a < lo) (hlb : lo ≤ b) (hbh : b ≤ hi) (hhi : hi < 1)
    (hcrit : ∀ r ∈ f.criticalPoints, f r ∈ Icc lo hi) {h : EuclideanSpace ℝ (Fin 2) → c.total}
    (hsm : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ᶠ z in 𝓝 x,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cobordismModel (k + 1)) ∞ h z)
    (hhit : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, h x ∈ hitSet ξ b) :
    ∃ (x₀ : c.total) (Z : Set c.total), f x₀ = a ∧
      (cobordismModel (k + 1)).IsInteriorPoint x₀ ∧ IsClosed Z ∧ x₀ ∉ Z ∧
      (∀ y, f y = a → ∀ r ∈ f.criticalPoints,
        y ∈ ξ.leftHandSet r ∨ y ∈ ξ.rightHandSet r → y ∈ Z) ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t, flow ξ t (h x) ∈ Z := by
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans (hal.trans_le hlb), hbh.trans_lt hhi⟩
  have hidx : ∀ r (hr : r ∈ f.criticalPoints), 1 ≤ ξ.index r hr ∧ ξ.index r hr ≤ k + 1 := by
    intro r hr
    have hp : r ∈ ξ.criticalOfIndex (ξ.index r hr) := ⟨hr, rfl⟩
    have h2 := ξ.index_le r hr
    refine ⟨Nat.one_le_iff_ne_zero.2 fun e => ?_,
      Nat.lt_succ_iff.1 (lt_of_le_of_ne h2 fun e => ?_)⟩
    · rw [e, h₀] at hp
      exact hp
    · rw [e, htop] at hp
      exact hp
  obtain ⟨n₁, d₁, F₁, W₁, hd₁, hW₁, hF₁, hc₁⟩ := exists_hand_cover ξ 1 (k + 1)
    (fun r hr _ => (hidx r hr).2)
    (fun r hr e => absurd e (not_lt.2 (mem_Ioo_of_mem_criticalPoints hr).2.le))
  obtain ⟨n₂, d₂, F₂, W₂, hd₂, hW₂, hF₂, hc₂⟩ := exists_hand_cover ξ 0 (k + 1)
    (fun r hr e => absurd e (not_lt.2 (mem_Ioo_of_mem_criticalPoints hr).1.le))
    (fun r hr _ => by have := (hidx r hr).1; omega)
  set U : Set (EuclideanSpace ℝ (Fin 2)) := interior {z |
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cobordismModel (k + 1)) ∞ h z} with hU
  have hKU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ U := fun x hx =>
    mem_interior_iff_mem_nhds.2 (hsm x hx)
  have hhU : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cobordismModel (k + 1)) ∞ h U :=
    fun x hx => (show ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (cobordismModel (k + 1)) ∞ h x
      from interior_subset (s := {z | ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (cobordismModel (k + 1)) ∞ h z}) hx).contMDiffWithinAt
  set π : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun w => !₂[w 1, w 2] with hπ
  have hπs : ContDiff ℝ ∞ π := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · exact contDiff_piLp_apply 2
    · exact contDiff_piLp_apply 2
  set F₃ : EuclideanSpace ℝ (Fin 3) → c.total := fun w => flow ξ (w 0) (h (π w)) with hF₃
  have hF₃s : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (cobordismModel (k + 1)) ∞ F₃
      (π ⁻¹' U) := by
    have h0 : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 3) => w 0 := contDiff_piLp_apply 2
    exact (contMDiff_flow ξ).comp_contMDiffOn (h0.contMDiff.contMDiffOn.prodMk
      (hhU.comp hπs.contMDiff.contMDiffOn Subset.rfl))
  set d : Fin n₁ ⊕ Fin n₂ ⊕ Unit → ℕ := Sum.elim d₁ (Sum.elim d₂ fun _ => 3) with hd
  have hdle : ∀ i, d i ≤ k + 1 := by
    rintro (i | i | i)
    exacts [hd₁ i, hd₂ i, Nat.succ_le_succ hk]
  obtain ⟨y, hyI, hint, havoid⟩ := f.exists_point_avoiding d hdle
    (fun i => match i with
      | .inl i => F₁ i
      | .inr (.inl i) => F₂ i
      | .inr (.inr _) => F₃)
    (fun i => match i with
      | .inl i => W₁ i
      | .inr (.inl i) => W₂ i
      | .inr (.inr _) => π ⁻¹' U)
    (fun i => by
      rcases i with i | i | i
      exacts [hW₁ i, hW₂ i, isOpen_interior.preimage hπs.continuous])
    (fun i => by
      rcases i with i | i | i
      exacts [hF₁ i, hF₂ i, hF₃s])
  have hsat : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ t, y ≠ flow ξ t (h x) := by
    intro x hx t e
    have eπ : π !₂[t, x 0, x 1] = x := by
      ext i
      fin_cases i <;> simp [hπ]
    refine havoid (.inr (.inr ())) ⟨!₂[t, x 0, x 1], ?_, ?_⟩
    · change π !₂[t, x 0, x 1] ∈ U
      rw [eπ]
      exact hKU hx
    · change flow ξ (!₂[t, x 0, x 1] 0) (h (π !₂[t, x 0, x 1])) = y
      rw [eπ, e]
      rfl
  have hnc : y ∉ f.criticalPoints := by
    intro hc
    obtain ⟨i, hi⟩ := hc₁ y hint (Or.inl hc)
    exact havoid (.inl i) hi
  have hl : ∀ r ∈ f.criticalPoints, ¬Tendsto (fun t => flow ξ t y) atTop (𝓝 r) := by
    intro r hr ht
    obtain ⟨i, hi⟩ := hc₁ y hint
      (Or.inr (Or.inl ⟨r, hr, (mem_Ioo_of_mem_criticalPoints hr).2, ht⟩))
    exact havoid (.inl i) hi
  have hr' : ∀ r ∈ f.criticalPoints, ¬Tendsto (fun t => flow ξ t y) atBot (𝓝 r) := by
    intro r hr ht
    obtain ⟨i, hi⟩ := hc₂ y hint
      (Or.inr (Or.inr ⟨r, hr, (mem_Ioo_of_mem_criticalPoints hr).1, ht⟩))
    exact havoid (.inr (.inl i)) hi
  have hcont : Continuous fun t => f (flow ξ t y) :=
    f.contMDiff.continuous.comp (continuous_flow_time ξ y)
  have htop' : Tendsto (fun t => f (flow ξ t y)) atTop (𝓝 1) := by
    rcases tendsto_criticalPoint_or_tendsto_one ξ hyI with ⟨p, hp, ht⟩ | ht
    · exact (hl p hp ht).elim
    · exact ht
  have hbot : Tendsto (fun t => f (flow ξ t y)) atBot (𝓝 0) := by
    rcases tendsto_criticalPoint_or_tendsto_zero ξ hyI with ⟨p, hp, ht⟩ | ht
    · exact (hr' p hp ht).elim
    · exact ht
  have ha1 : a < 1 := hal.trans (hlb.trans_lt (hbh.trans_lt hhi))
  obtain ⟨t₁, ht₁⟩ := (htop'.eventually (lt_mem_nhds ha1)).exists
  obtain ⟨t₀, ht₀⟩ := (hbot.eventually (gt_mem_nhds ha)).exists
  obtain ⟨s, hs⟩ : a ∈ range fun t => f (flow ξ t y) :=
    intermediate_value_univ t₀ t₁ hcont ⟨ht₀.le, ht₁.le⟩
  set x₀ := flow ξ s y with hx₀
  have hx₀a : f x₀ = a := hs
  have hxint : (cobordismModel (k + 1)).IsInteriorPoint x₀ := by
    refine mem_interior_of_mem_levelSet f ⟨ha, ha1⟩ ⟨hx₀a, fun hside => ?_⟩
    have h' : y ∈ range c.side := (flow_mem_side_iff ξ s y).1 hside
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint ?_
    change y ∈ (cobordismModel (k + 1)).boundary c.total
    rw [c.boundary_total]
    exact Or.inl (Or.inr h')
  have hfK : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      hitPoint ξ b (h x) := by
    refine (contMDiffOn_hitPoint ξ b).continuousOn.comp_continuous ?_ fun x => hhit x x.2
    exact continuous_iff_continuousAt.2 fun x =>
      (hsm x x.2).self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set D : Set c.total := range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
    hitPoint ξ b (h x) with hD
  have hDc : IsCompact D := isCompact_range hfK
  set S : Set c.total := {z | ∃ t, ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
    z = flow ξ t (h x)} with hS
  set Zu : Set c.total := ⋂ t : ℝ, {z | f (flow ξ t z) ≤ hi} with hZu
  have hZuc : IsClosed Zu := isClosed_iInter fun t => isClosed_le
    (f.contMDiff.continuous.comp (continuous_flow_point ξ t)) continuous_const
  have hx₀S : x₀ ∉ closure S := by
    intro hcl
    have hxtop : Tendsto (fun t => f (flow ξ t x₀)) atTop (𝓝 1) := by
      have h1 := htop'.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
      refine h1.congr fun t => ?_
      change f (flow ξ (t + s) y) = f (flow ξ t x₀)
      rw [hx₀, flow_flow]
    obtain ⟨T, hT⟩ := (hxtop.eventually (lt_mem_nhds hhi)).exists
    set O : Set c.total := {z | f z < lo} ∩ {z | hi < f (flow ξ T z)} with hO
    have hOo : IsOpen O := (isOpen_lt f.contMDiff.continuous continuous_const).inter
      (isOpen_lt continuous_const (f.contMDiff.continuous.comp (continuous_flow_point ξ T)))
    have hxO : x₀ ∈ O := ⟨by change f x₀ < lo; rwa [hx₀a], hT⟩
    set C : Set c.total := (fun z : ℝ × c.total => flow ξ z.1 z.2) '' (Icc (-T) 0 ×ˢ D) with hC
    have hCc : IsCompact C := (isCompact_Icc.prod hDc).image (continuous_flow ξ)
    have hsub : O ∩ S ⊆ C := by
      rintro z ⟨⟨hz₁, hz₂⟩, t, x, hx, rfl⟩
      have hhx := hhit x hx
      set τ := hitTime ξ b (h x) with hτ
      set d := hitPoint ξ b (h x) with hd'
      have hdv : f d = b := value_hitPoint hhx
      have hzd : flow ξ t (h x) = flow ξ (t - τ) d := by
        rw [hd', hitPoint, ← hτ, flow_flow, sub_add_cancel]
      have hback : flow ξ (τ - t) (flow ξ t (h x)) = d := by
        rw [hzd, flow_flow, show τ - t + (t - τ) = 0 by ring, flow_zero]
      have hm := monotone_value_flow ξ (flow ξ t (h x))
      have h1 : 0 < τ - t := by
        by_contra hcon
        have h2 := hm (not_lt.1 hcon)
        simp only [hback, flow_zero, hdv] at h2
        exact absurd (h2.trans_lt hz₁) (not_lt.2 hlb)
      have h3 : τ - t < T := by
        by_contra hcon
        have h2 := hm (not_lt.1 hcon)
        simp only [hback, hdv] at h2
        exact absurd (lt_of_lt_of_le hz₂ h2) (not_lt.2 hbh)
      refine ⟨(t - τ, d), ⟨⟨by linarith, by linarith⟩, ⟨⟨x, hx⟩, rfl⟩⟩, hzd.symm⟩
    have h1 : x₀ ∈ closure (O ∩ S) := hOo.inter_closure ⟨hxO, hcl⟩
    have h2 := closure_minimal hsub hCc.isClosed h1
    obtain ⟨⟨t, d⟩, ⟨-, x, hx⟩, e⟩ := h2
    have e' : x₀ = flow ξ (t + hitTime ξ b (h x)) (h x) := by
      change hitPoint ξ b (h x) = d at hx
      rw [← e, ← flow_flow]
      change flow ξ t d = flow ξ t (hitPoint ξ b (h x))
      rw [hx]
    refine hsat x x.2 (-s + (t + hitTime ξ b (h x))) ?_
    rw [← flow_flow, ← e', hx₀, flow_neg_flow]
  refine ⟨x₀, closure S ∪ Zu, hx₀a, hxint, isClosed_closure.union hZuc, ?_,
    fun z hz r hr hm => ?_, fun x hx t => Or.inl (subset_closure ⟨t, x, hx, rfl⟩)⟩
  · rintro (hc | hc)
    · exact hx₀S hc
    · rw [hZu, mem_iInter] at hc
      have h1 := hc (t₁ - s)
      change f (flow ξ (t₁ - s) x₀) ≤ hi at h1
      rw [hx₀, flow_flow, sub_add_cancel] at h1
      have h2 : a < f (flow ξ t₁ y) := ht₁
      have h3 : Tendsto (fun t => f (flow ξ t x₀)) atTop (𝓝 1) := by
        have h4 := htop'.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
        refine h4.congr fun t => ?_
        change f (flow ξ (t + s) y) = f (flow ξ t x₀)
        rw [hx₀, flow_flow]
      obtain ⟨T, hT⟩ := (h3.eventually (lt_mem_nhds hhi)).exists
      exact absurd (hc T) (not_le.2 hT)
  · have hzI : f z ∈ Ioo (0 : ℝ) 1 := hz ▸ ⟨ha, ha1⟩
    rcases hm with hm | hm
    · refine Or.inr (mem_iInter.2 fun t => ?_)
      exact (value_le_of_tendsto_atTop ((mem_leftHandSet_iff ξ hzI hr).1 hm) t).trans
        (hcrit r hr).2
    · have h1 := le_value_of_tendsto_atBot ((mem_rightHandSet_iff ξ hzI hr).1 hm) 0
      rw [flow_zero, hz] at h1
      exact absurd (lt_of_lt_of_le hal ((hcrit r hr).1.trans h1)) (lt_irrefl a)

end Novikov.SmoothCobordism.Slide
