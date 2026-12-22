module

public import Novikov.SmoothCobordism.Level.Manifold
public import Novikov.SmoothCobordism.Rearrange.Values
public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.Slide.Separation
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Slide Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem exists_marking_transport_represents (m : Marking ξ q s α β x) [Nonempty m.level.manifold]
    {g : c.MorseFunction} {η : g.GradientLikeField} (hηξ : η.toFun = ξ.toFun)
    (hηidx : ∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ r ∈ f.criticalPoints, f r < m.value ∧ g r < v ∨ m.value < f r ∧ v < g r) :
    ∃ m' : Marking η q s α β x, m'.value = v ∧ m'.low = m.low ∧ m'.high = m.high ∧
      (∀ i b, m'.entry i b = m.entry i b) ∧
      (∀ [ConnectedSpace c.total], Marking.Preserves m m' ∧ Marking.Preserves m' m) ∧
      ∃ Φ : m.level.manifold → m'.level.manifold,
        Injective Φ ∧ (∀ i, m'.sphere i = Φ ∘ m.sphere i) ∧ ∀ j, m'.belt j = Φ ∘ m.belt j := by
  have hgc : g.criticalPoints = f.criticalPoints := criticalPoints_eq_of_toFun_eq hηξ
  have hlowm : ∀ j, m.low j ∈ ξ.criticalOfIndex (q + 2) := fun j =>
    m.range_low ▸ mem_range_self j
  have hhighm : ∀ i, m.high i ∈ ξ.criticalOfIndex (q + 3) := fun i =>
    m.range_high ▸ mem_range_self i
  have hlowc : ∀ j, m.low j ∈ g.criticalPoints := fun j => hgc ▸ (hlowm j).1
  have hhighc : ∀ i, m.high i ∈ g.criticalPoints := fun i => hgc ▸ (hhighm i).1
  have hglow : ∀ j, g (m.low j) < v := fun j => by
    rcases hsep _ (hlowm j).1 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (not_lt.mpr (m.apply_low_lt j).le)
  have hghigh : ∀ i, v < g (m.high i) := fun i => by
    rcases hsep _ (hhighm i).1 with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (not_lt.mpr (m.lt_apply_high i).le)
    · exact h
  have hleft : ∀ r, η.leftHandSet r = ξ.leftHandSet r := leftHandSet_congr hηξ
  have hright : ∀ r, η.rightHandSet r = ξ.rightHandSet r := rightHandSet_congr hηξ
  have hreg : ∀ r ∈ g.criticalPoints, g r ≠ v := by
    intro r hr h
    rcases hsep r (hgc ▸ hr) with ⟨_, h'⟩ | ⟨_, h'⟩
    · exact h'.ne h
    · exact h'.ne' h
  have hfreg : ∀ r ∈ f.criticalPoints, f r ≠ m.value := by
    intro r hr h
    rcases hsep r hr with ⟨h', _⟩ | ⟨h', _⟩
    · exact h'.ne h
    · exact h'.ne' h
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hfval : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hk : 1 ≤ k := by
    have := m.dim_eq
    omega
  obtain ⟨L⟩ := g.exists_level hk hv.1 hv.2 hreg
  have hgval : ∀ z, g (L.incl z) = v := fun z => by
    have h : L.incl z ∈ g.toFun ⁻¹' {v} := L.range_eq ▸ mem_range_self z
    exact h
  have hhit : ∀ y, m.level.incl y ∈ hitSet η v := by
    intro y
    have h01 : g (m.level.incl y) ∈ Ioo (0 : ℝ) 1 :=
      (apply_mem_Ioo_iff f g _).mp ((hfval y).symm ▸ hvI)
    have hc : m.level.incl y ∉ g.criticalPoints := fun h => hfreg _ (hgc ▸ h) (hfval y)
    refine mem_hitSet_of_regular hv hreg h01 hc (fun r hr hrv h => ?_) fun r hr hrv h => ?_
    · rw [hleft] at h
      rcases hsep r (hgc ▸ hr) with ⟨h', _⟩ | ⟨_, h'⟩
      · exact absurd (apply_le_of_mem_leftHandSet' ξ h)
          (not_le.mpr ((hfval y).symm ▸ h'))
      · exact absurd hrv (not_lt.mpr h'.le)
    · rw [hright] at h
      rcases hsep r (hgc ▸ hr) with ⟨_, h'⟩ | ⟨h', _⟩
      · exact absurd hrv (not_lt.mpr h'.le)
      · exact absurd (le_apply_of_mem_rightHandSet' ξ h)
          (not_le.mpr ((hfval y).symm ▸ h'))
  have hback : ∀ z, L.incl z ∈ hitSet ξ m.value := by
    intro z
    have h01 : f (L.incl z) ∈ Ioo (0 : ℝ) 1 :=
      (apply_mem_Ioo_iff g f _).mp ((hgval z).symm ▸ hv)
    have hc : L.incl z ∉ f.criticalPoints := fun h => hreg _ (hgc.symm ▸ h) (hgval z)
    refine mem_hitSet_of_regular hvI hfreg h01 hc (fun r hr hrv h => ?_) fun r hr hrv h => ?_
    · rcases hsep r hr with ⟨_, h'⟩ | ⟨h', _⟩
      · rw [← hleft] at h
        exact absurd (apply_le_of_mem_leftHandSet' η h)
          (not_le.mpr ((hgval z).symm ▸ h'))
      · exact absurd hrv (not_lt.mpr h'.le)
    · rcases hsep r hr with ⟨h', _⟩ | ⟨_, h'⟩
      · exact absurd hrv (not_lt.mpr h'.le)
      · rw [← hright] at h
        exact absurd (le_apply_of_mem_rightHandSet' η h)
          (not_le.mpr ((hgval z).symm ▸ h'))
  have : Nonempty L.manifold := by
    have h := value_hitPoint (hhit (Classical.arbitrary m.level.manifold))
    have h' : hitPoint η v (m.level.incl (Classical.arbitrary m.level.manifold)) ∈
        g.toFun ⁻¹' {v} := h
    rw [← L.range_eq] at h'
    exact ⟨h'.choose⟩
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := exists_level_partialDiffeomorph hηξ m.level L
  have hsrc : ∀ y, y ∈ Φ.source := fun y => by
    rw [hΦs]
    exact hhit y
  have htgt : ∀ z, z ∈ Φ.target := fun z => by
    rw [hΦt]
    exact hback z
  have hloc : ∀ y ∈ Φ.source,
      IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ y :=
    fun y hy => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ hy
  have hmem : ∀ y, ∀ r ∈ g.criticalPoints,
      (L.incl (Φ y) ∈ ξ.leftHandSet r ↔ m.level.incl y ∈ ξ.leftHandSet r) ∧
      (L.incl (Φ y) ∈ ξ.rightHandSet r ↔ m.level.incl y ∈ ξ.rightHandSet r) := by
    intro y r hr
    rw [← hleft, ← hright, hΦ y (hsrc y)]
    exact ⟨flow_mem_leftHandSet_iff (hhit y).1 hr _, flow_mem_rightHandSet_iff (hhit y).1 hr _⟩
  have hrange : ∀ (T : Set c.total) (S : Set m.level.manifold), S = m.level.incl ⁻¹' T →
      (∀ y, L.incl (Φ y) ∈ T ↔ m.level.incl y ∈ T) → Φ '' S = L.incl ⁻¹' T := by
    intro T S hS h
    subst hS
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).mpr hy
    · intro hz
      have e : Φ (Φ.invFun z) = z := Φ.right_inv' (htgt z)
      refine ⟨Φ.invFun z, (h _).mp ?_, e⟩
      rwa [e]
  have hsph : ∀ i, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (manifoldModel (k + 1)) ∞ (Φ ∘ m.sphere i) := fun i =>
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_sphere i)
      (fun _ => hsrc _) hloc Φ.toPartialEquiv.injOn
  have hbelt : ∀ j, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) ∞ (Φ ∘ m.belt j) := fun j =>
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_belt j)
      (fun _ => hsrc _) hloc Φ.toPartialEquiv.injOn
  have hnormal : ∀ j, ∃ o : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) (Φ ∘ m.belt j), ∀ y, o.sign y =
      (m.normal j).sign y * unitSign (mapDet (k := k) Φ (m.belt j y)) :=
    fun j => exists_normalOrientation_comp
      (m.isSmoothEmbedding_belt j).isEmbedding.continuous Φ.open_source (fun _ => hsrc _) hloc
      (fun y => m.belt_interior j (mem_range_self y)) (m.normal j)
  choose normal hnormal using hnormal
  let i₀ : C(m.level.manifold, c.total) := ⟨m.level.incl, m.continuous_incl⟩
  let i₁ : C(m.level.manifold, c.total) := ⟨fun y => L.incl (Φ y),
    L.isSmoothEmbedding.isEmbedding.continuous.comp
      (continuousOn_univ.mp (Φ.contMDiffOn_toFun.continuousOn.mono fun y _ => hsrc y))⟩
  have hmemd : ∀ y, m.level.incl y ∈ levelDomain η v := fun y => ⟨(hhit y).1, (hhit y).2.2⟩
  have htime : ∀ y, levelTime η v (m.level.incl y) = hitTime η v (m.level.incl y) := fun y =>
    levelTime_eq hreg (hhit y).1 (value_hitPoint (hhit y))
  have hT : Continuous fun y => levelTime η v (m.level.incl y) :=
    (continuousOn_levelTime hreg).comp_continuous m.continuous_incl hmemd
  have hend : ∀ y, Rearrange.flow η (levelTime η v (m.level.incl y)) (m.level.incl y) =
      L.incl (Φ y) := fun y => by
    rw [htime, hΦ y (hsrc y)]
    rfl
  let H : ContinuousMap.Homotopy i₀ i₁ :=
    { toFun := fun p => Rearrange.flow η (p.1 * levelTime η v (m.level.incl p.2))
        (m.level.incl p.2)
      continuous_toFun := (Rearrange.continuous_flow η).comp
        (((continuous_subtype_val.comp continuous_fst).mul (hT.comp continuous_snd)).prodMk
          (m.continuous_incl.comp continuous_snd))
      map_zero_left := fun y => by
        change Rearrange.flow η (((0 : unitInterval) : ℝ) * _) _ = m.level.incl y
        rw [Set.Icc.coe_zero, zero_mul, Rearrange.flow_zero]
      map_one_left := fun y => by
        change Rearrange.flow η (((1 : unitInterval) : ℝ) * _) _ = L.incl (Φ y)
        rw [Set.Icc.coe_one, one_mul, hend] }
  let σ : ∀ i : Fin α, C(HandleSphere (q + 3), m.level.manifold) := fun i =>
    ⟨m.sphere i, (m.isSmoothEmbedding_sphere i).isEmbedding.continuous⟩
  let τ : ∀ j : Fin β, C(HandleSphere (s + 4), m.level.manifold) := fun j =>
    ⟨m.belt j, (m.isSmoothEmbedding_belt j).isEmbedding.continuous⟩
  let m' : Marking η q s α β x :=
    { dim_eq := m.dim_eq
      value := v
      value_pos := hv.1
      value_lt_one := hv.2
      level := L
      low := m.low
      low_injective := m.low_injective
      range_low := m.range_low.trans (hηidx _).symm
      high := m.high
      high_injective := m.high_injective
      range_high := m.range_high.trans (hηidx _).symm
      apply_low_lt := hglow
      lt_apply_high := hghigh
      model := m.model
      sphere := fun i => Φ ∘ m.sphere i
      isSmoothEmbedding_sphere := hsph
      range_sphere := fun i => by
        rw [range_comp, hleft]
        exact hrange _ _ (m.range_sphere i) fun y => (hmem y _ (hhighc i)).1
      sphere_interior := fun i => by
        rintro _ ⟨y, rfl⟩
        exact ((hloc _ (hsrc _)).isInteriorPoint_iff (by simp)).mp
          (m.sphere_interior i (mem_range_self y))
      belt := fun j => Φ ∘ m.belt j
      isSmoothEmbedding_belt := hbelt
      range_belt := fun j => by
        rw [range_comp, hright]
        exact hrange _ _ (m.range_belt j) fun y => (hmem y _ (hlowc j)).2
      belt_interior := fun j => by
        rintro _ ⟨y, rfl⟩
        exact ((hloc _ (hsrc _)).isInteriorPoint_iff (by simp)).mp
          (m.belt_interior j (mem_range_self y))
      isTransverse := fun i j =>
        isTransverse_comp (m.isSmoothEmbedding_sphere i).isImmersion.contMDiff
          (m.isSmoothEmbedding_belt j).isImmersion.contMDiff (fun _ => hsrc _)
          (fun _ => hsrc _) hloc Φ.toPartialEquiv.injOn (m.isTransverse i j)
      orient := m.orient
      normal := normal
      spherePoint := m.spherePoint
      beltPoint := m.beltPoint
      arc := fun i => (m.arc i).trans (H.evalAt (σ i m.spherePoint))
      arc' := fun j => (H.evalAt (τ j m.beltPoint)).symm.trans (m.arc' j) }
  refine ⟨m', rfl, rfl, rfl, fun i j => ?_, ⟨fun u z hz => ?_, fun u z hz => ?_⟩, Φ,
    fun a b h => Φ.toPartialEquiv.injOn (hsrc a) (hsrc b) h, fun _ => rfl, fun _ => rfl⟩
  rotate_left
  · refine m.represents_of_flow m' hηξ hsep rfl rfl rfl (fun i y => (hend (m.sphere i y)).symm)
      (fun i γ hγ => ?_) u z hz
    refine congrArg (fun δ : Path (m.level.incl (m.sphere i m.spherePoint))
      (L.incl (Φ (m.sphere i m.spherePoint))) => Path.Homotopic.Quotient.mk ((m.arc i).trans δ))
      (show H.evalAt (σ i m.spherePoint) = γ from Path.ext (funext fun t => (hγ t).symm))
  · have horb (y : m.level.manifold) (s : ℝ) :
        ∃ s', Rearrange.flow η s (m.level.incl y) = Rearrange.flow ξ s' (m.level.incl y) :=
      exists_flow_eq_flow_of_toFun_eq hηξ _ ((hfval y).symm ▸ hvI) s
    have hback' (y : m.level.manifold) :
        m.level.incl y = Rearrange.flow ξ (levelTime ξ m.value (L.incl (Φ y))) (L.incl (Φ y)) := by
      have hx' : f (L.incl (Φ y)) ∈ Ioo (0 : ℝ) 1 := (hback (Φ y)).1
      obtain ⟨s, hs⟩ := exists_flow_eq_flow_of_toFun_eq hηξ (L.incl (Φ y)) hx'
        (-levelTime η v (m.level.incl y))
      rw [← hend y, Rearrange.flow_neg_flow, hend y] at hs
      have ht : levelTime ξ m.value (L.incl (Φ y)) = s :=
        levelTime_eq hfreg hx' (by rw [← hs, hfval])
      rw [ht, ← hs]
    refine m'.represents_of_flow m hηξ.symm (fun p hp => ?_) rfl rfl rfl
      (fun i y => hback' (m.sphere i y)) (fun i γ hγ => ?_) u z hz
    · rcases hsep p (hgc ▸ hp) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨h₂, h₁⟩
      · exact Or.inr ⟨h₂, h₁⟩
    let y := m.sphere i m.spherePoint
    have hxc : m.level.incl y ∉ f.criticalPoints := fun h => hfreg _ h (hfval y)
    obtain ⟨s₀, hs₀⟩ := horb y (levelTime η v (m.level.incl y))
    have hnull : ((H.evalAt y).cast rfl (show L.incl (Φ y) = i₁ y from rfl) |>.trans (γ.cast
        (show L.incl (Φ y) = m'.level.incl (m'.sphere i m'.spherePoint) from rfl) rfl)).Homotopic
          (Path.refl (m.level.incl y)) := by
      refine path_homotopic_of_mem_orbit ξ ((hfval y).symm ▸ hvI) hxc _ _ (fun t => ?_)
        fun _ => ⟨0, Rearrange.flow_zero ξ _⟩
      rw [Path.trans_apply]
      split_ifs
      · obtain ⟨s', hs'⟩ := horb y (((2 : ℝ) * t) * levelTime η v (m.level.incl y))
        exact ⟨s', hs'.symm⟩
      · refine ⟨(2 * (t : ℝ) - 1) * levelTime ξ m.value (L.incl (Φ y)) + s₀, ?_⟩
        change _ = γ _
        rw [hγ]
        change _ = Rearrange.flow ξ _ (L.incl (Φ y))
        rw [← hend y, hs₀, Rearrange.flow_flow]
        change Rearrange.flow ξ (_ * levelTime ξ m.value (Rearrange.flow ξ s₀ (m.level.incl y)) + s₀)
            (m.level.incl y) =
          Rearrange.flow ξ (_ * levelTime ξ m.value (L.incl (Φ y)) + s₀) (m.level.incl y)
        rw [show L.incl (Φ y) = Rearrange.flow ξ s₀ (m.level.incl y) from (hend y).symm.trans hs₀]
    have h1 := Path.Homotopic.Quotient.eq.2 hnull
    change Path.Homotopic.Quotient.mk (m.arc i) =
      Path.Homotopic.Quotient.mk (((m.arc i).trans ((H.evalAt y).cast rfl (show L.incl (Φ y) = i₁ y from rfl))).trans γ)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans _ γ]
    refine ((Path.Homotopic.Quotient.trans_refl _).symm.trans ?_)
    exact congrArg _ h1.symm
  unfold Marking.entry
  refine finsum_congr fun pr => ?_
  have hiff : ((Φ ∘ m.sphere i) pr.1 = (Φ ∘ m.belt j) pr.2) =
      (m.sphere i pr.1 = m.belt j pr.2) :=
    propext ⟨fun h => Φ.toPartialEquiv.injOn (hsrc _) (hsrc _) h, congrArg Φ⟩
  refine finsum_congr_Prop hiff fun h => ?_
  have h' : (Φ ∘ m.sphere i) pr.1 = (Φ ∘ m.belt j) pr.2 := congrArg Φ h
  have hsign : intersectionSign m.model (m.orient i) (normal j) (Φ ∘ m.sphere i) pr.1 pr.2 =
      intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) pr.1 pr.2 :=
    intersectionSign_comp m.model _ _ _ (hnormal j) pr.1 pr.2 h (hloc _ (hsrc _))
      ((m.isSmoothEmbedding_sphere _).isImmersion.contMDiff.mdifferentiableAt (by simp))
      ((m.isSmoothEmbedding_belt _).isImmersion.contMDiff.mdifferentiableAt (by simp))
  have hcr : m'.crossing i j pr.1 pr.2 h' = m.crossing i j pr.1 pr.2 h := by
    have es : σ i pr.1 = τ j pr.2 := h
    have key := path_transfer_crossing H
      ((PathConnectedSpace.somePath m.spherePoint pr.1).map (σ i).continuous)
      (((PathConnectedSpace.somePath pr.2 m.beltPoint).map (τ j).continuous).cast es rfl)
      (m.arc i) (m.arc' j)
    exact congrArg FundamentalGroup.fromPath key
  change MonoidAlgebra.single (m'.crossing i j pr.1 pr.2 h')⁻¹
      (intersectionSign m.model (m.orient i) (normal j) (Φ ∘ m.sphere i) pr.1 pr.2) = _
  rw [hcr, hsign]

theorem exists_marking_transport (m : Marking ξ q s α β x) [Nonempty m.level.manifold]
    {g : c.MorseFunction} {η : g.GradientLikeField} (hηξ : η.toFun = ξ.toFun)
    (hηidx : ∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hsep : ∀ r ∈ f.criticalPoints, f r < m.value ∧ g r < v ∨ m.value < f r ∧ v < g r) :
    ∃ m' : Marking η q s α β x, m'.value = v ∧ m'.low = m.low ∧ m'.high = m.high ∧
      (∀ i b, m'.entry i b = m.entry i b) ∧ ∃ Φ : m.level.manifold → m'.level.manifold,
        Injective Φ ∧ (∀ i, m'.sphere i = Φ ∘ m.sphere i) ∧ ∀ j, m'.belt j = Φ ∘ m.belt j := by
  obtain ⟨m', h1, h2, h3, h4, -, h5⟩ := exists_marking_transport_represents m hηξ hηidx hv hsep
  exact ⟨m', h1, h2, h3, h4, h5⟩

theorem exists_marking_reposition (m : Marking ξ q s α β x)
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) (hord : ξ.IsOrdered)
    [Nonempty m.level.manifold] (a : c.total → ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ j, a (m.low j) ∈ Ioo 0 v) (hhigh : ∀ i, a (m.high i) ∈ Ioo v 1) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s α β x),
      η.toFun = ξ.toFun ∧ η.IsOrdered ∧ g.criticalPoints = range m'.low ∪ range m'.high ∧
      (∀ p ∈ f.criticalPoints, g p = a p) ∧ m'.value = v ∧ m'.low = m.low ∧
      m'.high = m.high ∧ ∀ i b, m'.entry i b = m.entry i b := by
  have hlowm : ∀ j, m.low j ∈ ξ.criticalOfIndex (q + 2) := fun j =>
    m.range_low ▸ mem_range_self j
  have hhighm : ∀ i, m.high i ∈ ξ.criticalOfIndex (q + 3) := fun i =>
    m.range_high ▸ mem_range_self i
  have hidx : ∀ r ∈ f.criticalPoints, (∃ j, r = m.low j) ∨ ∃ i, r = m.high i := by
    intro r hr
    rw [hcrit] at hr
    rcases hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨i, rfl⟩]
  have haI : ∀ r ∈ f.criticalPoints, a r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr
    rcases hidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨(hlow j).1, (hlow j).2.trans hv.2⟩
    · exact ⟨hv.1.trans (hhigh i).1, (hhigh i).2⟩
  have hmono : ∀ r ∈ f.criticalPoints, ∀ r' ∈ f.criticalPoints, r ≠ r' →
      (ξ.rightHandSet r ∩ ξ.leftHandSet r').Nonempty → a r < a r' := by
    intro r hr r' hr' hrr hw
    rcases hidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> rcases hidx r' hr' with ⟨j', rfl⟩ | ⟨i', rfl⟩
    · exact absurd (hord _ _ _ _ (hlowm j) (hlowm j') hrr hw) (lt_irrefl _)
    · exact (hlow j).2.trans (hhigh i').1
    · exact absurd (hord _ _ _ _ (hhighm i) (hlowm j') hrr hw) (by omega)
    · exact absurd (hord _ _ _ _ (hhighm i) (hhighm i') hrr hw) (lt_irrefl _)
  obtain ⟨g, η, hgc, hηξ, hηidx, hga⟩ := ξ.exists_values a haI hmono
  have hηord : η.IsOrdered := by
    intro l l' r r' hr hr' hrr hw
    rw [rightHandSet_congr hηξ, leftHandSet_congr hηξ] at hw
    exact hord l l' r r' (hηidx l ▸ hr) (hηidx l' ▸ hr') hrr hw
  have hsep : ∀ r ∈ f.criticalPoints, f r < m.value ∧ g r < v ∨ m.value < f r ∧ v < g r := by
    intro r hr
    rcases hidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl ⟨m.apply_low_lt j, (hga _ (hlowm j).1).symm ▸ (hlow j).2⟩
    · exact Or.inr ⟨m.lt_apply_high i, (hga _ (hhighm i).1).symm ▸ (hhigh i).1⟩
  obtain ⟨m', hv', hl', hh', he, -⟩ := exists_marking_transport m hηξ hηidx hv hsep
  refine ⟨g, η, m', hηξ, hηord, ?_, hga, hv', hl', hh', he⟩
  rw [hl', hh', hgc, hcrit]

end Novikov.SmoothCobordism.HandleSlide
