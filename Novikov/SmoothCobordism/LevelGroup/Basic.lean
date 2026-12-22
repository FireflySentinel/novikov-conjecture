module

public import Novikov.SmoothCobordism.LevelGroup.Complement
public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.FlowLevel
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Level.Sphere
public import Novikov.SmoothCobordism.Uniqueness
public import Novikov.SmoothCobordism.Flow
public import Novikov.HomotopySphere.Collar

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.LevelGroup

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide Level

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  (ξ : f.GradientLikeField)

def levelSet (f : c.MorseFunction) (t : ℝ) : Set c.total := {x | f x = t ∧ x ∉ range c.side}

def IsRegularLevel (f : c.MorseFunction) (t : ℝ) : Prop := ∀ p ∈ f.criticalPoints, f p ≠ t

theorem isClosed_range_side : IsClosed (range c.side) :=
  (isCompact_range c.side_isSmoothEmbedding.isEmbedding.continuous).isClosed

theorem flow_mem_side_iff (t : ℝ) (x : c.total) :
    flow ξ t x ∈ range c.side ↔ x ∈ range c.side := by
  constructor
  · rintro ⟨⟨b, u⟩, e⟩
    rw [← flow_neg_flow ξ t x, ← e]
    exact flow_side ξ b u (-t)
  · rintro ⟨⟨b, u⟩, rfl⟩
    exact flow_side ξ b u t

theorem notMem_side_of_mem_criticalPoints {p : c.total} (hp : p ∈ f.criticalPoints) :
    p ∉ range c.side := by
  intro h
  have h₁ := f.isInteriorPoint_of_isCriticalPoint p hp
  have h₂ : p ∈ (cobordismModel (k + 1)).boundary c.total :=
    c.boundary_total ▸ Or.inl (Or.inr h)
  exact disjoint_left.mp ((cobordismModel (k + 1)).disjoint_interior_boundary) h₁ h₂

theorem flow_mem_levelDomain_iff (s t : ℝ) (x : c.total) :
    flow ξ t x ∈ levelDomain ξ s ↔ x ∈ levelDomain ξ s := by
  have key : ∀ (t : ℝ) (x : c.total), x ∈ levelDomain ξ s → flow ξ t x ∈ levelDomain ξ s := by
    rintro t x ⟨hx, u, hu⟩
    refine ⟨value_flow_mem_Ioo ξ hx t, u - t, ?_⟩
    rwa [flow_flow, sub_add_cancel]
  exact ⟨fun h => flow_neg_flow ξ t x ▸ key (-t) _ h, key t x⟩

theorem mem_levelDomain_of_mem_levelSet {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {x : c.total}
    (hx : x ∈ levelSet f t) : x ∈ levelDomain ξ t :=
  ⟨hx.1.symm ▸ ht, 0, by rw [flow_zero]; exact hx.1⟩

theorem levelPush_mem {s t : ℝ} (ht : IsRegularLevel f t)
    (ht' : t ∈ Ioo (0 : ℝ) 1) {E : Set c.total} (hE : ∀ τ x, flow ξ τ x ∈ E ↔ x ∈ E)
    {x : c.total} (hx : x ∈ levelSet f t ∩ levelDomain ξ s ∩ E) :
    levelPush ξ s x ∈ levelSet f s ∩ levelDomain ξ t ∩ E ∧
      levelPush ξ t (levelPush ξ s x) = x := by
  obtain ⟨⟨hxt, hxs⟩, hxE⟩ := hx
  have hval : f (levelPush ξ s x) = s := apply_levelPush hxs
  have hmem : levelPush ξ s x ∈ levelDomain ξ t :=
    (flow_mem_levelDomain_iff ξ t _ x).mpr (mem_levelDomain_of_mem_levelSet ξ ht' hxt)
  refine ⟨⟨⟨⟨hval, fun h => hxt.2 ((flow_mem_side_iff ξ _ x).mp h)⟩, hmem⟩,
    (hE _ _).mpr hxE⟩, ?_⟩
  have hback : f (flow ξ (-levelTime ξ s x) (levelPush ξ s x)) = t := by
    unfold levelPush
    rw [flow_neg_flow]
    exact hxt.1
  have htime := levelTime_eq ht hmem.1 hback
  change flow ξ (levelTime ξ t (levelPush ξ s x)) (levelPush ξ s x) = x
  rw [htime]
  exact flow_neg_flow ξ _ x

def pushHomeomorph {s t : ℝ} (hs : IsRegularLevel f s) (hs' : s ∈ Ioo (0 : ℝ) 1)
    (ht : IsRegularLevel f t) (ht' : t ∈ Ioo (0 : ℝ) 1) (E : Set c.total)
    (hE : ∀ τ x, flow ξ τ x ∈ E ↔ x ∈ E) :
    (levelSet f t ∩ levelDomain ξ s ∩ E : Set c.total) ≃ₜ
      (levelSet f s ∩ levelDomain ξ t ∩ E : Set c.total) where
  toFun x := ⟨levelPush ξ s x.1, (levelPush_mem ξ ht ht' hE x.2).1⟩
  invFun x := ⟨levelPush ξ t x.1, (levelPush_mem ξ hs hs' hE x.2).1⟩
  left_inv x := Subtype.ext (levelPush_mem ξ ht ht' hE x.2).2
  right_inv x := Subtype.ext (levelPush_mem ξ hs hs' hE x.2).2
  continuous_toFun := ((continuousOn_levelPush hs).comp_continuous continuous_subtype_val
    fun x => x.2.1.2).subtype_mk _
  continuous_invFun := ((continuousOn_levelPush ht).comp_continuous continuous_subtype_val
    fun x => x.2.1.2).subtype_mk _

def valMap {X : Type*} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem reflects_push {s t : ℝ} (hs : IsRegularLevel f s) (hs' : s ∈ Ioo (0 : ℝ) 1)
    (ht : IsRegularLevel f t) (ht' : t ∈ Ioo (0 : ℝ) 1) (E : Set c.total)
    (hE : ∀ τ x, flow ξ τ x ∈ E ↔ x ∈ E)
    (h : Reflects (valMap (levelSet f s ∩ levelDomain ξ t ∩ E))) :
    Reflects (valMap (levelSet f t ∩ levelDomain ξ s ∩ E)) := by
  set e := pushHomeomorph ξ hs hs' ht ht' E hE
  have h' := h.comp (reflects_homeomorph e)
  have hτ : Continuous fun x : (levelSet f t ∩ levelDomain ξ s ∩ E : Set c.total) =>
      levelTime ξ s x.1 :=
    (continuousOn_levelTime hs).comp_continuous continuous_subtype_val fun x => x.2.1.2
  refine h'.of_homotopy
    { toFun := fun z => flow ξ ((1 - (z.1 : ℝ)) * levelTime ξ s z.2.1) z.2.1
      continuous_toFun := (continuous_flow ξ).comp
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hτ.comp continuous_snd)).prodMk (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }
  · change flow ξ ((1 - 0) * levelTime ξ s x.1) x.1 = levelPush ξ s x.1
    rw [sub_zero, one_mul]
    rfl
  · change flow ξ ((1 - 1) * levelTime ξ s x.1) x.1 = x.1
    rw [sub_self, zero_mul, flow_zero]

theorem value_le_of_mem_leftHandSet {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (h : x ∈ ξ.leftHandSet p) : f x ≤ f p := by
  have hlim : Tendsto (fun t => f (flow ξ t x)) atTop (𝓝 (f p)) :=
    (f.contMDiff.continuous.tendsto p).comp ((mem_leftHandSet_iff ξ hx hp).mp h)
  have := (monotone_value_flow ξ x).ge_of_tendsto hlim 0
  rwa [flow_zero] at this

theorem le_value_of_mem_rightHandSet {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (h : x ∈ ξ.rightHandSet p) : f p ≤ f x := by
  have hlim : Tendsto (fun t => f (flow ξ t x)) atBot (𝓝 (f p)) :=
    (f.contMDiff.continuous.tendsto p).comp ((mem_rightHandSet_iff ξ hx hp).mp h)
  have := (monotone_value_flow ξ x).le_of_tendsto hlim 0
  rwa [flow_zero] at this

theorem flow_mem_leftHandSet_iff {x p : c.total} (hx : f x ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ f.criticalPoints) (t : ℝ) : flow ξ t x ∈ ξ.leftHandSet p ↔ x ∈ ξ.leftHandSet p := by
  rw [mem_leftHandSet_iff ξ (value_flow_mem_Ioo ξ hx t) hp, mem_leftHandSet_iff ξ hx hp,
    tendsto_flow_flow_iff]

theorem notMem_levelDomain_iff_left {s t : ℝ} (hs : IsRegularLevel f s)
    (hs' : s ∈ Ioo (0 : ℝ) 1) (ht : IsRegularLevel f t) (ht' : t ∈ Ioo (0 : ℝ) 1)
    (hts : t < s) {x : c.total} (hx : f x = t) :
    x ∉ levelDomain ξ s ↔
      ∃ p ∈ f.criticalPoints, t < f p ∧ f p < s ∧ x ∈ ξ.leftHandSet p := by
  have hx' : f x ∈ Ioo (0 : ℝ) 1 := hx.symm ▸ ht'
  constructor
  · intro h
    rcases mem_levelDomain_or (ξ := ξ) hs hs' hx' with h' | ⟨p, hp, hps, hxp⟩ | ⟨p, hp, hps, hxp⟩
    · exact absurd h' h
    · have := value_le_of_mem_leftHandSet ξ hx' hp hxp
      exact ⟨p, hp, lt_of_le_of_ne (hx ▸ this) (ht p hp).symm, hps, hxp⟩
    · have := le_value_of_mem_rightHandSet ξ hx' hp hxp
      linarith
  · rintro ⟨p, hp, -, hps, hxp⟩ ⟨-, u, hu⟩
    have := value_le_of_mem_leftHandSet ξ (value_flow_mem_Ioo ξ hx' u) hp
      ((flow_mem_leftHandSet_iff ξ hx' hp u).mpr hxp)
    linarith

theorem notMem_levelDomain_iff_right {s t : ℝ} (hs : IsRegularLevel f s)
    (hs' : s ∈ Ioo (0 : ℝ) 1) (ht : IsRegularLevel f t) (ht' : t ∈ Ioo (0 : ℝ) 1)
    (hst : s < t) {x : c.total} (hx : f x = t) :
    x ∉ levelDomain ξ s ↔
      ∃ p ∈ f.criticalPoints, s < f p ∧ f p < t ∧ x ∈ ξ.rightHandSet p := by
  have hx' : f x ∈ Ioo (0 : ℝ) 1 := hx.symm ▸ ht'
  constructor
  · intro h
    rcases mem_levelDomain_or (ξ := ξ) hs hs' hx' with h' | ⟨p, hp, hps, hxp⟩ | ⟨p, hp, hps, hxp⟩
    · exact absurd h' h
    · have := value_le_of_mem_leftHandSet ξ hx' hp hxp
      linarith
    · have := le_value_of_mem_rightHandSet ξ hx' hp hxp
      exact ⟨p, hp, hps, lt_of_le_of_ne (hx ▸ this) (ht p hp), hxp⟩
  · rintro ⟨p, hp, hps, -, hxp⟩ ⟨-, u, hu⟩
    have hb := (mem_rightHandSet_iff ξ hx' hp).mp hxp
    have hu' : flow ξ u x ∈ ξ.rightHandSet p := by
      refine (mem_rightHandSet_iff ξ (value_flow_mem_Ioo ξ hx' u) hp).mpr ?_
      have e : (fun t => flow ξ t (flow ξ u x)) = (fun t => flow ξ t x) ∘ fun t => t + u :=
        funext fun t => flow_flow ξ t u x
      rw [e]
      exact hb.comp (tendsto_atBot_add_const_right _ u tendsto_id)
    have := le_value_of_mem_rightHandSet ξ (value_flow_mem_Ioo ξ hx' u) hp hu'
    linarith

theorem isOpenEmbedding_inclusion_of_isOpen {X : Type*} [TopologicalSpace X] {A D E : Set X}
    (hD : IsOpen D) (h : E = A ∩ D) (hs : E ⊆ A) : IsOpenEmbedding (inclusion hs) := by
  refine ⟨IsEmbedding.inclusion hs, ?_⟩
  have e : range (inclusion hs) = Subtype.val ⁻¹' D := by
    rw [range_inclusion]
    ext x
    change x.1 ∈ E ↔ x.1 ∈ D
    rw [h]
    exact and_iff_right x.2
  rw [e]
  exact hD.preimage continuous_subtype_val

theorem exists_chart {p : c.total} {d m : ℕ} (hn : d + 1 + m = k + 2)
    (hp : p ∈ ξ.criticalOfIndex (d + 1)) {t : ℝ} (ht0 : 0 < t) (htv : t < f p)
    (hreg : ∀ p' ∈ f.criticalPoints, t ≤ f p' → f p ≤ f p') {x : c.total} (hx : x ∈ levelSet f t)
    (hxp : x ∈ ξ.leftHandSet p) :
    ∃ g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → levelSet f t,
      IsOpenEmbedding g ∧ (g 0).1 = x ∧ ∀ z, z.2 = 0 ↔
        ∃ p' ∈ f.criticalPoints, f p' = f p ∧ (g z).1 ∈ ξ.leftHandSet p' := by
  classical
  have hm : m = k + 2 - (d + 1) := by omega
  subst hm
  obtain ⟨D₀⟩ := nonempty_modelDisc ξ hp
  have hpc : p ∈ f.criticalPoints := hp.1
  have hp01 := mem_Ioo_of_mem_criticalPoints (f := f) hpc
  have h0dom : (0 : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) ∈
      D₀.domain := D₀.mem_domain 0 (by simp [D₀.radius_pos.le]) (by simp [D₀.radius_pos.le])
  have hO : IsOpen (D₀.domain ∩ D₀.toFun ⁻¹' (range c.side)ᶜ) :=
    D₀.contMDiffOn.continuousOn.isOpen_inter_preimage D₀.isOpen_domain
      isClosed_range_side.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO 0 ⟨h0dom, by
    change D₀.toFun 0 ∉ range c.side
    rw [D₀.apply_zero]
    exact notMem_side_of_mem_criticalPoints hpc⟩
  obtain ⟨r, hr0, hrD, hrε, hr1, hrt, hrv⟩ : ∃ r > (0 : ℝ), r ≤ D₀.radius ∧ r ≤ ε / 3 ∧
      r ≤ 1 ∧ r ≤ (f p - t) / 2 ∧ r ≤ (1 - f p) / 2 := by
    refine ⟨min D₀.radius (min (ε / 3) (min 1 (min ((f p - t) / 2) ((1 - f p) / 2)))), ?_,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
    exact lt_min D₀.radius_pos (lt_min (by linarith) (lt_min one_pos
      (lt_min (by linarith) (by linarith [hp01.2]))))
  set D : ModelDisc ξ p (d + 1) :=
    { D₀ with
      radius := r
      radius_pos := hr0
      mem_domain := fun z h1 h2 => D₀.mem_domain z (by linarith) (by linarith) } with hD
  have hside : ∀ z : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))),
      ‖z.1‖ ≤ 2 * r → ‖z.2‖ ≤ 2 * r → D.toFun z ∉ range c.side := by
    intro z h1 h2
    refine (hball ?_).2
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  have hr2 : r ^ 2 ≤ r := by nlinarith
  set c0 := f p - r ^ 2 with hc0
  have hc0t : t < c0 := by linarith
  have hc0p : c0 < f p := by
    have := pow_pos hr0 2
    linarith
  have hc01 : c0 ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans hc0t, hc0p.trans hp01.2⟩
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, htv.trans hp01.2⟩
  have htreg : IsRegularLevel f t := fun p' hp' h => by
    have := hreg p' hp' h.ge
    linarith
  have hcreg : IsRegularLevel f c0 := fun p' hp' h => by
    have := hreg p' hp' (by linarith)
    linarith
  have hxc : x ∈ levelDomain ξ c0 := by
    by_contra h
    obtain ⟨p', hp', h1, h2, -⟩ :=
      (notMem_levelDomain_iff_left ξ hcreg hc01 htreg ht01 hc0t hx.1).mp h
    have := hreg p' hp' h1.le
    linarith
  have htriv : ∀ (τ : ℝ) (y : c.total), flow ξ τ y ∈ (univ : Set c.total) ↔ y ∈ univ :=
    fun _ _ => Iff.rfl
  have hw := levelPush_mem ξ htreg ht01 htriv
    (x := x) ⟨⟨hx, hxc⟩, mem_univ _⟩
  set w0 := levelPush ξ c0 x with hw0
  have hw0p : w0 ∈ ξ.leftHandSet p :=
    (flow_mem_leftHandSet_iff ξ (hx.1.symm ▸ ht01) hpc _).mpr hxp
  obtain ⟨x0, hx0, hx0w⟩ := D.exists_eq_of_mem_leftHandSet hpc hw0p hw.1.1.1.1
  change ‖x0‖ = r at hx0
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hθ0 : r⁻¹ • x0 ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, hx0, norm_inv, Real.norm_of_nonneg hr0.le,
      inv_mul_cancel₀ hr0.ne']
  set θ0 : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := ⟨r⁻¹ • x0, hθ0⟩ with hθ0'
  set e := stereographic' d (-θ0) with he
  have he0 : e θ0 = 0 := by
    have h := stereographic_neg_apply (E := EuclideanSpace ℝ (Fin (d + 1))) θ0
    rw [he, stereographic', OpenPartialHomeomorph.trans_apply, h]
    exact map_zero (OrthonormalBasis.fromOrthogonalSpanSingleton d
      (ne_zero_of_mem_unit_sphere (-θ0))).repr
  have heθ : θ0 ∈ e.source := by
    rw [he, stereographic'_source, mem_compl_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ θ0
  have hesymm : e.symm 0 = θ0 := by rw [← he0, e.left_inv heθ]
  have het : e.target = univ := stereographic'_target _
  have hec : Continuous e.symm := by
    rw [← continuousOn_univ, ← het]
    exact e.continuousOn_symm
  set ρ := OpenPartialHomeomorph.univBall
    (0 : EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) (r / 2) with hρ
  have hρs : ρ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hρt : ρ.target = ball 0 (r / 2) := OpenPartialHomeomorph.univBall_target _ (by linarith)
  have hρ0 : ρ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hρc : Continuous ρ := OpenPartialHomeomorph.continuous_univBall _ _
  have hρn : ∀ y, ‖ρ y‖ < r / 2 := fun y => by
    have := ρ.map_source (x := y) (hρs ▸ mem_univ _)
    rwa [hρt, mem_ball_zero_iff] at this
  have hρinj : Injective ρ := fun y y' h =>
    ρ.injOn (hρs ▸ mem_univ _) (hρs ▸ mem_univ _) h
  set S : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) → ℝ := fun y => Real.sqrt (r ^ 2 + ‖y‖ ^ 2)
    with hS
  have hS2 : ∀ y, S y ^ 2 = r ^ 2 + ‖y‖ ^ 2 := fun y => Real.sq_sqrt (by positivity)
  have hSpos : ∀ y, 0 < S y := fun y => Real.sqrt_pos.mpr (by positivity)
  have hSle : ∀ y, ‖y‖ < r / 2 → S y ≤ 2 * r := fun y hy => by
    rw [hS]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [norm_nonneg y]
  have hnorm : ∀ y (θ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
      ‖S y • (θ : EuclideanSpace ℝ (Fin (d + 1)))‖ = S y := fun y θ => by
    rw [norm_smul, Real.norm_of_nonneg (hSpos y).le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  set G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) →
      EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) :=
    fun z => (S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1))), ρ z.2) with hG
  have hGb : ∀ z, ‖(G z).1‖ ≤ 2 * r ∧ ‖(G z).2‖ ≤ 2 * r := fun z => by
    refine ⟨?_, ?_⟩
    · exact (hnorm _ _).trans_le (hSle _ (hρn _))
    · change ‖ρ z.2‖ ≤ 2 * r
      linarith [hρn z.2]
  have hGd : ∀ z, G z ∈ D.domain := fun z => D.mem_domain _ (hGb z).1 (hGb z).2
  have hGc : Continuous G := by
    have h1 : Continuous fun z : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) => S (ρ z.2) :=
      Real.continuous_sqrt.comp (continuous_const.add ((hρc.comp continuous_snd).norm.pow 2))
    have h2 : Continuous fun z : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
        (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1))) :=
      continuous_subtype_val.comp (hec.comp continuous_fst)
    exact (h1.smul h2).prodMk (hρc.comp continuous_snd)
  have hGv : ∀ z, f (D.toFun (G z)) = c0 := fun z => by
    rw [D.value _ (hGd z)]
    change f p - ‖S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 + ‖ρ z.2‖ ^ 2 = c0
    rw [hnorm, hS2, hc0]
    ring
  set g1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) → levelSet f c0 :=
    fun z => ⟨D.toFun (G z), hGv z, hside _ (hGb z).1 (hGb z).2⟩ with hg1
  have hg1c : Continuous g1 :=
    (D.contMDiffOn.continuousOn.comp_continuous hGc hGd).subtype_mk _
  have hGinj : Injective G := by
    intro z z' h
    have h2 : z.2 = z'.2 := hρinj (congrArg Prod.snd h)
    have h1 : S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1))) =
        S (ρ z'.2) • (e.symm z'.1 : EuclideanSpace ℝ (Fin (d + 1))) := congrArg Prod.fst h
    rw [h2] at h1
    have h3 : e.symm z.1 = e.symm z'.1 :=
      Subtype.ext (smul_right_injective _ (hSpos _).ne' h1)
    exact Prod.ext (e.symm.injOn (by simp [het]) (by simp [het]) h3) h2
  have hg1inj : Injective g1 := fun z z' h => by
    have h' : D.toFun (G z) = D.toFun (G z') := congrArg Subtype.val h
    refine hGinj ?_
    rw [← D.inv_apply _ (hGd z), h', D.inv_apply _ (hGd z')]
  set nz : EuclideanSpace ℝ (Fin (d + 1)) → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    fun v => if h : v ≠ 0 then ⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩ else θ0 with hnz
  have hnzv : ∀ v ≠ 0, (nz v : EuclideanSpace ℝ (Fin (d + 1))) = ‖v‖⁻¹ • v := fun v hv => by
    rw [hnz]
    simp only [dite_eq_left hv]
  have hnzc : ContinuousOn nz {0}ᶜ := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ fun v hv => hnzv v hv
    exact (continuous_norm.continuousOn.inv₀ fun v hv => norm_ne_zero_iff.mpr hv).smul
      continuousOn_id
  set G0 : Set (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) :=
    {z | z.1 ≠ 0 ∧ ‖z.1‖ < 2 * r ∧ ‖z.2‖ < r / 2} ∩ (fun z => nz z.1) ⁻¹' e.source with hG0
  have hG0o : IsOpen G0 := by
    have h1 : IsOpen {z : EuclideanSpace ℝ (Fin (d + 1)) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) | z.1 ≠ 0 ∧ ‖z.1‖ < 2 * r ∧ ‖z.2‖ < r / 2} :=
      (isOpen_ne.preimage continuous_fst).inter
        ((isOpen_lt continuous_fst.norm continuous_const).inter
          (isOpen_lt continuous_snd.norm continuous_const))
    exact (hnzc.comp continuous_fst.continuousOn fun z hz => hz.1).isOpen_inter_preimage h1
      e.open_source
  set h : EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) :=
    fun z => (e (nz z.1), ρ.symm z.2) with hh
  have hhc : ContinuousOn h G0 := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact e.continuousOn.comp
        (hnzc.comp continuous_fst.continuousOn fun z hz => hz.1.1) fun z hz => hz.2
    · refine ρ.continuousOn_symm.comp continuous_snd.continuousOn fun z hz => ?_
      rw [hρt, mem_ball_zero_iff]
      exact hz.1.2.2
  have hnzS : ∀ z, nz (G z).1 = e.symm z.1 := fun z => by
    have h0 : (G z).1 ≠ 0 := by
      rw [← norm_ne_zero_iff]
      change ‖S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ≠ 0
      rw [hnorm]
      exact (hSpos _).ne'
    refine Subtype.ext ((hnzv _ h0).trans ?_)
    change ‖S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ •
      (S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))) = _
    rw [hnorm, smul_smul, inv_mul_cancel₀ (hSpos _).ne', one_smul]
  have hGG0 : ∀ z, G z ∈ G0 ∧ h (G z) = z := fun z => by
    have h0 : (G z).1 ≠ 0 := by
      rw [← norm_ne_zero_iff]
      change ‖S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ ≠ 0
      rw [hnorm]
      exact (hSpos _).ne'
    have hsrc : e.symm z.1 ∈ e.source := e.map_target (by simp [het])
    refine ⟨⟨⟨h0, ?_, hρn _⟩, ?_⟩, ?_⟩
    · change ‖S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ < 2 * r
      rw [hnorm, hS]
      refine (Real.sqrt_lt' (by linarith)).mpr ?_
      nlinarith [norm_nonneg (ρ z.2), hρn z.2]
    · change nz (G z).1 ∈ e.source
      rw [hnzS]
      exact hsrc
    · refine Prod.ext ?_ ?_
      · change e (nz (G z).1) = z.1
        rw [hnzS, e.right_inv (by simp [het])]
      · exact ρ.left_inv (hρs ▸ mem_univ _)
  have hg1o : IsOpenMap g1 := by
    intro O hOo
    have himg : g1 '' O = Subtype.val ⁻¹' (D.toFun '' D.domain ∩ D.inv ⁻¹' (G0 ∩ h ⁻¹' O)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (hGd z), ?_⟩
        change D.inv (D.toFun (G z)) ∈ G0 ∩ h ⁻¹' O
        rw [D.inv_apply _ (hGd z)]
        exact ⟨(hGG0 z).1, by rw [mem_preimage, (hGG0 z).2]; exact hz⟩
      · rintro ⟨hy, hyG, hyO⟩
        refine ⟨_, hyO, Subtype.ext ?_⟩
        change D.toFun (G (h (D.inv y.1))) = y.1
        set z := D.inv y.1 with hz
        have hzy : D.toFun z = y.1 := (D.apply_inv _ hy).2
        have hzd : z ∈ D.domain := (D.apply_inv _ hy).1
        have hval : f p - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = c0 := by
          rw [← D.value _ hzd, hzy]
          exact y.2.1
        have hρz : ρ (ρ.symm z.2) = z.2 := by
          refine ρ.right_inv ?_
          rw [hρt, mem_ball_zero_iff]
          exact hyG.1.2.2
        have hSz : S z.2 = ‖z.1‖ := by
          rw [hS]
          change Real.sqrt (r ^ 2 + ‖z.2‖ ^ 2) = ‖z.1‖
          rw [show r ^ 2 + ‖z.2‖ ^ 2 = ‖z.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
        have hGz : G (h z) = z := by
          refine Prod.ext ?_ hρz
          change S (ρ (ρ.symm z.2)) •
            (e.symm (e (nz z.1)) : EuclideanSpace ℝ (Fin (d + 1))) = z.1
          rw [hρz, e.left_inv hyG.2, hnzv _ hyG.1.1, hSz, smul_smul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hyG.1.1), one_smul]
        rw [hGz, hzy]
    rw [himg]
    refine IsOpen.preimage continuous_subtype_val ?_
    exact D.contMDiffOn_inv.continuousOn.isOpen_inter_preimage D.isOpen_image
      (hhc.isOpen_inter_preimage hG0o hOo)
  have hg1e : IsOpenEmbedding g1 := .of_continuous_injective_isOpenMap hg1c hg1inj hg1o
  have hsub : levelSet f c0 ⊆ levelSet f c0 ∩ levelDomain ξ t ∩ univ := by
    intro y hy
    refine ⟨⟨hy, ?_⟩, mem_univ _⟩
    by_contra h'
    obtain ⟨p', hp', h1, h2, -⟩ :=
      (notMem_levelDomain_iff_right ξ htreg ht01 hcreg hc01 hc0t hy.1).mp h'
    have := hreg p' hp' h1.le
    linarith
  set j : levelSet f c0 ≃ₜ (levelSet f c0 ∩ levelDomain ξ t ∩ univ : Set c.total) :=
    Homeomorph.setCongr (Subset.antisymm hsub fun y hy => hy.1.1)
  set P := pushHomeomorph ξ htreg ht01 hcreg hc01 univ htriv
  have hi : (levelSet f t ∩ levelDomain ξ c0 ∩ univ : Set c.total) ⊆ levelSet f t :=
    fun y hy => hy.1.1
  have hie : IsOpenEmbedding (inclusion hi) :=
    isOpenEmbedding_inclusion_of_isOpen (isOpen_levelDomain (ξ := ξ) hcreg) (inter_univ _) hi
  set g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) → levelSet f t :=
    inclusion hi ∘ P ∘ j ∘ g1 with hg
  have hgv : ∀ z, (g z).1 = levelPush ξ t (D.toFun (G z)) := fun _ => rfl
  have hG00 : G 0 = (x0, 0) := by
    refine Prod.ext ?_ hρ0
    change S (ρ 0) • (e.symm 0 : EuclideanSpace ℝ (Fin (d + 1))) = x0
    rw [hρ0, hesymm, hS]
    change Real.sqrt (r ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))))‖ ^ 2) •
      (r⁻¹ • x0) = x0
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr0.le, smul_smul,
      mul_inv_cancel₀ hr0.ne', one_smul]
  refine ⟨g, hie.comp (P.isOpenEmbedding.comp (j.isOpenEmbedding.comp hg1e)), ?_, fun z => ?_⟩
  · rw [hgv, hG00, hx0w]
    exact hw.2
  have hflow : ∀ p' ∈ f.criticalPoints, ((g z).1 ∈ ξ.leftHandSet p' ↔
      D.toFun (G z) ∈ ξ.leftHandSet p') := fun p' hp' => by
    rw [hgv]
    exact flow_mem_leftHandSet_iff ξ ((hGv z).symm ▸ hc01) hp' _
  constructor
  · intro hz
    refine ⟨p, hpc, rfl, (hflow p hpc).mpr ?_⟩
    have hz1 : ‖(G z).1‖ = r := by
      change ‖S (ρ z.2) • (e.symm z.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = r
      rw [hnorm, hS, hz]
      change Real.sqrt (r ^ 2 + ‖ρ 0‖ ^ 2) = r
      rw [hρ0, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr0.le]
    have e2 : G z = ((G z).1, 0) := by
      refine Prod.ext rfl ?_
      change ρ z.2 = 0
      rw [hz, hρ0]
    rw [e2]
    exact D.mem_leftHandSet (hz1.le.trans (show r ≤ 2 * r by linarith))
  · rintro ⟨p', hp', hpp, hmem⟩
    rw [hflow p' hp'] at hmem
    by_contra hz
    set y := ρ z.2 with hy
    set x1 := (G z).1 with hx1
    have hy0 : y ≠ 0 := fun h0 => hz (hρinj (h0.trans hρ0.symm))
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hyr : ‖y‖ < r / 2 := hρn z.2
    have hx1n : ‖x1‖ = S y := hnorm _ _
    set T := Real.log (r / ‖y‖) with hT
    have hT0 : 0 < T := Real.log_pos ((one_lt_div hny).mpr (by linarith))
    have heT : Real.exp T = r / ‖y‖ := Real.exp_log (div_pos hr0 hny)
    have hdom : ∀ s ∈ Icc (0 : ℝ) T,
        (Real.exp (-1 * s) • x1, Real.exp (1 * s) • y) ∈ D.domain := by
      intro s hs
      refine D.mem_domain _ ?_ ?_
      · change ‖Real.exp (-1 * s) • x1‖ ≤ 2 * r
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith [hs.1]))).trans (hGb z).1
      · change ‖Real.exp (1 * s) • y‖ ≤ 2 * r
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        have h1 : Real.exp s ≤ r / ‖y‖ := heT ▸ Real.exp_le_exp.mpr hs.2
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg y)
        rw [div_mul_cancel₀ _ hny.ne'] at h2
        linarith
    set δ : ℝ → c.total := fun s => D.toFun (Real.exp (-1 * s) • x1, Real.exp (1 * s) • y) with hδ
    have hδc : IsMIntegralCurveOn δ ξ.toFun (Icc 0 T) := by
      intro s hs
      have h := D.hasMFDerivAt_curve (hdom s hs)
      rw [one_smul] at h
      exact h.hasMFDerivWithinAt
    obtain ⟨γ, h0, hγ, hlim⟩ := hmem
    have hδ0 : γ 0 = δ 0 := by
      rw [h0]
      change D.toFun (G z) =
        D.toFun (Real.exp (-1 * 0) • x1, Real.exp (1 * 0) • y)
      rw [mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul]
    have heq := _root_.Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn ξ.contMDiff
      (hγ.mono Icc_subset_Ici_self) hδc hδ0 (right_mem_Icc.mpr hT0.le)
    have hmemT : δ T ∈ ξ.leftHandSet p' := by
      rw [← heq]
      refine ⟨fun s => γ (s + T), congrArg γ (zero_add T), ?_,
        hlim.comp (tendsto_atTop_add_const_right _ T tendsto_id)⟩
      refine (hγ.comp_add T).mono fun s (hs : 0 ≤ s) => ?_
      change 0 ≤ s + T
      linarith
    have hval : f (δ T) = f p - ‖Real.exp (-1 * T) • x1‖ ^ 2 + r ^ 2 := by
      change f (D.toFun _) = _
      rw [D.value _ (hdom T (right_mem_Icc.mpr hT0.le))]
      change f p - ‖Real.exp (-1 * T) • x1‖ ^ 2 + ‖Real.exp (1 * T) • y‖ ^ 2 = _
      rw [norm_smul (Real.exp (1 * T)), Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, heT,
        div_mul_cancel₀ _ hny.ne']
    have hsmall : ‖Real.exp (-1 * T) • x1‖ ^ 2 < r ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul, Real.exp_neg, heT,
        inv_div, hx1n, mul_pow, hS2, div_pow]
      have h1 : ‖y‖ ^ 2 < r ^ 2 / 4 := by nlinarith
      have h2 : 0 < r ^ 2 := pow_pos hr0 2
      rw [div_mul_eq_mul_div, div_lt_iff₀ h2]
      nlinarith [pow_pos hny 2]
    have hgt : f p < f (δ T) := by
      rw [hval]
      linarith
    have hlt : f (δ T) < 1 := by
      rw [hval]
      nlinarith [sq_nonneg ‖Real.exp (-1 * T) • x1‖, hp01.2]
    have := value_le_of_mem_leftHandSet ξ ⟨hp01.1.trans hgt, hlt⟩ hp' hmemT
    linarith

theorem thin_slice_level {t v s : ℝ} {d m : ℕ} (hn : d + 1 + m = k + 2) (ht0 : 0 < t)
    (htv : t < v) (hvs : v < s) (hs1 : s < 1)
    (hcrit : ∀ p ∈ f.criticalPoints, f p ∈ Icc t s → f p = v)
    (hidx : ∀ p ∈ f.criticalPoints, f p = v → p ∈ ξ.criticalOfIndex (d + 1))
    (x : levelSet f t) (hx : x.1 ∉ levelDomain ξ s) :
    (3 ≤ m → IsThinAt {y : levelSet f t | y.1 ∉ levelDomain ξ s} x) ∧
      (2 ≤ m → IsSliceAt {y : levelSet f t | y.1 ∉ levelDomain ξ s} x) := by
  have htreg : IsRegularLevel f t := fun p hp h => by
    have := hcrit p hp (by rw [h]; exact left_mem_Icc.mpr (htv.trans hvs).le)
    linarith
  have hsreg : IsRegularLevel f s := fun p hp h => by
    have := hcrit p hp (by rw [h]; exact right_mem_Icc.mpr (htv.trans hvs).le)
    linarith
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, (htv.trans hvs).trans hs1⟩
  have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans (htv.trans hvs), hs1⟩
  have hiff : ∀ y : levelSet f t, y.1 ∉ levelDomain ξ s ↔
      ∃ p ∈ f.criticalPoints, f p = v ∧ y.1 ∈ ξ.leftHandSet p := by
    intro y
    rw [notMem_levelDomain_iff_left ξ hsreg hs01 htreg ht01 (htv.trans hvs) y.2.1]
    constructor
    · rintro ⟨p, hp, h1, h2, h3⟩
      exact ⟨p, hp, hcrit p hp ⟨h1.le, h2.le⟩, h3⟩
    · rintro ⟨p, hp, h1, h3⟩
      exact ⟨p, hp, h1 ▸ htv, h1 ▸ hvs, h3⟩
  obtain ⟨p, hp, hpv, hxp⟩ := (hiff x).mp hx
  have hreg : ∀ p' ∈ f.criticalPoints, t ≤ f p' → f p ≤ f p' := by
    intro p' hp' h
    by_cases h' : f p' ≤ s
    · rw [hpv, hcrit p' hp' ⟨h, h'⟩]
    · linarith
  obtain ⟨g, hg, hg0, hgz⟩ := exists_chart ξ hn (hidx p hp hpv) ht0 (hpv ▸ htv) hreg x.2 hxp
  have hg0' : g 0 = x := Subtype.ext hg0
  have e : g ⁻¹' {y : levelSet f t | y.1 ∉ levelDomain ξ s} =
      {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) | z.2 = 0} := by
    ext z
    change (g z).1 ∉ levelDomain ξ s ↔ z.2 = 0
    rw [hiff, hgz, hpv]
  have model := isThinAt_and_isSliceAt_snd (E := EuclideanSpace ℝ (Fin d))
    (F := EuclideanSpace ℝ (Fin m))
  rw [finrank_euclideanSpace_fin] at model
  rw [← hg0']
  exact ⟨fun h => IsThinAt.image hg (e ▸ model.1 h), fun h => IsSliceAt.image hg (e ▸ model.2 h)⟩

theorem range_side_reverse : range c.reverse.side = range c.side :=
  Surjective.range_comp (g := c.side) (f := Prod.map id unitInterval.symm)
    (surjective_id.prodMap fun y => ⟨unitInterval.symm y, unitInterval.symm_symm y⟩)

theorem levelSet_reverse (t : ℝ) : levelSet f.reverse (1 - t) = levelSet f t := by
  ext x
  change (1 - f x = 1 - t ∧ x ∉ range c.reverse.side) ↔ f x = t ∧ x ∉ range c.side
  rw [range_side_reverse]
  exact and_congr_left' sub_right_inj

theorem levelDomain_reverse (t : ℝ) :
    levelDomain (f := f.reverse) ξ.reverse (1 - t) = levelDomain ξ t := by
  ext x
  have e : ∀ u, f.reverse (flow ξ.reverse u x) = 1 - f (flow ξ (-u) x) := fun u =>
    congrArg (fun y => 1 - f y) (flow_reverse ξ u x)
  change (1 - f x ∈ Ioo (0 : ℝ) 1 ∧ ∃ u, f.reverse (flow ξ.reverse u x) = 1 - t) ↔
    f x ∈ Ioo (0 : ℝ) 1 ∧ ∃ u, f (flow ξ u x) = t
  refine and_congr ?_ ⟨fun ⟨u, hu⟩ => ⟨-u, ?_⟩, fun ⟨u, hu⟩ => ⟨-u, ?_⟩⟩
  · exact ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  · rw [e] at hu
    linarith
  · rw [e, neg_neg, hu]

theorem slice_level_above {t v s : ℝ} {d m : ℕ} (hn : d + 1 + m = k + 2) (ht0 : 0 < t)
    (htv : t < v) (hvs : v < s) (hs1 : s < 1)
    (hcrit : ∀ p ∈ f.criticalPoints, f p ∈ Icc t s → f p = v)
    (hidx : ∀ p ∈ f.criticalPoints, f p = v → p ∈ ξ.criticalOfIndex m)
    (h2 : 2 ≤ m) (x : levelSet f s) (hx : x.1 ∉ levelDomain ξ t) :
    IsSliceAt {y : levelSet f s | y.1 ∉ levelDomain ξ t} x := by
  set e : levelSet f s ≃ₜ levelSet f.reverse (1 - s) :=
    Homeomorph.setCongr (levelSet_reverse s).symm with he
  have hdom : levelDomain (f := f.reverse) ξ.reverse (1 - t) = levelDomain ξ t :=
    levelDomain_reverse ξ t
  have key := (thin_slice_level (c := c.reverse) (f := f.reverse) ξ.reverse (t := 1 - s)
    (v := 1 - v) (s := 1 - t) (d := d) (m := m) hn (by linarith) (by linarith)
    (by linarith) (by linarith) (fun p hp h => by
      rw [criticalPoints_reverse] at hp
      change 1 - f p ∈ Icc (1 - s) (1 - t) at h
      have := hcrit p hp ⟨by linarith [h.2], by linarith [h.1]⟩
      change 1 - f p = 1 - v
      rw [this]) (fun p hp h => by
      have hp' : p ∈ f.criticalPoints := by rwa [criticalPoints_reverse] at hp
      change 1 - f p = 1 - v at h
      obtain ⟨_, hl⟩ := hidx p hp' (by linarith)
      refine ⟨hp, ?_⟩
      rw [index_reverse ξ p hp hp', hl]
      omega) (e x) (hdom.symm ▸ hx)).2 h2
  have e' : e.symm ⁻¹' {y : levelSet f s | y.1 ∉ levelDomain ξ t} =
      {y : levelSet f.reverse (1 - s) | y.1 ∉ levelDomain (f := f.reverse) ξ.reverse (1 - t)} := by
    ext y
    change y.1 ∉ levelDomain ξ t ↔ y.1 ∉ levelDomain (f := f.reverse) ξ.reverse (1 - t)
    rw [hdom]
  have h := IsSliceAt.image (S := {y : levelSet f s | y.1 ∉ levelDomain ξ t})
    e.symm.isOpenEmbedding (x := e x) (e' ▸ key)
  rwa [e.symm_apply_apply] at h

theorem exists_lower_bound_rate {b : ℝ} (hb : ∀ p ∈ f.criticalPoints, b < f p) :
    ∃ μ > 0, ∀ x, f x ≤ b → μ ≤ rate ξ x := by
  have hK : IsCompact {x : c.total | f x ≤ b} :=
    (isClosed_le f.contMDiff.continuous continuous_const).isCompact
  rcases {x : c.total | f x ≤ b}.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => absurd (show x ∈ {x : c.total | f x ≤ b} from hx)
      (h ▸ notMem_empty x)⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn h (contMDiff_rate ξ).continuous.continuousOn
  exact ⟨rate ξ y, rate_pos ξ fun hc => (hb y hc).not_ge hy, fun x hx => hmin hx⟩

theorem exists_retraction {b : ℝ} (hb1 : b < 1) (hb : ∀ p ∈ f.criticalPoints, b < f p) :
    ∃ ℓ : c.total → c.total, ContinuousOn ℓ {x | f x ≤ b} ∧
      ContinuousOn (fun z : ℝ × c.total => if z.1 = 0 then ℓ z.2 else flow ξ (Real.log z.1) z.2)
        (Icc 0 1 ×ˢ {x | f x ≤ b}) ∧
      (∀ x, f x ≤ b → f (ℓ x) = 0) ∧
      (∀ x, f x ≤ b → Tendsto (fun τ => flow ξ (-τ) x) atTop (𝓝 (ℓ x))) := by
  classical
  obtain ⟨μ, hμ, hrate⟩ := exists_lower_bound_rate ξ hb
  set κ := μ * (1 - b) with hκ
  have hκ0 : 0 < κ := mul_pos hμ (sub_pos.mpr hb1)
  have hdecay : ∀ x, f x ≤ b → ∀ τ, 0 ≤ τ → f (flow ξ (-τ) x) ≤ f x * Real.exp (-(κ * τ)) := by
    intro x hx τ hτ
    set h : ℝ → ℝ := fun τ => f (flow ξ (-τ) x) * Real.exp (κ * τ) with hh
    have hd : ∀ s, HasDerivAt h
        ((speed (f (flow ξ (-s) x)) * rate ξ (flow ξ (-s) x)) * -1 * Real.exp (κ * s) +
          f (flow ξ (-s) x) * (Real.exp (κ * s) * (κ * 1))) s := fun s =>
      ((hasDerivAt_value_flow ξ x (-s)).comp s (hasDerivAt_neg s)).mul
        (((hasDerivAt_id' s).const_mul κ).exp)
    have hanti : AntitoneOn h (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have hle : f (flow ξ (-s) x) ≤ b := by
        have := monotone_value_flow ξ x (show -s ≤ 0 by linarith [mem_Ioi.mp hs])
        simp only [flow_zero] at this
        exact this.trans hx
      set a := f (flow ξ (-s) x) with ha
      have ha0 : 0 ≤ a := (f.mem_Icc _).1
      have h1 : a * κ ≤ speed a * rate ξ (flow ξ (-s) x) := by
        have h2 : a * (1 - b) ≤ speed a := mul_le_mul_of_nonneg_left (by linarith) ha0
        have h3 := mul_le_mul h2 (hrate _ hle) hμ.le
          (speed_nonneg (f.mem_Icc _))
        calc a * κ = a * (1 - b) * μ := by rw [hκ]; ring
          _ ≤ _ := h3
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (κ * s)).le
      nlinarith
    have := hanti self_mem_Ici hτ hτ
    simp only [hh, neg_zero, flow_zero, mul_zero, Real.exp_zero, mul_one] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact this
  have hφ : ∀ φ : C^∞⟮cobordismModel (k + 1), c.total; 𝓘(ℝ), ℝ⟯, ∃ C, 0 ≤ C ∧
      ∀ x, f x ≤ b → ∀ τ τ', 0 ≤ τ → τ ≤ τ' →
        |φ (flow ξ (-τ') x) - φ (flow ξ (-τ) x)| ≤ C * Real.exp (-(κ * τ)) := by
    intro φ
    set g : c.total → ℝ := fun y =>
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) φ y (ξ.toFun y)) with hg
    have hgc : Continuous g := by
      have h₁ := (φ.contMDiff.contMDiff_tangentMap (m := ∞) (by exact_mod_cast le_rfl)).comp
        ξ.contMDiff
      exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp h₁).continuous
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hgc.continuousOn
    set C := max M 0 * b / κ with hC
    have hC0 : 0 ≤ max M 0 * max b 0 / κ :=
      div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hκ0.le
    refine ⟨max M 0 * max b 0 / κ, hC0, fun x hx τ τ' hτ hττ => ?_⟩
    have hd : ∀ s, HasDerivAt (fun s => φ (flow ξ (-s) x))
        (-(speed (f (flow ξ (-s) x)) * g (flow ξ (-s) x))) s := by
      intro s
      have h1 : HasDerivAt (fun s => φ (flow ξ s x))
          (speed (f (flow ξ (-s) x)) * g (flow ξ (-s) x)) (-s) := by
        set J := cobordismModel (k + 1)
        have hf : MDifferentiableAt J 𝓘(ℝ) φ (flow ξ (-s) x) :=
          (φ.contMDiff _).mdifferentiableAt (by simp)
        have hc := hf.hasMFDerivAt.comp (-s) (isMIntegralCurve_flow ξ x (-s))
        have hc' : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from φ (flow ξ s x)))
            (show ℝ →L[ℝ] ℝ from (mfderiv J 𝓘(ℝ) φ (flow ξ (-s) x)).comp
              ((1 : ℝ →L[ℝ] ℝ).smulRight (field ξ (flow ξ (-s) x)))) (-s) :=
          hasMFDerivAt_iff_hasFDerivAt.mp hc
        refine hc'.hasDerivAt.congr_deriv ?_
        change (show ℝ from mfderiv J 𝓘(ℝ) φ (flow ξ (-s) x)
          ((1 : ℝ) • field ξ (flow ξ (-s) x))) = _
        rw [one_smul]
        change (show ℝ from mfderiv J 𝓘(ℝ) φ (flow ξ (-s) x)
          (speed (f (flow ξ (-s) x)) • ξ.toFun (flow ξ (-s) x))) = _
        rw [map_smul]
        rfl
      have := h1.comp s (hasDerivAt_neg s)
      rwa [mul_neg_one] at this
    have hbound : ∀ s, 0 ≤ s → |speed (f (flow ξ (-s) x)) * g (flow ξ (-s) x)| ≤
        max M 0 * max b 0 * Real.exp (-(κ * s)) := by
      intro s hs
      have hy0 : 0 ≤ f (flow ξ (-s) x) := (f.mem_Icc _).1
      have h1 : speed (f (flow ξ (-s) x)) ≤ max b 0 * Real.exp (-(κ * s)) := by
        refine le_trans ?_ ((hdecay x hx s hs).trans
          (mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (Real.exp_pos _).le))
        exact mul_le_of_le_one_right hy0 (by linarith)
      have h2 : |g (flow ξ (-s) x)| ≤ max M 0 := (hM _ (mem_univ _)).trans (le_max_left _ _)
      rw [abs_mul, abs_of_nonneg (speed_nonneg (f.mem_Icc _))]
      calc _ ≤ (max b 0 * Real.exp (-(κ * s))) * max M 0 :=
            mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
        _ = _ := by ring
    set E : ℝ → ℝ := fun s => -(max M 0 * max b 0 / κ) * Real.exp (-(κ * s)) with hE
    have hEd : ∀ s, HasDerivAt E (max M 0 * max b 0 * Real.exp (-(κ * s))) s := by
      intro s
      have h := (((hasDerivAt_id' s).const_mul κ).neg.exp).const_mul
        (-(max M 0 * max b 0 / κ))
      refine h.congr_deriv ?_
      change -(max M 0 * max b 0 / κ) * (Real.exp (-(κ * s)) * -(κ * 1)) =
        max M 0 * max b 0 * Real.exp (-(κ * s))
      field_simp
    have hmono : ∀ η : ℝ, η = 1 ∨ η = -1 →
        MonotoneOn (fun s => E s + η * φ (flow ξ (-s) x)) (Ici 0) := by
      intro η hη
      have hd' : ∀ s, HasDerivAt (fun s => E s + η * φ (flow ξ (-s) x))
          (max M 0 * max b 0 * Real.exp (-(κ * s)) +
            η * -(speed (f (flow ξ (-s) x)) * g (flow ξ (-s) x))) s := fun s =>
        (hEd s).add ((hd s).const_mul η)
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun s _ => (hd' s).continuousAt.continuousWithinAt)
        (fun s _ => (hd' s).hasDerivWithinAt) fun s hs => ?_
      rw [interior_Ici] at hs
      have h := abs_le.mp (hbound s (le_of_lt hs))
      rcases hη with rfl | rfl <;> linarith [h.1, h.2]
    have h1 := hmono 1 (Or.inl rfl) hτ (hτ.trans hττ) hττ
    have h2 := hmono (-1) (Or.inr rfl) hτ (hτ.trans hττ) hττ
    have h3 : E τ' ≤ 0 := by
      rw [hE]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC0) (Real.exp_pos _).le
    have h4 : E τ = -(max M 0 * max b 0 / κ * Real.exp (-(κ * τ))) := by rw [hE]; ring
    simp only at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hsep : ∀ y z : c.total,
      (∀ φ : C^∞⟮cobordismModel (k + 1), c.total; 𝓘(ℝ), ℝ⟯, φ y = φ z) → y = z := by
    intro y z h
    by_contra hne
    obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (cobordismModel (k + 1))
      (n := (⊤ : ℕ∞)) (s := {y}) (t := {z}) isClosed_singleton isClosed_singleton
      (disjoint_singleton.mpr hne)
    have := h φ
    rw [h0 rfl, h1 rfl] at this
    exact zero_ne_one this
  have hexp : Tendsto (fun τ => Real.exp (-(κ * τ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ0)
  have hlim : ∀ x, ∃ z, f x ≤ b → Tendsto (fun τ => flow ξ (-τ) x) atTop (𝓝 z) := by
    intro x
    by_cases hx : f x ≤ b
    swap
    · exact ⟨x, fun h => absurd h hx⟩
    obtain ⟨z, -, hz⟩ := isCompact_univ.exists_mapClusterPt_of_frequently
      (l := atTop) (f := fun τ => flow ξ (-τ) x)
      (Frequently.of_forall fun _ => mem_univ _)
    have huniq : ∀ z', MapClusterPt z' atTop (fun τ => flow ξ (-τ) x) → z' = z := by
      intro z' hz'
      refine hsep _ _ fun φ => ?_
      obtain ⟨C, hC, h⟩ := hφ φ
      have hcau : CauchySeq fun τ => φ (flow ξ (-τ) x) := by
        refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
        have hC' := hexp.const_mul C
        rw [mul_zero] at hC'
        obtain ⟨N, hN, hN0⟩ := ((hC'.eventually (gt_mem_nhds hε)).and
          (eventually_ge_atTop (0 : ℝ))).exists
        exact ⟨N, fun n hn => (h x hx N n hN0 hn).trans_lt hN⟩
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
      have key : ∀ w, MapClusterPt w atTop (fun τ => flow ξ (-τ) x) → φ w = L := by
        intro w hw
        have h₁ : MapClusterPt (φ w) atTop (fun τ => φ (flow ξ (-τ) x)) :=
          hw.continuousAt_comp φ.contMDiff.continuous.continuousAt
        have : ClusterPt (φ w) (𝓝 L) := ClusterPt.mono h₁ hL
        exact eq_of_nhds_neBot this
      rw [key z' hz', key z hz]
    exact ⟨z, fun _ => isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => huniq y hy⟩
  choose ℓ hℓ using hlim
  have hunif : ∀ φ : C^∞⟮cobordismModel (k + 1), c.total; 𝓘(ℝ), ℝ⟯, ∃ C, 0 ≤ C ∧
      ∀ x, f x ≤ b → ∀ τ, 0 ≤ τ → |φ (ℓ x) - φ (flow ξ (-τ) x)| ≤ C * Real.exp (-(κ * τ)) := by
    intro φ
    obtain ⟨C, hC, h⟩ := hφ φ
    refine ⟨C, hC, fun x hx τ hτ => ?_⟩
    have h₁ : Tendsto (fun τ' => |φ (flow ξ (-τ') x) - φ (flow ξ (-τ) x)|) atTop
        (𝓝 |φ (ℓ x) - φ (flow ξ (-τ) x)|) :=
      (((φ.contMDiff.continuous.tendsto _).comp (hℓ x hx)).sub_const _).abs
    exact le_of_tendsto h₁ ((eventually_ge_atTop τ).mono fun τ' h' => h x hx τ τ' hτ h')
  set ι : c.total → C^∞⟮cobordismModel (k + 1), c.total; 𝓘(ℝ), ℝ⟯ → ℝ := fun x φ => φ x with hι
  have hιe : IsClosedEmbedding ι :=
    (continuous_pi fun φ => φ.contMDiff.continuous).isClosedEmbedding fun y z h =>
      hsep y z fun φ => congrFun h φ
  have hℓc : ContinuousOn ℓ {x | f x ≤ b} := by
    rw [hιe.isInducing.continuousOn_iff, continuousOn_pi]
    intro φ
    obtain ⟨C, hC, h⟩ := hunif φ
    have hu : TendstoUniformlyOn (fun τ x => φ (flow ξ (-τ) x)) (fun x => φ (ℓ x)) atTop
        {x | f x ≤ b} := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      have hC' := hexp.const_mul C
      rw [mul_zero] at hC'
      filter_upwards [hC'.eventually (gt_mem_nhds hε), eventually_ge_atTop (0 : ℝ)] with τ hτ h0 x hx
      exact (h x hx τ h0).trans_lt hτ
    exact hu.continuousOn (Frequently.of_forall fun τ =>
      (φ.contMDiff.continuous.comp (continuous_flow_point ξ (-τ))).continuousOn)
  refine ⟨ℓ, hℓc, ?_, ?_, hℓ⟩
  swap
  · intro x hx
    refine le_antisymm ?_ (f.mem_Icc _).1
    have h₁ : Tendsto (fun τ => f (flow ξ (-τ) x)) atTop (𝓝 (f (ℓ x))) :=
      (f.contMDiff.continuous.tendsto _).comp (hℓ x hx)
    have h₂ := hexp.const_mul (f x)
    rw [mul_zero] at h₂
    exact le_of_tendsto_of_tendsto h₁ h₂ ((eventually_ge_atTop 0).mono fun τ hτ => hdecay x hx τ hτ)
  rw [hιe.isInducing.continuousOn_iff, continuousOn_pi]
  intro φ
  obtain ⟨C, hC, h⟩ := hunif φ
  set H : ℝ × c.total → ℝ := fun z => φ (if z.1 = 0 then ℓ z.2 else flow ξ (Real.log z.1) z.2)
  change ContinuousOn H (Icc 0 1 ×ˢ {x | f x ≤ b})
  have hest : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ {x | f x ≤ b}, |H z - φ (ℓ z.2)| ≤ C * z.1 ^ κ := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    change |φ (if s = 0 then ℓ x else flow ξ (Real.log s) x) - φ (ℓ x)| ≤ C * s ^ κ
    split_ifs with h0
    · rw [sub_self, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg hs.1 _)
    have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
    have h1 := h x hx (-Real.log s) (neg_nonneg.mpr (Real.log_nonpos hs.1 hs.2))
    rw [neg_neg, abs_sub_comm] at h1
    rwa [Real.rpow_def_of_pos hs0, show Real.log s * κ = -(κ * -Real.log s) by ring]
  rintro ⟨s, x⟩ hsx
  by_cases hs : s = 0
  swap
  · refine ContinuousAt.continuousWithinAt ?_
    have h₀ : ContinuousAt (fun z : ℝ × c.total => (Real.log z.1, z.2)) (s, x) :=
      ((Real.continuousAt_log hs).comp (f := Prod.fst) (x := (s, x)) continuousAt_fst).prodMk
        continuousAt_snd
    have h₁ : ContinuousAt (fun z : ℝ × c.total => φ (flow ξ (Real.log z.1) z.2)) (s, x) :=
      (φ.contMDiff.continuous.comp (continuous_flow ξ)).continuousAt.comp
        (f := fun z : ℝ × c.total => (Real.log z.1, z.2)) h₀
    refine h₁.congr ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_ne.mem_nhds hs)] with z hz
    change _ = φ (if z.1 = 0 then ℓ z.2 else flow ξ (Real.log z.1) z.2)
    rw [ite_eq_right hz]
  subst hs
  have h0 : H (0, x) = φ (ℓ x) := by
    change φ (if (0 : ℝ) = 0 then _ else _) = _
    rw [ite_eq_left rfl]
  change Tendsto H (𝓝[Icc 0 1 ×ˢ {x | f x ≤ b}] (0, x)) (𝓝 (H (0, x)))
  rw [h0]
  have h₁ : Tendsto (fun z : ℝ × c.total => φ (ℓ z.2)) (𝓝[Icc 0 1 ×ˢ {x | f x ≤ b}] (0, x))
      (𝓝 (φ (ℓ x))) :=
    (φ.contMDiff.continuous.tendsto _).comp ((hℓc x hsx.2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_snd.continuousWithinAt.tendsto)
        (eventually_nhdsWithin_of_forall fun z hz => hz.2)))
  have h₂ : Tendsto (fun z : ℝ × c.total => C * z.1 ^ κ)
      (𝓝[Icc 0 1 ×ˢ {x | f x ≤ b}] (0, x)) (𝓝 0) := by
    have h₃ : Continuous fun z : ℝ × c.total => C * z.1 ^ κ :=
      continuous_const.mul ((Real.continuous_rpow_const hκ0.le).comp continuous_fst)
    have h₄ := h₃.continuousWithinAt (s := Icc 0 1 ×ˢ {x | f x ≤ b}) (x := (0, x))
    simpa [Real.zero_rpow hκ0.ne'] using h₄.tendsto
  have h₃ := squeeze_zero_norm' (f := fun z => H z - φ (ℓ z.2))
    (eventually_nhdsWithin_of_forall fun z hz => by rw [Real.norm_eq_abs]; exact hest z hz) h₂
  have h₄ := h₃.add h₁
  rw [zero_add] at h₄
  exact h₄.congr fun z => sub_add_cancel _ _

theorem isThinAt_boundary {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] [IsManifold (manifoldModel (n + 1)) ∞ M] {x : M}
    (hx : x ∈ (manifoldModel (n + 1)).boundary M) :
    IsThinAt ((manifoldModel (n + 1)).boundary M) x := by
  set e := chartAt (ManifoldHalfSpace (n + 1)) x with he
  have hea : e ∈ atlas (ManifoldHalfSpace (n + 1)) M := chart_mem_atlas _ x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have h0 : (e x).1 0 = 0 := (HomotopySphere.mem_boundary_iff_coordinate hea hxs).mp hx
  set z := e x with hz
  have hmodel : IsThinAt {w : ManifoldHalfSpace (n + 1) | w.1 0 = 0} z := by
    intro N hN
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hN
    set U : Set (ManifoldHalfSpace (n + 1)) := ball z r with hU
    have h1 : Subtype.val '' U = ball z.1 r ∩ {v : Fin (n + 1) → ℝ | 0 ≤ v 0} := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw, w.2 0 rfl⟩
      · rintro ⟨hv, hv0⟩
        refine ⟨⟨v, fun i hi => ?_⟩, hv, rfl⟩
        obtain rfl : i = 0 := Fin.ext hi
        exact hv0
    have h2 : Subtype.val '' (U \ {w : ManifoldHalfSpace (n + 1) | w.1 0 = 0}) =
        ball z.1 r ∩ {v : Fin (n + 1) → ℝ | 0 < v 0} := by
      ext v
      constructor
      · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
        exact ⟨hw, lt_of_le_of_ne (w.2 0 rfl) (Ne.symm hw0)⟩
      · rintro ⟨hv, hv0⟩
        refine ⟨⟨v, fun i hi => ?_⟩, ⟨hv, (show 0 < v 0 from hv0).ne'⟩, rfl⟩
        obtain rfl : i = 0 := Fin.ext hi
        exact (show 0 < v 0 from hv0).le
    have hc0 : Convex ℝ {v : Fin (n + 1) → ℝ | 0 ≤ v 0} :=
      convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear 0
    have hc1 : Convex ℝ {v : Fin (n + 1) → ℝ | 0 < v 0} :=
      convex_halfSpace_gt (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).isLinear 0
    refine ⟨U, isOpen_ball, mem_ball_self hr, hb, ?_, ?_⟩
    · refine IsEmbedding.subtypeVal.isSimplyConnected_image.mp ?_
      rw [h1]
      exact isSimplyConnected_of_convex ((convex_ball _ _).inter hc0)
        ⟨z.1, mem_ball_self hr, z.2 0 rfl⟩
    · refine IsEmbedding.subtypeVal.isSimplyConnected_image.mp ?_
      rw [h2]
      refine isSimplyConnected_of_convex ((convex_ball _ _).inter hc1) ?_
      refine ⟨Function.update z.1 0 (r / 2), ?_, ?_⟩
      · rw [mem_ball, dist_pi_lt_iff hr]
        intro i
        rcases eq_or_ne i 0 with rfl | hi
        · rw [update_self, h0, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
          exact half_lt_self hr
        · rw [update_of_ne hi, dist_self]
          exact hr
      · change 0 < Function.update z.1 0 (r / 2) 0
        rw [update_self]
        exact half_pos hr
  have hsrc : IsOpenEmbedding (Subtype.val : e.source → M) := e.open_source.isOpenEmbedding_subtypeVal
  have hres : IsOpenEmbedding (e.source.domRestrict e) := e.isOpenEmbedding_restrict
  set y : e.source := ⟨x, hxs⟩ with hy
  have h1 : IsThinAt (e.source.domRestrict e ⁻¹' {w : ManifoldHalfSpace (n + 1) | w.1 0 = 0}) y :=
    IsThinAt.preimage hres (x := y) hmodel
  have e1 : e.source.domRestrict e ⁻¹' {w : ManifoldHalfSpace (n + 1) | w.1 0 = 0} =
      Subtype.val ⁻¹' (manifoldModel (n + 1)).boundary M := by
    ext w
    exact (HomotopySphere.mem_boundary_iff_coordinate hea w.2).symm
  rw [e1] at h1
  exact IsThinAt.image hsrc (x := y) h1

theorem mfderiv_eq_zero_of_isLocalMin {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {F : M → ℝ} {y : M} (hy : J.IsInteriorPoint y) (hF : MDifferentiableAt J 𝓘(ℝ) F y)
    (h : IsLocalMin F y) : mfderiv J 𝓘(ℝ) F y = 0 := by
  rw [hF.mfderiv]
  rw [fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hy)]
  have h' : IsLocalMin (F ∘ (extChartAt J y).symm) (extChartAt J y y) := by
    have e : (extChartAt J y).symm (extChartAt J y y) = y := extChartAt_to_inv y
    refine IsLocalMin.comp_continuous ?_ (continuousAt_extChartAt_symm y)
    rwa [e]
  exact h'.fderiv_eq_zero

theorem isInteriorPoint_level_iff {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hareg : IsRegularLevel f a)
    (ξ : f.GradientLikeField) (L : f.Level a) (y : L.manifold) :
    (manifoldModel (k + 1)).IsInteriorPoint y ↔ L.incl y ∉ range c.side := by
  have hval : ∀ w, f (L.incl w) = a := fun w => by
    have h : L.incl w ∈ f ⁻¹' {a} := L.range_eq ▸ mem_range_self w
    exact h
  have hincl : ContMDiff (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ L.incl :=
    L.isSmoothEmbedding.isImmersion.contMDiff
  constructor
  · intro hy hside
    obtain ⟨⟨β, u⟩, hβ⟩ := hside
    have hu : (u : ℝ) = a := by rw [← f.apply_side β u, hβ, hval]
    set z := L.incl y with hz
    set Φ := extChartAt (cobordismModel (k + 1)) z with hΦ
    set J := (closedModel k).prod (𝓡∂ 1) with hJ
    have hsm : ContMDiff J (cobordismModel (k + 1)) ∞ c.side :=
      c.side_isSmoothEmbedding.isImmersion.contMDiff
    have hint : J.IsInteriorPoint (β, u) := by
      have h1 : (𝓡∂ 1).IsInteriorPoint u :=
        Icc_isInteriorPoint_interior (x := (0 : ℝ)) (y := 1) (p := u) (by rw [hu]; exact ha)
      change (β, u) ∈ J.interior (B × unitInterval)
      rw [hJ, ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, h1⟩
    have hΦd : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ, cobordismSpace (k + 1)) Φ z :=
      mdifferentiableAt_extChartAt (mem_chart_source _ z)
    have hΦr : ∀ w, ∀ i, w ∈ Φ.source → 0 ≤ faceCoordinate k i (Φ w) := by
      intro w i hw
      have h := extChartAt_target_subset_range z (Φ.map_source hw)
      rw [range_cobordismModel] at h
      exact h i
    obtain ⟨i, hi⟩ : ∃ i, faceCoordinate k i (Φ z) = 0 := by
      have hzb : z ∈ (cobordismModel (k + 1)).boundary c.total :=
        c.boundary_total ▸ Or.inl (Or.inr ⟨(β, u), hβ⟩)
      have h := ModelWithCorners.isBoundaryPoint_iff.mp hzb
      by_contra hne
      push Not at hne
      have hpos : ∀ i, 0 < faceCoordinate k i (Φ z) := fun i =>
        lt_of_le_of_ne (hΦr z i (mem_extChartAt_source z)) (hne i).symm
      have ho : IsOpen {w : cobordismSpace (k + 1) | ∀ i, 0 < faceCoordinate k i w} := by
        rw [ofPred_forall]
        exact isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (faceCoordinate k i).continuous
      have hsub : {w : cobordismSpace (k + 1) | ∀ i, 0 < faceCoordinate k i w} ⊆
          range (cobordismModel (k + 1)) := by
        rw [range_cobordismModel]
        exact fun w hw i => (hw i).le
      exact h.2 (interior_maximal hsub ho hpos)
    have key : ∀ {E' H' N : Type _} [NormedAddCommGroup E'] [NormedSpace ℝ E']
        [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
        [ChartedSpace H' N] (τ : N → c.total) (n : N), τ n = z → K.IsInteriorPoint n →
        MDifferentiableAt K (cobordismModel (k + 1)) τ n → ∀ j, faceCoordinate k j (Φ z) = 0 →
        ∀ v, faceCoordinate k j (mfderiv (cobordismModel (k + 1))
          𝓘(ℝ, cobordismSpace (k + 1)) Φ z (mfderiv K (cobordismModel (k + 1)) τ n v)) = 0 := by
      intro E' H' N _ _ _ K _ _ τ n hτ hn hτd j hj v
      have hΦd' : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ, cobordismSpace (k + 1)) Φ
          (τ n) := hτ.symm ▸ hΦd
      have hF := (faceCoordinate k j).hasMFDerivAt.comp n
        (hΦd'.hasMFDerivAt.comp n hτd.hasMFDerivAt)
      have hmin : IsLocalMin (faceCoordinate k j ∘ Φ ∘ τ) n := by
        have h1 : ∀ᶠ m in 𝓝 n, τ m ∈ Φ.source :=
          hτd.continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source z).mem_nhds (hτ.symm ▸ mem_extChartAt_source z))
        filter_upwards [h1] with m hm
        change faceCoordinate k j (Φ (τ n)) ≤ faceCoordinate k j (Φ (τ m))
        rw [hτ, hj]
        exact hΦr _ j hm
      have h0 := mfderiv_eq_zero_of_isLocalMin hn hF.mdifferentiableAt hmin
      rw [hF.mfderiv] at h0
      have h2 := DFunLike.congr_fun h0 v
      rw [← hτ]
      exact h2
    have hsd : MDifferentiableAt J (cobordismModel (k + 1)) c.side (β, u) :=
      (hsm _).mdifferentiableAt (by simp)
    have hid : MDifferentiableAt (manifoldModel (k + 1)) (cobordismModel (k + 1)) L.incl y :=
      (hincl _).mdifferentiableAt (by simp)
    set D : cobordismSpace (k + 1) →L[ℝ] cobordismSpace (k + 1) :=
      mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, cobordismSpace (k + 1)) Φ z with hD
    have hDinv : D.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source z)
    set S : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] cobordismSpace (k + 1) :=
      D.comp (mfderiv J (cobordismModel (k + 1)) c.side (β, u)) with hS
    set A : (Fin (k + 1) → ℝ) →L[ℝ] cobordismSpace (k + 1) :=
      D.comp (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L.incl y) with hA
    have hSinj : Injective S := by
      refine hDinv.injective.comp ?_
      exact (c.side_isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement
        (β, u)).mfderiv_injective (by simp)
    have hAinj : Injective A := by
      refine hDinv.injective.comp ?_
      exact (L.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement
        y).mfderiv_injective (by simp)
    have hSface : ∀ j, faceCoordinate k j (Φ z) = 0 → ∀ v, faceCoordinate k j (S v) = 0 :=
      fun j hj v => key (K := J) c.side (β, u) hβ hint hsd j hj v
    have hAface : ∀ v, faceCoordinate k i (A v) = 0 :=
      fun v => key (K := manifoldModel (k + 1)) L.incl y rfl hy hid i hi v
    have hsingle : ∀ j, j ≠ i → faceCoordinate k j (Φ z) ≠ 0 := by
      intro j hj h0
      have hmaps : ∀ v, S v ∈ LinearMap.ker
          ((faceCoordinate k 0).toLinearMap.prod (faceCoordinate k 1).toLinearMap) := by
        intro v
        have h2 : ∀ l : Fin 2, faceCoordinate k l (S v) = 0 := by
          intro l
          have hl : l = i ∨ l = j := by omega
          rcases hl with rfl | rfl
          exacts [hSface _ hi v, hSface _ h0 v]
        exact Prod.ext (h2 0) (h2 1)
      have hsurj : Surjective
          ((faceCoordinate k 0).toLinearMap.prod (faceCoordinate k 1).toLinearMap) := by
        rintro ⟨p, q⟩
        refine ⟨p • faceVector k 0 + q • faceVector k 1, Prod.ext ?_ ?_⟩ <;>
          simp [faceCoordinate_faceVector]
      have h1 := LinearMap.finrank_range_add_finrank_ker
        ((faceCoordinate k 0).toLinearMap.prod (faceCoordinate k 1).toLinearMap)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_prod, finrank_self,
        finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin] at h1
      have h2 := LinearMap.finrank_le_finrank_of_injective
        (f := S.toLinearMap.codRestrict _ hmaps) (fun v w h => hSinj (congrArg Subtype.val h))
      rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin] at h2
      omega
    set g : c.total → ℝ := f.toFun with hg
    have hfd : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g z :=
      (f.contMDiff _).mdifferentiableAt (by simp)
    set G : cobordismSpace (k + 1) →L[ℝ] ℝ :=
      (show cobordismSpace (k + 1) →L[ℝ] ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g z).comp
        D.inverse with hG
    have hGD : ∀ v, G (D v) = mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g z v := by
      intro v
      change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) g z (D.inverse (D v)) = _
      rw [hDinv.inverse_apply_self]
    have hGA : ∀ v, G (A v) = 0 := by
      intro v
      refine (hGD (mfderiv (manifoldModel (k + 1)) (cobordismModel (k + 1)) L.incl y v)).trans ?_
      have h1 := mfderiv_comp y (g := g) hfd hid
      have h2 : g ∘ L.incl = fun _ => a := funext hval
      rw [h2, mfderiv_const] at h1
      exact (DFunLike.congr_fun h1 v).symm
    obtain ⟨w, hw⟩ : ∃ w, G (S w) = 1 := by
      obtain ⟨v, hv, -⟩ := ξ.side β u
      have hsval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) u :=
        (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := 1) u).mdifferentiableAt one_ne_zero
      have e : g ∘ c.side = (Subtype.val : unitInterval → ℝ) ∘ Prod.snd :=
        funext fun p => f.apply_side p.1 p.2
      have hfd' : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) g (c.side (β, u)) :=
        hβ.symm ▸ hfd
      have h1 := mfderiv_comp (β, u) hfd' hsd
      have h2 := mfderiv_comp (β, u) (g := (Subtype.val : unitInterval → ℝ))
        (f := Prod.snd) hsval
        (mdifferentiableAt_snd :
          MDifferentiableAt J (𝓡∂ 1) (Prod.snd : B × unitInterval → unitInterval) (β, u))
      rw [e, h2, mfderiv_snd] at h1
      refine ⟨((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)), ?_⟩
      refine (hGD (mfderiv J (cobordismModel (k + 1)) c.side (β, u)
        ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))).trans ?_
      have h3 := DFunLike.congr_fun h1
        (show TangentSpace J (β, u) from ((0, v) : (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))
      rw [← hβ]
      exact h3.symm.trans hv
    have hmaps : ∀ v, A v ∈ LinearMap.ker ((faceCoordinate k i).toLinearMap.prod G.toLinearMap) :=
      fun v => Prod.ext (hAface v) (hGA v)
    have hsurj : Surjective ((faceCoordinate k i).toLinearMap.prod G.toLinearMap) := by
      rintro ⟨p, q⟩
      refine ⟨p • faceVector k i + (q - G (p • faceVector k i)) • S w, Prod.ext ?_ ?_⟩
      · change faceCoordinate k i (p • faceVector k i + (q - G (p • faceVector k i)) • S w) = p
        rw [map_add, map_smul, map_smul, hSface i hi, faceCoordinate_faceVector, ite_eq_left rfl,
          smul_zero, add_zero, smul_eq_mul, mul_one]
      · change G (p • faceVector k i + (q - G (p • faceVector k i)) • S w) = q
        rw [map_add, map_smul G (q - G (p • faceVector k i)), hw, smul_eq_mul, mul_one,
          add_sub_cancel]
    have h1 := LinearMap.finrank_range_add_finrank_ker
      ((faceCoordinate k i).toLinearMap.prod G.toLinearMap)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_prod, finrank_self,
      finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin] at h1
    have h2 := LinearMap.finrank_le_finrank_of_injective
      (f := A.toLinearMap.codRestrict _ hmaps) (fun v w h => hAinj (congrArg Subtype.val h))
    rw [finrank_fin_fun] at h2
    omega
  · intro hside
    set z := L.incl y with hz
    have hz01 : f z ∈ Ioo (0 : ℝ) 1 := (hval y).symm ▸ ha
    have hzc : z ∉ f.criticalPoints := fun h => hareg z h (hval y)
    have hzint : (cobordismModel (k + 1)).IsInteriorPoint z := by
      rcases (cobordismModel (k + 1)).isInteriorPoint_or_isBoundaryPoint z with h | h
      · exact h
      change z ∈ (cobordismModel (k + 1)).boundary c.total at h
      rw [c.boundary_total] at h
      rcases h with (h | h) | h
      · have := (f.eq_zero_iff z).mpr h
        rw [this] at hz01
        exact absurd hz01.1 (lt_irrefl 0)
      · exact absurd h hside
      · have := (f.eq_one_iff z).mpr h
        rw [this] at hz01
        exact absurd hz01.2 (lt_irrefl 1)
    have hzhit : z ∈ hitSet ξ a := ⟨hz01, hzc, 0, by rw [flow_zero]; exact hval y⟩
    set P : TopologicalSpace.Opens c.total := ⟨hitSet ξ a, isOpen_hitSet ξ a⟩ with hP
    have hr : ∀ w : P, hitPoint ξ a w.1 ∈ range L.incl := fun w => by
      rw [L.range_eq]
      exact value_hitPoint w.2
    choose g hg using hr
    have hgs : ContMDiff (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞ g := by
      refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
      have e : L.incl ∘ g = fun w : P => hitPoint ξ a w.1 := funext hg
      rw [e]
      exact (contMDiffOn_hitPoint ξ a).comp_contMDiff contMDiff_subtype_val fun w => w.2
    classical
    set h : c.total → L.manifold := fun w => if hw : w ∈ P then g ⟨w, hw⟩ else y with hh
    have hhP : (fun w : P => h w.1) = g := funext fun w => dite_eq_left w.2
    have hhs : ContMDiffAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) ∞ h z := by
      rw [← contMDiffAt_subtype_iff (U := P) (x := ⟨z, hzhit⟩), hhP]
      exact hgs _
    have hid : (h ∘ L.incl) =ᶠ[𝓝 y] id := by
      have h1 : ∀ᶠ y' in 𝓝 y, L.incl y' ∈ P :=
        hincl.continuous.continuousAt.preimage_mem_nhds (P.isOpen.mem_nhds hzhit)
      filter_upwards [h1] with y' hy'
      refine L.isSmoothEmbedding.isEmbedding.injective ?_
      change L.incl (h (L.incl y')) = L.incl y'
      have e : h (L.incl y') = g ⟨L.incl y', hy'⟩ := dite_eq_left hy'
      rw [e, hg]
      have ht : hitTime ξ a (L.incl y') = 0 :=
        hitTime_eq hy' (by rw [flow_zero]; exact hval y')
      change flow ξ (hitTime ξ a (L.incl y')) (L.incl y') = L.incl y'
      rw [ht, flow_zero]
    have hhd : MDifferentiableAt (cobordismModel (k + 1)) (manifoldModel (k + 1)) h z :=
      hhs.mdifferentiableAt (by simp)
    have hsurj : Surjective (mfderiv (cobordismModel (k + 1)) (manifoldModel (k + 1)) h z) := by
      have h1 := mfderiv_comp y (g := h) (f := L.incl) hhd
        ((hincl _).mdifferentiableAt (by simp))
      rw [hid.mfderiv_eq, mfderiv_id] at h1
      intro v
      exact ⟨_, (DFunLike.congr_fun h1 v).symm⟩
    have h1 := hhd.isInteriorPoint_of_surjective_mfderiv hsurj hzint
    have h2 : h z = y := hid.eq_of_nhds
    rwa [h2] at h1

theorem isMIntegralCurveOn_level_curve {b : ℝ} (hb0 : 0 < b)
    (hb : ∀ p ∈ f.criticalPoints, b < f p) (hb1 : b < 1)
    {η : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x} (hη : IsSmoothField η)
    (hηb : ∀ x, f x ≤ b → η x = (rate ξ x)⁻¹ • ξ.toFun x) {x v : c.total} (hx : f x = b)
    (hv : Tendsto (fun τ => flow ξ (-τ) x) atTop (𝓝 v)) :
    IsMIntegralCurveOn (fun s => if s = 0 then v else levelPush ξ s x) η (Icc 0 b) := by
  set α : ℝ → c.total := fun s => if s = 0 then v else levelPush ξ s x with hα
  set IM := cobordismModel (k + 1) with hIM
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  obtain ⟨b', hbb', hb'1, hb'⟩ : ∃ b', b < b' ∧ b' < 1 ∧ ∀ p ∈ f.criticalPoints, b' < f p := by
    set T : Finset ℝ := insert 1 (hfin.toFinset.image f) with hT
    have hne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    set m := T.min' hne with hm
    have hbm : b < m := by
      rw [hm, Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hb1
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact hb p (hfin.mem_toFinset.mp hp)
    have hm1 : m ≤ 1 := T.min'_le 1 (Finset.mem_insert_self _ _)
    refine ⟨(b + m) / 2, by linarith, by linarith, fun p hp => ?_⟩
    have : m ≤ f p := T.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hp)))
    linarith
  have hxc : x ∉ f.criticalPoints := fun h => (hb x h).ne' hx
  have hx01 : f x ∈ Ioo (0 : ℝ) 1 := hx.symm ▸ ⟨hb0, hb1⟩
  set g : ℝ → ℝ := fun τ => f (flow ξ τ x) with hg
  have hgm : StrictMono g := strictMono_value_flow ξ hx01 hxc
  set h : ℝ → ℝ := fun s => levelTime ξ s x with hh
  have hgh : ∀ s ∈ Ioo (0 : ℝ) b', g (h s) = s := by
    intro s hs
    have hsreg : IsRegularLevel f s := fun p hp h => by
      have := hb' p hp
      linarith [hs.2]
    have hD : x ∈ levelDomain ξ s := by
      rcases mem_levelDomain_or (ξ := ξ) hsreg ⟨hs.1, hs.2.trans hb'1⟩ hx01 with
        h' | ⟨p, hp, hps, -⟩ | ⟨p, hp, -, hxp⟩
      · exact h'
      · have := hb' p hp
        linarith [hs.2]
      · have := le_value_of_mem_rightHandSet ξ hx01 hp hxp
        have := hb p hp
        linarith
    exact apply_levelPush hD
  have hhc : ∀ s ∈ Ioo (0 : ℝ) b', ContinuousAt h s := by
    intro s hs
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h1 : g (h s - ε) < s :=
      lt_of_lt_of_eq (hgm (by linarith : h s - ε < h s)) (hgh s hs)
    have h2 : s < g (h s + ε) :=
      lt_of_eq_of_lt (hgh s hs).symm (hgm (by linarith : h s < h s + ε))
    filter_upwards [Ioo_mem_nhds h1 h2, isOpen_Ioo.mem_nhds hs] with t ht ht'
    rw [Real.dist_eq, abs_lt]
    have h3 := hgm.lt_iff_lt.mp (ht.1.trans_eq (hgh t ht').symm)
    have h4 := hgm.lt_iff_lt.mp ((hgh t ht').trans_lt ht.2)
    exact ⟨by linarith, by linarith⟩
  have hα0 : α 0 = v := ite_eq_left rfl
  have hαne : ∀ s, s ≠ 0 → α s = flow ξ (h s) x := fun s hs => ite_eq_right hs
  have hαd : ∀ s ∈ Ioo (0 : ℝ) b', s ≤ b →
      HasMFDerivAt 𝓘(ℝ) IM α s ((1 : ℝ →L[ℝ] ℝ).smulRight (η (α s))) := by
    intro s hs hsb
    set y := flow ξ (h s) x with hy
    have hyc : y ∉ f.criticalPoints := flow_notMem_criticalPoints ξ hxc _
    have hfy : f y = s := hgh s hs
    have hsp : speed s ≠ 0 := (speed_pos ⟨hs.1, hs.2.trans hb'1⟩).ne'
    have hrp : rate ξ y ≠ 0 := (rate_pos ξ hyc).ne'
    have hgd : HasDerivAt g (speed s * rate ξ y) (h s) := by
      have h' := hasDerivAt_value_flow ξ x (h s)
      rwa [← hy, hfy] at h'
    have hhd : HasDerivAt h (speed s * rate ξ y)⁻¹ s :=
      HasDerivAt.of_local_left_inverse (hhc s hs) hgd (mul_ne_zero hsp hrp)
        (by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using hgh t ht)
    have hc := (isMIntegralCurve_flow ξ x (h s)).comp s
      (hasMFDerivAt_iff_hasFDerivAt.mpr hhd.hasFDerivAt)
    have e : α =ᶠ[𝓝 s] (fun t => flow ξ t x) ∘ h := by
      filter_upwards [isOpen_ne.mem_nhds hs.1.ne'] with t ht
      exact hαne t ht
    refine (hc.congr_of_eventuallyEq e).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change ((1 : ℝ) • ((speed s * rate ξ y)⁻¹ : ℝ)) • field ξ y = (1 : ℝ) • η (α s)
    rw [one_smul, one_smul, hαne s hs.1.ne', ← hy, hηb y (hfy.le.trans hsb)]
    change (speed s * rate ξ y)⁻¹ • (speed (f y) • ξ.toFun y) = _
    rw [hfy, smul_smul, mul_inv, mul_comm (speed s)⁻¹, mul_assoc, inv_mul_cancel₀ hsp, mul_one]
  have hαlim : Tendsto α (𝓝[>] 0) (𝓝 v) := by
    have hhb : Tendsto h (𝓝[>] 0) atBot := by
      refine tendsto_atBot.mpr fun T => ?_
      have hT : 0 < g T := (value_flow_mem_Ioo ξ hx01 T).1
      filter_upwards [Ioo_mem_nhdsGT (lt_min hT (hb0.trans hbb'))] with s hs
      have h1 := hgh s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
      exact (hgm.lt_iff_lt.mp (h1.trans_lt (hs.2.trans_le (min_le_left _ _)))).le
    refine (hv.comp (tendsto_neg_atBot_atTop.comp hhb)).congr'
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
    change flow ξ (- -h s) x = α s
    rw [neg_neg, hαne s hs.ne']
  set φ := extChartAt IM v with hφ
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, α s ∈ φ.source ∧ s ≤ b := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), α s ∈ φ.source :=
      hαlim.eventually ((isOpen_extChartAt_source v).mem_nhds (mem_extChartAt_source v))
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ b :=
      nhdsWithin_le_nhds (eventually_le_nhds hb0)
    obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h1.and h2)
    exact ⟨δ, hδ, fun s hs => h hs⟩
  set γ : ℝ → cobordismSpace (k + 1) := fun s => φ (α s) with hγ
  set X := chartVector η v with hX
  have hγd : ∀ s ∈ Ioo (0 : ℝ) δ, HasDerivAt γ (X (γ s)) s := by
    intro s hs
    obtain ⟨hsrc, hsb⟩ := hδ s hs
    have h1 := hαd s ⟨hs.1, hsb.trans_lt hbb'⟩ hsb
    have h2 : HasMFDerivAt IM 𝓘(ℝ, cobordismSpace (k + 1)) φ (α s)
        (mfderiv IM 𝓘(ℝ, cobordismSpace (k + 1)) φ (α s)) :=
      (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source IM])).hasMFDerivAt
    have h3 : HasFDerivAt (𝕜 := ℝ) (fun s : ℝ => (show cobordismSpace (k + 1) from γ s))
        (show ℝ →L[ℝ] cobordismSpace (k + 1) from
          (mfderiv IM 𝓘(ℝ, cobordismSpace (k + 1)) φ (α s)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (η (α s)))) s :=
      hasMFDerivAt_iff_hasFDerivAt.mp (h2.comp s h1)
    refine h3.hasDerivAt.congr_deriv ?_
    change mfderiv IM 𝓘(ℝ, cobordismSpace (k + 1)) φ (α s) ((1 : ℝ) • η (α s)) =
      mfderiv IM 𝓘(ℝ, cobordismSpace (k + 1)) φ (φ.symm (φ (α s))) (η (φ.symm (φ (α s))))
    rw [one_smul, φ.left_inv hsrc]
  have hvt : φ v ∈ φ.target := mem_extChartAt_target v
  have hγlim : Tendsto γ (𝓝[>] 0) (𝓝 (φ v)) :=
    (continuousAt_extChartAt v).tendsto.comp hαlim
  have hγ0 : γ 0 = φ v := by rw [hγ]; exact congrArg φ hα0
  have hXlim : Tendsto (fun s => deriv γ s) (𝓝[>] 0) (𝓝 (X (φ v))) := by
    have h1 : Tendsto γ (𝓝[>] 0) (𝓝[φ.target] (φ v)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hγlim ?_
      filter_upwards [Ioo_mem_nhdsGT hδ0] with s hs
      exact φ.map_source (hδ s hs).1
    refine (((contDiffOn_chartVector hη v).continuousOn (φ v) hvt).tendsto.comp h1).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ0] with s hs
    exact (hγd s hs).deriv.symm
  have hγw : HasDerivWithinAt γ (X (φ v)) (Ici 0) 0 := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 δ)
      (fun s hs => (hγd s hs).differentiableAt.differentiableWithinAt) ?_
      (Ioo_mem_nhdsGT hδ0) hXlim
    change Tendsto γ (𝓝[Ioo 0 δ] 0) (𝓝 (γ 0))
    rw [hγ0]
    exact hγlim.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  intro s hs
  by_cases hs0 : s = 0
  swap
  · have h1 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    exact (hαd s ⟨h1, hs.2.trans_lt hbb'⟩ hs.2).hasMFDerivWithinAt
  subst hs0
  set J := Icc 0 (δ / 2) with hJ
  have hJmem : ∀ t ∈ J, α t ∈ φ.source := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hα0]
      exact mem_extChartAt_source v
    · exact (hδ t ⟨h, ht.2.trans_lt (half_lt_self hδ0)⟩).1
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, cobordismSpace (k + 1)) γ J 0
      (ContinuousLinearMap.toSpanSingleton ℝ (X (φ v))) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mpr
      (hγw.mono Icc_subset_Ici_self).hasFDerivWithinAt
  have hsymm : HasMFDerivWithinAt 𝓘(ℝ, cobordismSpace (k + 1)) IM φ.symm (range IM) (γ 0)
      (mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) IM φ.symm (range IM) (γ 0)) :=
    (mdifferentiableWithinAt_extChartAt_symm (hγ0.symm ▸ hvt)).hasMFDerivWithinAt
  have hcomp := hsymm.comp 0 h1 (fun t ht => show γ t ∈ range IM from
    extChartAt_target_subset_range v (φ.map_source (hJmem t ht)))
  have hαJ : HasMFDerivWithinAt 𝓘(ℝ) IM α J 0
      ((mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) IM φ.symm (range IM) (γ 0)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (X (φ v)))) := by
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (φ.left_inv (hJmem t ht)).symm
    · exact (φ.left_inv (hJmem 0 (left_mem_Icc.mpr (half_pos hδ0).le))).symm
  refine (hαJ.mono_of_mem_nhdsWithin ?_).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  · have h2 : Iic (δ / 2) ∈ 𝓝[Icc 0 b] (0 : ℝ) :=
      nhdsWithin_le_nhds (Iic_mem_nhds (half_pos hδ0))
    filter_upwards [h2, self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht'.1, ht⟩
  · change mfderivWithin 𝓘(ℝ, cobordismSpace (k + 1)) IM φ.symm (range IM) (γ 0)
      ((1 : ℝ) • X (φ v)) = (1 : ℝ) • η (α 0)
    rw [one_smul, one_smul, hγ0, hα0, mfderivWithin_symm_chartVector v hvt, φ.left_inv
      (mem_extChartAt_source v)]

theorem isMIntegralCurveOn_side_curve (β : B) :
    IsMIntegralCurveOn (fun r : ℝ => c.side (β, projIcc (0 : ℝ) 1 zero_le_one r)) ξ.toFun
      (Icc 0 1) := by
  intro r hr
  set IM := cobordismModel (k + 1)
  set J := (closedModel k).prod (𝓡∂ 1)
  set P : ℝ → unitInterval := projIcc (0 : ℝ) 1 zero_le_one
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set t : unitInterval := ⟨r, hr⟩
  have hPt : P r = t := projIcc_of_mem zero_le_one hr
  have hP : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r :=
    (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := 1) r hr).mdifferentiableWithinAt
      one_ne_zero
  obtain ⟨v, hv1, hfield⟩ := ξ.side β t
  have hw := UnitField.mfderivWithin_projIcc_one t v hv1
  have hpair : HasMFDerivWithinAt 𝓘(ℝ) J (fun r => (β, P r)) (Icc 0 1) r
      ((0 : ℝ →L[ℝ] (Fin k → ℝ)).prod (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r)) :=
    (hasMFDerivWithinAt_const β _ _).prodMk hP.hasMFDerivWithinAt
  have hside : MDifferentiableAt J IM c.side (β, P r) :=
    (c.side_isSmoothEmbedding.isImmersion.contMDiff (β, P r)).mdifferentiableAt (by simp)
  have htot := hside.hasMFDerivAt.comp_hasMFDerivWithinAt r hpair
  refine htot.congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  change mfderiv J IM c.side (β, P r)
      (show TangentSpace J (β, P r) from
        (((0 : Fin k → ℝ), mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r (1 : ℝ)) :
          (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1))) =
    (1 : ℝ) • ξ.toFun (c.side (β, P r))
  rw [one_smul]
  have hw' : mfderivWithin 𝓘(ℝ) (𝓡∂ 1) P (Icc 0 1) r (1 : ℝ) =
      (show EuclideanSpace ℝ (Fin 1) from v) := hw
  rw [hw']
  have key : ∀ s : unitInterval, s = t →
      (show cobordismSpace (k + 1) from mfderiv J IM c.side (β, s)
          (show TangentSpace J (β, s) from
            (((0 : Fin k → ℝ), (show EuclideanSpace ℝ (Fin 1) from v)) :
              (Fin k → ℝ) × EuclideanSpace ℝ (Fin 1)))) =
      (show cobordismSpace (k + 1) from ξ.toFun (c.side (β, s))) := by
    rintro s rfl
    exact hfield.symm
  exact key (P r) hPt

theorem eq_zero_of_eq_end {η : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x}
    (hη : IsSmoothField η) {α β : ℝ → c.total} {b : ℝ} (hb : 0 ≤ b)
    (hα : IsMIntegralCurveOn α η (Icc 0 b)) (hβ : IsMIntegralCurveOn β η (Icc 0 b))
    (h : α b = β b) : α 0 = β 0 := by
  have flip : ∀ γ : ℝ → c.total, IsMIntegralCurveOn γ η (Icc 0 b) →
      IsMIntegralCurveOn (fun s => γ (b - s)) (fun x => (-1 : ℝ) • η x) (Icc 0 b) := by
    intro γ hγ
    have h1 := (hγ.comp_add b).comp_mul (-1)
    have e : ((γ ∘ fun s => s + b) ∘ fun s => s * -1) = fun s => γ (b - s) := by
      funext s
      change γ (s * -1 + b) = γ (b - s)
      congr 1
      ring
    rw [e] at h1
    refine h1.mono fun s hs => ?_
    change s * -1 + b ∈ Icc 0 b
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hη' : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞ fun x =>
      (⟨x, (-1 : ℝ) • η x⟩ : TangentBundle (cobordismModel (k + 1)) c.total) :=
    ContMDiff.const_smul_section (a := (-1 : ℝ)) hη
  have h1 := _root_.Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hη' (flip α hα)
    (flip β hβ) (by simpa using h) (right_mem_Icc.mpr hb)
  simpa using h1

theorem homotopic_of_square {X : Type*} [TopologicalSpace X] {a b x y : X} (α : Path a x)
    (δ : Path b y) (ρ : Path a b) (p q : Path x y) (h : (ρ.trans δ).Homotopic (α.trans q))
    (h' : ρ.Homotopic (α.trans (p.trans δ.symm))) : q.Homotopic p := by
  refine Path.Homotopic.Quotient.eq.mp ?_
  have h₁ := Path.Homotopic.Quotient.eq.mpr h
  have h₂ := Path.Homotopic.Quotient.eq.mpr h'
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h₁ h₂
  rw [h₂] at h₁
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h₁
  have h₃ := congrArg (fun z => (Path.Homotopic.Quotient.mk α).symm.trans z) h₁
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h₃
  exact h₃.symm

include ξ in
theorem base_level_of_fundamentalGroup [hVpc : PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hb : ∀ p ∈ f.criticalPoints, b < f p) :
    PathConnectedSpace (levelSet f b) ∧ Reflects (valMap (levelSet f b)) ∧
      ∀ (x y : levelSet f b) (p : Path x.1 y.1), ∃ q : Path x y,
        (q.map continuous_subtype_val).Homotopic p := by
  classical
  obtain ⟨ℓ, hℓc, hHc, hℓ0, hℓ⟩ := exists_retraction ξ hb1 hb
  have hbreg : IsRegularLevel f b := fun p hp h => (hb p hp).ne' h
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb0, hb1⟩
  set η : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x :=
    fun x => (rate ξ x + expNegInvGlue (f x - b))⁻¹ • ξ.toFun x with hηd
  have hden : ∀ x, 0 < rate ξ x + expNegInvGlue (f x - b) := by
    intro x
    by_cases h : x ∈ f.criticalPoints
    · rw [rate_eq_zero ξ h, zero_add]
      exact expNegInvGlue.pos_of_pos (sub_pos.mpr (hb x h))
    · exact add_pos_of_pos_of_nonneg (rate_pos ξ h) (expNegInvGlue.nonneg _)
  have hη : IsSmoothField η := by
    have h1 : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ fun x => expNegInvGlue (f x - b) :=
      expNegInvGlue.contDiff.contMDiff.comp (f.contMDiff.sub contMDiff_const)
    exact (((contMDiff_rate ξ).add h1).inv₀ fun x => (hden x).ne').smul_section ξ.contMDiff
  have hηb : ∀ x, f x ≤ b → η x = (rate ξ x)⁻¹ • ξ.toFun x := fun x hx => by
    rw [hηd]
    simp only [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hx), add_zero]
  set α : c.total → ℝ → c.total := fun x s => if s = 0 then ℓ x else levelPush ξ s x with hα
  have hαc : ∀ x, f x = b → IsMIntegralCurveOn (α x) η (Icc 0 b) := fun x hx =>
    isMIntegralCurveOn_level_curve ξ hb0 hb hb1 hη hηb hx (hℓ x hx.le)
  have hα0 : ∀ x, α x 0 = ℓ x := fun x => ite_eq_left rfl
  have hαb : ∀ x, f x = b → α x b = x := fun x hx =>
    (ite_eq_right hb0.ne').trans (levelPush_eq_self hbreg hb01 hx)
  have hinj : ∀ x y, f x = b → f y = b → ℓ x = ℓ y → x = y := by
    intro x y hx hy h
    have h1 := _root_.Novikov.SmoothCobordism.eqOn_Icc_of_isMIntegralCurveOn hη (hαc x hx)
      (hαc y hy) (by rw [hα0, hα0, h]) (right_mem_Icc.mpr hb0.le)
    rwa [hαb x hx, hαb y hy] at h1
  have hside : ∀ (β : B) (t : unitInterval), (t : ℝ) = b →
      ℓ (c.side (β, t)) = c.side (β, 0) := by
    intro β t ht
    set γ : ℝ → c.total := fun s => c.side (β, projIcc (0 : ℝ) 1 zero_le_one s) with hγ
    have hγξ : IsMIntegralCurveOn γ ξ.toFun (Icc 0 1) := isMIntegralCurveOn_side_curve ξ β
    have hγv : ∀ s ∈ Icc (0 : ℝ) 1, f (γ s) = s := fun s hs => by
      rw [hγ]
      simp only [f.apply_side, projIcc_of_mem zero_le_one hs]
    have hγr : ∀ s ∈ Icc (0 : ℝ) 1, rate ξ (γ s) = 1 := by
      intro s hs
      have hf : MDifferentiableAt (cobordismModel (k + 1)) 𝓘(ℝ) f (γ s) :=
        (f.contMDiff _).mdifferentiableAt (by simp)
      have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt s (hγξ s hs)
      have h2 : HasFDerivWithinAt (𝕜 := ℝ) (fun t : ℝ => (show ℝ from f (γ t)))
          (show ℝ →L[ℝ] ℝ from (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ s)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ s)))) (Icc 0 1) s :=
        hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp h1
      have h3 : HasDerivWithinAt (fun t => f (γ t)) (rate ξ (γ s)) (Icc 0 1) s := by
        refine h2.hasDerivWithinAt.congr_deriv ?_
        change (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f (γ s)
          ((1 : ℝ) • ξ.toFun (γ s))) = _
        rw [one_smul]
        rfl
      have h4 : HasDerivWithinAt (fun t => f (γ t)) 1 (Icc 0 1) s :=
        (hasDerivWithinAt_id s (Icc 0 1)).congr (fun t ht => hγv t ht) (hγv s hs)
      exact (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv _ h3 h4
    have hsub : Icc (0 : ℝ) b ⊆ Icc 0 1 := Icc_subset_Icc_right hb1.le
    have hγη : IsMIntegralCurveOn γ η (Icc 0 b) := by
      intro s hs
      have e : η (γ s) = ξ.toFun (γ s) := by
        rw [hηb _ ((hγv s (hsub hs)).le.trans hs.2), hγr s (hsub hs), inv_one, one_smul]
      rw [e]
      exact (hγξ s (hsub hs)).mono hsub
    have hx : f (c.side (β, t)) = b := (f.apply_side β t).trans ht
    have hγb : γ b = c.side (β, t) := by
      change c.side (β, projIcc (0 : ℝ) 1 zero_le_one b) = c.side (β, t)
      rw [← ht, projIcc_val]
    have h1 := eq_zero_of_eq_end hη hb0.le (hαc _ hx) hγη (by rw [hαb _ hx, hγb])
    rw [hα0] at h1
    rw [h1]
    change c.side (β, projIcc (0 : ℝ) 1 zero_le_one 0) = c.side (β, 0)
    rw [projIcc_left]
    rfl
  have hflowℓ : ∀ (x : c.total) (ε : ℝ), f x ≤ b → f (flow ξ ε x) ≤ b →
      ℓ (flow ξ ε x) = ℓ x := by
    intro x ε h1 h2
    have h3 : Tendsto (fun τ => flow ξ (-τ) (flow ξ ε x)) atTop (𝓝 (ℓ x)) := by
      have h4 : Tendsto (fun τ : ℝ => τ - ε) atTop atTop :=
        tendsto_atTop_add_const_right _ (-ε) tendsto_id
      refine ((hℓ x h1).comp h4).congr fun τ => ?_
      change flow ξ (-(τ - ε)) x = flow ξ (-τ) (flow ξ ε x)
      rw [flow_flow]
      congr 1
      ring
    exact tendsto_nhds_unique (hℓ _ h2) h3
  have hsurj : ∀ w, f w = 0 → ∃ x, f x = b ∧ ℓ x = w := by
    intro w hw
    have hwc : w ∉ f.criticalPoints := fun h => by
      have := hb w h
      linarith
    have hfreq : ∃ᶠ y in 𝓝 w, y ∈ {y | 0 < f y ∧ f y ≤ b} := by
      have h1 : ∃ᶠ y in 𝓝 w, 0 < f y := by
        intro h
        have h2 : (f : c.total → ℝ) =ᶠ[𝓝 w] fun _ => 0 :=
          h.mono fun y hy => le_antisymm (not_lt.mp hy) (f.mem_Icc y).1
        refine hwc ?_
        change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f w = 0
        rw [h2.mfderiv_eq, mfderiv_const]
        rfl
      have h3 : ∀ᶠ y in 𝓝 w, f y ≤ b :=
        (f.contMDiff.continuous.tendsto w).eventually (eventually_le_nhds (hw.trans_lt hb0))
      exact (h1.and_eventually h3).mono fun y h => h
    have hcl : IsClosed (ℓ '' {x | f x = b}) := by
      have hK : IsCompact {x : c.total | f x = b} :=
        (isClosed_singleton.preimage f.contMDiff.continuous).isCompact
      exact (hK.image_of_continuousOn (hℓc.mono fun x (hx : f x = b) => hx.le)).isClosed
    have hℓw : ℓ w = w := by
      have h1 : Tendsto (fun τ => flow ξ (-τ) w) atTop (𝓝 w) := by
        refine tendsto_const_nhds.congr fun τ => ?_
        exact (flow_of_value_endpoint ξ (Or.inl hw) _).symm
      exact tendsto_nhds_unique (hℓ w (hw.trans_le hb0.le)) h1
    have hmem : ℓ w ∈ closure (ℓ '' {x | f x = b}) := by
      have h1 : w ∈ closure {y | 0 < f y ∧ f y ≤ b} := mem_closure_iff_frequently.mpr hfreq
      have h2 : ContinuousWithinAt ℓ {y | 0 < f y ∧ f y ≤ b} w :=
        (hℓc w (hw.trans_le hb0.le)).mono fun y hy => hy.2
      refine closure_mono ?_ (h2.mem_closure_image h1)
      rintro _ ⟨y, ⟨hy0, hyb⟩, rfl⟩
      have hy01 : f y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hyb.trans_lt hb1⟩
      have hyD : y ∈ levelDomain ξ b := by
        rcases mem_levelDomain_or (ξ := ξ) hbreg hb01 hy01 with
          h' | ⟨p, hp, hpb, -⟩ | ⟨p, hp, -, hyp⟩
        · exact h'
        · exact absurd hpb (not_lt.mpr (hb p hp).le)
        · have := le_value_of_mem_rightHandSet ξ hy01 hp hyp
          have := hb p hp
          linarith
      have hv : f (levelPush ξ b y) = b := apply_levelPush hyD
      exact ⟨levelPush ξ b y, hv, hflowℓ y _ hyb hv.le⟩
    rw [hcl.closure_eq, hℓw] at hmem
    obtain ⟨x, hx, h⟩ := hmem
    exact ⟨x, hx, h⟩
  have : CompactSpace {x : c.total | f x = b} :=
    isCompact_iff_compactSpace.mp
      (isClosed_singleton.preimage f.contMDiff.continuous).isCompact
  have hlow : ∀ x : {x : c.total | f x = b}, ∃ v : V, c.lower v = ℓ x.1 := fun x =>
    (f.eq_zero_iff _).mp (hℓ0 _ x.2.le)
  choose ψ hψ using hlow
  have hψc : Continuous ψ := by
    refine c.lower_isSmoothEmbedding.isEmbedding.continuous_iff.mpr ?_
    have e : c.lower ∘ ψ = fun x : {x : c.total | f x = b} => ℓ x.1 := funext hψ
    rw [e]
    exact hℓc.comp_continuous continuous_subtype_val fun x => le_of_eq x.2
  have hψb : Bijective ψ := by
    constructor
    · intro x y h
      refine Subtype.ext (hinj _ _ x.2 y.2 ?_)
      rw [← hψ, ← hψ, h]
    · intro v
      obtain ⟨x, hx, h⟩ := hsurj (c.lower v) ((f.eq_zero_iff _).mpr (mem_range_self v))
      refine ⟨⟨x, hx⟩, c.lower_isSmoothEmbedding.isEmbedding.injective ?_⟩
      rw [hψ]
      exact h
  set Ψ : {x : c.total | f x = b} ≃ₜ V :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb) hψc with hΨ
  set bd := (manifoldModel (k + 1)).boundary V with hbd
  have hbdv : ∀ x : {x : c.total | f x = b}, ψ x ∈ bd ↔ x.1 ∈ range c.side := by
    intro x
    constructor
    · intro h
      rw [hbd, ← c.boundary₀.range_eq] at h
      obtain ⟨β, hβ⟩ := h
      set t : unitInterval := ⟨b, hb0.le, hb1.le⟩ with ht
      have hz : f (c.side (β, t)) = b := f.apply_side β t
      have h1 : ℓ x.1 = ℓ (c.side (β, t)) := by
        rw [hside β t rfl, c.side_zero, ← hψ, hβ]
      exact ⟨(β, t), (hinj _ _ x.2 hz h1).symm⟩
    · rintro ⟨⟨β, t⟩, h⟩
      have ht : (t : ℝ) = b := by
        rw [← f.apply_side β t, h]
        exact x.2
      have h1 : c.lower (ψ x) = c.lower (c.boundary₀ β) := by
        rw [hψ, ← h, hside β t ht, c.side_zero]
      rw [c.lower_isSmoothEmbedding.isEmbedding.injective h1, hbd, ← c.boundary₀.range_eq]
      exact mem_range_self β
  set Θ : levelSet f b ≃ₜ (bdᶜ : Set V) :=
    { toFun := fun x => ⟨ψ ⟨x.1, x.2.1⟩, fun h => x.2.2 ((hbdv _).mp h)⟩
      invFun := fun v => ⟨(Ψ.symm v.1).1, (Ψ.symm v.1).2, fun h => by
        have h1 : ψ (Ψ.symm v.1) = v.1 := Ψ.apply_symm_apply v.1
        exact v.2 (h1 ▸ (hbdv _).mpr h)⟩
      left_inv := fun x => Subtype.ext (by
        change (Ψ.symm (Ψ ⟨x.1, x.2.1⟩)).1 = x.1
        rw [Ψ.symm_apply_apply])
      right_inv := fun v => Subtype.ext (by
        change Ψ (Ψ.symm v.1) = v.1
        rw [Ψ.apply_symm_apply])
      continuous_toFun := (hψc.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp
        (Ψ.symm.continuous.comp continuous_subtype_val)).subtype_mk _ } with hΘ
  have hbdc : IsClosed bd :=
    (manifoldModel (k + 1)).isClosed_boundary (M := V) (n := ∞) (by simp)
  have hthin : ∀ x ∈ bd, IsThinAt bd x := fun x hx => isThinAt_boundary hx
  have hne : (bdᶜ : Set V).Nonempty := by
    obtain ⟨v⟩ : Nonempty V := hVpc.nonempty
    by_cases hv : v ∈ bd
    · obtain ⟨U, -, -, -, -, hU⟩ := hthin v hv univ univ_mem
      obtain ⟨w, -, hw⟩ := hU.nonempty
      exact ⟨w, hw⟩
    · exact ⟨v, hv⟩
  have hbdpc : PathConnectedSpace (bdᶜ : Set V) := by
    refine ⟨hne.to_subtype, fun x y => ?_⟩
    obtain ⟨r, hr, -⟩ := exists_path_disjoint hbdc (fun z hz => (hthin z hz).isSliceAt)
      (PathConnectedSpace.somePath x.1 y.1) x.2 y.2
    exact ⟨⟨⟨fun t => ⟨r t, hr t⟩, r.continuous.subtype_mk _⟩, Subtype.ext r.source,
      Subtype.ext r.target⟩⟩
  have hlc : Continuous c.lower := c.lower_isSmoothEmbedding.isEmbedding.continuous
  set L : C(V, c.total) := ⟨c.lower, hlc⟩ with hL
  have h1 := (hlr.comp (reflects_of_isThinAt hbdc hthin)).comp (reflects_homeomorph Θ)
  let H : ContinuousMap.Homotopy
      ((L.comp (⟨Subtype.val, continuous_subtype_val⟩ : C((bdᶜ : Set V), V))).comp
        (Θ : C(levelSet f b, (bdᶜ : Set V)))) (valMap (levelSet f b)) :=
    { toFun := fun z => if (z.1 : ℝ) = 0 then ℓ z.2.1 else flow ξ (Real.log z.1) z.2.1
      continuous_toFun := hHc.comp_continuous (f := fun z : unitInterval × levelSet f b =>
        ((z.1 : ℝ), z.2.1)) ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
        fun z => ⟨z.1.2, le_of_eq z.2.2.1⟩
      map_zero_left := fun x => by
        refine (ite_eq_left rfl).trans ?_
        exact (hψ ⟨x.1, x.2.1⟩).symm
      map_one_left := fun x => by
        refine (ite_eq_right one_ne_zero).trans ?_
        change flow ξ (Real.log 1) x.1 = x.1
        rw [Real.log_one, flow_zero] }
  refine ⟨Θ.symm.surjective.pathConnectedSpace Θ.symm.continuous, h1.of_homotopy H,
    fun x y p => ?_⟩
  set v : V := (Θ x).1 with hv
  set w : V := (Θ y).1 with hw
  let p' : Path (L v) (L w) := (H.evalAt x).trans (p.trans (H.evalAt y).symm)
  obtain ⟨β⟩ := PathConnectedSpace.joined v w
  let o : Path (L v) (L v) := p'.trans (β.map hlc).symm
  obtain ⟨g, hg⟩ := hls v (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk o))
  obtain ⟨α₀, hα₀⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  have h₁ : (α₀.map hlc).Homotopic o := by
    have hg' : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α₀) := by
      rw [hα₀]
    rw [hg'] at hg
    exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath hg)
  have h₂ : ((α₀.trans β).map hlc).Homotopic p' := by
    rw [Path.map_trans]
    refine Path.Homotopic.Quotient.eq.mp ?_
    have h := Path.Homotopic.Quotient.eq.mpr h₁
    rw [Path.Homotopic.Quotient.mk_trans, h]
    simp only [o, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  obtain ⟨r, hr, hrh⟩ := exists_path_disjoint hbdc (fun z hz => (hthin z hz).isSliceAt)
    (α₀.trans β) (Θ x).2 (Θ y).2
  let r' : Path (Θ x) (Θ y) := ⟨⟨fun t => ⟨r t, hr t⟩, r.continuous.subtype_mk _⟩,
    Subtype.ext r.source, Subtype.ext r.target⟩
  let qq : Path x y := (r'.map Θ.symm.continuous).cast (Θ.symm_apply_apply x).symm
    (Θ.symm_apply_apply y).symm
  refine ⟨qq, ?_⟩
  have h₃ := Path.Homotopic.map_trans_evalAt H qq
  have e₄ : qq.map ((L.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C((bdᶜ : Set V), V))).comp (Θ : C(levelSet f b, (bdᶜ : Set V)))).continuous =
      r.map hlc := by
    refine Path.ext (funext fun t => ?_)
    exact congrArg (fun z : (bdᶜ : Set V) => c.lower z.1) (Θ.apply_symm_apply (r' t))
  rw [e₄] at h₃
  exact homotopic_of_square (H.evalAt x) (H.evalAt y) (r.map hlc) p _ h₃ ((hrh.map L).trans h₂)

include ξ in
omit ξ in
theorem exists_lower_data (hc : c.IsHCobordism) [ConnectedSpace c.total] :
    PathConnectedSpace V ∧
      Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ ∧
        ∀ v : V, Surjective (FundamentalGroup.map
          ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v) := by
  obtain ⟨e, he⟩ := hc.lower
  have : PathConnectedSpace c.total := pathConnectedSpace_total
  have hVpc : PathConnectedSpace V := by
    have : Nonempty V := ⟨e.invFun (Classical.arbitrary c.total)⟩
    refine ⟨this, fun x y => ?_⟩
    obtain ⟨H⟩ := e.left_inv
    have h1 : ∀ z : V, Joined (e.invFun (e.toFun z)) z := fun z => ⟨H.evalAt z⟩
    have h2 : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun y)) :=
      (PathConnectedSpace.joined (e.toFun x) (e.toFun y)).map e.invFun.continuous
    exact (h1 x).symm.trans (h2.trans (h1 y))
  have e1 : (⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ : C(V, c.total)) =
      e.toFun := ContinuousMap.ext fun x => (congrFun he x).symm
  refine ⟨hVpc, ?_, fun v => ?_⟩
  · rw [e1]
    refine reflects_of_isInducing_of_comp (g := e.invFun) ?_
    obtain ⟨H⟩ := e.left_inv
    have hid : Reflects (ContinuousMap.id V) := fun x p hp => by simpa using hp
    exact hid.of_homotopy H.symm
  · rw [e1]
    exact (bijective_fundamentalGroup_map_of_homotopyEquiv e v).2

def preimageValHomeomorph {X : Type*} [TopologicalSpace X] (A D : Set X) :
    (Subtype.val ⁻¹' D : Set A) ≃ₜ (A ∩ D : Set X) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem remove_thin {X : Type*} [TopologicalSpace X] {A D : Set X} (hD : IsOpen D)
    [PathConnectedSpace A] (h : Reflects (valMap A))
    (hthin : ∀ x : A, x.1 ∉ D → IsThinAt {y : A | y.1 ∉ D} x) :
    PathConnectedSpace (A ∩ D : Set X) ∧ Reflects (valMap (A ∩ D)) := by
  set S : Set A := {y : A | y.1 ∉ D} with hS
  have hSc : IsClosed S := hD.isClosed_compl.preimage continuous_subtype_val
  have e : (Sᶜ : Set A) = Subtype.val ⁻¹' D := by
    ext y
    exact not_not
  have hne : (Sᶜ : Set A).Nonempty := by
    obtain ⟨x⟩ : Nonempty A := PathConnectedSpace.nonempty
    by_cases hx : x ∈ S
    · obtain ⟨U, -, -, -, -, hU⟩ := hthin x hx univ univ_mem
      obtain ⟨w, -, hw⟩ := hU.nonempty
      exact ⟨w, hw⟩
    · exact ⟨x, hx⟩
  have hpc : PathConnectedSpace (Sᶜ : Set A) := by
    refine ⟨hne.to_subtype, fun x y => ?_⟩
    obtain ⟨r, hr, -⟩ := exists_path_disjoint hSc (fun z hz => (hthin z hz).isSliceAt)
      (PathConnectedSpace.somePath x.1 y.1) x.2 y.2
    exact ⟨⟨⟨fun t => ⟨r t, hr t⟩, r.continuous.subtype_mk _⟩, Subtype.ext r.source,
      Subtype.ext r.target⟩⟩
  have h1 := h.comp (reflects_of_isThinAt hSc hthin)
  set j : (A ∩ D : Set X) ≃ₜ (Sᶜ : Set A) :=
    (preimageValHomeomorph A D).symm.trans (Homeomorph.setCongr e.symm)
  exact ⟨j.symm.surjective.pathConnectedSpace j.symm.continuous,
    h1.comp (reflects_homeomorph j)⟩

theorem add_slice {X : Type*} [TopologicalSpace X] {A D : Set X} (hD : IsOpen D)
    [PathConnectedSpace (A ∩ D : Set X)] (h : Reflects (valMap (A ∩ D)))
    (hslice : ∀ x : A, x.1 ∉ D → IsSliceAt {y : A | y.1 ∉ D} x) :
    PathConnectedSpace A ∧ Reflects (valMap A) := by
  set S : Set A := {y : A | y.1 ∉ D} with hS
  have hSc : IsClosed S := hD.isClosed_compl.preimage continuous_subtype_val
  obtain ⟨a0⟩ : Nonempty (A ∩ D : Set X) := PathConnectedSpace.nonempty
  set a : A := ⟨a0.1, a0.2.1⟩ with ha
  have haS : a ∉ S := fun h' => h' a0.2.2
  have hD' : ∀ y : A, y ∉ S → y.1 ∈ D := fun y hy => not_not.mp hy
  have hj : ∀ y : A, Joined y a := by
    have h1 : ∀ y : A, y ∉ S → Joined y a := by
      intro y hy
      have h2 : Joined (⟨y.1, y.2, hD' y hy⟩ : (A ∩ D : Set X)) a0 := PathConnectedSpace.joined _ _
      exact h2.map (continuous_inclusion (inter_subset_left : A ∩ D ⊆ A))
    intro y
    by_cases hy : y ∈ S
    · obtain ⟨U, -, hyU, -, hU, hUS⟩ := hslice y hy univ univ_mem
      obtain ⟨z, hz, hzS⟩ := hUS.nonempty
      exact (hU.isPathConnected.joinedIn y hyU z hz).joined.trans (h1 z hzS)
    · exact h1 y hy
  have hpc : PathConnectedSpace A := ⟨⟨a⟩, fun x y => (hj x).trans (hj y).symm⟩
  refine ⟨hpc, fun x p hp => ?_⟩
  obtain ⟨γ⟩ := hj x
  set q : Path a a := γ.symm.trans (p.trans γ) with hq
  obtain ⟨r, hr, hrq⟩ := exists_path_disjoint hSc hslice q haS haS
  set r' : Path a0 a0 :=
    { toFun := fun t => ⟨(r t).1, (r t).2, hD' _ (hr t)⟩
      continuous_toFun := (continuous_subtype_val.comp r.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : A => z.1) r.source)
      target' := Subtype.ext (congrArg (fun z : A => z.1) r.target) } with hr'
  have hqnull : (q.map (valMap A).continuous).Homotopic (Path.refl (a.1)) := by
    refine Path.Homotopic.Quotient.eq.mp ?_
    have h1 := Path.Homotopic.Quotient.eq.mpr hp
    rw [hq, Path.map_trans, Path.map_trans, ← Path.map_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at h1 ⊢
    rw [h1, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]
    rfl
  have hrnull : r'.Homotopic (Path.refl a0) := by
    refine h a0 r' ?_
    have e : r'.map (valMap (A ∩ D)).continuous = r.map (valMap A).continuous := by
      ext t
      rfl
    rw [e]
    exact (hrq.map (valMap A)).trans hqnull
  have hqr : q.Homotopic (Path.refl a) := by
    refine hrq.symm.trans ?_
    have h1 := hrnull.map ⟨_, continuous_inclusion (inter_subset_left : A ∩ D ⊆ A)⟩
    have e1 : r'.map (continuous_inclusion (inter_subset_left : A ∩ D ⊆ A)) = r := by
      ext t
      rfl
    have e2 : (Path.refl a0).map (continuous_inclusion (inter_subset_left : A ∩ D ⊆ A)) =
        Path.refl a := by
      ext t
      rfl
    rw [← e1, ← e2]
    exact h1
  refine Path.Homotopic.Quotient.eq.mp ?_
  have h1 := Path.Homotopic.Quotient.eq.mpr hqr
  rw [hq] at h1
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h1 ⊢
  have h2 := congrArg (fun z => (Path.Homotopic.Quotient.mk γ).trans
    (z.trans (Path.Homotopic.Quotient.mk γ).symm)) h1
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ)
      (Path.Homotopic.Quotient.mk γ).symm] using h2

def IsGoodLevel (b t : ℝ) : Prop :=
  PathConnectedSpace (levelSet f t) ∧ Reflects (valMap (levelSet f t)) ∧
    PathConnectedSpace (levelSet f t ∩ levelDomain ξ b : Set c.total) ∧
      Reflects (valMap (levelSet f t ∩ levelDomain ξ b))

theorem isGoodLevel_base [PathConnectedSpace V]
    (hl : ∀ v : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ v)) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hb : ∀ p ∈ f.criticalPoints, b < f p) : IsGoodLevel ξ b b := by
  have hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ := by
    intro v p hp
    have h1 := (injective_iff_map_eq_one _).1 (hl v).1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hp))
    exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h1)
  obtain ⟨h1, h2, -⟩ := base_level_of_fundamentalGroup ξ hlr (fun v => (hl v).2) hb0 hb1 hb
  have e : levelSet f b ∩ levelDomain ξ b = levelSet f b :=
    inter_eq_left.2 fun x hx => mem_levelDomain_of_mem_levelSet ξ ⟨hb0, hb1⟩ hx
  refine ⟨h1, h2, ?_, ?_⟩ <;> rw [e] <;> assumption

theorem isGoodLevel_step {b t v t' : ℝ} {d m : ℕ} (hn : d + 1 + m = k + 2) (hm : 3 ≤ m)
    (hd : 1 ≤ d) (hb0 : 0 < b) (hbt : b ≤ t) (htv : t < v) (hvt : v < t') (ht1 : t' < 1)
    (hb : ∀ p ∈ f.criticalPoints, b < f p)
    (hcrit : ∀ p ∈ f.criticalPoints, f p ∈ Icc t t' → f p = v)
    (hidx : ∀ p ∈ f.criticalPoints, f p = v → p ∈ ξ.criticalOfIndex (d + 1))
    (h : IsGoodLevel ξ b t) : IsGoodLevel ξ b t' := by
  obtain ⟨hpc, hr, hpcb, hrb⟩ := h
  have ht0 : 0 < t := hb0.trans_le hbt
  have htreg : IsRegularLevel f t := fun p hp h => by
    have := hcrit p hp (by rw [h]; exact left_mem_Icc.mpr (htv.trans hvt).le)
    linarith
  have ht'reg : IsRegularLevel f t' := fun p hp h => by
    have := hcrit p hp (by rw [h]; exact right_mem_Icc.mpr (htv.trans hvt).le)
    linarith
  have hbreg : IsRegularLevel f b := fun p hp h => (hb p hp).ne' h
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht0, (htv.trans hvt).trans ht1⟩
  have ht'01 : t' ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans (htv.trans hvt), ht1⟩
  have hDt : IsOpen (levelDomain ξ t) := isOpen_levelDomain htreg
  have hDt' : IsOpen (levelDomain ξ t') := isOpen_levelDomain ht'reg
  have hDb : IsOpen (levelDomain ξ b) := isOpen_levelDomain hbreg
  have htriv : ∀ (τ : ℝ) (y : c.total), flow ξ τ y ∈ (univ : Set c.total) ↔ y ∈ univ :=
    fun _ _ => Iff.rfl
  have hDbflow : ∀ (τ : ℝ) (y : c.total), flow ξ τ y ∈ levelDomain ξ b ↔ y ∈ levelDomain ξ b :=
    fun τ y => flow_mem_levelDomain_iff ξ b τ y
  have hthin : ∀ x : levelSet f t, x.1 ∉ levelDomain ξ t' →
      IsThinAt {y : levelSet f t | y.1 ∉ levelDomain ξ t'} x := fun x hx =>
    (thin_slice_level ξ hn ht0 htv hvt ht1 hcrit hidx x hx).1 hm
  have hA := remove_thin (A := levelSet f t) hDt' hr hthin
  have hAt : PathConnectedSpace (levelSet f t' ∩ levelDomain ξ t : Set c.total) ∧
      Reflects (valMap (levelSet f t' ∩ levelDomain ξ t)) := by
    have := hA.1
    have h1 := reflects_push ξ htreg ht01 ht'reg ht'01 univ htriv (by
      rw [inter_univ]
      exact hA.2)
    set P := pushHomeomorph ξ htreg ht01 ht'reg ht'01 univ htriv
    have : PathConnectedSpace
        (levelSet f t ∩ levelDomain ξ t' ∩ univ : Set c.total) := by
      rw [inter_univ]
      exact hA.1
    have h2 := P.symm.surjective.pathConnectedSpace P.symm.continuous
    rw [inter_univ] at h1 h2
    exact ⟨h2, h1⟩
  have := hAt.1
  have hB := add_slice (A := levelSet f t') hDt hAt.2 fun x hx =>
    slice_level_above ξ (d := m - 1) (m := d + 1) (by omega) ht0 htv hvt ht1 hcrit hidx (by omega) x hx
  have hsub : (levelSet f t ∩ levelDomain ξ b : Set c.total) ⊆ levelSet f t := inter_subset_left
  have hie : IsOpenEmbedding (inclusion hsub) :=
    isOpenEmbedding_inclusion_of_isOpen hDb rfl hsub
  have hthinb : ∀ x : (levelSet f t ∩ levelDomain ξ b : Set c.total), x.1 ∉ levelDomain ξ t' →
      IsThinAt {y : (levelSet f t ∩ levelDomain ξ b : Set c.total) | y.1 ∉ levelDomain ξ t'} x :=
    fun x hx => IsThinAt.preimage hie (x := x) (hthin (inclusion hsub x) hx)
  have hC := remove_thin (A := (levelSet f t ∩ levelDomain ξ b : Set c.total)) hDt' hrb hthinb
  have e1 : (levelSet f t ∩ levelDomain ξ b ∩ levelDomain ξ t' : Set c.total) =
      levelSet f t ∩ levelDomain ξ t' ∩ levelDomain ξ b := inter_right_comm _ _ _
  have e2 : (levelSet f t' ∩ levelDomain ξ t ∩ levelDomain ξ b : Set c.total) =
      levelSet f t' ∩ levelDomain ξ b := by
    ext x
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    obtain ⟨hx01, u, hu⟩ := h.2
    refine ⟨hx01, ?_⟩
    have hmono := monotone_value_flow ξ x
    have h0 : f (flow ξ 0 x) = t' := by rw [flow_zero]; exact h.1.1
    have hu0 : u ≤ 0 := by
      by_contra hc
      have := hmono (not_le.mp hc).le
      simp only [h0, hu] at this
      linarith
    obtain ⟨w, -, hw⟩ := intermediate_value_Icc hu0
      (f.contMDiff.continuous.comp (continuous_flow_time ξ x)).continuousOn
      (show t ∈ Icc (f (flow ξ u x)) (f (flow ξ 0 x)) by
        rw [hu, h0]
        exact ⟨hbt, (htv.trans hvt).le⟩)
    exact ⟨w, hw⟩
  rw [e1] at hC
  have hE : PathConnectedSpace (levelSet f t' ∩ levelDomain ξ b : Set c.total) ∧
      Reflects (valMap (levelSet f t' ∩ levelDomain ξ b)) := by
    have := hC.1
    have h1 := reflects_push ξ htreg ht01 ht'reg ht'01 _ hDbflow hC.2
    set P := pushHomeomorph ξ htreg ht01 ht'reg ht'01 _ hDbflow
    have h2 := P.symm.surjective.pathConnectedSpace P.symm.continuous
    rw [e2] at h1 h2
    exact ⟨h2, h1⟩
  exact ⟨hB.1, hB.2, hE.1, hE.2⟩

theorem isGoodLevel_of_le [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) [ConnectedSpace c.total] {b a : ℝ} {d m : ℕ}
    (hn : d + 1 + m = k + 2) (hm : 3 ≤ m) (hd : 1 ≤ d) (hb0 : 0 < b) (ha1 : a < 1)
    (hb : ∀ p ∈ f.criticalPoints, b < f p)
    (hidx : ∀ p ∈ f.criticalPoints, f p ≤ a → p ∈ ξ.criticalOfIndex (d + 1)) :
    ∀ t, b ≤ t → t ≤ a → IsRegularLevel f t → IsGoodLevel ξ b t := by
  classical
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  set C : Finset ℝ := hfin.toFinset.image f with hC
  have hmemC : ∀ p ∈ f.criticalPoints, f p ∈ C := fun p hp =>
    Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hp)
  have hCb : ∀ y ∈ C, b < y := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact hb p (hfin.mem_toFinset.mp hp)
  intro t
  induction hcard : (C.filter (· < t)).card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    intro hbt hta htreg
    have hbase : b < 1 → IsGoodLevel ξ b b := by
      intro hb1
      have h := base_level_of_fundamentalGroup ξ hlr hls hb0 hb1 hb
      have e : (levelSet f b ∩ levelDomain ξ b : Set c.total) = levelSet f b :=
        inter_eq_left.mpr fun x hx => mem_levelDomain_of_mem_levelSet ξ ⟨hb0, hb1⟩ hx
      refine ⟨h.1, h.2.1, ?_⟩
      rw [e]
      exact ⟨h.1, h.2.1⟩
    have hb1 : b < 1 := (hbt.trans hta).trans_lt ha1
    by_cases hne : (C.filter (· < t)).Nonempty
    swap
    · have hnone : ∀ p ∈ f.criticalPoints, f p ≤ t → False := by
        intro p hp h
        refine hne ⟨f p, Finset.mem_filter.mpr ⟨hmemC p hp, lt_of_le_of_ne h (htreg p hp)⟩⟩
      rcases hbt.eq_or_lt with rfl | hlt
      · exact hbase hb1
      exact isGoodLevel_step ξ (v := (b + t) / 2) hn hm hd hb0 le_rfl (by linarith) (by linarith)
        (hta.trans_lt ha1) hb (fun p hp h => (hnone p hp h.2).elim)
        (fun p hp h => (hnone p hp (by linarith)).elim) (hbase hb1)
    set v := (C.filter (· < t)).max' hne with hv
    have hvmem := Finset.mem_filter.mp ((C.filter (· < t)).max'_mem hne)
    have hvC : v ∈ C := hvmem.1
    have hvt : v < t := hvmem.2
    set T : Finset ℝ := insert b (C.filter (· < v)) with hT
    have hTne : T.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
    set w := T.max' hTne with hw
    have hwv : w < v := by
      rw [hw, Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hCb v hvC
      · exact (Finset.mem_filter.mp hy).2
    have hbw : b ≤ w := T.le_max' b (Finset.mem_insert_self _ _)
    set t0 := (w + v) / 2 with ht0
    have ht0v : t0 < v := by linarith
    have hwt0 : w < t0 := by linarith
    have hbelow : ∀ y ∈ C, y < v → y < t0 := fun y hy h =>
      (T.le_max' y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy, h⟩))).trans_lt hwt0
    have ht0reg : IsRegularLevel f t0 := fun p hp h => by
      have := hbelow (f p) (hmemC p hp) (h ▸ ht0v)
      linarith
    have hlt : (C.filter (· < t0)).card < n := by
      rw [← hcard]
      refine Finset.card_lt_card ⟨fun y hy => ?_, fun h => ?_⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨h1, h2.trans (ht0v.trans hvt)⟩
      · have := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hvC, hvt⟩))).2
        linarith
    have hgood := ih _ hlt t0 rfl (by linarith) (by linarith) ht0reg
    refine isGoodLevel_step ξ (v := v) hn hm hd hb0 (by linarith) ht0v hvt (hta.trans_lt ha1) hb
      (fun p hp h => ?_) (fun p hp h => hidx p hp (by linarith)) hgood
    have h1 : f p < t := lt_of_le_of_ne h.2 (htreg p hp)
    have h2 : f p ≤ v :=
      (C.filter (· < t)).le_max' _ (Finset.mem_filter.mpr ⟨hmemC p hp, h1⟩)
    refine le_antisymm h2 (not_lt.mp fun h3 => ?_)
    have := hbelow (f p) (hmemC p hp) h3
    linarith [h.1]

theorem exists_isGoodLevel {q s α β : ℕ} {x : c.total} (m : Marking ξ q s α β x)
    [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) [ConnectedSpace c.total]
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) :
    ∃ b : ℝ, 0 < b ∧ b < m.value ∧ (∀ p ∈ f.criticalPoints, b < f p) ∧
      IsGoodLevel ξ b m.value := by
  classical
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  set T : Finset ℝ := insert m.value (hfin.toFinset.image f) with hT
  have hTne : T.Nonempty := ⟨m.value, Finset.mem_insert_self _ _⟩
  set w := T.min' hTne with hw
  have hw0 : 0 < w := by
    rw [hw, Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact m.value_pos
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_Ioo_of_mem_criticalPoints (f := f) (hfin.mem_toFinset.mp hp)).1
  have hwa : w ≤ m.value := T.min'_le _ (Finset.mem_insert_self _ _)
  have hb : ∀ p ∈ f.criticalPoints, w / 2 < f p := fun p hp => by
    have : w ≤ f p := T.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (hfin.mem_toFinset.mpr hp)))
    linarith
  have hareg : IsRegularLevel f m.value := by
    intro p hp h
    rw [hcrit] at hp
    rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact (m.apply_low_lt j).ne h
    · exact (m.lt_apply_high i).ne' h
  have hdim := m.dim_eq
  refine ⟨w / 2, by linarith, by linarith, hb,
    isGoodLevel_of_le ξ hlr hls (d := q + 1) (m := s + 4) (by omega) (by omega) (by omega)
      (by linarith) m.value_lt_one hb (fun p hp h => ?_) m.value (by linarith) le_rfl hareg⟩
  rw [hcrit] at hp
  rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · exact m.range_low ▸ mem_range_self j
  · exact absurd (m.lt_apply_high i) (not_lt.mpr h)

def levelInteriorHomeomorph {q s α β : ℕ} {x : c.total} (m : Marking ξ q s α β x)
    (hareg : IsRegularLevel f m.value) :
    ManifoldInterior (manifoldModel (k + 1)) m.level.manifold ≃ₜ levelSet f m.value := by
  have ha : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hmem : ∀ y : ManifoldInterior (manifoldModel (k + 1)) m.level.manifold,
      m.level.incl y.val ∈ levelSet f m.value := fun y => by
    refine ⟨?_, (isInteriorPoint_level_iff ha hareg ξ m.level _).mp y.val_mem⟩
    have h : m.level.incl y.val ∈ f ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self _
    exact h
  have hbij : Bijective fun y => (⟨_, hmem y⟩ : levelSet f m.value) := by
    constructor
    · intro y z h
      exact ManifoldInterior.val_injective
        (m.level.isSmoothEmbedding.isEmbedding.injective (congrArg Subtype.val h))
    · rintro ⟨w, hw⟩
      obtain ⟨y, hy⟩ : w ∈ range m.level.incl := by
        rw [m.level.range_eq]
        exact hw.1
      have hint : y ∈ (manifoldModel (k + 1)).interior m.level.manifold :=
        (isInteriorPoint_level_iff ha hareg ξ m.level _).mpr (hy ▸ hw.2)
      exact ⟨ManifoldInterior.mk y hint, Subtype.ext hy⟩
  have hemb : IsEmbedding fun y => (⟨_, hmem y⟩ : levelSet f m.value) :=
    (m.level.isSmoothEmbedding.isEmbedding.comp
      ManifoldInterior.isOpenEmbedding_val.isEmbedding).codRestrict _ hmem
  exact hemb.toHomeomorphOfSurjective hbij.2

theorem regular_value {q s α β : ℕ} {x : c.total} (m : Marking ξ q s α β x)
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) : IsRegularLevel f m.value := by
  intro p hp h
  rw [hcrit] at hp
  rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · exact (m.apply_low_lt j).ne h
  · exact (m.lt_apply_high i).ne' h

theorem pathConnectedSpace_interior {q s α β : ℕ} {x : c.total} (m : Marking ξ q s α β x)
    [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) [ConnectedSpace c.total]
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) :
    PathConnectedSpace (ManifoldInterior (manifoldModel (k + 1)) m.level.manifold) := by
  obtain ⟨b, -, -, -, h⟩ := exists_isGoodLevel ξ m hlr hls hcrit
  have := h.1
  set e := levelInteriorHomeomorph ξ m (regular_value ξ m hcrit)
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

theorem reflects_interior {q s α β : ℕ} {x : c.total} (m : Marking ξ q s α β x)
    [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) [ConnectedSpace c.total]
    (hcrit : f.criticalPoints = range m.low ∪ range m.high)
    (j : C(ManifoldInterior (manifoldModel (k + 1)) m.level.manifold, c.total))
    (hj : ∀ y, j y = m.level.incl y.val) : Reflects j := by
  obtain ⟨b, -, -, -, h⟩ := exists_isGoodLevel ξ m hlr hls hcrit
  set e := levelInteriorHomeomorph ξ m (regular_value ξ m hcrit)
  have e1 : j = (valMap (levelSet f m.value)).comp (e : C(_, _)) :=
    ContinuousMap.ext fun y => hj y
  rw [e1]
  exact h.2.1.comp (reflects_homeomorph e)

theorem reflects_compl_belt {q s α β : ℕ} {x : c.total} (m : Marking ξ q s α β x)
    [PathConnectedSpace V]
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v)) [ConnectedSpace c.total]
    (hcrit : f.criticalPoints = range m.low ∪ range m.high)
    (A : Set (ManifoldInterior (manifoldModel (k + 1)) m.level.manifold))
    (hA : ∀ y, y ∈ A ↔ ∃ j, y.val ∈ range (m.belt j)) :
    Reflects (⟨Subtype.val, continuous_subtype_val⟩ :
      C((Aᶜ : Set (ManifoldInterior (manifoldModel (k + 1)) m.level.manifold)),
        ManifoldInterior (manifoldModel (k + 1)) m.level.manifold)) := by
  obtain ⟨b, hb0, hba, hb, h⟩ := exists_isGoodLevel ξ m hlr hls hcrit
  have hareg := regular_value ξ m hcrit
  set e := levelInteriorHomeomorph ξ m hareg with he
  have hbreg : IsRegularLevel f b := fun p hp h => (hb p hp).ne' h
  have hb01 : b ∈ Ioo (0 : ℝ) 1 := ⟨hb0, hba.trans m.value_lt_one⟩
  have ha01 : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hiff : ∀ y, y ∈ A ↔ (e y).1 ∉ levelDomain ξ b := by
    intro y
    have hy : f (e y).1 = m.value := (e y).2.1
    rw [hA, notMem_levelDomain_iff_right ξ hbreg hb01 hareg ha01 hba hy]
    have hbelt : ∀ j, y.val ∈ range (m.belt j) ↔ (e y).1 ∈ ξ.rightHandSet (m.low j) := by
      intro j
      rw [m.range_belt]
      rfl
    constructor
    · rintro ⟨j, hj⟩
      have hp : m.low j ∈ f.criticalPoints := by
        rw [hcrit]
        exact Or.inl (mem_range_self j)
      exact ⟨m.low j, hp, hb _ hp, m.apply_low_lt j, (hbelt j).mp hj⟩
    · rintro ⟨p, hp, -, hpv, hyp⟩
      rw [hcrit] at hp
      rcases hp with ⟨j, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨j, (hbelt j).mpr hyp⟩
      · exact absurd (m.lt_apply_high i) (not_lt.mpr hpv.le)
  have himg : ∀ y : (Aᶜ : Set (ManifoldInterior (manifoldModel (k + 1)) m.level.manifold)),
      (e y.1).1 ∈ levelSet f m.value ∩ levelDomain ξ b := fun y =>
    ⟨(e y.1).2, not_not.mp fun h' => y.2 ((hiff _).mpr h')⟩
  set g : C((Aᶜ : Set (ManifoldInterior (manifoldModel (k + 1)) m.level.manifold)),
      (levelSet f m.value ∩ levelDomain ξ b : Set c.total)) :=
    ⟨fun y => ⟨(e y.1).1, himg y⟩, (continuous_subtype_val.comp
      (e.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hg : Reflects g := by
    refine reflects_of_leftInverse (g := ⟨fun z => ⟨e.symm ⟨z.1, z.2.1⟩, fun h' => ?_⟩,
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩) fun y => ?_
    · have h1 := (hiff _).mp h'
      rw [e.apply_symm_apply] at h1
      exact h1 z.2.2
    · exact Subtype.ext (e.symm_apply_apply y.1)
  have h1 := h.2.2.2.comp hg
  refine reflects_of_isInducing_of_comp
    (g := (valMap (levelSet f m.value)).comp (e : C(_, _))) ?_
  exact h1

end Novikov.SmoothCobordism.LevelGroup
