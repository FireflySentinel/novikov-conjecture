module

public import Novikov.WallSurgery.Normal.Trace
public import Novikov.WallSurgery.Normal.Boundary

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

universe u v

open SmoothCobordism (closedModel cobordismModel CompactManifold BoundaryParametrization
  RelativeCobordism SurgeryTube Surgery HandleSphere openUnitBall handleCollar rimPoint
  norm_rimPoint_le handlePoint)

theorem SphereDatum.Homotopic.trans {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] {φ : C(M, X)} {q : ℕ} {α β γ : SphereDatum φ q} (h : α.Homotopic β)
    (h' : β.Homotopic γ) : α.Homotopic γ := by
  obtain ⟨S, D, hS₀, hS₁, hD₀, hD₁, hc⟩ := h
  obtain ⟨S', D', hS₀', hS₁', hD₀', hD₁', hc'⟩ := h'
  let FS : ContinuousMap.Homotopy α.sphere β.sphere :=
    { toFun := S
      continuous_toFun := S.continuous
      map_zero_left := hS₀
      map_one_left := hS₁ }
  let FS' : ContinuousMap.Homotopy β.sphere γ.sphere :=
    { toFun := S'
      continuous_toFun := S'.continuous
      map_zero_left := hS₀'
      map_one_left := hS₁' }
  let FD : ContinuousMap.Homotopy α.disc β.disc :=
    { toFun := D
      continuous_toFun := D.continuous
      map_zero_left := hD₀
      map_one_left := hD₁ }
  let FD' : ContinuousMap.Homotopy β.disc γ.disc :=
    { toFun := D'
      continuous_toFun := D'.continuous
      map_zero_left := hD₀'
      map_one_left := hD₁' }
  refine ⟨⟨FS.trans FS', (FS.trans FS').continuous⟩, ⟨FD.trans FD', (FD.trans FD').continuous⟩,
    fun z => (FS.trans FS').apply_zero z, fun z => (FS.trans FS').apply_one z,
    fun x => (FD.trans FD').apply_zero x, fun x => (FD.trans FD').apply_one x, fun t z => ?_⟩
  change (FD.trans FD') (t, sphereToBall z) = φ ((FS.trans FS') (t, z))
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hc _ z
  · exact hc' _ z

theorem exists_continuousMap_of_three {N A B C X : Type*} [TopologicalSpace N] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace X] {a : A → N} {b : B → N}
    {c : C → N} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hc : IsOpenEmbedding c)
    (h : range a ∪ range b ∪ range c = univ) {f : A → X} {g : B → X} {k : C → X}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (hab : ∀ x y, a x = b y → f x = g y) (hac : ∀ x z, a x = c z → f x = k z)
    (hbc : ∀ y z, b y = c z → g y = k z) :
    ∃ F : C(N, X), (∀ x, F (a x) = f x) ∧ (∀ y, F (b y) = g y) ∧ ∀ z, F (c z) = k z := by
  have key : ∀ n : N, ∃ w : X, (∀ x, a x = n → f x = w) ∧ (∀ y, b y = n → g y = w) ∧
      ∀ z, c z = n → k z = w := by
    intro n
    have hn : n ∈ range a ∪ range b ∪ range c := h ▸ mem_univ n
    rcases hn with (⟨x, rfl⟩ | ⟨y, rfl⟩) | ⟨z, rfl⟩
    · exact ⟨f x, fun _ e => by rw [ha.injective e], fun y e => (hab x y e.symm).symm,
        fun z e => (hac x z e.symm).symm⟩
    · exact ⟨g y, fun x e => hab x y e, fun _ e => by rw [hb.injective e],
        fun z e => (hbc y z e.symm).symm⟩
    · exact ⟨k z, fun x e => hac x z e, fun y e => hbc y z e, fun _ e => by rw [hc.injective e]⟩
  choose F hfa hfb hfc using key
  have Fa : ∀ x, F (a x) = f x := fun x => (hfa _ x rfl).symm
  have Fb : ∀ y, F (b y) = g y := fun y => (hfb _ y rfl).symm
  have Fc : ∀ z, F (c z) = k z := fun z => (hfc _ z rfl).symm
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun n => ?_⟩, Fa, Fb, Fc⟩
  have hn : n ∈ range a ∪ range b ∪ range c := h ▸ mem_univ n
  rcases hn with (⟨x, rfl⟩ | ⟨y, rfl⟩) | ⟨z, rfl⟩
  · rw [← ha.continuousAt_iff, show F ∘ a = f from funext Fa]
    exact hf.continuousAt
  · rw [← hb.continuousAt_iff, show F ∘ b = g from funext Fb]
    exact hg.continuousAt
  · rw [← hc.continuousAt_iff, show F ∘ c = k from funext Fc]
    exact hk.continuousAt

section Radial

variable {q : ℕ}

def ballRetract (x : EuclideanSpace ℝ (Fin q)) : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_one₀ h]
    exact le_max_right _ _⟩

theorem continuous_ballRetract :
    Continuous (ballRetract : EuclideanSpace ℝ (Fin q) → _) :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id) _

theorem ballRetract_of_norm_le {x : EuclideanSpace ℝ (Fin q)} (h : ‖x‖ ≤ 1) :
    (ballRetract x : EuclideanSpace ℝ (Fin q)) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left h, inv_one, one_smul]

def clampBack (t : unitInterval) : ℝ := collarBack (max (t : ℝ) (2 / 3))

theorem continuous_clampBack : Continuous clampBack := by
  have hm : Continuous fun t : unitInterval => max (t : ℝ) (2 / 3) :=
    continuous_subtype_val.max continuous_const
  refine (continuous_const.sub (continuous_const.mul hm)).div
    ((continuous_const.mul hm).sub continuous_const) fun t => ?_
  have := le_max_right (t : ℝ) (2 / 3)
  exact (by linarith : (0 : ℝ) < 2 * max (t : ℝ) (2 / 3) - 1).ne'

theorem clampBack_nonneg (t : unitInterval) : 0 ≤ clampBack t := by
  have h := le_max_right (t : ℝ) (2 / 3)
  have h₁ : max (t : ℝ) (2 / 3) ≤ 1 := max_le t.2.2 (by norm_num)
  exact div_nonneg (by linarith) (by linarith)

theorem clampBack_of_le (t : unitInterval) (h : (t : ℝ) ≤ 2 / 3) : clampBack t = 2 := by
  rw [clampBack, max_eq_right h, collarBack]
  norm_num

theorem clampBack_collarTime (r : ℝ) (hr : 0 ≤ r) (h : r ≤ 2) :
    clampBack (collarTime r hr) = r := by
  have h₁ : (2 : ℝ) / 3 ≤ collarTime r hr := by
    change (2 : ℝ) / 3 ≤ 1 - r / (2 * (1 + r))
    have : r / (2 * (1 + r)) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  rw [clampBack, max_eq_left h₁, collarBack_collarTime]

end Radial

section Map

variable {k q m : ℕ} {V : CompactManifold.{u} (manifoldModel (k + 1))} {X : Type v}
  [TopologicalSpace X] (φ : C(V, X)) (T : SurgeryTube V q m)
  (g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, X))

def modelRadius (v₀ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := √(v₀ ^ 2 + ‖v‖ ^ 2)

def tubeMap (s : HandleSphere q) (v : EuclideanSpace ℝ (Fin (m + 1))) (v₀ : ℝ) : X :=
  if modelRadius v₀ v ≤ 1 then g (ballRetract (modelRadius v₀ v • (s : EuclideanSpace ℝ (Fin q))))
  else φ (T.toFun (s, min (modelRadius v₀ v - 1) 1 • v))

variable {φ T g} (hg : ∀ z : HandleSphere q, g (sphereToBall z) = φ (T.toFun (z, 0)))

include hg in
theorem ball_sphere (s : HandleSphere q) :
    g (ballRetract (s : EuclideanSpace ℝ (Fin q))) = φ (T.toFun (s, 0)) := by
  rw [show ballRetract (s : EuclideanSpace ℝ (Fin q)) = sphereToBall s from
    Subtype.ext (ballRetract_of_norm_le (norm_coe_handleSphere s).le)]
  exact hg s

include hg in
theorem continuous_tubeMap {Y : Type*} [TopologicalSpace Y] {s : Y → HandleSphere q}
    {v : Y → EuclideanSpace ℝ (Fin (m + 1))} {v₀ : Y → ℝ} (hs : Continuous s) (hv : Continuous v)
    (h₀ : Continuous v₀) : Continuous fun y => tubeMap φ T g (s y) (v y) (v₀ y) := by
  have hr : Continuous fun y => modelRadius (v₀ y) (v y) :=
    ((h₀.pow 2).add (hv.norm.pow 2)).sqrt
  refine continuous_if_le hr continuous_const ?_ ?_ fun y hy => ?_
  · exact (g.continuous.comp (continuous_ballRetract.comp
      (hr.smul (continuous_subtype_val.comp hs)))).continuousOn
  · exact (φ.continuous.comp (T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (hs.prodMk (((hr.sub continuous_const).min continuous_const).smul hv)))).continuousOn
  · rw [hy, one_smul, sub_self, min_eq_left zero_le_one, zero_smul]
    exact ball_sphere hg (s y)

theorem tubeMap_of_two_le (s : HandleSphere q) (v : EuclideanSpace ℝ (Fin (m + 1))) (v₀ : ℝ)
    (h : 2 ≤ modelRadius v₀ v) : tubeMap φ T g s v v₀ = φ (T.toFun (s, v)) := by
  have h₁ : min (modelRadius v₀ v - 1) 1 = 1 := min_eq_right (by linarith)
  rw [tubeMap, ite_eq_right (by linarith : ¬modelRadius v₀ v ≤ 1), h₁, one_smul]

theorem abs_le_modelRadius (v₀ : ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    v₀ ≤ modelRadius v₀ v ∧ ‖v‖ ≤ modelRadius v₀ v :=
  ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖v‖]),
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg v₀])⟩

include hg in
theorem exists_cylinderMap : ∃ Ψ : C(V × unitInterval, X),
    (∀ s v t, Ψ (T.toFun (s, v), t) = tubeMap φ T g s v (clampBack t)) ∧
      ∀ y t, y ∉ range T.toFun → Ψ (y, t) = φ y := by
  classical
  have hT := T.isSmoothOpenEmbedding.isOpenEmbedding
  let Ψ : V × unitInterval → X := fun p =>
    if h : p.1 ∈ range T.toFun then
      tubeMap φ T g h.choose.1 h.choose.2 (clampBack p.2) else φ p.1
  have h₁ : ∀ s v t, Ψ (T.toFun (s, v), t) = tubeMap φ T g s v (clampBack t) := fun s v t => by
    have h : T.toFun (s, v) ∈ range T.toFun := mem_range_self _
    have e : h.choose = (s, v) := hT.injective h.choose_spec
    change dite _ _ _ = _
    rw [dite_eq_left h, e]
  have h₂ : ∀ y t, y ∉ range T.toFun → Ψ (y, t) = φ y := fun y t h => dite_eq_right h
  refine ⟨⟨Ψ, continuous_iff_continuousAt.2 fun p => ?_⟩, h₁, h₂⟩
  by_cases hp : p.1 ∈ range T.toFun
  · have hopen : IsOpenEmbedding (Prod.map T.toFun (id : unitInterval → unitInterval)) :=
      hT.prodMap .id
    obtain ⟨⟨s, v⟩, hsv⟩ := hp
    have hp' : p = Prod.map T.toFun id ((s, v), p.2) := Prod.ext hsv.symm rfl
    rw [hp', ← hopen.continuousAt_iff]
    have e : Ψ ∘ Prod.map T.toFun id = fun w => tubeMap φ T g w.1.1 w.1.2 (clampBack w.2) :=
      funext fun w => h₁ w.1.1 w.1.2 w.2
    rw [e]
    exact (continuous_tubeMap hg (continuous_fst.comp continuous_fst)
      (continuous_snd.comp continuous_fst) (continuous_clampBack.comp continuous_snd)).continuousAt
  · set K := T.toFun '' (univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 3) with hK
    have hKc : IsClosed K := ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      hT.continuous).isClosed
    have hpK : p.1 ∉ K := fun ⟨w, _, hw⟩ => hp ⟨w, hw⟩
    have hev : Ψ =ᶠ[𝓝 p] fun w => φ w.1 := by
      have : ∀ᶠ w : V × unitInterval in 𝓝 p, w.1 ∉ K :=
        continuous_fst.continuousAt.eventually (hKc.isOpen_compl.mem_nhds hpK)
      filter_upwards [this] with w hw
      by_cases hr : w.1 ∈ range T.toFun
      · obtain ⟨⟨s, v⟩, hsv⟩ := hr
        have hv : 3 < ‖v‖ := by
          by_contra hv
          exact hw ⟨(s, v), ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hv)⟩, hsv⟩
        have e : w = (T.toFun (s, v), w.2) := Prod.ext hsv.symm rfl
        conv_lhs => rw [e]
        rw [h₁, tubeMap_of_two_le, hsv]
        exact le_trans (by linarith) (abs_le_modelRadius _ _).2
      · exact h₂ _ _ hr
    exact (φ.continuous.comp continuous_fst).continuousAt.congr hev.symm

end Map

section Core

variable {q : ℕ}

def coreFactor (r : ℝ) : ℝ :=
  if r ≤ 1 / 2 then 1 else min (collarBack (max (5 / 6 * (2 - 2 * r)) (2 / 3))) 1 / r

theorem continuous_coreFactor : Continuous coreFactor := by
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ fun r hr => ?_
  · have hm : Continuous fun r : ℝ => max (5 / 6 * (2 - 2 * r)) (2 / 3) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).max
        continuous_const
    have hc : Continuous fun r : ℝ => collarBack (max (5 / 6 * (2 - 2 * r)) (2 / 3)) := by
      refine (continuous_const.sub (continuous_const.mul hm)).div
        ((continuous_const.mul hm).sub continuous_const) fun r => ?_
      have := le_max_right (5 / 6 * (2 - 2 * r)) (2 / 3)
      exact (by linarith : (0 : ℝ) < 2 * max (5 / 6 * (2 - 2 * r)) (2 / 3) - 1).ne'
    exact (hc.min continuous_const).continuousOn.div continuousOn_id fun r (hr : 1 / 2 ≤ r) =>
      (by linarith : (0 : ℝ) < r).ne'
  · change r = 1 / 2 at hr
    subst hr
    rw [collarBack]
    norm_num

theorem coreFactor_nonneg (r : ℝ) (hr : 0 ≤ r) (h₁ : r ≤ 1) : 0 ≤ coreFactor r ∧
    coreFactor r * r ≤ 1 := by
  unfold coreFactor
  split_ifs with h
  · exact ⟨zero_le_one, by linarith⟩
  have h₂ : max (5 / 6 * (2 - 2 * r)) (2 / 3) ≤ 1 := max_le (by linarith) (by norm_num)
  have h₃ := le_max_right (5 / 6 * (2 - 2 * r)) (2 / 3)
  have h₄ : 0 ≤ collarBack (max (5 / 6 * (2 - 2 * r)) (2 / 3)) :=
    div_nonneg (by linarith) (by linarith)
  have hr0 : 0 < r := by linarith
  refine ⟨div_nonneg (le_min h₄ zero_le_one) hr, ?_⟩
  rw [div_mul_cancel₀ _ hr0.ne']
  exact min_le_right _ _

def coreMove (t : unitInterval) (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
  ⟨((1 : ℝ) - t + t * coreFactor ‖x.1‖) • x.1, by
    have h₁ : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    obtain ⟨h₂, h₃⟩ := coreFactor_nonneg _ (norm_nonneg x.1) h₁
    have h₄ : 0 ≤ (1 : ℝ) - t + t * coreFactor ‖x.1‖ :=
      add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 h₂)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h₄]
    have h₅ : ((1 : ℝ) - t) * ‖x.1‖ ≤ 1 - t :=
      mul_le_of_le_one_right (sub_nonneg.2 t.2.2) h₁
    have h₆ : (t : ℝ) * (coreFactor ‖x.1‖ * ‖x.1‖) ≤ t := mul_le_of_le_one_right t.2.1 h₃
    nlinarith⟩

theorem continuous_coreMove : Continuous fun p : unitInterval ×
    closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 => coreMove p.1 p.2 := by
  have ht : Continuous fun p : unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 =>
      (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous fun p : unitInterval × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 =>
      p.2.1 := continuous_subtype_val.comp continuous_snd
  exact Continuous.subtype_mk (((continuous_const.sub ht).add
    (ht.mul (continuous_coreFactor.comp hx.norm))).smul hx) _

theorem coreMove_zero (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) : coreMove 0 x = x :=
  Subtype.ext (by
    change ((1 : ℝ) - 0 + 0 * coreFactor ‖x.1‖) • x.1 = x.1
    rw [sub_zero, zero_mul, add_zero, one_smul])

theorem coreFactor_one : coreFactor 1 = 1 := by
  rw [coreFactor, ite_eq_right (by norm_num), collarBack]
  norm_num

theorem coreMove_sphere (t : unitInterval) (z : HandleSphere q) :
    coreMove t (sphereToBall z) = sphereToBall z :=
  Subtype.ext (by
    change ((1 : ℝ) - t + t * coreFactor ‖(z : EuclideanSpace ℝ (Fin q))‖) •
      (z : EuclideanSpace ℝ (Fin q)) = z
    rw [norm_coe_handleSphere, coreFactor_one, mul_one, sub_add_cancel, one_smul])

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X] {φ : C(M, X)}

def SphereDatum.moved (β : SphereDatum φ q) : SphereDatum φ q where
  sphere := β.sphere
  disc := ⟨fun x => β.disc (coreMove 1 x), β.disc.continuous.comp
    (continuous_coreMove.comp (continuous_const.prodMk continuous_id))⟩
  disc_sphere z := by
    change β.disc (coreMove 1 (sphereToBall z)) = _
    rw [coreMove_sphere]
    exact β.disc_sphere z

theorem SphereDatum.homotopic_moved (β : SphereDatum φ q) : β.Homotopic β.moved := by
  refine ⟨β.sphere.comp ⟨Prod.snd, continuous_snd⟩,
    ⟨fun p => β.disc (coreMove p.1 p.2), β.disc.continuous.comp continuous_coreMove⟩,
    fun _ => rfl, fun _ => rfl, fun x => ?_, fun _ => rfl, fun t z => ?_⟩
  · change β.disc (coreMove 0 x) = β.disc x
    rw [coreMove_zero]
  · change β.disc (coreMove t (sphereToBall z)) = _
    rw [coreMove_sphere]
    exact β.disc_sphere z

end Core

end Novikov.WallSurgery.Normal
