module

public import Novikov.TopologicalBordism.Classifying.Frame

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric

namespace Novikov

open TopologicalMicrobundle Cubes

universe u v

variable {n : ℕ} {B : Type u} {E' : Type v} [TopologicalSpace B] [TopologicalSpace E']

namespace MFrame

variable {γ : TopologicalMicrobundle B E' (Fin n → ℝ)}

theorem exists_glue {A : Type} [TopologicalSpace A] {s t : Set A} (hs : IsClosed s)
    (ht : IsClosed t) (hst : s ∪ t = univ) (F : MFrame γ s) (G : MFrame γ t)
    (h : ∀ (a : A) (ha : a ∈ s) (ha' : a ∈ t) (v : Fin n → ℝ),
      F.toFun (⟨a, ha⟩, v) = G.toFun (⟨a, ha'⟩, v)) :
    ∃ H : MFrame γ A, (∀ (a : s) v, H.toFun (a.1, v) = F.toFun (a, v)) ∧
      ∀ (a : t) v, H.toFun (a.1, v) = G.toFun (a, v) := by
  classical
  have hmem (a : A) (ha : a ∉ s) : a ∈ t :=
    (show a ∈ s ∪ t by rw [hst]; exact mem_univ a).resolve_left ha
  let T : A × (Fin n → ℝ) → E' := fun z =>
    if h : z.1 ∈ s then F.toFun (⟨z.1, h⟩, z.2) else G.toFun (⟨z.1, hmem _ h⟩, z.2)
  have hT1 (a : s) (v) : T (a.1, v) = F.toFun (a, v) := dite_eq_left a.2
  have hT2 (a : t) (v) : T (a.1, v) = G.toFun (a, v) := by
    by_cases ha : a.1 ∈ s
    · exact (dite_eq_left ha).trans (h a.1 ha a.2 v)
    · exact dite_eq_right ha
  have hTs : ContinuousOn T (s ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (s ×ˢ univ : Set (A × (Fin n → ℝ))).domRestrict T =
        fun z => F.toFun (⟨z.1.1, z.2.1⟩, z.1.2) :=
      funext fun z => hT1 ⟨z.1.1, z.2.1⟩ z.1.2
    rw [e]
    exact F.toFun.continuous.comp (by fun_prop)
  have hTt : ContinuousOn T (t ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (t ×ˢ univ : Set (A × (Fin n → ℝ))).domRestrict T =
        fun z => G.toFun (⟨z.1.1, z.2.1⟩, z.1.2) :=
      funext fun z => hT2 ⟨z.1.1, z.2.1⟩ z.1.2
    rw [e]
    exact G.toFun.continuous.comp (by fun_prop)
  have hTc : Continuous T := by
    rw [← continuousOn_univ]
    have e : (univ : Set (A × (Fin n → ℝ))) = s ×ˢ univ ∪ t ×ˢ univ := by
      rw [← union_prod, hst, univ_prod_univ]
    rw [e]
    exact hTs.union_of_isClosed hTt (hs.prod isClosed_univ) (ht.prod isClosed_univ)
  have hp (z : A × (Fin n → ℝ)) : γ.projection (T z) = γ.projection (T (z.1, 0)) := by
    by_cases ha : z.1 ∈ s
    · rw [show T z = F.toFun (⟨z.1, ha⟩, z.2) from hT1 ⟨z.1, ha⟩ z.2,
        hT1 ⟨z.1, ha⟩ 0, F.projection, F.projection]
    · rw [show T z = G.toFun (⟨z.1, hmem _ ha⟩, z.2) from hT2 ⟨z.1, hmem _ ha⟩ z.2,
        hT2 ⟨z.1, hmem _ ha⟩ 0, G.projection, G.projection]
  refine ⟨
    { base := ⟨fun a => γ.projection (T (a, 0)),
        γ.projection.continuous.comp (hTc.comp (continuous_id.prodMk continuous_const))⟩
      toFun := ⟨T, hTc⟩
      projection := fun a v => hp (a, v)
      zero := fun a => ?_
      injective := fun a v w hvw => ?_ }, hT1, hT2⟩
  · change T (a, 0) = γ.sectionMap (γ.projection (T (a, 0)))
    by_cases ha : a ∈ s
    · rw [hT1 ⟨a, ha⟩ 0, F.zero, γ.projection_section]
    · rw [hT2 ⟨a, hmem _ ha⟩ 0, G.zero, γ.projection_section]
  · change T (a, v) = T (a, w) at hvw
    by_cases ha : a ∈ s
    · rw [hT1 ⟨a, ha⟩ v, hT1 ⟨a, ha⟩ w] at hvw
      exact F.injective _ hvw
    · rw [hT2 ⟨a, hmem _ ha⟩ v, hT2 ⟨a, hmem _ ha⟩ w] at hvw
      exact G.injective _ hvw

end MFrame

abbrev Disk (d : ℕ) := closedBall (0 : Fin d → ℝ) 1

abbrev Sphere (d : ℕ) := sphere (0 : Fin d → ℝ) 1

structure IsFiberFrame {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (ξ : TopologicalMicrobundle X E (Fin n → ℝ)) (x : X) (s : (Fin n → ℝ) → E) : Prop where
  continuous : Continuous s
  projection : ∀ v, ξ.projection (s v) = x
  zero : s 0 = ξ.sectionMap x
  injective : Injective s

structure FrameOrientation (γ : TopologicalMicrobundle B E' (Fin n → ℝ)) {X E : Type*}
    [TopologicalSpace X] [TopologicalSpace E]
    (ξ : TopologicalMicrobundle X E (Fin n → ℝ)) where
  source : X → ((Fin n → ℝ) → E) → Prop
  target : B → ((Fin n → ℝ) → E') → Prop
  target_homotopy : ∀ H : MFrame γ unitInterval,
    target (H.base 0) (fun v => H.toFun (0, v)) → ∀ t, target (H.base t) fun v => H.toFun (t, v)
  source_homotopy : ∀ (x : unitInterval → X) (τ : C(unitInterval × (Fin n → ℝ), E)),
    (∀ t, IsFiberFrame ξ (x t) fun v => τ (t, v)) → source (x 0) (fun v => τ (0, v)) →
      ∀ t, source (x t) fun v => τ (t, v)
  source_adjust : ∀ x s, IsFiberFrame ξ x s →
    ∃ σ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), σ 0 = 0 ∧ source x (s ∘ σ)
  transport : ∀ (x : X) (b : B) (s s' : (Fin n → ℝ) → E) (g : E → E'), IsFiberFrame ξ x s →
    IsFiberFrame ξ x s' → source x s → source x s' → range s ⊆ range s' →
    ContinuousOn g (range s') → (∀ v, γ.projection (g (s' v)) = b) →
    g (s' 0) = γ.sectionMap b → Injective (g ∘ s') → target b (g ∘ s') → target b (g ∘ s)

def FramePositive {γ : TopologicalMicrobundle B E' (Fin n → ℝ)}
    (P : B → ((Fin n → ℝ) → E') → Prop) {A : Type*} [TopologicalSpace A] (F : MFrame γ A) : Prop :=
  ∀ a, P (F.base a) fun v => F.toFun (a, v)

def SphereTrivial (γ : TopologicalMicrobundle B E' (Fin n → ℝ))
    (P : B → ((Fin n → ℝ) → E') → Prop) : Prop :=
  ∀ (d : ℕ) (F : MFrame γ (Sphere d)), FramePositive P F → ∃ c : MFrame γ PUnit.{1},
    FramePositive P c ∧
      MFrame.Homotopic F (c.comp (ContinuousMap.const (Sphere d) PUnit.unit))

theorem exists_disk_extension {γ : TopologicalMicrobundle B E' (Fin n → ℝ)}
    {P : B → ((Fin n → ℝ) → E') → Prop}
    (hP : ∀ H : MFrame γ unitInterval,
      P (H.base 0) (fun v => H.toFun (0, v)) → ∀ t, P (H.base t) fun v => H.toFun (t, v))
    (hsph : SphereTrivial γ P) (hpt : ∃ c : MFrame γ PUnit.{1}, FramePositive P c) (d : ℕ)
    (F : MFrame γ {x : Disk d | 1 / 2 ≤ ‖x.1‖}) (hF : FramePositive P F) :
    ∃ G : MFrame γ (Disk d), FramePositive P G ∧
      ∀ (x : Disk d) (h : 3 / 4 ≤ ‖x.1‖) (v : Fin n → ℝ),
        G.toFun (x, v) = F.toFun (⟨x, le_trans (by norm_num) h⟩, v) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, hc⟩ := hpt
    refine ⟨c.comp (ContinuousMap.const _ PUnit.unit), fun _ => hc _, fun x h v => ?_⟩
    rw [show x.1 = 0 from Subsingleton.elim _ _, norm_zero] at h
    norm_num at h
  let s : Set (Disk d) := {x | 1 / 2 ≤ ‖x.1‖}
  let t : Set (Disk d) := {x | ‖x.1‖ ≤ 1 / 2}
  change MFrame γ s at F
  have hmid : ∀ y : Sphere d, ‖y.1‖ = 1 := fun y => mem_sphere_zero_iff_norm.mp y.2
  have hin (y : Sphere d) : (3 / 4 : ℝ) • y.1 ∈ closedBall (0 : Fin d → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, hmid]
    norm_num
  have hnorm (y : Sphere d) : ‖(3 / 4 : ℝ) • y.1‖ = 3 / 4 := by
    rw [norm_smul, hmid]
    norm_num
  let ι : C(Sphere d, s) :=
    ⟨fun y => ⟨⟨(3 / 4 : ℝ) • y.1, hin y⟩, by
      change 1 / 2 ≤ ‖(3 / 4 : ℝ) • y.1‖
      rw [hnorm]
      norm_num⟩, by fun_prop⟩
  obtain ⟨c, hc, H, h0, h1⟩ := hsph d (F.comp ι) fun y => hF (ι y)
  have hH (w : unitInterval × Sphere d) : P (H.base w) fun v => H.toFun (w, v) := by
    refine hP (H.comp ⟨fun t => (t, w.2), continuous_id.prodMk continuous_const⟩) ?_ w.1
    have h := hF (ι w.2)
    have e : ∀ v, H.toFun ((0, w.2), v) = F.toFun (ι w.2, v) := fun v =>
      congrArg (fun X : MFrame γ (Sphere d) => X.toFun (w.2, v)) h0
    have eb : H.base (0, w.2) = F.base (ι w.2) := by
      rw [← H.projection (0, w.2) 0, e, F.projection]
    change P (H.base (0, w.2)) fun v => H.toFun ((0, w.2), v)
    rw [eb, show (fun v => H.toFun ((0, w.2), v)) = fun v => F.toFun (ι w.2, v) from funext e]
    exact h
  have hsc : IsClosed s := isClosed_le continuous_const
    (continuous_norm.comp continuous_subtype_val)
  have htc : IsClosed t := isClosed_le (continuous_norm.comp continuous_subtype_val)
    continuous_const
  have hpos (x : s) : 0 < ‖x.1.1‖ := lt_of_lt_of_le (by norm_num) x.2
  have hrm (x : s) : ‖x.1.1‖⁻¹ • x.1.1 ∈ sphere (0 : Fin d → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos x).ne']
  have hrc : Continuous fun x : s => ‖x.1.1‖⁻¹ • x.1.1 :=
    ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
      fun x => (hpos x).ne').smul (continuous_subtype_val.comp continuous_subtype_val)
  let radial : C(s, Sphere d) := ⟨fun x => ⟨_, hrm x⟩, hrc.subtype_mk hrm⟩
  let time : C(s, unitInterval) :=
    ⟨fun x => projIcc 0 1 zero_le_one (3 - 4 * ‖x.1.1‖),
      continuous_projIcc.comp (continuous_const.sub (continuous_const.mul
        (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val))))⟩
  let inner : MFrame γ s := H.comp (time.prodMk radial)
  have hrad (x : s) (h : ‖x.1.1‖ = 3 / 4) : ι (radial x) = x := by
    refine Subtype.ext (Subtype.ext ?_)
    change (3 / 4 : ℝ) • (‖x.1.1‖⁻¹ • x.1.1) = x.1.1
    rw [h, smul_smul]
    norm_num
  have htime0 (x : s) (h : 3 / 4 ≤ ‖x.1.1‖) : time x = 0 := by
    change projIcc 0 1 zero_le_one (3 - 4 * ‖x.1.1‖) = 0
    rw [projIcc_of_le_left zero_le_one (by linarith)]
    rfl
  have htime1 (x : s) (h : ‖x.1.1‖ ≤ 1 / 2) : time x = 1 := by
    change projIcc 0 1 zero_le_one (3 - 4 * ‖x.1.1‖) = 1
    rw [projIcc_of_right_le zero_le_one (by linarith)]
    rfl
  let s₁ : Set s := {x | 3 / 4 ≤ ‖x.1.1‖}
  let s₂ : Set s := {x | ‖x.1.1‖ ≤ 3 / 4}
  have hn : Continuous fun x : s => ‖x.1.1‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hval (x : s) (h : 3 / 4 ≤ ‖x.1.1‖) (h' : ‖x.1.1‖ ≤ 3 / 4) (v : Fin n → ℝ) :
      F.toFun (x, v) = inner.toFun (x, v) := by
    have he : ‖x.1.1‖ = 3 / 4 := le_antisymm h' h
    change F.toFun (x, v) = H.toFun ((time x, radial x), v)
    rw [htime0 x h]
    have e := congrArg (fun X : MFrame γ (Sphere d) => X.toFun (radial x, v)) h0
    change H.toFun ((0, radial x), v) = F.toFun (ι (radial x), v) at e
    rw [e, hrad x he]
  obtain ⟨K, hK1, hK2⟩ := MFrame.exists_glue (γ := γ) (s := s₁) (t := s₂)
    (isClosed_le continuous_const hn) (isClosed_le hn continuous_const)
    (eq_univ_of_forall fun x => le_total (3 / 4 : ℝ) ‖x.1.1‖)
    (F.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (inner.comp ⟨Subtype.val, continuous_subtype_val⟩) fun x hx hx' v => hval x hx hx' v
  have hover (x : Disk d) (hx : x ∈ s) (hx' : x ∈ t) (v : Fin n → ℝ) :
      K.toFun (⟨x, hx⟩, v) = c.toFun (PUnit.unit, v) := by
    have hle : ‖x.1‖ ≤ 1 / 2 := hx'
    have h2 : (⟨x, hx⟩ : s) ∈ s₂ := le_trans hle (by norm_num)
    rw [hK2 ⟨⟨x, hx⟩, h2⟩ v]
    change H.toFun ((time ⟨x, hx⟩, radial ⟨x, hx⟩), v) = _
    rw [htime1 ⟨x, hx⟩ hle]
    exact congrArg (fun X : MFrame γ (Sphere d) => X.toFun (radial ⟨x, hx⟩, v)) h1
  obtain ⟨G, hG1, hG2⟩ := MFrame.exists_glue (γ := γ) (s := s) (t := t) hsc htc
    (eq_univ_of_forall fun x => le_total (1 / 2 : ℝ) ‖x.1‖) K
    (c.comp (ContinuousMap.const t PUnit.unit)) fun x hx hx' v => hover x hx hx' v
  have hval' {A : Type} [TopologicalSpace A] (F₁ : MFrame γ (Disk d)) (F₂ : MFrame γ A) (x : Disk d)
      (a : A) (e : ∀ v, F₁.toFun (x, v) = F₂.toFun (a, v))
      (h : P (F₂.base a) fun v => F₂.toFun (a, v)) : P (F₁.base x) fun v => F₁.toFun (x, v) := by
    have eb : F₁.base x = F₂.base a := by rw [← F₁.projection x 0, e, F₂.projection]
    rw [eb, show (fun v => F₁.toFun (x, v)) = fun v => F₂.toFun (a, v) from funext e]
    exact h
  have hK : FramePositive P K := by
    intro x
    by_cases h : 3 / 4 ≤ ‖x.1.1‖
    · have e (v) : K.toFun (x, v) = F.toFun (x, v) := hK1 ⟨x, h⟩ v
      have eb : K.base x = F.base x := by rw [← K.projection x 0, e, F.projection]
      rw [eb, show (fun v => K.toFun (x, v)) = fun v => F.toFun (x, v) from funext e]
      exact hF x
    · have h2 : x ∈ s₂ := (not_le.mp h).le
      have e (v) : K.toFun (x, v) = H.toFun ((time x, radial x), v) := hK2 ⟨x, h2⟩ v
      have eb : K.base x = H.base (time x, radial x) := by
        rw [← K.projection x 0, e, H.projection]
      rw [eb, show (fun v => K.toFun (x, v)) = fun v => H.toFun ((time x, radial x), v) from
        funext e]
      exact hH _
  refine ⟨G, fun x => ?_, fun x h v => ?_⟩
  · by_cases h : x ∈ s
    · exact hval' G K x ⟨x, h⟩ (fun v => hG1 ⟨x, h⟩ v) (hK _)
    · have h2 : x ∈ t := by
        change ‖x.1‖ ≤ 1 / 2
        exact (not_le.mp (show ¬ 1 / 2 ≤ ‖x.1‖ from h)).le
      exact hval' G c x PUnit.unit (fun v => hG2 ⟨x, h2⟩ v) (hc _)
  have hx : x ∈ s := le_trans (by norm_num) h
  rw [hG1 ⟨x, hx⟩ v]
  exact hK1 ⟨⟨x, hx⟩, h⟩ v

section Cell

variable {N : ℕ} (c : Cell N)

theorem isDisk_cell {d : ℕ} (hd : c.free.card = d) :
    ∃ e : Disk d ≃ₜ c.carrier, ∀ x : Disk d, ‖x.1‖ = 1 ↔ (e x).1 ∉ c.interior := by
  let σ : c.free ≃ Fin d := c.free.equivFinOfCardEq hd
  have h2 : (0 : ℝ) < 2 ^ c.level := by positivity
  classical
  let pt : (Fin d → ℝ) → Fin N → ℝ := fun z i =>
    if h : i ∈ c.free then (c.corner i + (z (σ ⟨i, h⟩) + 1) / 2) / 2 ^ c.level
    else c.corner i / 2 ^ c.level
  have hcoord (z : Fin d → ℝ) : TopologicalMicrobundle.cellCoordinates c (pt z) = z ∘ σ := by
    funext i
    change 2 * (2 ^ c.level * pt z i.1 - c.corner i.1) - 1 = z (σ i)
    simp only [pt, dite_eq_left i.2, Subtype.coe_eta]
    field_simp
    ring
  have hfix (z : Fin d → ℝ) (i : Fin N) (hi : i ∉ c.free) :
      2 ^ c.level * pt z i = c.corner i := by
    simp only [pt, dite_eq_right hi]
    exact mul_div_cancel₀ _ h2.ne'
  have hnorm (z : Fin d → ℝ) : ‖z ∘ σ‖ = ‖z‖ := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    · exact norm_le_pi_norm z (σ i)
    · have h := norm_le_pi_norm (z ∘ σ) (σ.symm j)
      rwa [comp_apply, σ.apply_symm_apply] at h
  have hmem (z : Disk d) : pt z.1 ∈ c.carrier := by
    rw [TopologicalMicrobundle.mem_carrier_iff, hcoord, hnorm]
    exact ⟨mem_closedBall_zero_iff.mp z.2, hfix z.1⟩
  have hinv (y : c.carrier) :
      TopologicalMicrobundle.cellCoordinates c y.1 ∘ σ.symm ∈ closedBall (0 : Fin d → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, ← hnorm, comp_assoc, σ.symm_comp_self, comp_id]
    exact ((TopologicalMicrobundle.mem_carrier_iff _ _).mp y.2).1
  have hpt : Continuous pt := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ c.free
    · simp only [pt, dite_eq_left hi]
      exact (continuous_const.add (((continuous_apply _).add continuous_const).div_const _)).div_const
        _
    · simp only [pt, dite_eq_right hi]
      exact continuous_const
  let e : Disk d ≃ₜ c.carrier :=
    { toFun := fun z => ⟨pt z.1, hmem z⟩
      invFun := fun y => ⟨_, hinv y⟩
      left_inv := fun z => by
        refine Subtype.ext ?_
        change TopologicalMicrobundle.cellCoordinates c (pt z.1) ∘ σ.symm = z.1
        rw [hcoord, comp_assoc, σ.self_comp_symm, comp_id]
      right_inv := fun y => by
        refine Subtype.ext (funext fun i => ?_)
        change pt (TopologicalMicrobundle.cellCoordinates c y.1 ∘ σ.symm) i = y.1 i
        by_cases hi : i ∈ c.free
        · simp only [pt, dite_eq_left hi, comp_apply, σ.symm_apply_apply,
            TopologicalMicrobundle.cellCoordinates]
          field_simp
          ring
        · have h := ((TopologicalMicrobundle.mem_carrier_iff _ _).mp y.2).2 i hi
          simp only [pt, dite_eq_right hi]
          rw [← h, mul_div_cancel_left₀ _ h2.ne']
      continuous_toFun := Continuous.subtype_mk (hpt.comp continuous_subtype_val) _
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        exact (continuous_apply (σ.symm j)).comp
          ((TopologicalMicrobundle.continuous_cellCoordinates c).comp continuous_subtype_val) }
  refine ⟨e, fun x => ?_⟩
  change ‖x.1‖ = 1 ↔ pt x.1 ∉ c.interior
  rw [TopologicalMicrobundle.mem_interior_iff, hcoord, hnorm]
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  constructor
  · intro h h'
    exact h'.1.ne h
  · intro h
    exact le_antisymm hx (not_lt.mp fun hlt => h ⟨hlt, hfix x.1⟩)

end Cell

section Induction

variable {N : ℕ} {V : Set (Fin N → ℝ)} {E : Type*} [TopologicalSpace E]
  {ξ : TopologicalMicrobundle V E (Fin n → ℝ)} (T : ξ.EuclideanBundleNeighborhood)
  {γ : TopologicalMicrobundle B E' (Fin n → ℝ)}

structure PartialMap {γ : TopologicalMicrobundle B E' (Fin n → ℝ)} (O : FrameOrientation γ ξ)
    (Z : Set V) where
  base : V → B
  toFun : E → E'
  continuousOn_base : ContinuousOn base Z
  continuousOn : ContinuousOn toFun (T.total ∩ ξ.projection ⁻¹' Z)
  projection : ∀ z ∈ T.total, ξ.projection z ∈ Z →
    γ.projection (toFun z) = base (ξ.projection z)
  zero : ∀ x ∈ Z, toFun (ξ.sectionMap x) = γ.sectionMap (base x)
  injOn : ∀ z ∈ T.total, ∀ z' ∈ T.total, ξ.projection z = ξ.projection z' →
    ξ.projection z ∈ Z → toFun z = toFun z' → z = z'
  positive : ∀ x ∈ Z, ∀ s : (Fin n → ℝ) → E, IsFiberFrame ξ x s → (∀ v, s v ∈ T.total) →
    O.source x s → O.target (base x) (toFun ∘ s)

variable {T}

theorem isEuclideanNeighborhoodRetract_of_disk {K : Type*} [TopologicalSpace K] {d : ℕ}
    (e : Disk d ≃ₜ K) : IsEuclideanNeighborhoodRetract K := by
  let ρ : (Fin d → ℝ) → Fin d → ℝ := fun x => (max 1 ‖x‖)⁻¹ • x
  have hpos (x : Fin d → ℝ) : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hρ : Continuous ρ :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hpos x).ne').smul continuous_id
  have hm (x : Fin d → ℝ) : ρ x ∈ closedBall (0 : Fin d → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos x).le,
      inv_mul_le_iff₀ (hpos x), mul_one]
    exact le_max_right _ _
  refine ⟨d, univ, isOpen_univ, ⟨fun k => ⟨(e.symm k).1, mem_univ _⟩, by fun_prop⟩,
    ⟨fun x => e ⟨ρ x.1, hm x.1⟩, e.continuous.comp
      (Continuous.subtype_mk (hρ.comp continuous_subtype_val) _)⟩, fun k => ?_⟩
  have h : ρ (e.symm k).1 = (e.symm k).1 := by
    have h1 : ‖(e.symm k).1‖ ≤ 1 := mem_closedBall_zero_iff.mp (e.symm k).2
    simp only [ρ, max_eq_left h1, inv_one, one_smul]
  change e ⟨ρ (e.symm k).1, _⟩ = k
  conv_rhs => rw [← e.apply_symm_apply k]
  exact congrArg e (Subtype.ext h)

theorem exists_trivial_over (K : Set V) (hK : IsCompact K) {d : ℕ} (e : Disk d ≃ₜ K) :
    ∃ τ : Disk d × (Fin n → ℝ) → E, Continuous τ ∧
      (∀ x v, τ (x, v) ∈ T.total) ∧ (∀ x v, ξ.projection (τ (x, v)) = (e x).1) ∧
      (∀ x, τ (x, 0) = ξ.sectionMap (e x).1) ∧ (∀ x, Injective fun v => τ (x, v)) ∧
      ∃ κ : E → Fin n → ℝ,
        ContinuousOn κ (T.total ∩ ξ.projection ⁻¹' K) ∧
        ∀ z ∈ T.total, ∀ x, ξ.projection z = (e x).1 → τ (x, κ z) = z := by
  have : ContractibleSpace (Disk d) := (convex_closedBall (0 : Fin d → ℝ) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace K := e.symm.contractibleSpace
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic K
  obtain ⟨T', hT', hT'o, ⟨σ⟩⟩ := ξ.exists_trivial_of_contractible T.isOpen_total T.section_mem hK
    H.symm.toContinuousMap x₀ (fun y => H.symm.apply_zero y) fun y => H.symm.apply_one y
  set η := ξ.restrict K
  have hmemK (z : ξ.projection ⁻¹' K) : ξ.projection z.1 ∈ K := z.2
  let whole : η.EuclideanBundleNeighborhood :=
    { total := Subtype.val ⁻¹' T.total
      isOpen_total := T.isOpen_total.preimage continuous_subtype_val
      section_mem := fun x => T.section_mem x.1
      locallyTrivial := fun x => by
        obtain ⟨W, φ, hx, hW, hs, ht, hp, h0⟩ := T.locallyTrivial x.1
        have hsrc (w : K × (Fin n → ℝ)) (hw : w.1.1 ∈ W) : (w.1.1, w.2) ∈ φ.source := by
          rw [hs]
          exact ⟨hw, mem_univ _⟩
        have hpr (w : K × (Fin n → ℝ)) (hw : w.1.1 ∈ W) :
            ξ.projection (φ (w.1.1, w.2)) = w.1.1 := hp _ (hsrc w hw)
        have htgt (z : ξ.projection ⁻¹' K) (hz : z.1 ∈ T.total) (hzW : ξ.projection z.1 ∈ W) :
            z.1 ∈ φ.target := by
          rw [ht]
          exact ⟨hz, hzW⟩
        have hfst (z : ξ.projection ⁻¹' K) (hz : z.1 ∈ T.total) (hzW : ξ.projection z.1 ∈ W) :
            (φ.symm z.1).1 = ξ.projection z.1 := by
          have h := htgt z hz hzW
          rw [← hp _ (φ.map_target h), φ.right_inv h]
        classical
        let ψ : OpenPartialHomeomorph (K × (Fin n → ℝ)) (ξ.projection ⁻¹' K) :=
          { toFun := fun w => if hw : w.1.1 ∈ W then ⟨φ (w.1.1, w.2), by
                rw [mem_preimage, hpr w hw]
                exact w.1.2⟩ else η.sectionMap w.1
            invFun := fun z => (⟨ξ.projection z.1, z.2⟩, (φ.symm z.1).2)
            source := {w | w.1.1 ∈ W}
            target := {z | z.1 ∈ T.total ∧ ξ.projection z.1 ∈ W}
            map_source' := fun w hw => by
              have hw' : w.1.1 ∈ W := hw
              simp only [dite_eq_left hw']
              have h := φ.map_source (hsrc w hw')
              rw [ht] at h
              exact h
            map_target' := fun z hz => hz.2
            left_inv' := fun w hw => by
              have hw' : w.1.1 ∈ W := hw
              simp only [dite_eq_left hw']
              refine Prod.ext (Subtype.ext (hpr w hw')) ?_
              change (φ.symm (φ (w.1.1, w.2))).2 = w.2
              rw [φ.left_inv (hsrc w hw')]
            right_inv' := fun z hz => by
              have hw : ξ.projection z.1 ∈ W := hz.2
              simp only [dite_eq_left hw]
              refine Subtype.ext ?_
              change φ (ξ.projection z.1, (φ.symm z.1).2) = z.1
              rw [← hfst z hz.1 hz.2]
              exact φ.right_inv (htgt z hz.1 hz.2)
            open_source := hW.preimage (continuous_subtype_val.comp continuous_fst)
            open_target := (T.isOpen_total.preimage continuous_subtype_val).inter
              (hW.preimage (ξ.projection.continuous.comp continuous_subtype_val))
            continuousOn_toFun := by
              apply IsInducing.subtypeVal.continuousOn_iff.mpr
              have h : ContinuousOn (fun w : K × (Fin n → ℝ) => φ (w.1.1, w.2))
                  {w | w.1.1 ∈ W} :=
                φ.continuousOn.comp (by fun_prop) fun w hw => hsrc w hw
              refine h.congr fun w hw => ?_
              have hw' : w.1.1 ∈ W := hw
              simp only [comp_apply, dite_eq_left hw']
            continuousOn_invFun := by
              refine ContinuousOn.prodMk (Continuous.continuousOn (Continuous.subtype_mk
                (ξ.projection.continuous.comp continuous_subtype_val) _))
                (continuous_snd.comp_continuousOn (φ.continuousOn_symm.comp
                  continuous_subtype_val.continuousOn fun z hz => htgt z hz.1 hz.2)) }
        have hψ (w : K × (Fin n → ℝ)) (hw : w.1.1 ∈ W) : (ψ w).1 = φ (w.1.1, w.2) := by
          change (dite _ _ _ : ξ.projection ⁻¹' K).1 = _
          rw [dite_eq_left hw]
        refine ⟨Subtype.val ⁻¹' W, ψ, hx, hW.preimage continuous_subtype_val, ?_, rfl,
          fun w hw => Subtype.ext ?_, fun y hy => Subtype.ext ?_⟩
        · ext w
          exact ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
        · change ξ.projection (ψ w).1 = w.1.1
          rw [hψ w hw]
          exact hpr w hw
        · rw [hψ (y, 0) hy]
          exact h0 y.1 hy }
  let σ' : K × (Fin n → ℝ) → ξ.projection ⁻¹' K := fun w =>
    ⟨σ.toFun (w.1.1, w.2), by
      rw [mem_preimage, σ.proj _ w.1.2]
      exact w.1.2⟩
  have hσc : Continuous σ' := Continuous.subtype_mk (σ.continuousOn_toFun.comp_continuous
    (by fun_prop) fun w => ⟨w.1.2, mem_univ _⟩) _
  have hcoord : ContinuousOn (fun z : ξ.projection ⁻¹' K => σ.coord z.1)
      {z | z.1 ∈ T'} := σ.continuousOn_coord.comp continuous_subtype_val.continuousOn
    fun z hz => ⟨hz, z.2⟩
  let tri : η.EuclideanBundleNeighborhood :=
    { total := {z | z.1 ∈ T'}
      isOpen_total := hT'o
      section_mem := fun x => by
        have h := σ.mem x.1 x.2 0
        have e0 : σ.toFun (x.1, 0) = ξ.sectionMap x.1 := σ.zero _ x.2
        rw [e0] at h
        exact h
      locallyTrivial := fun x => by
        have htgt (w : K × (Fin n → ℝ)) : (σ' w).1 ∈ T' := σ.mem _ w.1.2 _
        let ψ : OpenPartialHomeomorph (K × (Fin n → ℝ)) (ξ.projection ⁻¹' K) :=
          { toFun := σ'
            invFun := fun z => (⟨ξ.projection z.1, z.2⟩, σ.coord z.1)
            source := univ
            target := {z | z.1 ∈ T'}
            map_source' := fun w _ => htgt w
            map_target' := fun _ _ => mem_univ _
            left_inv' := fun w _ => Prod.ext (Subtype.ext (σ.proj _ w.1.2 _))
              (σ.coord_toFun _ w.1.2 _)
            right_inv' := fun z hz => Subtype.ext (σ.toFun_coord _ hz z.2)
            open_source := isOpen_univ
            open_target := hT'o
            continuousOn_toFun := hσc.continuousOn
            continuousOn_invFun := ContinuousOn.prodMk (Continuous.continuousOn
              (Continuous.subtype_mk (ξ.projection.continuous.comp continuous_subtype_val) _))
              hcoord }
        refine ⟨univ, ψ, mem_univ _, isOpen_univ, univ_prod_univ.symm, ?_,
          fun w _ => Subtype.ext (σ.proj _ w.1.2 _), fun y _ => Subtype.ext (σ.zero _ y.2)⟩
        rw [preimage_univ, inter_univ] }
  obtain ⟨h, hp, hs⟩ := kisterMazur_unique η (isEuclideanNeighborhoodRetract_of_disk e) tri whole
  have hmt (w : K × (Fin n → ℝ)) : σ' w ∈ tri.total := σ.mem _ w.1.2 _
  let g : K × (Fin n → ℝ) → whole.total := fun w => h ⟨σ' w, hmt w⟩
  have hgc : Continuous g := h.continuous.comp (hσc.subtype_mk _)
  have hgp (w) : ξ.projection (g w).1.1 = w.1.1 := by
    have h1 := congrArg Subtype.val (hp ⟨σ' w, hmt w⟩)
    exact h1.trans (σ.proj _ w.1.2 _)
  let τ : Disk d × (Fin n → ℝ) → E := fun w => (g (e w.1, w.2)).1.1
  classical
  let κ : E → Fin n → ℝ := fun z =>
    if hz : z ∈ T.total ∧ ξ.projection z ∈ K then
      σ.coord (h.symm ⟨⟨z, hz.2⟩, hz.1⟩).1.1
    else 0
  refine ⟨τ, continuous_subtype_val.comp (continuous_subtype_val.comp
    (hgc.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd))),
    fun x v => (g (e x, v)).2, fun x v => hgp _, fun x => ?_, fun x v w hvw => ?_, κ, ?_,
    fun z hz x hzx => ?_⟩
  · have h1 : (⟨σ' (e x, 0), hmt _⟩ : tri.total) =
        ⟨η.sectionMap (e x), tri.section_mem (e x)⟩ := by
      refine Subtype.ext (Subtype.ext ?_)
      exact σ.zero _ (e x).2
    change (h ⟨σ' (e x, 0), hmt _⟩).1.1 = _
    rw [h1, hs]
    rfl
  · have h1 : g (e x, v) = g (e x, w) := Subtype.ext (Subtype.ext hvw)
    have h2 := congrArg (fun q : tri.total => σ.coord q.1.1) (h.injective h1)
    change σ.coord (σ.toFun ((e x).1, v)) = σ.coord (σ.toFun ((e x).1, w)) at h2
    rwa [σ.coord_toFun _ (e x).2, σ.coord_toFun _ (e x).2] at h2
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun z : (T.total ∩ ξ.projection ⁻¹' K : Set E) =>
        (h.symm ⟨⟨z.1, z.2.2⟩, z.2.1⟩) :=
      h.symm.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.subtype_mk _) _)
    have e1 : (T.total ∩ ξ.projection ⁻¹' K).domRestrict κ =
        fun z => σ.coord (h.symm ⟨⟨z.1, z.2.2⟩, z.2.1⟩).1.1 :=
      funext fun z => dite_eq_left z.2
    rw [e1]
    exact σ.continuousOn_coord.comp_continuous
      (continuous_subtype_val.comp (continuous_subtype_val.comp hc))
      fun z => ⟨(h.symm ⟨⟨z.1, z.2.2⟩, z.2.1⟩).2,
        (h.symm ⟨⟨z.1, z.2.2⟩, z.2.1⟩).1.2⟩
  · have hzK : ξ.projection z ∈ K := by
      rw [hzx]
      exact (e x).2
    have hκ : κ z = σ.coord (h.symm ⟨⟨z, hzK⟩, hz⟩).1.1 := dite_eq_left ⟨hz, hzK⟩
    set q := h.symm ⟨⟨z, hzK⟩, hz⟩ with hq
    have hqz : h q = ⟨⟨z, hzK⟩, hz⟩ := h.apply_symm_apply _
    have hqp : ξ.projection q.1.1 = (e x).1 := by
      have h1 := congrArg Subtype.val (hp q)
      rw [hqz] at h1
      exact h1.symm.trans hzx
    have hqs : (⟨σ' (e x, κ z), hmt _⟩ : tri.total) = q := by
      refine Subtype.ext (Subtype.ext ?_)
      change σ.toFun ((e x).1, κ z) = q.1.1
      rw [hκ, ← hqp]
      exact σ.toFun_coord _ q.2 q.1.2
    change (h ⟨σ' (e x, κ z), hmt _⟩).1.1 = z
    rw [hqs, hqz]

theorem exists_extension_step (O : FrameOrientation γ ξ) (hsph : SphereTrivial γ O.target)
    (hpt : ∃ c : MFrame γ PUnit.{1}, FramePositive O.target c)
    (hV : IsOpen V) (M : Set V) (hM : IsClosed M)
    (hMc : ∀ y ∈ M, Subtype.val ⁻¹' (cellOf V y.1).carrier ⊆ M) (d : ℕ)
    (F : PartialMap T O (M ∪ TopologicalMicrobundle.skeleton V d)) :
    ∃ G : PartialMap T O (M ∪ TopologicalMicrobundle.skeleton V (d + 1)),
      (∀ x ∈ M, G.base x = F.base x) ∧
        ∀ z ∈ T.total, ξ.projection z ∈ M → G.toFun z = F.toFun z := by
  classical
  let Z : Set V := M ∪ TopologicalMicrobundle.skeleton V d
  change PartialMap T O Z at F
  let I := {c : cellOf V '' V // c.1.free.card = d ∧ ¬ Subtype.val ⁻¹' c.1.carrier ⊆ M}
  let D : I → Set V := fun i => Subtype.val ⁻¹' i.1.1.carrier
  have hsub (i : I) : i.1.1.carrier ⊆ V :=
    TopologicalMicrobundle.carrier_subset_of_mem_image hV i.1.2
  have hDc (i : I) : IsCompact (D i) := by
    refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hsub i)]
    exact TopologicalMicrobundle.isCompact_carrier _
  have hDf : LocallyFinite D := (TopologicalMicrobundle.locallyFinite_carrier hV).comp_injective
    Subtype.val_injective
  have hZ : IsClosed Z := hM.union (TopologicalMicrobundle.isClosed_skeleton hV d)
  have hinside (i : I) (y : V) (hy : y ∈ D i) (hyc : y.1 ∈ i.1.1.interior) :
      cellOf V y.1 = i.1.1 := by
    obtain ⟨x, hx, hxc⟩ := i.1.2
    have h := cellOf_eq_of_mem_interior hV hx (hxc.symm ▸ hyc)
    exact h.2.trans hxc
  have hout (i : I) (y : V) (hy : y ∈ D i) : y ∈ Z ↔ y.1 ∉ i.1.1.interior := by
    obtain ⟨x, hx, hxc⟩ := i.1.2
    have hyx : y.1 ∈ (cellOf V x).carrier := by
      rw [hxc]
      exact hy
    obtain ⟨-, -, -, hlt⟩ := cellOf_of_mem_carrier hV hx hyx
    rw [hxc, i.2.1] at hlt
    constructor
    · intro hz hyc
      have he := hinside i y hy hyc
      rcases hz with hyM | hys
      · exact i.2.2 (he ▸ hMc y hyM)
      · change (cellOf V y.1).free.card < d at hys
        rw [he, i.2.1] at hys
        exact lt_irrefl _ hys
    · intro h
      exact Or.inr (hlt h)
  have hunique (i j : I) (y : V) (hi : y ∈ D i) (hj : y ∈ D j) (hy : y ∉ Z) : i = j := by
    have h1 : y.1 ∈ i.1.1.interior := by
      by_contra h
      exact hy ((hout i y hi).mpr h)
    have h2 : y.1 ∈ j.1.1.interior := by
      by_contra h
      exact hy ((hout j y hj).mpr h)
    exact Subtype.ext (Subtype.ext ((hinside i y hi h1).symm.trans (hinside j y hj h2)))
  have hcover (y : V) (hy : y ∈ M ∪ TopologicalMicrobundle.skeleton V (d + 1)) (hyZ : y ∉ Z) :
      ∃ i, y ∈ D i := by
    have h1 : (cellOf V y.1).free.card < d + 1 := by
      rcases hy with h | h
      · exact absurd (Or.inl h) hyZ
      · exact h
    have h2 : ¬ (cellOf V y.1).free.card < d := fun h => hyZ (Or.inr h)
    have hyc : y.1 ∈ (cellOf V y.1).carrier :=
      (cellOf V y.1).interior_subset_carrier (mem_interior_cellOf V y.1)
    have h3 : ¬ Subtype.val ⁻¹' (cellOf V y.1).carrier ⊆ M := fun h => hyZ (Or.inl (h hyc))
    exact ⟨⟨⟨cellOf V y.1, y.1, y.2, rfl⟩,
      (show (cellOf V y.1).free.card = d by omega), h3⟩, hyc⟩
  have hDsk (i : I) : D i ⊆ TopologicalMicrobundle.skeleton V (d + 1) := by
    intro y hy
    obtain ⟨x, hx, hxc⟩ := i.1.2
    have hyx : y.1 ∈ (cellOf V x).carrier := by
      rw [hxc]
      exact hy
    obtain ⟨-, -, hf, -⟩ := cellOf_of_mem_carrier hV hx hyx
    have h := Finset.card_le_card hf
    rw [hxc, i.2.1] at h
    exact Nat.lt_succ_of_le h
  have hdata (i : I) : ∃ (e : Disk d ≃ₜ D i) (G : MFrame γ (Disk d)) (τ : Disk d × (Fin n → ℝ) → E)
      (κ : E → Fin n → ℝ), Continuous τ ∧ (∀ x v, τ (x, v) ∈ T.total) ∧
      (∀ x v, ξ.projection (τ (x, v)) = (e x).1) ∧ (∀ x, τ (x, 0) = ξ.sectionMap (e x).1) ∧
      (∀ x, Injective fun v => τ (x, v)) ∧
      (∀ x, O.source (e x).1 fun v => τ (x, v)) ∧ FramePositive O.target G ∧
      ContinuousOn κ (T.total ∩ ξ.projection ⁻¹' D i) ∧
      (∀ z ∈ T.total, ∀ x, ξ.projection z = (e x).1 → τ (x, κ z) = z) ∧
      (∀ x, (e x).1 ∈ Z ↔ ‖x.1‖ = 1) ∧
      ∀ x, ‖x.1‖ = 1 → G.base x = F.base (e x).1 ∧ ∀ v, G.toFun (x, v) = F.toFun (τ (x, v)) := by
    obtain ⟨e₀, he₀⟩ := isDisk_cell i.1.1 i.2.1
    let e₁ : i.1.1.carrier ≃ₜ D i :=
      { toFun := fun y => ⟨⟨y.1, hsub i y.2⟩, y.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let e : Disk d ≃ₜ D i := e₀.trans e₁
    have heZ (x : Disk d) : (e x).1 ∈ Z ↔ ‖x.1‖ = 1 := by
      rw [hout i (e x).1 (e x).2, he₀]
      rfl
    obtain ⟨τ₀, hτc₀, hτm₀, hτp₀, hτ0₀, hτi₀, κ₀, hκc₀, hκ₀⟩ :=
      exists_trivial_over (T := T) (D i) (hDc i) e
    have hframe₀ (x : Disk d) : IsFiberFrame ξ (e x).1 fun v => τ₀ (x, v) :=
      ⟨hτc₀.comp (continuous_const.prodMk continuous_id), fun v => hτp₀ x v, hτ0₀ x, hτi₀ x⟩
    have hsign : ∃ σ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), σ 0 = 0 ∧ ∀ x : Disk d,
        O.source (e x).1 fun v => τ₀ (x, σ v) := by
      have : PathConnectedSpace (Disk d) := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_closedBall (0 : Fin d → ℝ) 1).isPathConnected
          ⟨0, mem_closedBall_self zero_le_one⟩)
      have x₀ : Disk d := ⟨0, mem_closedBall_self zero_le_one⟩
      obtain ⟨σ, hσ0, hσ⟩ := O.source_adjust _ _ (hframe₀ x₀)
      refine ⟨σ, hσ0, fun x => ?_⟩
      let p := PathConnectedSpace.somePath x₀ x
      have h := O.source_homotopy (fun t => (e (p t)).1)
        ⟨fun w => τ₀ (p w.1, σ w.2), hτc₀.comp ((p.continuous.comp continuous_fst).prodMk
          (σ.continuous.comp continuous_snd))⟩ (fun t =>
            ⟨hτc₀.comp ((continuous_const (y := p t)).prodMk σ.continuous),
              fun v => hτp₀ _ _, by
              change τ₀ (p t, σ 0) = _
              rw [hσ0]
              exact hτ0₀ _, fun v w h => σ.injective (hτi₀ _ h)⟩) (by
                change O.source (e (p 0)).1 fun v => τ₀ (p 0, σ v)
                rw [p.source]
                exact hσ) 1
      change O.source (e (p 1)).1 (fun v => τ₀ (p 1, σ v)) at h
      rwa [p.target] at h
    obtain ⟨σ, hσ0, hσ⟩ := hsign
    let τ : Disk d × (Fin n → ℝ) → E := fun w => τ₀ (w.1, σ w.2)
    let κ : E → Fin n → ℝ := fun z => σ.symm (κ₀ z)
    have hτc : Continuous τ := hτc₀.comp (continuous_fst.prodMk (σ.continuous.comp continuous_snd))
    have hτm : ∀ x v, τ (x, v) ∈ T.total := fun x v => hτm₀ _ _
    have hτp : ∀ x v, ξ.projection (τ (x, v)) = (e x).1 := fun x v => hτp₀ _ _
    have hτ0 : ∀ x, τ (x, 0) = ξ.sectionMap (e x).1 := fun x => by
      change τ₀ (x, σ 0) = _
      rw [hσ0]
      exact hτ0₀ x
    have hτi : ∀ x, Injective fun v => τ (x, v) := fun x v w h => σ.injective (hτi₀ x h)
    have hκc : ContinuousOn κ (T.total ∩ ξ.projection ⁻¹' D i) :=
      σ.symm.continuous.comp_continuousOn hκc₀
    have hκ : ∀ z ∈ T.total, ∀ x, ξ.projection z = (e x).1 → τ (x, κ z) = z := fun z hz x hzx => by
      change τ₀ (x, σ (σ.symm (κ₀ z))) = z
      rw [σ.apply_symm_apply]
      exact hκ₀ z hz x hzx
    let A : Set (Disk d) := {x | 1 / 2 ≤ ‖x.1‖}
    have hpos (x : A) : 0 < ‖x.1.1‖ := lt_of_lt_of_le (by norm_num) x.2
    have hrn (x : A) : ‖‖x.1.1‖⁻¹ • x.1.1‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos x).ne']
    have hrm (x : A) : ‖x.1.1‖⁻¹ • x.1.1 ∈ closedBall (0 : Fin d → ℝ) 1 := by
      rw [mem_closedBall_zero_iff, hrn]
    have hrc : Continuous fun x : A => ‖x.1.1‖⁻¹ • x.1.1 :=
      ((continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀
        fun x => (hpos x).ne').smul (continuous_subtype_val.comp continuous_subtype_val)
    let radial : C(A, Disk d) := ⟨fun x => ⟨_, hrm x⟩, hrc.subtype_mk hrm⟩
    have hrZ (x : A) : (e (radial x)).1 ∈ Z := (heZ _).mpr (hrn x)
    have hmemT (x : A) (v : Fin n → ℝ) :
        τ (radial x, v) ∈ T.total ∩ ξ.projection ⁻¹' Z :=
      ⟨hτm _ _, by rw [mem_preimage, hτp]; exact hrZ x⟩
    let Fr : MFrame γ A :=
      { base := ⟨fun x => F.base (e (radial x)).1, F.continuousOn_base.comp_continuous
          (continuous_subtype_val.comp (e.continuous.comp radial.continuous)) hrZ⟩
        toFun := ⟨fun w => F.toFun (τ (radial w.1, w.2)), F.continuousOn.comp_continuous
          (hτc.comp ((radial.continuous.comp continuous_fst).prodMk continuous_snd))
          fun w => hmemT _ _⟩
        projection := fun x v => by
          have h := F.projection _ (hτm (radial x) v) (by rw [hτp]; exact hrZ x)
          rw [hτp] at h
          exact h
        zero := fun x => by
          change F.toFun (τ (radial x, 0)) = γ.sectionMap (F.base (e (radial x)).1)
          rw [hτ0]
          exact F.zero _ (hrZ x)
        injective := fun x v w h => by
          refine hτi (radial x) (F.injOn _ (hτm _ _) _ (hτm _ _) ?_ ?_ h)
          · rw [hτp, hτp]
          · rw [hτp]
            exact hrZ x }
    have hFr : FramePositive O.target Fr := fun x => by
      have h := F.positive _ (hrZ x) (fun v => τ (radial x, v))
        ⟨hτc.comp (continuous_const.prodMk continuous_id), fun v => hτp _ _, hτ0 _, hτi _⟩
        (fun v => hτm _ _) (hσ _)
      exact h
    obtain ⟨G, hGp, hG⟩ := exists_disk_extension O.target_homotopy hsph hpt d Fr hFr
    have hb (x : Disk d) (hx : ‖x.1‖ = 1) (v : Fin n → ℝ) :
        G.toFun (x, v) = F.toFun (τ (x, v)) := by
      rw [hG x (by rw [hx]; norm_num) v]
      change F.toFun (τ (radial ⟨x, _⟩, v)) = _
      have h : radial ⟨x, show 1 / 2 ≤ ‖x.1‖ by rw [hx]; norm_num⟩ = x := by
        refine Subtype.ext ?_
        change ‖x.1‖⁻¹ • x.1 = x.1
        rw [hx, inv_one, one_smul]
      rw [h]
    refine ⟨e, G, τ, κ, hτc, hτm, hτp, hτ0, hτi, hσ, hGp, hκc, hκ, heZ,
      fun x hx => ⟨?_, hb x hx⟩⟩
    have hz : (e x).1 ∈ Z := (heZ x).mpr hx
    rw [← G.projection x 0, hb x hx, hτ0]
    rw [F.zero _ hz, γ.projection_section]
  choose e G τ κ hτc hτm hτp hτ0 hτi hτs hGp hκc hκ heZ hbd using hdata
  let pre : (i : I) → (y : V) → y ∈ D i → Disk d := fun i y hy => (e i).symm ⟨y, hy⟩
  have hpre (i : I) (y : V) (hy : y ∈ D i) : (e i (pre i y hy)).1 = y :=
    congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hy⟩)
  let base : V → B := fun y =>
    if y ∈ Z then F.base y
    else if h : ∃ i, y ∈ D i then (G h.choose).base (pre h.choose y h.choose_spec)
    else F.base y
  let f : E → E' := fun z =>
    if ξ.projection z ∈ Z then F.toFun z
    else if h : ∃ i, ξ.projection z ∈ D i then
      (G h.choose).toFun (pre h.choose _ h.choose_spec, κ h.choose z)
    else F.toFun z
  have hbZ (y : V) (hy : y ∈ Z) : base y = F.base y := ite_eq_left hy
  have hfZ (z : E) (hz : ξ.projection z ∈ Z) : f z = F.toFun z := ite_eq_left hz
  have hbD (i : I) (y : V) (hy : y ∈ D i) : base y = (G i).base (pre i y hy) := by
    by_cases hz : y ∈ Z
    · rw [hbZ y hz]
      have h1 : ‖(pre i y hy).1‖ = 1 := (heZ i _).mp (by rw [hpre]; exact hz)
      rw [(hbd i _ h1).1, hpre]
    · have h : ∃ j, y ∈ D j := ⟨i, hy⟩
      simp only [base, ite_eq_right hz, dite_eq_left h]
      have key : ∀ j (hj : y ∈ D j), j = i →
          (G j).base (pre j y hj) = (G i).base (pre i y hy) := by
        rintro j hj rfl
        rfl
      exact key _ h.choose_spec (hunique _ _ y h.choose_spec hy hz)
  have hfD (i : I) (z : E) (hzT : z ∈ T.total) (hy : ξ.projection z ∈ D i) :
      f z = (G i).toFun (pre i _ hy, κ i z) := by
    by_cases hz : ξ.projection z ∈ Z
    · rw [hfZ z hz]
      have h1 : ‖(pre i _ hy).1‖ = 1 := (heZ i _).mp (by rw [hpre]; exact hz)
      rw [(hbd i _ h1).2, hκ i z hzT _ (hpre i _ hy).symm]
    · have h : ∃ j, ξ.projection z ∈ D j := ⟨i, hy⟩
      simp only [f, ite_eq_right hz, dite_eq_left h]
      have key : ∀ j (hj : ξ.projection z ∈ D j), j = i →
          (G j).toFun (pre j _ hj, κ j z) = (G i).toFun (pre i _ hy, κ i z) := by
        rintro j hj rfl
        rfl
      exact key _ h.choose_spec (hunique _ _ _ h.choose_spec hy hz)
  have hZ' : M ∪ TopologicalMicrobundle.skeleton V (d + 1) = Z ∪ ⋃ i, D i := by
    ext y
    constructor
    · intro hy
      by_cases hz : y ∈ Z
      · exact Or.inl hz
      · exact Or.inr (mem_iUnion.mpr (hcover y hy hz))
    · rintro (h | h)
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Nat.lt_succ_of_lt h)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact Or.inr (hDsk i hi)
  have hbc : ContinuousOn base (M ∪ TopologicalMicrobundle.skeleton V (d + 1)) := by
    rw [hZ']
    have h1 : ContinuousOn base Z := F.continuousOn_base.congr fun y hy => hbZ y hy
    have h2 (i : I) : ContinuousOn base (D i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e1 : (D i).domRestrict base = fun y => (G i).base ((e i).symm y) :=
        funext fun y => hbD i y.1 y.2
      rw [e1]
      exact (G i).base.continuous.comp (e i).symm.continuous
    exact h1.union_of_isClosed
      (hDf.continuousOn_iUnion (fun i => (hDc i).isClosed) h2) hZ
      (hDf.isClosed_iUnion fun i => (hDc i).isClosed)
  have hfc : ContinuousOn f
      (T.total ∩ ξ.projection ⁻¹' (M ∪ TopologicalMicrobundle.skeleton V (d + 1))) := by
    let g : T.total → E' := fun z => f z.1
    let q : T.total → V := fun z => ξ.projection z.1
    have hq : Continuous q := ξ.projection.continuous.comp continuous_subtype_val
    have h1 : ContinuousOn g (q ⁻¹' Z) := by
      have h : ContinuousOn (fun z : T.total => F.toFun z.1) (q ⁻¹' Z) :=
        F.continuousOn.comp continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hz⟩
      exact h.congr fun z hz => hfZ z.1 hz
    have h2 (i : I) : ContinuousOn g (q ⁻¹' D i) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e1 : (q ⁻¹' D i).domRestrict g =
          fun z => (G i).toFun ((e i).symm ⟨q z.1, z.2⟩, κ i z.1.1) :=
        funext fun z => hfD i z.1.1 z.1.2 z.2
      rw [e1]
      have hk : Continuous fun z : q ⁻¹' D i => κ i z.1.1 :=
        (hκc i).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
          fun z => ⟨z.1.2, z.2⟩
      exact (G i).toFun.continuous.comp (((e i).symm.continuous.comp
        (Continuous.subtype_mk (hq.comp continuous_subtype_val) _)).prodMk hk)
    have hqf : LocallyFinite fun i => q ⁻¹' D i := hDf.preimage_continuous hq
    have h3 : ContinuousOn g (q ⁻¹' Z ∪ ⋃ i, q ⁻¹' D i) :=
      h1.union_of_isClosed (hqf.continuousOn_iUnion (fun i => (hDc i).isClosed.preimage hq) h2)
        (hZ.preimage hq) (hqf.isClosed_iUnion fun i => (hDc i).isClosed.preimage hq)
    rw [continuousOn_iff_continuous_domRestrict]
    have hm (z : (T.total ∩ ξ.projection ⁻¹' (M ∪ TopologicalMicrobundle.skeleton V (d + 1)) :
        Set E)) : (⟨z.1, z.2.1⟩ : T.total) ∈ q ⁻¹' Z ∪ ⋃ i, q ⁻¹' D i := by
      have h : ξ.projection z.1 ∈ Z ∪ ⋃ i, D i := (Set.ext_iff.mp hZ' _).mp z.2.2
      rcases h with h | h
      · exact Or.inl h
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨i, hi⟩)
    exact h3.comp_continuous (continuous_subtype_val.subtype_mk fun z => z.2.1) hm
  refine ⟨
    { base := base
      toFun := f
      continuousOn_base := hbc
      continuousOn := hfc
      projection := fun z hzT hz => ?_
      zero := fun y hy => ?_
      injOn := fun z hzT z' hzT' hzz hz h => ?_
      positive := fun x hx s hs hsT hsrc => ?_ },
    fun x hx => hbZ x (Or.inl hx), fun z _ hz => hfZ z (Or.inl hz)⟩
  · by_cases hzZ : ξ.projection z ∈ Z
    · rw [hfZ z hzZ, hbZ _ hzZ]
      exact F.projection z hzT hzZ
    · obtain ⟨i, hi⟩ := hcover _ hz hzZ
      rw [hfD i z hzT hi, hbD i _ hi]
      exact (G i).projection _ _
  · by_cases hyZ : y ∈ Z
    · have h : ξ.projection (ξ.sectionMap y) ∈ Z := by
        rw [ξ.projection_section]
        exact hyZ
      rw [hfZ _ h, hbZ _ hyZ]
      exact F.zero y hyZ
    · obtain ⟨i, hi⟩ := hcover _ hy hyZ
      have hp : ξ.projection (ξ.sectionMap y) ∈ D i := by
        rw [ξ.projection_section]
        exact hi
      have he : (e i (pre i _ hp)).1 = y := (hpre i _ hp).trans (ξ.projection_section y)
      have hk : κ i (ξ.sectionMap y) = 0 := by
        refine hτi i (pre i _ hp) ?_
        change τ i (_, κ i (ξ.sectionMap y)) = τ i (_, 0)
        rw [hκ i _ (T.section_mem y) _ (hpre i _ hp).symm, hτ0, he]
      rw [hfD i _ (T.section_mem y) hp, hk, (G i).zero, hbD i y hi]
      have key : ∀ y' (h' : y' ∈ D i), y' = y →
          γ.sectionMap ((G i).base (pre i y' h')) = γ.sectionMap ((G i).base (pre i y hi)) := by
        rintro y' h' rfl
        rfl
      exact key _ hp (ξ.projection_section y)
  · by_cases hzZ : ξ.projection z ∈ Z
    · rw [hfZ z hzZ, hfZ z' (hzz ▸ hzZ)] at h
      exact F.injOn z hzT z' hzT' hzz hzZ h
    · obtain ⟨i, hi⟩ := hcover _ hz hzZ
      have hi' : ξ.projection z' ∈ D i := hzz ▸ hi
      rw [hfD i z hzT hi, hfD i z' hzT' hi'] at h
      have key : ∀ y' (h' : y' ∈ D i), y' = ξ.projection z →
          pre i y' h' = pre i _ hi := by
        rintro y' h' rfl
        rfl
      rw [key _ hi' hzz.symm] at h
      have hk : κ i z = κ i z' := (G i).injective _ h
      rw [← hκ i z hzT _ (hpre i _ hi).symm, ← hκ i z' hzT' (pre i _ hi)
        ((hpre i _ hi).trans hzz).symm, hk]
  · by_cases hxZ : x ∈ Z
    · have e1 : f ∘ s = F.toFun ∘ s := funext fun v => hfZ _ (by rw [hs.projection]; exact hxZ)
      rw [e1, hbZ x hxZ]
      exact F.positive x hxZ s hs hsT hsrc
    · obtain ⟨i, hi⟩ := hcover x hx hxZ
      set y := pre i x hi
      have hey : (e i y).1 = x := hpre i x hi
      have hfr : IsFiberFrame ξ x fun v => τ i (y, v) :=
        ⟨(hτc i).comp (continuous_const.prodMk continuous_id),
          fun v => (hτp i y v).trans hey, (hτ0 i y).trans (congrArg _ hey), hτi i y⟩
      have hkt (v) : κ i (τ i (y, v)) = v :=
        hτi i y (hκ i _ (hτm i _ _) y (hτp i _ _))
      set g : E → E' := fun z => (G i).toFun (y, κ i z)
      have hg' : g ∘ (fun v => τ i (y, v)) = fun v => (G i).toFun (y, v) :=
        funext fun v => congrArg (fun w => (G i).toFun (y, w)) (hkt v)
      have hfs : f ∘ s = g ∘ s := funext fun v => by
        have hp : ξ.projection (s v) ∈ D i := by
          rw [hs.projection]
          exact hi
        have h := hfD i (s v) (hsT v) hp
        have key : ∀ x' (h' : x' ∈ D i), x' = x → pre i x' h' = y := by
          rintro x' h' rfl
          rfl
        rw [key _ hp (hs.projection v)] at h
        exact h
      have hrange : range s ⊆ range fun v => τ i (y, v) := by
        rintro _ ⟨v, rfl⟩
        exact ⟨κ i (s v), hκ i _ (hsT v) y ((hs.projection v).trans hey.symm)⟩
      have hgc : ContinuousOn g (range fun v => τ i (y, v)) := by
        refine (G i).toFun.continuous.comp_continuousOn
          (continuousOn_const.prodMk ((hκc i).mono ?_))
        rintro _ ⟨v, rfl⟩
        refine ⟨hτm i _ _, ?_⟩
        rw [mem_preimage, hτp, hey]
        exact hi
      have hb : base x = (G i).base y := hbD i x hi
      rw [hfs, hb]
      refine O.transport x _ s _ g hs hfr hsrc (hey ▸ hτs i y) hrange hgc (fun v => ?_) ?_
        (fun v w h => ?_) ?_
      · change γ.projection ((g ∘ fun v => τ i (y, v)) v) = _
        rw [hg']
        exact (G i).projection _ _
      · change (g ∘ fun v => τ i (y, v)) 0 = _
        rw [hg']
        exact (G i).zero _
      · rw [hg'] at h
        exact (G i).injective _ h
      · rw [hg']
        exact hGp i y

end Induction

theorem exists_classifyingMap_of_sphereTrivial {γ : TopologicalMicrobundle B E' (Fin n → ℝ)}
    (hγ : IsFiberBundle γ) {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (ξ : TopologicalMicrobundle X E (Fin n → ℝ)) (O : FrameOrientation γ ξ)
    (hsph : SphereTrivial γ O.target) (hpt : ∃ c : MFrame γ PUnit.{1}, FramePositive O.target c)
    (hX : IsEuclideanNeighborhoodRetract X)
    (C U : Set X) (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U) (φ₀ : C(U, B))
    (f₀ : MicrobundleMap (ξ.restrict U) γ φ₀)
    (hf₀ : ∀ (x : U) (s : (Fin n → ℝ) → ξ.projection ⁻¹' U), (∀ v, s v ∈ f₀.domain) →
      IsFiberFrame ξ x.1 (fun v => (s v).1) → O.source x.1 (fun v => (s v).1) →
        O.target (φ₀ x) (f₀.toFun ∘ s)) :
    ∃ (φ : C(X, B)) (f : MicrobundleMap ξ γ φ) (W : Set E),
      (IsOpen W ∧ ξ.sectionMap '' C ⊆ W ∧ ∀ z ∈ W, ∃ h : ξ.projection z ∈ U,
        z ∈ f.domain ∧ (⟨z, h⟩ : ξ.projection ⁻¹' U) ∈ f₀.domain ∧
          f.toFun z = f₀.toFun ⟨z, h⟩) ∧
      ∀ (x : X) (s : (Fin n → ℝ) → E), (∀ v, s v ∈ f.domain) → IsFiberFrame ξ x s →
        O.source x s → O.target (φ x) (f.toFun ∘ s) := by
  classical
  obtain ⟨N₀, V₀, hV₀, i, r, hri⟩ := hX
  set C' : Set (Fin N₀ → ℝ) := Subtype.val '' (r ⁻¹' C)
  set U' : Set (Fin N₀ → ℝ) := Subtype.val '' (r ⁻¹' U)
  have hU' : IsOpen U' := hV₀.isOpenMap_subtype_val _ (hU.preimage r.continuous)
  set ρ : (Fin N₀ → ℝ) → ℝ := fun y => (min 1 (infEDist y C' + infEDist y U'ᶜ)).toReal / 8
  have hρ : Continuous ρ := by
    refine Continuous.div_const ?_ _
    refine ENNReal.continuousOn_toReal.comp_continuous (continuous_const.min
      (continuous_infEDist.add continuous_infEDist)) fun y => ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hρ0 (y : V₀) : 0 < ρ y.1 := by
    refine div_pos (ENNReal.toReal_pos ?_
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))) (by norm_num)
    refine (lt_min zero_lt_one (pos_iff_ne_zero.mpr fun h => ?_)).ne'
    obtain ⟨h1, h2⟩ := add_eq_zero.mp h
    have h3 : y ∈ r ⁻¹' C := by
      have h4 : y ∈ closure (r ⁻¹' C) := by
        rw [closure_subtype]
        exact mem_closure_iff_infEDist_zero.mpr h1
      rwa [(hC.preimage r.continuous).closure_eq] at h4
    have h5 : y.1 ∈ U'ᶜ := by
      rw [← hU'.isClosed_compl.closure_eq]
      exact mem_closure_iff_infEDist_zero.mpr h2
    exact h5 ⟨y, hCU h3, rfl⟩
  set V : Set (Fin (N₀ + 1) → ℝ) := {w | Fin.init w ∈ V₀ ∧ |w (Fin.last N₀)| < ρ (Fin.init w)}
  have hinit : Continuous fun w : Fin (N₀ + 1) → ℝ => Fin.init w :=
    continuous_pi fun _ => continuous_apply _
  have hV : IsOpen V := (hV₀.preimage hinit).inter
    (isOpen_lt (continuous_apply (Fin.last N₀)).abs (hρ.comp hinit))
  let pr : C(V, V₀) := ⟨fun w => ⟨Fin.init w.1, w.2.1⟩,
    Continuous.subtype_mk (hinit.comp continuous_subtype_val) _⟩
  have hj (x : X) : Fin.snoc (α := fun _ => ℝ) (i x).1 0 ∈ V := by
    refine ⟨by rw [Fin.init_snoc]; exact (i x).2, ?_⟩
    rw [Fin.snoc_last, Fin.init_snoc, abs_zero]
    exact hρ0 _
  let j : C(X, V) := ⟨fun x => ⟨Fin.snoc (α := fun _ => ℝ) (i x).1 0, hj x⟩,
    Continuous.subtype_mk (Continuous.finSnoc (continuous_subtype_val.comp i.continuous)
      continuous_const) _⟩
  let R : C(V, X) := r.comp pr
  have hRj (x : X) : R (j x) = x := by
    have h : pr (j x) = i x := by
      refine Subtype.ext ?_
      change Fin.init (Fin.snoc (α := fun _ => ℝ) (i x).1 0) = (i x).1
      rw [Fin.init_snoc]
    change r (pr (j x)) = x
    rw [h, hri]
  set η := ξ.comap R
  set Q : Set (cellOf V '' V) := {c | ((Subtype.val ⁻¹' c.1.carrier : Set V) ∩ R ⁻¹' C).Nonempty}
  set M : Set V := ⋃ c : Q, Subtype.val ⁻¹' c.1.1.carrier
  have hsub (c : cellOf V '' V) : c.1.carrier ⊆ V :=
    TopologicalMicrobundle.carrier_subset_of_mem_image hV c.2
  have hDc (c : cellOf V '' V) : IsClosed (Subtype.val ⁻¹' c.1.carrier : Set V) :=
    (TopologicalMicrobundle.isCompact_carrier _).isClosed.preimage continuous_subtype_val
  have hDf : LocallyFinite fun c : cellOf V '' V => (Subtype.val ⁻¹' c.1.carrier : Set V) :=
    TopologicalMicrobundle.locallyFinite_carrier hV
  have hM : IsClosed M := (hDf.comp_injective (g := (Subtype.val : Q → cellOf V '' V))
    Subtype.val_injective).isClosed_iUnion fun c => hDc c.1
  have hcell (y : V) : y.1 ∈ (cellOf V y.1).carrier :=
    (cellOf V y.1).interior_subset_carrier (mem_interior_cellOf V y.1)
  have hMc (y : V) (hy : y ∈ M) : Subtype.val ⁻¹' (cellOf V y.1).carrier ⊆ M := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp hy
    obtain ⟨x, hx, hxc⟩ := c.1.2
    have h := (cellOf_of_mem_carrier hV hx (show y.1 ∈ (cellOf V x).carrier by
      rw [hxc]; exact hc)).2.1
    rw [hxc] at h
    exact fun w hw => mem_iUnion.mpr ⟨c, h hw⟩
  have hMU (y : V) (hy : y ∈ M) : R y ∈ U := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp hy
    obtain ⟨p, hpc, hpC⟩ := c.2
    obtain ⟨x, hx, hxc⟩ := c.1.2
    obtain ⟨m, hm, hxm⟩ := level_mem hV hx
    set k := level V x
    have hcube : c.1.1.carrier ⊆ cube k m := by
      rw [← hxc]
      exact carrier_cellOf_subset_cube rfl hxm
    have hp := hcube hpc
    have hyc := hcube hc
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    set s : ℝ := (2 ^ k)⁻¹
    have hs : 0 < s := inv_pos.mpr h2
    have h2s : (2 : ℝ) ^ k * s = 1 := mul_inv_cancel₀ h2.ne'
    have hshift (ε : ℝ) (hε : ε = s ∨ ε = -s) : |p.1 (Fin.last N₀) + ε| < ρ (pr p).1 := by
      set w : Fin (N₀ + 1) → ℝ := Function.update p.1 (Fin.last N₀) (p.1 (Fin.last N₀) + ε)
      have hw : w ∈ V := by
        refine hm.1 w fun l => ?_
        have hl := hp l
        by_cases h : l = Fin.last N₀
        · subst h
          simp only [w, Function.update_self]
          rw [mul_add]
          rcases hε with rfl | rfl
          · rw [h2s]
            exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
          · rw [mul_neg, h2s]
            exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
        · simp only [w, Function.update_of_ne h]
          exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
      have h1 : Fin.init w = Fin.init p.1 := funext fun l => by
        simp only [Fin.init, w, Function.update_of_ne (Fin.castSucc_lt_last l).ne]
      have h3 := hw.2
      rw [h1] at h3
      change |p.1 (Fin.last N₀) + ε| < ρ (Fin.init p.1)
      simpa only [w, Function.update_self] using h3
    have hsρ : s < ρ (pr p).1 := by
      rcases le_total 0 (p.1 (Fin.last N₀)) with h | h
      · have h1 := hshift s (Or.inl rfl)
        exact lt_of_le_of_lt (le_trans (by linarith) (le_abs_self _)) h1
      · have h1 := hshift (-s) (Or.inr rfl)
        exact lt_of_le_of_lt (le_trans (by linarith) (neg_le_abs _)) h1
    have hd : dist (pr y).1 (pr p).1 ≤ s := by
      refine (dist_pi_le_iff hs.le).mpr fun l => ?_
      have h1 := hyc l.castSucc
      have h3 := hp l.castSucc
      change dist (y.1 l.castSucc) (p.1 l.castSucc) ≤ s
      rw [Real.dist_eq, abs_le]
      constructor
      · refine le_of_mul_le_mul_left ?_ h2
        rw [mul_neg, h2s, mul_sub]
        linarith [h1.1, h3.2]
      · refine le_of_mul_le_mul_left ?_ h2
        rw [h2s, mul_sub]
        linarith [h1.2, h3.1]
    have hpC' : (pr p).1 ∈ C' := ⟨pr p, hpC, rfl⟩
    have hyU : (pr y).1 ∈ U' := by
      by_contra h
      have h1 : infEDist (pr p).1 U'ᶜ ≤ ENNReal.ofReal s :=
        (infEDist_le_edist_of_mem (show (pr y).1 ∈ U'ᶜ from h)).trans (by
          rw [edist_comm, edist_dist]
          exact ENNReal.ofReal_le_ofReal hd)
      have h3 : ρ (pr p).1 ≤ s / 8 := by
        refine div_le_div_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hs.le ?_) (by norm_num)
        rw [infEDist_zero_of_mem hpC', zero_add]
        exact (min_le_right _ _).trans h1
      linarith
    obtain ⟨u, hu, he⟩ := hyU
    have h : pr y = u := Subtype.ext he.symm
    change r (pr y) ∈ U
    rw [h]
    exact hu
  have hCM (y : V) (hy : R y ∈ C) : y ∈ interior M := by
    set K : Set V := ⋃ c : {c : cellOf V '' V | y ∉ (Subtype.val ⁻¹' c.1.carrier : Set V)},
      Subtype.val ⁻¹' c.1.1.carrier
    have hK : IsClosed K := (hDf.comp_injective (g := (Subtype.val :
      {c : cellOf V '' V | y ∉ (Subtype.val ⁻¹' c.1.carrier : Set V)} → cellOf V '' V))
      Subtype.val_injective).isClosed_iUnion fun c => hDc c.1
    have hyK : y ∈ Kᶜ := by
      intro h
      obtain ⟨c, hc⟩ := mem_iUnion.mp h
      exact c.2 hc
    refine mem_interior.mpr ⟨Kᶜ, fun w hw => ?_, hK.isOpen_compl, hyK⟩
    set c : cellOf V '' V := ⟨cellOf V w.1, w.1, w.2, rfl⟩
    have hyc : y ∈ (Subtype.val ⁻¹' c.1.carrier : Set V) := by
      by_contra h
      exact hw (mem_iUnion.mpr ⟨⟨c, h⟩, hcell w⟩)
    exact mem_iUnion.mpr ⟨⟨c, y, hyc, hy⟩, hcell w⟩
  have b₀ : B := hpt.choose.base PUnit.unit
  set D₀ : Set {z : V × E // R z.1 = ξ.projection z.2} :=
    {z | z.1.1 ∉ M} ∪ {z | z.1.2 ∈ Subtype.val '' f₀.domain}
  have hfo : IsOpen (Subtype.val '' f₀.domain) :=
    (hU.preimage ξ.projection.continuous).isOpenMap_subtype_val _ f₀.isOpen_domain
  have hD₀ : IsOpen D₀ := (hM.isOpen_compl.preimage (continuous_fst.comp
    continuous_subtype_val)).union (hfo.preimage (continuous_snd.comp continuous_subtype_val))
  have hsD₀ (y : V) : η.sectionMap y ∈ D₀ := by
    by_cases hy : y ∈ M
    · exact Or.inr ⟨_, f₀.section_mem ⟨R y, hMU y hy⟩, rfl⟩
    · exact Or.inl hy
  have hVr : IsEuclideanNeighborhoodRetract V :=
    ⟨N₀ + 1, V, hV, ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩
  obtain ⟨T, hT⟩ := exists_euclideanBundleNeighborhood_subset η hVr hD₀ hsD₀
  have hdom (z) (hz : z ∈ T.total) (hzM : η.projection z ∈ M) :
      ∃ h : ξ.projection z.1.2 ∈ U, (⟨z.1.2, h⟩ : ξ.projection ⁻¹' U) ∈ f₀.domain := by
    rcases hT hz with h | ⟨w, hw, he⟩
    · exact absurd hzM h
    · have h1 : ξ.projection z.1.2 ∈ U := by
        rw [← he]
        exact w.2
      refine ⟨h1, ?_⟩
      have h2 : (⟨z.1.2, h1⟩ : ξ.projection ⁻¹' U) = w := Subtype.ext he.symm
      rw [h2]
      exact hw
  let base₀ : V → B := fun y => if h : R y ∈ U then φ₀ ⟨R y, h⟩ else b₀
  let f₁ : {z : V × E // R z.1 = ξ.projection z.2} → E' := fun z =>
    if h : ξ.projection z.1.2 ∈ U then f₀.toFun ⟨z.1.2, h⟩ else γ.sectionMap b₀
  have hf₁ (z) (h : ξ.projection z.1.2 ∈ U) : f₁ z = f₀.toFun ⟨z.1.2, h⟩ := dite_eq_left h
  have hsk : M ∪ TopologicalMicrobundle.skeleton V 0 = M := by
    refine union_eq_self_of_subset_right fun y hy => ?_
    exact absurd (show (cellOf V y.1).free.card < 0 from hy) (Nat.not_lt_zero _)
  have hbase₀ : ContinuousOn base₀ M := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e1 : M.domRestrict base₀ = fun y => φ₀ ⟨R y.1, hMU _ y.2⟩ :=
      funext fun y => dite_eq_left (hMU _ y.2)
    rw [e1]
    exact φ₀.continuous.comp (Continuous.subtype_mk (R.continuous.comp continuous_subtype_val) _)
  have hf₁c : ContinuousOn f₁ (T.total ∩ η.projection ⁻¹' M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e1 : (T.total ∩ η.projection ⁻¹' M).domRestrict f₁ = fun z =>
        f₀.toFun ⟨z.1.1.2, (hdom _ z.2.1 z.2.2).choose⟩ :=
      funext fun z => hf₁ _ _
    rw [e1]
    refine f₀.continuousOn.comp_continuous (Continuous.subtype_mk
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _)
      fun z => (hdom _ z.2.1 z.2.2).choose_spec
  have hproj₀ (z) (hz : z ∈ T.total) (hzM : η.projection z ∈ M) :
      γ.projection (f₁ z) = base₀ (η.projection z) := by
    obtain ⟨h, hd⟩ := hdom z hz hzM
    have hRz : R (η.projection z) = ξ.projection z.1.2 := z.2
    rw [hf₁ z h, f₀.projection_eq _ hd]
    have hb : base₀ (η.projection z) = φ₀ ⟨R (η.projection z), hMU _ hzM⟩ :=
      dite_eq_left (hMU _ hzM)
    rw [hb]
    exact congrArg φ₀ (Subtype.ext hRz.symm)
  have hzero₀ (y : V) (hy : y ∈ M) : f₁ (η.sectionMap y) = γ.sectionMap (base₀ y) := by
    have h : ξ.projection (ξ.sectionMap (R y)) ∈ U := by
      rw [ξ.projection_section]
      exact hMU y hy
    have hb : base₀ y = φ₀ ⟨R y, hMU y hy⟩ := dite_eq_left (hMU y hy)
    rw [hb]
    exact (hf₁ (η.sectionMap y) h).trans (f₀.section_eq ⟨R y, hMU y hy⟩)
  have hinj₀ (z) (hz : z ∈ T.total) (z') (hz' : z' ∈ T.total)
      (hzz : η.projection z = η.projection z') (hzM : η.projection z ∈ M) (h : f₁ z = f₁ z') :
      z = z' := by
    obtain ⟨h1, hd1⟩ := hdom z hz hzM
    obtain ⟨h2, hd2⟩ := hdom z' hz' (hzz ▸ hzM)
    rw [hf₁ z h1, hf₁ z' h2] at h
    have hx : (ξ.restrict U).projection ⟨z'.1.2, h2⟩ =
        (ξ.restrict U).projection ⟨z.1.2, h1⟩ := by
      refine Subtype.ext ?_
      change ξ.projection z'.1.2 = ξ.projection z.1.2
      rw [← z.2, ← z'.2]
      exact congrArg R hzz.symm
    have he := (f₀.isOpenEmbedding_fiber ((ξ.restrict U).projection ⟨z.1.2, h1⟩)).injective
      (a₁ := ⟨⟨⟨z.1.2, h1⟩, hd1⟩, rfl⟩) (a₂ := ⟨⟨⟨z'.1.2, h2⟩, hd2⟩, hx⟩) (Subtype.ext h)
    have h3 : z.1.2 = z'.1.2 := congrArg (fun q => q.1.1.1) he
    exact Subtype.ext (Prod.ext hzz h3)
  have hframe (y : V) (s : (Fin n → ℝ) → {z : V × E // R z.1 = ξ.projection z.2})
      (hs : IsFiberFrame η y s) : IsFiberFrame ξ (R y) fun v => (s v).1.2 := by
    have h1 (v) : (s v).1.1 = y := hs.projection v
    refine ⟨continuous_snd.comp (continuous_subtype_val.comp hs.continuous), fun v => ?_, ?_,
      fun v w h => hs.injective (Subtype.ext (Prod.ext ((h1 v).trans (h1 w).symm) h))⟩
    · rw [← (s v).2, h1]
    · rw [hs.zero]
      rfl
  let O' : FrameOrientation γ η :=
    { source := fun y s => O.source (R y) fun v => (s v).1.2
      target := O.target
      target_homotopy := O.target_homotopy
      source_homotopy := fun x τ hτ h0 t =>
        O.source_homotopy (fun t => R (x t))
          ⟨fun w => (τ w).1.2, continuous_snd.comp (continuous_subtype_val.comp τ.continuous)⟩
          (fun t => hframe _ _ (hτ t)) h0 t
      source_adjust := fun y s hs => O.source_adjust _ _ (hframe y s hs)
      transport := fun y b s s' g hs hs' h h' hr hg hgp hg0 hgi hgt => by
        classical
        let g' : E → E' := fun e =>
          if he : R y = ξ.projection e then g ⟨(y, e), he⟩ else γ.sectionMap b
        have h1 (t : (Fin n → ℝ) → {z : V × E // R z.1 = ξ.projection z.2})
            (ht : IsFiberFrame η y t) (v) : g' (t v).1.2 = g (t v) := by
          have hy : (t v).1.1 = y := ht.projection v
          have he : R y = ξ.projection (t v).1.2 := hy ▸ (t v).2
          simp only [g', dite_eq_left he]
          exact congrArg g (Subtype.ext (Prod.ext hy.symm rfl))
        have e' : g' ∘ (fun v => (s' v).1.2) = g ∘ s' := funext (h1 s' hs')
        have e : g' ∘ (fun v => (s v).1.2) = g ∘ s := funext (h1 s hs)
        have hr' : range (fun v => (s v).1.2) ⊆ range fun v => (s' v).1.2 := by
          rintro _ ⟨v, rfl⟩
          obtain ⟨w, hw⟩ := hr (mem_range_self v)
          exact ⟨w, congrArg (fun z => z.1.2) hw⟩
        have hgc : ContinuousOn g' (range fun v => (s' v).1.2) := by
          have hmem (e) (he : e ∈ range fun v => (s' v).1.2) : R y = ξ.projection e := by
            obtain ⟨v, rfl⟩ := he
            exact ((hframe y s' hs').projection v).symm
          rw [continuousOn_iff_continuous_domRestrict]
          have hi : Continuous fun e : range fun v => (s' v).1.2 =>
              (⟨(y, e.1), hmem _ e.2⟩ : {z : V × E // R z.1 = ξ.projection z.2}) :=
            (continuous_const.prodMk continuous_subtype_val).subtype_mk _
          have hgr : ∀ e : range fun v => (s' v).1.2,
              (⟨(y, e.1), hmem _ e.2⟩ : {z : V × E // R z.1 = ξ.projection z.2}) ∈ range s' := by
            rintro ⟨_, v, rfl⟩
            exact ⟨v, Subtype.ext (Prod.ext (hs'.projection v) rfl)⟩
          have e1 : (range fun v => (s' v).1.2).domRestrict g' =
              fun e => g ⟨(y, e.1), hmem _ e.2⟩ :=
            funext fun e => dite_eq_left (hmem _ e.2)
          rw [e1]
          exact hg.comp_continuous hi hgr
        have hfin := O.transport (R y) b _ _ g' (hframe y s hs) (hframe y s' hs') h h' hr' hgc
          (fun v => by rw [h1 s' hs']; exact hgp v) (by rw [h1 s' hs']; exact hg0)
          (by rw [e']; exact hgi) (by rw [e']; exact hgt)
        rwa [e] at hfin }
  have hpos₀ (y : V) (hy : y ∈ M) (s : (Fin n → ℝ) → {z : V × E // R z.1 = ξ.projection z.2})
      (hs : IsFiberFrame η y s) (hsT : ∀ v, s v ∈ T.total) (hsrc : O'.source y s) :
      O'.target (base₀ y) (f₁ ∘ s) := by
    have hsp (v) : η.projection (s v) = y := hs.projection v
    have hd (v) := hdom (s v) (hsT v) (hsp v ▸ hy)
    have h := hf₀ ⟨R y, hMU y hy⟩ (fun v => ⟨(s v).1.2, (hd v).choose⟩)
      (fun v => (hd v).choose_spec) (hframe y s hs) hsrc
    have hb : base₀ y = φ₀ ⟨R y, hMU y hy⟩ := dite_eq_left (hMU y hy)
    have e1 : f₁ ∘ s = f₀.toFun ∘ fun v => ⟨(s v).1.2, (hd v).choose⟩ :=
      funext fun v => hf₁ _ _
    rw [hb, e1]
    exact h
  let F₀ : PartialMap T O' (M ∪ TopologicalMicrobundle.skeleton V 0) :=
    { base := base₀
      toFun := f₁
      continuousOn_base := hsk.symm ▸ hbase₀
      continuousOn := hsk.symm ▸ hf₁c
      projection := fun z hz h => hproj₀ z hz (hsk ▸ h)
      zero := fun y hy => hzero₀ y (hsk ▸ hy)
      injOn := fun z hz z' hz' hzz h => hinj₀ z hz z' hz' hzz (hsk ▸ h)
      positive := fun y hy s hs hsT hsrc => hpos₀ y (hsk ▸ hy) s hs hsT hsrc }
  have hind (d : ℕ) : ∃ F : PartialMap T O' (M ∪ TopologicalMicrobundle.skeleton V d),
      ∀ z ∈ T.total, η.projection z ∈ M → F.toFun z = f₁ z := by
    induction d with
    | zero => exact ⟨F₀, fun _ _ _ => rfl⟩
    | succ d ih =>
      obtain ⟨F, hF⟩ := ih
      obtain ⟨G, -, hG⟩ := exists_extension_step O' hsph hpt hV M hM hMc d F
      exact ⟨G, fun z hz hzM => (hG z hz hzM).trans (hF z hz hzM)⟩
  obtain ⟨F, hF⟩ := hind (N₀ + 2)
  have hall : M ∪ TopologicalMicrobundle.skeleton V (N₀ + 2) = univ := by
    refine eq_univ_of_forall fun y => Or.inr ?_
    change (cellOf V y.1).free.card < N₀ + 2
    have h := (cellOf V y.1).free.card_le_univ
    rw [Fintype.card_fin] at h
    omega
  have hmemA (y : V) : y ∈ M ∪ TopologicalMicrobundle.skeleton V (N₀ + 2) :=
    hall.symm ▸ mem_univ y
  have hbc : Continuous F.base := by
    rw [← continuousOn_univ, ← hall]
    exact F.continuousOn_base
  have hfc : ContinuousOn F.toFun T.total :=
    F.continuousOn.mono fun z hz => ⟨hz, hmemA _⟩
  have hlift (e : E) : R (j (ξ.projection e)) = ξ.projection e := hRj _
  let lift : C(E, {z : V × E // R z.1 = ξ.projection z.2}) :=
    ⟨fun e => ⟨(j (ξ.projection e), e), hlift e⟩,
      Continuous.subtype_mk ((j.continuous.comp ξ.projection.continuous).prodMk continuous_id) _⟩
  have hls (x : X) : lift (ξ.sectionMap x) = η.sectionMap (j x) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change j (ξ.projection (ξ.sectionMap x)) = j x
      rw [ξ.projection_section]
    · change ξ.sectionMap x = ξ.sectionMap (R (j x))
      rw [hRj]
  let φ : C(X, B) := ⟨fun x => F.base (j x), hbc.comp j.continuous⟩
  set dom : Set E := lift ⁻¹' T.total
  have hdo : IsOpen dom := T.isOpen_total.preimage lift.continuous
  have hsec (x : X) : ξ.sectionMap x ∈ dom := by
    change lift (ξ.sectionMap x) ∈ T.total
    rw [hls]
    exact T.section_mem _
  have hpe (e : E) (he : e ∈ dom) : γ.projection (F.toFun (lift e)) = φ (ξ.projection e) :=
    F.projection _ he (hmemA _)
  have hfiber (x : X) : IsOpenEmbedding
      (fun z : {z : dom // ξ.projection z.1 = x} =>
        (⟨F.toFun (lift z.1.1), (hpe _ z.1.2).trans (congrArg φ z.2)⟩ :
          {w : E' // γ.projection w = φ x})) := by
    obtain ⟨Wc, ψ, hx, hW, hs, ht, hp, h0⟩ := T.locallyTrivial (j x)
    have hsrc (v : Fin n → ℝ) : (j x, v) ∈ ψ.source := by
      rw [hs]
      exact ⟨hx, mem_univ _⟩
    have htot (v : Fin n → ℝ) : ψ (j x, v) ∈ T.total := by
      have h := ψ.map_source (hsrc v)
      rw [ht] at h
      exact h.1
    have hpv (v : Fin n → ℝ) : η.projection (ψ (j x, v)) = j x := hp _ (hsrc v)
    have hxv (v : Fin n → ℝ) : ξ.projection (ψ (j x, v)).1.2 = x := by
      rw [← (ψ (j x, v)).2]
      change R (η.projection (ψ (j x, v))) = x
      rw [hpv, hRj]
    have hlv (v : Fin n → ℝ) : lift (ψ (j x, v)).1.2 = ψ (j x, v) := by
      refine Subtype.ext (Prod.ext ?_ rfl)
      change j (ξ.projection (ψ (j x, v)).1.2) = η.projection (ψ (j x, v))
      rw [hxv, hpv]
    have hψc : Continuous fun v : Fin n → ℝ => ψ (j x, v) :=
      ψ.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) hsrc
    have htgt (z : {z : dom // ξ.projection z.1 = x}) : lift z.1.1 ∈ ψ.target := by
      rw [ht]
      refine ⟨z.1.2, ?_⟩
      change j (ξ.projection z.1.1) ∈ Wc
      rw [z.2]
      exact hx
    have hback (z : {z : dom // ξ.projection z.1 = x}) :
        ψ (j x, (ψ.symm (lift z.1.1)).2) = lift z.1.1 := by
      have h1 : (ψ.symm (lift z.1.1)).1 = j x := by
        rw [← hp _ (ψ.map_target (htgt z)), ψ.right_inv (htgt z)]
        change j (ξ.projection z.1.1) = j x
        rw [z.2]
      rw [← h1]
      exact ψ.right_inv (htgt z)
    have hdm (v : Fin n → ℝ) : (ψ (j x, v)).1.2 ∈ dom := by
      change lift (ψ (j x, v)).1.2 ∈ T.total
      rw [hlv]
      exact htot v
    let h : (Fin n → ℝ) ≃ₜ {z : dom // ξ.projection z.1 = x} :=
      { toFun := fun v => ⟨⟨(ψ (j x, v)).1.2, hdm v⟩, hxv v⟩
        invFun := fun z => (ψ.symm (lift z.1.1)).2
        left_inv := fun v => by
          change (ψ.symm (lift (ψ (j x, v)).1.2)).2 = v
          rw [hlv, ψ.left_inv (hsrc v)]
        right_inv := fun z => by
          refine Subtype.ext (Subtype.ext ?_)
          change (ψ (j x, (ψ.symm (lift z.1.1)).2)).1.2 = z.1.1
          rw [hback]
          rfl
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp hψc)) hdm) hxv
        continuous_invFun := continuous_snd.comp (ψ.continuousOn_symm.comp_continuous
          (lift.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) htgt) }
    let Fr : MFrame γ PUnit.{1} :=
      { base := ContinuousMap.const _ (φ x)
        toFun := ⟨fun w => F.toFun (ψ (j x, w.2)),
          hfc.comp_continuous (hψc.comp continuous_snd) fun w => htot _⟩
        projection := fun _ v => by
          change γ.projection (F.toFun (ψ (j x, v))) = F.base (j x)
          rw [F.projection _ (htot v) (hmemA _), hpv]
        zero := fun _ => by
          change F.toFun (ψ (j x, 0)) = γ.sectionMap (F.base (j x))
          rw [h0 _ hx]
          exact F.zero _ (hmemA _)
        injective := fun _ v w hvw => by
          have h1 := F.injOn _ (htot v) _ (htot w) ((hpv v).trans (hpv w).symm) (hmemA _) hvw
          exact (Prod.mk.inj (ψ.injOn (hsrc v) (hsrc w) h1)).2 }
    have he := (Fr.isOpenEmbedding_fiber hγ PUnit.unit).comp h.symm.isOpenEmbedding
    refine (congrArg IsOpenEmbedding (funext fun z => Subtype.ext ?_)).mp he
    change F.toFun (ψ (j x, (ψ.symm (lift z.1.1)).2)) = F.toFun (lift z.1.1)
    rw [hback]
  let f : MicrobundleMap ξ γ φ :=
    { domain := dom
      isOpen_domain := hdo
      section_mem := hsec
      toFun := fun e => F.toFun (lift e)
      continuousOn := hfc.comp lift.continuous.continuousOn fun _ h => h
      section_eq := fun x => by
        change F.toFun (lift (ξ.sectionMap x)) = γ.sectionMap (F.base (j x))
        rw [hls]
        exact F.zero _ (hmemA _)
      projection_eq := hpe
      isOpenEmbedding_fiber := hfiber }
  refine ⟨φ, f, dom ∩ (fun e => j (ξ.projection e)) ⁻¹' interior M,
    ⟨hdo.inter (isOpen_interior.preimage (j.continuous.comp ξ.projection.continuous)), ?_,
    fun z hz => ?_⟩, fun x s hsd hs hsrc => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hsec x, ?_⟩
    change j (ξ.projection (ξ.sectionMap x)) ∈ interior M
    rw [ξ.projection_section]
    exact hCM _ (by rw [hRj]; exact hx)
  · obtain ⟨hzd, hzM⟩ := hz
    have hM' : η.projection (lift z) ∈ M := interior_subset (s := M) hzM
    obtain ⟨h, hd⟩ := hdom (lift z) hzd hM'
    exact ⟨h, hzd, hd, (hF _ hzd hM').trans (hf₁ _ h)⟩
  · have hls' (v) : lift (s v) = ⟨(j x, s v), (hRj x).trans (hs.projection v).symm⟩ :=
      Subtype.ext (Prod.ext (congrArg j (hs.projection v)) rfl)
    have hfr : IsFiberFrame η (j x) (lift ∘ s) := by
      refine ⟨lift.continuous.comp hs.continuous, fun v => ?_, ?_,
        fun v w h => hs.injective (congrArg (fun q => q.1.2) h)⟩
      · change j (ξ.projection (s v)) = j x
        rw [hs.projection]
      · change lift (s 0) = η.sectionMap (j x)
        rw [hs.zero, hls]
    exact F.positive (j x) (hmemA _) (lift ∘ s) hfr hsd (by
      change O.source (R (j x)) fun v => s v
      rw [hRj]
      exact hsrc)

end Novikov
