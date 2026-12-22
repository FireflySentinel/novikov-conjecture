module

public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Odd.StablyBasedStabilizeCover

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology unitInterval
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd.Stabilize

open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Realization

universe u

def mixI (θ t v : I) : I :=
  ⟨(1 - (θ : ℝ)) * t + θ * v,
    add_nonneg (mul_nonneg (sub_nonneg.2 θ.2.2) t.2.1) (mul_nonneg θ.2.1 v.2.1), by
      have h1 := mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.2 θ.2.2)
      have h2 := mul_le_mul_of_nonneg_left v.2.2 θ.2.1
      linarith⟩

def shiftI (f : C(I, I)) : C(I × I, I) :=
  ⟨fun w => mixI w.1 w.2 (f w.2), by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (f.continuous.comp continuous_snd)))⟩

theorem coe_shiftI (f : C(I, I)) (θ t : I) :
    (shiftI f (θ, t) : ℝ) = (1 - (θ : ℝ)) * t + θ * f t := rfl

def pushI : C(I, I) :=
  ⟨fun t => ⟨max (t : ℝ) (t / 2 + 1 / 4), le_max_of_le_left t.2.1,
    max_le t.2.2 (by linarith [t.2.2])⟩,
    (continuous_subtype_val.max ((continuous_subtype_val.div_const _).add
      continuous_const)).subtype_mk _⟩

def liftI : C(I, I) :=
  ⟨fun t => ⟨max (t : ℝ) (1 / 4), le_max_of_le_left t.2.1, max_le t.2.2 (by norm_num)⟩,
    (continuous_subtype_val.max continuous_const).subtype_mk _⟩

def dropI : C(I, I) :=
  ⟨fun t => ⟨max (1 / 4) (3 / 2 * (t : ℝ) - 1 / 2), le_max_of_le_left (by norm_num),
    max_le (by norm_num) (by linarith [t.2.2])⟩,
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
      continuous_const)).subtype_mk _⟩

theorem exists_collarHomotopy {k : ℕ} {Q W : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × I → W} (hc : Continuous κ) (hi : Injective κ)
    (hκ : ∀ p : Q × I, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p)
    (f : C(I, I)) (hf : f 1 = 1) :
    ∃ H : C(I × W, W), (∀ θ p, H (θ, κ p) = κ (p.1, shiftI f (θ, p.2))) ∧
      ∀ θ, ∀ w ∉ range κ, H (θ, w) = w := by
  classical
  set r : I × W → W := fun w =>
    if h : ∃ p, κ p = w.2 then κ (h.choose.1, shiftI f (w.1, h.choose.2)) else w.2 with hr
  have h₁ : ∀ θ p, r (θ, κ p) = κ (p.1, shiftI f (θ, p.2)) := fun θ p => by
    have h : ∃ p', κ p' = κ p := ⟨p, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [hi h.choose_spec]
  have h₂ : ∀ θ, ∀ w ∉ range κ, r (θ, w) = w := fun θ w hw =>
    dite_eq_right (show ¬∃ p, κ p = w from hw)
  have emb : IsClosedEmbedding (Prod.map (id : I → I) κ) :=
    IsClosedEmbedding.id.prodMap (hc.isClosedEmbedding hi)
  have c₁ : ContinuousOn r (range (Prod.map (id : I → I) κ)) := by
    rw [← image_univ]
    refine (emb.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
    refine (hc.comp ((continuous_fst.comp continuous_snd).prodMk ((shiftI f).continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).continuousOn.congr
      fun w _ => h₁ w.1 w.2
  have c₂ : ContinuousOn r (univ ×ˢ (κ '' {p | (p.2 : ℝ) < 1})ᶜ) := by
    refine continuous_snd.continuousOn.congr fun w hw => ?_
    by_cases h : w.2 ∈ range κ
    · obtain ⟨p, hp⟩ := h
      have hp1 : p.2 = 1 := le_antisymm p.2.2.2 (not_lt.1 fun h => hw.2 ⟨p, h, hp⟩)
      have e : r w = κ (p.1, shiftI f (w.1, p.2)) := by
        rw [← h₁, hp]
      have e1 : shiftI f (w.1, p.2) = p.2 := by
        refine Subtype.ext ?_
        rw [coe_shiftI, hp1, hf]
        change (1 - (w.1 : ℝ)) * 1 + w.1 * 1 = 1
        ring
      rw [e, e1]
      exact hp
    · exact h₂ w.1 w.2 h
  have cover : range (Prod.map (id : I → I) κ) ∪ univ ×ˢ (κ '' {p | (p.2 : ℝ) < 1})ᶜ = univ := by
    refine eq_univ_of_forall fun w => ?_
    by_cases h : w.2 ∈ κ '' {p | (p.2 : ℝ) < 1}
    · obtain ⟨p, -, hp⟩ := h
      exact Or.inl ⟨(w.1, p), Prod.ext rfl hp⟩
    · exact Or.inr ⟨mem_univ _, h⟩
  have cr : Continuous r := by
    rw [← continuousOn_univ, ← cover]
    exact c₁.union_of_isClosed c₂ emb.isClosed_range
      (isClosed_univ.prod (isOpen_image_collar hκ).isClosed_compl)
  exact ⟨⟨r, cr⟩, h₁, h₂⟩

theorem exists_sideCollar {k : ℕ} {Q W : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) Q] [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × I → W} (hc : Continuous κ) (hi : Injective κ)
    (hκ : ∀ p : Q × I, (p.2 : ℝ) < 1 →
      IsLocalDiffeomorphAt (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ κ p) :
    ∃ (e : C(W, W)) (D F : C(I × W, W)), Injective e ∧ (ContinuousMap.id W).Homotopic e ∧
      (∀ w, w ∈ range e ↔ ∀ p, κ p = w → 1 / 4 ≤ (p.2 : ℝ)) ∧
      (∀ w ∉ range κ, e w = w) ∧
      (∀ q, ∃ s : I, (s : ℝ) = 1 / 4 ∧ e (κ (q, 0)) = κ (q, s)) ∧
      (∀ p : Q × I, ∃ s : I, 1 / 4 ≤ (s : ℝ) ∧ e (κ p) = κ (p.1, s)) ∧
      (∀ w, D (0, w) = w) ∧ (∀ θ, ∀ w ∉ range κ, D (θ, w) = w) ∧
      (∀ (θ : I) (p : Q × I), ∃ s : I, (s : ℝ) = (1 - (θ : ℝ)) * p.2 + θ * max (p.2 : ℝ) (1 / 4) ∧
        D (θ, κ p) = κ (p.1, s)) ∧
      (∀ w, F (0, w) = w) ∧
      (∀ (θ : I) (p : Q × I), ∃ s : I,
        (s : ℝ) = (1 - (θ : ℝ)) * p.2 + θ * max (1 / 4) (3 / 2 * (p.2 : ℝ) - 1 / 2) ∧
        F (θ, κ p) = κ (p.1, s)) := by
  obtain ⟨E, E1, E2⟩ := exists_collarHomotopy hc hi hκ pushI
    (Subtype.ext (max_eq_left (show (1 : ℝ) / 2 + 1 / 4 ≤ 1 by norm_num)))
  obtain ⟨D, D1, D2⟩ := exists_collarHomotopy hc hi hκ liftI
    (Subtype.ext (max_eq_left (show (1 : ℝ) / 4 ≤ 1 by norm_num)))
  obtain ⟨F, F1, F2⟩ := exists_collarHomotopy hc hi hκ dropI
    (Subtype.ext (show max (1 / 4) (3 / 2 * (1 : ℝ) - 1 / 2) = 1 by norm_num))
  let e : C(W, W) := ⟨fun w => E (1, w), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have eκ : ∀ p : Q × I, e (κ p) = κ (p.1, pushI p.2) := fun p => by
    refine (E1 1 p).trans (congrArg κ (Prod.ext rfl (Subtype.ext ?_)))
    change (1 - (1 : ℝ)) * p.2 + 1 * (pushI p.2 : ℝ) = pushI p.2
    ring
  have mono : StrictMono pushI := fun a b h => by
    have h' : (a : ℝ) < b := h
    exact max_lt_max h' (by linarith)
  have eout : ∀ w ∉ range κ, e w = w := fun w hw => E2 1 w hw
  have einj : Injective e := by
    intro x y h
    by_cases hx : x ∈ range κ
    · obtain ⟨p, rfl⟩ := hx
      by_cases hy : y ∈ range κ
      · obtain ⟨p', rfl⟩ := hy
        rw [eκ, eκ] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hi h)
        exact congrArg κ (Prod.ext h1 (mono.injective h2))
      · rw [eκ, eout y hy] at h
        exact absurd ⟨_, h⟩ hy
    · by_cases hy : y ∈ range κ
      · obtain ⟨p', rfl⟩ := hy
        rw [eκ, eout x hx] at h
        exact absurd ⟨_, h.symm⟩ hx
      · rwa [eout x hx, eout y hy] at h
  have quarter : ∀ t : I, 1 / 4 ≤ (pushI t : ℝ) := fun t => by
    refine le_max_of_le_right ?_
    linarith [t.2.1]
  have ehom : (ContinuousMap.id W).Homotopic e := by
    refine ⟨⟨E, fun w => ?_, fun w => rfl⟩⟩
    by_cases hw : w ∈ range κ
    · obtain ⟨p, rfl⟩ := hw
      refine (E1 0 p).trans (congrArg κ (Prod.ext rfl (Subtype.ext ?_)))
      change (1 - (0 : ℝ)) * p.2 + 0 * (pushI p.2 : ℝ) = p.2
      ring
    · exact E2 0 w hw
  refine ⟨e, D, F, einj, ehom, fun w => ⟨?_, fun h => ?_⟩, eout, fun q => ?_,
    fun p => ⟨pushI p.2, quarter _, eκ p⟩, fun w => ?_, D2, fun θ p => ?_, fun w => ?_,
    fun θ p => ⟨_, ?_, F1 θ p⟩⟩
  · rintro ⟨x, rfl⟩ p hp
    by_cases hx : x ∈ range κ
    · obtain ⟨p', rfl⟩ := hx
      rw [eκ] at hp
      rw [(Prod.ext_iff.1 (hi hp)).2]
      exact quarter _
    · rw [eout x hx] at hp
      exact absurd ⟨p, hp⟩ hx
  · by_cases hw : w ∈ range κ
    · obtain ⟨⟨q, t⟩, rfl⟩ := hw
      have ht : 1 / 4 ≤ (t : ℝ) := h _ rfl
      have key : ∃ s : I, pushI s = t := by
        rcases le_or_gt (t : ℝ) (1 / 2) with h2 | h2
        · refine ⟨⟨2 * t - 1 / 2, by linarith, by linarith⟩, Subtype.ext ?_⟩
          change max (2 * (t : ℝ) - 1 / 2) ((2 * (t : ℝ) - 1 / 2) / 2 + 1 / 4) = t
          rw [max_eq_right (by linarith)]
          ring
        · exact ⟨t, Subtype.ext (max_eq_left (by linarith))⟩
      obtain ⟨s, hs⟩ := key
      exact ⟨κ (q, s), by rw [eκ, hs]⟩
    · exact ⟨w, eout w hw⟩
  · refine ⟨pushI 0, ?_, eκ (q, 0)⟩
    change max (0 : ℝ) (0 / 2 + 1 / 4) = 1 / 4
    norm_num
  · by_cases hw : w ∈ range κ
    · obtain ⟨p, rfl⟩ := hw
      refine (D1 0 p).trans (congrArg κ (Prod.ext rfl (Subtype.ext ?_)))
      change (1 - (0 : ℝ)) * p.2 + 0 * (liftI p.2 : ℝ) = p.2
      ring
    · exact D2 0 w hw
  · exact ⟨_, rfl, D1 θ p⟩
  · by_cases hw : w ∈ range κ
    · obtain ⟨p, rfl⟩ := hw
      refine (F1 0 p).trans (congrArg κ (Prod.ext rfl (Subtype.ext ?_)))
      change (1 - (0 : ℝ)) * p.2 + 0 * (dropI p.2 : ℝ) = p.2
      ring
    · exact F2 0 w hw
  · rfl

theorem exists_decomposition {k : ℕ} {V Q V'' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B B' : CompactManifold.{u} (closedModel k)} {a : RelativeCobordism V Q B}
    {b : RelativeCobordism Q V'' B'} (C : Composition a b) :
    ∃ (α : C(a.total, C.d.total)) (β : C(b.total, C.d.total)) (O P : Set C.d.total),
      IsOpen O ∧ IsOpen P ∧ O ∪ P = univ ∧ range α ⊆ O ∧ range β ⊆ P ∧ Injective α ∧
      Injective β ∧ range α ∪ range β = univ ∧ (∀ v, α (a.lower v) = C.d.lower v) ∧
      (∀ v, β (b.upper v) = C.d.upper v) ∧ (∀ q, α (a.upper q) = β (b.lower q)) ∧
      (∀ x y, α x = β y → ∃ q, x = a.upper q ∧ y = b.lower q) ∧
      Deforms O (range α) univ ∧ Deforms P (range β) O ∧
      Deforms (range β ∩ O) (range fun q => α (a.upper q)) univ ∧
      ∃ e : C(a.total, a.total), (ContinuousMap.id a.total).Homotopic e ∧
        ∀ w, ∃ h : e w ∈ upperCompl a, α w = C.first ⟨e w, h⟩ := by
  classical
  obtain ⟨e₁, D₁, -, i₁, he₁, r₁, o₁, z₁, p₁, D₁0, D₁o, D₁κ, -, -⟩ :=
    exists_sideCollar C.continuous₁ C.injective₁ C.local₁
  obtain ⟨e₂, D₂, F₂, i₂, -, r₂, o₂, z₂, p₂, D₂0, D₂o, D₂κ, F₂0, F₂κ⟩ :=
    exists_sideCollar C.continuous₂ C.injective₂ C.local₂
  have mem₁ : ∀ q (t : I), 0 < (t : ℝ) → C.κ₁ (q, t) ∈ upperCompl a := by
    intro q t ht ⟨q', hq'⟩
    rw [← C.zero₁] at hq'
    have h := congrArg (fun p : Q × I => (p.2 : ℝ)) (C.injective₁ hq')
    change (0 : ℝ) = t at h
    exact ht.ne h
  have mem₂ : ∀ q (t : I), 0 < (t : ℝ) → C.κ₂ (q, t) ∈ lowerCompl b := by
    intro q t ht ⟨q', hq'⟩
    rw [← C.zero₂] at hq'
    have h := congrArg (fun p : Q × I => (p.2 : ℝ)) (C.injective₂ hq')
    change (0 : ℝ) = t at h
    exact ht.ne h
  have out₁ : ∀ w ∉ range C.κ₁, w ∈ upperCompl a := fun w hw ⟨q, hq⟩ =>
    hw ⟨(q, 0), (C.zero₁ q).trans hq⟩
  have out₂ : ∀ w ∉ range C.κ₂, w ∈ lowerCompl b := fun w hw ⟨q, hq⟩ =>
    hw ⟨(q, 0), (C.zero₂ q).trans hq⟩
  have eA : ∀ w, e₁ w ∈ upperCompl a := fun w => by
    by_cases hw : w ∈ range C.κ₁
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨s, hs, e⟩ := p₁ p
      rw [e]
      exact mem₁ _ _ (lt_of_lt_of_le (by norm_num) hs)
    · rw [o₁ w hw]
      exact out₁ w hw
  have eB : ∀ w, e₂ w ∈ lowerCompl b := fun w => by
    by_cases hw : w ∈ range C.κ₂
    · obtain ⟨p, rfl⟩ := hw
      obtain ⟨s, hs, e⟩ := p₂ p
      rw [e]
      exact mem₂ _ _ (lt_of_lt_of_le (by norm_num) hs)
    · rw [o₂ w hw]
      exact out₂ w hw
  have oe₁ : IsOpenEmbedding C.first := .of_continuous_injective_isOpenMap
    C.first_local.contMDiff.continuous C.first_injective C.first_local.isLocalHomeomorph.isOpenMap
  have oe₂ : IsOpenEmbedding C.second := .of_continuous_injective_isOpenMap
    C.second_local.contMDiff.continuous C.second_injective
    C.second_local.isLocalHomeomorph.isOpenMap
  let α : C(a.total, C.d.total) := ⟨fun w => C.first ⟨e₁ w, eA w⟩,
    oe₁.continuous.comp (e₁.continuous.subtype_mk _)⟩
  let β : C(b.total, C.d.total) := ⟨fun w => C.second ⟨e₂ w, eB w⟩,
    oe₂.continuous.comp (e₂.continuous.subtype_mk _)⟩
  have flip : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 / 2 →
      (halfFlip t : ℝ) = 1 / 2 - t := fun t _ h => coe_halfFlip h.le
  have glue : ∀ q (t s : I), 0 < (t : ℝ) → 0 < (s : ℝ) → (t : ℝ) + s = 1 / 2 →
      ∀ (ht : C.κ₁ (q, t) ∈ upperCompl a) (hs : C.κ₂ (q, s) ∈ lowerCompl b),
      C.first ⟨_, ht⟩ = C.second ⟨_, hs⟩ := by
    intro q t s ht hs h h1 h2
    have t2 : (t : ℝ) < 1 / 2 := by linarith
    refine (C.matching _ _).2 ⟨q, t, ht, t2, rfl, congrArg C.κ₂ (Prod.ext rfl (Subtype.ext ?_))⟩
    rw [flip t ht t2]
    change (s : ℝ) = 1 / 2 - t
    linarith
  have rangeβ₁ : ∀ x : upperCompl a, C.first x ∈ range α ∨ C.first x ∈ range β := by
    intro x
    by_cases hx : x.1 ∈ range e₁
    · obtain ⟨w, hw⟩ := hx
      exact Or.inl ⟨w, congrArg C.first (Subtype.ext hw)⟩
    have h := mt (r₁ x.1).2 hx
    push Not at h
    obtain ⟨⟨q, t⟩, hp, ht⟩ := h
    change (t : ℝ) < 1 / 4 at ht
    have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h₀ => x.2 ⟨q, by
      rw [← hp, ← C.zero₁]
      exact congrArg C.κ₁ (Prod.ext rfl (Subtype.ext h₀))⟩
    set s : I := ⟨1 / 2 - t, by linarith, by linarith⟩ with hs
    have s0 : 0 < (s : ℝ) := by
      change 0 < 1 / 2 - (t : ℝ)
      linarith
    obtain ⟨w, hw⟩ : C.κ₂ (q, s) ∈ range e₂ := (r₂ _).2 fun p h => by
      rw [C.injective₂ h]
      change 1 / 4 ≤ 1 / 2 - (t : ℝ)
      linarith
    have ht' : C.κ₁ (q, t) ∈ upperCompl a := hp ▸ x.2
    refine Or.inr ⟨w, ?_⟩
    have e : x = ⟨C.κ₁ (q, t), ht'⟩ := Subtype.ext hp.symm
    rw [e, glue q t s t0 s0 (by change (t : ℝ) + (1 / 2 - t) = 1 / 2; ring) ht' (mem₂ q s s0)]
    exact congrArg C.second (Subtype.ext hw)
  have rangeβ₂ : ∀ y : lowerCompl b, C.second y ∈ range α ∨ C.second y ∈ range β := by
    intro y
    by_cases hy : y.1 ∈ range e₂
    · obtain ⟨w, hw⟩ := hy
      exact Or.inr ⟨w, congrArg C.second (Subtype.ext hw)⟩
    have h := mt (r₂ y.1).2 hy
    push Not at h
    obtain ⟨⟨q, s⟩, hp, hs⟩ := h
    change (s : ℝ) < 1 / 4 at hs
    have s0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun h₀ => y.2 ⟨q, by
      rw [← hp, ← C.zero₂]
      exact congrArg C.κ₂ (Prod.ext rfl (Subtype.ext h₀))⟩
    set t : I := ⟨1 / 2 - s, by linarith, by linarith⟩ with ht
    have t0 : 0 < (t : ℝ) := by
      change 0 < 1 / 2 - (s : ℝ)
      linarith
    obtain ⟨w, hw⟩ : C.κ₁ (q, t) ∈ range e₁ := (r₁ _).2 fun p h => by
      rw [C.injective₁ h]
      change 1 / 4 ≤ 1 / 2 - (s : ℝ)
      linarith
    have hs' : C.κ₂ (q, s) ∈ lowerCompl b := hp ▸ y.2
    refine Or.inl ⟨w, ?_⟩
    have e : y = ⟨C.κ₂ (q, s), hs'⟩ := Subtype.ext hp.symm
    rw [e, ← glue q t s t0 s0 (by change 1 / 2 - (s : ℝ) + s = 1 / 2; ring) (mem₁ q t t0) hs']
    exact congrArg C.first (Subtype.ext hw)
  have union : range α ∪ range β = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases C.cover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact rangeβ₁ x
    · exact rangeβ₂ y
  have rαO : range α ⊆ range C.first := by
    rintro _ ⟨w, rfl⟩
    exact mem_range_self _
  have rβP : range β ⊆ range C.second := by
    rintro _ ⟨w, rfl⟩
    exact mem_range_self _
  have low : ∀ v, α (a.lower v) = C.d.lower v := fun v => by
    obtain ⟨h, e⟩ := C.lower_eq v
    have ho : a.lower v ∉ range C.κ₁ := fun ⟨p, hp⟩ => C.notMem₁ p (hp ▸ mem_range_self v)
    rw [e]
    exact congrArg C.first (Subtype.ext (o₁ _ ho))
  have up : ∀ v, β (b.upper v) = C.d.upper v := fun v => by
    obtain ⟨h, e⟩ := C.upper_eq v
    have ho : b.upper v ∉ range C.κ₂ := fun ⟨p, hp⟩ => C.notMem₂ p (hp ▸ mem_range_self v)
    rw [e]
    exact congrArg C.second (Subtype.ext (o₂ _ ho))
  have face : ∀ q, ∃ s : I, (s : ℝ) = 1 / 4 ∧ ∃ h : C.κ₁ (q, s) ∈ upperCompl a,
      ∃ h' : C.κ₂ (q, s) ∈ lowerCompl b, α (a.upper q) = C.first ⟨_, h⟩ ∧
        β (b.lower q) = C.second ⟨_, h'⟩ ∧ C.first ⟨_, h⟩ = C.second ⟨_, h'⟩ := by
    intro q
    obtain ⟨s, hs, es⟩ := z₁ q
    obtain ⟨s', hs', es'⟩ := z₂ q
    have e : s' = s := Subtype.ext (hs'.trans hs.symm)
    rw [e] at es'
    have s0 : 0 < (s : ℝ) := by rw [hs]; norm_num
    refine ⟨s, hs, mem₁ q s s0, mem₂ q s s0, ?_, ?_,
      glue q s s s0 s0 (by rw [hs]; norm_num) _ _⟩
    · exact congrArg C.first (Subtype.ext ((congrArg e₁ (C.zero₁ q).symm).trans es))
    · exact congrArg C.second (Subtype.ext ((congrArg e₂ (C.zero₂ q).symm).trans es'))
  have meet : ∀ q, α (a.upper q) = β (b.lower q) := fun q => by
    obtain ⟨s, -, h, h', e1, e2, e3⟩ := face q
    rw [e1, e2, e3]
  have αi : Injective α := fun x y h =>
    i₁ (congrArg Subtype.val (C.first_injective h))
  have βi : Injective β := fun x y h =>
    i₂ (congrArg Subtype.val (C.second_injective h))
  have inter : ∀ x y, α x = β y → ∃ q, x = a.upper q ∧ y = b.lower q := by
    intro x y h
    obtain ⟨q, t, t0, t2, hx, hy⟩ := (C.matching _ _).1 h
    change e₁ x = C.κ₁ (q, t) at hx
    change e₂ y = C.κ₂ (q, halfFlip t) at hy
    have h1 : 1 / 4 ≤ (t : ℝ) := (r₁ _).1 ⟨x, hx⟩ _ rfl
    have h2 : 1 / 4 ≤ (halfFlip t : ℝ) := (r₂ _).1 ⟨y, hy⟩ _ rfl
    rw [flip t t0 t2] at h2
    have ht : (t : ℝ) = 1 / 4 := by linarith
    refine ⟨q, ?_, ?_⟩
    · obtain ⟨s, hs, es⟩ := z₁ q
      have e : s = t := Subtype.ext (hs.trans ht.symm)
      refine i₁ (hx.trans ?_)
      rw [← C.zero₁, es, e]
    · obtain ⟨s, hs, es⟩ := z₂ q
      have e : s = halfFlip t := Subtype.ext (by rw [hs, flip t t0 t2, ht]; norm_num)
      refine i₂ (hy.trans ?_)
      rw [← C.zero₂, es, e]
  let h₁ : upperCompl a ≃ₜ range C.first := oe₁.isEmbedding.toHomeomorph
  let h₂ : lowerCompl b ≃ₜ range C.second := oe₂.isEmbedding.toHomeomorph
  have back₁ : ∀ z : range C.first, C.first (h₁.symm z) = z.1 := fun z =>
    congrArg Subtype.val (h₁.apply_symm_apply z)
  have back₂ : ∀ z : range C.second, C.second (h₂.symm z) = z.1 := fun z =>
    congrArg Subtype.val (h₂.apply_symm_apply z)
  have D₁mem : ∀ θ, ∀ w ∈ upperCompl a, D₁ (θ, w) ∈ upperCompl a := by
    intro θ w hw
    by_cases h : w ∈ range C.κ₁
    · obtain ⟨⟨q, t⟩, rfl⟩ := h
      have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h₀ => hw ⟨q, by
        rw [← C.zero₁]
        exact congrArg C.κ₁ (Prod.ext rfl (Subtype.ext h₀))⟩
      obtain ⟨s, hs, es⟩ := D₁κ θ (q, t)
      rw [es]
      refine mem₁ _ _ (lt_of_lt_of_le t0 ?_)
      rw [hs]
      dsimp only
      nlinarith [θ.2.1, θ.2.2, le_max_left (t : ℝ) (1 / 4)]
    · rwa [D₁o θ w h]
  have D₂mem : ∀ θ, ∀ w ∈ lowerCompl b, D₂ (θ, w) ∈ lowerCompl b := by
    intro θ w hw
    by_cases h : w ∈ range C.κ₂
    · obtain ⟨⟨q, t⟩, rfl⟩ := h
      have t0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h₀ => hw ⟨q, by
        rw [← C.zero₂]
        exact congrArg C.κ₂ (Prod.ext rfl (Subtype.ext h₀))⟩
      obtain ⟨s, hs, es⟩ := D₂κ θ (q, t)
      rw [es]
      refine mem₂ _ _ (lt_of_lt_of_le t0 ?_)
      rw [hs]
      dsimp only
      nlinarith [θ.2.1, θ.2.2, le_max_left (t : ℝ) (1 / 4)]
    · rwa [D₂o θ w h]
  let HO : C(I × range C.first, range C.first) :=
    ⟨fun w => h₁ ⟨D₁ (w.1, (h₁.symm w.2).1), D₁mem _ _ (h₁.symm w.2).2⟩,
      h₁.continuous.comp ((D₁.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        (h₁.symm.continuous.comp continuous_snd)))).subtype_mk _)⟩
  let HP : C(I × range C.second, range C.second) :=
    ⟨fun w => h₂ ⟨D₂ (w.1, (h₂.symm w.2).1), D₂mem _ _ (h₂.symm w.2).2⟩,
      h₂.continuous.comp ((D₂.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
        (h₂.symm.continuous.comp continuous_snd)))).subtype_mk _)⟩
  have fix₁ : ∀ θ, ∀ w ∈ range e₁, D₁ (θ, w) = w := by
    intro θ w hw
    by_cases h : w ∈ range C.κ₁
    · obtain ⟨p, rfl⟩ := h
      have hp := (r₁ _).1 hw p rfl
      obtain ⟨s, hs, es⟩ := D₁κ θ p
      have e : s = p.2 := Subtype.ext (by rw [hs, max_eq_left hp]; ring)
      rw [es, e]
    · exact D₁o θ w h
  have fix₂ : ∀ θ, ∀ w ∈ range e₂, D₂ (θ, w) = w := by
    intro θ w hw
    by_cases h : w ∈ range C.κ₂
    · obtain ⟨p, rfl⟩ := h
      have hp := (r₂ _).1 hw p rfl
      obtain ⟨s, hs, es⟩ := D₂κ θ p
      have e : s = p.2 := Subtype.ext (by rw [hs, max_eq_left hp]; ring)
      rw [es, e]
    · exact D₂o θ w h
  have both : ∀ y : lowerCompl b, C.second y ∈ range C.first ↔
      ∃ q, ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) < 1 / 2 ∧ y.1 = C.κ₂ (q, s) := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨q, t, t0, t2, -, hy⟩ := (C.matching _ _).1 hx
      refine ⟨q, halfFlip t, ?_, ?_, hy⟩
      · rw [flip t t0 t2]
        linarith
      · rw [flip t t0 t2]
        linarith
    · rintro ⟨q, s, s0, s2, hy⟩
      set t : I := ⟨1 / 2 - s, by linarith, by linarith⟩ with ht
      have t0 : 0 < (t : ℝ) := by
        change 0 < 1 / 2 - (s : ℝ)
        linarith
      have hs' : C.κ₂ (q, s) ∈ lowerCompl b := hy ▸ y.2
      have e : y = ⟨C.κ₂ (q, s), hs'⟩ := Subtype.ext hy
      rw [e, ← glue q t s t0 s0 (by change 1 / 2 - (s : ℝ) + s = 1 / 2; ring) (mem₁ q t t0) hs']
      exact mem_range_self _
  have dO : Deforms (range C.first) (range α) univ := by
    refine ⟨HO, fun z => Subtype.ext ?_, fun z => ?_, fun θ z hz => Subtype.ext ?_,
      fun _ _ _ => mem_univ _⟩
    · change C.first ⟨D₁ (0, (h₁.symm z).1), _⟩ = z.1
      rw [← back₁ z]
      exact congrArg C.first (Subtype.ext (D₁0 _))
    · have hm : D₁ (1, (h₁.symm z).1) ∈ range e₁ := by
        refine (r₁ _).2 fun p hp => ?_
        by_cases h : (h₁.symm z).1 ∈ range C.κ₁
        · obtain ⟨p', hp'⟩ := h
          obtain ⟨s, hs, es⟩ := D₁κ 1 p'
          rw [hp'] at es
          rw [(Prod.ext_iff.1 (C.injective₁ (hp.trans es))).2, hs]
          change 1 / 4 ≤ (1 - (1 : ℝ)) * p'.2 + 1 * max (p'.2 : ℝ) (1 / 4)
          rw [sub_self, zero_mul, zero_add, one_mul]
          exact le_max_right _ _
        · rw [D₁o 1 _ h] at hp
          exact absurd ⟨p, hp⟩ h
      obtain ⟨w, hw⟩ := hm
      exact ⟨w, congrArg C.first (Subtype.ext hw)⟩
    · obtain ⟨w, hw⟩ := hz
      have e : h₁.symm z = ⟨e₁ w, eA w⟩ := C.first_injective ((back₁ z).trans hw.symm)
      change C.first ⟨D₁ (θ, (h₁.symm z).1), _⟩ = z.1
      rw [← back₁ z]
      refine congrArg C.first (Subtype.ext ?_)
      rw [e]
      exact fix₁ θ _ (mem_range_self _)
  have dP : Deforms (range C.second) (range β) (range C.first) := by
    refine ⟨HP, fun z => Subtype.ext ?_, fun z => ?_, fun θ z hz => Subtype.ext ?_,
      fun θ z hz => ?_⟩
    · change C.second ⟨D₂ (0, (h₂.symm z).1), _⟩ = z.1
      rw [← back₂ z]
      exact congrArg C.second (Subtype.ext (D₂0 _))
    · have hm : D₂ (1, (h₂.symm z).1) ∈ range e₂ := by
        refine (r₂ _).2 fun p hp => ?_
        by_cases h : (h₂.symm z).1 ∈ range C.κ₂
        · obtain ⟨p', hp'⟩ := h
          obtain ⟨s, hs, es⟩ := D₂κ 1 p'
          rw [hp'] at es
          rw [(Prod.ext_iff.1 (C.injective₂ (hp.trans es))).2, hs]
          change 1 / 4 ≤ (1 - (1 : ℝ)) * p'.2 + 1 * max (p'.2 : ℝ) (1 / 4)
          rw [sub_self, zero_mul, zero_add, one_mul]
          exact le_max_right _ _
        · rw [D₂o 1 _ h] at hp
          exact absurd ⟨p, hp⟩ h
      obtain ⟨w, hw⟩ := hm
      exact ⟨w, congrArg C.second (Subtype.ext hw)⟩
    · obtain ⟨w, hw⟩ := hz
      have e : h₂.symm z = ⟨e₂ w, eB w⟩ := C.second_injective ((back₂ z).trans hw.symm)
      change C.second ⟨D₂ (θ, (h₂.symm z).1), _⟩ = z.1
      rw [← back₂ z]
      refine congrArg C.second (Subtype.ext ?_)
      rw [e]
      exact fix₂ θ _ (mem_range_self _)
    · rw [← back₂ z] at hz
      obtain ⟨q, s, s0, s2, hy⟩ := (both _).1 hz
      change C.second ⟨D₂ (θ, (h₂.symm z).1), _⟩ ∈ range C.first
      refine (both _).2 ?_
      obtain ⟨s', hs', es⟩ := D₂κ θ (q, s)
      refine ⟨q, s', ?_, ?_, (congrArg (fun w => D₂ (θ, w)) hy).trans es⟩
      · rw [hs']
        dsimp only
        nlinarith [θ.2.1, θ.2.2, le_max_left (s : ℝ) (1 / 4)]
      · have m : max (s : ℝ) (1 / 4) < 1 / 2 := max_lt s2 (by norm_num)
        have h1 := mul_le_mul_of_nonneg_left (le_max_left (s : ℝ) (1 / 4)) (sub_nonneg.2 θ.2.2)
        rw [hs']
        dsimp only
        linarith
  have dC : Deforms (range β ∩ range C.first) (range fun q => α (a.upper q)) univ := by
    have mid : ∀ z ∈ range β ∩ range C.first, ∃ q, ∃ s : I, 1 / 4 ≤ (s : ℝ) ∧ (s : ℝ) < 1 / 2 ∧
        ∃ h : C.κ₂ (q, s) ∈ lowerCompl b, C.second ⟨_, h⟩ = z := by
      rintro z ⟨⟨w, rfl⟩, hz⟩
      obtain ⟨q, s, s0, s2, hy⟩ := (both ⟨e₂ w, eB w⟩).1 hz
      change e₂ w = C.κ₂ (q, s) at hy
      exact ⟨q, s, (r₂ _).1 ⟨w, hy⟩ _ rfl, s2, hy ▸ eB w,
        congrArg C.second (Subtype.ext hy.symm)⟩
    have sub : range β ∩ range C.first ⊆ range C.second := fun z hz => rβP hz.1
    let inc : C((range β ∩ range C.first : Set C.d.total), range C.second) :=
      ⟨inclusion sub, continuous_inclusion sub⟩
    let y : C((range β ∩ range C.first : Set C.d.total), b.total) :=
      ⟨fun z => (h₂.symm (inc z)).1,
        continuous_subtype_val.comp (h₂.symm.continuous.comp inc.continuous)⟩
    have yspec : ∀ z, ∃ q, ∃ s : I, 1 / 4 ≤ (s : ℝ) ∧ (s : ℝ) < 1 / 2 ∧ y z = C.κ₂ (q, s) ∧
        ∃ h : y z ∈ lowerCompl b, C.second ⟨y z, h⟩ = z.1 := by
      intro z
      obtain ⟨q, s, s4, s2, h, e⟩ := mid z.1 z.2
      have ey : h₂.symm (inc z) = ⟨_, h⟩ := C.second_injective ((back₂ _).trans e.symm)
      have ey' : y z = C.κ₂ (q, s) := congrArg Subtype.val ey
      refine ⟨q, s, s4, s2, ey', (h₂.symm (inc z)).2, back₂ (inc z)⟩
    have move : ∀ θ z, ∃ q, ∃ s s' : I, y z = C.κ₂ (q, s) ∧ F₂ (θ, y z) = C.κ₂ (q, s') ∧
        1 / 4 ≤ (s' : ℝ) ∧ (s' : ℝ) < 1 / 2 ∧ (s' : ℝ) = (1 - (θ : ℝ)) * s + θ * (1 / 4) ∧
        1 / 4 ≤ (s : ℝ) := by
      intro θ z
      obtain ⟨q, s, s4, s2, ey, -⟩ := yspec z
      obtain ⟨s', hs', es⟩ := F₂κ θ (q, s)
      have m : max (1 / 4) (3 / 2 * (s : ℝ) - 1 / 2) = 1 / 4 := max_eq_left (by linarith)
      dsimp only at hs'
      rw [m] at hs'
      refine ⟨q, s, s', ey, by rw [ey]; exact es, ?_, ?_, hs', s4⟩
      · rw [hs']
        nlinarith [θ.2.1, θ.2.2]
      · rw [hs']
        nlinarith [θ.2.1, θ.2.2]
    have Fmem : ∀ θ z, F₂ (θ, y z) ∈ lowerCompl b := by
      intro θ z
      obtain ⟨q, s, s', -, e, s4, -⟩ := move θ z
      rw [e]
      exact mem₂ _ _ (lt_of_lt_of_le (by norm_num) s4)
    have Fin : ∀ θ z, C.second ⟨F₂ (θ, y z), Fmem θ z⟩ ∈ range β ∩ range C.first := by
      intro θ z
      obtain ⟨q, s, s', -, e, s4, s2, -⟩ := move θ z
      constructor
      · obtain ⟨w, hw⟩ : F₂ (θ, y z) ∈ range e₂ := (r₂ _).2 fun p hp => by
          rw [e] at hp
          rw [(Prod.ext_iff.1 (C.injective₂ hp)).2]
          exact s4
        exact ⟨w, congrArg C.second (Subtype.ext hw)⟩
      · exact (both _).2 ⟨q, s', lt_of_lt_of_le (by norm_num) s4, s2, e⟩
    let HC : C(I × (range β ∩ range C.first : Set C.d.total),
        (range β ∩ range C.first : Set C.d.total)) :=
      ⟨fun w => ⟨C.second ⟨F₂ (w.1, y w.2), Fmem w.1 w.2⟩, Fin w.1 w.2⟩,
        (oe₂.continuous.comp ((F₂.continuous.comp (continuous_fst.prodMk
          (y.continuous.comp continuous_snd))).subtype_mk _)).subtype_mk _⟩
    refine ⟨HC, fun z => Subtype.ext ?_, fun z => ?_, fun θ z hz => Subtype.ext ?_,
      fun _ _ _ => mem_univ _⟩
    · obtain ⟨-, -, -, -, -, h, e⟩ := yspec z
      change C.second ⟨F₂ (0, y z), _⟩ = z.1
      rw [← e]
      exact congrArg C.second (Subtype.ext (F₂0 _))
    · obtain ⟨q, s, s', -, e, -, -, hs', -⟩ := move 1 z
      obtain ⟨t, ht, h, h', e1, -, e3⟩ := face q
      refine ⟨q, ?_⟩
      have est : s' = t := Subtype.ext (by
        rw [hs', ht]
        change (1 - (1 : ℝ)) * s + 1 * (1 / 4) = 1 / 4
        ring)
      change α (a.upper q) = C.second ⟨F₂ (1, y z), _⟩
      rw [e1, e3]
      refine congrArg C.second (Subtype.ext ?_)
      change C.κ₂ (q, t) = F₂ (1, y z)
      rw [e, est]
    · obtain ⟨q, hq⟩ := hz
      obtain ⟨t, ht, h, h', e1, -, e3⟩ := face q
      obtain ⟨-, -, -, -, -, hm, e⟩ := yspec z
      have ey : y z = C.κ₂ (q, t) := by
        have h5 : C.second ⟨y z, hm⟩ = C.second ⟨C.κ₂ (q, t), h'⟩ :=
          e.trans (hq.symm.trans (e1.trans e3))
        exact congrArg Subtype.val (C.second_injective h5)
      change C.second ⟨F₂ (θ, y z), _⟩ = z.1
      rw [← e]
      refine congrArg C.second (Subtype.ext ?_)
      change F₂ (θ, y z) = y z
      obtain ⟨s', hs', es⟩ := F₂κ θ (q, t)
      have est : s' = t := Subtype.ext (by
        dsimp only at hs'
        rw [hs', ht, max_eq_left (by norm_num)]
        ring)
      rw [ey, es, est]
  exact ⟨α, β, range C.first, range C.second, oe₁.isOpen_range, oe₂.isOpen_range,
    eq_univ_of_forall fun z => C.cover z, rαO, rβP, αi, βi, union, low, up, meet, inter, dO, dP,
    dC, e₁, he₁, fun w => ⟨eA w, rfl⟩⟩

end Novikov.WallSurgery.Odd.Stabilize
