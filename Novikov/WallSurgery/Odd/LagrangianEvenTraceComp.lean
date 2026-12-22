module

public import Novikov.WallSurgery.Odd.LagrangianEvenTraceBasic
public import Novikov.WallSurgery.Normal.Compose

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism
open Novikov.WallSurgery.Realization (upperCompl lowerCompl halfFlip coe_halfFlip halfFlip_halfFlip)

universe u v

section Reparam

theorem exists_collarReparam {Q W : Type u} [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace W] [T2Space W] {κ : Q × unitInterval → W} (hc : Continuous κ)
    (hi : Injective κ) (ho : IsOpen (κ '' {p | (p.2 : ℝ) < 1}))
    (θ : unitInterval → unitInterval) (hθ : Continuous θ) (h1 : θ 1 = 1) :
    ∃ r : C(W, W), (∀ p, r (κ p) = κ (p.1, θ p.2)) ∧ ∀ w ∉ range κ, r w = w := by
  classical
  set r : W → W := fun w => if h : ∃ p, κ p = w then κ (h.choose.1, θ h.choose.2) else w
    with hr
  have h₁ : ∀ p, r (κ p) = κ (p.1, θ p.2) := fun p => by
    have h : ∃ p', κ p' = κ p := ⟨p, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [hi h.choose_spec]
  have h₂ : ∀ w ∉ range κ, r w = w := fun w hw => dite_eq_right (show ¬∃ p, κ p = w from hw)
  have emb := hc.isClosedEmbedding hi
  have c₁ : ContinuousOn r (range κ) := by
    rw [← image_univ]
    refine (emb.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
    exact (hc.comp (continuous_fst.prodMk (hθ.comp continuous_snd))).continuousOn.congr
      fun p _ => h₁ p
  have c₂ : ContinuousOn r (κ '' {p | (p.2 : ℝ) < 1})ᶜ := by
    refine continuousOn_id.congr fun w hw => ?_
    by_cases h : w ∈ range κ
    · obtain ⟨p, rfl⟩ := h
      have hp : p.2 = 1 := Subtype.ext (le_antisymm p.2.2.2 (not_lt.1 fun h => hw ⟨p, h, rfl⟩))
      rw [h₁, hp, h1, ← hp]
      rfl
    · exact h₂ w h
  have cover : range κ ∪ (κ '' {p | (p.2 : ℝ) < 1})ᶜ = univ := by
    refine eq_univ_of_forall fun w => ?_
    by_cases h : w ∈ κ '' {p | (p.2 : ℝ) < 1}
    · exact Or.inl (image_subset_range _ _ h)
    · exact Or.inr h
  refine ⟨⟨r, ?_⟩, h₁, h₂⟩
  rw [← continuousOn_univ, ← cover]
  exact c₁.union_of_isClosed c₂ emb.isClosed_range ho.isClosed_compl

def quarterUp (t : unitInterval) : unitInterval :=
  ⟨1 / 4 + 3 / 4 * t, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

theorem continuous_quarterUp : Continuous quarterUp :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

theorem quarterUp_one : quarterUp 1 = 1 := by
  refine Subtype.ext ?_
  change (1 : ℝ) / 4 + 3 / 4 * 1 = 1
  norm_num

theorem injective_quarterUp : Injective quarterUp := fun s t h => by
  have e : (1 : ℝ) / 4 + 3 / 4 * s = 1 / 4 + 3 / 4 * t := congrArg Subtype.val h
  exact Subtype.ext (by linarith)

def doubleDown (s : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (2 * s - 1)

def doubleFlip (s : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (1 - 2 * s)

theorem coe_doubleDown {s : unitInterval} (h : 1 / 2 ≤ (s : ℝ)) :
    (doubleDown s : ℝ) = 2 * s - 1 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    (show 2 * (s : ℝ) - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [s.2.2]⟩))

theorem coe_doubleFlip {s : unitInterval} (h : (s : ℝ) ≤ 1 / 2) :
    (doubleFlip s : ℝ) = 1 - 2 * s :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one
    (show 1 - 2 * (s : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith [s.2.1]⟩))

theorem continuous_doubleDown : Continuous doubleDown :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

theorem continuous_doubleFlip : Continuous doubleFlip :=
  continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val))

end Reparam

section Composite

variable {k : ℕ} {V Q V'' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B B' : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V Q B}
  {c' : RelativeCobordism Q V'' B'} (C : Realization.Composition c c')

theorem mem_boundary_collar {Q : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    {W : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1)) W]
    {κ : Q × unitInterval → W} (q : Q) {t : unitInterval} (ht : (t : ℝ) < 1)
    (h : IsLocalDiffeomorphAt (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ κ
      (q, t)) :
    κ (q, t) ∈ (cobordismModel (2 * k + 1)).boundary W ↔
      t = 0 ∨ q ∈ (manifoldModel (2 * k + 1)).boundary Q := by
  refine (h.isBoundaryPoint_iff (by simp)).symm.trans ?_
  change (q, t) ∈ ((manifoldModel (2 * k + 1)).prod (𝓡∂ 1)).boundary (Q × unitInterval) ↔ _
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  have t1 : t ≠ ⊤ := fun e => by
    have : (t : ℝ) = 1 := congrArg Subtype.val e
    linarith
  constructor
  · rintro (⟨-, h | h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h t1
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨mem_univ _, Or.inl h⟩
    · exact Or.inr ⟨h, mem_univ _⟩

theorem exists_composite_embeddings :
    ∃ (j₁ : C(c.total, C.d.total)) (j₂ : C(c'.total, C.d.total)),
      Injective j₁ ∧ Injective j₂ ∧
      (∀ a b, j₁ a = j₂ b ↔ ∃ q, a = c.upper q ∧ b = c'.lower q) ∧
      (∀ z, z ∈ range j₁ ∨ z ∈ range j₂) ∧
      (∀ a, j₁ a ∈ (cobordismModel (2 * k + 1)).boundary C.d.total ↔
        a ∈ (cobordismModel (2 * k + 1)).boundary c.total ∧
          ∀ q, a = c.upper q → q ∈ (manifoldModel (2 * k + 1)).boundary Q) ∧
      (∀ b, j₂ b ∈ (cobordismModel (2 * k + 1)).boundary C.d.total ↔
        b ∈ (cobordismModel (2 * k + 1)).boundary c'.total ∧
          ∀ q, b = c'.lower q → q ∈ (manifoldModel (2 * k + 1)).boundary Q) ∧
      ∀ v, j₁ (c.lower v) = C.d.lower v := by
  obtain ⟨σ₁, σ₁κ, σ₁o⟩ := exists_collarReparam C.continuous₁ C.injective₁
    (isOpen_image_collar C.local₁) quarterUp continuous_quarterUp quarterUp_one
  obtain ⟨σ₂, σ₂κ, σ₂o⟩ := exists_collarReparam C.continuous₂ C.injective₂
    (isOpen_image_collar C.local₂) quarterUp continuous_quarterUp quarterUp_one
  have up : ∀ q, c.upper q = C.κ₁ (q, 0) := fun q => (C.zero₁ q).symm
  have low : ∀ q, c'.lower q = C.κ₂ (q, 0) := fun q => (C.zero₂ q).symm
  have q0 : ((quarterUp 0 : unitInterval) : ℝ) = 1 / 4 := by
    change (1 : ℝ) / 4 + 3 / 4 * 0 = 1 / 4
    norm_num
  have qv : ∀ t : unitInterval, (quarterUp t : ℝ) = 1 / 4 + 3 / 4 * t := fun _ => rfl
  have mem₁ : ∀ a, σ₁ a ∈ upperCompl c := by
    rintro a ⟨q, hq⟩
    rw [up] at hq
    by_cases h : a ∈ range C.κ₁
    · obtain ⟨⟨q', t⟩, rfl⟩ := h
      rw [σ₁κ] at hq
      have e := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (C.injective₁ hq)
      change (0 : ℝ) = 1 / 4 + 3 / 4 * (t : ℝ) at e
      linarith [t.2.1]
    · rw [σ₁o a h] at hq
      exact h ⟨_, hq⟩
  have mem₂ : ∀ b, σ₂ b ∈ lowerCompl c' := by
    rintro b ⟨q, hq⟩
    rw [low] at hq
    by_cases h : b ∈ range C.κ₂
    · obtain ⟨⟨q', t⟩, rfl⟩ := h
      rw [σ₂κ] at hq
      have e := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (C.injective₂ hq)
      change (0 : ℝ) = 1 / 4 + 3 / 4 * (t : ℝ) at e
      linarith [t.2.1]
    · rw [σ₂o b h] at hq
      exact h ⟨_, hq⟩
  have inj : ∀ {W : Type u} [TopologicalSpace W] (κ : Q × unitInterval → W) (σ : C(W, W)),
      Injective κ → (∀ p, σ (κ p) = κ (p.1, quarterUp p.2)) → (∀ w ∉ range κ, σ w = w) →
      Injective σ := by
    intro W _ κ σ hκ h1 h2 a b e
    have hm : ∀ w ∈ range κ, σ w ∈ range κ := by
      rintro _ ⟨p, rfl⟩
      rw [h1]
      exact mem_range_self _
    by_cases ha : a ∈ range κ
    · by_cases hb : b ∈ range κ
      · obtain ⟨p, rfl⟩ := ha
        obtain ⟨p', rfl⟩ := hb
        rw [h1, h1] at e
        have e' := hκ e
        rw [show p = p' from Prod.ext (Prod.ext_iff.1 e').1
          (injective_quarterUp (Prod.ext_iff.1 e').2)]
      · have := hm a ha
        rw [e, h2 b hb] at this
        exact absurd this hb
    · by_cases hb : b ∈ range κ
      · have := hm b hb
        rw [← e, h2 a ha] at this
        exact absurd this ha
      · rwa [h2 a ha, h2 b hb] at e
  let j₁ : C(c.total, C.d.total) := ⟨fun a => C.first ⟨σ₁ a, mem₁ a⟩,
    C.first_local.contMDiff.continuous.comp (σ₁.continuous.subtype_mk _)⟩
  let j₂ : C(c'.total, C.d.total) := ⟨fun b => C.second ⟨σ₂ b, mem₂ b⟩,
    C.second_local.contMDiff.continuous.comp (σ₂.continuous.subtype_mk _)⟩
  have meet : ∀ a b, j₁ a = j₂ b ↔ ∃ q, a = c.upper q ∧ b = c'.lower q := by
    intro a b
    refine (C.matching _ _).trans ⟨?_, ?_⟩
    · rintro ⟨q, t, t0, t2, ha, hb⟩
      change σ₁ a = C.κ₁ (q, t) at ha
      change σ₂ b = C.κ₂ (q, halfFlip t) at hb
      have hf := coe_halfFlip t2.le
      have key : ∀ {W : Type u} [TopologicalSpace W] (κ : Q × unitInterval → W) (σ : C(W, W))
          (w : W) (r : unitInterval), Injective κ → (∀ p, σ (κ p) = κ (p.1, quarterUp p.2)) →
          (∀ w ∉ range κ, σ w = w) → σ w = κ (q, r) → ∃ s, w = κ (q, s) ∧ quarterUp s = r := by
        intro W _ κ σ w r hκ h1 h2 e
        by_cases h : w ∈ range κ
        · obtain ⟨p, rfl⟩ := h
          rw [h1] at e
          have e' := Prod.ext_iff.1 (hκ e)
          exact ⟨p.2, congrArg κ (Prod.ext e'.1 rfl), e'.2⟩
        · rw [h2 w h] at e
          exact absurd ⟨_, e.symm⟩ h
      obtain ⟨s, hs, es⟩ := key C.κ₁ σ₁ a t C.injective₁ σ₁κ σ₁o ha
      obtain ⟨s', hs', es'⟩ := key C.κ₂ σ₂ b _ C.injective₂ σ₂κ σ₂o hb
      have e1 : (1 : ℝ) / 4 + 3 / 4 * s = t := by rw [← qv, es]
      have e2 : (1 : ℝ) / 4 + 3 / 4 * s' = 1 / 2 - t := by rw [← qv, es', hf]
      have z : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, s'.2.1])
      have z' : s' = 0 := Subtype.ext (show (s' : ℝ) = 0 by linarith [s.2.1, s'.2.1])
      exact ⟨q, by rw [hs, z, up], by rw [hs', z', low]⟩
    · rintro ⟨q, rfl, rfl⟩
      have hf : halfFlip (quarterUp 0) = quarterUp 0 := by
        refine Subtype.ext ?_
        rw [coe_halfFlip (by rw [q0]; norm_num), q0]
        norm_num
      refine ⟨q, quarterUp 0, by rw [q0]; norm_num, by rw [q0]; norm_num, ?_, ?_⟩
      · change σ₁ (c.upper q) = _
        rw [up, σ₁κ]
      · change σ₂ (c'.lower q) = _
        rw [low, σ₂κ, hf]
  have cover : ∀ z, z ∈ range j₁ ∨ z ∈ range j₂ := by
    have back : ∀ t : unitInterval, 1 / 4 ≤ (t : ℝ) → ∃ s, quarterUp s = t := by
      intro t ht
      refine ⟨⟨4 / 3 * t - 1 / 3, ⟨by linarith, by linarith [t.2.2]⟩⟩, Subtype.ext ?_⟩
      change (1 : ℝ) / 4 + 3 / 4 * (4 / 3 * t - 1 / 3) = t
      ring
    have swap : ∀ q (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 / 4 →
        ∀ (ha : C.κ₁ (q, t) ∈ upperCompl c) (hb : C.κ₂ (q, halfFlip t) ∈ lowerCompl c'),
          C.first ⟨_, ha⟩ = C.second ⟨_, hb⟩ := by
      intro q t t0 t4 ha hb
      exact (C.matching _ _).2 ⟨q, t, t0, t4.trans (by norm_num), rfl, rfl⟩
    have nm₁ : ∀ q (t : unitInterval), 0 < (t : ℝ) → C.κ₁ (q, t) ∈ upperCompl c := by
      rintro q t t0 ⟨q', hq'⟩
      rw [up] at hq'
      have e := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (C.injective₁ hq')
      exact t0.ne e
    have nm₂ : ∀ q (t : unitInterval), 0 < (t : ℝ) → C.κ₂ (q, t) ∈ lowerCompl c' := by
      rintro q t t0 ⟨q', hq'⟩
      rw [low] at hq'
      have e := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (C.injective₂ hq')
      exact t0.ne e
    intro z
    rcases C.cover z with ⟨⟨a, ha⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩
    · by_cases h : a ∈ range C.κ₁
      swap
      · exact Or.inl ⟨a, congrArg C.first (Subtype.ext (σ₁o a h))⟩
      obtain ⟨⟨q, t⟩, rfl⟩ := h
      have t0 : 0 < (t : ℝ) := by
        refine lt_of_le_of_ne t.2.1 fun e => ha ⟨q, ?_⟩
        rw [up, show t = 0 from Subtype.ext e.symm]
      rcases le_or_gt (1 / 4) (t : ℝ) with h4 | h4
      · obtain ⟨s, hs⟩ := back t h4
        refine Or.inl ⟨C.κ₁ (q, s), congrArg C.first (Subtype.ext ?_)⟩
        change σ₁ (C.κ₁ (q, s)) = C.κ₁ (q, t)
        rw [σ₁κ]
        exact congrArg (fun r => C.κ₁ (q, r)) hs
      · have hf := coe_halfFlip (t := t) (by linarith)
        have h4' : 1 / 4 ≤ (halfFlip t : ℝ) := by
          rw [hf]
          linarith
        have h0' : 0 < (halfFlip t : ℝ) := lt_of_lt_of_le (by norm_num) h4'
        obtain ⟨s, hs⟩ := back _ h4'
        refine Or.inr ⟨C.κ₂ (q, s), ?_⟩
        rw [swap q t t0 h4 ha (nm₂ q _ h0')]
        refine congrArg C.second (Subtype.ext ?_)
        change σ₂ (C.κ₂ (q, s)) = C.κ₂ (q, halfFlip t)
        rw [σ₂κ]
        exact congrArg (fun r => C.κ₂ (q, r)) hs
    · by_cases h : b ∈ range C.κ₂
      swap
      · exact Or.inr ⟨b, congrArg C.second (Subtype.ext (σ₂o b h))⟩
      obtain ⟨⟨q, t⟩, rfl⟩ := h
      have t0 : 0 < (t : ℝ) := by
        refine lt_of_le_of_ne t.2.1 fun e => hb ⟨q, ?_⟩
        rw [low, show t = 0 from Subtype.ext e.symm]
      rcases le_or_gt (1 / 4) (t : ℝ) with h4 | h4
      · obtain ⟨s, hs⟩ := back t h4
        refine Or.inr ⟨C.κ₂ (q, s), congrArg C.second (Subtype.ext ?_)⟩
        change σ₂ (C.κ₂ (q, s)) = C.κ₂ (q, t)
        rw [σ₂κ]
        exact congrArg (fun r => C.κ₂ (q, r)) hs
      · have hf := coe_halfFlip (t := t) (by linarith)
        have h4' : 1 / 4 ≤ (halfFlip t : ℝ) := by
          rw [hf]
          linarith
        have h0' : 0 < (halfFlip t : ℝ) := lt_of_lt_of_le (by norm_num) h4'
        have h2' : (halfFlip t : ℝ) < 1 / 2 := by
          rw [hf]
          linarith
        have ff : halfFlip (halfFlip t) = t := halfFlip_halfFlip (by linarith)
        obtain ⟨s, hs⟩ := back _ h4'
        refine Or.inl ⟨C.κ₁ (q, s), ?_⟩
        have e : C.first ⟨C.κ₁ (q, halfFlip t), nm₁ q _ h0'⟩ = C.second ⟨C.κ₂ (q, t), hb⟩ :=
          (C.matching _ _).2 ⟨q, halfFlip t, h0', h2', rfl, by rw [ff]⟩
        rw [← e]
        refine congrArg C.first (Subtype.ext ?_)
        change σ₁ (C.κ₁ (q, s)) = C.κ₁ (q, halfFlip t)
        rw [σ₁κ]
        exact congrArg (fun r => C.κ₁ (q, r)) hs
  have bd : ∀ {W : Type u} [TopologicalSpace W]
      [ChartedSpace (ModelProd (ManifoldHalfSpace (2 * k + 1)) (EuclideanHalfSpace 1)) W]
      (κ : Q × unitInterval → W) (σ : C(W, W)) (e : Q → W), Injective κ →
      (∀ q, e q = κ (q, 0)) → (∀ q, e q ∈ (cobordismModel (2 * k + 1)).boundary W) →
      (∀ p : Q × unitInterval, (p.2 : ℝ) < 1 →
        IsLocalDiffeomorphAt (cobordismModel (2 * k + 1)) (cobordismModel (2 * k + 1)) ∞ κ p) →
      (∀ p, σ (κ p) = κ (p.1, quarterUp p.2)) → (∀ w ∉ range κ, σ w = w) → ∀ a,
      σ a ∈ (cobordismModel (2 * k + 1)).boundary W ↔
        a ∈ (cobordismModel (2 * k + 1)).boundary W ∧
          ∀ q, a = e q → q ∈ (manifoldModel (2 * k + 1)).boundary Q := by
    intro W _ _ κ σ e hκ he hbe hl h1 h2 a
    by_cases h : a ∈ range κ
    swap
    · rw [h2 a h]
      refine ⟨fun ha => ⟨ha, fun q hq => absurd ⟨_, ((hq.trans (he q)).symm)⟩ h⟩, fun ha => ha.1⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := h
    have eq : ∀ q', κ (q, t) = e q' ↔ t = 0 ∧ q = q' := by
      intro q'
      rw [he]
      constructor
      · intro h
        have h' := Prod.ext_iff.1 (hκ h)
        exact ⟨h'.2, h'.1⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [h1]
    change κ (q, quarterUp t) ∈ _ ↔ _
    by_cases ht : (t : ℝ) < 1
    swap
    · have t1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht))
      rw [t1, quarterUp_one]
      refine ⟨fun ha => ⟨ha, fun q' hq => ?_⟩, fun ha => ha.1⟩
      rw [← t1] at hq
      have h0 := ((eq q').1 hq).1
      rw [t1] at h0
      exact absurd (congrArg Subtype.val h0 : (1 : ℝ) = 0) one_ne_zero
    have qt : (quarterUp t : ℝ) < 1 := by
      rw [qv]
      linarith
    have qt0 : quarterUp t ≠ 0 := fun h => by
      have e : (quarterUp t : ℝ) = 0 := congrArg Subtype.val h
      rw [qv] at e
      linarith [t.2.1]
    rw [mem_boundary_collar q qt (hl _ qt), mem_boundary_collar q ht (hl _ ht), or_iff_right qt0]
    constructor
    · intro hq
      refine ⟨Or.inr hq, fun q' h => ?_⟩
      rw [← ((eq q').1 h).2]
      exact hq
    · rintro ⟨h0 | hq, h⟩
      · exact h q ((eq q).2 ⟨h0, rfl⟩)
      · exact hq
  have bfirst : ∀ a : upperCompl c,
      C.first a ∈ (cobordismModel (2 * k + 1)).boundary C.d.total ↔
        (a : c.total) ∈ (cobordismModel (2 * k + 1)).boundary c.total := fun a =>
    ((C.first_local a).isBoundaryPoint_iff (by simp)).symm.trans
      (cobordismModel (2 * k + 1)).isBoundaryPoint_iff_isBoundaryPoint_val
  have bsecond : ∀ b : lowerCompl c',
      C.second b ∈ (cobordismModel (2 * k + 1)).boundary C.d.total ↔
        (b : c'.total) ∈ (cobordismModel (2 * k + 1)).boundary c'.total := fun b =>
    ((C.second_local b).isBoundaryPoint_iff (by simp)).symm.trans
      (cobordismModel (2 * k + 1)).isBoundaryPoint_iff_isBoundaryPoint_val
  refine ⟨j₁, j₂, fun a b e => ?_, fun a b e => ?_, meet, cover, fun a => ?_, fun b => ?_,
    fun v => ?_⟩
  · exact inj C.κ₁ σ₁ C.injective₁ σ₁κ σ₁o (congrArg Subtype.val (C.first_injective e))
  · exact inj C.κ₂ σ₂ C.injective₂ σ₂κ σ₂o (congrArg Subtype.val (C.second_injective e))
  · refine (bfirst _).trans (bd C.κ₁ σ₁ c.upper C.injective₁ up (fun q => ?_) C.local₁ σ₁κ σ₁o a)
    rw [c.boundary_total]
    exact Or.inr (mem_range_self q)
  · refine (bsecond _).trans (bd C.κ₂ σ₂ c'.lower C.injective₂ low (fun q => ?_) C.local₂ σ₂κ σ₂o b)
    rw [c'.boundary_total]
    exact Or.inl (Or.inl (mem_range_self q))
  · obtain ⟨hm, e⟩ := C.lower_eq v
    rw [e]
    refine congrArg C.first (Subtype.ext (σ₁o _ fun ⟨p, hp⟩ => ?_))
    exact C.notMem₁ p (hp ▸ mem_range_self v)

end Composite

section Presentation

variable {k : ℕ} {V Q V'' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B B' : CompactManifold.{u} (closedModel (2 * k))} {c : RelativeCobordism V Q B}
  {c' : RelativeCobordism Q V'' B'} (C : Realization.Composition c c') {ι₀ ι₁ : Type}
  {g₀ : ι₀ → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), V)}
  {g₁ : ι₁ → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Q)}
  {g : ι₁ → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), V)}

theorem exists_handlePresentation_composite (H₀ : HandlePresentation c.total g₀)
    (H₁ : HandlePresentation c'.total g₁) (low₀ : ∀ x, H₀.collar (x, 0) = c.lower x)
    (low₁ : ∀ q, H₁.collar (q, 0) = c'.lower q)
    (up : ∀ i a b, ‖b‖ ≤ 1 → c.upper (g₁ i (a, b)) = H₀.collar (g i (a, b), 1))
    (intQ : ∀ i a b, g₁ i (a, b) ∉ (manifoldModel (2 * k + 1)).boundary Q)
    (intV : ∀ i a b, g i (a, b) ∉ (manifoldModel (2 * k + 1)).boundary V)
    (dis : ∀ i j a a' b b', ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 → g i (a, b) ≠ g₀ j (a', b')) :
    ∃ H : HandlePresentation C.d.total (Sum.elim g₀ g), ∀ x, H.collar (x, 0) = C.d.lower x := by
  classical
  obtain ⟨j₁, j₂, inj₁, inj₂, meet, cover, bd₁, bd₂, low⟩ := exists_composite_embeddings C
  have up₀ : ∀ q, c.upper q = C.κ₁ (q, 0) := fun q => (C.zero₁ q).symm
  have seam : ∀ q, j₁ (c.upper q) = j₂ (H₁.collar (q, 0)) := fun q =>
    (meet _ _).2 ⟨q, rfl, low₁ q⟩
  have emb := C.continuous₁.isClosedEmbedding C.injective₁
  set glue : Q × unitInterval → C.d.total := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then j₂ (H₁.collar (p.1, doubleFlip p.2))
    else j₁ (C.κ₁ (p.1, doubleDown p.2)) with hglue
  have half : ∀ q (s : unitInterval), (s : ℝ) = 1 / 2 →
      j₂ (H₁.collar (q, doubleFlip s)) = j₁ (C.κ₁ (q, doubleDown s)) := by
    intro q s hs
    have e₁ : doubleFlip s = 0 := Subtype.ext (by
      rw [coe_doubleFlip hs.le, hs]
      norm_num)
    have e₂ : doubleDown s = 0 := Subtype.ext (by
      rw [coe_doubleDown hs.ge, hs]
      norm_num)
    rw [e₁, e₂, ← up₀, seam]
  have gluec : Continuous glue := by
    refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
      (j₂.continuous.comp (H₁.collar.continuous.comp
        (continuous_fst.prodMk (continuous_doubleFlip.comp continuous_snd)))).continuousOn
      (j₁.continuous.comp (C.continuous₁.comp
        (continuous_fst.prodMk (continuous_doubleDown.comp continuous_snd)))).continuousOn
      fun p hp => half p.1 p.2 hp
  set Θ : c.total → C.d.total := fun w =>
    if h : ∃ p, C.κ₁ p = w then glue h.choose else j₁ w with hΘ
  have Θκ : ∀ p, Θ (C.κ₁ p) = glue p := fun p => by
    have h : ∃ p', C.κ₁ p' = C.κ₁ p := ⟨p, rfl⟩
    refine (dite_eq_left h).trans ?_
    rw [C.injective₁ h.choose_spec]
  have Θoff : ∀ w ∉ range C.κ₁, Θ w = j₁ w := fun w hw =>
    dite_eq_right (show ¬∃ p, C.κ₁ p = w from hw)
  have Θlow : ∀ q (s : unitInterval), (s : ℝ) ≤ 1 / 2 →
      Θ (C.κ₁ (q, s)) = j₂ (H₁.collar (q, doubleFlip s)) := fun q s hs => by
    rw [Θκ]
    exact ite_eq_left hs
  have Θhigh : ∀ q (s : unitInterval), 1 / 2 < (s : ℝ) →
      Θ (C.κ₁ (q, s)) = j₁ (C.κ₁ (q, doubleDown s)) := fun q s hs => by
    rw [Θκ]
    exact ite_eq_right (not_le.2 hs)
  have Θcont : Continuous Θ := by
    have c₁ : ContinuousOn Θ (range C.κ₁) := by
      rw [← image_univ]
      refine (emb.isEmbedding.isInducing.continuousOn_image_iff).2 ?_
      exact gluec.continuousOn.congr fun p _ => Θκ p
    have c₂ : ContinuousOn Θ (C.κ₁ '' {p | (p.2 : ℝ) < 1})ᶜ := by
      refine j₁.continuous.continuousOn.congr fun w hw => ?_
      by_cases h : w ∈ range C.κ₁
      · obtain ⟨⟨q, s⟩, rfl⟩ := h
        have hs : s = 1 :=
          Subtype.ext (le_antisymm s.2.2 (not_lt.1 fun h => hw ⟨(q, s), h, rfl⟩))
        have hd : doubleDown (1 : unitInterval) = 1 := Subtype.ext (by
          rw [coe_doubleDown (by norm_num)]
          norm_num)
        rw [hs, Θhigh q 1 (by norm_num), hd]
      · exact Θoff w h
    have all : range C.κ₁ ∪ (C.κ₁ '' {p | (p.2 : ℝ) < 1})ᶜ = univ := by
      refine eq_univ_of_forall fun w => ?_
      by_cases h : w ∈ C.κ₁ '' {p | (p.2 : ℝ) < 1}
      · exact Or.inl (image_subset_range _ _ h)
      · exact Or.inr h
    rw [← continuousOn_univ, ← all]
    exact c₁.union_of_isClosed c₂ emb.isClosed_range (isOpen_image_collar C.local₁).isClosed_compl
  have mixed : ∀ q (u : unitInterval) v, j₂ (H₁.collar (q, u)) = j₁ v →
      u = 0 ∧ v = c.upper q := by
    intro q u v e
    obtain ⟨q', hv, hw⟩ := (meet _ _).1 e.symm
    rw [← low₁] at hw
    have h := Prod.ext_iff.1 (H₁.collar_injective hw)
    exact ⟨h.2, hv.trans (congrArg c.upper h.1.symm)⟩
  have image : ∀ w w', Θ w = j₂ w' → w' ∈ range H₁.collar := by
    intro w w' e
    have right : ∀ v, j₁ v = j₂ w' → w' ∈ range H₁.collar := fun v h => by
      obtain ⟨q, -, hq⟩ := (meet _ _).1 h
      exact ⟨(q, 0), (low₁ q).trans hq.symm⟩
    by_cases h : w ∈ range C.κ₁
    swap
    · exact right w ((Θoff w h).symm.trans e)
    obtain ⟨⟨q, s⟩, rfl⟩ := h
    rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
    · rw [Θlow q s hs] at e
      exact ⟨_, inj₂ e⟩
    · rw [Θhigh q s hs] at e
      exact right _ e
  have Θinj : Injective Θ := by
    have low_off : ∀ q (s : unitInterval), (s : ℝ) ≤ 1 / 2 → ∀ w ∉ range C.κ₁,
        Θ (C.κ₁ (q, s)) ≠ Θ w := by
      intro q s hs w hw e
      rw [Θlow q s hs, Θoff w hw] at e
      exact hw ⟨(q, 0), ((mixed _ _ _ e).2.trans (up₀ q)).symm⟩
    have high_off : ∀ q (s : unitInterval), 1 / 2 < (s : ℝ) → ∀ w ∉ range C.κ₁,
        Θ (C.κ₁ (q, s)) ≠ Θ w := by
      intro q s hs w hw e
      rw [Θhigh q s hs, Θoff w hw] at e
      exact hw ⟨_, inj₁ e⟩
    have low_high : ∀ q (s : unitInterval) q' (s' : unitInterval), (s : ℝ) ≤ 1 / 2 →
        1 / 2 < (s' : ℝ) → Θ (C.κ₁ (q, s)) ≠ Θ (C.κ₁ (q', s')) := by
      intro q s q' s' hs hs' e
      rw [Θlow q s hs, Θhigh q' s' hs'] at e
      have h := (mixed _ _ _ e).2
      rw [up₀] at h
      have h' := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (C.injective₁ h)
      change (doubleDown s' : ℝ) = 0 at h'
      rw [coe_doubleDown hs'.le] at h'
      linarith
    intro a b e
    by_cases ha : a ∈ range C.κ₁
    swap
    · by_cases hb : b ∈ range C.κ₁
      swap
      · rw [Θoff a ha, Θoff b hb] at e
        exact inj₁ e
      obtain ⟨⟨q, s⟩, rfl⟩ := hb
      rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
      · exact absurd e.symm (low_off q s hs a ha)
      · exact absurd e.symm (high_off q s hs a ha)
    obtain ⟨⟨q, s⟩, rfl⟩ := ha
    by_cases hb : b ∈ range C.κ₁
    swap
    · rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
      · exact absurd e (low_off q s hs b hb)
      · exact absurd e (high_off q s hs b hb)
    obtain ⟨⟨q', s'⟩, rfl⟩ := hb
    rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs <;>
      rcases le_or_gt (s' : ℝ) (1 / 2) with hs' | hs'
    · rw [Θlow q s hs, Θlow q' s' hs'] at e
      have h := Prod.ext_iff.1 (H₁.collar_injective (inj₂ e))
      have h2 : (doubleFlip s : ℝ) = doubleFlip s' := congrArg Subtype.val h.2
      rw [coe_doubleFlip hs, coe_doubleFlip hs'] at h2
      have es : s = s' := Subtype.ext (by linarith)
      rw [show q = q' from h.1, es]
    · exact absurd e (low_high q s q' s' hs hs')
    · exact absurd e.symm (low_high q' s' q s hs' hs)
    · rw [Θhigh q s hs, Θhigh q' s' hs'] at e
      have h := Prod.ext_iff.1 (C.injective₁ (inj₁ e))
      have h2 : (doubleDown s : ℝ) = doubleDown s' := congrArg Subtype.val h.2
      rw [coe_doubleDown hs.le, coe_doubleDown hs'.le] at h2
      have es : s = s' := Subtype.ext (by linarith)
      rw [show q = q' from h.1, es]
  have top : ∀ q, j₂ (H₁.collar (q, 1)) = Θ (c.upper q) := fun q => by
    have e : doubleFlip (0 : unitInterval) = 1 := Subtype.ext (by
      rw [coe_doubleFlip (by norm_num)]
      norm_num)
    rw [up₀, Θlow q 0 (by norm_num), e]
  have covΘ : range Θ = range j₁ ∪ range (j₂ ∘ H₁.collar) := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨w, rfl⟩
      by_cases h : w ∈ range C.κ₁
      swap
      · exact Or.inl ⟨w, (Θoff w h).symm⟩
      obtain ⟨⟨q, s⟩, rfl⟩ := h
      rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
      · exact Or.inr ⟨_, (Θlow q s hs).symm⟩
      · exact Or.inl ⟨_, (Θhigh q s hs).symm⟩
    · rintro _ ⟨v, rfl⟩
      by_cases h : v ∈ range C.κ₁
      swap
      · exact ⟨v, Θoff v h⟩
      obtain ⟨⟨q, s⟩, rfl⟩ := h
      rcases eq_or_lt_of_le s.2.1 with h0 | h0
      · have es : s = 0 := Subtype.ext h0.symm
        refine ⟨C.κ₁ (q, ⟨1 / 2, by norm_num, by norm_num⟩), ?_⟩
        have ef : doubleFlip ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := Subtype.ext (by
          rw [coe_doubleFlip le_rfl]
          norm_num)
        rw [es, Θlow q _ le_rfl, ef, ← up₀, seam]
      · set s' : unitInterval := ⟨(s + 1) / 2, by linarith, by linarith [s.2.2]⟩ with hs'
        have h : 1 / 2 < (s' : ℝ) := by
          change 1 / 2 < ((s : ℝ) + 1) / 2
          linarith
        have ed : doubleDown s' = s := Subtype.ext (by
          rw [coe_doubleDown h.le]
          change 2 * (((s : ℝ) + 1) / 2) - 1 = s
          ring)
        exact ⟨C.κ₁ (q, s'), by rw [Θhigh q s' h, ed]⟩
    · rintro _ ⟨⟨q, u⟩, rfl⟩
      set s : unitInterval := ⟨(1 - u) / 2, by linarith [u.2.2], by linarith [u.2.1]⟩ with hs
      have h : (s : ℝ) ≤ 1 / 2 := by
        change (1 - (u : ℝ)) / 2 ≤ 1 / 2
        linarith [u.2.1]
      have ef : doubleFlip s = u := Subtype.ext (by
        rw [coe_doubleFlip h]
        change 1 - 2 * ((1 - (u : ℝ)) / 2) = u
        ring)
      exact ⟨C.κ₁ (q, s), by rw [Θlow q s h, ef]; rfl⟩
  have T₁int : ∀ q ∈ openTubes g₁, q ∉ (manifoldModel (2 * k + 1)).boundary Q := by
    intro q hq
    obtain ⟨i, ⟨a, b⟩, -, rfl⟩ := mem_iUnion.1 hq
    exact intQ i a b
  have bΘ : ∀ w, Θ w ∈ (cobordismModel (2 * k + 1)).boundary C.d.total ↔
      w ∈ (cobordismModel (2 * k + 1)).boundary c.total ∧ ∀ q ∈ openTubes g₁, w ≠ c.upper q := by
    intro w
    by_cases h : w ∈ range C.κ₁
    swap
    · rw [Θoff w h, bd₁]
      have ne : ∀ q, w ≠ c.upper q := fun q e => h ⟨(q, 0), (e.trans (up₀ q)).symm⟩
      exact ⟨fun hw => ⟨hw.1, fun q _ => ne q⟩, fun hw => ⟨hw.1, fun q e => absurd e (ne q)⟩⟩
    obtain ⟨⟨q, s⟩, rfl⟩ := h
    have eup : ∀ q', C.κ₁ (q, s) = c.upper q' ↔ s = 0 ∧ q = q' := by
      intro q'
      rw [up₀]
      constructor
      · intro h
        have h' := Prod.ext_iff.1 (C.injective₁ h)
        exact ⟨h'.2, h'.1⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    rcases le_or_gt (s : ℝ) (1 / 2) with hs | hs
    · have s1 : (s : ℝ) < 1 := hs.trans_lt (by norm_num)
      have u0 : doubleFlip s = 0 ↔ (s : ℝ) = 1 / 2 := by
        rw [Subtype.ext_iff, coe_doubleFlip hs]
        change 1 - 2 * (s : ℝ) = 0 ↔ _
        constructor <;> intro <;> linarith
      have u1 : doubleFlip s = 1 ↔ s = 0 := by
        rw [Subtype.ext_iff, Subtype.ext_iff, coe_doubleFlip hs]
        change 1 - 2 * (s : ℝ) = 1 ↔ (s : ℝ) = 0
        constructor <;> intro <;> linarith
      have lq : ∀ q', H₁.collar (q, doubleFlip s) = c'.lower q' ↔ doubleFlip s = 0 ∧ q = q' := by
        intro q'
        rw [← low₁]
        constructor
        · intro h
          have h' := Prod.ext_iff.1 (H₁.collar_injective h)
          exact ⟨h'.2, h'.1⟩
        · rintro ⟨h0, rfl⟩
          rw [h0]
      rw [Θlow q s hs, bd₂, H₁.collar_mem_boundary, mem_boundary_collar q s1 (C.local₁ _ s1)]
      constructor
      · rintro ⟨h, h'⟩
        have key : q ∈ (manifoldModel (2 * k + 1)).boundary Q ∨
            doubleFlip s = 1 ∧ q ∉ openTubes g₁ := by
          rcases h with h0 | hq | h1
          · exact Or.inl (h' q ((lq q).2 ⟨h0, rfl⟩))
          · exact Or.inl hq
          · exact Or.inr h1
        refine ⟨?_, fun q' hq' e => ?_⟩
        · rcases key with hq | ⟨h1, -⟩
          · exact Or.inr hq
          · exact Or.inl (u1.1 h1)
        · obtain ⟨h0, rfl⟩ := (eup q').1 e
          rcases key with hq | ⟨-, hn⟩
          · exact T₁int q hq' hq
          · exact hn hq'
      · rintro ⟨h, h'⟩
        refine ⟨?_, fun q' e => ?_⟩
        · rcases h with h0 | hq
          · exact Or.inr (Or.inr ⟨u1.2 h0, fun hq => h' q hq ((eup q).2 ⟨h0, rfl⟩)⟩)
          · exact Or.inr (Or.inl hq)
        · obtain ⟨h0, rfl⟩ := (lq q').1 e
          rcases h with hs0 | hq
          · rw [u0, hs0] at h0
            norm_num at h0
          · exact hq
    · have s0 : s ≠ 0 := fun h => by
        rw [h] at hs
        norm_num at hs
      have ne : ∀ q', C.κ₁ (q, s) ≠ c.upper q' := fun q' e => s0 ((eup q').1 e).1
      have dne : ∀ q', C.κ₁ (q, doubleDown s) ≠ c.upper q' := fun q' e => by
        rw [up₀] at e
        have h' := congrArg (fun p : Q × unitInterval => (p.2 : ℝ)) (C.injective₁ e)
        change (doubleDown s : ℝ) = 0 at h'
        rw [coe_doubleDown hs.le] at h'
        linarith
      have same : C.κ₁ (q, doubleDown s) ∈ (cobordismModel (2 * k + 1)).boundary c.total ↔
          C.κ₁ (q, s) ∈ (cobordismModel (2 * k + 1)).boundary c.total := by
        rcases lt_or_eq_of_le s.2.2 with s1 | s1
        · have d1 : (doubleDown s : ℝ) < 1 := by
            rw [coe_doubleDown hs.le]
            linarith
          have d0 : doubleDown s ≠ 0 := fun h => by
            have h' : (doubleDown s : ℝ) = 0 := congrArg Subtype.val h
            rw [coe_doubleDown hs.le] at h'
            linarith
          rw [mem_boundary_collar q d1 (C.local₁ _ d1), mem_boundary_collar q s1 (C.local₁ _ s1),
            or_iff_right d0, or_iff_right s0]
        · have e : doubleDown s = s := Subtype.ext (by
            rw [coe_doubleDown hs.le, s1]
            norm_num)
          rw [e]
      rw [Θhigh q s hs, bd₁, same]
      exact ⟨fun h => ⟨h.1, fun q' _ => ne q'⟩, fun h => ⟨h.1, fun q' e => absurd e (dne q')⟩⟩
  have meetT : ∀ x t, (∃ q ∈ openTubes g₁, H₀.collar (x, t) = c.upper q) ↔
      t = 1 ∧ x ∈ openTubes g := by
    intro x t
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨i, ⟨a, b⟩, ⟨-, hb⟩, rfl⟩ := mem_iUnion.1 hq
      have hb' := (mem_ball_zero_iff.1 hb).le
      rw [up i a b hb'] at e
      have h := Prod.ext_iff.1 (H₀.collar_injective e)
      exact ⟨h.2, mem_iUnion.2 ⟨i, (a, b), ⟨mem_univ _, hb⟩, h.1.symm⟩⟩
    · rintro ⟨rfl, hx⟩
      obtain ⟨i, ⟨a, b⟩, ⟨-, hb⟩, rfl⟩ := mem_iUnion.1 hx
      exact ⟨g₁ i (a, b), mem_iUnion.2 ⟨i, (a, b), ⟨mem_univ _, hb⟩, rfl⟩,
        (up i a b (mem_ball_zero_iff.1 hb).le).symm⟩
  have h01 : ∀ (i : ι₀) p (q : Q), (∃ j a b, ‖b‖ ≤ 1 ∧ g₁ j (a, b) = q) →
      H₀.handle i p ≠ c.upper q := by
    rintro i p q ⟨j, a, b, hb, rfl⟩ e
    rw [up j a b hb, H₀.handle_eq_collar] at e
    obtain ⟨-, s, -, hs⟩ := e
    exact dis j i a s b p.2.1 hb (mem_closedBall_zero_iff.1 p.2.2) hs
  have inr_handle : ∀ (j : ι₁) (p : handleDisc k × handleDisc k) (w : c.total),
      j₂ (H₁.handle j p) = Θ w → ∃ a : HandleSphere (k + 1), a.1 = p.1.1 ∧
        w = H₀.collar (g j (a, p.2.1), 1) := by
    intro j p w e
    obtain ⟨⟨q, u⟩, h⟩ := image w _ e.symm
    obtain ⟨hu, a, ha, hq⟩ := (H₁.handle_eq_collar j p q u).1 h.symm
    refine ⟨a, ha, Θinj ?_⟩
    rw [← e, ← h, hu, hq, top, up j a p.2.1 (mem_closedBall_zero_iff.1 p.2.2)]
  have cross : ∀ i j p p', Θ (H₀.handle i p) ≠ j₂ (H₁.handle j p') := by
    intro i j p p' e
    obtain ⟨a, -, h⟩ := inr_handle j p' _ e.symm
    obtain ⟨-, s, -, hs⟩ := (H₀.handle_eq_collar i p _ _).1 h
    exact dis j i a s p'.2.1 p.2.1 (mem_closedBall_zero_iff.1 p'.2.2)
      (mem_closedBall_zero_iff.1 p.2.2) hs
  have T : openTubes (Sum.elim g₀ g) = openTubes g₀ ∪ openTubes g := by
    unfold openTubes
    exact iUnion_sum
  refine ⟨{
    collar := (⟨Θ, Θcont⟩ : C(c.total, C.d.total)).comp H₀.collar
    handle := Sum.elim (fun i => (⟨Θ, Θcont⟩ : C(c.total, C.d.total)).comp (H₀.handle i))
      (fun i => j₂.comp (H₁.handle i))
    collar_injective := Θinj.comp H₀.collar_injective
    handle_injective := fun i => ?_
    handle_disjoint := fun i j h => ?_
    handle_eq_collar := fun i p x t => ?_
    covers := ?_
    collar_mem_boundary := fun x t => ?_
    handle_mem_boundary := fun i p => ?_ }, fun x => ?_⟩
  · rcases i with i | i
    · exact Θinj.comp (H₀.handle_injective i)
    · exact inj₂.comp (H₁.handle_injective i)
  · rcases i with i | i <;> rcases j with j | j <;> refine disjoint_left.2 ?_ <;>
      rintro _ ⟨p, rfl⟩ ⟨p', e⟩
    · exact disjoint_left.1 (H₀.handle_disjoint fun h' => h (congrArg Sum.inl h'))
        (mem_range_self p) ⟨p', Θinj e⟩
    · exact cross i j p p' e.symm
    · exact cross j i p' p e
    · exact disjoint_left.1 (H₁.handle_disjoint fun h' => h (congrArg Sum.inr h'))
        (mem_range_self p) ⟨p', inj₂ e⟩
  · rcases i with i | i
    · change Θ (H₀.handle i p) = Θ (H₀.collar (x, t)) ↔ _
      rw [Θinj.eq_iff]
      exact H₀.handle_eq_collar i p x t
    · change j₂ (H₁.handle i p) = Θ (H₀.collar (x, t)) ↔
        t = 1 ∧ ∃ s : HandleSphere (k + 1), s.1 = p.1.1 ∧ x = g i (s, p.2.1)
      constructor
      · intro e
        obtain ⟨a, ha, h⟩ := inr_handle i p _ e
        have h' := Prod.ext_iff.1 (H₀.collar_injective h)
        exact ⟨h'.2, a, ha, h'.1⟩
      · rintro ⟨rfl, a, ha, rfl⟩
        rw [← up i a p.2.1 (mem_closedBall_zero_iff.1 p.2.2), ← top]
        exact congrArg j₂ ((H₁.handle_eq_collar i p _ _).2 ⟨rfl, a, ha, rfl⟩)
  · have c₀ : range H₀.collar ∪ ⋃ i, range (H₀.handle i) = univ := H₀.covers
    have c₁ : range H₁.collar ∪ ⋃ i, range (H₁.handle i) = univ := H₁.covers
    refine eq_univ_of_forall fun z => ?_
    have hΘ' : z ∈ range Θ → z ∈ range ((⟨Θ, Θcont⟩ : C(c.total, C.d.total)).comp H₀.collar) ∪
        ⋃ i, range ((Sum.elim (fun i => (⟨Θ, Θcont⟩ : C(c.total, C.d.total)).comp (H₀.handle i))
          (fun i => j₂.comp (H₁.handle i)) i :
            C(handleDisc k × handleDisc k, C.d.total))) := by
      rintro ⟨w, rfl⟩
      rcases (c₀.symm ▸ mem_univ w : w ∈ range H₀.collar ∪ ⋃ i, range (H₀.handle i))
        with ⟨p, rfl⟩ | hw
      · exact Or.inl ⟨p, rfl⟩
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
        exact Or.inr (mem_iUnion.2 ⟨Sum.inl i, p, rfl⟩)
    rcases cover z with ⟨v, rfl⟩ | ⟨w, rfl⟩
    · exact hΘ' (covΘ.symm ▸ Or.inl (mem_range_self v))
    · rcases (c₁.symm ▸ mem_univ w : w ∈ range H₁.collar ∪ ⋃ i, range (H₁.handle i))
        with ⟨p, rfl⟩ | hw
      · exact hΘ' (covΘ.symm ▸ Or.inr ⟨p, rfl⟩)
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hw
        exact Or.inr (mem_iUnion.2 ⟨Sum.inr i, p, rfl⟩)
  · change Θ (H₀.collar (x, t)) ∈ _ ↔ _
    rw [bΘ, H₀.collar_mem_boundary, T]
    have ne : (∀ q ∈ openTubes g₁, H₀.collar (x, t) ≠ c.upper q) ↔
        ¬(t = 1 ∧ x ∈ openTubes g) := by
      rw [← meetT]
      exact ⟨fun h ⟨q, hq, e⟩ => h q hq e, fun h q hq e => h ⟨q, hq, e⟩⟩
    rw [ne]
    have xint : x ∈ (manifoldModel (2 * k + 1)).boundary V → x ∉ openTubes g := by
      intro hx h
      obtain ⟨i, ⟨a, b⟩, -, rfl⟩ := mem_iUnion.1 h
      exact intV i a b hx
    have t0 : t = 0 → t ≠ 1 := fun h0 h1 => zero_ne_one (h0.symm.trans h1)
    rw [mem_union, not_or]
    constructor
    · rintro ⟨h0 | hx | ⟨h1, hn⟩, h⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr ⟨h1, hn, fun hn' => h ⟨h1, hn'⟩⟩)
    · rintro (h0 | hx | ⟨h1, hn, hn'⟩)
      · exact ⟨Or.inl h0, fun h => t0 h0 h.1⟩
      · exact ⟨Or.inr (Or.inl hx), fun h => xint hx h.2⟩
      · exact ⟨Or.inr (Or.inr ⟨h1, hn⟩), fun h => hn' h.2⟩
  · rcases i with i | i
    · change Θ (H₀.handle i p) ∈ _ ↔ _
      rw [bΘ, H₀.handle_mem_boundary]
      refine ⟨fun h => h.1, fun h => ⟨h, fun q hq => h01 i p q ?_⟩⟩
      obtain ⟨j, ⟨a, b⟩, ⟨-, hb⟩, rfl⟩ := mem_iUnion.1 hq
      exact ⟨j, a, b, (mem_ball_zero_iff.1 hb).le, rfl⟩
    · change j₂ (H₁.handle i p) ∈ _ ↔ _
      rw [bd₂, H₁.handle_mem_boundary]
      refine ⟨fun h => h.1, fun h => ⟨h, fun q e => ?_⟩⟩
      rw [← low₁, H₁.handle_eq_collar] at e
      exact absurd e.1 zero_ne_one
  · change Θ (H₀.collar (x, 0)) = C.d.lower x
    have h : c.lower x ∉ range C.κ₁ := fun ⟨p, hp⟩ => C.notMem₁ p (hp ▸ mem_range_self x)
    rw [low₀, Θoff _ h, low]

end Presentation

end Novikov.WallSurgery.Odd
