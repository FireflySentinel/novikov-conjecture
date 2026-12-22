module

public import Novikov.SmoothCobordism.Slide.InverseModel
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Rearrange.Values

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_rearranged {q s α β : ℕ} {x : c.total} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), g.criticalPoints = f.criticalPoints ∧
      η.toFun = ξ.toFun ∧ (∀ j, g (m.low j) = 1 / 4 ∧ m.low j ∈ g.criticalPoints ∧
        m.low j ∈ η.criticalOfIndex (q + 2)) ∧
      (∀ i, g (m.high i) = 3 / 4 ∧ m.high i ∈ g.criticalPoints ∧
        m.high i ∈ η.criticalOfIndex (q + 3)) ∧
      ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
        (y ∈ range m.high ∧ g y = 3 / 4) ∨
        ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8) := by
  classical
  have hlowmem : ∀ j, m.low j ∈ ξ.criticalOfIndex (q + 2) := fun j =>
    m.range_low ▸ mem_range_self j
  have hhighmem : ∀ i, m.high i ∈ ξ.criticalOfIndex (q + 3) := fun i =>
    m.range_high ▸ mem_range_self i
  set idx : c.total → ℕ := fun y => if hy : y ∈ f.criticalPoints then ξ.index y hy else 0
    with hidx
  have hidx_mem : ∀ y ∈ f.criticalPoints, ∀ l, y ∈ ξ.criticalOfIndex l ↔ idx y = l := by
    intro y hy l
    simp only [idx, dite_eq_left hy]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩
  have hidx_self : ∀ y ∈ f.criticalPoints, y ∈ ξ.criticalOfIndex (idx y) := fun y hy =>
    (hidx_mem y hy _).mpr rfl
  have hidx_ge : ∀ y ∈ f.criticalPoints, q + 2 ≤ idx y := by
    intro y hy
    by_contra h
    have h₁ := hidx_self y hy
    rw [h0 _ (not_le.mp h)] at h₁
    exact h₁
  have hidx_le : ∀ y ∈ f.criticalPoints, idx y ≤ k + 2 := by
    intro y hy
    simp only [idx, dite_eq_left hy]
    exact (Classical.choice (ξ.criticalChart y hy)).index_le
  set φ : ℕ → ℝ := fun l => if l = q + 2 then 1 / 4 else if l = q + 3 then 3 / 4
    else 1 - 1 / ((l : ℝ) + 8) with hφ
  have hφlow : φ (q + 2) = 1 / 4 := ite_eq_left rfl
  have hφhigh : φ (q + 3) = 3 / 4 := by
    change (if q + 3 = q + 2 then 1 / 4 else if q + 3 = q + 3 then 3 / 4 else _) = _
    rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hφtop : ∀ l, q + 4 ≤ l → φ l = 1 - 1 / ((l : ℝ) + 8) := by
    intro l hl
    change (if l = q + 2 then 1 / 4 else if l = q + 3 then 3 / 4 else _) = _
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hφbig : ∀ l, q + 4 ≤ l → 11 / 12 ≤ φ l := by
    intro l hl
    have h₁ : (12 : ℝ) ≤ (l : ℝ) + 8 := by
      have h₂ : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
      linarith
    have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) h₁
    rw [hφtop l hl]
    linarith
  have hφ1 : ∀ l, q + 4 ≤ l → φ l < 1 := by
    intro l hl
    have h₁ : 0 < 1 / ((l : ℝ) + 8) := by positivity
    rw [hφtop l hl]
    linarith
  have hφmono : ∀ a b, q + 2 ≤ a → a < b → φ a < φ b := by
    intro a b ha hab
    rcases lt_or_ge b (q + 4) with hb | hb
    · obtain rfl : a = q + 2 := by omega
      obtain rfl : b = q + 3 := by omega
      rw [hφlow, hφhigh]
      norm_num
    rcases lt_or_ge a (q + 4) with ha' | ha'
    · have h₁ := hφbig b hb
      rcases (show a = q + 2 ∨ a = q + 3 by omega) with rfl | rfl
      · rw [hφlow]
        linarith
      · rw [hφhigh]
        linarith
    · rw [hφtop a ha', hφtop b hb]
      have h₁ : (a : ℝ) + 8 < (b : ℝ) + 8 := by
        have h₂ : (a : ℝ) < b := by exact_mod_cast hab
        linarith
      have h₃ := one_div_lt_one_div_of_lt (by positivity) h₁
      linarith
  have hφI : ∀ l, q + 2 ≤ l → φ l ∈ Ioo (0 : ℝ) 1 := by
    intro l hl
    rcases lt_or_ge l (q + 4) with h | h
    · rcases (show l = q + 2 ∨ l = q + 3 by omega) with rfl | rfl
      · rw [hφlow]
        norm_num
      · rw [hφhigh]
        norm_num
    · exact ⟨lt_of_lt_of_le (by norm_num) (hφbig l h), hφ1 l h⟩
  obtain ⟨g, η, hgc, hηξ, hηidx, hga⟩ := ξ.exists_values (fun y => φ (idx y))
    (fun y hy => hφI _ (hidx_ge y hy)) fun y hy y' hy' hne htraj =>
      hφmono _ _ (hidx_ge y hy)
        (hord _ _ y y' (hidx_self y hy) (hidx_self y' hy') hne htraj)
  have hlowf : ∀ j, m.low j ∈ f.criticalPoints := fun j => (hlowmem j).1
  have hhighf : ∀ i, m.high i ∈ f.criticalPoints := fun i => (hhighmem i).1
  have glow : ∀ j, g (m.low j) = 1 / 4 := fun j => by
    rw [hga _ (hlowf j), (hidx_mem _ (hlowf j) _).mp (hlowmem j), hφlow]
  have ghigh : ∀ i, g (m.high i) = 3 / 4 := fun i => by
    rw [hga _ (hhighf i), (hidx_mem _ (hhighf i) _).mp (hhighmem i), hφhigh]
  have hlowg : ∀ j, m.low j ∈ g.criticalPoints := fun j => hgc ▸ hlowf j
  have hhighg : ∀ i, m.high i ∈ g.criticalPoints := fun i => hgc ▸ hhighf i
  have hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      (q + 4 ≤ idx y ∧ idx y ≤ k + 2 ∧ y ∈ η.criticalOfIndex (idx y) ∧
        g y = 1 - 1 / ((idx y : ℝ) + 8)) := by
    intro y hy
    rw [hgc] at hy
    have h₁ := hidx_ge y hy
    rcases lt_or_ge (idx y) (q + 4) with h | h
    · rcases (show idx y = q + 2 ∨ idx y = q + 3 by omega) with h | h
      · have h₂ : y ∈ range m.low := by
          rw [m.range_low]
          exact (hidx_mem y hy _).mpr h
        refine Or.inl ⟨h₂, ?_⟩
        obtain ⟨j, rfl⟩ := h₂
        exact glow j
      · have h₂ : y ∈ range m.high := by
          rw [m.range_high]
          exact (hidx_mem y hy _).mpr h
        refine Or.inr (Or.inl ⟨h₂, ?_⟩)
        obtain ⟨i, rfl⟩ := h₂
        exact ghigh i
    · refine Or.inr (Or.inr ⟨h, hidx_le y hy, ?_, ?_⟩)
      · rw [hηidx]
        exact hidx_self y hy
      · rw [hga y hy]
        exact hφtop _ h
  refine ⟨g, η, hgc, hηξ, fun j => ⟨glow j, hlowg j, ?_⟩, fun i => ⟨ghigh i, hhighg i, ?_⟩,
    fun y hy => ?_⟩
  · rw [hηidx]
    exact hlowmem j
  · rw [hηidx]
    exact hhighmem i
  rcases hcritv y hy with h | h | ⟨h₁, h₂, h₃, h₄⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨_, h₁, h₂, h₃, h₄⟩)

theorem eleven_div_twelve_le {l q : ℕ} (hl : q + 4 ≤ l) :
    (11 : ℝ) / 12 ≤ 1 - 1 / ((l : ℝ) + 8) := by
  have h₁ : (12 : ℝ) ≤ (l : ℝ) + 8 := by
    have h₂ : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
    linarith
  have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) h₁
  linarith

theorem low_level_facts {g : c.MorseFunction} (η : g.GradientLikeField) {E π : Type u}
    [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total))
    (hcov : IsCoveringMap p) {ι : Type u} [Fintype ι] (L : LevelCharts η (1 / 4) ι)
    (hε : L.ε < 1 / 32)
    (hcv : ∀ y ∈ g.criticalPoints, g y = 1 / 4 ∨ g y = 3 / 4 ∨ 11 / 12 ≤ g y)
    (hpt : ∀ y ∈ g.criticalPoints, g y = 1 / 4 → ∃ i, L.point i = y) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 32) :
    (∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p
      {y | L.lowered y < 1 / 4 - L.ε} {y | g y < 3 / 4 - δ}) n)) ∧
    ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p (g ⁻¹' Iic 0)
      {y | g y < 1 / 4 - L.ε}) n) := by
  have hpos := L.pos
  obtain ⟨-, V₂, V₃⟩ := level_vanishing η.speedFlow p hcov L (a := 1 / 16) (b := 1 / 2)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
    (fun y hy hv => by
      rcases hcv y hy with h | h | h
      · exact h
      · rw [h] at hv
        norm_num at hv
      · linarith [hv.2]) hpt
  have V₄ : ∀ n, Subsingleton (Relative.Homology ℤ
      (sublevelPair p (g ⁻¹' Iic (1 / 2 : ℝ)) {y | g y < 3 / 4 - δ}) n) := by
    intro n
    refine vanishing_interior η.speedFlow p hcov (a := 1 / 2) (b := 3 / 4 - δ) (by norm_num)
      (by linarith) (by linarith) (fun y hy hv => ?_) (A := g ⁻¹' Iic (1 / 2 : ℝ))
      (Y := {y | g y < 3 / 4 - δ})
      (fun y hy t ht => flow_mem_sublevel η.speedFlow y hy t ht)
      (fun y hy t ht => flow_mem_strict η.speedFlow y hy t ht) (fun _ _ h => h)
      (fun y (hy : g y < 3 / 4 - δ) => hy.le) n
    rcases hcv y hy with h | h | h
    all_goals linarith [hv.1, hv.2]
  have h₁ : {y : c.total | g y < 1 / 4 + L.ε} ⊆ g ⁻¹' Iic (1 / 2 : ℝ) :=
    fun y (hy : g y < 1 / 4 + L.ε) => show g y ≤ 1 / 2 by linarith
  have h₂ : g ⁻¹' Iic (1 / 2 : ℝ) ⊆ {y : c.total | g y < 3 / 4 - δ} :=
    fun y (hy : g y ≤ 1 / 2) => show g y < 3 / 4 - δ by linarith
  have h₃ : {y : c.total | L.lowered y < 1 / 4 - L.ε} ⊆ {y : c.total | g y < 1 / 4 + L.ε} :=
    fun y (hy : L.lowered y < 1 / 4 - L.ε) => (L.lowered_lt_iff y).1 (by linarith)
  refine ⟨fun n => subsingleton_trans p h₃ (h₁.trans h₂) n (V₂ n)
    (subsingleton_trans p h₁ h₂ n (V₃ n) (V₄ n)), fun n => ?_⟩
  have h₄ : g ⁻¹' Iic (0 : ℝ) ⊆ g ⁻¹' Iic (1 / 16 : ℝ) :=
    preimage_mono (Iic_subset_Iic.mpr (by norm_num))
  have h₅ : g ⁻¹' Iic (1 / 16 : ℝ) ⊆ {y : c.total | g y < 1 / 4 - L.ε} :=
    fun y (hy : g y ≤ 1 / 16) => show g y < 1 / 4 - L.ε by linarith
  refine subsingleton_trans p h₄ h₅ n ?_ ?_
  · refine vanishing_lower η.speedFlow p hcov (ε := 1 / 16) (by norm_num) (fun y hy => ?_) n
    rcases hcv y hy with h | h | h
    all_goals linarith
  · refine vanishing_interior η.speedFlow p hcov (a := 1 / 16) (b := 1 / 4 - L.ε) (by norm_num)
      (by linarith) (by linarith) (fun y hy hv => ?_) (A := g ⁻¹' Iic (1 / 16 : ℝ))
      (Y := {y | g y < 1 / 4 - L.ε})
      (fun y hy t ht => flow_mem_sublevel η.speedFlow y hy t ht)
      (fun y hy t ht => flow_mem_strict η.speedFlow y hy t ht) (fun _ _ h => h)
      (fun y (hy : g y < 1 / 4 - L.ε) => hy.le) n
    rcases hcv y hy with h | h | h
    all_goals linarith [hv.1, hv.2]

theorem high_level_facts {g : c.MorseFunction} (η : g.GradientLikeField) {E π : Type u}
    [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, c.total))
    (hcov : IsCoveringMap p) {ι : Type u} [Fintype ι] (L : LevelCharts η (3 / 4) ι)
    (hε : L.ε < 1 / 32)
    (hcv : ∀ y ∈ g.criticalPoints, g y = 1 / 4 ∨ g y = 3 / 4 ∨ 11 / 12 ≤ g y)
    (hpt : ∀ y ∈ g.criticalPoints, g y = 3 / 4 → ∃ i, L.point i = y) (n : ℕ)
    (h : Subsingleton (Relative.Homology ℤ
      (sublevelPair p (g ⁻¹' Iic (13 / 16 : ℝ)) (g ⁻¹' Iic 1)) n)) :
    Subsingleton (Relative.Homology ℤ
      (sublevelPair p {y | L.lowered y < 3 / 4 - L.ε} (g ⁻¹' Iic 1)) n) := by
  have hpos := L.pos
  obtain ⟨-, W₂, W₃⟩ := level_vanishing η.speedFlow p hcov L (a := 5 / 8) (b := 13 / 16)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
    (fun y hy hv => by
      rcases hcv y hy with h | h | h
      · rw [h] at hv
        norm_num at hv
      · exact h
      · linarith [hv.2]) hpt
  have h₁ : {y : c.total | g y < 3 / 4 + L.ε} ⊆ g ⁻¹' Iic (13 / 16 : ℝ) :=
    fun y (hy : g y < 3 / 4 + L.ε) => show g y ≤ 13 / 16 by linarith
  have h₂ : g ⁻¹' Iic (13 / 16 : ℝ) ⊆ g ⁻¹' Iic (1 : ℝ) :=
    preimage_mono (Iic_subset_Iic.mpr (by norm_num))
  have h₃ : {y : c.total | L.lowered y < 3 / 4 - L.ε} ⊆ {y : c.total | g y < 3 / 4 + L.ε} :=
    fun y (hy : L.lowered y < 3 / 4 - L.ε) => (L.lowered_lt_iff y).1 (by linarith)
  exact subsingleton_trans p h₃ (h₁.trans h₂) n (W₂ n) (subsingleton_trans p h₁ h₂ n (W₃ n) h)

end Novikov.SmoothCobordism.Slide.Inverse
