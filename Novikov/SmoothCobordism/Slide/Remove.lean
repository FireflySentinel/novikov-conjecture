module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Transfer
import Novikov.SmoothCobordism.Slide.Separation
import Novikov.SmoothCobordism.Uniqueness
import Novikov.SmoothCobordism.Rearrange.Values
import Novikov.SmoothCobordism.Level.Manifold

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
  {f g : c.MorseFunction} {ξ : f.GradientLikeField} {η : g.GradientLikeField}

theorem apply_le_of_mem_leftHandSet' (ξ : f.GradientLikeField) {x p : c.total}
    (h : x ∈ ξ.leftHandSet p) : f x ≤ f p := by
  obtain ⟨γ, h0, hγ, ht⟩ := h
  rw [← h0]
  exact ξ.apply_le_of_mem_leftHandSet hγ ht le_rfl

theorem le_apply_of_mem_rightHandSet' (ξ : f.GradientLikeField) {x p : c.total}
    (h : x ∈ ξ.rightHandSet p) : f p ≤ f x := by
  obtain ⟨γ, h0, hγ, ht⟩ := h
  rw [← h0]
  exact ξ.le_apply_of_mem_rightHandSet hγ ht le_rfl

theorem notMem_leftHandSet_of_mem_rightHandSet_self {w p : c.total}
    (hp : p ∈ f.criticalPoints) (hw : w ∉ f.criticalPoints) (hr : w ∈ ξ.rightHandSet p) :
    w ∉ ξ.leftHandSet p := by
  intro hl
  have e : f w = f p :=
    le_antisymm (apply_le_of_mem_leftHandSet' ξ hl) (le_apply_of_mem_rightHandSet' ξ hr)
  have h01 : f w ∈ Ioo (0 : ℝ) 1 := e ▸ mem_Ioo_of_mem_criticalPoints hp
  have h₁ := apply_le_of_mem_leftHandSet' ξ ((flow_mem_leftHandSet_iff (ξ := ξ) h01 hp 1).mpr hl)
  have h₂ := strictMono_value_flow ξ h01 hw zero_lt_one
  simp only [flow_zero] at h₂
  exact absurd h₁ (not_le.mpr (e ▸ h₂))

theorem eq_of_mem_rightHandSet_of_mem_criticalPoints {w p : c.total}
    (hp : p ∈ f.criticalPoints) (hw : w ∈ f.criticalPoints) (hr : w ∈ ξ.rightHandSet p) :
    w = p := by
  have h := (mem_rightHandSet_iff ξ (mem_Ioo_of_mem_criticalPoints hw) hp).mp hr
  simp only [flow_criticalPoint ξ hw] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem eq_of_mem_leftHandSet_of_mem_criticalPoints {w p : c.total}
    (hp : p ∈ f.criticalPoints) (hw : w ∈ f.criticalPoints) (hl : w ∈ ξ.leftHandSet p) :
    w = p := by
  have h := (mem_leftHandSet_iff ξ (mem_Ioo_of_mem_criticalPoints hw) hp).mp hl
  simp only [flow_criticalPoint ξ hw] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

theorem notMem_leftHandSet_of_isOrdered (hξ : ξ.IsOrdered) {p r w : c.total} {l m : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hr : r ∈ ξ.criticalOfIndex m) (hlm : m ≤ l)
    (hw : w ∉ f.criticalPoints) (h : w ∈ ξ.rightHandSet p) : w ∉ ξ.leftHandSet r := by
  intro hl
  by_cases e : p = r
  · subst e
    exact notMem_leftHandSet_of_mem_rightHandSet_self hp.1 hw h hl
  · exact absurd (hξ l m p r hp hr e ⟨w, h, hl⟩) (not_lt.mpr hlm)

theorem isMIntegralCurveOn_of_eq {γ : ℝ → c.total}
    {v w : (x : c.total) → TangentSpace (cobordismModel (k + 1)) x} {s : Set ℝ}
    (h : IsMIntegralCurveOn γ v s) (e : ∀ t ∈ s, v (γ t) = w (γ t)) :
    IsMIntegralCurveOn γ w s := fun t ht => by
  rw [← e t ht]
  exact h t ht

theorem mem_leftHandSet_of_curve {γ : ℝ → c.total} {p : c.total}
    (hγ : IsMIntegralCurveOn γ ξ.toFun (Ici 0)) (hlim : Tendsto γ atTop (𝓝 p)) {t : ℝ}
    (ht : 0 ≤ t) : γ t ∈ ξ.leftHandSet p := by
  refine ⟨γ ∘ (· + t), by simp, ?_, hlim.comp (tendsto_atTop_add_const_right atTop t tendsto_id)⟩
  refine (hγ.comp_add t).mono fun s (hs : 0 ≤ s) => ?_
  change 0 ≤ s + t
  linarith

theorem mem_rightHandSet_of_curve {γ : ℝ → c.total} {p : c.total}
    (hγ : IsMIntegralCurveOn γ ξ.toFun (Iic 0)) (hlim : Tendsto γ atBot (𝓝 p)) {t : ℝ}
    (ht : t ≤ 0) : γ t ∈ ξ.rightHandSet p := by
  refine ⟨γ ∘ (· + t), by simp, ?_, hlim.comp (tendsto_atBot_add_const_right atBot t tendsto_id)⟩
  refine (hγ.comp_add t).mono fun s (hs : s ≤ 0) => ?_
  change s + t ≤ 0
  linarith

theorem apply_lt_of_eqOn_slab {g g₂ : c.MorseFunction} (η : g₂.GradientLikeField) {a b : ℝ}
    (hb : b < 1) (hslab : ∀ x, g x ∉ Ioo a b → g₂ x = g x)
    (hcrit : ∀ r ∈ g₂.criticalPoints, g r < a ∨ b < g r) (hcg : ∀ r ∈ g₂.criticalPoints,
      g₂ r = g r) {x : c.total} (hx : g x ∈ Ioo a b) (ha : 0 < a) : g₂ x < b := by
  have hx01 : g₂ x ∈ Ioo (0 : ℝ) 1 :=
    (apply_mem_Ioo_iff g g₂ x).mp ⟨ha.trans hx.1, hx.2.trans hb⟩
  have hxc : x ∉ g₂.criticalPoints := fun h => by
    rcases hcrit x h with h' | h'
    · exact absurd hx.1 (not_lt.mpr h'.le)
    · exact absurd hx.2 (not_lt.mpr h'.le)
  set h : ℝ → ℝ := fun t => g (flow η t x) with hh
  set h₂ : ℝ → ℝ := fun t => g₂ (flow η t x) with hh₂
  have hhc : Continuous h := g.contMDiff.continuous.comp (continuous_flow_time η x)
  have hmono : StrictMono h₂ := strictMono_value_flow η hx01 hxc
  have h0 : h 0 = g x := by rw [hh]; simp only [flow_zero]
  have h₂0 : h₂ 0 = g₂ x := by rw [hh₂]; simp only [flow_zero]
  by_cases hex : ∃ T, 0 ≤ T ∧ b ≤ h T
  · obtain ⟨T, hT, hbT⟩ := hex
    obtain ⟨t, ht, htb⟩ := intermediate_value_Icc hT hhc.continuousOn
      (show b ∈ Icc (h 0) (h T) from ⟨h0 ▸ hx.2.le, hbT⟩)
    have htpos : 0 < t := lt_of_le_of_ne ht.1 fun e => by
      rw [← e, h0] at htb
      exact absurd htb hx.2.ne
    have e : h₂ t = b := by
      have h' := hslab (flow η t x) (by
        change h t ∉ Ioo a b
        rw [htb]
        exact fun q => lt_irrefl _ q.2)
      change h₂ t = h t at h'
      rw [h', htb]
    rw [← h₂0, ← e]
    exact hmono htpos
  push Not at hex
  rcases tendsto_criticalPoint_or_tendsto_one η hx01 with ⟨r, hr, hlim⟩ | hlim
  · have hgr : Tendsto h atTop (𝓝 (g r)) := (g.contMDiff.continuous.tendsto r).comp hlim
    have hle : g r ≤ b := le_of_tendsto hgr
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hex t ht).le)
    have hra : g r < a := (hcrit r hr).resolve_right (not_lt.mpr hle)
    obtain ⟨t₁, ht₁, ht₁0⟩ := ((hgr.eventually (gt_mem_nhds hra)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨t, ht, hta⟩ := intermediate_value_Icc' ht₁0 hhc.continuousOn
      (show a ∈ Icc (h t₁) (h 0) from ⟨ht₁.le, h0 ▸ hx.1.le⟩)
    have e : h₂ t = a := by
      have h' := hslab (flow η t x) (by
        change h t ∉ Ioo a b
        rw [hta]
        exact fun q => lt_irrefl _ q.1)
      change h₂ t = h t at h'
      rw [h', hta]
    have hg₂ : Tendsto h₂ atTop (𝓝 (g₂ r)) := (g₂.contMDiff.continuous.tendsto r).comp hlim
    have hge : h₂ t ≤ g₂ r := hmono.monotone.ge_of_tendsto hg₂ t
    rw [e, hcg r hr] at hge
    exact absurd hra (not_lt.mpr hge)
  · set K : Set c.total := {y | g y ≤ b} with hK
    have hKc : IsCompact K := (isClosed_le g.contMDiff.continuous continuous_const).isCompact
    have hxK : x ∈ K := hx.2.le
    obtain ⟨y, hy, hmax⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ g₂.contMDiff.continuous.continuousOn
    have hy1 : g₂ y < 1 := by
      refine lt_of_le_of_ne (g₂.mem_Icc y).2 fun e => ?_
      have h1 : g y = 1 := (g.eq_one_iff y).mpr ((g₂.eq_one_iff y).mp e)
      have h2 : g y ≤ b := hy
      linarith
    have hle : (1 : ℝ) ≤ g₂ y := le_of_tendsto hlim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hmax (show flow η t x ∈ K from (hex t ht).le))
    exact absurd hy1 (not_lt.mpr hle)

theorem apply_mem_Ioo_of_eqOn_slab {g g₂ : c.MorseFunction} (η : g₂.GradientLikeField) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (hslab : ∀ x, g x ∉ Ioo a b → g₂ x = g x)
    (hcrit : ∀ r ∈ g₂.criticalPoints, g r < a ∨ b < g r) (hcg : ∀ r ∈ g₂.criticalPoints,
      g₂ r = g r) {x : c.total} (hx : g x ∈ Ioo a b) : g₂ x ∈ Ioo a b := by
  refine ⟨?_, apply_lt_of_eqOn_slab η hb hslab hcrit hcg hx ha⟩
  have h := apply_lt_of_eqOn_slab (g := g.reverse) (g₂ := g₂.reverse) η.reverse
    (a := 1 - b) (b := 1 - a) (by linarith)
    (fun y hy => by
      change 1 - g₂ y = 1 - g y
      rw [hslab y fun q => hy ⟨by change 1 - b < 1 - g y; linarith [q.2],
        by change 1 - g y < 1 - a; linarith [q.1]⟩])
    (fun r hr => by
      rw [criticalPoints_reverse] at hr
      rcases hcrit r hr with h | h
      · exact Or.inr (by change 1 - a < 1 - g r; linarith)
      · exact Or.inl (by change 1 - g r < 1 - b; linarith))
    (fun r hr => by
      rw [criticalPoints_reverse] at hr
      change 1 - g₂ r = 1 - g r
      rw [hcg r hr])
    (x := x) ⟨by change 1 - b < 1 - g x; linarith [hx.2],
      by change 1 - g x < 1 - a; linarith [hx.1]⟩ (by linarith)
  change 1 - g₂ x < 1 - a at h
  linarith

theorem Marking.exists_remove [ConnectedSpace c.total] [Nonempty V'] {q s n l : ℕ}
    {x : c.total} (m : Marking ξ q s (n + 1) (l + 1) x)
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) (hord : ξ.IsOrdered)
    (hone : ∃! y, m.sphere (Fin.last n) y ∈ range (m.belt (Fin.last l)))
    (hmiss : ∀ b, b ≠ Fin.last l →
      Disjoint (range (m.sphere (Fin.last n))) (range (m.belt b))) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s n l x),
      g.criticalPoints = range m'.low ∪ range m'.high ∧ η.IsOrdered ∧
        ∀ a b, m'.entry a b = m.entry a.castSucc b.castSucc := by
  classical
  have hdim := m.dim_eq
  set p := m.low (Fin.last l) with hp
  set p' := m.high (Fin.last n) with hp'
  have hlow : ∀ j, m.low j ∈ ξ.criticalOfIndex (q + 2) := fun j =>
    m.range_low ▸ mem_range_self j
  have hhigh : ∀ i, m.high i ∈ ξ.criticalOfIndex (q + 3) := fun i =>
    m.range_high ▸ mem_range_self i
  have hne : ∀ j i, m.low j ≠ m.high i := by
    intro j i h
    obtain ⟨h₁, e₁⟩ := hlow j
    obtain ⟨h₂, e₂⟩ := hhigh i
    have e : ξ.index (m.low j) h₁ = ξ.index (m.high i) h₂ := by
      congr 1
    omega
  have hidx : ∀ r ∈ f.criticalPoints, (∃ j, r = m.low j) ∨ ∃ i, r = m.high i := by
    intro r hr
    rw [hcrit] at hr
    rcases hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨i, rfl⟩]
  set a : c.total → ℝ := fun r =>
    if r = p then 1 / 4 else if r = p' then 3 / 4 else if r ∈ range m.low then 1 / 8 else 7 / 8
    with ha
  have hap : a p = 1 / 4 := ite_eq_left rfl
  have hap' : a p' = 3 / 4 := by
    simp only [ha, ite_true]
    rw [ite_eq_right (hne (Fin.last l) (Fin.last n)).symm]
  have halow : ∀ j, j ≠ Fin.last l → a (m.low j) = 1 / 8 := by
    intro j hj
    have h₁ : m.low j ≠ p := fun h => hj (m.low_injective h)
    have h₂ : m.low j ≠ p' := hne j _
    simp only [ha, ite_eq_right h₁, ite_eq_right h₂, ite_eq_left (mem_range_self (f := m.low) j)]
  have hahigh : ∀ i, i ≠ Fin.last n → a (m.high i) = 7 / 8 := by
    intro i hi
    have h₁ : m.high i ≠ p := (hne _ i).symm
    have h₂ : m.high i ≠ p' := fun h => hi (m.high_injective h)
    have h₃ : m.high i ∉ range m.low := fun ⟨j, h⟩ => hne j i h
    simp only [ha, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
  have halow' : ∀ j, a (m.low j) ≤ 1 / 4 ∧ 0 < a (m.low j) := by
    intro j
    by_cases hj : j = Fin.last l
    · rw [hj, ← hp, hap]
      norm_num
    · rw [halow j hj]
      norm_num
  have hahigh' : ∀ i, 3 / 4 ≤ a (m.high i) ∧ a (m.high i) < 1 := by
    intro i
    by_cases hi : i = Fin.last n
    · rw [hi, ← hp', hap']
      norm_num
    · rw [hahigh i hi]
      norm_num
  have haI : ∀ r ∈ f.criticalPoints, a r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr
    rcases hidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨(halow' j).2, (halow' j).1.trans_lt (by norm_num)⟩
    · exact ⟨lt_of_lt_of_le (by norm_num) (hahigh' i).1, (hahigh' i).2⟩
  have hmono : ∀ r ∈ f.criticalPoints, ∀ r' ∈ f.criticalPoints, r ≠ r' →
      (ξ.rightHandSet r ∩ ξ.leftHandSet r').Nonempty → a r < a r' := by
    intro r hr r' hr' hrr hw
    rcases hidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩ <;> rcases hidx r' hr' with ⟨j', rfl⟩ | ⟨i', rfl⟩
    · exact absurd (hord _ _ _ _ (hlow j) (hlow j') hrr hw) (lt_irrefl _)
    · exact ((halow' j).1.trans_lt (by norm_num)).trans_le (hahigh' i').1
    · exact absurd (hord _ _ _ _ (hhigh i) (hlow j') hrr hw) (by omega)
    · exact absurd (hord _ _ _ _ (hhigh i) (hhigh i') hrr hw) (lt_irrefl _)
  obtain ⟨g, η, hgc, hηξ, hηidx, hga⟩ := ξ.exists_values a haI hmono
  have hlowc : ∀ j, m.low j ∈ g.criticalPoints := fun j => hgc ▸ (hlow j).1
  have hhighc : ∀ i, m.high i ∈ g.criticalPoints := fun i => hgc ▸ (hhigh i).1
  have hglow : ∀ j, g (m.low j) ≤ 1 / 4 := fun j => (hga _ (hlow j).1).symm ▸ (halow' j).1
  have hghigh : ∀ i, 3 / 4 ≤ g (m.high i) := fun i => (hga _ (hhigh i).1).symm ▸ (hahigh' i).1
  have hgp : g p = 1 / 4 := (hga _ (hlow _).1).trans hap
  have hgp' : g p' = 3 / 4 := (hga _ (hhigh _).1).trans hap'
  have hgidx : ∀ r ∈ g.criticalPoints, (∃ j, r = m.low j) ∨ ∃ i, r = m.high i := fun r hr =>
    hidx r (hgc ▸ hr)
  have hηlow : ∀ j, m.low j ∈ η.criticalOfIndex (q + 2) := fun j => (hηidx _).symm ▸ hlow j
  have hηhigh : ∀ i, m.high i ∈ η.criticalOfIndex (q + 3) := fun i => (hηidx _).symm ▸ hhigh i
  have hleft : ∀ r, η.leftHandSet r = ξ.leftHandSet r := leftHandSet_congr hηξ
  have hright : ∀ r, η.rightHandSet r = ξ.rightHandSet r := rightHandSet_congr hηξ
  have hηord : η.IsOrdered := by
    intro l l' r r' hr hr' hrr hw
    rw [hright, hleft] at hw
    exact hord l l' r r' (hηidx l ▸ hr) (hηidx l' ▸ hr') hrr hw
  have hreg : ∀ b : ℝ, b = 1 / 2 ∨ b = 27 / 32 → ∀ r ∈ g.criticalPoints, g r ≠ b := by
    intro b hb r hr h
    have har := hga r (hgc ▸ hr)
    rw [h] at har
    have : a r = 1 / 4 ∨ a r = 3 / 4 ∨ a r = 1 / 8 ∨ a r = 7 / 8 := by
      simp only [ha]
      split_ifs <;> simp
    rcases hb with rfl | rfl <;> rcases this with e | e | e | e <;> rw [e] at har <;> norm_num at har
  have hbI : ∀ b : ℝ, b = 1 / 2 ∨ b = 27 / 32 → b ∈ Ioo (0 : ℝ) 1 := by
    rintro b (rfl | rfl) <;> norm_num
  have hcritv : ∀ y, f (m.level.incl y) = m.value := fun y => by
    have h : m.level.incl y ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self y
    exact h
  have hfreg : ∀ r ∈ f.criticalPoints, f r ≠ m.value := by
    intro r hr h
    rcases hidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact (m.apply_low_lt j).ne h
    · exact (m.lt_apply_high i).ne' h
  have hvI : m.value ∈ Ioo (0 : ℝ) 1 := ⟨m.value_pos, m.value_lt_one⟩
  have hlvI : ∀ y, g (m.level.incl y) ∈ Ioo (0 : ℝ) 1 := fun y =>
    (apply_mem_Ioo_iff f g _).mp ((hcritv y).symm ▸ hvI)
  have hlvc : ∀ y, m.level.incl y ∉ g.criticalPoints := fun y h =>
    hfreg _ (hgc ▸ h) (hcritv y)
  have hlvlow : ∀ y j, m.level.incl y ∉ ξ.leftHandSet (m.low j) := fun y j h =>
    absurd (apply_le_of_mem_leftHandSet' ξ h) (not_le.mpr ((hcritv y).symm ▸ m.apply_low_lt j))
  have hlvhigh : ∀ y i, m.level.incl y ∉ ξ.rightHandSet (m.high i) := fun y i h =>
    absurd (le_apply_of_mem_rightHandSet' ξ h)
      (not_le.mpr ((hcritv y).symm ▸ m.lt_apply_high i))
  have hhit : ∀ b : ℝ, b = 1 / 2 ∨ b = 27 / 32 → ∀ y,
      (b = 27 / 32 → m.level.incl y ∉ ξ.leftHandSet p') → m.level.incl y ∈ hitSet η b := by
    intro b hb y hy
    refine mem_hitSet_of_regular (hbI b hb) (hreg b hb) (hlvI y) (hlvc y) (fun r hr hrb => ?_)
      fun r hr hrb => ?_
    · rw [hleft]
      rcases hgidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
      · exact hlvlow y j
      · have h34 := hghigh i
        rcases hb with rfl | rfl
        · linarith
        · by_cases hi : i = Fin.last n
          · rw [hi]
            exact hy rfl
          · rw [hga _ (hhigh i).1, hahigh i hi] at hrb
            norm_num at hrb
    · rw [hright]
      rcases hgidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
      · have h14 := hglow j
        rcases hb with rfl | rfl <;> linarith
      · exact hlvhigh y i
  have hk : 1 ≤ k := by omega
  obtain ⟨L₁⟩ := g.exists_level hk (hbI _ (Or.inl rfl)).1 (hbI _ (Or.inl rfl)).2
    (hreg _ (Or.inl rfl))
  obtain ⟨L₃⟩ := g.exists_level hk (hbI _ (Or.inr rfl)).1 (hbI _ (Or.inr rfl)).2
    (hreg _ (Or.inr rfl))
  have : Nonempty m.level.manifold := ⟨m.sphere (Fin.last n) m.spherePoint⟩
  have : Nonempty L₁.manifold := by
    have h := value_hitPoint (hhit _ (Or.inl rfl) (Classical.arbitrary m.level.manifold)
      fun h => absurd h (by norm_num))
    have h' : hitPoint η (1 / 2) (m.level.incl (Classical.arbitrary m.level.manifold)) ∈
        g.toFun ⁻¹' {1 / 2} := h
    rw [← L₁.range_eq] at h'
    exact ⟨h'.choose⟩
  have : Nonempty L₃.manifold := by
    have hV : Nonempty V' := by
      exact inferInstance
    obtain ⟨v'⟩ := hV
    have h1 : g (c.upper v') = 1 := (g.eq_one_iff _).mpr (mem_range_self v')
    have h2 : (27 / 32 : ℝ) ∈ Icc (g p') (g (c.upper v')) := by
      rw [hgp', h1]
      norm_num
    obtain ⟨y, hy⟩ := intermediate_value_univ p' (c.upper v') g.contMDiff.continuous h2
    have h' : y ∈ g.toFun ⁻¹' {27 / 32} := hy
    rw [← L₃.range_eq] at h'
    exact ⟨h'.choose⟩
  obtain ⟨Φ₁, hΦ₁s, hΦ₁t, hΦ₁⟩ := exists_level_partialDiffeomorph hηξ m.level L₁
  obtain ⟨Φ₂, hΦ₂s, hΦ₂t, hΦ₂⟩ := exists_level_partialDiffeomorph hηξ m.level L₃
  have htransfer : ∀ (b : ℝ), b = 1 / 2 ∨ b = 27 / 32 → ∀ (L : g.Level b)
      (Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) m.level.manifold
        L.manifold ∞), Φ.source = m.level.incl ⁻¹' hitSet η b →
      Φ.target = L.incl ⁻¹' hitSet ξ m.value →
      (∀ y ∈ Φ.source, L.incl (Φ y) = hitPoint η b (m.level.incl y)) →
      (∀ y ∈ Φ.source, ∀ r ∈ g.criticalPoints,
        (L.incl (Φ y) ∈ ξ.leftHandSet r ↔ m.level.incl y ∈ ξ.leftHandSet r) ∧
        (L.incl (Φ y) ∈ ξ.rightHandSet r ↔ m.level.incl y ∈ ξ.rightHandSet r)) ∧
      ∀ z, (∃ i, L.incl z ∈ ξ.leftHandSet (m.high i)) ∨
        (∃ j, L.incl z ∈ ξ.rightHandSet (m.low j)) → z ∈ Φ.target := by
    intro b hb L Φ hs ht hΦ
    have hLv : ∀ z, g (L.incl z) = b := fun z => by
      have h : L.incl z ∈ g.toFun ⁻¹' {b} := L.range_eq ▸ mem_range_self z
      exact h
    refine ⟨fun y hy r hr => ?_, fun z hz => ?_⟩
    · rw [← hleft, ← hright, hΦ y hy]
      have h01 : g (m.level.incl y) ∈ Ioo (0 : ℝ) 1 := hlvI y
      exact ⟨flow_mem_leftHandSet_iff h01 hr _, flow_mem_rightHandSet_iff h01 hr _⟩
    · rw [ht]
      have hzc : L.incl z ∉ f.criticalPoints := fun h =>
        hreg b hb _ (hgc.symm ▸ h) (hLv z)
      have hzI : f (L.incl z) ∈ Ioo (0 : ℝ) 1 :=
        (apply_mem_Ioo_iff g f _).mp ((hLv z).symm ▸ hbI b hb)
      refine mem_hitSet_of_regular hvI hfreg hzI hzc (fun r hr hrv => ?_) fun r hr hrv => ?_
      · rcases hidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · rcases hz with ⟨i, hz⟩ | ⟨j, hz⟩
          · exact disjoint_left.mp (disjoint_leftHandSet ξ (hne j' i).symm) hz
          · exact notMem_leftHandSet_of_isOrdered hord (hlow j) (hlow j') le_rfl hzc hz
        · exact absurd hrv (not_lt.mpr (m.lt_apply_high i').le)
      · rcases hidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · exact absurd hrv (not_lt.mpr (m.apply_low_lt j').le)
        · rcases hz with ⟨i, hz⟩ | ⟨j, hz⟩
          · exact fun h => notMem_leftHandSet_of_isOrdered hord (hhigh i') (hhigh i) le_rfl hzc h hz
          · exact disjoint_left.mp (disjoint_rightHandSet ξ (hne j i')) hz
  obtain ⟨hinv₁, hback₁⟩ := htransfer _ (Or.inl rfl) L₁ Φ₁ hΦ₁s hΦ₁t hΦ₁
  obtain ⟨hinv₂, hback₂⟩ := htransfer _ (Or.inr rfl) L₃ Φ₂ hΦ₂s hΦ₂t hΦ₂
  have huniv : ∀ y, y ∈ Φ₁.source := fun y => by
    rw [hΦ₁s]
    exact hhit _ (Or.inl rfl) y fun h => absurd h (by norm_num)
  have hloc₁ : ∀ y ∈ Φ₁.source,
      IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ₁ y :=
    fun y hy => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ₁ hy
  have hloc₂ : ∀ y ∈ Φ₂.source,
      IsLocalDiffeomorphAt (manifoldModel (k + 1)) (manifoldModel (k + 1)) ∞ Φ₂ y :=
    fun y hy => PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ₂ hy
  have hrangesphere : ∀ (b : ℝ), b = 1 / 2 ∨ b = 27 / 32 → ∀ (L : g.Level b)
      (Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) m.level.manifold
        L.manifold ∞) (i : Fin (n + 1)), (∀ y, m.sphere i y ∈ Φ.source) →
      (∀ y ∈ Φ.source, ∀ r ∈ g.criticalPoints,
        (L.incl (Φ y) ∈ ξ.leftHandSet r ↔ m.level.incl y ∈ ξ.leftHandSet r) ∧
        (L.incl (Φ y) ∈ ξ.rightHandSet r ↔ m.level.incl y ∈ ξ.rightHandSet r)) →
      (∀ z, (∃ i, L.incl z ∈ ξ.leftHandSet (m.high i)) ∨
        (∃ j, L.incl z ∈ ξ.rightHandSet (m.low j)) → z ∈ Φ.target) →
      range (Φ ∘ m.sphere i) = L.incl ⁻¹' ξ.leftHandSet (m.high i) := by
    intro b _ L Φ i hs hinv hback
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      have h : m.sphere i y ∈ m.level.incl ⁻¹' ξ.leftHandSet (m.high i) :=
        m.range_sphere i ▸ mem_range_self y
      exact (hinv _ (hs y) _ (hhighc i)).1.mpr h
    · intro hz
      have ht : z ∈ Φ.target := hback z (Or.inl ⟨i, hz⟩)
      have hy : Φ.invFun z ∈ Φ.source := Φ.map_target' ht
      have e : Φ (Φ.invFun z) = z := Φ.right_inv' ht
      have h : Φ.invFun z ∈ range (m.sphere i) := by
        rw [m.range_sphere]
        refine (hinv _ hy _ (hhighc i)).1.mp ?_
        rwa [e]
      obtain ⟨y, hy'⟩ := h
      exact ⟨y, by rw [comp_apply, hy', e]⟩
  have hrangebelt : ∀ (b : ℝ), b = 1 / 2 ∨ b = 27 / 32 → ∀ (L : g.Level b)
      (Φ : PartialDiffeomorph (manifoldModel (k + 1)) (manifoldModel (k + 1)) m.level.manifold
        L.manifold ∞) (j : Fin (l + 1)), (∀ y, m.belt j y ∈ Φ.source) →
      (∀ y ∈ Φ.source, ∀ r ∈ g.criticalPoints,
        (L.incl (Φ y) ∈ ξ.leftHandSet r ↔ m.level.incl y ∈ ξ.leftHandSet r) ∧
        (L.incl (Φ y) ∈ ξ.rightHandSet r ↔ m.level.incl y ∈ ξ.rightHandSet r)) →
      (∀ z, (∃ i, L.incl z ∈ ξ.leftHandSet (m.high i)) ∨
        (∃ j, L.incl z ∈ ξ.rightHandSet (m.low j)) → z ∈ Φ.target) →
      range (Φ ∘ m.belt j) = L.incl ⁻¹' ξ.rightHandSet (m.low j) := by
    intro b _ L Φ j hs hinv hback
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      have h : m.belt j y ∈ m.level.incl ⁻¹' ξ.rightHandSet (m.low j) :=
        m.range_belt j ▸ mem_range_self y
      exact (hinv _ (hs y) _ (hlowc j)).2.mpr h
    · intro hz
      have ht : z ∈ Φ.target := hback z (Or.inr ⟨j, hz⟩)
      have hy : Φ.invFun z ∈ Φ.source := Φ.map_target' ht
      have e : Φ (Φ.invFun z) = z := Φ.right_inv' ht
      have h : Φ.invFun z ∈ range (m.belt j) := by
        rw [m.range_belt]
        refine (hinv _ hy _ (hlowc j)).2.mp ?_
        rwa [e]
      obtain ⟨y, hy'⟩ := h
      exact ⟨y, by rw [comp_apply, hy', e]⟩
  have hsph₁ : ∀ i, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (manifoldModel (k + 1)) ∞ (Φ₁ ∘ m.sphere i) := fun i =>
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_sphere i)
      (fun _ => huniv _) hloc₁ Φ₁.toPartialEquiv.injOn
  have hbelt₁ : ∀ j, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) ∞ (Φ₁ ∘ m.belt j) := fun j =>
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_belt j)
      (fun _ => huniv _) hloc₁ Φ₁.toPartialEquiv.injOn
  have htr₁ : IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) (Φ₁ ∘ m.sphere (Fin.last n)) (Φ₁ ∘ m.belt (Fin.last l)) :=
    isTransverse_comp (m.isSmoothEmbedding_sphere _).isImmersion.contMDiff
      (m.isSmoothEmbedding_belt _).isImmersion.contMDiff (fun _ => huniv _) (fun _ => huniv _)
      hloc₁ Φ₁.toPartialEquiv.injOn (m.isTransverse _ _)
  have hSex : ∀ d, s + 4 = d → ∃ S : HandleSphere d → L₁.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (d - 1)) (manifoldModel (k + 1)) ∞ S ∧
      range S = range (Φ₁ ∘ m.belt (Fin.last l)) ∧
      IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (d - 1)))
        (manifoldModel (k + 1)) (Φ₁ ∘ m.sphere (Fin.last n)) S := by
    rintro d rfl
    exact ⟨_, hbelt₁ _, rfl, htr₁⟩
  obtain ⟨S, hS, hSrange, htr⟩ := hSex (k + 2 - (q + 2)) (by omega)
  have hSr : range S = L₁.incl ⁻¹' η.rightHandSet p := by
    rw [hSrange, hright]
    exact hrangebelt _ (Or.inl rfl) L₁ Φ₁ _ (fun _ => huniv _) hinv₁ hback₁
  have hTr : range (Φ₁ ∘ m.sphere (Fin.last n)) = L₁.incl ⁻¹' η.leftHandSet p' := by
    rw [hleft]
    exact hrangesphere _ (Or.inl rfl) L₁ Φ₁ _ (fun _ => huniv _) hinv₁ hback₁
  have hone' : ∃! y, (Φ₁ ∘ m.sphere (Fin.last n)) y ∈ range S := by
    obtain ⟨y₀, ⟨z₀, hz₀⟩, huniq⟩ := hone
    refine ⟨y₀, ?_, fun y hy => huniq y ?_⟩
    · change (Φ₁ ∘ m.sphere (Fin.last n)) y₀ ∈ range S
      rw [hSrange]
      exact ⟨z₀, by rw [comp_apply, comp_apply, hz₀]⟩
    · have hy' : (Φ₁ ∘ m.sphere (Fin.last n)) y ∈ range S := hy
      rw [hSrange] at hy'
      obtain ⟨z, hz⟩ := hy'
      exact ⟨z, Φ₁.toPartialEquiv.injOn (huniv _) (huniv _) hz⟩
  set U : Set c.total := g ⁻¹' Ioo (3 / 16) (13 / 16) ∩
    ⋂ j : Fin l, (closure (η.rightHandSet (m.low j.castSucc)))ᶜ with hU
  have hUo : IsOpen U :=
    (isOpen_Ioo.preimage g.contMDiff.continuous).inter
      (isOpen_iInter_of_finite fun _ => isClosed_closure.isOpen_compl)
  have hKcl : ∀ j, IsClosed {y | g y = 1 / 2 ∧ y ∈ η.rightHandSet (m.low j)} := by
    intro j
    have e : {y | g y = 1 / 2 ∧ y ∈ η.rightHandSet (m.low j)} =
        L₁.incl '' range (Φ₁ ∘ m.belt j) := by
      rw [hrangebelt _ (Or.inl rfl) L₁ Φ₁ j (fun _ => huniv _) hinv₁ hback₁,
        image_preimage_eq_inter_range, L₁.range_eq, hright, inter_comm]
      rfl
    rw [e]
    exact ((isCompact_range (hbelt₁ j).isEmbedding.continuous).image
      L₁.isSmoothEmbedding.isEmbedding.continuous).isClosed
  have hpj : ∀ j : Fin l, p ≠ m.low j.castSucc := fun j h =>
    (Fin.castSucc_lt_last j).ne' (m.low_injective h)
  have hp'i : ∀ i : Fin n, p' ≠ m.high i.castSucc := fun i h =>
    (Fin.castSucc_lt_last i).ne' (m.high_injective h)
  have hcross : ∀ (j : Fin l) (w : c.total), w ∈ η.leftHandSet p' →
      w ∉ η.rightHandSet (m.low j.castSucc) := by
    intro j w hwl hwr
    by_cases hwc : w ∈ g.criticalPoints
    · exact hne j.castSucc (Fin.last n)
        ((eq_of_mem_rightHandSet_of_mem_criticalPoints (hlowc _) hwc hwr).symm.trans
          (eq_of_mem_leftHandSet_of_mem_criticalPoints (hhighc _) hwc hwl))
    have hwI : g w ∈ Ioo (0 : ℝ) 1 := by
      have h1 := le_apply_of_mem_rightHandSet' η hwr
      have h2 := apply_le_of_mem_leftHandSet' η hwl
      exact ⟨(mem_Ioo_of_mem_criticalPoints (hlowc j.castSucc)).1.trans_le h1,
        h2.trans_lt (mem_Ioo_of_mem_criticalPoints (hhighc (Fin.last n))).2⟩
    have hwh : w ∈ hitSet η (1 / 2) := by
      refine mem_hitSet_of_regular (hbI _ (Or.inl rfl)) (hreg _ (Or.inl rfl)) hwI hwc
        (fun r hr hrb => ?_) fun r hr hrb => ?_
      · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · exact disjoint_left.mp (disjoint_leftHandSet η (hne j' (Fin.last n)).symm) hwl
        · have := hghigh i'
          linarith
      · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · have := hglow j'
          linarith
        · exact fun h => notMem_leftHandSet_of_isOrdered hηord (hηhigh i') (hηhigh (Fin.last n))
            le_rfl hwc h hwl
    have h : hitPoint η (1 / 2) w ∈ g.toFun ⁻¹' {1 / 2} := value_hitPoint hwh
    rw [← L₁.range_eq] at h
    obtain ⟨z, hz⟩ := h
    have hzl : z ∈ range (Φ₁ ∘ m.sphere (Fin.last n)) := by
      rw [hTr, mem_preimage, hz]
      exact (flow_mem_leftHandSet_iff hwI (hhighc _) _).mpr hwl
    have hzr : z ∈ range (Φ₁ ∘ m.belt j.castSucc) := by
      rw [hrangebelt _ (Or.inl rfl) L₁ Φ₁ _ (fun _ => huniv _) hinv₁ hback₁, ← hright,
        mem_preimage, hz]
      exact (flow_mem_rightHandSet_iff hwI (hlowc _) _).mpr hwr
    obtain ⟨y₁, hy₁⟩ := hzl
    obtain ⟨y₂, hy₂⟩ := hzr
    have e : m.sphere (Fin.last n) y₁ = m.belt j.castSucc y₂ :=
      Φ₁.toPartialEquiv.injOn (huniv _) (huniv _) (hy₁.trans hy₂.symm)
    exact disjoint_left.mp (hmiss _ (Fin.castSucc_lt_last j).ne) (mem_range_self y₁)
      (e ▸ mem_range_self y₂)
  have htraj : η.trajectory p p' ⊆ U := by
    have hmemU : ∀ w, g w ∈ Ioo (3 / 16 : ℝ) (13 / 16) →
        (∀ j : Fin l, w ∉ closure (η.rightHandSet (m.low j.castSucc))) → w ∈ U :=
      fun w h₁ h₂ => ⟨h₁, mem_iInter.mpr h₂⟩
    rintro w (rfl | rfl | ⟨hwr, hwl⟩)
    · refine hmemU _ (by rw [hgp]; norm_num) fun j => ?_
      refine notMem_closure_rightHandSet_low (hbI _ (Or.inl rfl)) (hreg _ (Or.inl rfl))
        (hlowc _) (hKcl _) (hηlow (Fin.last l)) (disjoint_left.mpr fun w hwl hwr => ?_)
        (disjoint_rightHandSet η (hpj j)) (fun r hr hrb w hw hwp => ?_)
        fun r hr hrb w hw hwp => ?_
      · by_cases hwc : w ∈ g.criticalPoints
        · exact hpj j ((eq_of_mem_leftHandSet_of_mem_criticalPoints (hlowc _) hwc hwl).symm.trans
            (eq_of_mem_rightHandSet_of_mem_criticalPoints (hlowc _) hwc hwr))
        · exact notMem_leftHandSet_of_isOrdered hηord (hηlow j.castSucc) (hηlow (Fin.last l))
            le_rfl hwc hwr hwl
      · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · exact notMem_leftHandSet_of_isOrdered hηord (hηlow (Fin.last l)) (hηlow j') le_rfl hw
            hwp
        · have := hghigh i'
          linarith
      · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · have := hglow j'
          linarith
        · exact disjoint_left.mp (disjoint_rightHandSet η (hne (Fin.last l) i')) hwp
    · refine hmemU _ (by rw [hgp']; norm_num) fun j => ?_
      refine notMem_closure_rightHandSet_high (hbI _ (Or.inl rfl)) (hreg _ (Or.inl rfl))
        (hlowc _) (hKcl _) (hηhigh (Fin.last n)) (disjoint_left.mpr fun w hwl => hcross j w hwl)
        (disjoint_rightHandSet η (hne j.castSucc (Fin.last n)).symm)
        (fun r hr hrb w hw hwp => ?_) fun r hr hrb w hw hwp => ?_
      · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · exact disjoint_left.mp (disjoint_leftHandSet η (hne j' (Fin.last n)).symm) hwp
        · have := hghigh i'
          linarith
      · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · have := hglow j'
          linarith
        · exact fun h => notMem_leftHandSet_of_isOrdered hηord (hηhigh i') (hηhigh (Fin.last n))
            le_rfl hw h hwp
    · have hwc : w ∉ g.criticalPoints := fun h =>
        hne (Fin.last l) (Fin.last n)
          ((eq_of_mem_rightHandSet_of_mem_criticalPoints (hlowc _) h hwr).symm.trans
            (eq_of_mem_leftHandSet_of_mem_criticalPoints (hhighc _) h hwl))
      have h1 : 1 / 4 ≤ g w := hgp ▸ le_apply_of_mem_rightHandSet' η hwr
      have h2 : g w ≤ 3 / 4 := hgp' ▸ apply_le_of_mem_leftHandSet' η hwl
      have hwI : g w ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩
      refine hmemU _ ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩
        fun j hcl => ?_
      have hwh : w ∈ hitSet η (1 / 2) := by
        refine mem_hitSet_of_regular (hbI _ (Or.inl rfl)) (hreg _ (Or.inl rfl)) hwI hwc
          (fun r hr hrb => ?_) fun r hr hrb => ?_
        · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
          · exact notMem_leftHandSet_of_isOrdered hηord (hηlow (Fin.last l)) (hηlow j') le_rfl hwc
              hwr
          · have := hghigh i'
            linarith
        · rcases hgidx r hr with ⟨j', rfl⟩ | ⟨i', rfl⟩
          · have := hglow j'
            linarith
          · exact disjoint_left.mp (disjoint_rightHandSet η (hne (Fin.last l) i')) hwr
      exact disjoint_left.mp (disjoint_rightHandSet η (hpj j)) hwr
        (mem_rightHandSet_of_mem_closure (hlowc _) (hKcl _) hwh hcl)
  obtain ⟨g₂, η₂, hg₂c, hη₂idx, hg₂eq, hη₂eq⟩ := η.exists_cancel (p := p) (q := p') (l := q + 2)
    (hηlow _) (hηhigh _) (a := 1 / 2) (b₀ := 3 / 16) (b₁ := 13 / 16) L₁ (by norm_num)
    (by rw [hgp]; norm_num) (by rw [hgp']; norm_num) (by norm_num) (fun r hr hrI => by
      rcases hgidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
      · by_cases hj : j = Fin.last l
        · exact Or.inl (by rw [hj])
        · rw [hga _ (hlow j).1, halow j hj] at hrI
          norm_num at hrI
      · by_cases hi : i = Fin.last n
        · exact Or.inr (by rw [hi])
        · rw [hga _ (hhigh i).1, hahigh i hi] at hrI
          norm_num at hrI)
    S (Φ₁ ∘ m.sphere (Fin.last n)) hS (hsph₁ _) hSr hTr hone' htr hUo htraj
  have hslab : ∀ y, g y ∉ Ioo (3 / 16 : ℝ) (13 / 16) → g₂ y = g y := fun y hy => hg₂eq hy
  have hfield : ∀ y ∉ U, η₂.toFun y = η.toFun y := fun y hy => hη₂eq hy
  have hcrit₂ : ∀ r ∈ g₂.criticalPoints,
      ((∃ j : Fin l, r = m.low j.castSucc) ∧ g r = 1 / 8) ∨
        (∃ i : Fin n, r = m.high i.castSucc) ∧ g r = 7 / 8 := by
    intro r hr
    rw [hg₂c] at hr
    obtain ⟨hr, hr'⟩ := hr
    rcases hgidx r hr with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · have hj : j ≠ Fin.last l := fun h => hr' (Or.inl (by rw [h]))
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      exact Or.inl ⟨⟨j', rfl⟩, (hga _ (hlow _).1).trans (halow _ hj)⟩
    · have hi : i ≠ Fin.last n := fun h => hr' (Or.inr (by rw [h]; rfl))
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
      exact Or.inr ⟨⟨i', rfl⟩, (hga _ (hhigh _).1).trans (hahigh _ hi)⟩
  have hcg : ∀ r ∈ g₂.criticalPoints, g₂ r = g r := fun r hr => hslab r fun h => by
    rcases hcrit₂ r hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at h <;> norm_num at h
  have hin : ∀ y, g y ∈ Ioo (3 / 16 : ℝ) (13 / 16) → g₂ y ∈ Ioo (3 / 16 : ℝ) (13 / 16) :=
    fun y hy => apply_mem_Ioo_of_eqOn_slab η₂ (by norm_num) (by norm_num) hslab
      (fun r hr => by
        rcases hcrit₂ r hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
        exacts [Or.inl (by norm_num), Or.inr (by norm_num)]) hcg hy
  have hlevel : g₂ ⁻¹' {(27 / 32 : ℝ)} = g ⁻¹' {(27 / 32 : ℝ)} := by
    ext y
    change g₂ y = 27 / 32 ↔ g y = 27 / 32
    by_cases hy : g y ∈ Ioo (3 / 16 : ℝ) (13 / 16)
    · have h := hin y hy
      constructor <;> intro e
      · rw [e] at h
        norm_num at h
      · rw [e] at hy
        norm_num at hy
    · rw [hslab y hy]
  have hout : ∀ y, 13 / 16 ≤ g₂ y → g y ∉ Ioo (3 / 16 : ℝ) (13 / 16) := fun y h hy =>
    absurd (hin y hy).2 (not_lt.mpr h)
  have hout' : ∀ y, g₂ y ≤ 3 / 16 → g y ∉ Ioo (3 / 16 : ℝ) (13 / 16) := fun y h hy =>
    absurd (hin y hy).1 (not_lt.mpr h)
  have hL₃v : ∀ z, g (L₃.incl z) = 27 / 32 := fun z => by
    have h : L₃.incl z ∈ g.toFun ⁻¹' {27 / 32} := L₃.range_eq ▸ mem_range_self z
    exact h
  let L₂ : g₂.Level (27 / 32) :=
    { manifold := L₃.manifold
      incl := L₃.incl
      isSmoothEmbedding := L₃.isSmoothEmbedding
      range_eq := L₃.range_eq.trans hlevel.symm }
  have hηU : ∀ y, g y ∉ Ioo (3 / 16 : ℝ) (13 / 16) → y ∉ U := fun y h hy => h hy.1
  have hH1 : ∀ z, g z = 27 / 32 → ∀ r, (z ∈ η₂.leftHandSet r ↔ z ∈ η.leftHandSet r) := by
    intro z hz r
    have hz₂ : g₂ z = 27 / 32 := by
      rw [hslab z (by rw [hz]; norm_num), hz]
    constructor
    · rintro ⟨γ, h0, hγ, hlim⟩
      refine ⟨γ, h0, isMIntegralCurveOn_of_eq hγ fun t (ht : 0 ≤ t) => hfield _ (hηU _ ?_), hlim⟩
      refine hout _ ?_
      have hmono := η₂.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
      have h := hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) (show t ∈ Ici (0 : ℝ) from ht) ht
      simp only [comp_apply, h0, hz₂] at h
      linarith
    · rintro ⟨γ, h0, hγ, hlim⟩
      refine ⟨γ, h0, isMIntegralCurveOn_of_eq hγ fun t (ht : 0 ≤ t) => (hfield _ (hηU _ ?_)).symm,
        hlim⟩
      have hmono := η.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
      have h := hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) (show t ∈ Ici (0 : ℝ) from ht) ht
      simp only [comp_apply, h0, hz] at h
      intro q
      linarith [q.2]
  have hrU : ∀ (j : Fin l) y, y ∈ η.rightHandSet (m.low j.castSucc) → y ∉ U := fun j y hy h =>
    mem_iInter.mp h.2 j (subset_closure hy)
  have hH2 : ∀ (j : Fin l) z, g z = 27 / 32 →
      (z ∈ η₂.rightHandSet (m.low j.castSucc) ↔ z ∈ η.rightHandSet (m.low j.castSucc)) := by
    intro j z hz
    set r := m.low j.castSucc with hr
    have hz₂ : g₂ z = 27 / 32 := by
      rw [hslab z (by rw [hz]; norm_num), hz]
    have hgr : g r = 1 / 8 :=
      (hga _ (hlow _).1).trans (halow _ (Fin.castSucc_lt_last j).ne)
    have hr₂ : r ∈ g₂.criticalPoints := by
      rw [hg₂c]
      refine ⟨hlowc _, ?_⟩
      rintro (h | h)
      · exact hpj j h.symm
      · exact hne j.castSucc (Fin.last n) h
    constructor
    swap
    · rintro ⟨γ, h0, hγ, hlim⟩
      exact ⟨γ, h0, isMIntegralCurveOn_of_eq hγ fun t (ht : t ≤ 0) =>
        (hfield _ (hrU j _ (mem_rightHandSet_of_curve hγ hlim ht))).symm, hlim⟩
    intro hzr
    have hzI₂ : g₂ z ∈ Ioo (0 : ℝ) 1 := by
      rw [hz₂]
      norm_num
    have hzc : z ∉ g₂.criticalPoints := fun h => by
      rcases hcrit₂ z h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [hz] at e <;> norm_num at e
    have hlim := (mem_rightHandSet_iff η₂ hzI₂ hr₂).mp hzr
    have hglim : Tendsto (fun t => g (flow η₂ t z)) atBot (𝓝 (1 / 8)) :=
      hgr ▸ (g.contMDiff.continuous.tendsto r).comp hlim
    obtain ⟨T, hT, hT0⟩ := ((hglim.eventually (gt_mem_nhds (show (1 / 8 : ℝ) < 3 / 16 by
      norm_num))).and (eventually_le_atBot (0 : ℝ))).exists
    set w := flow η₂ T z with hw
    have hwI₂ : g₂ w ∈ Ioo (0 : ℝ) 1 := value_flow_mem_Ioo η₂ hzI₂ T
    have hwg₂ : g₂ w = g w := hslab w fun h => absurd h.1 (not_lt.mpr hT.le)
    have hwr₂ : w ∈ η₂.rightHandSet r := (flow_mem_rightHandSet_iff hzI₂ hr₂ T).mpr hzr
    have hwr : w ∈ η.rightHandSet r := by
      obtain ⟨γ, h0, hγ, hl⟩ := hwr₂
      refine ⟨γ, h0, isMIntegralCurveOn_of_eq hγ fun t (ht : t ≤ 0) => hfield _ (hηU _ ?_), hl⟩
      refine hout' _ ?_
      have hmono := η₂.monotoneOn_comp_integralCurve (convex_Iic 0) hγ
      have h := hmono (show t ∈ Iic (0 : ℝ) from ht) (show (0 : ℝ) ∈ Iic (0 : ℝ) from le_rfl) ht
      simp only [comp_apply, h0, hwg₂] at h
      exact h.trans hT.le
    have hwI : g w ∈ Ioo (0 : ℝ) 1 := hwg₂ ▸ hwI₂
    have hrg : r ∈ g.criticalPoints := hlowc _
    have hwc : w ∉ g.criticalPoints := fun h => by
      have e := eq_of_mem_rightHandSet_of_mem_criticalPoints hrg h hwr
      exact flow_notMem_criticalPoints η₂ hzc T (by rw [← hw, e]; exact hr₂)
    set δ : ℝ → c.total := fun t => flow η t w with hδ
    have hδr : ∀ t, δ t ∈ η.rightHandSet r := fun t =>
      (flow_mem_rightHandSet_iff hwI hrg t).mpr hwr
    have hδI : ∀ t, g (δ t) ∈ Ioo (0 : ℝ) 1 := fun t => value_flow_mem_Ioo η hwI t
    have hδI₂ : ∀ t, g₂ (δ t) ∈ Ioo (0 : ℝ) 1 := fun t => (apply_mem_Ioo_iff g g₂ _).mp (hδI t)
    have hbig : ∃ t, 0 ≤ t ∧ 27 / 32 < g (δ t) := by
      have key : ∀ y : ℝ, 27 / 32 < y → Tendsto (fun t => g (δ t)) atTop (𝓝 y) →
          ∃ t, 0 ≤ t ∧ 27 / 32 < g (δ t) := fun y hy h => by
        obtain ⟨t, h₁, h₂⟩ := ((h.eventually (lt_mem_nhds hy)).and
          (eventually_ge_atTop (0 : ℝ))).exists
        exact ⟨t, h₂, h₁⟩
      rcases tendsto_criticalPoint_or_tendsto_one η hwI with ⟨r', hr', hl⟩ | hl
      · have hwl : w ∈ η.leftHandSet r' := (mem_leftHandSet_iff η hwI hr').mpr hl
        refine key (g r') ?_ ((g.contMDiff.continuous.tendsto r').comp hl)
        rcases hgidx r' hr' with ⟨j', rfl⟩ | ⟨i', rfl⟩
        · exact absurd hwl (notMem_leftHandSet_of_isOrdered hηord (hηlow j.castSucc) (hηlow j')
            le_rfl hwc hwr)
        · by_cases hi : i' = Fin.last n
          · rw [hi] at hwl
            exact absurd hwr (hcross j w hwl)
          · rw [hga _ (hhigh i').1, hahigh i' hi]
            norm_num
      · exact key 1 (by norm_num) hl
    obtain ⟨t₀, ht₀, hbig⟩ := hbig
    set h : ℝ → ℝ := fun τ => speed (g (δ τ)) / speed (g₂ (δ τ)) with hh
    have hδc : Continuous δ := continuous_flow_time η w
    have hhc : Continuous h :=
      (continuous_speed.comp (g.contMDiff.continuous.comp hδc)).div
        (continuous_speed.comp (g₂.contMDiff.continuous.comp hδc)) fun τ =>
        (speed_pos (hδI₂ τ)).ne'
    have hδfield : ∀ τ, field η (δ τ) = h τ • field η₂ (δ τ) := by
      intro τ
      have e : η₂.toFun (δ τ) = η.toFun (δ τ) := hfield _ (hrU j _ (hδr τ))
      change speed (g (δ τ)) • η.toFun (δ τ) =
        (speed (g (δ τ)) / speed (g₂ (δ τ))) • (speed (g₂ (δ τ)) • η₂.toFun (δ τ))
      rw [e, smul_smul, div_mul_cancel₀ _ (speed_pos (hδI₂ τ)).ne']
    have horbit : ∀ t, 0 ≤ t → δ t = flow η₂ (∫ τ in (0 : ℝ)..t, h τ) w := by
      intro t ht
      have hderiv : ∀ τ ∈ Icc (0 : ℝ) t, HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) δ
          (Icc 0 t) τ ((1 : ℝ →L[ℝ] ℝ).smulRight (h τ • field η₂ (δ τ))) := by
        intro τ _
        rw [← hδfield]
        exact (isMIntegralCurve_flow η w τ).hasMFDerivWithinAt
      have hres := flow_eq_of_isMIntegralCurveOn_smul η₂ hhc ht hderiv
      have e₀ : δ 0 = w := flow_zero η w
      rwa [e₀] at hres
    set Θ : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, h τ with hΘ
    have hΘc : Continuous Θ :=
      intervalIntegral.continuous_primitive (fun a b => hhc.intervalIntegrable a b) 0
    have hzw : flow η₂ (-T) w = z := by rw [hw, flow_neg_flow]
    have hwc₂ : w ∉ g₂.criticalPoints := flow_notMem_criticalPoints η₂ hzc T
    have hge : -T ≤ Θ t₀ := by
      have hmono := strictMono_value_flow η₂ hwI₂ hwc₂
      have hbig₂ : g₂ (δ t₀) = g (δ t₀) := hslab _ fun h => by
        have h2 := h.2
        linarith
      refine (hmono.le_iff_le).mp ?_
      change g₂ (flow η₂ (-T) w) ≤ g₂ (flow η₂ (Θ t₀) w)
      rw [hzw, ← horbit t₀ ht₀, hbig₂, hz₂]
      exact hbig.le
    have hΘ0 : Θ 0 = 0 := intervalIntegral.integral_same
    obtain ⟨t₁, ht₁, hΘt₁⟩ := intermediate_value_Icc ht₀ hΘc.continuousOn
      (show -T ∈ Icc (Θ 0) (Θ t₀) from ⟨by rw [hΘ0]; linarith, hge⟩)
    have e : δ t₁ = z := by
      rw [horbit t₁ ht₁.1]
      change flow η₂ (Θ t₁) w = z
      rw [hΘt₁, hzw]
    exact e ▸ hδr t₁
  have hcast : ∀ {N : ℕ} (i : Fin N), i.castSucc ≠ Fin.last N := fun i => (Fin.castSucc_lt_last i).ne
  have hsmem : ∀ (i : Fin n) y, m.sphere i.castSucc y ∈ Φ₂.source := by
    intro i y
    rw [hΦ₂s]
    refine hhit _ (Or.inr rfl) _ fun _ => ?_
    have h : m.sphere i.castSucc y ∈ m.level.incl ⁻¹' ξ.leftHandSet (m.high i.castSucc) :=
      m.range_sphere _ ▸ mem_range_self y
    exact disjoint_left.mp (disjoint_leftHandSet ξ (hp'i i).symm) h
  have hbmem : ∀ (j : Fin l) y, m.belt j.castSucc y ∈ Φ₂.source := by
    intro j y
    rw [hΦ₂s]
    refine hhit _ (Or.inr rfl) _ fun _ h => ?_
    have h₁ : m.belt j.castSucc y ∈ m.level.incl ⁻¹' ξ.rightHandSet (m.low j.castSucc) :=
      m.range_belt _ ▸ mem_range_self y
    have h₂ : m.belt j.castSucc y ∈ range (m.sphere (Fin.last n)) := by
      rw [m.range_sphere]
      exact h
    exact disjoint_left.mp (hmiss _ (hcast j)) h₂ (mem_range_self y)
  have hsph₂ : ∀ i : Fin n, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (manifoldModel (k + 1)) ∞ (Φ₂ ∘ m.sphere i.castSucc) := fun i =>
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_sphere _)
      (hsmem i) hloc₂ Φ₂.toPartialEquiv.injOn
  have hbelt₂ : ∀ j : Fin l, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) ∞ (Φ₂ ∘ m.belt j.castSucc) := fun j =>
    isSmoothEmbedding_comp_of_isLocalDiffeomorphAt (m.isSmoothEmbedding_belt _)
      (hbmem j) hloc₂ Φ₂.toPartialEquiv.injOn
  have hnormal : ∀ j : Fin l, ∃ o : NormalOrientation (EuclideanSpace ℝ (Fin (s + 3)))
      (manifoldModel (k + 1)) (Φ₂ ∘ m.belt j.castSucc), ∀ y, o.sign y =
      (m.normal j.castSucc).sign y * unitSign (mapDet (k := k) Φ₂ (m.belt j.castSucc y)) :=
    fun j => exists_normalOrientation_comp
      (m.isSmoothEmbedding_belt _).isEmbedding.continuous Φ₂.open_source (hbmem j) hloc₂
      (fun y => m.belt_interior _ (mem_range_self y)) (m.normal j.castSucc)
  choose normal hnormal using hnormal
  let X := Φ₂.source
  let i₀ : C(X, c.total) := ⟨fun y => m.level.incl y.1,
    m.continuous_incl.comp continuous_subtype_val⟩
  let i₁ : C(X, c.total) := ⟨fun y => L₃.incl (Φ₂ y.1),
    L₃.isSmoothEmbedding.isEmbedding.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp Φ₂.contMDiffOn_toFun.continuousOn)⟩
  obtain ⟨H⟩ : Nonempty (ContinuousMap.Homotopy i₀ i₁) := by
    obtain ⟨j₁, hj₁, ⟨H⟩⟩ := exists_level_homotopy η (27 / 32) (hreg _ (Or.inr rfl)) i₀
      fun y => by
        have h := y.2
        change y.1 ∈ Φ₂.source at h
        rw [hΦ₂s] at h
        exact h
    have e : j₁ = i₁ := ContinuousMap.ext fun y => (hj₁ y).trans (hΦ₂ y.1 y.2).symm
    exact ⟨e ▸ H⟩
  let σ : ∀ i : Fin n, C(HandleSphere (q + 3), X) := fun i =>
    ⟨fun y => ⟨m.sphere i.castSucc y, hsmem i y⟩,
      (m.isSmoothEmbedding_sphere _).isEmbedding.continuous.subtype_mk _⟩
  let τ : ∀ j : Fin l, C(HandleSphere (s + 4), X) := fun j =>
    ⟨fun y => ⟨m.belt j.castSucc y, hbmem j y⟩,
      (m.isSmoothEmbedding_belt _).isEmbedding.continuous.subtype_mk _⟩
  have hlow₂ : ∀ j : Fin l, g₂ (m.low j.castSucc) = 1 / 8 := fun j => by
    have h : g (m.low j.castSucc) = 1 / 8 := (hga _ (hlow _).1).trans (halow _ (hcast j))
    rw [hslab _ (by rw [h]; norm_num), h]
  have hhigh₂ : ∀ i : Fin n, g₂ (m.high i.castSucc) = 7 / 8 := fun i => by
    have h : g (m.high i.castSucc) = 7 / 8 := (hga _ (hhigh _).1).trans (hahigh _ (hcast i))
    rw [hslab _ (by rw [h]; norm_num), h]
  have hrangelow : range (fun j : Fin l => m.low j.castSucc) = η₂.criticalOfIndex (q + 2) := by
    rw [hη₂idx, hηidx, ← m.range_low]
    ext r
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rintro (h | h)
      · exact hpj j h.symm
      · exact hne j.castSucc (Fin.last n) h
    · rintro ⟨⟨j, rfl⟩, h⟩
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr
        (show j ≠ Fin.last l from fun e => h (Or.inl (by rw [e])))
      exact ⟨j', rfl⟩
  have hrangehigh : range (fun i : Fin n => m.high i.castSucc) = η₂.criticalOfIndex (q + 3) := by
    rw [hη₂idx, hηidx, ← m.range_high]
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      rintro (h | h)
      · exact hne (Fin.last l) i.castSucc h.symm
      · exact hp'i i h.symm
    · rintro ⟨⟨i, rfl⟩, h⟩
      obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr
        (show i ≠ Fin.last n from fun e => h (Or.inr (by rw [e]; rfl)))
      exact ⟨i', rfl⟩
  let m' : Marking η₂ q s n l x :=
    { dim_eq := m.dim_eq
      value := 27 / 32
      value_pos := by norm_num
      value_lt_one := by norm_num
      level := L₂
      low := fun j => m.low j.castSucc
      low_injective := m.low_injective.comp (Fin.castSucc_injective l)
      range_low := hrangelow
      high := fun i => m.high i.castSucc
      high_injective := m.high_injective.comp (Fin.castSucc_injective n)
      range_high := hrangehigh
      apply_low_lt := fun j => by rw [hlow₂]; norm_num
      lt_apply_high := fun i => by rw [hhigh₂]; norm_num
      model := m.model
      sphere := fun i => Φ₂ ∘ m.sphere i.castSucc
      isSmoothEmbedding_sphere := hsph₂
      range_sphere := fun i => by
        rw [hrangesphere _ (Or.inr rfl) L₃ Φ₂ _ (hsmem i) hinv₂ hback₂]
        ext z
        change L₃.incl z ∈ ξ.leftHandSet _ ↔ L₃.incl z ∈ η₂.leftHandSet _
        rw [hH1 _ (hL₃v z), hleft]
      sphere_interior := fun i => by
        rintro _ ⟨y, rfl⟩
        exact ((hloc₂ _ (hsmem i y)).isInteriorPoint_iff (by simp)).mp
          (m.sphere_interior _ (mem_range_self y))
      belt := fun j => Φ₂ ∘ m.belt j.castSucc
      isSmoothEmbedding_belt := hbelt₂
      range_belt := fun j => by
        rw [hrangebelt _ (Or.inr rfl) L₃ Φ₂ _ (hbmem j) hinv₂ hback₂]
        ext z
        change L₃.incl z ∈ ξ.rightHandSet _ ↔ L₃.incl z ∈ η₂.rightHandSet _
        rw [hH2 j _ (hL₃v z), hright]
      belt_interior := fun j => by
        rintro _ ⟨y, rfl⟩
        exact ((hloc₂ _ (hbmem j y)).isInteriorPoint_iff (by simp)).mp
          (m.belt_interior _ (mem_range_self y))
      isTransverse := fun i j =>
        isTransverse_comp (m.isSmoothEmbedding_sphere _).isImmersion.contMDiff
          (m.isSmoothEmbedding_belt _).isImmersion.contMDiff (hsmem i) (hbmem j) hloc₂
          Φ₂.toPartialEquiv.injOn (m.isTransverse _ _)
      orient := fun i => m.orient i.castSucc
      normal := normal
      spherePoint := m.spherePoint
      beltPoint := m.beltPoint
      arc := fun i => (m.arc i.castSucc).trans (H.evalAt (σ i m.spherePoint))
      arc' := fun j => (H.evalAt (τ j m.beltPoint)).symm.trans (m.arc' j.castSucc) }
  refine ⟨g₂, η₂, m', ?_, ?_, fun i j => ?_⟩
  · ext r
    constructor
    · intro hr
      rcases hcrit₂ r hr with ⟨⟨j, rfl⟩, -⟩ | ⟨⟨i, rfl⟩, -⟩
      exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨i, rfl⟩]
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · have h : m.low j.castSucc ∈ η₂.criticalOfIndex (q + 2) := hrangelow ▸ ⟨j, rfl⟩
        exact h.1
      · have h : m.high i.castSucc ∈ η₂.criticalOfIndex (q + 3) := hrangehigh ▸ ⟨i, rfl⟩
        exact h.1
  · intro l l' r r' hr hr' hrr ⟨w, hwr, hwl⟩
    have hval : ∀ l r, r ∈ η₂.criticalOfIndex l →
        (l = q + 2 ∧ g₂ r = 1 / 8) ∨ (l = q + 3 ∧ g₂ r = 7 / 8) := by
      intro l r hr
      obtain ⟨hrc, e⟩ := hr
      rcases hcrit₂ r hrc with ⟨⟨j, rfl⟩, -⟩ | ⟨⟨i, rfl⟩, -⟩
      · have h : m.low j.castSucc ∈ η₂.criticalOfIndex (q + 2) := hrangelow ▸ ⟨j, rfl⟩
        obtain ⟨_, e'⟩ := h
        exact Or.inl ⟨e.symm.trans e', hlow₂ j⟩
      · have h : m.high i.castSucc ∈ η₂.criticalOfIndex (q + 3) := hrangehigh ▸ ⟨i, rfl⟩
        obtain ⟨_, e'⟩ := h
        exact Or.inr ⟨e.symm.trans e', hhigh₂ i⟩
    have h1 := le_apply_of_mem_rightHandSet' η₂ hwr
    have h2 := apply_le_of_mem_leftHandSet' η₂ hwl
    have hlt : g₂ r < g₂ r' := by
      refine lt_of_le_of_ne (h1.trans h2) fun e => ?_
      have ew : g₂ w = g₂ r := le_antisymm (e ▸ h2) h1
      have hwI : g₂ w ∈ Ioo (0 : ℝ) 1 := ew ▸ mem_Ioo_of_mem_criticalPoints hr.1
      by_cases hwc : w ∈ g₂.criticalPoints
      · exact hrr ((eq_of_mem_rightHandSet_of_mem_criticalPoints hr.1 hwc hwr).symm.trans
          (eq_of_mem_leftHandSet_of_mem_criticalPoints hr'.1 hwc hwl))
      have h3 := apply_le_of_mem_leftHandSet' η₂
        ((flow_mem_leftHandSet_iff (ξ := η₂) hwI hr'.1 1).mpr hwl)
      have h4 := strictMono_value_flow η₂ hwI hwc zero_lt_one
      simp only [flow_zero] at h4
      exact absurd h3 (not_le.mpr (by rw [← e, ← ew]; exact h4))
    rcases hval l r hr with ⟨rfl, a₁⟩ | ⟨rfl, a₁⟩ <;>
      rcases hval l' r' hr' with ⟨rfl, a₂⟩ | ⟨rfl, a₂⟩ <;> rw [a₁, a₂] at hlt <;>
      first
        | omega
        | (norm_num at hlt)
  · unfold Marking.entry
    refine finsum_congr fun pr => ?_
    have hiff : ((Φ₂ ∘ m.sphere i.castSucc) pr.1 = (Φ₂ ∘ m.belt j.castSucc) pr.2) =
        (m.sphere i.castSucc pr.1 = m.belt j.castSucc pr.2) :=
      propext ⟨fun h => Φ₂.toPartialEquiv.injOn (hsmem i _) (hbmem j _) h, congrArg Φ₂⟩
    refine finsum_congr_Prop hiff fun h => ?_
    have h' : (Φ₂ ∘ m.sphere i.castSucc) pr.1 = (Φ₂ ∘ m.belt j.castSucc) pr.2 :=
      congrArg Φ₂ h
    have hsign : intersectionSign m.model (m.orient i.castSucc) (normal j)
        (Φ₂ ∘ m.sphere i.castSucc) pr.1 pr.2 =
        intersectionSign m.model (m.orient i.castSucc) (m.normal j.castSucc)
          (m.sphere i.castSucc) pr.1 pr.2 :=
      intersectionSign_comp m.model _ _ _ (hnormal j) pr.1 pr.2 h (hloc₂ _ (hsmem i _))
        ((m.isSmoothEmbedding_sphere _).isImmersion.contMDiff.mdifferentiableAt (by simp))
        ((m.isSmoothEmbedding_belt _).isImmersion.contMDiff.mdifferentiableAt (by simp))
    have hcr : m'.crossing i j pr.1 pr.2 h' = m.crossing i.castSucc j.castSucc pr.1 pr.2 h := by
      have es : σ i pr.1 = τ j pr.2 := Subtype.ext h
      have key := path_transfer_crossing H
        ((PathConnectedSpace.somePath m.spherePoint pr.1).map (σ i).continuous)
        (((PathConnectedSpace.somePath pr.2 m.beltPoint).map (τ j).continuous).cast es rfl)
        (m.arc i.castSucc) (m.arc' j.castSucc)
      exact congrArg FundamentalGroup.fromPath key
    change MonoidAlgebra.single (m'.crossing i j pr.1 pr.2 h')⁻¹
        (intersectionSign m.model (m.orient i.castSucc) (normal j)
          (Φ₂ ∘ m.sphere i.castSucc) pr.1 pr.2) = _
    rw [hcr, hsign]

end Novikov.SmoothCobordism.Slide
