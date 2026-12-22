module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.CircleArc

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module Real
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {b₀ b₁ b₂ : ℝ} {L : f.Level b₁} {z : c.total}

structure CircleLoop {S' : HandleSphere (k + 1) → LevelInt L} (A : CircleArc ξ L b₀ b₂ z S') where
  F : ℝ → circleDomain ξ L b₀ b₂
  continuous : Continuous F
  lower : ∀ t : ℝ, 1 / 24 ≤ t → t ≤ 1 / 8 → (F t).1 = A.arc (A.ε * Real.sin (2 * π * t))
  upper : ∀ t : ℝ, 7 / 8 ≤ t → t ≤ 23 / 24 → (F t).1 = A.arc (A.ε * Real.sin (2 * π * t))
  null : ∀ (γ : HandleSphere 2 → c.total) (hγ : Continuous γ),
    γ (circleLoop 0) = L.incl (S' A.s₀).val →
    (∀ t : I, (t : ℝ) ≤ 1 / 8 ∨ 7 / 8 ≤ (t : ℝ) →
      γ (circleLoop t) = L.incl (A.arc (A.ε * Real.sin (2 * π * t))).val) →
    ∀ H : I × I → c.total, Continuous H →
    (∀ s t : I, 1 / 8 ≤ (t : ℝ) → (t : ℝ) ≤ 7 / 8 → s = 0 → H (s, t) = L.incl (F t).1.val) →
    (∀ t : I, 1 / 8 ≤ (t : ℝ) → (t : ℝ) ≤ 7 / 8 → H (1, t) = γ (circleLoop t)) →
    (∀ s t : I, (t : ℝ) = 1 / 8 ∨ (t : ℝ) = 7 / 8 → H (s, t) = L.incl (F t).1.val) →
    (pathOfCircle hγ).Homotopic (Path.refl _)

theorem exists_circleLoop [ConnectedSpace c.total] [PathConnectedSpace V] (hk : 4 ≤ k)
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (h0 : 0 < b₀) (h01 : b₀ < b₁) (h12 : b₁ < b₂) (h2 : b₂ < 1)
    (hb₀ : ∀ p ∈ f.criticalPoints, b₀ < f p)
    (hmid : ∀ p (hp : p ∈ f.criticalPoints), f p < b₂ → ξ.index p hp ≤ 2)
    (hreg₁ : ∀ p ∈ f.criticalPoints, f p ≠ b₁) (hreg₂ : ∀ p ∈ f.criticalPoints, f p ≠ b₂)
    {S' : HandleSphere (k + 1) → LevelInt L} (A : CircleArc ξ L b₀ b₂ z S') :
    Nonempty (CircleLoop A) := by
  classical
  have hI1 : b₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans h01, h12.trans h2⟩
  set x₀ : LevelInt L := S' A.s₀ with hx₀
  set ε : ℝ := A.ε with hεA
  have hε : 0 < ε := A.ε_pos
  set arc : ℝ → LevelInt L := A.arc with harcA
  have harc0 : arc 0 = x₀ := A.arc_zero
  have harcsm : ∀ t : ℝ, |t| < ε → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ arc t := A.smooth
  set O : Set (LevelInt L) := (circleDomain ξ L b₀ b₂ : Set (LevelInt L)) with hO
  have harcO : ∀ t : ℝ, |t| < ε → t ≠ 0 → arc t ∈ O := A.mem
  have hinclc : Continuous fun y : LevelInt L => L.incl y.val :=
    L.isSmoothEmbedding.isEmbedding.continuous.comp ManifoldInterior.continuous_val
  have hlev : ∀ y : LevelInt L, L.incl y.val ∈ levelSet f b₁ := fun y =>
    incl_mem_levelSet ξ L hI1 hreg₁ y
  have hlv : ∀ y : LevelInt L, f (L.incl y.val) = b₁ := fun y => (hlev y).1
  set sg : ℝ := Real.sin (π / 4) with hsg
  have hsg35 : 3 / 5 ≤ sg := three_fifths_le_sin_pi_div_four
  have hsg1 : sg < 1 := by
    have h : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    rw [hsg, Real.sin_pi_div_four]
    linarith
  have hsg0 : 0 < sg := by linarith
  have hεsg : ∀ u : ℝ, |u| < 1 → |ε * u| < ε := fun u hu => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε hu
  set N : Opens (LevelInt L) := circleDomain ξ L b₀ b₂ with hN
  have hpO : arc (ε * sg) ∈ O := by
    refine harcO _ (hεsg sg ?_) (mul_pos hε hsg0).ne'
    rwa [abs_of_pos hsg0]
  set arcE : ℝ → N := fun t => if h : arc t ∈ O then ⟨arc t, h⟩ else ⟨_, hpO⟩ with harcE
  have harcEv : ∀ t, arc t ∈ O → (arcE t).1 = arc t := fun t h => by
    simp only [harcE, dite_eq_left h]
  have harcEc : ∀ g : ℝ → ℝ, Continuous g → (∀ s, |g s| < ε ∧ g s ≠ 0) →
      Continuous fun s => arcE (g s) := by
    intro g hg h
    have e : (fun s => arcE (g s)) = fun s => (⟨arc (g s), harcO _ (h s).1 (h s).2⟩ : N) :=
      funext fun s => Subtype.ext (harcEv _ (harcO _ (h s).1 (h s).2))
    rw [e]
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun s => ?_) _
    exact ContinuousAt.comp (g := arc) (harcsm _ (h s).1).continuousAt hg.continuousAt
  have hsinr : ∀ t : ℝ, 1 / 24 ≤ t → t ≤ 1 / 8 → 0 < Real.sin (2 * π * t) ∧
      Real.sin (2 * π * t) < 1 := by
    intro t h1 h2'
    have hπ := Real.pi_pos
    have hp : 0 < Real.sin (2 * π * t) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
    have hle : Real.sin (2 * π * t) ≤ sg :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)
    exact ⟨hp, hle.trans_lt hsg1⟩
  have hsinr' : ∀ t : ℝ, 7 / 8 ≤ t → t ≤ 23 / 24 → Real.sin (2 * π * t) < 0 ∧
      -1 < Real.sin (2 * π * t) := by
    intro t h1 h2'
    have h := hsinr (1 - t) (by linarith) (by linarith)
    have e : Real.sin (2 * π * (1 - t)) = -Real.sin (2 * π * t) := by
      rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.sin_two_pi_sub]
    rw [e] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hgood : ∀ t : ℝ, (1 / 24 ≤ t ∧ t ≤ 1 / 8) ∨ (7 / 8 ≤ t ∧ t ≤ 23 / 24) →
      |ε * Real.sin (2 * π * t)| < ε ∧ ε * Real.sin (2 * π * t) ≠ 0 := by
    rintro t (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
    · obtain ⟨hp, hl⟩ := hsinr t h1 h2'
      exact ⟨hεsg _ (by rwa [abs_of_pos hp]), (mul_pos hε hp).ne'⟩
    · obtain ⟨hn, hg⟩ := hsinr' t h1 h2'
      exact ⟨hεsg _ (by rw [abs_of_neg hn]; linarith), (mul_neg_of_pos_of_neg hε hn).ne⟩
  have he78 : Real.sin (2 * π * (7 / 8)) = -sg := by
    rw [show 2 * π * (7 / 8) = 2 * π - π / 4 by ring, Real.sin_two_pi_sub]
  have he18 : Real.sin (2 * π * (1 / 8)) = sg := by
    rw [show 2 * π * (1 / 8) = π / 4 by ring]
  have hmO : arc (ε * -sg) ∈ O := by
    refine harcO _ (hεsg _ ?_) (mul_neg_of_pos_of_neg hε (neg_neg_of_pos hsg0)).ne
    rwa [abs_neg, abs_of_pos hsg0]
  set xp : N := arcE (ε * sg) with hxp
  set xm : N := arcE (ε * -sg) with hxm
  have hxpv : xp.1 = arc (ε * sg) := harcEv _ hpO
  have hxmv : xm.1 = arc (ε * -sg) := harcEv _ hmO
  set inc : LevelInt L → c.total := fun y => L.incl y.val with hinc
  set a₁ : I → ℝ := fun s => ε * Real.sin (2 * π * ((s : ℝ) / 8)) with ha₁
  set a₂ : I → ℝ := fun s => ε * Real.sin (2 * π * (7 / 8 + (s : ℝ) / 8)) with ha₂
  have hsmall : ∀ t : ℝ, (0 ≤ t ∧ t ≤ 1 / 8) ∨ (7 / 8 ≤ t ∧ t ≤ 1) →
      |ε * Real.sin (2 * π * t)| < ε := by
    have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 8 → |Real.sin (2 * π * t)| < 1 := by
      intro t h1 h2'
      have hπ := Real.pi_pos
      have hp : 0 ≤ Real.sin (2 * π * t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
      have hle : Real.sin (2 * π * t) ≤ sg :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by nlinarith)
      rw [abs_of_nonneg hp]
      exact hle.trans_lt hsg1
    rintro t (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
    · exact hεsg _ (key t h1 h2')
    · have h := key (1 - t) (by linarith) (by linarith)
      rw [show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.sin_two_pi_sub, abs_neg] at h
      exact hεsg _ h
  have ha₁ε : ∀ s : I, |a₁ s| < ε := fun s =>
    hsmall _ (Or.inl ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  have ha₂ε : ∀ s : I, |a₂ s| < ε := fun s =>
    hsmall _ (Or.inr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  have harcp : ∀ a : I → ℝ, Continuous a → (∀ s, |a s| < ε) →
      Continuous fun s => inc (arc (a s)) := fun a ha h =>
    hinclc.comp (continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := arc) (harcsm _ (h s)).continuousAt ha.continuousAt)
  have ha₁c : Continuous a₁ := continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul (continuous_subtype_val.div_const _)))
  have ha₂c : Continuous a₂ := continuous_const.mul (Real.continuous_sin.comp
    (continuous_const.mul (continuous_const.add (continuous_subtype_val.div_const _))))
  set A₁ : Path (inc x₀) (inc xp.1) := ⟨⟨fun s => inc (arc (a₁ s)), harcp a₁ ha₁c ha₁ε⟩, by
      change inc (arc (ε * Real.sin (2 * π * (((0 : I) : ℝ) / 8)))) = inc x₀
      rw [Set.Icc.coe_zero, zero_div, mul_zero, Real.sin_zero, mul_zero, harc0], by
      change inc (arc (ε * Real.sin (2 * π * (((1 : I) : ℝ) / 8)))) = inc xp.1
      rw [Set.Icc.coe_one, he18, hxpv]⟩ with hA₁
  set A₂ : Path (inc xm.1) (inc x₀) := ⟨⟨fun s => inc (arc (a₂ s)), harcp a₂ ha₂c ha₂ε⟩, by
      change inc (arc (ε * Real.sin (2 * π * (7 / 8 + ((0 : I) : ℝ) / 8)))) = inc xm.1
      rw [Set.Icc.coe_zero, zero_div, add_zero, he78, hxmv], by
      change inc (arc (ε * Real.sin (2 * π * (7 / 8 + ((1 : I) : ℝ) / 8)))) = inc x₀
      rw [Set.Icc.coe_one, show (7 / 8 + 1 / 8 : ℝ) = 1 by norm_num, mul_one, Real.sin_two_pi,
        mul_zero, harc0]⟩ with hA₂
  have hNO : ∀ y : N, inc y.1 ∈ levelSet f b₁ ∧ inc y.1 ∈ hitSet ξ b₀ ∧ inc y.1 ∈ hitSet ξ b₂ :=
    fun y => ⟨hlev _, y.2.1, y.2.2⟩
  obtain ⟨q, hq, hqα⟩ := exists_overlap_path hk hlr hls ξ h0 h01 h12 h2 hb₀ hreg₁ hreg₂ hmid
    (hNO xp).1 (hNO xp).2.1 (hNO xp).2.2 (hNO xm).1 (hNO xm).2.1 (hNO xm).2.2 (A₂.trans A₁).symm
  set e := levelHomeo ξ L hI1 hreg₁ with he
  have hqN : ∀ s, e.symm ⟨q s, (hq s).1⟩ ∈ N := by
    intro s
    have h : inc (e.symm ⟨q s, (hq s).1⟩) = q s := incl_levelHomeo_symm ξ L hI1 hreg₁ _
    change inc (e.symm ⟨q s, (hq s).1⟩) ∈ hitSet ξ b₀ ∧ inc (e.symm ⟨q s, (hq s).1⟩) ∈ hitSet ξ b₂
    rw [h]
    exact ⟨(hq s).2.1, (hq s).2.2⟩
  have hqe : ∀ y : N, ∀ s, q s = inc y.1 → (⟨e.symm ⟨q s, (hq s).1⟩, hqN s⟩ : N) = y := by
    intro y s h
    refine Subtype.ext (ManifoldInterior.val_injective
      (L.isSmoothEmbedding.isEmbedding.injective ?_))
    exact (incl_levelHomeo_symm ξ L hI1 hreg₁ _).trans h
  set qN : Path xp xm := ⟨⟨fun s => ⟨e.symm ⟨q s, (hq s).1⟩, hqN s⟩,
    (e.symm.continuous.comp (q.continuous.subtype_mk _)).subtype_mk _⟩,
    hqe xp 0 q.source, hqe xm 1 q.target⟩ with hqNd
  have hqNv : ∀ s, inc (qN s).1 = q s := fun s => incl_levelHomeo_symm ξ L hI1 hreg₁ _
  set F0 : ℝ → N := fun t =>
    if t ≤ 1 / 8 then arcE (ε * Real.sin (2 * π * max (1 / 24) (min t (1 / 8))))
    else if t ≤ 7 / 8 then qN.extend ((t - 1 / 8) * (4 / 3))
    else arcE (ε * Real.sin (2 * π * max (7 / 8) (min t (23 / 24)))) with hF0
  have hcl1 : ∀ t : ℝ, 1 / 24 ≤ max (1 / 24) (min t (1 / 8)) ∧
      max (1 / 24) (min t (1 / 8)) ≤ 1 / 8 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl2 : ∀ t : ℝ, 7 / 8 ≤ max (7 / 8) (min t (23 / 24)) ∧
      max (7 / 8) (min t (23 / 24)) ≤ 23 / 24 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hF0c : Continuous F0 := by
    have c1 : Continuous fun t : ℝ =>
        arcE (ε * Real.sin (2 * π * max (1 / 24) (min t (1 / 8)))) :=
      harcEc _ (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.max (continuous_id.min continuous_const)))))
        fun t => hgood _ (Or.inl (hcl1 t))
    have c2 : Continuous fun t : ℝ =>
        arcE (ε * Real.sin (2 * π * max (7 / 8) (min t (23 / 24)))) :=
      harcEc _ (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.max (continuous_id.min continuous_const)))))
        fun t => hgood _ (Or.inr (hcl2 t))
    have cq : Continuous fun t : ℝ => qN.extend ((t - 1 / 8) * (4 / 3)) :=
      qN.continuous_extend.comp ((continuous_id.sub continuous_const).mul continuous_const)
    refine Continuous.if_le c1 (Continuous.if_le cq c2 continuous_id continuous_const
      fun t ht => ?_) continuous_id continuous_const fun t ht => ?_
    · rw [show t = 7 / 8 from ht, show (7 / 8 - 1 / 8 : ℝ) * (4 / 3) = 1 by norm_num,
        qN.extend_one, show max (7 / 8 : ℝ) (min (7 / 8) (23 / 24)) = 7 / 8 by norm_num, he78]
    · rw [show t = 1 / 8 from ht, ite_eq_left (show (1 / 8 : ℝ) ≤ 7 / 8 by norm_num),
        show (1 / 8 - 1 / 8 : ℝ) * (4 / 3) = 0 by norm_num, qN.extend_zero,
        show max (1 / 24 : ℝ) (min (1 / 8) (1 / 8)) = 1 / 8 by norm_num, he18]
  have hF01 : ∀ t : ℝ, 1 / 24 ≤ t → t ≤ 1 / 8 → F0 t = arcE (ε * Real.sin (2 * π * t)) := by
    intro t h1 h2'
    simp only [hF0, ite_eq_left h2', min_eq_left h2', max_eq_right h1]
  have hF02 : ∀ t : ℝ, 7 / 8 ≤ t → t ≤ 23 / 24 → F0 t = arcE (ε * Real.sin (2 * π * t)) := by
    intro t h1 h2'
    have h3 : ¬t ≤ 1 / 8 := not_le.2 (lt_of_lt_of_le (by norm_num) h1)
    rcases h1.eq_or_lt with h | h
    · subst h
      simp only [hF0, ite_eq_right h3, ite_eq_left le_rfl]
      rw [show (7 / 8 - 1 / 8 : ℝ) * (4 / 3) = 1 by norm_num, qN.extend_one, he78]
    · simp only [hF0, ite_eq_right h3, ite_eq_right (not_le.2 h), min_eq_left h2',
        max_eq_right h1]
  have hF0m : ∀ t : ℝ, 1 / 8 ≤ t → t ≤ 7 / 8 → F0 t = qN.extend ((t - 1 / 8) * (4 / 3)) := by
    intro t h1 h2'
    rcases h1.eq_or_lt with h | h
    · subst h
      rw [hF01 _ (by norm_num) le_rfl, he18,
        show (1 / 8 - 1 / 8 : ℝ) * (4 / 3) = 0 by norm_num, qN.extend_zero]
    · simp only [hF0, ite_eq_right (not_le.2 h), ite_eq_left h2']
  refine ⟨{ F := F0, continuous := hF0c,
            lower := fun t h1 h2' => by
              rw [hF01 t h1 h2']
              exact harcEv _ (harcO _ (hgood t (Or.inl ⟨h1, h2'⟩)).1
                (hgood t (Or.inl ⟨h1, h2'⟩)).2),
            upper := fun t h1 h2' => by
              rw [hF02 t h1 h2']
              exact harcEv _ (harcO _ (hgood t (Or.inr ⟨h1, h2'⟩)).1
                (hgood t (Or.inr ⟨h1, h2'⟩)).2),
            null := fun γ hγ hγ0 harcl H hH hH0 hH1 hHend => ?_ }⟩
  have h18v : inc (F0 (1 / 8)).1 = inc xp.1 := by
    rw [hF01 _ (by norm_num) le_rfl, he18]
  have h78v : inc (F0 (7 / 8)).1 = inc xm.1 := by
    rw [hF02 _ le_rfl (by norm_num), he78]
  refine homotopic_refl_of_circle A₁ q A₂ hqα hγ hγ0 ?_ ?_ hH ?_ hH1 ?_ ?_
  · intro t ht
    have h8 : 8 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
    rw [harcl t (Or.inl ht), Path.extend_apply _ h8]
    change _ = inc (arc (ε * Real.sin (2 * π * (8 * (t : ℝ) / 8))))
    rw [show 8 * (t : ℝ) / 8 = t by ring]
  · intro t ht
    have h8 : 8 * (t : ℝ) - 7 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
    rw [harcl t (Or.inr ht), Path.extend_apply _ h8]
    change _ = inc (arc (ε * Real.sin (2 * π * (7 / 8 + (8 * (t : ℝ) - 7) / 8))))
    rw [show 7 / 8 + (8 * (t : ℝ) - 7) / 8 = t by ring]
  · intro s t t0 t1 hs
    have h4 : ((t : ℝ) - 1 / 8) * (4 / 3) ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith, by nlinarith⟩
    rw [hH0 s t t0 t1 hs]
    change inc (F0 t).1 = _
    rw [hF0m _ t0 t1, Path.extend_apply qN h4, Path.extend_apply q h4]
    exact hqNv _
  · intro s t ht
    rw [hHend s t (Or.inl ht), ht]
    exact h18v
  · intro s t ht
    rw [hHend s t (Or.inr ht), ht]
    exact h78v

end Novikov.SmoothCobordism.Slide
