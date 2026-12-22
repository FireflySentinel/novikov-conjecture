module

public import Novikov.HomotopySphere.ArcTubeBasic

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney
open Novikov.WallSurgery
open Novikov.EndCollar (isLocalDiffeomorphAt_of_injective_fderiv)

variable {n : ℕ}


theorem exists_collarSeparation {M₀ M₁ W : Type u} [TopologicalSpace M₀] [CompactSpace M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [TopologicalSpace W] [T2Space W]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (hc₀ : Continuous κ₀) (hc₁ : Continuous κ₁)
    (hdisj : ∀ x y, κ₀ (x, halfLine 0 le_rfl) ≠ κ₁ (y, halfLine 0 le_rfl)) :
    ∃ H : ℝ, 0 < H ∧ ∀ (p : M₀ × EuclideanHalfSpace 1) (q : M₁ × EuclideanHalfSpace 1),
      p.2.1 0 ≤ H → q.2.1 0 ≤ H → κ₀ p ≠ κ₁ q := by
  have htc : Continuous fun t : EuclideanHalfSpace 1 => t.1 0 :=
    Collaring.contMDiff_time.continuous
  have hzero : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = halfLine 0 le_rfl := fun t ht => by
    refine Subtype.ext ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ht
  set S : Set ((M₀ × EuclideanHalfSpace 1) × (M₁ × EuclideanHalfSpace 1)) :=
    (Prod.fst ⁻¹' {q | q.2.1 0 ≤ 1} ∩ Prod.snd ⁻¹' {q | q.2.1 0 ≤ 1}) ∩
      {z | κ₀ z.1 = κ₁ z.2} with hS
  have hcpt : ∀ (M : Type u) [TopologicalSpace M] [CompactSpace M],
      IsCompact {q : M × EuclideanHalfSpace 1 | q.2.1 0 ≤ 1} := by
    intro M _ _
    have h := isCompact_collarBelow (κ := (id : M × EuclideanHalfSpace 1 → _)) continuous_id 1
    rwa [image_id] at h
  have hSc : IsCompact S :=
    ((hcpt M₀).prod (hcpt M₁)).inter_right
      (isClosed_eq (hc₀.comp continuous_fst) (hc₁.comp continuous_snd))
  rcases S.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun p q hp hq e => ?_⟩
    have : (p, q) ∈ S := ⟨⟨hp, hq⟩, e⟩
    rwa [h] at this
  obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn h
    (show ContinuousOn (fun z : (M₀ × EuclideanHalfSpace 1) × (M₁ × EuclideanHalfSpace 1) =>
        max (z.1.2.1 0) (z.2.2.1 0)) S from
      ((htc.comp (continuous_snd.comp continuous_fst)).max
        (htc.comp (continuous_snd.comp continuous_snd))).continuousOn)
  have hpos : 0 < max (z.1.2.1 0) (z.2.2.1 0) := by
    refine lt_of_le_of_ne (le_max_of_le_left z.1.2.2) fun e => ?_
    have a₁ : z.1.2.1 0 = 0 := le_antisymm ((le_max_left _ _).trans_eq e.symm) z.1.2.2
    have a₂ : z.2.2.1 0 = 0 := le_antisymm ((le_max_right _ _).trans_eq e.symm) z.2.2.2
    exact hdisj z.1.1 z.2.1 ((congrArg (fun t => κ₀ (z.1.1, t)) (hzero _ a₁).symm).trans
      (hz.2.trans (congrArg (fun t => κ₁ (z.2.1, t)) (hzero _ a₂))))
  refine ⟨min (max (z.1.2.1 0) (z.2.2.1 0) / 2) 1, lt_min (half_pos hpos) one_pos,
    fun p q hp hq e => ?_⟩
  have hm : (p, q) ∈ S :=
    ⟨⟨le_trans hp (min_le_right _ _), le_trans hq (min_le_right _ _)⟩, e⟩
  have h₁' := isMinOn_iff.1 hmin _ hm
  have h₂' : max (p.2.1 0) (q.2.1 0) ≤ max (z.1.2.1 0) (z.2.2.1 0) / 2 :=
    max_le (le_trans hp (min_le_left _ _)) (le_trans hq (min_le_left _ _))
  exact absurd (le_trans h₁' h₂') (not_le.2 (half_lt_self hpos))

theorem connectedSpace_collarInterior
    (W : CompactManifold.{u} (manifoldModel (n + 1))) {M₀ M₁ : Type u} [TopologicalSpace M₀]
    [CompactSpace M₀] [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [IsManifold (closedModel n) ∞ M₁]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (h₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₀)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    (g₀ : W → M₀ × EuclideanHalfSpace 1) (g₁ : W → M₁ × EuclideanHalfSpace 1)
    (hg₀ : ∀ q, g₀ (κ₀ q) = q) (hg₁ : ∀ q, g₁ (κ₁ q) = q)
    (hg₀s : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g₀ (κ₀ q))
    (hg₁s : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g₁ (κ₁ q))
    {H : ℝ} (hH : 0 < H)
    (hsep : ∀ (p : M₀ × EuclideanHalfSpace 1) (q : M₁ × EuclideanHalfSpace 1), p.2.1 0 ≤ H →
      q.2.1 0 ≤ H → κ₀ p ≠ κ₁ q)
    [ConnectedSpace W] [Nonempty M₀]
    (hbd : ∀ w ∈ (manifoldModel (n + 1)).boundary W,
      (∃ x, κ₀ (x, halfLine 0 le_rfl) = w) ∨ ∃ y, κ₁ (y, halfLine 0 le_rfl) = w) :
    ConnectedSpace (ManifoldInterior (manifoldModel (n + 1)) W) := by
  let V := ManifoldInterior (manifoldModel (n + 1)) W
  have hc₀ := h₀.isOpenEmbedding.continuous
  have hc₁ := h₁.isOpenEmbedding.continuous
  have htc : Continuous fun t : EuclideanHalfSpace 1 => t.1 0 :=
    Collaring.contMDiff_time.continuous
  have hint₀ := mem_interior_collar h₀
  have hint₁ := mem_interior_collar h₁
  change ConnectedSpace V
  set C₀ : Set W := κ₀ '' {q | q.2.1 0 ≤ H / 2} with hC₀
  set C₁ : Set W := κ₁ '' {q | q.2.1 0 ≤ H / 2} with hC₁
  set D : Set W := (κ₀ '' {q | q.2.1 0 < H / 2} ∪ κ₁ '' {q | q.2.1 0 < H / 2})ᶜ with hD
  have hC₀c : IsClosed C₀ := (isCompact_collarBelow hc₀ _).isClosed
  have hC₁c : IsClosed C₁ := (isCompact_collarBelow hc₁ _).isClosed
  have hDc : IsClosed D := by
    have o : IsOpen {q : M₀ × EuclideanHalfSpace 1 | q.2.1 0 < H / 2} :=
      isOpen_lt (htc.comp continuous_snd) continuous_const
    have o' : IsOpen {q : M₁ × EuclideanHalfSpace 1 | q.2.1 0 < H / 2} :=
      isOpen_lt (htc.comp continuous_snd) continuous_const
    exact ((h₀.isOpenEmbedding.isOpenMap _ o).union
      (h₁.isOpenEmbedding.isOpenMap _ o')).isClosed_compl
  have hH2 : (0 : ℝ) ≤ H / 2 := by positivity
  set top : EuclideanHalfSpace 1 := halfLine (H / 2) hH2 with htop
  have htopv : top.1 0 = H / 2 := rfl
  have h01 : ∀ w ∈ C₀, w ∉ C₁ := by
    rintro w ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact hsep p q (le_trans hp (by linarith)) (le_trans hq (by linarith)) e.symm
  classical
  set r : W → W := fun w =>
    if w ∈ C₀ then κ₀ ((g₀ w).1, top) else if w ∈ C₁ then κ₁ ((g₁ w).1, top) else w with hr
  have hr₀ : ∀ w ∈ C₀, r w = κ₀ ((g₀ w).1, top) := fun w hw => ite_eq_left hw
  have hr₁ : ∀ w ∈ C₁, r w = κ₁ ((g₁ w).1, top) := fun w hw =>
    (ite_eq_right fun h => h01 w h hw).trans (ite_eq_left hw)
  have htopeq : ∀ t : EuclideanHalfSpace 1, t.1 0 = H / 2 → t = top := fun t ht => by
    refine Subtype.ext ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ht
  have hrD : ∀ w ∈ D, r w = w := by
    intro w hw
    by_cases a : w ∈ C₀
    · obtain ⟨p, hp, rfl⟩ := a
      have e : p.2.1 0 = H / 2 :=
        le_antisymm hp (le_of_not_gt fun h => hw (Or.inl ⟨p, h, rfl⟩))
      rw [hr₀ _ ⟨p, hp, rfl⟩, hg₀, ← htopeq _ e]
    by_cases b : w ∈ C₁
    · obtain ⟨p, hp, rfl⟩ := b
      have e : p.2.1 0 = H / 2 :=
        le_antisymm hp (le_of_not_gt fun h => hw (Or.inr ⟨p, h, rfl⟩))
      rw [hr₁ _ ⟨p, hp, rfl⟩, hg₁, ← htopeq _ e]
    exact (ite_eq_right a).trans (ite_eq_right b)
  have hcont : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
      [IsManifold (closedModel n) ∞ M] (κ : M × EuclideanHalfSpace 1 → W)
      (g : W → M × EuclideanHalfSpace 1), Continuous κ → (∀ q, g (κ q) = q) →
      (∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g (κ q)) →
      ContinuousOn (fun w => κ ((g w).1, top)) (κ '' {q | q.2.1 0 ≤ H / 2}) := by
    intro M _ _ _ κ g hκ _ hgs
    rintro _ ⟨p, -, rfl⟩
    exact (hκ.continuousAt.comp
      ((hgs p).continuousAt.fst.prodMk continuousAt_const)).continuousWithinAt
  have hrc : Continuous r := by
    have u₀ : ContinuousOn r C₀ := (hcont M₀ κ₀ g₀ hc₀ hg₀ hg₀s).congr hr₀
    have u₁ : ContinuousOn r C₁ := (hcont M₁ κ₁ g₁ hc₁ hg₁ hg₁s).congr hr₁
    have u₂ : ContinuousOn r D := continuousOn_id.congr hrD
    have e : C₀ ∪ C₁ ∪ D = univ := by
      refine eq_univ_of_forall fun w => ?_
      by_cases a : w ∈ D
      · exact Or.inr a
      rcases not_not.1 a with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Or.inl (Or.inl ⟨p, show p.2.1 0 ≤ H / 2 from le_of_lt hp, rfl⟩)
      · exact Or.inl (Or.inr ⟨p, show p.2.1 0 ≤ H / 2 from le_of_lt hp, rfl⟩)
    rw [← continuousOn_univ, ← e]
    exact (u₀.union_of_isClosed u₁ hC₀c hC₁c).union_of_isClosed u₂ (hC₀c.union hC₁c) hDc
  have htop0 : (0 : ℝ) < top.1 0 := by
    rw [htopv]
    positivity
  have hri : ∀ w, r w ∈ (manifoldModel (n + 1)).interior W := by
    intro w
    by_cases a : w ∈ C₀
    · rw [hr₀ w a]
      exact (hint₀ _).2 htop0
    by_cases b : w ∈ C₁
    · rw [hr₁ w b]
      exact (hint₁ _).2 htop0
    have e : r w = w := (ite_eq_right a).trans (ite_eq_right b)
    rw [e]
    by_contra hw
    have hw' : w ∈ (manifoldModel (n + 1)).boundary W := by
      rw [← ModelWithCorners.compl_interior]
      exact hw
    rcases hbd w hw' with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact a ⟨_, hH2, rfl⟩
    · exact b ⟨_, hH2, rfl⟩
  set r' : W → V := fun w => ManifoldInterior.mk (r w) (hri w) with hr'
  have hr'c : Continuous r' := hrc.subtype_mk _
  have hR : IsPreconnected (range r') := isPreconnected_range hr'c
  have hvert : ∀ v : V, ∃ P : Set V, IsPreconnected P ∧ v ∈ P ∧ r' v.val ∈ P := by
    intro v
    have side : ∀ (M : Type u) [TopologicalSpace M] (κ : M × EuclideanHalfSpace 1 → W),
        Continuous κ → (∀ q, κ q ∈ (manifoldModel (n + 1)).interior W ↔ 0 < q.2.1 0) →
        ∀ q : M × EuclideanHalfSpace 1, κ q = v.val → r v.val = κ (q.1, top) →
        ∃ P : Set V, IsPreconnected P ∧ v ∈ P ∧ r' v.val ∈ P := by
      intro M _ κ hκ hκi q hq hrq
      have hq0 : 0 < q.2.1 0 := (hκi q).1 (hq ▸ v.val_mem)
      have hpos : ∀ c : I, 0 < (1 - (c : ℝ)) * q.2.1 0 + c * (H / 2) := fun c => by
        rcases c.2.2.lt_or_eq with h | h
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hq0)
            (mul_nonneg c.2.1 hH2)
        · rw [h, sub_self, zero_mul, zero_add, one_mul]
          positivity
      set γ : I → V := fun c => ManifoldInterior.mk
        (κ (q.1, Collaring.atTime ((1 - (c : ℝ)) * q.2.1 0 + c * (H / 2))))
        ((hκi _).2 (by
          change 0 < Collaring.time (Collaring.atTime _)
          rw [Collaring.time_atTime_of_nonneg (hpos c).le]
          exact hpos c)) with hγ
      have hγc : Continuous γ :=
        (hκ.comp (continuous_const.prodMk (Collaring.continuous_atTime.comp
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const))))).subtype_mk _
      have : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
      refine ⟨range γ, isPreconnected_range hγc, ⟨0, ?_⟩, ⟨1, ?_⟩⟩
      · refine ManifoldInterior.val_injective ?_
        change κ (q.1, Collaring.atTime ((1 - ((0 : I) : ℝ)) * q.2.1 0 + ((0 : I) : ℝ) *
          (H / 2))) = v.val
        rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero,
          show q.2.1 0 = Collaring.time q.2 from rfl, Collaring.atTime_time]
        exact hq
      · refine ManifoldInterior.val_injective ?_
        change κ (q.1, Collaring.atTime ((1 - ((1 : I) : ℝ)) * q.2.1 0 + ((1 : I) : ℝ) *
          (H / 2))) = r v.val
        rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, hrq]
        refine congrArg κ (Prod.ext rfl (htopeq _ ?_))
        exact Collaring.time_atTime_of_nonneg hH2
    by_cases a : v.val ∈ C₀
    · obtain ⟨q, hq, e⟩ := a
      refine side M₀ κ₀ hc₀ hint₀ q e ?_
      rw [hr₀ _ ⟨q, hq, e⟩, ← e, hg₀]
    by_cases b : v.val ∈ C₁
    · obtain ⟨q, hq, e⟩ := b
      refine side M₁ κ₁ hc₁ hint₁ q e ?_
      rw [hr₁ _ ⟨q, hq, e⟩, ← e, hg₁]
    have e : r' v.val = v :=
      ManifoldInterior.val_injective ((ite_eq_right a).trans (ite_eq_right b))
    exact ⟨{v}, isPreconnected_singleton, rfl, e⟩
  have hne : Nonempty V :=
    ⟨r' (κ₀ (Classical.arbitrary M₀, top))⟩
  obtain ⟨v₀⟩ := hne
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := ⟨v₀⟩ }
  refine isPreconnected_of_forall (r' v₀.val) fun v _ => ?_
  obtain ⟨P, hP, hvP, hrP⟩ := hvert v
  refine ⟨range r' ∪ P, subset_univ _, Or.inl (mem_range_self _), Or.inr hvP, ?_⟩
  exact hR.union (r' v.val) (mem_range_self _) hrP hP

theorem exists_leveledArc (hn : 1 ≤ n)
    (W : CompactManifold.{u} (manifoldModel (n + 1))) {M₀ M₁ : Type u} [TopologicalSpace M₀]
    [CompactSpace M₀] [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [CompactSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [IsManifold (closedModel n) ∞ M₁]
    (κ₀ : M₀ × EuclideanHalfSpace 1 → W) (κ₁ : M₁ × EuclideanHalfSpace 1 → W)
    (h₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₀)
    (h₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ₁)
    (g₀ : W → M₀ × EuclideanHalfSpace 1) (g₁ : W → M₁ × EuclideanHalfSpace 1)
    (hg₀ : ∀ q, g₀ (κ₀ q) = q) (hg₁ : ∀ q, g₁ (κ₁ q) = q)
    (hg₀s : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g₀ (κ₀ q))
    (hg₁s : ∀ q, ContMDiffAt (manifoldModel (n + 1)) ((closedModel n).prod (𝓡∂ 1)) ∞ g₁ (κ₁ q))
    {H : ℝ} (hH : 0 < H)
    (hsep : ∀ (p : M₀ × EuclideanHalfSpace 1) (q : M₁ × EuclideanHalfSpace 1), p.2.1 0 ≤ H →
      q.2.1 0 ≤ H → κ₀ p ≠ κ₁ q)
    [Nonempty M₀] [Nonempty M₁] [ConnectedSpace (ManifoldInterior (manifoldModel (n + 1)) W)] :
    ∃ (γ : ℝ → ManifoldInterior (manifoldModel (n + 1)) W) (a b : ℝ)
      (q₀ : M₀ × EuclideanHalfSpace 1) (q₁ : M₁ × EuclideanHalfSpace 1),
      IsEmbeddedArc (Fin (n + 1) → ℝ) γ ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 0 < q₀.2.1 0 ∧
      q₀.2.1 0 < H ∧ 0 < q₁.2.1 0 ∧ q₁.2.1 0 < H ∧ (γ a).val = κ₀ q₀ ∧ (γ b).val = κ₁ q₁ ∧
      (∃ c, 0 < c ∧ HasDerivAt (fun t => (g₀ (γ t).val).2.1 0) c a) ∧
      (∃ c, 0 < c ∧ HasDerivAt (fun t => (g₁ (γ (-t)).val).2.1 0) c (-b)) ∧
      (∀ t ∈ Ioc a 1, ∀ q : M₀ × EuclideanHalfSpace 1, q.2.1 0 ≤ q₀.2.1 0 →
        (γ t).val ≠ κ₀ q) ∧
      ∀ t ∈ Ico a b, ∀ q : M₁ × EuclideanHalfSpace 1, q.2.1 0 ≤ q₁.2.1 0 →
        (γ t).val ≠ κ₁ q := by
  have hint₀ := mem_interior_collar h₀
  have hint₁ := mem_interior_collar h₁
  let V := ManifoldInterior (manifoldModel (n + 1)) W
  have : ConnectedSpace V :=
    inferInstanceAs (ConnectedSpace (ManifoldInterior (manifoldModel (n + 1)) W))
  set x₀ := Classical.arbitrary M₀ with hx₀
  set x₁ := Classical.arbitrary M₁ with hx₁
  have hH4 : (0 : ℝ) ≤ H / 4 := by positivity
  set low : EuclideanHalfSpace 1 := halfLine (H / 4) hH4 with hlow
  have hlowv : low.1 0 = H / 4 := rfl
  have hlow0 : (0 : ℝ) < low.1 0 := by
    rw [hlowv]
    positivity
  set p : V := ManifoldInterior.mk (κ₀ (x₀, low)) ((hint₀ _).2 hlow0) with hp
  set q : V := ManifoldInterior.mk (κ₁ (x₁, low)) ((hint₁ _).2 hlow0) with hq
  have hpq : p ≠ q := fun e =>
    hsep (x₀, low) (x₁, low) (by rw [hlowv]; linarith) (by rw [hlowv]; linarith)
      (congrArg ManifoldInterior.val e)
  have h2 : 2 ≤ Module.finrank ℝ (Fin (n + 1) → ℝ) := by
    rw [Module.finrank_fin_fun]
    omega
  obtain ⟨γ, hγ, hγ0, hγ1, -⟩ := exists_embedded_arc (EM := Fin (n + 1) → ℝ) (M := V) h2
    (S := ∅) finite_empty (notMem_empty p) (notMem_empty q) hpq
  set Γ : ℝ → W := fun t => (γ t).val with hΓ
  have hΓs : ContMDiff 𝓘(ℝ, ℝ) (manifoldModel (n + 1)) ∞ Γ :=
    ManifoldInterior.contMDiff_val.comp hγ.contMDiff
  have hΓ0 : Γ 0 = κ₀ (x₀, low) := by
    change (γ 0).val = _
    rw [hγ0]
    rfl
  have hΓ1 : Γ 1 = κ₁ (x₁, low) := by
    change (γ 1).val = _
    rw [hγ1]
    rfl
  obtain ⟨ε₀, a, q₀, hε₀, hε₀H, ha0, ha1, hΓa, hq₀, hd₀, hafter₀⟩ :=
    exists_lastLevel h₀.isOpenEmbedding g₀ hg₀ hg₀s Γ hΓs (s := 0) (e := 1) hH one_pos
      ⟨_, hΓ0, hlowv⟩ (fun z hz e => hsep z (x₁, low) hz (by rw [hlowv]; linarith)
        (e.symm.trans hΓ1))
  set Γr : ℝ → W := fun t => Γ (-t) with hΓr
  have hΓrs : ContMDiff 𝓘(ℝ, ℝ) (manifoldModel (n + 1)) ∞ Γr :=
    hΓs.comp contDiff_neg.contMDiff
  obtain ⟨ε₁, a', q₁, hε₁, hε₁H, ha'0, ha'1, hΓa', hq₁, hd₁, hafter₁⟩ :=
    exists_lastLevel h₁.isOpenEmbedding g₁ hg₁ hg₁s Γr hΓrs (s := -1) (e := -a) hH
      (neg_lt_neg ha1) ⟨(x₁, low), by rw [hΓr]; exact (congrArg Γ (neg_neg 1)).trans hΓ1, hlowv⟩
      (fun z hz e => by
        have e' : κ₀ q₀ = κ₁ z := by
          rw [← hΓa, ← e]
          exact congrArg Γ (neg_neg a).symm
        exact hsep q₀ z (by rw [hq₀]; exact hε₀H.le) hz e')
  set b : ℝ := -a' with hb
  have hab : a < b := by
    rw [hb]
    linarith
  have hb1 : b < 1 := by
    rw [hb]
    linarith
  have hΓb : Γ b = κ₁ q₁ := hΓa'
  have hbefore₁ : ∀ t ∈ Ico a b, ∀ z : M₁ × EuclideanHalfSpace 1, z.2.1 0 ≤ ε₁ → Γ t ≠ κ₁ z := by
    intro t ht z hz e
    refine hafter₁ (-t) ⟨?_, neg_le_neg ht.1⟩ z hz ?_
    · have := ht.2
      rw [hb] at this
      linarith
    · exact (congrArg Γ (neg_neg t)).trans e
  have e : -b = a' := by rw [hb, neg_neg]
  refine ⟨γ, a, b, q₀, q₁, hγ, ha0, hab, hb1, hq₀ ▸ hε₀, hq₀ ▸ hε₀H, hq₁ ▸ hε₁, hq₁ ▸ hε₁H,
    hΓa, hΓb, hd₀, e ▸ hd₁, hq₀ ▸ hafter₀, hq₁ ▸ hbefore₁⟩

theorem exists_arcChart {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
    [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V] [Nonempty V]
    (γ : ℝ → V) (hγ : IsEmbeddedArc (Fin (n + 1) → ℝ) γ) {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb1 : b < 1) :
    ∃ (O : Set ((Fin n → ℝ) × ℝ)) (N : (Fin n → ℝ) × ℝ → V), IsOpen O ∧
      (∀ t ∈ Icc a b, ((0 : Fin n → ℝ), t) ∈ O) ∧
      (∀ t, ((0 : Fin n → ℝ), t) ∈ O → N (0, t) = γ t) ∧
      ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ N z := by
  set μ : ℝ := min a (1 - b) / 4 with hμ
  have hμ0 : 0 < μ := by
    have : 0 < min a (1 - b) := lt_min ha0 (by linarith)
    positivity
  have hμa : 4 * μ ≤ a := by
    rw [hμ]
    linarith [min_le_left a (1 - b)]
  have hμb : 4 * μ ≤ 1 - b := by
    rw [hμ]
    linarith [min_le_right a (1 - b)]
  set mid : ℝ := (a + b) / 2 with hmid
  set half : ℝ := (b - a) / 2 with hhalf
  have hhalf0 : 0 < half := by
    rw [hhalf]
    linarith
  obtain ⟨Wt, ν, gt, hWt, hKWt, hνs, hgts, hgtν, hν0⟩ : ∃ (Wt : Set ((Fin 1 → ℝ) ×
      EuclideanSpace ℝ (Fin n))) (ν : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n) → V)
      (gt : V → (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n)), IsOpen Wt ∧
      (∀ z : Fin 1 → ℝ, ‖z‖ ≤ half → (z, (0 : EuclideanSpace ℝ (Fin n))) ∈ Wt) ∧
      ContMDiffOn 𝓘(ℝ, (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ ν Wt ∧
      (IsOpen (ν '' Wt) ∧ ContMDiffOn 𝓘(ℝ, Fin (n + 1) → ℝ)
        𝓘(ℝ, (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n)) ∞ gt (ν '' Wt)) ∧
      (∀ z ∈ Wt, gt (ν z) = z) ∧
      ∀ z w, (z, w) ∈ Wt → ν (z, 0) = γ (mid + z 0) := by
    obtain ⟨A⟩ := nonempty_ambient (Fin (n + 1) → ℝ) V
    have hB : A.IsForm fun _ => A.innerForm := by
      have e : ∀ a b : EuclideanSpace ℝ (Fin A.N), A.innerForm a b = Inner.inner ℝ a b :=
        fun _ _ => rfl
      refine ⟨contMDiff_const, fun _ a _ b _ => ?_, fun _ a _ ha => ?_⟩
      · rw [e, e]
        exact real_inner_comm _ _
      · rw [e]
        exact real_inner_self_pos.2 ha
    set κt : (Fin 1 → ℝ) → V := fun z => γ (mid + z 0) with hκt
    have haff : ContDiff ℝ ∞ fun z : Fin 1 → ℝ => mid + z 0 :=
      contDiff_const.add (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) (0 : Fin 1))
    have hκs : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ κt :=
      hγ.contMDiff.comp haff.contMDiff
    have hnorm : ∀ z : Fin 1 → ℝ, ‖z‖ = |z 0| := fun z => by
      have e : z = fun _ => z 0 := funext fun i => congrArg z (Subsingleton.elim i 0)
      conv_lhs => rw [e]
      rw [pi_norm_const, Real.norm_eq_abs]
    have hmem : ∀ z : Fin 1 → ℝ, ‖z‖ < half + 2 * μ → mid + z 0 ∈ Icc (0 : ℝ) 1 := by
      intro z hz
      rw [hnorm, abs_lt] at hz
      rw [hmid, hhalf] at *
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    set U : Set (Fin 1 → ℝ) := ball 0 (half + 2 * μ) with hU
    have himm : ∀ z ∈ U, Injective (A.tangentMap κt z) := by
      intro z hz
      have hz' := hmem z (mem_ball_zero_iff.1 hz)
      have h1 := mfderiv_comp z (g := A.e) (f := κt)
        (A.contMDiff.mdifferentiableAt (by simp)) (hκs.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h1
      have h2 := mfderiv_comp z (g := γ) (f := fun z : Fin 1 → ℝ => mid + z 0)
        (hγ.contMDiff.mdifferentiableAt (by simp)) (haff.contMDiff.mdifferentiableAt (by simp))
      have h3 : (show (Fin 1 → ℝ) →L[ℝ] ℝ from
          mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, ℝ) (fun z : Fin 1 → ℝ => mid + z 0) z) =
          ContinuousLinearMap.proj (0 : Fin 1) := by
        rw [mfderiv_eq_fderiv]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
          0).hasFDerivAt.const_add mid).fderiv
      set Lc : ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) γ (mid + z 0) with hLc
      have hLc0 : Lc ≠ 0 := hγ.mfderiv_ne _ hz'
      have hLci : Injective Lc := by
        refine (injective_iff_map_eq_zero Lc).2 fun c hc => ?_
        by_contra hc0
        refine hLc0 (ContinuousLinearMap.ext_ring ?_)
        have e : c = c • (1 : ℝ) := by simp
        rw [e, map_smul] at hc
        exact (smul_eq_zero.1 hc).resolve_left hc0
      have hκi : Injective (mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) κt z) := by
        intro v w hvw
        have k₁ := DFunLike.congr_fun h2 v
        have k₂ := DFunLike.congr_fun h2 w
        have k₃ := hLci (k₁.symm.trans (hvw.trans k₂))
        have k₄ : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) v =
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) w :=
          (DFunLike.congr_fun h3 v).symm.trans (k₃.trans (DFunLike.congr_fun h3 w))
        refine funext fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact k₄
      intro v w hvw
      have k₁ := DFunLike.congr_fun h1 v
      have k₂ := DFunLike.congr_fun h1 w
      exact hκi (A.injective_mfderiv (κt z) (k₁.symm.trans (hvw.trans k₂)))
    set R : ℝ := half + μ with hR
    have hR0 : 0 < R := by positivity
    set δ : ℝ := μ / (4 * R) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨cl, hcl, hcl1, hcl2⟩ := exists_smooth_clamp hδ0
    set c : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun z i => R * cl (z i / R) with hc
    have hcs : ContDiff ℝ ∞ c := contDiff_pi.2 fun i =>
      contDiff_const.mul (hcl.comp ((contDiff_apply ℝ (fun _ : Fin 1 => ℝ) i).div_const R))
    have hcU : ∀ z, c z ∈ U := by
      intro z
      rw [hU, mem_ball_zero_iff, hnorm]
      change |R * cl (z 0 / R)| < half + 2 * μ
      have k := hcl2 (z 0 / R)
      have k' : |cl (z 0 / R)| ≤ 1 + 2 * δ := abs_le.2 ⟨by linarith [k.1], k.2⟩
      rw [abs_mul, abs_of_pos hR0]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left k' hR0.le) ?_
      have e : R * (1 + 2 * δ) = half + μ + μ / 2 := by
        rw [hδ]
        field_simp
        rw [hR]
        ring
      rw [e]
      linarith
    set O : Set (Fin 1 → ℝ) := ball 0 R with hO
    have hcO : ∀ z ∈ O, c z = z := by
      intro z hz
      rw [hO, mem_ball_zero_iff, hnorm, abs_lt] at hz
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change R * cl (z 0 / R) = z 0
      have k : z 0 / R ∈ Icc (-1 - δ) (1 + δ) := by
        have k₁ : z 0 / R ≤ 1 := (div_le_one hR0).2 hz.2.le
        have k₂ : -1 ≤ z 0 / R := by
          rw [le_div_iff₀ hR0]
          linarith [hz.1]
        exact ⟨by linarith, by linarith⟩
      rw [hcl1 _ k, mul_div_cancel₀ _ hR0.ne']
    have hstar : StarConvex ℝ 0 O := (convex_ball _ _).starConvex (mem_ball_self hR0)
    have hs : Module.finrank ℝ (Fin (n + 1) → ℝ) = Module.finrank ℝ (Fin 1 → ℝ) + n := by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, add_comm]
    have hOU : O ⊆ U := ball_subset_ball (by linarith)
    obtain ⟨nf, hnf, hnfO⟩ := A.exists_normalFrame hB isOpen_ball hκs.contMDiffOn himm hcs hcU
      isOpen_ball hstar hcO hs
    have hKO : closedBall (0 : Fin 1 → ℝ) half ⊆ O := closedBall_subset_ball (by linarith)
    have hinj : InjOn κt (closedBall 0 half) := by
      intro z hz z' hz' e
      have m₁ := hmem z (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz) (by linarith))
      have m₂ := hmem z' (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz') (by linarith))
      have e' := add_left_cancel (hγ.injOn m₁ m₂ e)
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact e'
    obtain ⟨Wt, gt, ν, hW, hKW, -, -, -, hν0⟩ := A.exists_tube hB isOpen_ball hκs.contMDiffOn
      himm hs hnf isOpen_ball hOU (fun z hz => ⟨(hnfO z hz).1, (hnfO z hz).2.1,
        (hnfO z hz).2.2.1⟩) (isCompact_closedBall _ _) hKO hinj
    exact ⟨Wt, ν, gt, hW.isOpen, fun z hz => hKW ⟨mem_closedBall_zero_iff.2 hz, rfl⟩,
      hW.contMDiffOn, ⟨hW.isOpen_image, hW.contMDiffOn_inv⟩, hW.left_inv, hν0⟩
  set L : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm with hL
  set Nν : (Fin n → ℝ) × ℝ → (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n) :=
    fun z => (fun _ => z.2 - mid, L z.1) with hNν
  set N : (Fin n → ℝ) × ℝ → V := fun z => ν (Nν z) with hN
  set Ô : Set ((Fin n → ℝ) × ℝ) := Nν ⁻¹' Wt with hÔ
  have hNνc : Continuous Nν :=
    (continuous_pi fun _ => continuous_snd.sub continuous_const).prodMk
      (L.continuous.comp continuous_fst)
  have hÔo : IsOpen Ô := hWt.preimage hNνc
  have hsegment : ∀ t ∈ Icc a b, ((0 : Fin n → ℝ), t) ∈ Ô := fun t ht => by
    change ((fun _ => t - mid), L 0) ∈ Wt
    rw [map_zero]
    refine hKWt _ ?_
    rw [pi_norm_const, Real.norm_eq_abs, abs_le, hmid, hhalf]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hNcore : ∀ t, ((0 : Fin n → ℝ), t) ∈ Ô → N (0, t) = γ t := fun t ht => by
    have h : Nν (0, t) = ((fun _ => t - mid), (0 : EuclideanSpace ℝ (Fin n))) :=
      Prod.ext rfl (map_zero L)
    change ν (Nν (0, t)) = γ t
    have hm : ((fun _ : Fin 1 => t - mid), (0 : EuclideanSpace ℝ (Fin n))) ∈ Wt := h ▸ ht
    rw [h, hν0 _ _ hm]
    change γ (mid + (t - mid)) = _
    rw [add_sub_cancel]
  have hNl : ∀ z ∈ Ô, IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      N z := by
    intro z hz
    have hNνd : ContDiff ℝ ∞ Nν :=
      (contDiff_pi.2 fun _ => contDiff_snd.sub contDiff_const).prodMk
        (L.contDiff.comp contDiff_fst)
    have h₁' : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin n → ℝ) × ℝ)
        𝓘(ℝ, (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n)) ∞ Nν z := by
      refine isLocalDiffeomorphAt_of_injective_fderiv ?_ isOpen_univ hNνd.contDiffOn
        (mem_univ z) ?_
      · rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun,
          Module.finrank_fin_fun, finrank_euclideanSpace_fin, Module.finrank_self, add_comm]
      · have h : HasFDerivAt Nν ((ContinuousLinearMap.pi fun _ : Fin 1 =>
            ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).prod
            ((L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
              (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ))) z :=
          (hasFDerivAt_pi.2 fun _ => hasFDerivAt_snd.sub_const mid).prodMk
            (L.hasFDerivAt.comp z hasFDerivAt_fst)
        rw [h.fderiv]
        intro x y hxy
        exact Prod.ext (L.injective (congrArg Prod.snd hxy :))
          (congrFun (congrArg Prod.fst hxy :) 0)
    let Φ : PartialDiffeomorph 𝓘(ℝ, (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, Fin (n + 1) → ℝ) ((Fin 1 → ℝ) × EuclideanSpace ℝ (Fin n)) V ∞ :=
      { toFun := ν
        invFun := gt
        source := Wt
        target := ν '' Wt
        map_source' := fun w hw => mem_image_of_mem ν hw
        map_target' := by
          rintro _ ⟨w, hw, rfl⟩
          rwa [hgtν w hw]
        left_inv' := hgtν
        right_inv' := by
          rintro _ ⟨w, hw, rfl⟩
          rw [hgtν w hw]
        open_source := hWt
        open_target := hgts.1
        contMDiffOn_toFun := hνs
        contMDiffOn_invFun := hgts.2 }
    have h₂' := Φ.isLocalDiffeomorphAt _ _ _ (show Nν z ∈ Φ.source from hz)
    exact IsLocalDiffeomorphAt.comp (hf := h₁') (hg := h₂')
  exact ⟨Ô, N, hÔo, hsegment, hNcore, hNl⟩

end Novikov.HomotopySphere
