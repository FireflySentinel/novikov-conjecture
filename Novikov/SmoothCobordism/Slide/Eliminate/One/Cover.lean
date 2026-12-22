module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Birth
public import Novikov.SmoothCobordism.SphereSum.Main

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

abbrev LevelInt {a : ℝ} (L : f.Level a) : Type u :=
  ManifoldInterior (manifoldModel (k + 1)) L.manifold

theorem incl_mem_levelSet (ξ : f.GradientLikeField) {a : ℝ} (L : f.Level a)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a) (y : LevelInt L) :
    L.incl y.val ∈ levelSet f a := by
  refine ⟨?_, (isInteriorPoint_level_iff ha hreg ξ L y.val).1 (ManifoldInterior.val_mem y)⟩
  have h : L.incl y.val ∈ range L.incl := mem_range_self _
  rwa [L.range_eq] at h

def levelHomeo (ξ : f.GradientLikeField) {a : ℝ} (L : f.Level a) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a) : LevelInt L ≃ₜ levelSet f a :=
  (show IsEmbedding fun y : LevelInt L =>
      (⟨L.incl y.val, incl_mem_levelSet ξ L ha hreg y⟩ : levelSet f a) from
    IsEmbedding.codRestrict (L.isSmoothEmbedding.isEmbedding.comp
      ManifoldInterior.isOpenEmbedding_val.isEmbedding) _ _).toHomeomorphOfSurjective fun x => by
    have h : x.1 ∈ range L.incl := by
      rw [L.range_eq]
      exact x.2.1
    obtain ⟨y, hy⟩ := h
    have hyi : (manifoldModel (k + 1)).IsInteriorPoint y :=
      (isInteriorPoint_level_iff ha hreg ξ L y).2 (hy ▸ x.2.2)
    exact ⟨ManifoldInterior.mk y hyi, Subtype.ext hy⟩

theorem incl_levelHomeo_symm (ξ : f.GradientLikeField) {a : ℝ} (L : f.Level a)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a) (x : levelSet f a) :
    L.incl ((levelHomeo ξ L ha hreg).symm x).val = x.1 :=
  congrArg Subtype.val ((levelHomeo ξ L ha hreg).apply_symm_apply x)

theorem flow_mem_hitSet_iff (ξ : f.GradientLikeField) {b : ℝ} {x : c.total} (s : ℝ) :
    flow ξ s x ∈ hitSet ξ b ↔ x ∈ hitSet ξ b := by
  have key : ∀ (y : c.total) (r : ℝ), y ∈ hitSet ξ b → flow ξ r y ∈ hitSet ξ b := by
    rintro y r ⟨hy, hc, t, ht⟩
    refine ⟨value_flow_mem_Ioo ξ hy r, flow_notMem_criticalPoints ξ hc r, t - r, ?_⟩
    rw [flow_flow, sub_add_cancel]
    exact ht
  refine ⟨fun h => ?_, key x s⟩
  have h' := key _ (-s) h
  rwa [flow_neg_flow] at h'

theorem exists_left_cover (ξ : f.GradientLikeField) {a : ℝ} (L : f.Level a)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hreg : ∀ r ∈ f.criticalPoints, f r ≠ a) (t : ℕ)
    (P : c.total → Prop)
    (hP : ∀ r (hr : r ∈ f.criticalPoints), P r → ξ.index r hr ≤ t ∧ a < f r) (y₀ : LevelInt L) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (r : ∀ i, EuclideanSpace ℝ (Fin (d i)) → LevelInt L)
      (W : ∀ i, Set (EuclideanSpace ℝ (Fin (d i)))),
      (∀ i, d i ≤ t) ∧ (∀ i, IsOpen (W i)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d i))) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (r i) (W i)) ∧
      ∀ y : LevelInt L, ∀ p ∈ f.criticalPoints, P p → L.incl y.val ∈ ξ.leftHandSet p →
        ∃ i, y ∈ r i '' W i := by
  classical
  have : Finite {p : f.criticalPoints // P p.1} := by
    have : Finite f.criticalPoints := ξ.finite_criticalPoints.to_subtype
    infer_instance
  have hbl : ∀ p : {p : f.criticalPoints // P p.1}, ∃ _ : Box ξ p.1.1, True := fun p => by
    obtain ⟨bx, -⟩ := exists_box (ξ := ξ) p.1.2 one_pos
    exact ⟨bx, trivial⟩
  choose bl _ using hbl
  obtain ⟨n, ⟨eJ⟩⟩ := Finite.exists_equiv_fin {p : f.criticalPoints // P p.1}
  set e := levelHomeo ξ L ha hreg with he
  set W : ∀ p : {p : f.criticalPoints // P p.1}, Set (bl p).Stable := fun p =>
    {v | v ≠ 0} ∩ boxSweep (bl p) ⁻¹' ((cobordismModel (k + 1)).interior c.total ∩ hitSet ξ a)
    with hW
  set F : ∀ p : {p : f.criticalPoints // P p.1}, (bl p).Stable → LevelInt L := fun p v =>
    if h : hitPoint ξ a (boxSweep (bl p) v) ∈ levelSet f a then e.symm ⟨_, h⟩ else y₀ with hF
  have hio : IsOpen ((cobordismModel (k + 1)).interior c.total) :=
    (cobordismModel (k + 1)).isOpen_interior (M := c.total) (n := ∞) (by simp)
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    (contMDiffOn_boxSweep (bl p)).continuousOn.isOpen_inter_preimage isOpen_ne
      (hio.inter (isOpen_hitSet ξ a))
  have hmem : ∀ p, ∀ v ∈ W p, hitPoint ξ a (boxSweep (bl p) v) ∈ levelSet f a :=
    fun p v hv => levelPush_mem_levelSet ξ hv.2.1 hv.2.2
  have hFv : ∀ p, ∀ v ∈ W p, L.incl (F p v).val = hitPoint ξ a (boxSweep (bl p) v) := by
    intro p v hv
    simp only [hF, dite_eq_left (hmem p v hv)]
    exact incl_levelHomeo_symm ξ L ha hreg _
  have hFs : ∀ p, ContMDiffOn 𝓘(ℝ, (bl p).Stable) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (F p) (W p) := by
    intro p v hv
    refine (?_ : ContMDiffAt _ _ ∞ (F p) v).contMDiffWithinAt
    set O : Opens (bl p).Stable := ⟨W p, hWo p⟩ with hO
    have h1 : ContMDiff 𝓘(ℝ, (bl p).Stable) (cobordismModel (k + 1)) ∞
        (L.incl ∘ fun w : O => (F p w.1).val) := by
      intro w
      have h2 : ContMDiffAt 𝓘(ℝ, (bl p).Stable) (cobordismModel (k + 1)) ∞
          (fun u => hitPoint ξ a (boxSweep (bl p) u)) w.1 := by
        refine ContMDiffAt.comp w.1 ((contMDiffOn_hitPoint ξ a).contMDiffAt
          ((isOpen_hitSet ξ a).mem_nhds w.2.2.2)) ?_
        exact (contMDiffOn_boxSweep (bl p)).contMDiffAt (isOpen_ne.mem_nhds w.2.1)
      refine (h2.comp w contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_)
      exact hFv p u.1 u.2
    have h3 := UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding h1
    have h4 : ContMDiffAt 𝓘(ℝ, (bl p).Stable) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (fun w : O => F p w.1) ⟨v, hv⟩ :=
      ManifoldInterior.contMDiffAt_iff_val.2 (h3 _)
    exact (contMDiffAt_subtype_iff (U := O) (x := ⟨v, hv⟩)).1 h4
  refine ⟨n, fun i => (bl (eJ.symm i)).chart.index, fun i => F (eJ.symm i),
    fun i => W (eJ.symm i), fun i => ?_, fun i => hWo _, fun i => hFs _,
    fun y p hp hPp hy => ?_⟩
  · change (bl (eJ.symm i)).chart.index ≤ t
    rw [CriticalChart.index_eq_index ξ (bl (eJ.symm i)).chart (eJ.symm i).1.2]
    exact (hP _ _ (eJ.symm i).2).1
  set q : {p : f.criticalPoints // P p.1} := ⟨⟨p, hp⟩, hPp⟩ with hq
  have hyl := incl_mem_levelSet ξ L ha hreg y
  have hyv : f (L.incl y.val) = a := hyl.1
  have hyI : f (L.incl y.val) ∈ Ioo (0 : ℝ) 1 := by
    rw [hyv]
    exact ha
  have hnc : L.incl y.val ∉ f.criticalPoints := fun h => hreg _ h hyv
  obtain ⟨v, hv0, hv⟩ := exists_boxSweep_eq (bl q) hp hnc ((mem_leftHandSet_iff ξ hyI hp).1 hy)
  have hvW : v ∈ W q := by
    refine ⟨hv0, ?_⟩
    rw [mem_preimage, hv]
    exact ⟨mem_interior_of_mem_levelSet f ha hyl, (hitPoint_eq_self ξ ha hreg hyv).1⟩
  have key : y ∈ F q '' W q := by
    refine ⟨v, hvW, ManifoldInterior.val_injective
      (L.isSmoothEmbedding.isEmbedding.injective ?_)⟩
    rw [hFv q v hvW, hv]
    exact (hitPoint_eq_self ξ ha hreg hyv).2
  obtain ⟨i, hi⟩ := eJ.symm.surjective q
  refine ⟨i, ?_⟩
  change y ∈ F (eJ.symm i) '' W (eJ.symm i)
  rw [hi]
  exact key

theorem exists_overlap_path [ConnectedSpace c.total] [PathConnectedSpace V] (hk : 4 ≤ k)
    (hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩)
    (hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v))
    (ξ : f.GradientLikeField) {b₀ b₁ b₂ : ℝ} (h0 : 0 < b₀) (h01 : b₀ < b₁) (h12 : b₁ < b₂)
    (h2 : b₂ < 1) (hb₀ : ∀ p ∈ f.criticalPoints, b₀ < f p)
    (hreg₁ : ∀ p ∈ f.criticalPoints, f p ≠ b₁) (hreg₂ : ∀ p ∈ f.criticalPoints, f p ≠ b₂)
    (hmid : ∀ p (hp : p ∈ f.criticalPoints), f p < b₂ → ξ.index p hp ≤ 2)
    {x y : c.total} (hx : x ∈ levelSet f b₁) (hx0 : x ∈ hitSet ξ b₀) (hx2 : x ∈ hitSet ξ b₂)
    (hy : y ∈ levelSet f b₁) (hy0 : y ∈ hitSet ξ b₀) (hy2 : y ∈ hitSet ξ b₂) (α : Path x y) :
    ∃ q : Path x y, (∀ t, q t ∈ levelSet f b₁ ∧ q t ∈ hitSet ξ b₀ ∧ q t ∈ hitSet ξ b₂) ∧
      q.Homotopic α := by
  have hI0 : b₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0, h01.trans (h12.trans h2)⟩
  have hI1 : b₁ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans h01, h12.trans h2⟩
  have hI2 : b₂ ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans (h01.trans h12), h2⟩
  have hreg₀ : ∀ p ∈ f.criticalPoints, f p ≠ b₀ := fun p hp => (hb₀ p hp).ne'
  have hfl : ∀ z : c.total, z ∈ levelSet f b₁ → z ∈ hitSet ξ b₀ →
      ∃ ℓ : Path (hitPoint ξ b₀ z) z, (∀ s : I, ℓ s = flow ξ ((1 - (s : ℝ)) * hitTime ξ b₀ z) z) ∧
        hitPoint ξ b₀ z ∈ levelSet f b₀ ∧ hitPoint ξ b₁ (hitPoint ξ b₀ z) = z := by
    intro z hz hz0
    have hzi := mem_interior_of_mem_levelSet f hI1 hz
    refine ⟨⟨⟨fun s => flow ξ ((1 - (s : ℝ)) * hitTime ξ b₀ z) z,
      (continuous_flow_time ξ z).comp ((continuous_const.sub continuous_subtype_val).mul
        continuous_const)⟩, ?_, ?_⟩, fun s => rfl, levelPush_mem_levelSet ξ hzi hz0,
      (hitPoint_hitPoint hI0 hz0 hz.1).2⟩
    · change flow ξ ((1 - 0) * hitTime ξ b₀ z) z = hitPoint ξ b₀ z
      rw [sub_zero, one_mul]
      rfl
    · change flow ξ ((1 - 1) * hitTime ξ b₀ z) z = z
      rw [sub_self, zero_mul, flow_zero]
  obtain ⟨x', hx'd⟩ : ∃ x', x' = hitPoint ξ b₀ x := ⟨_, rfl⟩
  obtain ⟨y', hy'd⟩ : ∃ y', y' = hitPoint ξ b₀ y := ⟨_, rfl⟩
  have hflx := hfl x hx hx0
  have hfly := hfl y hy hy0
  rw [← hx'd] at hflx
  rw [← hy'd] at hfly
  obtain ⟨ℓx, hℓx, hx', hxb⟩ := hflx
  obtain ⟨ℓy, hℓy, hy', hyb⟩ := hfly
  set α' : Path x' y' := ℓx.trans (α.trans ℓy.symm) with hα'
  obtain ⟨-, -, hlift⟩ := base_level_of_fundamentalGroup ξ hlr hls h0 hI0.2 hb₀
  obtain ⟨q₀, hq₀⟩ := hlift ⟨x', hx'⟩ ⟨y', hy'⟩ α'
  obtain ⟨L⟩ := exists_level f (by omega : 1 ≤ k) hI0.1 hI0.2 hreg₀
  set e := levelHomeo ξ L hI0 hreg₀ with he
  have hne : Nonempty (LevelInt L) := ⟨e.symm ⟨x', hx'⟩⟩
  obtain ⟨n, d, r, W, hd, hW, hr, hcov⟩ := exists_left_cover ξ L hI0 hreg₀ 2
    (fun p => f p < b₂) (fun p hp h => ⟨hmid p hp h, hb₀ p hp⟩) (e.symm ⟨x', hx'⟩)
  obtain ⟨A⟩ := nonempty_ambient (Fin (k + 1) → ℝ) (LevelInt L)
  set f0 : ℝ → LevelInt L := fun s => e.symm (q₀.extend (2 * s - 1 / 2)) with hf0
  set g : ℝ → LevelInt L := fun s => if s < 1 / 2 then e.symm ⟨x', hx'⟩ else e.symm ⟨y', hy'⟩
    with hg
  set Ls : Set ℝ := Icc 0 (1 / 4) ∪ Icc (3 / 4) 1 with hLs
  set U : Set ℝ := Iio (3 / 8) ∪ Ioi (5 / 8) with hU
  have hfr : finrank ℝ ℝ = 1 := finrank_self ℝ
  have hdim : finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := finrank_fin_fun ℝ
  have hLU : Ls ⊆ U := by
    rintro s (h | h)
    · exact Or.inl (lt_of_le_of_lt h.2 (by norm_num))
    · exact Or.inr (lt_of_lt_of_le (by norm_num) h.1)
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ g U := by
    rintro s (h | h)
    · refine ((contMDiffAt_const (c := e.symm ⟨x', hx'⟩)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [Iio_mem_nhds h] with u hu
      exact ite_eq_left (lt_trans (show u < 3 / 8 from hu) (by norm_num))
    · refine ((contMDiffAt_const (c := e.symm ⟨y', hy'⟩)).congr_of_eventuallyEq
        ?_).contMDiffWithinAt
      filter_upwards [Ioi_mem_nhds h] with u hu
      exact ite_eq_right (not_lt.2 (lt_trans (by norm_num) (show 5 / 8 < u from hu)).le)
  have h00 : ∀ s ≤ 1 / 4, f0 s = e.symm ⟨x', hx'⟩ := fun s hs => by
    simp only [hf0, q₀.extend_of_le_zero (show 2 * s - 1 / 2 ≤ 0 by linarith)]
  have h11 : ∀ s, 3 / 4 ≤ s → f0 s = e.symm ⟨y', hy'⟩ := fun s hs => by
    simp only [hf0, q₀.extend_of_one_le (show 1 ≤ 2 * s - 1 / 2 by linarith)]
  have hgf : EqOn g f0 (Ls ∩ Icc 0 1) := by
    rintro s ⟨h | h, -⟩
    · rw [h00 s h.2]
      exact ite_eq_left (lt_of_le_of_lt h.2 (by norm_num))
    · rw [h11 s h.1]
      exact ite_eq_right (not_lt.2 (le_trans (by norm_num) h.1))
  have hf0c : Continuous f0 :=
    e.symm.continuous.comp (q₀.continuous_extend.comp
      ((continuous_const.mul continuous_id).sub continuous_const))
  obtain ⟨h, hsm, heq, -, havoid, -, -, H, hHc, hH, hHL⟩ := exists_perturbation A
    (K := Icc 0 1) (L := Ls) isCompact_Icc (isCompact_Icc.union isCompact_Icc)
    hf0c.continuousOn (isOpen_Iio.union isOpen_Ioi) hLU hgs hgf r W hW hr (t := 2) hd
    (by rw [hfr, hdim]; omega)
  have h0L : (0 : ℝ) ∈ Ls := Or.inl ⟨le_rfl, by norm_num⟩
  have h1L : (1 : ℝ) ∈ Ls := Or.inr ⟨by norm_num, le_rfl⟩
  have hh0 : h 0 = e.symm ⟨x', hx'⟩ := by
    rw [heq h0L]
    exact ite_eq_left (by norm_num)
  have hh1 : h 1 = e.symm ⟨y', hy'⟩ := by
    rw [heq h1L]
    exact ite_eq_right (by norm_num)
  set ρf : ℝ → c.total := fun s => L.incl (h s).val with hρf
  have hρl : ∀ s, ρf s ∈ levelSet f b₀ := fun s => incl_mem_levelSet ξ L hI0 hreg₀ (h s)
  have hρI : ∀ s, f (ρf s) ∈ Ioo (0 : ℝ) 1 := fun s => (hρl s).1 ▸ hI0
  have hρ2 : ∀ s ∈ Icc (0 : ℝ) 1, ρf s ∈ hitSet ξ b₂ := by
    intro s hs
    by_cases hsL : s ∈ Ls
    · have e1 : ρf s = x' ∨ ρf s = y' := by
        change L.incl (h s).val = x' ∨ L.incl (h s).val = y'
        rw [heq hsL]
        simp only [hg]
        split_ifs
        · exact Or.inl (incl_levelHomeo_symm ξ L hI0 hreg₀ _)
        · exact Or.inr (incl_levelHomeo_symm ξ L hI0 hreg₀ _)
      rcases e1 with e1 | e1
      · rw [e1, hx'd]
        exact (flow_mem_hitSet_iff ξ (hitTime ξ b₀ x)).2 hx2
      · rw [e1, hy'd]
        exact (flow_mem_hitSet_iff ξ (hitTime ξ b₀ y)).2 hy2
    have hv : f (ρf s) = b₀ := (hρl s).1
    refine mem_hitSet_of_regular (η := ξ) hI2 hreg₂ (hρI s) (fun hc => hreg₀ _ hc hv)
      (fun p hp hpb hm => ?_) fun p hp hpb hm => ?_
    · obtain ⟨i, v, hv', e1⟩ := hcov (h s) p hp hpb hm
      exact havoid s hs hsL i ⟨v, hv', e1⟩
    · have h3 := le_value_of_tendsto_atBot ((mem_rightHandSet_iff ξ (hρI s) hp).1 hm) 0
      rw [flow_zero, hv] at h3
      exact absurd (lt_of_le_of_lt h3 (h01.trans h12)) (not_lt.2 hpb.le)
  have hρ1 : ∀ s ∈ Icc (0 : ℝ) 1, ρf s ∈ hitSet ξ b₁ := by
    intro s hs
    obtain ⟨hI, hc, t₂, ht₂⟩ := hρ2 s hs
    obtain ⟨t, ht⟩ := exists_value_eq_of_lt (ξ := ξ) (x := ρf s) (b := b₁) (t₁ := 0) (t₂ := t₂)
      (by rw [flow_zero, (hρl s).1]; exact h01.le) (by rw [ht₂]; exact h12.le)
    exact ⟨hI, hc, t, ht⟩
  have hρc : Continuous fun s : I => ρf s := by
    refine L.isSmoothEmbedding.isEmbedding.continuous.comp
      (ManifoldInterior.continuous_val.comp ?_)
    exact continuous_iff_continuousAt.2 fun s =>
      (hsm s s.2).self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt
  have hρ0 : ρf 0 = x' := by
    change L.incl (h 0).val = x'
    rw [hh0]
    exact incl_levelHomeo_symm ξ L hI0 hreg₀ _
  have hρe : ρf 1 = y' := by
    change L.incl (h 1).val = y'
    rw [hh1]
    exact incl_levelHomeo_symm ξ L hI0 hreg₀ _
  set ρ : Path x' y' := ⟨⟨fun s : I => ρf s, hρc⟩, hρ0, hρe⟩ with hρd
  have hτc : Continuous fun s : I => hitTime ξ b₁ (ρf s) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hmem : ρf s ∈ levelDomain ξ b₁ := ⟨(hρ1 s s.2).1, (hρ1 s s.2).2.2⟩
    have h1 : ContinuousAt (levelTime ξ b₁) (ρf s) :=
      (continuousOn_levelTime hreg₁).continuousAt ((isOpen_levelDomain hreg₁).mem_nhds hmem)
    exact ContinuousAt.comp (f := fun s : I => ρf s) h1 hρc.continuousAt
  have hqx : hitPoint ξ b₁ (ρf 0) = x := by rw [hρ0]; exact hxb
  have hqy : hitPoint ξ b₁ (ρf 1) = y := by rw [hρe]; exact hyb
  set Φ : I × I → c.total := fun z => flow ξ ((z.1 : ℝ) * hitTime ξ b₁ (ρf z.2)) (ρf z.2)
    with hΦ
  have hΦc : Continuous Φ := (continuous_flow ξ).comp
    (((continuous_subtype_val.comp continuous_fst).mul (hτc.comp continuous_snd)).prodMk
      (hρc.comp continuous_snd))
  have hqc : Continuous fun s : I => hitPoint ξ b₁ (ρf s) := by
    refine (hΦc.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)).congr fun s => ?_
    change flow ξ (((1 : I) : ℝ) * hitTime ξ b₁ (ρf s)) (ρf s) = hitPoint ξ b₁ (ρf s)
    rw [Set.Icc.coe_one, one_mul]
    rfl
  set q : Path x y := ⟨⟨fun s : I => hitPoint ξ b₁ (ρf s), hqc⟩, hqx, hqy⟩ with hq
  refine ⟨q, fun s => ?_, ?_⟩
  · have h1 := hρ1 s s.2
    have h2' := hρ2 s s.2
    have h0' : ρf s ∈ hitSet ξ b₀ :=
      ⟨h1.1, h1.2.1, 0, by rw [flow_zero]; exact (hρl s).1⟩
    refine ⟨levelPush_mem_levelSet ξ (mem_interior_of_mem_levelSet f hI0 (hρl s)) h1,
      (flow_mem_hitSet_iff ξ _).2 h0', (flow_mem_hitSet_iff ξ _).2 h2'⟩
  have hsq : (ρ.trans ℓy).Homotopic (ℓx.trans q) := by
    set H₂ : I × I → c.total := fun z => flow ξ ((z.2 : ℝ) * hitTime ξ b₁ (ρf z.1)) (ρf z.1)
      with hH₂
    have hH₂c : Continuous H₂ := hΦc.comp continuous_swap
    refine SphereSum.homotopic_of_square (H := H₂) hH₂c ρ ℓy ℓx q (fun s => ?_) (fun s => ?_)
      (fun s => ?_) fun s => ?_
    · change ρf s = flow ξ (((0 : I) : ℝ) * hitTime ξ b₁ (ρf s)) (ρf s)
      rw [Set.Icc.coe_zero, zero_mul, flow_zero]
    · change ℓy s = flow ξ ((s : ℝ) * hitTime ξ b₁ (ρf ((1 : I) : ℝ))) (ρf ((1 : I) : ℝ))
      rw [Set.Icc.coe_one, hρe, hℓy]
      have hτ : hitTime ξ b₁ y' = -hitTime ξ b₀ y := by
        refine hitTime_eq (by rw [← hρe]; exact hρ1 1 ⟨zero_le_one, le_rfl⟩) ?_
        rw [hy'd, hitPoint, flow_neg_flow]
        exact hy.1
      rw [hτ, hy'd, hitPoint, flow_flow]
      congr 1
      ring
    · change ℓx s = flow ξ ((s : ℝ) * hitTime ξ b₁ (ρf ((0 : I) : ℝ))) (ρf ((0 : I) : ℝ))
      rw [Set.Icc.coe_zero, hρ0, hℓx]
      have hτ : hitTime ξ b₁ x' = -hitTime ξ b₀ x := by
        refine hitTime_eq (by rw [← hρ0]; exact hρ1 0 ⟨le_rfl, zero_le_one⟩) ?_
        rw [hx'd, hitPoint, flow_neg_flow]
        exact hx.1
      rw [hτ, hx'd, hitPoint, flow_flow]
      congr 1
      ring
    · change hitPoint ξ b₁ (ρf s) =
        flow ξ (((1 : I) : ℝ) * hitTime ξ b₁ (ρf s)) (ρf s)
      rw [Set.Icc.coe_one, one_mul]
      rfl
  have hρα : ρ.Homotopic α' := by
    set φ : I → I := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1 / 2) with hφ
    have hφc : Continuous φ := continuous_projIcc.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)
    have hφ0 : φ 0 = 0 := projIcc_of_le_left _ (by rw [Set.Icc.coe_zero]; norm_num)
    have hφ1 : φ 1 = 1 := projIcc_of_right_le _ (by rw [Set.Icc.coe_one]; norm_num)
    set q₀' : Path x' y' := q₀.map continuous_subtype_val with hq₀'
    have h1 : q₀'.Homotopic (q₀'.reparam φ hφc hφ0 hφ1) := ⟨Path.Homotopy.reparam q₀' φ hφc hφ0 hφ1⟩
    have h2' : (q₀'.reparam φ hφc hφ0 hφ1).Homotopic ρ := by
      set G : I × I → c.total := fun z => L.incl (H ((z.1 : ℝ), (z.2 : ℝ))).val with hG
      have hGc : Continuous G := by
        refine L.isSmoothEmbedding.isEmbedding.continuous.comp
          (ManifoldInterior.continuous_val.comp ?_)
        exact hHc.comp_continuous (f := fun z : I × I => ((z.1 : ℝ), (z.2 : ℝ)))
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)) fun z => ⟨z.1.2, z.2.2⟩
      have hf0q : ∀ s : I, L.incl (f0 s).val = (q₀'.reparam φ hφc hφ0 hφ1) s := by
        intro s
        exact incl_levelHomeo_symm ξ L hI0 hreg₀ _
      refine ⟨{ toFun := G, continuous_toFun := hGc, map_zero_left := fun s => ?_,
                map_one_left := fun s => ?_, prop' := fun t s hs => ?_ }⟩
      · change L.incl (H (((0 : I) : ℝ), (s : ℝ))).val = _
        rw [Set.Icc.coe_zero, (hH s s.2).1]
        exact hf0q s
      · change L.incl (H (((1 : I) : ℝ), (s : ℝ))).val = ρf s
        rw [Set.Icc.coe_one, (hH s s.2).2]
      · change L.incl (H ((t : ℝ), (s : ℝ))).val = _
        have hsL : (s : ℝ) ∈ Ls := by
          rcases hs with rfl | rfl
          exacts [h0L, h1L]
        rw [hHL t t.2 s ⟨hsL, s.2⟩]
        exact hf0q s
    exact (h2'.symm.trans h1.symm).trans hq₀
  exact LevelGroup.homotopic_of_square ℓx ℓy ρ α q hsq hρα

end Novikov.SmoothCobordism.Slide
