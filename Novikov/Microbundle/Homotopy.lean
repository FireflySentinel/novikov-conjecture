module

public import Novikov.Microbundle.Germ
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

open Set Topology Filter

namespace Novikov.TopologicalMicrobundle

universe u v

variable {n : ℕ} {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]

theorem exists_chartOver_glue (ζ : TopologicalMicrobundle (unitInterval × X) E (Fin n → ℝ))
    {a c d : unitInterval} (hac : a ≤ c) (hcd : c ≤ d) {V : Set X} (hV : IsOpen V)
    {h₁ h₂ : OpenPartialHomeomorph E ((unitInterval × X) × (Fin n → ℝ))}
    (H₁ : ζ.IsChartOver h₁ (Icc a c ×ˢ V)) (H₂ : ζ.IsChartOver h₂ (Icc c d ×ˢ V)) :
    ∃ h, ζ.IsChartOver h (Icc a d ×ˢ V) := by
  let p := ζ.projection
  let m : E → (unitInterval × X) × (Fin n → ℝ) := fun z => ((c, (p z).2), (h₂ z).2)
  let r : E → E := fun z => h₂.symm (m z)
  let k : E → Fin n → ℝ := fun z => if (p z).1 ≤ c then (h₁ z).2 else (h₁ (r z)).2
  let D₂ : Set E := (h₂.source ∩ m ⁻¹' (h₂.target ∩ h₂.symm ⁻¹' h₁.source))
  let D : Set E := {z | (p z).2 ∈ V} ∩ (h₁.source ∪ {z | c < (p z).1}) ∩
    (D₂ ∪ {z | (p z).1 < c})
  have hp1 : Continuous fun z => (p z).1 := continuous_fst.comp p.continuous
  have hp2 : Continuous fun z => (p z).2 := continuous_snd.comp p.continuous
  have hm : ContinuousOn m h₂.source :=
    (continuous_const.prodMk hp2).continuousOn.prodMk
      (continuous_snd.comp_continuousOn h₂.continuousOn)
  have hD₂ : IsOpen D₂ :=
    hm.isOpen_inter_preimage h₂.open_source (h₂.isOpen_inter_preimage_symm h₁.open_source)
  have hD : IsOpen D :=
    ((hV.preimage hp2).inter (h₁.open_source.union (isOpen_lt continuous_const hp1))).inter
      (hD₂.union (isOpen_lt hp1 continuous_const))
  have hsrc₁ : ∀ z ∈ D, (p z).1 ≤ c → z ∈ h₁.source := fun z hz h =>
    hz.1.2.resolve_right (not_lt.mpr h)
  have hsrc₂ : ∀ z ∈ D, c ≤ (p z).1 → z ∈ D₂ := fun z hz h =>
    hz.2.resolve_right (not_lt.mpr h)
  have hr : ∀ z ∈ D₂, r z ∈ h₁.source ∧ p (r z) = (c, (p z).2) ∧ h₂ (r z) = m z := by
    intro z hz
    have e : h₂ (r z) = m z := h₂.right_inv hz.2.1
    refine ⟨hz.2.2, ?_, e⟩
    rw [show p (r z) = (h₂ (r z)).1 from (H₂.1 _ (h₂.map_target hz.2.1)).symm, e]
  have hrc : ContinuousOn r D₂ :=
    h₂.continuousOn_symm.comp (hm.mono inter_subset_left) fun z hz => hz.2.1
  have hagree : ∀ z ∈ D, (p z).1 = c → r z = z := by
    intro z hz h
    have hz₂ := hsrc₂ z hz h.ge
    have e : m z = h₂ z := by
      refine Prod.ext ?_ rfl
      change (c, (p z).2) = (h₂ z).1
      rw [H₂.1 _ hz₂.1]
      exact Prod.ext h.symm rfl
    change h₂.symm (m z) = z
    rw [e, h₂.left_inv hz₂.1]
  have hk : ContinuousOn k D := by
    refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
    · have h : (p z).1 = c := frontier_le_subset_eq hp1 continuous_const hz.2
      rw [hagree z hz.1 h]
    · refine continuous_snd.comp_continuousOn (h₁.continuousOn.mono fun z hz => ?_)
      exact hsrc₁ z hz.1 ((isClosed_le hp1 continuous_const).closure_subset hz.2)
    · have hsub : D ∩ closure {z | ¬ (p z).1 ≤ c} ⊆ D₂ := fun z hz =>
        hsrc₂ z hz.1 (closure_minimal (t := {z | c ≤ (p z).1}) (fun w hw => (not_le.mp hw).le)
          (isClosed_le continuous_const hp1) hz.2)
      exact continuous_snd.comp_continuousOn (h₁.continuousOn.comp (hrc.mono hsub)
        fun z hz => (hr z (hsub hz)).1)
  have hsec : ∀ q ∈ Icc a d ×ˢ V, ζ.sectionMap q ∈ D ∧ k (ζ.sectionMap q) = 0 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hps : p (ζ.sectionMap (t, x)) = (t, x) := ζ.projection_section _
    have hc₁ : ζ.sectionMap (c, x) ∈ h₁.source ∧ h₁ (ζ.sectionMap (c, x)) = ((c, x), 0) :=
      H₁.2 _ ⟨⟨hac, le_rfl⟩, hx⟩
    have hc₂ : ζ.sectionMap (c, x) ∈ h₂.source ∧ h₂ (ζ.sectionMap (c, x)) = ((c, x), 0) :=
      H₂.2 _ ⟨⟨le_rfl, hcd⟩, hx⟩
    have hD₂s : c ≤ t → ζ.sectionMap (t, x) ∈ D₂ ∧
        r (ζ.sectionMap (t, x)) = ζ.sectionMap (c, x) := by
      intro hct
      have ht₂ := H₂.2 (t, x) ⟨⟨hct, ht.2⟩, hx⟩
      have e : m (ζ.sectionMap (t, x)) = h₂ (ζ.sectionMap (c, x)) := by
        rw [hc₂.2]
        change ((c, (p (ζ.sectionMap (t, x))).2), (h₂ (ζ.sectionMap (t, x))).2) = _
        rw [hps, ht₂.2]
      have er : r (ζ.sectionMap (t, x)) = ζ.sectionMap (c, x) := by
        change h₂.symm (m _) = _
        rw [e, h₂.left_inv hc₂.1]
      refine ⟨⟨ht₂.1, ?_, ?_⟩, er⟩
      · rw [e]; exact h₂.map_source hc₂.1
      · change h₂.symm (m _) ∈ h₁.source
        rw [e, h₂.left_inv hc₂.1]; exact hc₁.1
    by_cases hle : t ≤ c
    · have ht₁ := H₁.2 (t, x) ⟨⟨ht.1, hle⟩, hx⟩
      refine ⟨⟨⟨by change (p _).2 ∈ V; rw [hps]; exact hx, Or.inl ht₁.1⟩, ?_⟩, ?_⟩
      · rcases hle.lt_or_eq with h | h
        · exact Or.inr (by change (p _).1 < c; rw [hps]; exact h)
        · exact Or.inl (hD₂s h.ge).1
      · change (if (p (ζ.sectionMap (t, x))).1 ≤ c then _ else _) = 0
        rw [ite_eq_left (by rw [hps]; exact hle), ht₁.2]
    · have hct : c < t := not_le.mp hle
      have h := hD₂s hct.le
      refine ⟨⟨⟨by change (p _).2 ∈ V; rw [hps]; exact hx,
        Or.inr (by change c < (p _).1; rw [hps]; exact hct)⟩, Or.inl h.1⟩, ?_⟩
      change (if (p (ζ.sectionMap (t, x))).1 ≤ c then _ else _) = 0
      rw [ite_eq_right (by rw [hps]; exact hle), h.2, hc₁.2]
  have hinj : ∀ z ∈ D, ∀ w ∈ D, p z = p w → k z = k w → z = w := by
    intro z hz w hw hpzw hkzw
    by_cases hle : (p z).1 ≤ c
    · have hle' : (p w).1 ≤ c := hpzw ▸ hle
      have hz₁ := hsrc₁ z hz hle
      have hw₁ := hsrc₁ w hw hle'
      simp only [k, ite_eq_left hle, ite_eq_left hle'] at hkzw
      exact h₁.injOn hz₁ hw₁ (Prod.ext ((H₁.1 _ hz₁).trans (hpzw.trans (H₁.1 _ hw₁).symm)) hkzw)
    · have hle' : ¬ (p w).1 ≤ c := hpzw ▸ hle
      have hz₂ := hsrc₂ z hz (not_le.mp hle).le
      have hw₂ := hsrc₂ w hw (not_le.mp hle').le
      simp only [k, ite_eq_right hle, ite_eq_right hle'] at hkzw
      have hrz := hr z hz₂
      have hrw := hr w hw₂
      have e₁ : r z = r w := by
        refine h₁.injOn hrz.1 hrw.1 (Prod.ext ?_ hkzw)
        rw [H₁.1 _ hrz.1, H₁.1 _ hrw.1]
        exact hrz.2.1.trans ((congrArg (fun q : unitInterval × X => (c, q.2)) hpzw).trans
          hrw.2.1.symm)
      have e₂ : m z = m w := by rw [← hrz.2.2, ← hrw.2.2, e₁]
      refine h₂.injOn hz₂.1 hw₂.1 (Prod.ext ?_ (congrArg (fun q => q.2) e₂))
      rw [H₂.1 _ hz₂.1, H₂.1 _ hw₂.1]
      exact hpzw
  obtain ⟨h, hh, -, -⟩ := ζ.exists_chartOver hD k hk hsec hinj
  exact ⟨h, hh⟩

theorem exists_tubeChart (ζ : TopologicalMicrobundle (unitInterval × X) E (Fin n → ℝ)) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ h, ζ.IsChartOver h (univ ×ˢ V) := by
  have hloc : ∀ t : unitInterval, ∃ (U : Set unitInterval) (V : Set X)
      (h : OpenPartialHomeomorph E ((unitInterval × X) × (Fin n → ℝ))),
      IsOpen U ∧ IsOpen V ∧ t ∈ U ∧ x ∈ V ∧ ζ.IsChartOver h (U ×ˢ V) := by
    intro t
    obtain ⟨h, hh, ht⟩ := ζ.exists_chartOver_of_mem (t, x)
    obtain ⟨U, V, hU, hV, htU, hxV, hUV⟩ := isOpen_prod_iff.mp
      (h.open_source.preimage ζ.sectionMap.continuous) t x ht
    exact ⟨U, V, h, hU, hV, htU, hxV, hh.mono hUV⟩
  choose U V h hU hV htU hxV hh using hloc
  obtain ⟨τ, hτ0, hτm, ⟨N, hN⟩, hτc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) hU (fun t _ => mem_iUnion.mpr ⟨t, htU t⟩)
  have key : ∀ m : ℕ, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ g, ζ.IsChartOver g (Icc 0 (τ m) ×ˢ W) := by
    intro m
    induction m with
    | zero =>
      refine ⟨V 0, hV 0, hxV 0, h 0, (hh 0).mono (prod_mono (fun s hs => ?_) Subset.rfl)⟩
      rw [hτ0] at hs
      rw [le_antisymm hs.2 hs.1]
      exact htU 0
    | succ m ih =>
      obtain ⟨W, hW, hxW, g, hg⟩ := ih
      obtain ⟨t, ht⟩ := hτc m
      have h0 : (0 : unitInterval) ≤ τ m := unitInterval.nonneg _
      obtain ⟨g', hg'⟩ := ζ.exists_chartOver_glue h0 (hτm m.le_succ) (hW.inter (hV t))
        (hg.mono (prod_mono Subset.rfl inter_subset_left))
        ((hh t).mono (prod_mono ht inter_subset_right))
      exact ⟨W ∩ V t, hW.inter (hV t), ⟨hxW, hxV t⟩, g', hg'⟩
  obtain ⟨W, hW, hxW, g, hg⟩ := key N
  refine ⟨W, hW, hxW, g, hg.mono (prod_mono (fun s _ => ?_) Subset.rfl)⟩
  rw [hN N le_rfl]
  exact ⟨unitInterval.nonneg _, unitInterval.le_one _⟩

section Retraction

variable (ζ : TopologicalMicrobundle (unitInterval × X) E (Fin n → ℝ)) {ι : Type*}
    (lam : BumpCovering ι X univ)
    (h : ι → OpenPartialHomeomorph E ((unitInterval × X) × (Fin n → ℝ)))

def retractionTime (α : ι) (x : X) : unitInterval :=
  ⟨1 - lam α x, sub_nonneg.mpr (lam.le_one α x), sub_le_self _ (lam.nonneg α x)⟩

theorem continuous_retractionTime (α : ι) : Continuous (retractionTime lam α) :=
  (continuous_const.sub (lam α).continuous).subtype_mk _

def retractionPoint (α : ι) (z : E) : (unitInterval × X) × (Fin n → ℝ) :=
  ((min (ζ.projection z).1 (retractionTime lam α (ζ.projection z).2), (ζ.projection z).2),
    (h α z).2)

open Classical in
def retractionStep (α : ι) (z : E) : E :=
  if (ζ.projection z).2 ∈ tsupport (lam α) then (h α).symm (retractionPoint ζ lam h α z) else z

def retractionDomain (α : ι) : Set E :=
  {z | (ζ.projection z).2 ∈ tsupport (lam α) →
    z ∈ (h α).source ∧ retractionPoint ζ lam h α z ∈ (h α).target}

theorem retractionTime_of_notMem (α : ι) {x : X} (hx : x ∉ tsupport (lam α)) :
    retractionTime lam α x = 1 :=
  Subtype.ext (show 1 - lam α x = 1 by rw [image_eq_zero_of_notMem_tsupport hx, sub_zero])

variable {ζ lam h} {V : ι → Set X} (hsub : ∀ α, tsupport (lam α) ⊆ V α) (hV : ∀ α, IsOpen (V α))
    (hh : ∀ α, ζ.IsChartOver (h α) (univ ×ˢ V α))
include hsub hV hh

omit hsub hV in
theorem retractionPoint_of_notMem (α : ι) {z : E} (hz : z ∈ (h α).source)
    (hx : (ζ.projection z).2 ∉ tsupport (lam α)) : retractionPoint ζ lam h α z = h α z := by
  refine Prod.ext (Eq.trans ?_ ((hh α).1 z hz).symm) rfl
  refine Prod.ext ?_ rfl
  change min (ζ.projection z).1 (retractionTime lam α (ζ.projection z).2) = _
  rw [retractionTime_of_notMem lam α hx]
  exact min_eq_left unitInterval.le_one'

omit hV in
theorem isOpen_retractionDomain_and_continuousOn (hV : ∀ α, IsOpen (V α)) (α : ι) :
    IsOpen (retractionDomain ζ lam h α) ∧
      ContinuousOn (retractionStep ζ lam h α) (retractionDomain ζ lam h α) := by
  have hp1 : Continuous fun z => (ζ.projection z).1 := continuous_fst.comp ζ.projection.continuous
  have hp2 : Continuous fun z => (ζ.projection z).2 := continuous_snd.comp ζ.projection.continuous
  have hm : ContinuousOn (retractionPoint ζ lam h α) (h α).source :=
    ((hp1.min ((continuous_retractionTime lam α).comp hp2)).prodMk hp2).continuousOn.prodMk
      (continuous_snd.comp_continuousOn (h α).continuousOn)
  let O₁ : Set E := {z | (ζ.projection z).2 ∈ (tsupport (lam α))ᶜ}
  let O₂ : Set E := (h α).source ∩ {z | (ζ.projection z).2 ∈ V α} ∩
    retractionPoint ζ lam h α ⁻¹' (h α).target
  have hO₁ : IsOpen O₁ := (isClosed_tsupport _).isOpen_compl.preimage hp2
  have hO₂ : IsOpen O₂ :=
    (hm.mono inter_subset_left).isOpen_inter_preimage
      ((h α).open_source.inter ((hV α).preimage hp2)) (h α).open_target
  have hD : retractionDomain ζ lam h α = O₁ ∪ O₂ := by
    ext z
    constructor
    · intro hz
      by_cases hx : (ζ.projection z).2 ∈ tsupport (lam α)
      · exact Or.inr ⟨⟨(hz hx).1, hsub α hx⟩, (hz hx).2⟩
      · exact Or.inl hx
    · rintro (hz | hz) hx
      · exact absurd hx hz
      · exact ⟨hz.1.1, hz.2⟩
  have h₂ : EqOn (retractionStep ζ lam h α) ((h α).symm ∘ retractionPoint ζ lam h α) O₂ := by
    intro z hz
    by_cases hx : (ζ.projection z).2 ∈ tsupport (lam α)
    · exact ite_eq_left hx
    · rw [retractionStep, ite_eq_right hx, Function.comp_apply,
        retractionPoint_of_notMem hh α hz.1.1 hx, (h α).left_inv hz.1.1]
  refine ⟨hD ▸ hO₁.union hO₂, hD ▸ ContinuousOn.union_of_isOpen ?_ ?_ hO₁ hO₂⟩
  · exact continuousOn_id.congr fun z hz => ite_eq_right hz
  · exact ((h α).continuousOn_symm.comp (hm.mono fun z hz => hz.1.1) fun z hz => hz.2).congr h₂

omit hsub hV in
theorem projection_retractionStep (α : ι) {z : E} (hz : z ∈ retractionDomain ζ lam h α) :
    ζ.projection (retractionStep ζ lam h α z) =
      (min (ζ.projection z).1 (retractionTime lam α (ζ.projection z).2), (ζ.projection z).2) := by
  by_cases hx : (ζ.projection z).2 ∈ tsupport (lam α)
  · have ht := (hz hx).2
    rw [retractionStep, ite_eq_left hx, ← (hh α).1 _ ((h α).map_target ht), (h α).right_inv ht]
    rfl
  · rw [retractionStep, ite_eq_right hx, retractionTime_of_notMem lam α hx]
    refine Prod.ext ?_ rfl
    exact (min_eq_left (unitInterval.le_one' (t := (ζ.projection z).1))).symm

omit hsub hV in
theorem retractionStep_injOn (α : ι) {z w : E} (hz : z ∈ retractionDomain ζ lam h α)
    (hw : w ∈ retractionDomain ζ lam h α) (hp : ζ.projection z = ζ.projection w)
    (hzw : retractionStep ζ lam h α z = retractionStep ζ lam h α w) : z = w := by
  by_cases hx : (ζ.projection z).2 ∈ tsupport (lam α)
  · have hx' : (ζ.projection w).2 ∈ tsupport (lam α) := hp ▸ hx
    rw [retractionStep, retractionStep, ite_eq_left hx, ite_eq_left hx'] at hzw
    have e := (h α).symm.injOn (hz hx).2 (hw hx').2 hzw
    refine (h α).injOn (hz hx).1 (hw hx').1 (Prod.ext ?_ (congrArg (fun q => q.2) e))
    rw [(hh α).1 _ (hz hx).1, (hh α).1 _ (hw hx').1, hp]
  · have hx' : (ζ.projection w).2 ∉ tsupport (lam α) := hp ▸ hx
    rwa [retractionStep, retractionStep, ite_eq_right hx, ite_eq_right hx'] at hzw

omit hV in
theorem retractionStep_section (α : ι) (t : unitInterval) (x : X) :
    ζ.sectionMap (t, x) ∈ retractionDomain ζ lam h α ∧
      retractionStep ζ lam h α (ζ.sectionMap (t, x)) =
        ζ.sectionMap (min t (retractionTime lam α x), x) := by
  have hps : ζ.projection (ζ.sectionMap (t, x)) = (t, x) := ζ.projection_section _
  by_cases hx : x ∈ tsupport (lam α)
  · have h₁ := (hh α).2 (t, x) ⟨mem_univ _, hsub α hx⟩
    have h₂ := (hh α).2 (min t (retractionTime lam α x), x) ⟨mem_univ _, hsub α hx⟩
    have e : retractionPoint ζ lam h α (ζ.sectionMap (t, x)) =
        h α (ζ.sectionMap (min t (retractionTime lam α x), x)) := by
      rw [h₂.2, retractionPoint, hps, h₁.2]
    refine ⟨fun _ => ⟨h₁.1, e ▸ (h α).map_source h₂.1⟩, ?_⟩
    rw [retractionStep, ite_eq_left (by rw [hps]; exact hx), e, (h α).left_inv h₂.1]
  · refine ⟨fun hx' => absurd (by rwa [hps] at hx') hx, ?_⟩
    rw [retractionStep, ite_eq_right (by rw [hps]; exact hx), retractionTime_of_notMem lam α hx,
      min_eq_left unitInterval.le_one']

omit hsub hV in
theorem retractionStep_of_time_zero (α : ι) {z : E} (hz : z ∈ retractionDomain ζ lam h α)
    (h0 : (ζ.projection z).1 = 0) : retractionStep ζ lam h α z = z := by
  by_cases hx : (ζ.projection z).2 ∈ tsupport (lam α)
  · have e : retractionPoint ζ lam h α z = h α z := by
      refine Prod.ext (Eq.trans ?_ ((hh α).1 z (hz hx).1).symm) rfl
      refine Prod.ext ?_ rfl
      change min (ζ.projection z).1 _ = _
      rw [h0]
      exact min_eq_left unitInterval.nonneg'
    rw [retractionStep, ite_eq_left hx, e, (h α).left_inv (hz hx).1]
  · exact ite_eq_right hx

omit hsub hV hh

variable (ζ lam h)

def retractionRun (l : List ι) (z : E) : E :=
  l.foldr (retractionStep ζ lam h) z

def retractionRunDomain : List ι → Set E
  | [] => univ
  | α :: l => retractionRunDomain l ∩ retractionRun ζ lam h l ⁻¹' retractionDomain ζ lam h α

def retractionStay (G : Set E) : List ι → Set E
  | [] => G
  | α :: l => retractionStay G l ∩ retractionRun ζ lam h (α :: l) ⁻¹' G

variable {ζ lam h}

include hsub hV hh

theorem isOpen_retractionRunDomain_and_continuousOn (l : List ι) :
    IsOpen (retractionRunDomain ζ lam h l) ∧
      ContinuousOn (retractionRun ζ lam h l) (retractionRunDomain ζ lam h l) := by
  induction l with
  | nil => exact ⟨isOpen_univ, continuousOn_id⟩
  | cons α l ih =>
    have hα := isOpen_retractionDomain_and_continuousOn hsub hh hV α
    refine ⟨ih.2.isOpen_inter_preimage ih.1 hα.1, ?_⟩
    exact hα.2.comp (ih.2.mono inter_subset_left) fun z hz => hz.2

theorem isOpen_retractionStay_inter {G : Set E} (hG : IsOpen G) (l : List ι) :
    IsOpen (retractionRunDomain ζ lam h l ∩ retractionStay ζ lam h G l) := by
  induction l with
  | nil => exact isOpen_univ.inter hG
  | cons α l ih =>
    have h₁ := isOpen_retractionRunDomain_and_continuousOn hsub hV hh (α :: l)
    have e : retractionRunDomain ζ lam h (α :: l) ∩ retractionStay ζ lam h G (α :: l) =
        (retractionRunDomain ζ lam h (α :: l) ∩ retractionRun ζ lam h (α :: l) ⁻¹' G) ∩
          (retractionRunDomain ζ lam h l ∩ retractionStay ζ lam h G l) := by
      ext z
      exact ⟨fun hz => ⟨⟨hz.1, hz.2.2⟩, hz.1.1, hz.2.1⟩, fun hz => ⟨hz.1.1, hz.2.2, hz.1.2⟩⟩
    rw [e]
    exact (h₁.2.isOpen_inter_preimage h₁.1 hG).inter ih

omit hsub hV hh in
theorem retractionRun_mem_of_stay {G : Set E} {l : List ι} {z : E}
    (hz : z ∈ retractionStay ζ lam h G l) : retractionRun ζ lam h l z ∈ G := by
  cases l with
  | nil => exact hz
  | cons α l => exact hz.2

omit hsub hV in
theorem projection_retractionRun {l : List ι} {z : E}
    (hz : z ∈ retractionRunDomain ζ lam h l) :
    ζ.projection (retractionRun ζ lam h l z) =
      (l.foldr (fun α t => min t (retractionTime lam α (ζ.projection z).2)) (ζ.projection z).1,
        (ζ.projection z).2) := by
  induction l with
  | nil => rfl
  | cons α l ih =>
    have e := ih hz.1
    change ζ.projection (retractionStep ζ lam h α (retractionRun ζ lam h l z)) = _
    rw [projection_retractionStep hh α hz.2, e]
    rfl

omit hsub hV in
theorem retractionRun_injOn {l : List ι} {z w : E} (hz : z ∈ retractionRunDomain ζ lam h l)
    (hw : w ∈ retractionRunDomain ζ lam h l) (hp : ζ.projection z = ζ.projection w)
    (hzw : retractionRun ζ lam h l z = retractionRun ζ lam h l w) : z = w := by
  induction l with
  | nil => exact hzw
  | cons α l ih =>
    refine ih hz.1 hw.1 (retractionStep_injOn hh α hz.2 hw.2 ?_ hzw)
    rw [projection_retractionRun hh hz.1, projection_retractionRun hh hw.1, hp]

omit hV in
theorem retractionRun_section (l : List ι) (t : unitInterval) (x : X) :
    ζ.sectionMap (t, x) ∈ retractionRunDomain ζ lam h l ∧
      retractionRun ζ lam h l (ζ.sectionMap (t, x)) =
        ζ.sectionMap (l.foldr (fun α s => min s (retractionTime lam α x)) t, x) := by
  induction l with
  | nil => exact ⟨mem_univ _, rfl⟩
  | cons α l ih =>
    have hs := retractionStep_section hsub hh α
      (l.foldr (fun α s => min s (retractionTime lam α x)) t) x
    refine ⟨⟨ih.1, ?_⟩, ?_⟩
    · change retractionRun ζ lam h l _ ∈ retractionDomain ζ lam h α
      rw [ih.2]; exact hs.1
    · change retractionStep ζ lam h α (retractionRun ζ lam h l _) = _
      rw [ih.2]; exact hs.2

omit hsub hV in
theorem retractionRun_of_time_zero {l : List ι} {z : E}
    (hz : z ∈ retractionRunDomain ζ lam h l) (h0 : (ζ.projection z).1 = 0) :
    retractionRun ζ lam h l z = z := by
  induction l with
  | nil => rfl
  | cons α l ih =>
    have e := ih hz.1
    change retractionStep ζ lam h α (retractionRun ζ lam h l z) = z
    have hd : z ∈ retractionDomain ζ lam h α := by
      have := hz.2
      rwa [mem_preimage, e] at this
    rw [e, retractionStep_of_time_zero hh α hd h0]

omit hsub hV in
theorem retractionRun_filter {x : X} (P : ι → Prop) [DecidablePred P]
    (hP : ∀ α, ¬ P α → x ∉ tsupport (lam α)) {z : E} (hzx : (ζ.projection z).2 = x)
    (G : Set E) (l : List ι) :
    (z ∈ retractionRunDomain ζ lam h l ↔ z ∈ retractionRunDomain ζ lam h (l.filter P)) ∧
      (z ∈ retractionRunDomain ζ lam h (l.filter P) →
        retractionRun ζ lam h l z = retractionRun ζ lam h (l.filter P) z ∧
          (z ∈ retractionStay ζ lam h G l ↔ z ∈ retractionStay ζ lam h G (l.filter P))) := by
  induction l with
  | nil => exact ⟨Iff.rfl, fun _ => ⟨rfl, Iff.rfl⟩⟩
  | cons α l ih =>
    by_cases hα : P α
    · rw [List.filter_cons_of_pos (by simpa using hα)]
      refine ⟨⟨fun hz => ?_, fun hz => ?_⟩, fun hz => ?_⟩
      · have h1 := ih.1.mp hz.1
        refine ⟨h1, ?_⟩
        have := hz.2
        rwa [mem_preimage, (ih.2 h1).1] at this
      · refine ⟨ih.1.mpr hz.1, ?_⟩
        rw [mem_preimage, (ih.2 hz.1).1]
        exact hz.2
      · have e := ih.2 hz.1
        have er : retractionRun ζ lam h (α :: l) z =
            retractionRun ζ lam h (α :: l.filter P) z :=
          congrArg (retractionStep ζ lam h α) e.1
        refine ⟨er, ?_⟩
        change z ∈ retractionStay ζ lam h G l ∧ retractionRun ζ lam h (α :: l) z ∈ G ↔
          z ∈ retractionStay ζ lam h G (l.filter P) ∧
            retractionRun ζ lam h (α :: l.filter P) z ∈ G
        rw [e.2, er]
    · rw [List.filter_cons_of_neg (by simpa using hα)]
      have hout : z ∈ retractionRunDomain ζ lam h l →
          (ζ.projection (retractionRun ζ lam h l z)).2 ∉ tsupport (lam α) := by
        intro hz
        rw [projection_retractionRun hh hz]
        change (ζ.projection z).2 ∉ _
        rw [hzx]
        exact hP α hα
      have hstep : z ∈ retractionRunDomain ζ lam h l →
          retractionRun ζ lam h (α :: l) z = retractionRun ζ lam h l z :=
        fun hz => ite_eq_right (hout hz)
      refine ⟨⟨fun hz => ih.1.mp hz.1, fun hz => ?_⟩, fun hz => ?_⟩
      · exact ⟨ih.1.mpr hz, fun hx => absurd hx (hout (ih.1.mpr hz))⟩
      · have e := ih.2 hz
        have hz' := ih.1.mpr hz
        refine ⟨(hstep hz').trans e.1, ?_⟩
        change z ∈ retractionStay ζ lam h G l ∧ retractionRun ζ lam h (α :: l) z ∈ G ↔ _
        rw [hstep hz', ← e.2]
        exact and_iff_left_of_imp retractionRun_mem_of_stay

omit hV in
theorem exists_retraction [LinearOrder ι] (hV : ∀ α, IsOpen (V α)) :
    ∃ (R : E → E) (D : Set E), IsOpen D ∧ ContinuousOn R D ∧
      (∀ a, ζ.sectionMap a ∈ D ∧ R (ζ.sectionMap a) = ζ.sectionMap (0, a.2)) ∧
      (∀ z ∈ D, ζ.projection (R z) = (0, (ζ.projection z).2)) ∧
      (∀ z ∈ D, (ζ.projection z).1 = 0 → R z = z) ∧
      (∀ z ∈ D, ∀ w ∈ D, ζ.projection z = ζ.projection w → R z = R w → z = w) ∧
      ∀ {Q : Type v} (G : Set E) (q : E → Q) (C : Set X), IsOpen G →
        (∀ α, ∀ x ∈ C, x ∈ tsupport (lam α) → ∀ z ∈ (h α).source, ∀ w ∈ (h α).source,
          (ζ.projection z).2 = x → (ζ.projection w).2 = x → z ∈ G → w ∈ G →
          (h α z).2 = (h α w).2 → q z = q w) →
        ∃ W : Set E, IsOpen W ∧ W ⊆ D ∧
          (∀ t, ∀ x ∈ C, (∀ s, ζ.sectionMap (s, x) ∈ G) → ζ.sectionMap (t, x) ∈ W) ∧
          ∀ z ∈ W, (ζ.projection z).2 ∈ C → z ∈ G ∧ R z ∈ G ∧ q (R z) = q z := by
  classical
  have hlf : LocallyFinite fun α => tsupport (lam α) := lam.locallyFinite.closure
  have hfin : ∀ x, {α | x ∈ tsupport (lam α)}.Finite := fun x => hlf.point_finite x
  let S : X → Finset ι := fun x => (hfin x).toFinset
  have hmemS : ∀ x α, α ∈ S x ↔ x ∈ tsupport (lam α) := fun x α => (hfin x).mem_toFinset
  let l : X → List ι := fun x => (S x).sort (· ≤ ·)
  let R : E → E := fun z => retractionRun ζ lam h (l (ζ.projection z).2) z
  let D : Set E := {z | z ∈ retractionRunDomain ζ lam h (l (ζ.projection z).2)}
  have hp2 : Continuous fun z => (ζ.projection z).2 := continuous_snd.comp ζ.projection.continuous
  have hloc : ∀ x : X, ∃ (O : Set X) (T : Finset ι), IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, S y ⊆ T := by
    intro x
    obtain ⟨t, ht, hfinite⟩ := hlf x
    obtain ⟨O, hOt, hO, hxO⟩ := mem_nhds_iff.mp ht
    refine ⟨O, hfinite.toFinset, hO, hxO, fun y hy α hα => hfinite.mem_toFinset.mpr ?_⟩
    exact ⟨y, (hmemS y α).mp hα, hOt hy⟩
  have hfilter : ∀ (T : Finset ι) (x : X), S x ⊆ T →
      (T.sort (· ≤ ·)).filter (· ∈ S x) = l x := by
    intro T x hT
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((T.pairwise_sort (· ≤ ·)).filter _)
      ((S x).pairwise_sort (· ≤ ·)) ?_
    refine (List.perm_ext_iff_of_nodup ((T.sort_nodup (· ≤ ·)).filter _)
      ((S x).sort_nodup (· ≤ ·))).mpr fun α => ?_
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact and_iff_right_of_imp fun hα => hT hα
  have hchange : ∀ (T : Finset ι) (G : Set E) (z : E), S (ζ.projection z).2 ⊆ T →
      (z ∈ retractionRunDomain ζ lam h (T.sort (· ≤ ·)) ↔ z ∈ D) ∧
      (z ∈ D → retractionRun ζ lam h (T.sort (· ≤ ·)) z = R z ∧
        (z ∈ retractionStay ζ lam h G (T.sort (· ≤ ·)) ↔
          z ∈ retractionStay ζ lam h G (l (ζ.projection z).2))) := by
    intro T G z hT
    have key := retractionRun_filter hh (lam := lam) (x := (ζ.projection z).2)
      (· ∈ S (ζ.projection z).2) (fun α hα hx => hα ((hmemS _ _).mpr hx)) rfl G (T.sort (· ≤ ·))
    rw [hfilter T _ hT] at key
    exact ⟨key.1, key.2⟩
  have hR : ∀ z₀ ∈ D, ∃ (O : Set E) (T : Finset ι), IsOpen O ∧ z₀ ∈ O ∧ O ⊆ D ∧
      EqOn R (retractionRun ζ lam h (T.sort (· ≤ ·))) O ∧
      O ⊆ retractionRunDomain ζ lam h (T.sort (· ≤ ·)) := by
    intro z₀ hz₀
    obtain ⟨O, T, hO, hxO, hOT⟩ := hloc (ζ.projection z₀).2
    have hopen := (isOpen_retractionRunDomain_and_continuousOn hsub hV hh (T.sort (· ≤ ·))).1
    refine ⟨retractionRunDomain ζ lam h (T.sort (· ≤ ·)) ∩ {z | (ζ.projection z).2 ∈ O}, T,
      hopen.inter (hO.preimage hp2), ⟨((hchange T ∅ z₀ (hOT _ hxO)).1).mpr hz₀, hxO⟩,
      fun z hz => ((hchange T ∅ z (hOT _ hz.2)).1).mp hz.1, fun z hz => ?_, inter_subset_left⟩
    exact ((hchange T ∅ z (hOT _ hz.2)).2 (((hchange T ∅ z (hOT _ hz.2)).1).mp hz.1)).1.symm
  have hDo : IsOpen D := isOpen_iff_forall_mem_open.mpr fun z hz => by
    obtain ⟨O, T, hO, hzO, hOD, -, -⟩ := hR z hz
    exact ⟨O, hOD, hO, hzO⟩
  have hRc : ContinuousOn R D := by
    refine continuousOn_of_forall_continuousAt fun z hz => ?_
    obtain ⟨O, T, hO, hzO, -, heq, hOd⟩ := hR z hz
    have hc := (isOpen_retractionRunDomain_and_continuousOn hsub hV hh (T.sort (· ≤ ·))).2
    exact (hc.mono hOd).continuousAt (hO.mem_nhds hzO) |>.congr
      (heq.symm.eventuallyEq_of_mem (hO.mem_nhds hzO))
  have htime : ∀ (x : X) (t : unitInterval),
      (l x).foldr (fun α s => min s (retractionTime lam α x)) t = 0 := by
    intro x t
    obtain ⟨α, hα⟩ := lam.eventuallyEq_one' x (mem_univ _)
    have h1 : lam α x = 1 := hα.self_of_nhds
    have hαl : α ∈ l x := (Finset.mem_sort _).mpr ((hmemS x α).mpr
      (subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)))
    have h0 : retractionTime lam α x = 0 :=
      Subtype.ext (show 1 - lam α x = 0 by rw [h1, sub_self])
    have key : ∀ (m : List ι), α ∈ m →
        m.foldr (fun α s => min s (retractionTime lam α x)) t ≤ 0 := by
      intro m
      induction m with
      | nil => simp
      | cons β m ih =>
        intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (min_le_right _ _).trans h0.le
        · exact (min_le_left _ _).trans (ih hm)
    exact le_antisymm (key _ hαl) (unitInterval.nonneg _)
  have hsec : ∀ a, ζ.sectionMap a ∈ D ∧ R (ζ.sectionMap a) = ζ.sectionMap (0, a.2) := by
    rintro ⟨t, x⟩
    have hps : (ζ.projection (ζ.sectionMap (t, x))).2 = x :=
      congrArg Prod.snd (ζ.projection_section _)
    have hs := retractionRun_section hsub hh (l x) t x
    refine ⟨?_, ?_⟩
    · change _ ∈ retractionRunDomain ζ lam h (l _)
      rw [hps]; exact hs.1
    · change retractionRun ζ lam h (l _) _ = _
      rw [hps, hs.2, htime]
  refine ⟨R, D, hDo, hRc, hsec, fun z hz => ?_, fun z hz h0 => ?_, fun z hz w hw hp hzw => ?_,
    fun {Q} G q C hG hq => ?_⟩
  · change ζ.projection (retractionRun ζ lam h _ z) = _
    rw [projection_retractionRun hh hz, htime]
  · exact retractionRun_of_time_zero hh hz h0
  · have e : l (ζ.projection z).2 = l (ζ.projection w).2 := by rw [hp]
    have hw' : w ∈ retractionRunDomain ζ lam h (l (ζ.projection z).2) := by rw [e]; exact hw
    refine retractionRun_injOn hh hz hw' hp ?_
    change R z = retractionRun ζ lam h (l (ζ.projection z).2) w
    rw [e]; exact hzw
  · have hstay : ∀ (m : List ι) (z : E), z ∈ retractionRunDomain ζ lam h m →
        z ∈ retractionStay ζ lam h G m → (ζ.projection z).2 ∈ C →
        (∀ α ∈ m, (ζ.projection z).2 ∈ tsupport (lam α)) →
        z ∈ G ∧ retractionRun ζ lam h m z ∈ G ∧ q (retractionRun ζ lam h m z) = q z := by
      intro m z
      induction m with
      | nil => exact fun _ hz _ _ => ⟨hz, hz, rfl⟩
      | cons α m ih =>
        intro hd hs hC hm
        have hx := hm α List.mem_cons_self
        have ih' := ih hd.1 hs.1 hC fun β hβ => hm β (List.mem_cons_of_mem _ hβ)
        refine ⟨ih'.1, hs.2, ?_⟩
        rw [← ih'.2.2]
        set w := retractionRun ζ lam h m z with hw
        have hwx : (ζ.projection w).2 = (ζ.projection z).2 := by
          rw [hw, projection_retractionRun hh hd.1]
        have hwd : w ∈ retractionDomain ζ lam h α := hd.2
        have hwx' : (ζ.projection w).2 ∈ tsupport (lam α) := hwx ▸ hx
        have ht := (hwd hwx').2
        have es : retractionStep ζ lam h α w = (h α).symm (retractionPoint ζ lam h α w) :=
          ite_eq_left hwx'
        have hsG : retractionStep ζ lam h α w ∈ G := hs.2
        change q (retractionStep ζ lam h α w) = q w
        have hss : retractionStep ζ lam h α w ∈ (h α).source := es ▸ (h α).map_target ht
        refine hq α _ hC hx _ hss w (hwd hwx').1 ?_ hwx hsG ih'.2.1 ?_
        · rw [projection_retractionStep hh α hwd]; exact hwx
        · rw [es, (h α).right_inv ht]; rfl
    have hW : ∀ z₀, z₀ ∈ D → z₀ ∈ retractionStay ζ lam h G (l (ζ.projection z₀).2) →
        ∃ O : Set E, IsOpen O ∧ z₀ ∈ O ∧ O ⊆ {z | z ∈ D ∧
          z ∈ retractionStay ζ lam h G (l (ζ.projection z).2)} := by
      intro z₀ hz₀ hs₀
      obtain ⟨O, T, hO, hxO, hOT⟩ := hloc (ζ.projection z₀).2
      have hopen := isOpen_retractionStay_inter hsub hV hh hG (T.sort (· ≤ ·))
      refine ⟨(retractionRunDomain ζ lam h (T.sort (· ≤ ·)) ∩
        retractionStay ζ lam h G (T.sort (· ≤ ·))) ∩ {z | (ζ.projection z).2 ∈ O},
        hopen.inter (hO.preimage hp2), ⟨⟨?_, ?_⟩, hxO⟩, fun z hz => ?_⟩
      · exact ((hchange T G z₀ (hOT _ hxO)).1).mpr hz₀
      · exact (((hchange T G z₀ (hOT _ hxO)).2 hz₀).2).mpr hs₀
      · have hzD := ((hchange T G z (hOT _ hz.2)).1).mp hz.1.1
        exact ⟨hzD, (((hchange T G z (hOT _ hz.2)).2 hzD).2).mp hz.1.2⟩
    refine ⟨{z | z ∈ D ∧ z ∈ retractionStay ζ lam h G (l (ζ.projection z).2)}, ?_,
      fun z hz => hz.1, fun t x hx hs => ?_, fun z hz hC => ?_⟩
    · refine isOpen_iff_forall_mem_open.mpr fun z hz => ?_
      obtain ⟨O, hO, hzO, hOW⟩ := hW z hz.1 hz.2
      exact ⟨O, hOW, hO, hzO⟩
    · have hps : (ζ.projection (ζ.sectionMap (t, x))).2 = x :=
        congrArg Prod.snd (ζ.projection_section _)
      refine ⟨(hsec _).1, ?_⟩
      rw [hps]
      have key : ∀ m : List ι, ζ.sectionMap (t, x) ∈ retractionStay ζ lam h G m := by
        intro m
        induction m with
        | nil => exact hs t
        | cons α m ih =>
          refine ⟨ih, ?_⟩
          rw [mem_preimage, (retractionRun_section hsub hh (α :: m) t x).2]
          exact hs _
      exact key _
    · refine hstay _ z hz.1 hz.2 hC fun α hα => ?_
      exact (hmemS _ _).mp ((Finset.mem_sort _).mp hα)

end Retraction

end Novikov.TopologicalMicrobundle
