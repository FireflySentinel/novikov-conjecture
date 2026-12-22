module

public import Novikov.Microbundle.NormalIsotopy
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

noncomputable section

open Set Topology Function Filter
namespace Novikov

open TopologicalMicrobundle

universe u

variable {Y : Type u} [TopologicalSpace Y] {m k : ℕ} {J : Type u} [TopologicalSpace J]
    [DiscreteTopology J] {Q : Set Y} {ε : Q → J × (Fin m → ℝ)} (hε : IsOpenEmbedding ε)

def concordanceTotal (ε : Q → J × (Fin m → ℝ)) (ν : NormalMicrobundle Q k) :
    Set (unitInterval × Y × Q) :=
  {w | ∃ h : w.2.1 ∈ ν.total, (ε (ν.bundle.projection ⟨w.2.1, h⟩)).1 = (ε w.2.2).1 ∧
    ((ε w.2.2).1, (w.1 : ℝ) • (ε (ν.bundle.projection ⟨w.2.1, h⟩)).2 +
      (1 - (w.1 : ℝ)) • (ε w.2.2).2) ∈ range ε}

variable (ν : NormalMicrobundle Q k)

def concordanceValue (w : concordanceTotal ε ν) : J × (Fin m → ℝ) :=
  ((ε w.1.2.2).1, (w.1.1 : ℝ) • (ε (ν.bundle.projection ⟨w.1.2.1, w.2.choose⟩)).2 +
    (1 - (w.1.1 : ℝ)) • (ε w.1.2.2).2)

omit [DiscreteTopology J] in
include hε in
theorem continuous_concordanceValue : Continuous (concordanceValue (ε := ε) ν) := by
  have h1 : Continuous fun w : concordanceTotal ε ν => w.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have h2 : Continuous fun w : concordanceTotal ε ν =>
      ν.bundle.projection ⟨w.1.2.1, w.2.choose⟩ :=
    ν.bundle.projection.continuous.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
  have ht : Continuous fun w : concordanceTotal ε ν => (w.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  exact (continuous_fst.comp (hε.continuous.comp h1)).prodMk
    ((ht.smul (continuous_snd.comp (hε.continuous.comp h2))).add
      ((continuous_const.sub ht).smul (continuous_snd.comp (hε.continuous.comp h1))))

def concordanceBase (w : concordanceTotal ε ν) : unitInterval × Q :=
  (w.1.1, (show ∃ q, ε q = concordanceValue ν w from w.2.choose_spec.2).choose)

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem apply_concordanceBase (w : concordanceTotal ε ν) :
    ε (concordanceBase ν w).2 = concordanceValue ν w :=
  (show ∃ q, ε q = concordanceValue ν w from w.2.choose_spec.2).choose_spec

omit [DiscreteTopology J] in
include hε in
theorem continuous_concordanceBase : Continuous (concordanceBase (ε := ε) ν) := by
  refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
  rw [hε.isInducing.continuous_iff]
  exact (continuous_concordanceValue hε ν).congr fun w => (apply_concordanceBase ν w).symm

omit [TopologicalSpace J] [DiscreteTopology J] in
theorem mem_concordanceTotal_diagonal (t : unitInterval) (x : Q) :
    (t, x.1, x) ∈ concordanceTotal ε ν := by
  have h : x.1 ∈ ν.total := ν.subset_total x.2
  have e : ν.bundle.projection ⟨x.1, h⟩ = x := Subtype.ext
    ((ν.proj_eq h).symm.trans (ν.proj_self x.2))
  refine ⟨h, by rw [e], ?_⟩
  rw [e, ← add_smul, add_sub_cancel, one_smul]
  exact ⟨x, rfl⟩

def concordanceSection (a : unitInterval × Q) : concordanceTotal ε ν :=
  ⟨(a.1, a.2.1, a.2), mem_concordanceTotal_diagonal ν a.1 a.2⟩

theorem projection_self (x : Q) (h : x.1 ∈ ν.total) : ν.bundle.projection ⟨x.1, h⟩ = x :=
  Subtype.ext ((ν.proj_eq h).symm.trans (ν.proj_self x.2))

omit [DiscreteTopology J] in
include hε in
theorem concordanceBase_section (a : unitInterval × Q) :
    concordanceBase (ε := ε) ν (concordanceSection ν a) = a := by
  refine Prod.ext rfl (hε.injective ?_)
  rw [apply_concordanceBase ν (concordanceSection (ε := ε) ν a)]
  refine Prod.ext rfl ?_
  have e := projection_self ν a.2 (ν.subset_total a.2.2)
  change (a.1 : ℝ) • (ε (ν.bundle.projection ⟨a.2.1, ν.subset_total a.2.2⟩)).2 +
    (1 - (a.1 : ℝ)) • (ε a.2).2 = (ε a.2).2
  rw [e, ← add_smul, add_sub_cancel, one_smul]

def concordanceMicrobundle : TopologicalMicrobundle (unitInterval × Q) (concordanceTotal ε ν)
    (Fin (k + m) → ℝ) where
  sectionMap := ⟨concordanceSection ν, Continuous.subtype_mk (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).prodMk continuous_snd)) _⟩
  projection := ⟨concordanceBase ν, continuous_concordanceBase hε ν⟩
  projection_section := concordanceBase_section hε ν
  localCoordinates x₀ := by
    classical
    obtain ⟨κ, hκ, hκt, hκp, hκs⟩ := ν.exists_chart x₀.2.2
    have : Nonempty Q := ⟨x₀.2⟩
    let εp := hε.toOpenPartialHomeomorph ε
    have hεs : ∀ q, εp.symm (ε q) = q := fun q => hε.toOpenPartialHomeomorph_left_inv _
    have hεr : ∀ z ∈ range ε, ε (εp.symm z) = z := by
      rintro _ ⟨q, rfl⟩; rw [hεs]
    have hεc : ContinuousOn εp.symm (range ε) := by
      have h := εp.continuousOn_symm
      rwa [show εp.target = range ε by simp [εp]] at h
    let α := Homeomorph.symm (NormalMicrobundle.appendHomeomorph k m)
    let source : Set (concordanceTotal ε ν) := {w | w.1.2.1 ∈ κ.source}
    let va : (unitInterval × Q) × (Fin (k + m) → ℝ) → J × (Fin m → ℝ) := fun z =>
      ((ε z.1.2).1, (ε z.1.2).2 - (1 - (z.1.1 : ℝ)) • (α z.2).2)
    let vb : (unitInterval × Q) × (Fin (k + m) → ℝ) → J × (Fin m → ℝ) := fun z =>
      ((ε z.1.2).1, (ε z.1.2).2 + (z.1.1 : ℝ) • (α z.2).2)
    let pa : (unitInterval × Q) × (Fin (k + m) → ℝ) → Q × (Fin k → ℝ) := fun z =>
      (εp.symm (va z), (α z.2).1)
    let target : Set ((unitInterval × Q) × (Fin (k + m) → ℝ)) :=
      {z | va z ∈ range ε ∧ vb z ∈ range ε ∧ pa z ∈ κ.target}
    have htc : Continuous fun z : (unitInterval × Q) × (Fin (k + m) → ℝ) => (z.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hec : Continuous fun z : (unitInterval × Q) × (Fin (k + m) → ℝ) => ε z.1.2 :=
      hε.continuous.comp (continuous_snd.comp continuous_fst)
    have hαc : Continuous fun z : (unitInterval × Q) × (Fin (k + m) → ℝ) => α z.2 :=
      α.continuous.comp continuous_snd
    have hvac : Continuous va := (continuous_fst.comp hec).prodMk
      ((continuous_snd.comp hec).sub ((continuous_const.sub htc).smul
        (continuous_snd.comp hαc)))
    have hvbc : Continuous vb := (continuous_fst.comp hec).prodMk
      ((continuous_snd.comp hec).add (htc.smul (continuous_snd.comp hαc)))
    have hpac : ContinuousOn pa (va ⁻¹' range ε) :=
      (hεc.comp hvac.continuousOn fun _ h => h).prodMk
        (continuous_fst.comp hαc).continuousOn
    have htarget : IsOpen target := by
      have o₁ : IsOpen (va ⁻¹' range ε) := hε.isOpen_range.preimage hvac
      have o₂ : IsOpen (vb ⁻¹' range ε) := hε.isOpen_range.preimage hvbc
      have o₃ := hpac.isOpen_inter_preimage o₁ κ.open_target
      have e : target = (va ⁻¹' range ε ∩ pa ⁻¹' κ.target) ∩ vb ⁻¹' range ε := by
        ext z; exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
      rw [e]; exact o₃.inter o₂
    let fw : concordanceTotal ε ν → (unitInterval × Q) × (Fin (k + m) → ℝ) := fun w =>
      (concordanceBase ν w, α.symm ((κ w.1.2.1).2,
        (ε w.1.2.2).2 - (ε (ν.bundle.projection ⟨w.1.2.1, w.2.choose⟩)).2))
    have hκπ : ∀ w : concordanceTotal ε ν, w ∈ source →
        (κ w.1.2.1).1 = ν.bundle.projection ⟨w.1.2.1, w.2.choose⟩ := fun w hw =>
      Subtype.ext ((hκp _ hw).trans (ν.proj_eq _))
    have hfw : ∀ w ∈ source, va (fw w) = ε (κ w.1.2.1).1 ∧ vb (fw w) = ε w.1.2.2 := by
      intro w hw
      have hcls : (ε (ν.bundle.projection ⟨w.1.2.1, w.2.choose⟩)).1 = (ε w.1.2.2).1 :=
        w.2.choose_spec.1
      have hb := apply_concordanceBase ν w
      rw [hκπ w hw]
      refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
      · change (ε (concordanceBase ν w).2).1 = _
        rw [hb, hcls]; rfl
      · change (ε (concordanceBase ν w).2).2 - (1 - (w.1.1 : ℝ)) • (α (fw w).2).2 = _
        rw [hb, show α (fw w).2 = _ from α.apply_symm_apply _]
        change (w.1.1 : ℝ) • _ + (1 - (w.1.1 : ℝ)) • _ - (1 - (w.1.1 : ℝ)) • (_ - _) = _
        module
      · change (ε (concordanceBase ν w).2).1 = _
        rw [hb]; rfl
      · change (ε (concordanceBase ν w).2).2 + (w.1.1 : ℝ) • (α (fw w).2).2 = _
        rw [hb, show α (fw w).2 = _ from α.apply_symm_apply _]
        change (w.1.1 : ℝ) • _ + (1 - (w.1.1 : ℝ)) • _ + (w.1.1 : ℝ) • (_ - _) = _
        module
    have hfwt : ∀ w ∈ source, fw w ∈ target := by
      intro w hw
      obtain ⟨h₁, h₂⟩ := hfw w hw
      refine ⟨h₁ ▸ mem_range_self _, h₂ ▸ mem_range_self _, ?_⟩
      have e : pa (fw w) = κ w.1.2.1 := by
        refine Prod.ext ?_ ?_
        · change εp.symm (va (fw w)) = _
          rw [h₁, hεs]
        · change (α (fw w).2).1 = _
          rw [show α (fw w).2 = _ from α.apply_symm_apply _]
      rw [e]; exact κ.map_source hw
    have hbk : ∀ z ∈ target, (z.1.1, κ.symm (pa z), εp.symm (vb z)) ∈ concordanceTotal ε ν ∧
        ∀ h : κ.symm (pa z) ∈ ν.total, ν.bundle.projection ⟨_, h⟩ = εp.symm (va z) := by
      intro z hz
      have hs : κ.symm (pa z) ∈ κ.source := κ.map_target hz.2.2
      have ht := hκt hs
      have hπ : ∀ h : κ.symm (pa z) ∈ ν.total, ν.bundle.projection ⟨_, h⟩ = εp.symm (va z) := by
        intro h
        refine Subtype.ext ?_
        have e := hκp _ hs
        rw [κ.right_inv hz.2.2] at e
        exact (ν.proj_eq h).symm.trans e.symm
      have ha := hεr _ hz.1
      have hb := hεr _ hz.2.1
      refine ⟨⟨ht, ?_, ?_⟩, hπ⟩
      · change (ε (ν.bundle.projection ⟨_, ht⟩)).1 = (ε (εp.symm (vb z))).1
        rw [hπ ht, ha, hb]
      · change ((ε (εp.symm (vb z))).1, (z.1.1 : ℝ) • (ε (ν.bundle.projection ⟨_, ht⟩)).2 +
          (1 - (z.1.1 : ℝ)) • (ε (εp.symm (vb z))).2) ∈ range ε
        rw [hπ ht, ha, hb]
        have e : ((vb z).1, (z.1.1 : ℝ) • (va z).2 + (1 - (z.1.1 : ℝ)) • (vb z).2) =
            ε z.1.2 := by
          refine Prod.ext rfl ?_
          change (z.1.1 : ℝ) • ((ε z.1.2).2 - (1 - (z.1.1 : ℝ)) • (α z.2).2) +
            (1 - (z.1.1 : ℝ)) • ((ε z.1.2).2 + (z.1.1 : ℝ) • (α z.2).2) = (ε z.1.2).2
          module
        rw [e]; exact mem_range_self _
    let bw : (unitInterval × Q) × (Fin (k + m) → ℝ) → concordanceTotal ε ν := fun z =>
      if h : (z.1.1, κ.symm (pa z), εp.symm (vb z)) ∈ concordanceTotal ε ν then ⟨_, h⟩
      else concordanceSection ν z.1
    have hbw : ∀ z ∈ target, (bw z).1 = (z.1.1, κ.symm (pa z), εp.symm (vb z)) := fun z hz => by
      simp only [bw, dite_eq_left (hbk z hz).1]
    have hbws : ∀ z ∈ target, bw z ∈ source := fun z hz => by
      change (bw z).1.2.1 ∈ κ.source
      rw [hbw z hz]; exact κ.map_target hz.2.2
    let pe : PartialEquiv (concordanceTotal ε ν) ((unitInterval × Q) × (Fin (k + m) → ℝ)) :=
      { toFun := fw
        invFun := bw
        source := source
        target := target
        map_source' := hfwt
        map_target' := hbws
        left_inv' := fun w hw => by
          obtain ⟨h₁, h₂⟩ := hfw w hw
          refine Subtype.ext ((hbw _ (hfwt w hw)).trans (Prod.ext rfl (Prod.ext ?_ ?_)))
          · have e : pa (fw w) = κ w.1.2.1 := by
              refine Prod.ext ?_ ?_
              · change εp.symm (va (fw w)) = _
                rw [h₁, hεs]
              · change (α (fw w).2).1 = _
                rw [show α (fw w).2 = _ from α.apply_symm_apply _]
            change κ.symm (pa (fw w)) = _
            rw [e, κ.left_inv hw]
          · change εp.symm (vb (fw w)) = _
            rw [h₂, hεs]
        right_inv' := fun z hz => by
          have hm := hbws z hz
          have e := hbw z hz
          have ha := hεr _ hz.1
          have hb := hεr _ hz.2.1
          have hκe : κ (bw z).1.2.1 = pa z := by rw [e]; exact κ.right_inv hz.2.2
          have hπ : ν.bundle.projection ⟨(bw z).1.2.1, (bw z).2.choose⟩ = εp.symm (va z) := by
            refine Subtype.ext ?_
            rw [← hκπ _ hm, hκe]
          have hq : (bw z).1.2.2 = εp.symm (vb z) := by rw [e]
          have ht : (bw z).1.1 = z.1.1 := by rw [e]
          refine Prod.ext (Prod.ext ht (hε.injective ?_)) ?_
          · change ε (concordanceBase ν (bw z)).2 = ε z.1.2
            rw [apply_concordanceBase ν (bw z)]
            unfold concordanceValue
            rw [hπ, hq, ha, hb, ht]
            refine Prod.ext rfl ?_
            change (z.1.1 : ℝ) • ((ε z.1.2).2 - (1 - (z.1.1 : ℝ)) • (α z.2).2) +
              (1 - (z.1.1 : ℝ)) • ((ε z.1.2).2 + (z.1.1 : ℝ) • (α z.2).2) = (ε z.1.2).2
            module
          · change α.symm ((κ (bw z).1.2.1).2, _ - _) = z.2
            rw [hκe, hπ, hq, ha, hb]
            refine α.symm_apply_eq.mpr (Prod.ext rfl ?_)
            change (ε z.1.2).2 + (z.1.1 : ℝ) • (α z.2).2 -
              ((ε z.1.2).2 - (1 - (z.1.1 : ℝ)) • (α z.2).2) = (α z.2).2
            module }
    have hsrc : IsOpen source := κ.open_source.preimage
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    have hfwc : ContinuousOn fw source := by
      refine (continuous_concordanceBase hε ν).continuousOn.prodMk
        (α.symm.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_))
      · exact continuous_snd.comp_continuousOn (κ.continuousOn.comp
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
          fun _ h => h)
      · have h1 : Continuous fun w : concordanceTotal ε ν => w.1.2.2 :=
          continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
        have h2 : Continuous fun w : concordanceTotal ε ν =>
            ν.bundle.projection ⟨w.1.2.1, w.2.choose⟩ :=
          ν.bundle.projection.continuous.comp
            ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
        exact ((continuous_snd.comp (hε.continuous.comp h1)).sub
          (continuous_snd.comp (hε.continuous.comp h2))).continuousOn
    have hbwc : ContinuousOn bw target := by
      rw [IsInducing.subtypeVal.continuousOn_iff]
      refine ContinuousOn.congr ?_ hbw
      exact (continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((κ.continuousOn_symm.comp (hpac.mono fun _ h => h.1) fun _ h => h.2.2).prodMk
          (hεc.comp hvbc.continuousOn fun _ h => h.2.1))
    let Φ : OpenPartialHomeomorph (concordanceTotal ε ν)
        ((unitInterval × Q) × (Fin (k + m) → ℝ)) :=
      { toPartialEquiv := pe
        open_source := hsrc
        open_target := htarget
        continuousOn_toFun := hfwc
        continuousOn_invFun := hbwc }
    refine ⟨Φ, hκ, fun z _ => rfl, fun a ha => ?_⟩
    change fw (concordanceSection ν a) = (a, 0)
    refine Prod.ext (concordanceBase_section hε ν a) ?_
    have e := projection_self ν a.2 (ν.subset_total a.2.2)
    change α.symm ((κ a.2.1).2,
      (ε a.2).2 - (ε (ν.bundle.projection ⟨a.2.1, ν.subset_total a.2.2⟩)).2) = 0
    rw [hκs a.2 ha, e, sub_self]
    exact NormalMicrobundle.appendHomeomorph_zero k m

theorem NormalMicrobundle.stabilize_proj (ν : NormalMicrobundle Q k) (s : ℕ)
    {z : Y × (Fin s → ℝ)} (h : z ∈ (ν.stabilize s).total) :
    (ν.stabilize s).proj z = (ν.proj z.1, 0) := by
  rw [(ν.stabilize s).proj_eq h, ν.proj_eq h.1]
  rfl

theorem exists_isotopy_of_charted [TopologicalSpace.MetrizableSpace Y]
    (hQ : IsLocallyClosed Q) (hε : IsOpenEmbedding ε) (ξ₀ ξ₁ : NormalMicrobundle Q k)
    {C : Set Y} (hC : IsClosed ((Subtype.val : Q → Y) ⁻¹' C)) (hξ : ξ₀.AgreeNear ξ₁ C)
    (hCQ : C ⊆ Q) :
    ∃ φ : AmbientIsotopy (Q ×ˢ ({0} : Set (Fin m → ℝ))) (C ×ˢ ({0} : Set (Fin m → ℝ))),
      φ.Carries (ξ₀.stabilize m) (ξ₁.stabilize m) (Q ×ˢ {0}) := by
  classical
  by_cases hQe : Q = ∅
  · have hX : Q ×ˢ ({0} : Set (Fin m → ℝ)) = ∅ := by rw [hQe, empty_prod]
    refine ⟨⟨∅, isOpen_empty, hX.subset, fun _ z => z, ?_, fun _ _ => rfl, fun _ _ _ => rfl,
      univ, isOpen_univ, subset_univ _, fun _ _ _ _ => rfl⟩, ∅, isOpen_empty, hX.subset,
      Subset.rfl, empty_subset _, fun z hz => hz.elim⟩
    have : IsEmpty (unitInterval × (∅ : Set (Y × (Fin m → ℝ)))) := ⟨fun w => w.2.2⟩
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_of_discreteTopology) (Function.injective_of_subsingleton _)
      fun U _ => by
        have hU : U = ∅ := Set.eq_empty_of_isEmpty U
        rw [hU, image_empty]; exact isOpen_empty
  have hQne : Q.Nonempty := nonempty_iff_ne_empty.mpr hQe
  obtain ⟨G, hG, hCG, hG₀, hG₁, hGp⟩ := (ξ₀.agreeNear_iff ξ₁ C).mp hξ
  let ζ₀ := concordanceMicrobundle hε ξ₀
  let ζ₁ := concordanceMicrobundle hε ξ₁
  have hπG : ∀ (y : Y) (hy : y ∈ G) (h₀ : y ∈ ξ₀.total) (h₁ : y ∈ ξ₁.total),
      ξ₀.bundle.projection ⟨y, h₀⟩ = ξ₁.bundle.projection ⟨y, h₁⟩ := fun y hy h₀ h₁ =>
    Subtype.ext ((ξ₀.proj_eq h₀).symm.trans ((hGp y hy).trans (ξ₁.proj_eq h₁)))
  have h01 : ∀ w : unitInterval × Y × Q, w.2.1 ∈ G →
      (w ∈ concordanceTotal ε ξ₀ ↔ w ∈ concordanceTotal ε ξ₁) := by
    intro w hw
    have e := hπG _ hw (hG₀ hw) (hG₁ hw)
    constructor
    · rintro ⟨_, h⟩; exact ⟨hG₁ hw, by rwa [← e]⟩
    · rintro ⟨_, h⟩; exact ⟨hG₀ hw, by rwa [e]⟩
  have hbase : ∀ (w₀ : concordanceTotal ε ξ₀) (w₁ : concordanceTotal ε ξ₁), w₀.1 = w₁.1 →
      w₀.1.2.1 ∈ G → ζ₀.projection w₀ = ζ₁.projection w₁ := by
    intro w₀ w₁ e hw
    refine Prod.ext (show w₀.1.1 = w₁.1.1 by rw [e]) (hε.injective ?_)
    change ε (concordanceBase ξ₀ w₀).2 = ε (concordanceBase ξ₁ w₁).2
    rw [apply_concordanceBase ξ₀ w₀, apply_concordanceBase ξ₁ w₁]
    obtain ⟨w, h₀'⟩ := w₀
    obtain ⟨w', h₁'⟩ := w₁
    subst e
    have eπ := hπG _ hw h₀'.choose h₁'.choose
    unfold concordanceValue
    change ((ε w.2.2).1, (w.1 : ℝ) • (ε (ξ₀.bundle.projection ⟨w.2.1, _⟩)).2 + _) = _
    rw [eπ]
  have he₀ : IsEmpty (ζ₀.projection ⁻¹' (univ ×ˢ (∅ : Set Q))) := ⟨fun w => w.2.2⟩
  have he₁ : IsEmpty ((ζ₀.comap (zeroSlice Q)).cylinder.projection ⁻¹' (univ ×ˢ (∅ : Set Q))) :=
    ⟨fun w => w.2.2⟩
  let f'₀ : MicroIsomorphism (ζ₀.restrict (univ ×ˢ (∅ : Set Q)))
      ((ζ₀.comap (zeroSlice Q)).cylinder.restrict (univ ×ˢ (∅ : Set Q))) :=
    ⟨Homeomorph.empty.toOpenPartialHomeomorph, fun a => (a.2.2).elim, fun a => (a.2.2).elim,
      fun z => isEmptyElim z⟩
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨f₀, hf₀z, -⟩ := microbundle_homotopy_relative ζ₀ isClosed_empty isOpen_empty
    Subset.rfl f'₀ (fun z => isEmptyElim z)
  let C' : Set Q := Subtype.val ⁻¹' C
  let U : Set Q := Subtype.val ⁻¹' G
  have hU : IsOpen U := hG.preimage continuous_subtype_val
  have hCU : C' ⊆ U := fun q hq => hCG hq
  let Z₀ := {a : Q × concordanceTotal ε ξ₀ // zeroSlice Q a.1 = ζ₀.projection a.2}
  let Z₁ := {a : Q × concordanceTotal ε ξ₁ // zeroSlice Q a.1 = ζ₁.projection a.2}
  let S₁ := ζ₁.projection ⁻¹' (univ ×ˢ U)
  let T₁ := (ζ₁.comap (zeroSlice Q)).cylinder.projection ⁻¹' (univ ×ˢ U)
  let P₀ : Set (unitInterval × Z₀) := {a | a.2.1.2.1.2.1 ∈ G}
  let toP : (z : S₁) → z.1.1.2.1 ∈ G → concordanceTotal ε ξ₀ := fun z h =>
    ⟨z.1.1, (h01 _ h).mpr z.1.2⟩
  let src : Set S₁ := {z | ∃ h : z.1.1.2.1 ∈ G, toP z h ∈ f₀.map.source ∧
    (f₀.map (toP z h)).2.1.2.1.2.1 ∈ G}
  have key : ∀ (z : S₁) (h : z.1.1.2.1 ∈ G), toP z h ∈ f₀.map.source →
      ∀ h' : (f₀.map (toP z h)).2.1.2.1.2.1 ∈ G,
      ∃ a : Z₁, a.1.1 = (f₀.map (toP z h)).2.1.1 ∧
        a.1.2.1 = (f₀.map (toP z h)).2.1.2.1 ∧ (f₀.map (toP z h)).1 = z.1.1.1 ∧
        (f₀.map (toP z h)).2.1.1 = (ζ₁.projection z.1).2 := by
    intro z h hs h'
    have hpr := f₀.projection_eq _ hs
    have hb : ζ₀.projection (toP z h) = ζ₁.projection z.1 := hbase _ _ rfl h
    rw [hb] at hpr
    have h1 : (f₀.map (toP z h)).1 = z.1.1.1 := congrArg Prod.fst hpr
    have h2 : (f₀.map (toP z h)).2.1.1 = (ζ₁.projection z.1).2 := congrArg Prod.snd hpr
    have hm : (f₀.map (toP z h)).2.1.2.1 ∈ concordanceTotal ε ξ₁ :=
      (h01 _ h').mp (f₀.map (toP z h)).2.1.2.2
    have hb' := hbase (f₀.map (toP z h)).2.1.2 ⟨_, hm⟩ rfl h'
    refine ⟨⟨((f₀.map (toP z h)).2.1.1, ⟨_, hm⟩), ?_⟩, rfl, rfl, h1, h2⟩
    exact (f₀.map (toP z h)).2.2.trans hb'
  have hex : ∀ z ∈ src, ∃ t : T₁, t.1.1 = z.1.1.1 ∧
      t.1.2.1.1 = (ζ₁.projection z.1).2 ∧ ∀ h : z.1.1.2.1 ∈ G,
        t.1.2.1.2.1 = (f₀.map (toP z h)).2.1.2.1 := by
    rintro z ⟨h, hs, h'⟩
    obtain ⟨a, ha1, ha2, h1, h2⟩ := key z h hs h'
    have hzU : (ζ₁.projection z.1).2 ∈ U := z.2.2
    refine ⟨⟨(z.1.1.1, a), mem_univ _, ?_⟩, rfl, ha1.trans h2, fun _ => ha2⟩
    change a.1.1 ∈ U
    rw [ha1, h2]; exact hzU
  have hT₁ : Nonempty (S₁ → T₁) := by
    refine ⟨fun z => (ζ₁.comap (zeroSlice Q)).cylinder.restrict (univ ×ˢ U)
      |>.sectionMap ⟨ζ₁.projection z.1, z.2⟩⟩
  let fwd : S₁ → T₁ := fun z => if h : z ∈ src then (hex z h).choose
    else ((ζ₁.comap (zeroSlice Q)).cylinder.restrict (univ ×ˢ U)).sectionMap
      ⟨ζ₁.projection z.1, z.2⟩
  have hfwd : ∀ z (hz : z ∈ src), (fwd z).1.1 = z.1.1.1 ∧
      (fwd z).1.2.1.1 = (ζ₁.projection z.1).2 ∧
      ∀ h : z.1.1.2.1 ∈ G, (fwd z).1.2.1.2.1 = (f₀.map (toP z h)).2.1.2.1 := by
    intro z hz
    simp only [fwd, dite_eq_left hz]
    exact (hex z hz).choose_spec
  let toT₀ : (t : T₁) → t.1.2.1.2.1.2.1 ∈ G → unitInterval × Z₀ := fun t h =>
    (t.1.1, ⟨(t.1.2.1.1, ⟨t.1.2.1.2.1, (h01 _ h).mpr t.1.2.1.2.2⟩),
      t.1.2.2.trans (hbase ⟨t.1.2.1.2.1, (h01 _ h).mpr t.1.2.1.2.2⟩ t.1.2.1.2 rfl h).symm⟩)
  let tgt : Set T₁ := {t | ∃ h : t.1.2.1.2.1.2.1 ∈ G, toT₀ t h ∈ f₀.map.target ∧
    (f₀.map.symm (toT₀ t h)).1.2.1 ∈ G}
  have hbkex : ∀ t ∈ tgt, ∀ h : t.1.2.1.2.1.2.1 ∈ G,
      (f₀.map.symm (toT₀ t h)).1.2.1 ∈ G →
      toT₀ t h ∈ f₀.map.target →
      ∃ z : S₁, z.1.1 = (f₀.map.symm (toT₀ t h)).1 := by
    intro t _ h h' ht
    have hm : (f₀.map.symm (toT₀ t h)).1 ∈ concordanceTotal ε ξ₁ :=
      (h01 _ h').mp (f₀.map.symm (toT₀ t h)).2
    have hpr := f₀.projection_eq _ (f₀.map.map_target ht)
    rw [f₀.map.right_inv ht] at hpr
    have hb := hbase (f₀.map.symm (toT₀ t h)) ⟨_, hm⟩ rfl h'
    refine ⟨⟨⟨_, hm⟩, mem_univ _, ?_⟩, rfl⟩
    have hU' : t.1.2.1.1 ∈ U := t.2.2
    have e : (ζ₁.projection ⟨_, hm⟩).2 = t.1.2.1.1 := by
      rw [← hb, ← hpr]; rfl
    change (ζ₁.projection ⟨_, hm⟩).2 ∈ U
    rw [e]; exact hU'
  let bwd : T₁ → S₁ := fun t => if h : t ∈ tgt then
    (hbkex t h h.choose h.choose_spec.2 h.choose_spec.1).choose
    else (ζ₁.restrict (univ ×ˢ U)).sectionMap
      ⟨(ζ₁.comap (zeroSlice Q)).cylinder.projection t.1, t.2⟩
  have hbwd : ∀ t ∈ tgt, ∀ h : t.1.2.1.2.1.2.1 ∈ G, (bwd t).1.1 =
      (f₀.map.symm (toT₀ t h)).1 := by
    intro t ht h
    simp only [bwd, dite_eq_left ht]
    exact (hbkex t ht ht.choose ht.choose_spec.2 ht.choose_spec.1).choose_spec
  have hmaps : ∀ z ∈ src, fwd z ∈ tgt ∧ bwd (fwd z) = z := by
    intro z hz
    obtain ⟨h, hs, h'⟩ := hz
    have hf := hfwd z ⟨h, hs, h'⟩
    have hG2 : (fwd z).1.2.1.2.1.2.1 ∈ G := by rw [hf.2.2 h]; exact h'
    have eT : toT₀ (fwd z) hG2 = f₀.map (toP z h) := by
      obtain ⟨-, -, -, h1, h2⟩ := key z h hs h'
      refine Prod.ext (hf.1.trans h1.symm) (Subtype.ext (Prod.ext (hf.2.1.trans h2.symm)
        (Subtype.ext (hf.2.2 h))))
    have htm : fwd z ∈ tgt := by
      refine ⟨hG2, eT ▸ f₀.map.map_source hs, ?_⟩
      rw [eT, f₀.map.left_inv hs]; exact h
    refine ⟨htm, Subtype.ext (Subtype.ext ?_)⟩
    rw [hbwd _ htm hG2, eT, f₀.map.left_inv hs]
  have hmapt : ∀ t ∈ tgt, bwd t ∈ src ∧ fwd (bwd t) = t := by
    intro t ht
    obtain ⟨h, htm, h'⟩ := id ht
    have eb := hbwd t ht h
    have hG3 : (bwd t).1.1.2.1 ∈ G := by rw [eb]; exact h'
    have eP : toP (bwd t) hG3 = f₀.map.symm (toT₀ t h) := Subtype.ext eb
    have hsrc : bwd t ∈ src := by
      refine ⟨hG3, eP ▸ f₀.map.map_target htm, ?_⟩
      rw [eP, f₀.map.right_inv htm]; exact h
    have hf := hfwd _ hsrc
    have e2 := hf.2.2 hG3
    rw [eP, f₀.map.right_inv htm] at e2
    obtain ⟨-, -, -, h1, h2⟩ := key (bwd t) hG3 hsrc.choose_spec.1 hsrc.choose_spec.2
    rw [eP, f₀.map.right_inv htm] at h1 h2
    refine ⟨hsrc, Subtype.ext (Prod.ext (hf.1.trans h1.symm)
      (Subtype.ext (Prod.ext (hf.2.1.trans h2.symm) (Subtype.ext e2))))⟩
  have hcG : Continuous fun z : S₁ => z.1.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  let srcG : Set S₁ := {z | z.1.1.2.1 ∈ G}
  have hsrcG : IsOpen srcG := hG.preimage hcG
  let toP' : srcG → concordanceTotal ε ξ₀ := fun z => toP z.1 z.2
  have htoP' : Continuous toP' :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  have hsrco : IsOpen src := by
    let O : Set srcG := toP' ⁻¹' f₀.map.source ∩
      (fun z => (f₀.map (toP' z)).2.1.2.1.2.1) ⁻¹' G
    have hy : ContinuousOn (fun z => (f₀.map (toP' z)).2.1.2.1.2.1) (toP' ⁻¹' f₀.map.source) :=
      (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))))).comp_continuousOn
        (f₀.map.continuousOn.comp htoP'.continuousOn fun _ h => h)
    have hO : IsOpen O := hy.isOpen_inter_preimage (f₀.map.open_source.preimage htoP') hG
    have e : src = Subtype.val '' O := by
      ext z
      constructor
      · rintro ⟨h, hs, h'⟩; exact ⟨⟨z, h⟩, ⟨hs, h'⟩, rfl⟩
      · rintro ⟨⟨z', h⟩, ⟨hs, h'⟩, rfl⟩; exact ⟨h, hs, h'⟩
    rw [e]; exact hsrcG.isOpenMap_subtype_val _ hO
  have hcT : Continuous fun t : T₁ => t.1.2.1.2.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))))
  let tgtG : Set T₁ := {t | t.1.2.1.2.1.2.1 ∈ G}
  have htgtG : IsOpen tgtG := hG.preimage hcT
  let toT' : tgtG → unitInterval × Z₀ := fun t => toT₀ t.1 t.2
  have htoT' : Continuous toT' := by
    have h1 : Continuous fun t : tgtG => t.1.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
      (((continuous_fst.comp h1).prodMk ((continuous_subtype_val.comp
        (continuous_snd.comp h1)).subtype_mk _)).subtype_mk _)
  have htgto : IsOpen tgt := by
    let O : Set tgtG := toT' ⁻¹' f₀.map.target ∩
      (fun t => (f₀.map.symm (toT' t)).1.2.1) ⁻¹' G
    have hy : ContinuousOn (fun t => (f₀.map.symm (toT' t)).1.2.1) (toT' ⁻¹' f₀.map.target) :=
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp_continuousOn
        (f₀.map.continuousOn_symm.comp htoT'.continuousOn fun _ h => h)
    have hO : IsOpen O := hy.isOpen_inter_preimage (f₀.map.open_target.preimage htoT') hG
    have e : tgt = Subtype.val '' O := by
      ext t
      constructor
      · rintro ⟨h, hs, h'⟩; exact ⟨⟨t, h⟩, ⟨hs, h'⟩, rfl⟩
      · rintro ⟨⟨t', h⟩, ⟨hs, h'⟩, rfl⟩; exact ⟨h, hs, h'⟩
    rw [e]; exact htgtG.isOpenMap_subtype_val _ hO
  have hfwdc : ContinuousOn fwd src := by
    rw [IsInducing.subtypeVal.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
    have hz : Continuous fun z : src => toP z.1 z.2.choose :=
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    have hf : Continuous fun z : src => f₀.map (toP z.1 z.2.choose) :=
      f₀.map.continuousOn.comp_continuous hz fun z => z.2.choose_spec.1
    have hf1 : Continuous fun z : src => ((z.1.1.1.1 : unitInterval)) :=
      continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hb : Continuous fun z : src => (ζ₁.projection z.1.1).2 :=
      continuous_snd.comp (ζ₁.projection.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hy : Continuous fun z : src => (f₀.map (toP z.1 z.2.choose)).2.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_snd.comp hf)))
    have hind : IsInducing (fun a : unitInterval × Z₁ => (a.1, a.2.1.1, a.2.1.2.1)) :=
      IsInducing.id.prodMap ((IsInducing.id.prodMap IsInducing.subtypeVal).comp
        IsInducing.subtypeVal)
    refine hind.continuous_iff.mpr ?_
    refine (hf1.prodMk (hb.prodMk hy)).congr fun z => ?_
    have h := hfwd z.1 z.2
    exact Prod.ext h.1.symm (Prod.ext h.2.1.symm (h.2.2 z.2.choose).symm)
  have hbwdc : ContinuousOn bwd tgt := by
    have hind : IsInducing (fun s : S₁ => s.1.1) :=
      IsInducing.subtypeVal.comp IsInducing.subtypeVal
    rw [hind.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
    have ht : Continuous fun t : tgt => toT₀ t.1 t.2.choose := by
      have h1 : Continuous fun t : tgt => t.1.1.2.1 :=
        continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))
      exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (((continuous_fst.comp h1).prodMk ((continuous_subtype_val.comp
          (continuous_snd.comp h1)).subtype_mk _)).subtype_mk _)
    have hf : Continuous fun t : tgt => (f₀.map.symm (toT₀ t.1 t.2.choose)).1 :=
      continuous_subtype_val.comp (f₀.map.continuousOn_symm.comp_continuous ht
        fun t => t.2.choose_spec.1)
    exact hf.congr fun t => (hbwd t.1 t.2 t.2.choose).symm
  let pe : PartialEquiv S₁ T₁ :=
    { toFun := fwd
      invFun := bwd
      source := src
      target := tgt
      map_source' := fun z hz => (hmaps z hz).1
      map_target' := fun t ht => (hmapt t ht).1
      left_inv' := fun z hz => (hmaps z hz).2
      right_inv' := fun t ht => (hmapt t ht).2 }
  let fop : OpenPartialHomeomorph S₁ T₁ :=
    { toPartialEquiv := pe
      open_source := hsrco
      open_target := htgto
      continuousOn_toFun := hfwdc
      continuousOn_invFun := hbwdc }
  have hzero : ∀ z : S₁, z ∈ src → ∀ (x : Q) (hx : ζ₁.projection z.1 = (0, x)),
      (fwd z).1 = (0, ⟨(x, z.1), hx.symm⟩) := by
    intro z hz x hx
    obtain ⟨h, hs, h'⟩ := hz
    have hf := hfwd z ⟨h, hs, h'⟩
    have hb : ζ₀.projection (toP z h) = (0, x) := (hbase (toP z h) z.1 rfl h).trans hx
    have e0 := hf₀z _ hs x hb
    refine Prod.ext (hf.1.trans (congrArg Prod.fst hx : _)) (Subtype.ext (Prod.ext
      (hf.2.1.trans (congrArg Prod.snd hx)) (Subtype.ext ?_)))
    rw [hf.2.2 h, e0]
  have hfsec : ∀ (t : unitInterval) (x : Q), x ∈ U →
      ∀ h : ζ₁.projection (ζ₁.sectionMap (t, x)) ∈ univ ×ˢ U,
      (⟨ζ₁.sectionMap (t, x), h⟩ : S₁) ∈ src ∧
        (fwd ⟨ζ₁.sectionMap (t, x), h⟩).1 = (ζ₁.comap (zeroSlice Q)).cylinder.sectionMap (t, x) := by
    intro t x hx h
    have hxG : x.1 ∈ G := hx
    have eP : toP ⟨ζ₁.sectionMap (t, x), h⟩ hxG = ζ₀.sectionMap (t, x) := rfl
    have hm := f₀.section_mem (t, x)
    have hv := f₀.section_eq (t, x)
    have hsrc : (⟨ζ₁.sectionMap (t, x), h⟩ : S₁) ∈ src := by
      refine ⟨hxG, eP ▸ hm, ?_⟩
      rw [eP, hv]; exact hxG
    have hf := hfwd _ hsrc
    have e2 := hf.2.2 hxG
    rw [eP, hv] at e2
    have hp : ζ₁.projection (ζ₁.sectionMap (t, x)) = (t, x) := ζ₁.projection_section _
    refine ⟨hsrc, Prod.ext hf.1 (Subtype.ext (Prod.ext (hf.2.1.trans (congrArg Prod.snd hp))
      (Subtype.ext (e2.trans rfl))))⟩
  let f'₁ : MicroIsomorphism (ζ₁.restrict (univ ×ˢ U))
      ((ζ₁.comap (zeroSlice Q)).cylinder.restrict (univ ×ˢ U)) :=
    { map := fop
      section_mem := fun a => (hfsec a.1.1 a.1.2 a.2.2 _).1
      section_eq := fun a => Subtype.ext (hfsec a.1.1 a.1.2 a.2.2 _).2
      projection_eq := fun z hz => by
        have h := hfwd z hz
        exact Subtype.ext (Prod.ext h.1 h.2.1) }
  obtain ⟨f₁, hf₁z, W₁, hW₁, hW₁s, hW₁f, hW₁v⟩ := microbundle_homotopy_relative ζ₁ hC hU hCU
    f'₁ (fun z hz x hx => hzero z hz x hx)
  have htot₀ : IsOpen (concordanceTotal ε ξ₀) := by
    have h1 : IsOpen {w : unitInterval × Y × Q | w.2.1 ∈ ξ₀.total} :=
      ξ₀.isOpen_total.preimage (continuous_fst.comp continuous_snd)
    let a : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₀.total} → J × (Fin m → ℝ) :=
      fun w => ε (ξ₀.bundle.projection ⟨w.1.2.1, w.2⟩)
    have ha : Continuous a := hε.continuous.comp (ξ₀.bundle.projection.continuous.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    have hb : Continuous fun w : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₀.total} => ε w.1.2.2 :=
      hε.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have ht : Continuous fun w : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₀.total} => (w.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have o : IsOpen {w : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₀.total} | (a w).1 =
        (ε w.1.2.2).1 ∧ ((ε w.1.2.2).1, (w.1.1 : ℝ) • (a w).2 + (1 - (w.1.1 : ℝ)) •
          (ε w.1.2.2).2) ∈ range ε} := by
      refine IsOpen.inter ?_ (hε.isOpen_range.preimage ((continuous_fst.comp hb).prodMk
        ((ht.smul (continuous_snd.comp ha)).add ((continuous_const.sub ht).smul
          (continuous_snd.comp hb)))))
      exact (isOpen_discrete {p : J × J | p.1 = p.2}).preimage
        ((continuous_fst.comp ha).prodMk (continuous_fst.comp hb))
    have e : concordanceTotal ε ξ₀ = Subtype.val '' {w : {w : unitInterval × Y × Q |
        w.2.1 ∈ ξ₀.total} | (a w).1 = (ε w.1.2.2).1 ∧ ((ε w.1.2.2).1, (w.1.1 : ℝ) • (a w).2 +
          (1 - (w.1.1 : ℝ)) • (ε w.1.2.2).2) ∈ range ε} := by
      ext w
      constructor
      · rintro ⟨h, hw⟩; exact ⟨⟨w, h⟩, hw, rfl⟩
      · rintro ⟨⟨w', h⟩, hw, rfl⟩; exact ⟨h, hw⟩
    rw [e]; exact h1.isOpenMap_subtype_val _ o
  have htot₁ : IsOpen (concordanceTotal ε ξ₁) := by
    have h1 : IsOpen {w : unitInterval × Y × Q | w.2.1 ∈ ξ₁.total} :=
      ξ₁.isOpen_total.preimage (continuous_fst.comp continuous_snd)
    let a : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₁.total} → J × (Fin m → ℝ) :=
      fun w => ε (ξ₁.bundle.projection ⟨w.1.2.1, w.2⟩)
    have ha : Continuous a := hε.continuous.comp (ξ₁.bundle.projection.continuous.comp
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    have hb : Continuous fun w : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₁.total} => ε w.1.2.2 :=
      hε.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have ht : Continuous fun w : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₁.total} => (w.1.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have o : IsOpen {w : {w : unitInterval × Y × Q | w.2.1 ∈ ξ₁.total} | (a w).1 =
        (ε w.1.2.2).1 ∧ ((ε w.1.2.2).1, (w.1.1 : ℝ) • (a w).2 + (1 - (w.1.1 : ℝ)) •
          (ε w.1.2.2).2) ∈ range ε} := by
      refine IsOpen.inter ?_ (hε.isOpen_range.preimage ((continuous_fst.comp hb).prodMk
        ((ht.smul (continuous_snd.comp ha)).add ((continuous_const.sub ht).smul
          (continuous_snd.comp hb)))))
      exact (isOpen_discrete {p : J × J | p.1 = p.2}).preimage
        ((continuous_fst.comp ha).prodMk (continuous_fst.comp hb))
    have e : concordanceTotal ε ξ₁ = Subtype.val '' {w : {w : unitInterval × Y × Q |
        w.2.1 ∈ ξ₁.total} | (a w).1 = (ε w.1.2.2).1 ∧ ((ε w.1.2.2).1, (w.1.1 : ℝ) • (a w).2 +
          (1 - (w.1.1 : ℝ)) • (ε w.1.2.2).2) ∈ range ε} := by
      ext w
      constructor
      · rintro ⟨h, hw⟩; exact ⟨⟨w, h⟩, hw, rfl⟩
      · rintro ⟨⟨w', h⟩, hw, rfl⟩; exact ⟨h, hw⟩
    rw [e]; exact h1.isOpenMap_subtype_val _ o
  have h0base : ∀ (w₀ : concordanceTotal ε ξ₀) (w₁ : concordanceTotal ε ξ₁), w₀.1 = w₁.1 →
      w₀.1.1 = 0 → ζ₀.projection w₀ = ζ₁.projection w₁ := by
    intro w₀ w₁ e h0
    refine Prod.ext (show w₀.1.1 = w₁.1.1 by rw [e]) (hε.injective ?_)
    change ε (concordanceBase ξ₀ w₀).2 = ε (concordanceBase ξ₁ w₁).2
    rw [apply_concordanceBase ξ₀ w₀, apply_concordanceBase ξ₁ w₁]
    obtain ⟨w, h₀'⟩ := w₀
    obtain ⟨w', h₁'⟩ := w₁
    subst e
    unfold concordanceValue
    change w.1 = 0 at h0
    refine Prod.ext rfl ?_
    change (w.1 : ℝ) • _ + (1 - (w.1 : ℝ)) • _ = (w.1 : ℝ) • _ + (1 - (w.1 : ℝ)) • _
    rw [h0]
    simp
  have ht₀ : ∀ a : Z₀, a.1.2.1.1 = 0 := fun a => (congrArg Prod.fst a.2).symm
  have ht₁ : ∀ a : Z₁, a.1.2.1.1 = 0 := fun a => (congrArg Prod.fst a.2).symm
  let P₁ : Set (unitInterval × Z₀) := {a | a.2.1.2.1 ∈ concordanceTotal ε ξ₁}
  let P₀' : Set (unitInterval × Z₁) := {a | a.2.1.2.1 ∈ concordanceTotal ε ξ₀}
  let c₀₁ : P₁ → unitInterval × Z₁ := fun a => (a.1.1, ⟨(a.1.2.1.1, ⟨a.1.2.1.2.1, a.2⟩),
    a.1.2.2.trans (h0base a.1.2.1.2 ⟨a.1.2.1.2.1, a.2⟩ rfl (ht₀ a.1.2))⟩)
  let c₁₀ : P₀' → unitInterval × Z₀ := fun a => (a.1.1, ⟨(a.1.2.1.1, ⟨a.1.2.1.2.1, a.2⟩),
    a.1.2.2.trans (h0base ⟨a.1.2.1.2.1, a.2⟩ a.1.2.1.2 rfl (ht₁ a.1.2)).symm⟩)
  have hP₁ : IsOpen P₁ := htot₁.preimage (continuous_subtype_val.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_snd)))
  have hP₀' : IsOpen P₀' := htot₀.preimage (continuous_subtype_val.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_snd)))
  have hc₀₁ : Continuous c₀₁ :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val))).prodMk ((continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)))).subtype_mk _))).subtype_mk _)
  have hc₁₀ : Continuous c₁₀ :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val))).prodMk ((continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_snd.comp
            continuous_subtype_val)))).subtype_mk _))).subtype_mk _)
  let D₀ : Set (concordanceTotal ε ξ₀) := {w | w ∈ f₀.map.source ∧
    ∃ h : f₀.map w ∈ P₁, c₀₁ ⟨_, h⟩ ∈ f₁.map.target}
  let D₁ : Set (concordanceTotal ε ξ₁) := {w | w ∈ f₁.map.source ∧
    ∃ h : f₁.map w ∈ P₀', c₁₀ ⟨_, h⟩ ∈ f₀.map.target}
  let fw : concordanceTotal ε ξ₀ → concordanceTotal ε ξ₁ := fun w =>
    if h : f₀.map w ∈ P₁ then f₁.map.symm (c₀₁ ⟨_, h⟩) else concordanceSection ξ₁ (0, (ζ₀.projection w).2)
  let bw : concordanceTotal ε ξ₁ → concordanceTotal ε ξ₀ := fun w =>
    if h : f₁.map w ∈ P₀' then f₀.map.symm (c₁₀ ⟨_, h⟩) else concordanceSection ξ₀ (0, (ζ₁.projection w).2)
  have hfw : ∀ w (h : f₀.map w ∈ P₁), fw w = f₁.map.symm (c₀₁ ⟨_, h⟩) := fun w h => dite_eq_left h
  have hbw : ∀ w (h : f₁.map w ∈ P₀'), bw w = f₀.map.symm (c₁₀ ⟨_, h⟩) := fun w h => dite_eq_left h
  have hfb : ∀ w ∈ D₀, fw w ∈ D₁ ∧ bw (fw w) = w := by
    rintro w ⟨hw, h, ht⟩
    have e : f₁.map (fw w) = c₀₁ ⟨_, h⟩ := by rw [hfw w h, f₁.map.right_inv ht]
    have hP : f₁.map (fw w) ∈ P₀' := by
      rw [e]; exact (f₀.map w).2.1.2.2
    have ec : c₁₀ ⟨_, hP⟩ = f₀.map w := by
      refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))
      · change (f₁.map (fw w)).1 = (f₀.map w).1
        rw [e]
      · change (f₁.map (fw w)).2.1.1 = (f₀.map w).2.1.1
        rw [e]
      · change (f₁.map (fw w)).2.1.2.1 = (f₀.map w).2.1.2.1
        rw [e]
    refine ⟨⟨hfw w h ▸ f₁.map.map_target ht, hP, ec ▸ f₀.map.map_source hw⟩, ?_⟩
    rw [hbw _ hP, ec, f₀.map.left_inv hw]
  have hbf : ∀ w ∈ D₁, bw w ∈ D₀ ∧ fw (bw w) = w := by
    rintro w ⟨hw, h, ht⟩
    have e : f₀.map (bw w) = c₁₀ ⟨_, h⟩ := by rw [hbw w h, f₀.map.right_inv ht]
    have hP : f₀.map (bw w) ∈ P₁ := by
      rw [e]; exact (f₁.map w).2.1.2.2
    have ec : c₀₁ ⟨_, hP⟩ = f₁.map w := by
      refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))
      · change (f₀.map (bw w)).1 = (f₁.map w).1
        rw [e]
      · change (f₀.map (bw w)).2.1.1 = (f₁.map w).2.1.1
        rw [e]
      · change (f₀.map (bw w)).2.1.2.1 = (f₁.map w).2.1.2.1
        rw [e]
    refine ⟨⟨hbw w h ▸ f₀.map.map_target ht, hP, ec ▸ f₁.map.map_source hw⟩, ?_⟩
    rw [hfw _ hP, ec, f₁.map.left_inv hw]
  have hopen : ∀ (ξ ξ' : NormalMicrobundle Q k)
      (g : OpenPartialHomeomorph (concordanceTotal ε ξ) (unitInterval × {a : Q ×
        concordanceTotal ε ξ // zeroSlice Q a.1 = (concordanceMicrobundle hε ξ).projection a.2}))
      (g' : OpenPartialHomeomorph (concordanceTotal ε ξ') (unitInterval × {a : Q ×
        concordanceTotal ε ξ' // zeroSlice Q a.1 = (concordanceMicrobundle hε ξ').projection a.2}))
      (P : Set (unitInterval × {a : Q × concordanceTotal ε ξ //
        zeroSlice Q a.1 = (concordanceMicrobundle hε ξ).projection a.2}))
      (_ : IsOpen P) (c : P → unitInterval × {a : Q × concordanceTotal ε ξ' //
        zeroSlice Q a.1 = (concordanceMicrobundle hε ξ').projection a.2}) (_ : Continuous c),
      IsOpen {w | w ∈ g.source ∧ ∃ h : g w ∈ P, c ⟨_, h⟩ ∈ g'.target} ∧
        ContinuousOn (fun w => if h : g w ∈ P then g'.symm (c ⟨_, h⟩)
          else concordanceSection ξ' (0, ((concordanceMicrobundle hε ξ).projection w).2))
          {w | w ∈ g.source ∧ ∃ h : g w ∈ P, c ⟨_, h⟩ ∈ g'.target} := by
    intro ξ ξ' g g' P hP c hc
    let S := g.source ∩ g ⁻¹' P
    have hS : IsOpen S := g.isOpen_inter_preimage hP
    let l : S → unitInterval × {a : Q × concordanceTotal ε ξ' //
        zeroSlice Q a.1 = (concordanceMicrobundle hε ξ').projection a.2} := fun w =>
      c ⟨g w.1, w.2.2⟩
    have hl : Continuous l := hc.comp
      ((g.continuousOn.comp_continuous continuous_subtype_val fun w => w.2.1).subtype_mk _)
    have e : {w | w ∈ g.source ∧ ∃ h : g w ∈ P, c ⟨_, h⟩ ∈ g'.target} =
        Subtype.val '' (l ⁻¹' g'.target) := by
      ext w
      constructor
      · rintro ⟨hw, h, ht⟩; exact ⟨⟨w, hw, h⟩, ht, rfl⟩
      · rintro ⟨⟨v, hv⟩, ht, rfl⟩; exact ⟨hv.1, hv.2, ht⟩
    have ho : IsOpen {w | w ∈ g.source ∧ ∃ h : g w ∈ P, c ⟨_, h⟩ ∈ g'.target} := by
      rw [e]; exact hS.isOpenMap_subtype_val _ (g'.open_target.preimage hl)
    refine ⟨ho, ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    let j : {w | w ∈ g.source ∧ ∃ h : g w ∈ P, c ⟨_, h⟩ ∈ g'.target} → S := fun w =>
      ⟨w.1, w.2.1, w.2.2.choose⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have : Continuous fun w => g'.symm (l (j w)) :=
      g'.continuousOn_symm.comp_continuous (hl.comp hj) fun w => w.2.2.choose_spec
    exact this.congr fun w =>
      (show _ = g'.symm (l (j w)) from dite_eq_left w.2.2.choose).symm
  obtain ⟨hD₀, hfwc⟩ := hopen ξ₀ ξ₁ f₀.map f₁.map P₁ hP₁ c₀₁ hc₀₁
  obtain ⟨hD₁, hbwc⟩ := hopen ξ₁ ξ₀ f₁.map f₀.map P₀' hP₀' c₁₀ hc₁₀
  let D : Set (unitInterval × Y × Q) := Subtype.val '' D₀
  let D' : Set (unitInterval × Y × Q) := Subtype.val '' D₁
  have hDo : IsOpen D := htot₀.isOpenMap_subtype_val _ hD₀
  have hD'o : IsOpen D' := htot₁.isOpenMap_subtype_val _ hD₁
  let Hf : unitInterval × Y × Q → unitInterval × Y × Q := fun w =>
    if h : w ∈ concordanceTotal ε ξ₀ then (fw ⟨w, h⟩).1 else w
  let Hb : unitInterval × Y × Q → unitInterval × Y × Q := fun w =>
    if h : w ∈ concordanceTotal ε ξ₁ then (bw ⟨w, h⟩).1 else w
  have hHf : ∀ w : concordanceTotal ε ξ₀, Hf w.1 = (fw w).1 := fun w => dite_eq_left w.2
  have hHb : ∀ w : concordanceTotal ε ξ₁, Hb w.1 = (bw w).1 := fun w => dite_eq_left w.2
  let pe : PartialEquiv (unitInterval × Y × Q) (unitInterval × Y × Q) :=
    { toFun := Hf
      invFun := Hb
      source := D
      target := D'
      map_source' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [hHf]; exact ⟨_, (hfb w hw).1, rfl⟩
      map_target' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [hHb]; exact ⟨_, (hbf w hw).1, rfl⟩
      left_inv' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [hHf, hHb, (hfb w hw).2]
      right_inv' := by
        rintro _ ⟨w, hw, rfl⟩
        rw [hHb, hHf, (hbf w hw).2] }
  have hHfc : ContinuousOn Hf D := by
    have hind : IsInducing (Subtype.val : concordanceTotal ε ξ₀ → unitInterval × Y × Q) :=
      IsInducing.subtypeVal
    rw [hind.continuousOn_image_iff]
    exact (continuous_subtype_val.comp_continuousOn hfwc).congr fun w _ => hHf w
  have hHbc : ContinuousOn Hb D' := by
    have hind : IsInducing (Subtype.val : concordanceTotal ε ξ₁ → unitInterval × Y × Q) :=
      IsInducing.subtypeVal
    rw [hind.continuousOn_image_iff]
    exact (continuous_subtype_val.comp_continuousOn hbwc).congr fun w _ => hHb w
  let H : OpenPartialHomeomorph (unitInterval × Y × Q) (unitInterval × Y × Q) :=
    { toPartialEquiv := pe
      open_source := hDo
      open_target := hD'o
      continuousOn_toFun := hHfc
      continuousOn_invFun := hHbc }
  have hHbase : ∀ w ∈ D, ∃ (h₀ : w ∈ concordanceTotal ε ξ₀) (h₁ : H w ∈ concordanceTotal ε ξ₁),
      ζ₁.projection ⟨H w, h₁⟩ = ζ₀.projection ⟨w, h₀⟩ := by
    rintro _ ⟨w, ⟨hw, h, ht⟩, rfl⟩
    have e : H w.1 = (fw w).1 := hHf w
    refine ⟨w.2, e ▸ (fw w).2, ?_⟩
    have h1 : ζ₁.projection (fw w) = ((f₀.map w).1, (f₀.map w).2.1.1) := by
      rw [hfw w h]
      have hp := f₁.projection_eq _ (f₁.map.map_target ht)
      rw [f₁.map.right_inv ht] at hp
      exact hp.symm
    have h2 := f₀.projection_eq w hw
    have e2 : (⟨H w.1, e ▸ (fw w).2⟩ : concordanceTotal ε ξ₁) = fw w := Subtype.ext e
    rw [e2, h1]
    exact h2
  have hHtime : ∀ w ∈ D, (H w).1 = w.1 := by
    intro w hw
    obtain ⟨_, _, hp⟩ := hHbase w hw
    have h := congrArg Prod.fst hp
    exact h
  have hH0 : ∀ w ∈ D, w.1 = 0 → H w = w := by
    rintro _ ⟨w, ⟨hw, h, ht⟩, rfl⟩ h0
    have hb : ζ₀.projection w = (0, (ζ₀.projection w).2) := Prod.ext h0 rfl
    have e0 := hf₀z w hw _ hb
    have hw₁ : w.1 ∈ concordanceTotal ε ξ₁ := by
      have h' := h
      rw [e0] at h'
      exact h'
    let v := f₁.map.symm (c₀₁ ⟨_, h⟩)
    have hv : v ∈ f₁.map.source := f₁.map.map_target ht
    have hfv : f₁.map v = c₀₁ ⟨_, h⟩ := f₁.map.right_inv ht
    have hpv : ζ₁.projection v = (0, (ζ₀.projection w).2) := by
      have hp := f₁.projection_eq v hv
      rw [hfv] at hp
      refine hp.symm.trans (Prod.ext ?_ ?_)
      · change (f₀.map w).1 = 0
        rw [e0]
      · change (f₀.map w).2.1.1 = _
        rw [e0]
    have e1 := hf₁z v hv _ hpv
    rw [hfv] at e1
    have e3 : (f₀.map w).2.1.2.1 = v.1 := congrArg (fun a => a.2.1.2.1) e1
    rw [e0] at e3
    change Hf w.1 = w.1
    rw [hHf, hfw w h]
    exact e3.symm
  have hHΔ : ∀ (t : unitInterval) (x : Q), (t, x.1, x) ∈ D ∧ H (t, x.1, x) = (t, x.1, x) := by
    intro t x
    let w₀ := concordanceSection (ε := ε) ξ₀ (t, x)
    let w₁ := concordanceSection (ε := ε) ξ₁ (t, x)
    have hm₀ : w₀ ∈ f₀.map.source := f₀.section_mem (t, x)
    have e₀ := f₀.section_eq (t, x)
    have h : f₀.map w₀ ∈ P₁ := by
      change f₀.map (ζ₀.sectionMap (t, x)) ∈ P₁
      rw [e₀]
      exact mem_concordanceTotal_diagonal ξ₁ 0 x
    have ec : c₀₁ ⟨_, h⟩ = f₁.map w₁ := by
      have e₁ := f₁.section_eq (t, x)
      change c₀₁ ⟨_, h⟩ = f₁.map (ζ₁.sectionMap (t, x))
      rw [e₁]
      refine Prod.ext ?_ (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_)))
      · change (f₀.map (ζ₀.sectionMap (t, x))).1 = t
        rw [e₀]; rfl
      · change (f₀.map (ζ₀.sectionMap (t, x))).2.1.1 = x
        rw [e₀]; rfl
      · change (f₀.map (ζ₀.sectionMap (t, x))).2.1.2.1 = _
        rw [e₀]; rfl
    have ht : c₀₁ ⟨_, h⟩ ∈ f₁.map.target := ec ▸ f₁.map.map_source (f₁.section_mem (t, x))
    have hmem : w₀ ∈ D₀ := ⟨hm₀, h, ht⟩
    refine ⟨⟨w₀, hmem, rfl⟩, ?_⟩
    change Hf w₀.1 = _
    have el : f₁.map.symm (f₁.map w₁) = w₁ := f₁.map.left_inv (f₁.section_mem (t, x))
    rw [hHf, hfw w₀ h, ec, el]
    rfl
  have hHrel : ∃ O : Set (unitInterval × Y × Q), IsOpen O ∧ (∀ (t : unitInterval) (x : Q),
      x.1 ∈ C → (t, x.1, x) ∈ O) ∧ ∀ w ∈ O, w ∈ D ∧ H w = w := by
    let W₂ : Set (concordanceTotal ε ξ₁) := W₁ ∩ {z | z.1.2.1 ∈ G}
    have hW₂ : IsOpen W₂ := hW₁.inter
      (hG.preimage (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    refine ⟨Subtype.val '' W₂, htot₁.isOpenMap_subtype_val _ hW₂, fun t x hx => ?_, ?_⟩
    · exact ⟨ζ₁.sectionMap (t, x), ⟨hW₁s ⟨(t, x), ⟨mem_univ _, hx⟩, rfl⟩, hCG hx⟩, rfl⟩
    · rintro _ ⟨z, ⟨hzW, hzG⟩, rfl⟩
      obtain ⟨hzU, hzs, hzv⟩ := hW₁v z hzW
      obtain ⟨h, hs, h'⟩ := hzs
      let w : concordanceTotal ε ξ₀ := toP ⟨z, hzU⟩ h
      have hf := hfwd ⟨z, hzU⟩ ⟨h, hs, h'⟩
      have hP : f₀.map w ∈ P₁ := (h01 _ h').mp (f₀.map w).2.1.2.2
      have ec : c₀₁ ⟨_, hP⟩ = f₁.map z := by
        obtain ⟨-, -, -, h1, h2⟩ := key ⟨z, hzU⟩ h hs h'
        rw [hzv]
        refine Prod.ext (h1.trans hf.1.symm) (Subtype.ext (Prod.ext (h2.trans hf.2.1.symm)
          (Subtype.ext ?_)))
        exact (hf.2.2 h).symm
      have hzf : z ∈ f₁.map.source := hW₁f hzW
      have ht : c₀₁ ⟨_, hP⟩ ∈ f₁.map.target := ec ▸ f₁.map.map_source hzf
      have hmem : w ∈ D₀ := ⟨hs, hP, ht⟩
      refine ⟨⟨w, hmem, rfl⟩, ?_⟩
      change Hf w.1 = w.1
      rw [hHf, hfw w hP, ec, f₁.map.left_inv hzf]
  obtain ⟨Wr, hWr, hQW, r, hr⟩ := exists_retraction_onto_charted hQ ε hε
  obtain ⟨q₀, hq₀⟩ := hQne
  have : Nonempty Q := ⟨⟨q₀, hq₀⟩⟩
  let εp := hε.toOpenPartialHomeomorph ε
  have hεs : ∀ q, εp.symm (ε q) = q := fun q => hε.toOpenPartialHomeomorph_left_inv _
  have hεr : ∀ z ∈ range ε, ε (εp.symm z) = z := by
    rintro _ ⟨q, rfl⟩; rw [hεs]
  have hεc : ContinuousOn εp.symm (range ε) := by
    have h := εp.continuousOn_symm
    rwa [show εp.target = range ε by simp [εp]] at h
  let rr : Y → Q := fun y => if h : y ∈ Wr then r ⟨y, h⟩ else ⟨q₀, hq₀⟩
  have hrr : ContinuousOn rr Wr := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact r.continuous.congr fun y => (show rr y.1 = r y from dite_eq_left y.2).symm
  have hrrQ : ∀ q : Q, rr q.1 = q := fun q => by
    simp only [rr, dite_eq_left (hQW q.2)]; exact hr q
  let fv : Y × (Fin m → ℝ) → J × (Fin m → ℝ) := fun z => ((ε (rr z.1)).1, (ε (rr z.1)).2 + z.2)
  have hfvc : ContinuousOn fv (Prod.fst ⁻¹' Wr) := by
    have h : ContinuousOn (fun z : Y × (Fin m → ℝ) => ε (rr z.1)) (Prod.fst ⁻¹' Wr) :=
      hε.continuous.comp_continuousOn (hrr.comp continuous_fst.continuousOn fun _ h => h)
    exact (continuous_fst.comp_continuousOn h).prodMk
      ((continuous_snd.comp_continuousOn h).add continuous_snd.continuousOn)
  let Ω : Set (Y × (Fin m → ℝ)) := Prod.fst ⁻¹' Wr ∩ fv ⁻¹' range ε
  let Ω' : Set (Y × Q) := {p | p.1 ∈ Wr ∧ (ε p.2).1 = (ε (rr p.1)).1}
  have hΩ : IsOpen Ω := hfvc.isOpen_inter_preimage (hWr.preimage continuous_fst) hε.isOpen_range
  have hc1 : ContinuousOn (fun p : Y × Q => ε (rr p.1)) (Prod.fst ⁻¹' Wr) :=
    hε.continuous.comp_continuousOn (hrr.comp continuous_fst.continuousOn fun _ h => h)
  have hΩ' : IsOpen Ω' := by
    have h : ContinuousOn (fun p : Y × Q => ((ε p.2).1, (ε (rr p.1)).1)) (Prod.fst ⁻¹' Wr) :=
      (continuous_fst.comp (hε.continuous.comp continuous_snd)).continuousOn.prodMk
        (continuous_fst.comp_continuousOn hc1)
    exact h.isOpen_inter_preimage (hWr.preimage continuous_fst)
      (isOpen_discrete {a : J × J | a.1 = a.2})
  let hfun : Y × (Fin m → ℝ) → Y × Q := fun z => (z.1, εp.symm (fv z))
  let hinv : Y × Q → Y × (Fin m → ℝ) := fun p => (p.1, (ε p.2).2 - (ε (rr p.1)).2)
  have hh1 : ∀ z ∈ Ω, hfun z ∈ Ω' ∧ hinv (hfun z) = z := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    have e : ε (εp.symm (fv (y, v))) = fv (y, v) := hεr _ hv
    refine ⟨⟨hy, by change (ε (εp.symm _)).1 = _; rw [e]⟩, Prod.ext rfl ?_⟩
    change (ε (εp.symm _)).2 - (ε (rr y)).2 = v
    rw [e]
    exact add_sub_cancel_left _ _
  have hh2 : ∀ p ∈ Ω', hinv p ∈ Ω ∧ hfun (hinv p) = p := by
    rintro ⟨y, q⟩ ⟨hy, hq⟩
    have e : fv (hinv (y, q)) = ε q := Prod.ext hq.symm (add_sub_cancel _ _)
    refine ⟨⟨hy, show fv (hinv (y, q)) ∈ range ε from e ▸ mem_range_self _⟩, Prod.ext rfl ?_⟩
    change εp.symm (fv (hinv (y, q))) = q
    rw [e, hεs]
  let h : OpenPartialHomeomorph (Y × (Fin m → ℝ)) (Y × Q) :=
    { toFun := hfun
      invFun := hinv
      source := Ω
      target := Ω'
      map_source' := fun z hz => (hh1 z hz).1
      map_target' := fun p hp => (hh2 p hp).1
      left_inv' := fun z hz => (hh1 z hz).2
      right_inv' := fun p hp => (hh2 p hp).2
      open_source := hΩ
      open_target := hΩ'
      continuousOn_toFun := continuous_fst.continuousOn.prodMk
        (hεc.comp (hfvc.mono inter_subset_left) fun _ h => h.2)
      continuousOn_invFun := continuous_fst.continuousOn.prodMk
        ((continuous_snd.comp (hε.continuous.comp continuous_snd)).continuousOn.sub
          ((continuous_snd.comp_continuousOn hc1).mono fun _ h => h.1)) }
  have hhΔ : ∀ x : Q, (x.1, (0 : Fin m → ℝ)) ∈ Ω ∧ h (x.1, 0) = (x.1, x) ∧
      h.symm (x.1, x) = (x.1, 0) := by
    intro x
    have e : fv (x.1, 0) = ε x := by
      change ((ε (rr x.1)).1, (ε (rr x.1)).2 + 0) = ε x
      rw [hrrQ, add_zero]
    refine ⟨⟨hQW x.2, show fv (x.1, 0) ∈ range ε from e ▸ mem_range_self _⟩, ?_, ?_⟩
    · change (x.1, εp.symm (fv (x.1, 0))) = _
      rw [e, hεs]
    · change (x.1, (ε x).2 - (ε (rr x.1)).2) = _
      rw [hrrQ, sub_self]
  let e := (OpenPartialHomeomorph.refl unitInterval).prod h
  let Ψ := e.trans (H.trans e.symm)
  have hΨs : ∀ (t : unitInterval) z, (t, z) ∈ Ψ.source ↔
      z ∈ Ω ∧ (t, h z) ∈ D ∧ (H (t, h z)).2 ∈ Ω' := by
    intro t z
    constructor
    · rintro ⟨⟨-, hz⟩, hd, -, hm⟩; exact ⟨hz, hd, hm⟩
    · rintro ⟨hz, hd, hm⟩; exact ⟨⟨mem_univ _, hz⟩, hd, mem_univ _, hm⟩
  have hΨv : ∀ (t : unitInterval) z, (t, h z) ∈ D →
      Ψ (t, z) = (t, h.symm (H (t, h z)).2) := by
    intro t z hd
    exact Prod.ext (hHtime _ hd) rfl
  let E : Set (Y × (Fin m → ℝ)) := {z | ∀ t : unitInterval, (t, z) ∈ Ψ.source}
  have htube : ∀ S : Set (unitInterval × Y × (Fin m → ℝ)), IsOpen S →
      IsOpen {z | ∀ t : unitInterval, (t, z) ∈ S} := by
    intro S hS
    have hcl : IsClosed (Prod.snd '' Sᶜ) := isClosedMap_snd_of_compactSpace _ hS.isClosed_compl
    have ee : {z | ∀ t : unitInterval, (t, z) ∈ S} = (Prod.snd '' Sᶜ)ᶜ := by
      ext z
      constructor
      · rintro hz ⟨⟨t, z'⟩, hn, rfl⟩; exact hn (hz t)
      · intro hz t
        by_contra hn
        exact hz ⟨(t, z), hn, rfl⟩
    exact ee ▸ hcl.isOpen_compl
  have hE : IsOpen E := htube _ Ψ.open_source
  let K : unitInterval → Y × (Fin m → ℝ) → Y × (Fin m → ℝ) := fun t z => (Ψ (t, z)).2
  have hXE : Q ×ˢ ({0} : Set (Fin m → ℝ)) ⊆ E := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩ t
    rw [mem_singleton_iff] at hv
    subst hv
    obtain ⟨hΩx, hx, -⟩ := hhΔ ⟨y, hy⟩
    refine (hΨs t _).mpr ⟨hΩx, ?_⟩
    rw [hx]
    obtain ⟨hd, he⟩ := hHΔ t ⟨y, hy⟩
    refine ⟨hd, ?_⟩
    rw [he]
    exact ⟨hQW hy, by rw [hrrQ ⟨y, hy⟩]⟩
  have hEo : IsOpenEmbedding fun w : unitInterval × E => (w.1, K w.1 w.2.1) := by
    have hj : IsOpenEmbedding (Prod.map id Subtype.val : unitInterval × E →
        unitInterval × Y × (Fin m → ℝ)) :=
      IsOpenEmbedding.id.prodMap hE.isOpenEmbedding_subtypeVal
    have hmem : ∀ w : unitInterval × E, Prod.map id Subtype.val w ∈ Ψ.source := fun w => w.2.2 w.1
    let j' : unitInterval × E → Ψ.source := fun w => ⟨_, hmem w⟩
    have hj' : IsOpenEmbedding j' :=
      (IsOpenEmbedding.of_comp_iff j' Ψ.open_source.isOpenEmbedding_subtypeVal).mp hj
    have h2 := Ψ.isOpenEmbedding_restrict.comp hj'
    have ee : (fun w : unitInterval × E => (w.1, K w.1 w.2.1)) = Ψ.source.domRestrict Ψ ∘ j' := by
      funext w
      have hd := ((hΨs w.1 w.2.1).mp (hmem w)).2.1
      refine Prod.ext (congrArg Prod.fst (hΨv w.1 w.2.1 hd)).symm rfl
    rw [ee]; exact h2
  have hK : ∀ (t : unitInterval) z, (t, h z) ∈ D → K t z = h.symm (H (t, h z)).2 :=
    fun t z hd => congrArg Prod.snd (hΨv t z hd)
  obtain ⟨O, hO, hOC, hOv⟩ := hHrel
  let N : Set (Y × (Fin m → ℝ)) := {z | ∀ t : unitInterval,
    (t, z) ∈ e.source ∩ e ⁻¹' O}
  have hN : IsOpen N := htube _ (e.isOpen_inter_preimage hO)
  refine ⟨⟨E, hE, hXE, K, hEo, fun z hz => ?_, fun t x hx => ?_, N, hN, ?_, fun t z hz _ => ?_⟩,
    E, hE, hXE, Subset.rfl, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨hzΩ, hd, -⟩ := (hΨs 0 z).mp (hz 0)
    rw [hK 0 z hd, hH0 _ hd rfl]
    exact h.left_inv hzΩ
  · obtain ⟨y, v⟩ := x
    obtain ⟨hy, hv⟩ := hx
    rw [mem_singleton_iff] at hv
    subst hv
    obtain ⟨-, hx', hxs⟩ := hhΔ ⟨y, hy⟩
    obtain ⟨hd, he⟩ := hHΔ t ⟨y, hy⟩
    rw [hK t _ (by rw [hx']; exact hd), hx', he]
    exact hxs
  · rintro ⟨y, v⟩ ⟨hy, hv⟩ t
    rw [mem_singleton_iff] at hv
    subst hv
    obtain ⟨hΩx, hx', -⟩ := hhΔ ⟨y, hCQ hy⟩
    refine ⟨⟨mem_univ _, hΩx⟩, ?_⟩
    change (t, h (y, 0)) ∈ O
    rw [hx']; exact hOC t ⟨y, hCQ hy⟩ hy
  · have hzN := hz t
    have hzΩ : z ∈ Ω := hzN.1.2
    obtain ⟨hd, he⟩ := hOv _ (show (t, h z) ∈ O from hzN.2)
    rw [hK t z hd, he]
    exact h.left_inv hzΩ
  · obtain ⟨-, hd, -⟩ := (hΨs 0 z).mp (hz 0)
    obtain ⟨-, hd1, -⟩ := (hΨs 1 z).mp (hz 1)
    obtain ⟨h₀, -, -⟩ := hHbase _ hd1
    exact ⟨h₀.choose, mem_univ _⟩
  · obtain ⟨hzΩ, hd, hm⟩ := (hΨs 1 z).mp (hz 1)
    obtain ⟨h₀, h₁, hp⟩ := hHbase _ hd
    have hy : z.1 ∈ ξ₀.total := h₀.choose
    have hy' : (H (1, h z)).2.1 ∈ ξ₁.total := h₁.choose
    have eK : K 1 z = hinv (H (1, h z)).2 := hK 1 z hd
    have hz₀ : z ∈ (ξ₀.stabilize m).total := ⟨hy, mem_univ _⟩
    have hz₁ : K 1 z ∈ (ξ₁.stabilize m).total := by
      rw [eK]; exact ⟨hy', mem_univ _⟩
    refine ⟨hz₁, ?_⟩
    rw [ξ₁.stabilize_proj m hz₁, ξ₀.stabilize_proj m hz₀, eK]
    refine Prod.ext ?_ rfl
    have e1 : ∀ (ξ : NormalMicrobundle Q k) (w : concordanceTotal ε ξ), w.1.1 = 1 →
        ((concordanceMicrobundle hε ξ).projection w).2.1 = ξ.proj w.1.2.1 := by
      intro ξ w h1
      rw [ξ.proj_eq w.2.choose]
      refine congrArg Subtype.val (hε.injective ?_)
      change ε (concordanceBase ξ w).2 = _
      rw [apply_concordanceBase ξ w]
      refine Prod.ext w.2.choose_spec.1.symm ?_
      have key : ∀ (t : ℝ) (a b : Fin m → ℝ), t = 1 → t • a + (1 - t) • b = a := by
        rintro t a b rfl; simp
      exact key _ _ _ (by rw [h1]; rfl)
    have ht1 : (H (1, h z)).1 = 1 := hHtime _ hd
    have a := e1 ξ₁ ⟨_, h₁⟩ ht1
    have c := e1 ξ₀ ⟨_, h₀⟩ rfl
    exact a.symm.trans ((congrArg (fun q => q.2.1) hp).trans c)

end Novikov
