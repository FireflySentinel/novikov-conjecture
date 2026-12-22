module

public import Novikov.Microbundle.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

def manifoldBoundary (m : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] : Set M :=
  {x | ∃ i : Fin m, i.val = 0 ∧ (chartAt (ManifoldHalfSpace m) x x).val i = 0}

structure IsMicrobundleTransverse {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    (m : ℕ) {n : ℕ} (f : C(M, Y)) {X : Set Y} (ξ : NormalMicrobundle X n) (U : Set M)
    (ν : NormalMicrobundle (U ∩ f ⁻¹' X) n) : Prop where
  isOpen : IsOpen U
  total_subset : ν.total ⊆ U
  manifold : Nonempty (ChartedSpace (ManifoldHalfSpace (m - n)) ↥(U ∩ f ⁻¹' X))
  mapsTo : MapsTo f ν.total ξ.total
  projection_comm : ∀ z : ν.total,
    (ξ.bundle.projection ⟨f z, mapsTo z.property⟩ : Y) = f (ν.bundle.projection z).val
  fiber_isOpenEmbedding : ∀ x : ↥(U ∩ f ⁻¹' X), IsOpenEmbedding
    (fun z : {z : ν.total // ν.bundle.projection z = x} =>
      (⟨⟨f z.val.val, mapsTo z.val.property⟩, Subtype.ext ((projection_comm z.val).trans
        (congrArg (fun a : ↥(U ∩ f ⁻¹' X) => f a.val) z.property))⟩ :
        {w : ξ.total // ξ.bundle.projection w = ⟨f x.val, x.property.2⟩}))

def IsTransversalityHomotopy (m : ℕ) {n : ℕ} {M Y : Type} [TopologicalSpace M]
    [TopologicalSpace Y] {f g : C(M, Y)} (F : f.Homotopy g) {X : Set Y}
    (ξ : NormalMicrobundle X n) (C D U V : Set M)
    (ν₀ : NormalMicrobundle (U ∩ f ⁻¹' X) n) : Prop :=
  (∃ W : Set M, IsOpen W ∧ C ∪ Vᶜ ⊆ W ∧ ∀ t : unitInterval, ∀ x ∈ W, F (t, x) = f x) ∧
    ∃ W : Set M, C ∪ D ⊆ W ∧ ∃ ν : NormalMicrobundle (W ∩ g ⁻¹' X) n,
      IsMicrobundleTransverse m g ξ W ν ∧ ν.AgreeNear ν₀ (C ∩ g ⁻¹' X)

def halfSpaceChart (m : ℕ) : OpenPartialHomeomorph (Fin m → ℝ) (ManifoldHalfSpace m) where
  toFun v := ⟨fun i => if i.val = 0 then Real.exp (v i) else v i, fun i hi => by
    simp only [ite_eq_left hi]
    exact (Real.exp_pos _).le⟩
  invFun w i := if i.val = 0 then Real.log (w.val i) else w.val i
  source := univ
  target := {w | ∀ i : Fin m, i.val = 0 → 0 < w.val i}
  map_source' v _ i hi := by
    change 0 < if i.val = 0 then Real.exp (v i) else v i
    rw [ite_eq_left hi]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' v _ := by
    funext i
    by_cases hi : i.val = 0 <;> simp [hi]
  right_inv' w hw := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val = 0
    · simp [hi, Real.exp_log (hw i hi)]
    · simp [hi]
  open_source := isOpen_univ
  open_target := by
    have e : {w : ManifoldHalfSpace m | ∀ i : Fin m, i.val = 0 → 0 < w.val i} =
        ⋂ i : Fin m, {w | i.val = 0 → 0 < w.val i} := by
      ext w
      simp
    rw [e]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i.val = 0
    · simp only [hi, forall_const]
      exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
    · simp [hi]
  continuousOn_toFun := by
    refine (Continuous.subtype_mk (continuous_pi fun i => ?_) _).continuousOn
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      exact Real.continuous_exp.comp (continuous_apply i)
    · simp only [hi, ite_false]
      exact continuous_apply i
  continuousOn_invFun := by
    refine continuousOn_pi.mpr fun i => ?_
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      exact Real.continuousOn_log.comp
        ((continuous_apply i).comp continuous_subtype_val).continuousOn fun w hw => (hw i hi).ne'
    · simp only [hi, ite_false]
      exact ((continuous_apply i).comp continuous_subtype_val).continuousOn

theorem nonempty_halfSpaceCharts (k : ℕ) (X : Type*) [TopologicalSpace X]
    [ChartedSpace (Fin k → ℝ) X] : Nonempty (ChartedSpace (ManifoldHalfSpace k) X) :=
  ⟨{ atlas := range fun x : X => (chartAt (Fin k → ℝ) x).trans (halfSpaceChart k)
     chartAt := fun x => (chartAt (Fin k → ℝ) x).trans (halfSpaceChart k)
     mem_chart_source := fun x => by
       rw [OpenPartialHomeomorph.trans_source]
       exact ⟨mem_chart_source _ x, mem_univ _⟩
     chart_mem_atlas := fun x => mem_range_self x }⟩

namespace Transversality

variable {M : Type} [TopologicalSpace M] {n : ℕ}

structure NormalData (n : ℕ) (L : Set M) where
  total : Set M
  isOpen_total : IsOpen total
  subset_total : L ⊆ total
  retr : M → M
  continuousOn_retr : ContinuousOn retr total
  mapsTo_retr : MapsTo retr total L
  retr_eq : ∀ x ∈ L, retr x = x
  chart : ∀ x ∈ L, ∃ (O : Set M) (c : M → Fin n → ℝ) (h : MapsTo retr O L), IsOpen O ∧ x ∈ O ∧
    O ⊆ total ∧ (∀ y ∈ O, y ∈ L → c y = 0) ∧
    IsOpenEmbedding (fun z : O => ((⟨retr z, h z.2⟩ : L), c z))

namespace NormalData

variable {L : Set M}

def toMicrobundle (d : NormalData n L) : NormalMicrobundle L n where
  total := d.total
  isOpen_total := d.isOpen_total
  bundle :=
    { sectionMap := ⟨fun x => ⟨x, d.subset_total x.2⟩, continuous_subtype_val.subtype_mk _⟩
      projection := ⟨fun z => ⟨d.retr z, d.mapsTo_retr z.2⟩,
        d.continuousOn_retr.domRestrict.subtype_mk _⟩
      projection_section := fun x => Subtype.ext (d.retr_eq x x.2)
      localCoordinates := fun x => by
        obtain ⟨O, c, h, hO, hx, hOt, hc, he⟩ := d.chart x x.2
        let φ : d.total → L × (Fin n → ℝ) := fun z => (⟨d.retr z, d.mapsTo_retr z.2⟩, c z)
        let s : Set d.total := Subtype.val ⁻¹' O
        have hs : IsOpen s := hO.preimage continuous_subtype_val
        have hi : IsOpenEmbedding (s.domRestrict φ) := by
          let ψ : s ≃ₜ O :=
            { toFun := fun z => ⟨z.1.1, z.2⟩
              invFun := fun z => ⟨⟨z.1, hOt z.2⟩, z.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
          exact he.comp ψ.isOpenEmbedding
        have : Nonempty d.total := ⟨⟨x, d.subset_total x.2⟩⟩
        have hinj : InjOn φ s := fun a ha b hb hab =>
          congrArg Subtype.val (hi.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
        refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv φ s)
          (continuousOn_iff_continuous_domRestrict.mpr hi.continuous) hi.isOpenMap hs,
          hx, fun z _ => rfl, fun y hy => ?_⟩
        exact Prod.ext (Subtype.ext (d.retr_eq y y.2)) (hc y hy y.2) }
  section_eq _ := rfl

theorem mem_total (ν : NormalMicrobundle L n) {x : M} (hx : x ∈ L) : x ∈ ν.total := by
  have h := (ν.bundle.sectionMap ⟨x, hx⟩).2
  rwa [ν.section_eq ⟨x, hx⟩] at h

open Classical in
def ofMicrobundle (ν : NormalMicrobundle L n) : NormalData n L where
  total := ν.total
  isOpen_total := ν.isOpen_total
  subset_total _ hx := mem_total ν hx
  retr z := if h : z ∈ ν.total then (ν.bundle.projection ⟨z, h⟩).val else z
  continuousOn_retr := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : ν.total.domRestrict
        (fun z => if h : z ∈ ν.total then (ν.bundle.projection ⟨z, h⟩).val else z) =
        fun z => (ν.bundle.projection z).val := funext fun z => dite_eq_left z.2
    rw [e]
    exact continuous_subtype_val.comp ν.bundle.projection.continuous
  mapsTo_retr z hz := by
    change (if h : z ∈ ν.total then (ν.bundle.projection ⟨z, h⟩).val else z) ∈ L
    rw [dite_eq_left hz]
    exact (ν.bundle.projection ⟨z, hz⟩).2
  retr_eq x hx := by
    have hs : ν.bundle.sectionMap ⟨x, hx⟩ = ⟨x, mem_total ν hx⟩ :=
      Subtype.ext (ν.section_eq ⟨x, hx⟩)
    change (if h : x ∈ ν.total then (ν.bundle.projection ⟨x, h⟩).val else x) = x
    rw [dite_eq_left (mem_total ν hx), ← hs, ν.bundle.projection_section]
  chart x hx := by
    obtain ⟨e, he, hp, hs⟩ := ν.bundle.localCoordinates ⟨x, hx⟩
    let O : Set M := Subtype.val '' e.source
    have hO : IsOpen O := ν.isOpen_total.isOpenMap_subtype_val _ e.open_source
    have hOt : O ⊆ ν.total := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have hm : MapsTo (fun z => if h : z ∈ ν.total then (ν.bundle.projection ⟨z, h⟩).val else z)
        O L := fun z hz => by
      change (if h : z ∈ ν.total then _ else z) ∈ L
      rw [dite_eq_left (hOt hz)]
      exact (ν.bundle.projection ⟨z, hOt hz⟩).2
    refine ⟨O, fun z => if h : z ∈ ν.total then (e ⟨z, h⟩).2 else 0, hm, hO, ?_, hOt, ?_, ?_⟩
    · refine ⟨_, he, ν.section_eq ⟨x, hx⟩⟩
    · intro y hy hyL
      have hyt := hOt hy
      have hsec : ν.bundle.sectionMap ⟨y, hyL⟩ = ⟨y, hyt⟩ := Subtype.ext (ν.section_eq ⟨y, hyL⟩)
      obtain ⟨z, hz, hzy⟩ := hy
      have hzy' : z = ⟨y, hyt⟩ := Subtype.ext hzy
      change (if h : y ∈ ν.total then (e ⟨y, h⟩).2 else 0) = 0
      rw [dite_eq_left hyt, ← hsec, hs ⟨y, hyL⟩ (hsec ▸ hzy' ▸ hz)]
    · let φ : e.source ≃ₜ O := IsEmbedding.subtypeVal.homeomorphImage e.source
      have hψ (z : O) : (φ.symm z).1 = ⟨z.1, hOt z.2⟩ := by
        have h : (φ (φ.symm z)).1 = z.1 := by rw [φ.apply_symm_apply]
        exact Subtype.ext h
      have hi : IsOpenEmbedding (fun z : e.source => e z.1) :=
        e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
      refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp (hi.comp φ.symm.isOpenEmbedding)
      have h₁ := hp _ (φ.symm z).2
      change e (φ.symm z).1 = _
      rw [hψ z] at h₁ ⊢
      refine Prod.ext (h₁.trans (Subtype.ext ?_)) ?_
      · change (ν.bundle.projection ⟨z.1, hOt z.2⟩).val =
          if h : z.1 ∈ ν.total then (ν.bundle.projection ⟨z.1, h⟩).val else z.1
        rw [dite_eq_left (hOt z.2)]
      · change (e ⟨z.1, hOt z.2⟩).2 = if h : z.1 ∈ ν.total then (e ⟨z.1, h⟩).2 else 0
        rw [dite_eq_left (hOt z.2)]

theorem ofMicrobundle_retr (ν : NormalMicrobundle L n) {z : M} (hz : z ∈ ν.total) :
    (ofMicrobundle ν).retr z = (ν.bundle.projection ⟨z, hz⟩).val :=
  dite_eq_left hz

def shrink (d : NormalData n L) (E : Set M) (hE : IsOpen E) (hL : L ⊆ E) : NormalData n L where
  total := d.total ∩ E
  isOpen_total := d.isOpen_total.inter hE
  subset_total := subset_inter d.subset_total hL
  retr := d.retr
  continuousOn_retr := d.continuousOn_retr.mono inter_subset_left
  mapsTo_retr := d.mapsTo_retr.mono_left inter_subset_left
  retr_eq := d.retr_eq
  chart x hx := by
    obtain ⟨O, c, h, hO, hxO, hOt, hc, he⟩ := d.chart x hx
    refine ⟨O ∩ E, c, h.mono_left inter_subset_left, hO.inter hE, ⟨hxO, hL hx⟩,
      inter_subset_inter_left E hOt, fun y hy => hc y hy.1, ?_⟩
    have hi : IsOpenEmbedding (inclusion (inter_subset_left : O ∩ E ⊆ O)) :=
      IsOpenEmbedding.inclusion _ ((hO.inter hE).preimage continuous_subtype_val)
    exact he.comp hi

def restrict (d : NormalData n L) (W : Set M) (hW : IsOpen W) {L' : Set M} (hL' : L' = L ∩ W) :
    NormalData n L' where
  total := d.total ∩ W ∩ d.retr ⁻¹' W
  isOpen_total := by
    have h := (d.continuousOn_retr.mono
      (inter_subset_left (t := W))).isOpen_inter_preimage (d.isOpen_total.inter hW) hW
    exact h
  subset_total x hx := by
    subst hL'
    exact ⟨⟨d.subset_total hx.1, hx.2⟩, by rw [mem_preimage, d.retr_eq x hx.1]; exact hx.2⟩
  retr := d.retr
  continuousOn_retr := d.continuousOn_retr.mono (inter_subset_left.trans inter_subset_left)
  mapsTo_retr z hz := by
    subst hL'
    exact ⟨d.mapsTo_retr hz.1.1, hz.2⟩
  retr_eq x hx := by
    subst hL'
    exact d.retr_eq x hx.1
  chart x hx := by
    subst hL'
    obtain ⟨O, c, h, hO, hxO, hOt, hc, he⟩ := d.chart x hx.1
    let O' : Set M := O ∩ W ∩ d.retr ⁻¹' W
    have hO' : IsOpen O' := by
      have := (d.continuousOn_retr.mono (inter_subset_left.trans hOt)).isOpen_inter_preimage
        (hO.inter hW) hW
      exact this
    have hm : MapsTo d.retr O' (L ∩ W) := fun z hz => ⟨h hz.1.1, hz.2⟩
    have hsub : O' ⊆ O := inter_subset_left.trans inter_subset_left
    refine ⟨O', c, hm, hO', ⟨⟨hxO, hx.2⟩, by rw [mem_preimage, d.retr_eq x hx.1]; exact hx.2⟩,
      inter_subset_inter_left _ (inter_subset_inter_left W hOt), fun y hy hyL => hc y (hsub hy) hyL.1,
      ?_⟩
    let j : ↥(L ∩ W) → L := fun y => ⟨y.1, y.2.1⟩
    have hj : IsEmbedding (Prod.map j (id : (Fin n → ℝ) → Fin n → ℝ)) :=
      (IsEmbedding.inclusion inter_subset_left).prodMap IsEmbedding.id
    have hi : IsOpenEmbedding (inclusion hsub) :=
      IsOpenEmbedding.inclusion _ (hO'.preimage continuous_subtype_val)
    have hc' := he.comp hi
    have hcont : Continuous (fun z : O' => ((⟨d.retr z, hm z.2⟩ : ↥(L ∩ W)), c z)) := by
      have := hc'.continuous
      exact ((continuous_subtype_val.comp (continuous_fst.comp this)).subtype_mk _).prodMk
        (continuous_snd.comp this)
    refine ⟨IsEmbedding.of_comp hcont hj.continuous hc'.isEmbedding, ?_⟩
    have hr : range (fun z : O' => ((⟨d.retr z, hm z.2⟩ : ↥(L ∩ W)), c z)) =
        Prod.map j id ⁻¹' range (fun z : O' => ((⟨d.retr z, h (hsub z.2)⟩ : L), c z)) := by
      ext p
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, rfl⟩
      · rintro ⟨z, hz⟩
        exact ⟨z, Prod.ext (Subtype.ext (congrArg (fun q : L × (Fin n → ℝ) => q.1.1) hz))
          (congrArg (fun q : L × (Fin n → ℝ) => q.2) hz)⟩
    rw [hr]
    exact hc'.isOpen_range.preimage hj.continuous

end NormalData

end Transversality

end Novikov
