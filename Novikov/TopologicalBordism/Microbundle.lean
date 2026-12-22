module

public import Novikov.TopologicalBordism.Charts
public import Novikov.TopologicalBordism.LocalTrivialization

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

def NormalMicrobundle.prodOpen {Y : Type} [TopologicalSpace Y] {X : Set Y} {k : ℕ}
    (ν : NormalMicrobundle X k) (J : Set ℝ) (hJ : IsOpen J) :
    NormalMicrobundle (X ×ˢ J) k where
  total := ν.total ×ˢ J
  isOpen_total := ν.isOpen_total.prod hJ
  bundle :=
    { sectionMap := ⟨fun x => ⟨((ν.bundle.sectionMap ⟨x.val.1, x.property.1⟩).val, x.val.2),
          ⟨(ν.bundle.sectionMap ⟨x.val.1, x.property.1⟩).property, x.property.2⟩⟩,
        Continuous.subtype_mk ((continuous_subtype_val.comp
          (ν.bundle.sectionMap.continuous.comp (Continuous.subtype_mk
            (continuous_fst.comp continuous_subtype_val) _))).prodMk
          (continuous_snd.comp continuous_subtype_val)) _⟩
      projection := ⟨fun z => ⟨((ν.bundle.projection ⟨z.val.1, z.property.1⟩).val, z.val.2),
          ⟨(ν.bundle.projection ⟨z.val.1, z.property.1⟩).property, z.property.2⟩⟩,
        Continuous.subtype_mk ((continuous_subtype_val.comp
          (ν.bundle.projection.continuous.comp (Continuous.subtype_mk
            (continuous_fst.comp continuous_subtype_val) _))).prodMk
          (continuous_snd.comp continuous_subtype_val)) _⟩
      projection_section := fun x => Subtype.ext (Prod.ext
        (congrArg Subtype.val (ν.bundle.projection_section ⟨x.val.1, x.property.1⟩)) rfl)
      localCoordinates := fun x => by
        obtain ⟨e, hx, hp, hs⟩ := ν.bundle.localCoordinates ⟨x.val.1, x.property.1⟩
        let h : (X × (Fin k → ℝ)) × J ≃ₜ ↥(X ×ˢ J) × (Fin k → ℝ) :=
          { toFun := fun w => (⟨(w.1.1.val, w.2.val), ⟨w.1.1.property, w.2.property⟩⟩, w.1.2)
            invFun := fun w => ((⟨w.1.val.1, w.1.property.1⟩, w.2),
              ⟨w.1.val.2, w.1.property.2⟩)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }
        refine ⟨(Homeomorph.Set.prod ν.total J).transOpenPartialHomeomorph
          ((e.prod (OpenPartialHomeomorph.refl J)).transHomeomorph h), ⟨hx, mem_univ _⟩, ?_, ?_⟩
        · intro z hz
          exact Subtype.ext (Prod.ext (congrArg Subtype.val (hp _ hz.1)) rfl)
        · intro y hy
          have hy' := hs ⟨y.val.1, y.property.1⟩ hy.1
          change h (e (ν.bundle.sectionMap ⟨y.val.1, y.property.1⟩), ⟨y.val.2, y.property.2⟩) =
            (y, 0)
          rw [hy']
          rfl }
  section_eq x := Prod.ext (ν.section_eq ⟨x.val.1, x.property.1⟩) rfl

section Union

variable {Y : Type} [TopologicalSpace Y] {X X' L : Set Y} {k : ℕ}
  (ν : NormalMicrobundle X k) (ν' : NormalMicrobundle X' k)

theorem NormalMicrobundle.mem_left_of_mem_total (hd : Disjoint ν.total ν'.total)
    (hL : L = X ∪ X') {y : Y} (hy : y ∈ L) (h : y ∈ ν.total) : y ∈ X := by
  rw [hL] at hy
  exact hy.resolve_right fun h' => disjoint_left.mp hd h (ν'.subset_total h')

omit [TopologicalSpace Y] in
theorem NormalMicrobundle.mem_right_of_notMem (hL : L = X ∪ X') {y : Y} (hy : y ∈ L)
    (h : y ∉ X) : y ∈ X' := by
  rw [hL] at hy
  exact hy.resolve_left h

open scoped Classical in
def NormalMicrobundle.unionSection (hL : L = X ∪ X') (x : L) : ↥(ν.total ∪ ν'.total) :=
  if h : x.val ∈ X then
    ⟨(ν.bundle.sectionMap ⟨x.val, h⟩).val, Or.inl (ν.bundle.sectionMap ⟨x.val, h⟩).property⟩
  else
    ⟨(ν'.bundle.sectionMap ⟨x.val, mem_right_of_notMem hL x.property h⟩).val,
      Or.inr (ν'.bundle.sectionMap ⟨x.val, mem_right_of_notMem hL x.property h⟩).property⟩

open scoped Classical in
def NormalMicrobundle.unionProjection (hL : L = X ∪ X') (z : ↥(ν.total ∪ ν'.total)) : L :=
  if h : z.val ∈ ν.total then
    ⟨(ν.bundle.projection ⟨z.val, h⟩).val,
      hL.symm ▸ Or.inl (ν.bundle.projection ⟨z.val, h⟩).property⟩
  else
    ⟨(ν'.bundle.projection ⟨z.val, z.property.resolve_left h⟩).val,
      hL.symm ▸ Or.inr (ν'.bundle.projection ⟨z.val, z.property.resolve_left h⟩).property⟩

theorem NormalMicrobundle.unionSection_val (hL : L = X ∪ X') (x : L) :
    (unionSection ν ν' hL x).val = x.val := by
  unfold unionSection
  split
  · exact ν.section_eq _
  · exact ν'.section_eq _

theorem NormalMicrobundle.unionProjection_left (hL : L = X ∪ X') (a : ν.total) :
    (unionProjection ν ν' hL ⟨a.val, Or.inl a.property⟩).val = (ν.bundle.projection a).val := by
  unfold unionProjection
  rw [dite_eq_left (show a.val ∈ ν.total from a.property)]

theorem NormalMicrobundle.unionProjection_right (hd : Disjoint ν.total ν'.total)
    (hL : L = X ∪ X') (a : ν'.total) :
    (unionProjection ν ν' hL ⟨a.val, Or.inr a.property⟩).val = (ν'.bundle.projection a).val := by
  unfold unionProjection
  rw [dite_eq_right (show a.val ∉ ν.total from fun h => disjoint_left.mp hd h a.property)]

theorem NormalMicrobundle.continuous_unionSection (hd : Disjoint ν.total ν'.total)
    (hL : L = X ∪ X') : Continuous (unionSection ν ν' hL) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x.val ∈ X
  · have ho : IsOpen {y : L | y.val ∈ ν.total} := ν.isOpen_total.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt (s := {y : L | y.val ∈ ν.total}) ?_
      (ho.mem_nhds (ν.subset_total hx))
    rw [continuousOn_iff_continuous_domRestrict]
    have hm (y : {y : L | y.val ∈ ν.total}) : y.val.val ∈ X :=
      mem_left_of_mem_total ν ν' hd hL y.val.property y.property
    have e : domRestrict {y : L | y.val ∈ ν.total} (unionSection ν ν' hL) = fun y =>
        ⟨(ν.bundle.sectionMap ⟨y.val.val, hm y⟩).val,
          Or.inl (ν.bundle.sectionMap ⟨y.val.val, hm y⟩).property⟩ := by
      funext y
      exact dite_eq_left (hm y)
    rw [e]
    exact Continuous.subtype_mk (continuous_subtype_val.comp (ν.bundle.sectionMap.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))) _
  · have hx' : x.val ∈ X' := mem_right_of_notMem hL x.property hx
    have ho : IsOpen {y : L | y.val ∈ ν'.total} := ν'.isOpen_total.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt (s := {y : L | y.val ∈ ν'.total}) ?_
      (ho.mem_nhds (ν'.subset_total hx'))
    rw [continuousOn_iff_continuous_domRestrict]
    have hn (y : {y : L | y.val ∈ ν'.total}) : y.val.val ∉ X := fun h =>
      disjoint_left.mp hd (ν.subset_total h) y.property
    have e : domRestrict {y : L | y.val ∈ ν'.total} (unionSection ν ν' hL) = fun y =>
        ⟨(ν'.bundle.sectionMap ⟨y.val.val,
            mem_right_of_notMem hL y.val.property (hn y)⟩).val,
          Or.inr (ν'.bundle.sectionMap ⟨y.val.val,
            mem_right_of_notMem hL y.val.property (hn y)⟩).property⟩ := by
      funext y
      exact dite_eq_right (hn y)
    rw [e]
    exact Continuous.subtype_mk (continuous_subtype_val.comp (ν'.bundle.sectionMap.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))) _

theorem NormalMicrobundle.continuous_unionProjection (hd : Disjoint ν.total ν'.total)
    (hL : L = X ∪ X') : Continuous (unionProjection ν ν' hL) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z.val ∈ ν.total
  · have ho : IsOpen {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν.total} :=
      ν.isOpen_total.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt (s := {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν.total}) ?_
      (ho.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    have e : domRestrict {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν.total}
        (unionProjection ν ν' hL) = fun w =>
        ⟨(ν.bundle.projection ⟨w.val.val, w.property⟩).val,
          hL.symm ▸ Or.inl (ν.bundle.projection ⟨w.val.val, w.property⟩).property⟩ := by
      funext w
      exact dite_eq_left w.property
    rw [e]
    exact Continuous.subtype_mk (continuous_subtype_val.comp (ν.bundle.projection.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))) _
  · have hz' : z.val ∈ ν'.total := z.property.resolve_left hz
    have ho : IsOpen {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν'.total} :=
      ν'.isOpen_total.preimage continuous_subtype_val
    refine ContinuousOn.continuousAt (s := {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν'.total}) ?_
      (ho.mem_nhds hz')
    rw [continuousOn_iff_continuous_domRestrict]
    have hn (w : {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν'.total}) : w.val.val ∉ ν.total :=
      fun h => disjoint_left.mp hd h w.property
    have e : domRestrict {w : ↥(ν.total ∪ ν'.total) | w.val ∈ ν'.total}
        (unionProjection ν ν' hL) = fun w =>
        ⟨(ν'.bundle.projection ⟨w.val.val, w.property⟩).val,
          hL.symm ▸ Or.inr (ν'.bundle.projection ⟨w.val.val, w.property⟩).property⟩ := by
      funext w
      exact dite_eq_right (hn w)
    rw [e]
    exact Continuous.subtype_mk (continuous_subtype_val.comp (ν'.bundle.projection.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _))) _

theorem NormalMicrobundle.exists_union_trivialization_left (hd : Disjoint ν.total ν'.total)
    (hL : L = X ∪ X') (x : L) (hx : x.val ∈ X) :
    ∃ e : OpenPartialHomeomorph ↥(ν.total ∪ ν'.total) (L × (Fin k → ℝ)),
      unionSection ν ν' hL x ∈ e.source ∧
      (∀ z ∈ e.source, (e z).1 = unionProjection ν ν' hL z) ∧
      ∀ y, unionSection ν ν' hL y ∈ e.source → e (unionSection ν ν' hL y) = (y, 0) := by
  obtain ⟨e, hx₀, hp, hs⟩ := ν.bundle.localCoordinates ⟨x.val, hx⟩
  have hXL : X ⊆ L := hL.symm ▸ subset_union_left
  have hι : IsOpenEmbedding (inclusion (subset_union_left : ν.total ⊆ ν.total ∪ ν'.total)) :=
    ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact ν.isOpen_total.preimage continuous_subtype_val⟩
  have hj : IsOpenEmbedding (inclusion hXL) := ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    have h : {y : L | y.val ∈ X} = {y : L | y.val ∈ ν.total} := by
      ext y
      exact ⟨fun h => ν.subset_total h, mem_left_of_mem_total ν ν' hd hL y.property⟩
    rw [h]
    exact ν.isOpen_total.preimage continuous_subtype_val⟩
  obtain ⟨e', hm, he⟩ := exists_trivialization_along _ hι _ hj e _ hx₀
  have hsec (y : L) (hy : y.val ∈ X) : unionSection ν ν' hL y =
      inclusion subset_union_left (ν.bundle.sectionMap ⟨y.val, hy⟩) :=
    dite_eq_left hy
  refine ⟨e', (hsec x hx).symm ▸ hm, fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl, hea⟩ := he z hz
    rw [hea]
    refine Subtype.ext ?_
    change (e a).1.val = (unionProjection ν ν' hL ⟨a.val, Or.inl a.property⟩).val
    rw [unionProjection_left, hp a ha]
  · obtain ⟨a, ha, ha', hea⟩ := he _ hy
    have hv : y.val = a.val :=
      (unionSection_val ν ν' hL y).symm.trans (congrArg Subtype.val ha').symm
    have hy' : y.val ∈ X := mem_left_of_mem_total ν ν' hd hL y.property (hv ▸ a.property)
    have haa : a = ν.bundle.sectionMap ⟨y.val, hy'⟩ :=
      hι.injective (ha'.trans (hsec y hy'))
    rw [hea, haa, hs ⟨y.val, hy'⟩ (haa ▸ ha)]

theorem NormalMicrobundle.exists_union_trivialization_right (hd : Disjoint ν.total ν'.total)
    (hL : L = X ∪ X') (x : L) (hx : x.val ∈ X') :
    ∃ e : OpenPartialHomeomorph ↥(ν.total ∪ ν'.total) (L × (Fin k → ℝ)),
      unionSection ν ν' hL x ∈ e.source ∧
      (∀ z ∈ e.source, (e z).1 = unionProjection ν ν' hL z) ∧
      ∀ y, unionSection ν ν' hL y ∈ e.source → e (unionSection ν ν' hL y) = (y, 0) := by
  obtain ⟨e, hx₀, hp, hs⟩ := ν'.bundle.localCoordinates ⟨x.val, hx⟩
  have hXL : X' ⊆ L := hL.symm ▸ subset_union_right
  have hι : IsOpenEmbedding (inclusion (subset_union_right : ν'.total ⊆ ν.total ∪ ν'.total)) :=
    ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact ν'.isOpen_total.preimage continuous_subtype_val⟩
  have hmem (y : L) (h : y.val ∈ ν'.total) : y.val ∈ X' := by
    have e : y.val ∈ X ∪ X' := (Set.ext_iff.mp hL y.val).mp y.property
    exact e.resolve_left fun hX => disjoint_left.mp hd (ν.subset_total hX) h
  have hj : IsOpenEmbedding (inclusion hXL) := ⟨IsEmbedding.inclusion _, by
    rw [range_inclusion]
    have h : {y : L | y.val ∈ X'} = {y : L | y.val ∈ ν'.total} := by
      ext y
      exact ⟨fun h => ν'.subset_total h, hmem y⟩
    rw [h]
    exact ν'.isOpen_total.preimage continuous_subtype_val⟩
  obtain ⟨e', hm, he⟩ := exists_trivialization_along _ hι _ hj e _ hx₀
  have hsec (y : L) (hy : y.val ∈ X') : unionSection ν ν' hL y =
      inclusion subset_union_right (ν'.bundle.sectionMap ⟨y.val, hy⟩) :=
    dite_eq_right fun h => disjoint_left.mp hd (ν.subset_total h) (ν'.subset_total hy)
  refine ⟨e', (hsec x hx).symm ▸ hm, fun z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨a, ha, rfl, hea⟩ := he z hz
    rw [hea]
    refine Subtype.ext ?_
    change (e a).1.val = (unionProjection ν ν' hL ⟨a.val, Or.inr a.property⟩).val
    rw [unionProjection_right ν ν' hd, hp a ha]
  · obtain ⟨a, ha, ha', hea⟩ := he _ hy
    have hv : y.val = a.val :=
      (unionSection_val ν ν' hL y).symm.trans (congrArg Subtype.val ha').symm
    have hy' : y.val ∈ X' := hmem y (hv ▸ a.property)
    have haa : a = ν'.bundle.sectionMap ⟨y.val, hy'⟩ :=
      hι.injective (ha'.trans (hsec y hy'))
    rw [hea, haa, hs ⟨y.val, hy'⟩ (haa ▸ ha)]

def NormalMicrobundle.union (hd : Disjoint ν.total ν'.total) (hL : L = X ∪ X') :
    NormalMicrobundle L k where
  total := ν.total ∪ ν'.total
  isOpen_total := ν.isOpen_total.union ν'.isOpen_total
  bundle :=
    { sectionMap := ⟨unionSection ν ν' hL, continuous_unionSection ν ν' hd hL⟩
      projection := ⟨unionProjection ν ν' hL, continuous_unionProjection ν ν' hd hL⟩
      projection_section := fun x => by
        refine Subtype.ext ?_
        change (unionProjection ν ν' hL (unionSection ν ν' hL x)).val = x.val
        by_cases hx : x.val ∈ X
        · have e : unionSection ν ν' hL x =
              ⟨(ν.bundle.sectionMap ⟨x.val, hx⟩).val,
                Or.inl (ν.bundle.sectionMap ⟨x.val, hx⟩).property⟩ := dite_eq_left hx
          rw [e, unionProjection_left, ν.bundle.projection_section]
        · have hx' : x.val ∈ X' := mem_right_of_notMem hL x.property hx
          have e : unionSection ν ν' hL x =
              ⟨(ν'.bundle.sectionMap ⟨x.val, hx'⟩).val,
                Or.inr (ν'.bundle.sectionMap ⟨x.val, hx'⟩).property⟩ := dite_eq_right hx
          rw [e, unionProjection_right ν ν' hd, ν'.bundle.projection_section]
      localCoordinates := fun x => by
        by_cases hx : x.val ∈ X
        · exact exists_union_trivialization_left ν ν' hd hL x hx
        · exact exists_union_trivialization_right ν ν' hd hL x
            (mem_right_of_notMem hL x.property hx) }
  section_eq x := unionSection_val ν ν' hL x

end Union

end Novikov
