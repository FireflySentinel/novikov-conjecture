module

public import Novikov.Transversality.Steps

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace Novikov.Transversality

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {n : ℕ}

namespace NormalData

variable {L : Set M}

def iUnion {ι : Type*} (O : ι → Set M) (hO : ∀ i, IsOpen (O i))
    (d : ∀ i, NormalData n (L ∩ O i)) (hL : L ⊆ ⋃ i, O i)
    (hr : ∀ i j, EqOn (d i).retr (d j).retr ((d i).total ∩ (d j).total)) : NormalData n L := by
  classical
  let T : Set M := ⋃ i, (d i).total
  let r : M → M := fun z => if h : ∃ i, z ∈ (d i).total then (d h.choose).retr z else z
  have hrd (i) : EqOn r (d i).retr (d i).total := fun z hz => by
    have h : ∃ i, z ∈ (d i).total := ⟨i, hz⟩
    simp only [r, dite_eq_left h]
    exact hr _ _ ⟨h.choose_spec, hz⟩
  have hsub : L ⊆ T := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hL hx)
    exact mem_iUnion.mpr ⟨i, (d i).subset_total ⟨hx, hi⟩⟩
  refine
    { total := T
      isOpen_total := isOpen_iUnion fun i => (d i).isOpen_total
      subset_total := hsub
      retr := r
      continuousOn_retr := fun z hz => ?_
      mapsTo_retr := fun z hz => ?_
      retr_eq := fun x hx => ?_
      chart := fun x hx => ?_ }
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    have h₁ : ContinuousAt (d i).retr z :=
      (d i).continuousOn_retr.continuousAt ((d i).isOpen_total.mem_nhds hi)
    exact (h₁.congr_of_eventuallyEq
      ((hrd i).eventuallyEq_of_mem ((d i).isOpen_total.mem_nhds hi))).continuousWithinAt
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    rw [hrd i hi]
    exact ((d i).mapsTo_retr hi).1
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hL hx)
    rw [hrd i ((d i).subset_total ⟨hx, hi⟩)]
    exact (d i).retr_eq x ⟨hx, hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hL hx)
    obtain ⟨V, c, h, hV, hxV, hVt, hc, hemb⟩ := (d i).chart x ⟨hx, hi⟩
    let V' : Set M := V ∩ O i ∩ (d i).retr ⁻¹' O i
    have hV' : IsOpen V' :=
      ((d i).continuousOn_retr.mono (inter_subset_left.trans hVt)).isOpen_inter_preimage
        (hV.inter (hO i)) (hO i)
    have hsub' : V' ⊆ V := inter_subset_left.trans inter_subset_left
    have hm : MapsTo r V' L := fun z hz => by
      rw [hrd i (hVt (hsub' hz))]
      exact (h (hsub' hz)).1
    refine ⟨V', c, hm, hV', ⟨⟨hxV, hi⟩, by rw [mem_preimage, (d i).retr_eq x ⟨hx, hi⟩]; exact hi⟩,
      fun z hz => mem_iUnion.mpr ⟨i, hVt (hsub' hz)⟩,
      fun y hy hyL => hc y (hsub' hy) ⟨hyL, hy.1.2⟩, ?_⟩
    let j : ↥(L ∩ O i) → L := inclusion inter_subset_left
    have hj : IsOpenEmbedding (Prod.map j (id : (Fin n → ℝ) → Fin n → ℝ)) := by
      refine (IsOpenEmbedding.inclusion inter_subset_left ?_).prodMap IsOpenEmbedding.id
      have : Subtype.val ⁻¹' (L ∩ O i) = (Subtype.val ⁻¹' O i : Set L) := by
        ext y
        exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
      rw [this]
      exact (hO i).preimage continuous_subtype_val
    have hi' : IsOpenEmbedding (inclusion hsub') :=
      IsOpenEmbedding.inclusion _ (hV'.preimage continuous_subtype_val)
    have hcomp := hj.comp (hemb.comp hi')
    refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp hcomp
    exact Prod.ext (Subtype.ext (hrd i (hVt (hsub' z.2))).symm) rfl

theorem iUnion_retr {ι : Type*} (O : ι → Set M) (hO : ∀ i, IsOpen (O i))
    (d : ∀ i, NormalData n (L ∩ O i)) (hL : L ⊆ ⋃ i, O i)
    (hr : ∀ i j, EqOn (d i).retr (d j).retr ((d i).total ∩ (d j).total)) (i : ι) :
    EqOn (NormalData.iUnion O hO d hL hr).retr (d i).retr (d i).total := fun z hz => by
  classical
  have h : ∃ i, z ∈ (d i).total := ⟨i, hz⟩
  change (if h : ∃ i, z ∈ (d i).total then (d h.choose).retr z else z) = _
  rw [dite_eq_left h]
  exact hr _ _ ⟨h.choose_spec, hz⟩

def congr {L' : Set M} (d : NormalData n L) (h : L = L') : NormalData n L' where
  total := d.total
  isOpen_total := d.isOpen_total
  subset_total := h ▸ d.subset_total
  retr := d.retr
  continuousOn_retr := d.continuousOn_retr
  mapsTo_retr := h ▸ d.mapsTo_retr
  retr_eq := h ▸ d.retr_eq
  chart := h ▸ d.chart

open Classical in
def pullRetr (j : N → M) (r : M → M) (z : N) : N :=
  if h : r (j z) ∈ range j then h.choose else z

omit [TopologicalSpace M] [TopologicalSpace N] in
theorem apply_pullRetr {j : N → M} {r : M → M} {z : N} (h : r (j z) ∈ range j) :
    j (pullRetr j r z) = r (j z) := by
  classical
  simp only [pullRetr, dite_eq_left h]
  exact h.choose_spec

def comap (d : NormalData n L) (j : N → M) (hj : IsOpenEmbedding j) (hL : L ⊆ range j) :
    NormalData n (j ⁻¹' L) := by
  let T : Set N := j ⁻¹' d.total
  have hm (z : N) (hz : z ∈ T) : d.retr (j z) ∈ range j := hL (d.mapsTo_retr hz)
  have hjr (z : N) (hz : z ∈ T) : j (pullRetr j d.retr z) = d.retr (j z) := apply_pullRetr (hm z hz)
  have hT : IsOpen T := d.isOpen_total.preimage hj.continuous
  refine
    { total := T
      isOpen_total := hT
      subset_total := fun x hx => d.subset_total hx
      retr := pullRetr j d.retr
      continuousOn_retr := ?_
      mapsTo_retr := fun z hz => ?_
      retr_eq := fun x hx => ?_
      chart := fun x hx => ?_ }
  · refine hj.isInducing.continuousOn_iff.mpr ?_
    exact (d.continuousOn_retr.comp hj.continuous.continuousOn fun z hz => hz).congr
      fun z hz => hjr z hz
  · rw [mem_preimage, hjr z hz]
    exact d.mapsTo_retr hz
  · have hxT : x ∈ T := d.subset_total hx
    exact hj.injective ((hjr x hxT).trans (d.retr_eq _ hx))
  · obtain ⟨V, c, h, hV, hxV, hVt, hc, hemb⟩ := d.chart (j x) hx
    have hV' : IsOpen (j ⁻¹' V) := hV.preimage hj.continuous
    have hsub : j ⁻¹' V ⊆ T := fun z hz => hVt hz
    have hm' : MapsTo (pullRetr j d.retr) (j ⁻¹' V) (j ⁻¹' L) := fun z hz => by
      rw [mem_preimage, hjr z (hsub hz)]
      exact h hz
    refine ⟨j ⁻¹' V, c ∘ j, hm', hV', hxV, hsub, fun y hy hyL => hc _ hy hyL, ?_⟩
    let k : ↥(j ⁻¹' L) → L := fun y => ⟨j y.1, y.2⟩
    have hk : IsEmbedding k :=
      (hj.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict L fun y => y.2
    have hkr : IsOpenEmbedding k := by
      refine ⟨hk, ?_⟩
      have : range k = Subtype.val ⁻¹' range j := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨z, hz⟩
          exact ⟨⟨z, show j z ∈ L from hz ▸ y.2⟩, Subtype.ext hz⟩
      rw [this]
      exact hj.isOpen_range.preimage continuous_subtype_val
    let jV : ↥(j ⁻¹' V) → V := fun z => ⟨j z.1, z.2⟩
    have hjV : IsOpenEmbedding jV := by
      refine ⟨(hj.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict V fun z => z.2, ?_⟩
      have : range jV = Subtype.val ⁻¹' range j := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨_, rfl⟩
        · rintro ⟨z, hz⟩
          exact ⟨⟨z, show j z ∈ V from hz ▸ y.2⟩, Subtype.ext hz⟩
      rw [this]
      exact hj.isOpen_range.preimage continuous_subtype_val
    have hcomp := hemb.comp hjV
    have hK : IsOpenEmbedding (Prod.map k (id : (Fin n → ℝ) → Fin n → ℝ)) :=
      hkr.prodMap IsOpenEmbedding.id
    have he : (fun z : ↥(j ⁻¹' V) => ((⟨d.retr (jV z), h (jV z).2⟩ : L), c (jV z))) =
        Prod.map k id ∘ fun z : ↥(j ⁻¹' V) =>
          ((⟨pullRetr j d.retr z, hm' z.2⟩ : ↥(j ⁻¹' L)), (c ∘ j) z) := by
      funext z
      exact Prod.ext (Subtype.ext (hjr z.1 (hsub z.2)).symm) rfl
    change IsOpenEmbedding (fun z : ↥(j ⁻¹' V) => ((⟨d.retr (jV z), h (jV z).2⟩ : L), c (jV z)))
      at hcomp
    rw [he] at hcomp
    have hcont : Continuous (fun z : ↥(j ⁻¹' V) =>
        ((⟨pullRetr j d.retr z, hm' z.2⟩ : ↥(j ⁻¹' L)), (c ∘ j) z)) :=
      (hK.isInducing.continuous_iff).mpr hcomp.continuous
    refine ⟨IsEmbedding.of_comp hcont hK.continuous hcomp.isEmbedding, ?_⟩
    have hr : range (fun z : ↥(j ⁻¹' V) =>
        ((⟨pullRetr j d.retr z, hm' z.2⟩ : ↥(j ⁻¹' L)), (c ∘ j) z)) =
        Prod.map k id ⁻¹' range (Prod.map k id ∘ fun z : ↥(j ⁻¹' V) =>
          ((⟨pullRetr j d.retr z, hm' z.2⟩ : ↥(j ⁻¹' L)), (c ∘ j) z)) := by
      rw [range_comp, preimage_image_eq _ hK.injective]
    rw [hr]
    exact hcomp.isOpen_range.preimage hK.continuous

def map (d : NormalData n L) (j : M → N) (hj : IsOpenEmbedding j) [Nonempty M] :
    NormalData n (j '' L) := by
  let e := hj.toOpenPartialHomeomorph j
  let r : N → N := fun z => j (d.retr (e.symm z))
  have hsymm (y : M) : e.symm (j y) = y := e.left_inv (by simp [e])
  have hr (y : M) : r (j y) = j (d.retr y) := by
    change j (d.retr (e.symm (j y))) = _
    rw [hsymm]
  refine
    { total := j '' d.total
      isOpen_total := hj.isOpenMap _ d.isOpen_total
      subset_total := image_mono d.subset_total
      retr := r
      continuousOn_retr := ?_
      mapsTo_retr := ?_
      retr_eq := ?_
      chart := ?_ }
  · have h₁ : ContinuousOn e.symm (j '' d.total) :=
      e.continuousOn_symm.mono ((image_subset_range _ _).trans (by simp [e]))
    refine hj.continuous.comp_continuousOn (d.continuousOn_retr.comp h₁ ?_)
    rintro _ ⟨y, hy, rfl⟩
    rw [hsymm]
    exact hy
  · rintro _ ⟨y, hy, rfl⟩
    rw [hr]
    exact mem_image_of_mem j (d.mapsTo_retr hy)
  · rintro _ ⟨y, hy, rfl⟩
    rw [hr, d.retr_eq y hy]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V, c, h, hV, hxV, hVt, hc, hemb⟩ := d.chart x hx
    have hm : MapsTo r (j '' V) (j '' L) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hr]
      exact mem_image_of_mem j (h hy)
    refine ⟨j '' V, fun z => c (e.symm z), hm, hj.isOpenMap _ hV, mem_image_of_mem j hxV,
      image_mono hVt, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', hyy⟩
      obtain rfl := hj.injective hyy
      change c (e.symm (j y')) = 0
      rw [hsymm]
      exact hc _ hy hy'
    · let φV : V ≃ₜ j '' V := hj.isEmbedding.homeomorphImage V
      let φL : L ≃ₜ j '' L := hj.isEmbedding.homeomorphImage L
      have hcomp := (φL.prodCongr (Homeomorph.refl (Fin n → ℝ))).isOpenEmbedding.comp
        (hemb.comp φV.symm.isOpenEmbedding)
      refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp hcomp
      obtain ⟨y, hy⟩ := φV.surjective z
      subst hy
      change (φL ⟨d.retr (φV.symm (φV y)), h (φV.symm (φV y)).2⟩, c (φV.symm (φV y))) = _
      rw [φV.symm_apply_apply]
      refine Prod.ext (Subtype.ext (hr y.1).symm) ?_
      change c y.1 = c (e.symm (j y.1))
      rw [hsymm]

theorem map_retr (d : NormalData n L) (j : M → N) (hj : IsOpenEmbedding j) [Nonempty M] (y : M) :
    (d.map j hj).retr (j y) = j (d.retr y) := by
  exact congrArg (j ∘ d.retr) ((hj.toOpenPartialHomeomorph j).left_inv (show y ∈ _ by simp))

end NormalData

end Novikov.Transversality
