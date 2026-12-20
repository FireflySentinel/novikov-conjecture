module

public import Novikov.RelativePairEquivalence
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

noncomputable section

open CategoryTheory Set TopologicalSpace
open scoped Classical Topology unitInterval

namespace Novikov

structure ManifoldCollar (X : TopCat.{0}) (A : Set X) where
  carrier : Set X
  closed_carrier : IsClosed carrier
  chart : (A × unitInterval) ≃ₜ carrier
  zero_apply (a : A) : (chart (a,0)).1 = a.1
  open_initial : IsOpen ((Subtype.val ∘ chart) '' {p : A × unitInterval | (p.2 : ℝ) < 1})

namespace ManifoldCollar

variable {X : TopCat.{0}} {A : Set X} (C : ManifoldCollar X A)

abbrev embed : A × unitInterval → X := Subtype.val ∘ C.chart

def neighborhood (t : ℝ) : Set X := C.embed '' {p : A × unitInterval | (p.2 : ℝ) < t}

lemma embed_injective : Function.Injective C.embed := Subtype.val_injective.comp C.chart.injective

lemma embed_range : Set.range C.embed = C.carrier := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact (C.chart p).2
  · intro hx
    obtain ⟨y,hy⟩ := C.chart.surjective (⟨x,hx⟩ : C.carrier)
    exact ⟨y,congrArg Subtype.val hy⟩

lemma boundary_subset_neighborhood (t : ℝ) (ht : 0<t) : A ⊆ C.neighborhood t := by
  intro a ha
  refine ⟨(⟨a,ha⟩,0),ht,?_⟩
  exact C.zero_apply ⟨a,ha⟩

lemma neighborhood_mono {s t : ℝ} (h : s ≤ t) : C.neighborhood s ⊆ C.neighborhood t := by
  apply Set.image_mono
  exact fun p hp => lt_of_lt_of_le hp h

lemma neighborhood_subset_carrier (t : ℝ) : C.neighborhood t ⊆ C.carrier := by
  rintro _ ⟨p,hp,rfl⟩
  exact (C.chart p).2

lemma embed_mem_neighborhood_iff (p : A × unitInterval) (t : ℝ) : C.embed p ∈ C.neighborhood t ↔ (p.2 : ℝ) < t := by
  constructor
  · rintro ⟨q,hq,hpq⟩
    rwa [C.embed_injective hpq] at hq
  · exact fun h => ⟨p,h,rfl⟩

lemma embed_mem_boundary_iff (p : A × unitInterval) : C.embed p ∈ A ↔ p.2 = 0 := by
  constructor
  · intro hp
    have he : C.embed (⟨C.embed p,hp⟩,0) = C.embed p := C.zero_apply _
    exact (congrArg Prod.snd (C.embed_injective he)).symm
  · intro hp
    rw [show p=(p.1,0) from Prod.ext rfl hp]
    change (C.chart (p.1,0)).1 ∈ A
    rw [C.zero_apply]
    exact p.1.2

set_option backward.isDefEq.respectTransparency false in
theorem neighborhood_open (t : ℝ) (ht : t ≤ 1) : IsOpen (C.neighborhood t) := by
  let S : Set C.carrier := C.chart '' {p : A × unitInterval | (p.2 : ℝ) < t}
  have hS : IsOpen S := C.chart.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hpre : (Subtype.val : C.carrier → X) ⁻¹' C.neighborhood t = S := by
    ext x
    constructor
    · rintro ⟨p,hp,he⟩
      exact ⟨p,hp,Subtype.ext he⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.mp (hpre ▸ hS : IsOpen ((Subtype.val : C.carrier → X) ⁻¹' C.neighborhood t))
  have hEq : C.neighborhood t = U ∩ C.neighborhood 1 := by
    ext x
    constructor
    · intro hx
      have hxc := C.neighborhood_subset_carrier t hx
      let xx : C.carrier := ⟨x,hxc⟩
      have hh : xx ∈ (Subtype.val : C.carrier → X) ⁻¹' U := by rw [he]; exact hx
      exact ⟨hh,C.neighborhood_mono ht hx⟩
    · rintro ⟨hxU,hxV⟩
      have hxc := C.neighborhood_subset_carrier 1 hxV
      let xx : C.carrier := ⟨x,hxc⟩
      have hh : xx ∈ (Subtype.val : C.carrier → X) ⁻¹' U := hxU
      rw [he] at hh
      exact hh
  rw [hEq]
  exact hU.inter C.open_initial

lemma neighborhood_frontier_parameter (x : X) (hx : x ∈ C.carrier) (hnot : x ∉ C.neighborhood 1) :
    (C.chart.symm ⟨x,hx⟩).2 = 1 := by
  let p := C.chart.symm ⟨x,hx⟩
  have hp : C.embed p = x := congrArg Subtype.val (C.chart.apply_symm_apply ⟨x,hx⟩)
  rw [←hp,C.embed_mem_neighborhood_iff] at hnot
  apply Subtype.ext
  exact le_antisymm p.2.2.2 (le_of_not_gt hnot)

def contractParameter (t s : unitInterval) : unitInterval :=
  ⟨(t : ℝ)*(s : ℝ),mul_nonneg t.2.1 s.2.1,by nlinarith [t.2.2,s.2.2,mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1]⟩

lemma contractParameter_mem {t : ℝ} (r s : unitInterval) (hs : (s : ℝ)<t) : (contractParameter r s : ℝ) < t := by
  have hle : (r:ℝ)*(s:ℝ) ≤ (s:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr r.2.2) s.2.1]
  exact lt_of_le_of_lt hle hs

set_option backward.isDefEq.respectTransparency false in
def neighborhoodRetraction (t : ℝ) : C.neighborhood t → A :=
  fun x => (C.chart.symm ⟨x.1,C.neighborhood_subset_carrier t x.2⟩).1

lemma neighborhoodRetraction_continuous (t : ℝ) : Continuous (C.neighborhoodRetraction t) :=
  continuous_fst.comp (C.chart.symm.continuous.comp (continuous_subtype_val.subtype_mk _))

set_option backward.isDefEq.respectTransparency false in
def neighborhoodHomotopyEquiv (t : ℝ) (ht : 0<t) : ContinuousMap.HomotopyEquiv A (C.neighborhood t) where
  toFun := ⟨fun a => ⟨a.1,C.boundary_subset_neighborhood t ht a.2⟩,continuous_subtype_val.subtype_mk _⟩
  invFun := ⟨C.neighborhoodRetraction t,C.neighborhoodRetraction_continuous t⟩
  left_inv := by
    have h : (⟨C.neighborhoodRetraction t,C.neighborhoodRetraction_continuous t⟩ : C(C.neighborhood t,A)).comp
        ⟨fun a => ⟨a.1,C.boundary_subset_neighborhood t ht a.2⟩,continuous_subtype_val.subtype_mk _⟩ = ContinuousMap.id A := by
      ext a
      change (C.chart.symm ⟨a.1,C.neighborhood_subset_carrier t (C.boundary_subset_neighborhood t ht a.2)⟩).1.1 = a.1
      have hea : (⟨a.1,C.neighborhood_subset_carrier t (C.boundary_subset_neighborhood t ht a.2)⟩ : C.carrier) = C.chart (a,0) := Subtype.ext (C.zero_apply a).symm
      rw [hea,C.chart.symm_apply_apply]
    rw [h]
  right_inv := by
    let p (x : C.neighborhood t) : A × unitInterval := C.chart.symm ⟨x.1,C.neighborhood_subset_carrier t x.2⟩
    have hp (x : C.neighborhood t) : C.embed (p x) = x.1 := congrArg Subtype.val (C.chart.apply_symm_apply _)
    have hpt (x : C.neighborhood t) : ((p x).2 : ℝ) < t := by rw [←C.embed_mem_neighborhood_iff,hp]; exact x.2
    have hpc : Continuous p := C.chart.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
    refine ⟨{
      toFun := fun z => ⟨C.embed ((p z.2).1,contractParameter z.1 (p z.2).2), (C.embed_mem_neighborhood_iff _ t).mpr (contractParameter_mem _ _ (hpt z.2))⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · apply Continuous.subtype_mk
      apply (continuous_subtype_val.comp C.chart.continuous).comp
      apply (continuous_fst.comp (hpc.comp continuous_snd)).prodMk
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp (continuous_snd.comp (hpc.comp continuous_snd)))
    · intro x
      apply Subtype.ext
      change C.embed ((p x).1,contractParameter 0 (p x).2) = (p x).1.1
      rw [show contractParameter 0 (p x).2 = 0 from Subtype.ext (zero_mul _)]
      exact C.zero_apply _
    · intro x
      apply Subtype.ext
      change C.embed ((p x).1,contractParameter 1 (p x).2) = x.1
      rw [show contractParameter 1 (p x).2 = (p x).2 from Subtype.ext (one_mul _)]
      exact hp x

def pushParameter (s t : unitInterval) : unitInterval :=
  ⟨(t:ℝ)+(s:ℝ)/2*(1-(t:ℝ)),by nlinarith [mul_nonneg s.2.1 (sub_nonneg.mpr t.2.2),t.2.1],by nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) (sub_nonneg.mpr t.2.2),t.2.2]⟩

@[simp] lemma pushParameter_zero (t : unitInterval) : pushParameter 0 t = t := by apply Subtype.ext; simp [pushParameter]
@[simp] lemma pushParameter_at_one (s : unitInterval) : pushParameter s 1 = 1 := by apply Subtype.ext; simp [pushParameter]

lemma pushParameter_ne_zero (s t : unitInterval) (hs : s ≠ 0 ∨ t ≠ 0) : pushParameter s t ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  change (t:ℝ)+(s:ℝ)/2*(1-(t:ℝ)) = 0 at he
  have hnonneg : 0 ≤ (s:ℝ)/2*(1-(t:ℝ)) := mul_nonneg (by linarith [s.2.1]) (by linarith [t.2.2])
  have ht : (t:ℝ) = 0 := by linarith [t.2.1]
  have hs' : (s:ℝ) = 0 := by rw [ht] at he; linarith
  exact hs.elim (fun hne => hne (Subtype.ext hs')) (fun hne => hne (Subtype.ext ht))

def collarPush (z : unitInterval × X) : X :=
  if h : z.2 ∈ C.carrier then
    let p := C.chart.symm ⟨z.2,h⟩
    C.embed (p.1,pushParameter z.1 p.2)
  else z.2

lemma collarPush_on_carrier (z : unitInterval × X) (h : z.2 ∈ C.carrier) :
    C.collarPush z = C.embed ((C.chart.symm ⟨z.2,h⟩).1,pushParameter z.1 (C.chart.symm ⟨z.2,h⟩).2) := by simp [collarPush,h]

lemma collarPush_zero (x : X) : C.collarPush (0,x) = x := by
  by_cases hx : x ∈ C.carrier
  · rw [C.collarPush_on_carrier _ hx,pushParameter_zero]
    exact congrArg Subtype.val (C.chart.apply_symm_apply ⟨x,hx⟩)
  · simp [collarPush,hx]

lemma collarPush_mem_interior (s : unitInterval) (x : X) (h : s ≠ 0 ∨ x ∉ A) : C.collarPush (s,x) ∈ Aᶜ := by
  by_cases hx : x ∈ C.carrier
  · rw [C.collarPush_on_carrier _ hx,Set.mem_compl_iff,C.embed_mem_boundary_iff]
    apply pushParameter_ne_zero
    refine h.imp id ?_
    intro hn hz
    apply hn
    let p := C.chart.symm ⟨x,hx⟩
    have hp : C.embed p = x := congrArg Subtype.val (C.chart.apply_symm_apply _)
    rw [←hp,C.embed_mem_boundary_iff]
    exact hz
  · rw [collarPush,dite_eq_right hx]
    intro ha
    exact hx (C.neighborhood_subset_carrier 1 (C.boundary_subset_neighborhood 1 zero_lt_one ha))

set_option backward.isDefEq.respectTransparency false in
theorem collarPush_continuous : Continuous C.collarPush := by
  let S : Set (unitInterval × X) := Prod.snd ⁻¹' C.carrier
  have hS : IsClosed S := C.closed_carrier.preimage continuous_snd
  let f (z : unitInterval × X) := if h : z.2 ∈ C.carrier then C.embed ((C.chart.symm ⟨z.2,h⟩).1,pushParameter z.1 (C.chart.symm ⟨z.2,h⟩).2) else z.2
  have hEq : C.collarPush = S.piecewise f Prod.snd := by
    funext z
    by_cases hz : z ∈ S
    · rw [Set.piecewise_eq_of_mem S f Prod.snd hz]
      rfl
    · rw [Set.piecewise_eq_of_notMem S f Prod.snd hz]
      exact dite_eq_right hz
  rw [hEq]
  apply continuous_piecewise
  · intro z hz
    have hzc : z ∈ S := by rw [←hS.closure_eq]; exact frontier_subset_closure hz
    have hzV : z.2 ∉ C.neighborhood 1 := by
      intro hV
      apply hz.2
      have ho : IsOpen (Prod.snd ⁻¹' C.neighborhood 1 : Set (unitInterval × X)) := C.open_initial.preimage continuous_snd
      exact (interior_maximal (Set.preimage_mono (C.neighborhood_subset_carrier 1)) ho) hV
    have hp := C.neighborhood_frontier_parameter z.2 hzc hzV
    rw [show f z = C.embed ((C.chart.symm ⟨z.2,hzc⟩).1,pushParameter z.1 (C.chart.symm ⟨z.2,hzc⟩).2) from C.collarPush_on_carrier z hzc,hp,pushParameter_at_one]
    rw [←hp]
    exact congrArg Subtype.val (C.chart.apply_symm_apply ⟨z.2,hzc⟩)
  · rw [hS.closure_eq,continuousOn_iff_continuous_domRestrict]
    let p (z : S) := C.chart.symm (⟨z.1.2,z.2⟩ : C.carrier)
    have hp : Continuous p := C.chart.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    have hEq' : Set.domRestrict S f = fun z : S => C.embed ((p z).1,pushParameter z.1.1 (p z).2) := by
      funext z
      exact C.collarPush_on_carrier z.1 z.2
    rw [hEq']
    apply (continuous_subtype_val.comp C.chart.continuous).comp
    apply (continuous_fst.comp hp).prodMk
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp (continuous_snd.comp hp)).add (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).div_const 2).mul (continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp hp)))))
  · exact continuous_snd.continuousOn

set_option backward.isDefEq.respectTransparency false in
def interiorHomotopyEquiv : ContinuousMap.HomotopyEquiv (↥(Aᶜ)) X where
  toFun := ⟨Subtype.val,continuous_subtype_val⟩
  invFun := ⟨fun x => ⟨C.collarPush (1,x),C.collarPush_mem_interior 1 x (Or.inl one_ne_zero)⟩,(C.collarPush_continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun z => ⟨C.collarPush (unitInterval.symm z.1,z.2.1),C.collarPush_mem_interior _ _ (Or.inr z.2.2)⟩
    continuous_toFun := (C.collarPush_continuous.comp (unitInterval.continuous_symm.comp continuous_fst |>.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := by intro x; apply Subtype.ext; change C.collarPush (unitInterval.symm 0,x.1) = C.collarPush (1,x.1); rw [unitInterval.symm_zero]
    map_one_left := by intro x; apply Subtype.ext; change C.collarPush (unitInterval.symm 1,x.1) = x.1; rw [unitInterval.symm_one,C.collarPush_zero] }⟩
  right_inv := ⟨{
    toFun := fun z => C.collarPush (unitInterval.symm z.1,z.2)
    continuous_toFun := C.collarPush_continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := by intro x; change C.collarPush (unitInterval.symm 0,x) = C.collarPush (1,x); rw [unitInterval.symm_zero]
    map_one_left := by intro x; change C.collarPush (unitInterval.symm 1,x) = x; rw [unitInterval.symm_one,C.collarPush_zero] }⟩

end ManifoldCollar

end Novikov
