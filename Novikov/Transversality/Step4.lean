module

public import Novikov.Transversality.Open
public import Novikov.Transversality.Transfer
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter

namespace Novikov.Transversality

variable {m n : ℕ}

theorem exists_colouring {M J : Type*} [TopologicalSpace M] (v R : J → Set M)
    (hv : LocallyFinite v) (hvR : ∀ j, v j ⊆ R j)
    (hσ : ∀ j, SigmaCompactSpace (R j)) :
    ∃ e : J → ℕ, ∀ j k, e j = e k → (v j ∩ v k).Nonempty → j = k := by
  let A : J → J → Prop := fun j k => (v j ∩ v k).Nonempty
  have hsym (j k) (h : A j k) : A k j := by
    change (v k ∩ v j).Nonempty
    rwa [inter_comm]
  have hcount (j : J) : {k | A j k}.Countable := by
    let I := {k // A j k}
    have hlf : LocallyFinite fun k : I => (Subtype.val ⁻¹' v k.1 : Set (R j)) :=
      (hv.comp_injective Subtype.val_injective).preimage_continuous continuous_subtype_val
    have hne (k : I) : (Subtype.val ⁻¹' v k.1 : Set (R j)).Nonempty := by
      obtain ⟨x, hxj, hxk⟩ := k.2
      exact ⟨⟨x, hvR j hxj⟩, hxk⟩
    have := countable_univ_iff.mp (hlf.countable_univ hne)
    exact countable_coe_iff.mp this
  let s : Setoid J := Relation.EqvGen.setoid A
  have hclass (q : Quotient s) : Countable {k // Quotient.mk s k = q} := by
    obtain ⟨j, rfl⟩ := Quotient.exists_rep q
    let B : ℕ → Set J := fun N => Nat.rec {j} (fun _ S => S ∪ ⋃ i ∈ S, {k | A i k}) N
    have hB (N : ℕ) : (B N).Countable := by
      induction N with
      | zero => exact countable_singleton j
      | succ N ih => exact ih.union (ih.biUnion fun i _ => hcount i)
    have hU : (⋃ N, B N).Countable := countable_iUnion hB
    have hstep (a b : J) (hab : A a b) (ha : a ∈ ⋃ N, B N) : b ∈ ⋃ N, B N := by
      obtain ⟨N, hN⟩ := mem_iUnion.mp ha
      exact mem_iUnion.mpr ⟨N + 1, Or.inr (mem_biUnion hN hab)⟩
    have hclosed (a b : J) (h : Relation.EqvGen A a b) :
        (a ∈ ⋃ N, B N) ↔ (b ∈ ⋃ N, B N) := by
      induction h with
      | rel a b hab => exact ⟨hstep a b hab, hstep b a (hsym a b hab)⟩
      | refl a => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hsub : {k | Quotient.mk s k = Quotient.mk s j} ⊆ ⋃ N, B N := fun k hk =>
      (hclosed k j (Quotient.exact hk)).mpr (mem_iUnion.mpr ⟨0, rfl⟩)
    exact (hU.mono hsub).to_subtype
  have hinj (q : Quotient s) : ∃ f : {k // Quotient.mk s k = q} → ℕ, Injective f :=
    Countable.exists_injective_nat _
  choose f hf using hinj
  refine ⟨fun j => f (Quotient.mk s j) ⟨j, rfl⟩, fun j k he hjk => ?_⟩
  have hq : Quotient.mk s k = Quotient.mk s j :=
    Quotient.sound (Relation.EqvGen.rel _ _ (hsym j k hjk))
  have key (q : Quotient s) (h : Quotient.mk s k = q) :
      f (Quotient.mk s k) ⟨k, rfl⟩ = f q ⟨k, h⟩ := by
    subst h
    rfl
  exact congrArg Subtype.val (hf _ (he.trans (key _ hq)))

structure ChartCover (m n : ℕ) {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace (Fin m → ℝ) M] {X : Set Y} (ξ : NormalMicrobundle X n) (f : C(M, Y))
    (D V : Set M) where
  index : Type
  center : index → M
  core : index → Set M
  inner : index → Set M
  outer : index → Set M
  dom : index → Set M
  base : index → Set X
  triv : ∀ j, base j × (Fin n → ℝ) → ξ.total
  isOpenEmbedding_triv : ∀ j, IsOpenEmbedding (triv j)
  triv_zero : ∀ j (b : base j), (triv j (b, 0)).1 = b.1.1
  triv_proj : ∀ j (b : base j) v, ξ.bundle.projection (triv j (b, v)) = b.1
  isOpen_base : ∀ j, IsOpen (base j)
  isOpen_core : ∀ j, IsOpen (core j)
  isOpen_inner : ∀ j, IsOpen (inner j)
  isOpen_outer : ∀ j, IsOpen (outer j)
  isOpen_dom : ∀ j, IsOpen (dom j)
  core_inner : ∀ j, closure (core j) ⊆ inner j
  inner_outer : ∀ j, closure (inner j) ⊆ outer j
  outer_dom : ∀ j, closure (outer j) ⊆ dom j
  dom_chart : ∀ j, closure (dom j) ⊆ (chartAt (Fin m → ℝ) (center j)).source
  dom_V : ∀ j, closure (dom j) ⊆ V
  locallyFinite : LocallyFinite fun j => closure (dom j)
  initial : ∀ j, ∀ x ∈ closure (dom j), ∃ h : f x ∈ ξ.total,
    ξ.bundle.projection ⟨f x, h⟩ ∈ base j
  covers : ∀ x ∈ D, f x ∈ X → x ∈ ⋃ j, core j
  colour : index → ℕ
  disjoint : ∀ j k, colour j = colour k → (closure (dom j) ∩ closure (dom k)).Nonempty → j = k

theorem nonempty_chartCover {M Y : Type} [TopologicalSpace M] [MetrizableSpace M]
    [ChartedSpace (Fin m → ℝ) M] [TopologicalSpace Y] {X : Set Y} (hX : IsClosed X)
    (ξ : NormalMicrobundle X n) (f : C(M, Y)) {D V : Set M} (hD : IsClosed D) (hV : IsOpen V)
    (hDV : D ⊆ V) : Nonempty (ChartCover m n ξ f D V) := by
  let := metrizableSpaceMetric M
  let Z : Set M := D ∩ f ⁻¹' X
  have hZ : IsClosed Z := hD.inter (hX.preimage f.continuous)
  have hb (x : Z) : (⟨f x.1, x.2.2⟩ : X) ∈ (univ : Set X) := mem_univ _
  choose t ht using fun x : Z => ξ.bundle.exists_trivialization ⟨f x.1, x.2.2⟩
  have htgt (x : Z) (p : (t x).base × (Fin n → ℝ)) :
      ((p.1 : X), p.2) ∈ (t x).coordinates.target := by
    rw [(t x).target_eq]
    exact ⟨p.1.2, mem_univ _⟩
  let β (x : Z) (p : (t x).base × (Fin n → ℝ)) : ξ.total :=
    (t x).coordinates.symm ((p.1 : X), p.2)
  have hβ (x : Z) : IsOpenEmbedding (β x) := by
    have h₁ : IsOpenEmbedding (fun p : (t x).base × (Fin n → ℝ) => ((p.1 : X), p.2)) :=
      (t x).open_base.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    let h₂ : (t x).base × (Fin n → ℝ) → (t x).coordinates.target := fun p => ⟨_, htgt x p⟩
    have h₃ : IsOpenEmbedding h₂ := by
      refine IsOpenEmbedding.of_comp h₂ (t x).coordinates.open_target.isOpenEmbedding_subtypeVal
        ?_
      exact h₁
    exact (t x).coordinates.open_source.isOpenEmbedding_subtypeVal.comp
      ((t x).coordinates.toHomeomorphSourceTarget.symm.isOpenEmbedding.comp h₃)
  have hβ0 (x : Z) (b : (t x).base) : (β x (b, 0)).1 = b.1.1 := by
    have h₁ := (t x).section_mem b.1 b.2
    have h₂ : β x (b, 0) = ξ.bundle.sectionMap b.1 := by
      change (t x).coordinates.symm ((b : X), 0) = _
      rw [← (t x).section_eq b.1 b.2, (t x).coordinates.left_inv h₁]
    rw [h₂]
    exact ξ.section_eq b.1
  have hβp (x : Z) (b : (t x).base) (v : Fin n → ℝ) :
      ξ.bundle.projection (β x (b, v)) = b.1 := by
    have h₁ := (t x).coordinates.map_target (htgt x (b, v))
    have h₂ := (t x).projection_eq _ h₁
    rw [(t x).coordinates.right_inv (htgt x (b, v))] at h₂
    exact h₂.symm
  let T (x : Z) : Set Y := Subtype.val '' (ξ.bundle.projection ⁻¹' (t x).base)
  have hT (x : Z) : IsOpen (T x) := ξ.isOpen_total.isOpenMap_subtype_val _
    ((t x).open_base.preimage ξ.bundle.projection.continuous)
  have hxT (x : Z) : f x.1 ∈ T x := by
    have hmem : f x.1 ∈ ξ.total := NormalData.mem_total ξ x.2.2
    have hsec : ξ.bundle.sectionMap ⟨f x.1, x.2.2⟩ = ⟨f x.1, hmem⟩ :=
      Subtype.ext (ξ.section_eq ⟨f x.1, x.2.2⟩)
    refine ⟨⟨f x.1, hmem⟩, ?_, rfl⟩
    rw [mem_preimage, ← hsec, ξ.bundle.projection_section]
    exact ht x
  let R (x : Z) : Set M := (chartAt (Fin m → ℝ) x.1).source ∩ V ∩ f ⁻¹' T x
  have hR (x : Z) : IsOpen (R x) :=
    ((chartAt (Fin m → ℝ) x.1).open_source.inter hV).inter ((hT x).preimage f.continuous)
  have hZR : Z ⊆ ⋃ x, R x := fun x hx => mem_iUnion.mpr
    ⟨⟨x, hx⟩, ⟨mem_chart_source _ x, hDV hx.1⟩, hxT ⟨x, hx⟩⟩
  obtain ⟨v, hv, hZv, hvlf, hvR⟩ := precise_refinement_set hZ R hR hZR
  have shrink (w : Z → Set M) (hw : ∀ x, IsOpen (w x)) (hlf : LocallyFinite w)
      (hZw : Z ⊆ ⋃ x, w x) : ∃ w' : Z → Set M, Z ⊆ ⋃ x, w' x ∧ (∀ x, IsOpen (w' x)) ∧
        (∀ x, closure (w' x) ⊆ w x) ∧ LocallyFinite w' := by
    obtain ⟨w', h₁, h₂, h₃⟩ := exists_subset_iUnion_closure_subset hZ hw
      (fun y _ => hlf.point_finite y) hZw
    exact ⟨w', h₁, h₂, h₃, hlf.subset fun x => subset_closure.trans (h₃ x)⟩
  obtain ⟨d, hZd, hd, hdv, hdlf⟩ := shrink v hv hvlf hZv
  obtain ⟨o, hZo, ho, hod, holf⟩ := shrink d hd hdlf hZd
  obtain ⟨i, hZi, hi, hio, hilf⟩ := shrink o ho holf hZo
  obtain ⟨c, hZc, hc, hci, -⟩ := shrink i hi hilf hZi
  have hσ (x : Z) : SigmaCompactSpace (R x) := by
    let e := chartAt (Fin m → ℝ) x.1
    have hsub : R x ⊆ e.source := fun y hy => hy.1.1
    let k := e.homeomorphOfImageSubsetSource hsub rfl
    have ho : IsOpen (e '' R x) := e.isOpen_image_of_subset_source (hR x) hsub
    have : LocallyCompactSpace (e '' R x) := ho.locallyCompactSpace
    have : SigmaCompactSpace (e '' R x) := sigmaCompactSpace_of_locallyCompact_secondCountable
    exact k.isClosedEmbedding.sigmaCompactSpace
  obtain ⟨col, hcol⟩ := exists_colouring v R hvlf hvR hσ
  have hdv' (x : Z) : closure (d x) ⊆ R x := (hdv x).trans (hvR x)
  refine ⟨{
    index := Z
    center := fun x => x.1
    core := c
    inner := i
    outer := o
    dom := d
    base := fun x => (t x).base
    triv := β
    isOpenEmbedding_triv := hβ
    triv_zero := hβ0
    triv_proj := hβp
    isOpen_base := fun x => (t x).open_base
    isOpen_core := hc
    isOpen_inner := hi
    isOpen_outer := ho
    isOpen_dom := hd
    core_inner := hci
    inner_outer := hio
    outer_dom := hod
    dom_chart := fun x y hy => (hdv' x hy).1.1
    dom_V := fun x y hy => (hdv' x hy).1.2
    locallyFinite := hvlf.subset hdv
    initial := fun x y hy => by
      obtain ⟨w, hw, hwy⟩ := (hdv' x hy).2
      refine ⟨hwy ▸ w.2, ?_⟩
      have h : (⟨f y, hwy ▸ w.2⟩ : ξ.total) = w := Subtype.ext hwy.symm
      rw [h]
      exact hw
    covers := fun x hx hfx => hZc ⟨hx, hfx⟩
    colour := col
    disjoint := fun j k hjk hne => hcol j k hjk
      (hne.mono (inter_subset_inter (hdv j) (hdv k))) }⟩

structure Stage {m n : ℕ} {M Y : Type} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    [TopologicalSpace Y] {X : Set Y} {ξ : NormalMicrobundle X n} {f : C(M, Y)} {D V : Set M}
    (K : ChartCover m n ξ f D V) (C : Set M) (r₀ : M → M) (T₀ : Set M) (N : ℕ) where
  map : C(M, Y)
  set : Set M
  data : NormalData n (set ∩ map ⁻¹' X)
  transverse : IsMicrobundleTransverse m map ξ set data.toMicrobundle
  sub_set : C ∪ (⋃ (j) (_ : K.colour j < N), closure (K.core j)) ⊆ set
  adapted : ∀ j, ∀ x ∈ closure (K.dom j), ∃ h : map x ∈ ξ.total,
    ξ.bundle.projection ⟨map x, h⟩ ∈ K.base j
  zeros : ∀ x ∈ D, map x ∈ X → x ∈ ⋃ j, K.core j
  agree : ∃ G : Set M, IsOpen G ∧ C ∩ map ⁻¹' X ⊆ G ∧ G ⊆ data.total ∧ G ⊆ T₀ ∧
    EqOn data.retr r₀ G

def ChartCover.block {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace (Fin m → ℝ) M] {X : Set Y} {ξ : NormalMicrobundle X n} {f : C(M, Y)}
    {D V : Set M} (K : ChartCover m n ξ f D V) (N : ℕ) : Set M :=
  ⋃ j : {j // K.colour j = N}, closure (K.dom j.1)

theorem exists_next_stage (h1 : StepOne m n) {M Y : Type} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (Fin m → ℝ) M] [TopologicalSpace Y] {X : Set Y}
    (hX : IsClosed X) {ξ : NormalMicrobundle X n} {f : C(M, Y)} {D V : Set M}
    (K : ChartCover m n ξ f D V) {C : Set M} (hC : IsClosed C) (hD : IsClosed D) (r₀ : M → M)
    (T₀ : Set M) (N : ℕ) (s : Stage K C r₀ T₀ N) :
    ∃ (s' : Stage K C r₀ T₀ (N + 1)) (H : s.map.Homotopy s'.map),
      (∃ W : Set M, IsOpen W ∧ C ∪ Vᶜ ⊆ W ∧ ∀ t : unitInterval, ∀ x ∈ W, H (t, x) = s.map x) ∧
      (∀ t : unitInterval, ∀ x ∉ K.block N, H (t, x) = s.map x) ∧
      (∀ x ∉ K.block N, (x ∈ s'.set ↔ x ∈ s.set)) ∧
      (∀ z ∉ K.block N, ((z ∈ s.data.total ∧ s.data.retr z ∉ K.block N) ↔
        (z ∈ s'.data.total ∧ s'.data.retr z ∉ K.block N))) ∧
      (∀ z ∈ s.data.total, z ∈ s'.data.total → z ∉ K.block N → s'.data.retr z = s.data.retr z) ∧
      (∀ x ∉ K.block N, ∀ z ∈ s'.data.total, s'.data.retr z = x →
        z ∈ s.data.total ∧ s.data.retr z = x) := by
  classical
  let := metrizableSpaceMetric M
  let J := {j // K.colour j = N}
  have hJinj : Injective (Subtype.val : J → K.index) := Subtype.val_injective
  have hlfd : LocallyFinite fun j : J => closure (K.dom j.1) :=
    K.locallyFinite.comp_injective hJinj
  have hdisj (j k : J) (x : M) (hj : x ∈ closure (K.dom j.1)) (hk : x ∈ closure (K.dom k.1)) :
      j = k :=
    Subtype.ext (K.disjoint j.1 k.1 (j.2.trans k.2.symm) ⟨x, hj, hk⟩)
  have hodd (j : J) : closure (K.outer j.1) ⊆ K.dom j.1 := K.outer_dom j.1
  have hio (j : J) : closure (K.inner j.1) ⊆ K.outer j.1 := K.inner_outer j.1
  have hinner_dom (j : J) : closure (K.inner j.1) ⊆ K.dom j.1 :=
    (hio j).trans (subset_closure.trans (hodd j))
  have hdomB (j : J) : closure (K.dom j.1) ⊆ K.block N :=
    subset_iUnion (fun j : J => closure (K.dom j.1)) j
  let A : Set M := ⋃ j : J, closure (K.inner j.1)
  let A' : Set M := ⋃ j : J, closure (K.outer j.1)
  have hlf_sub (w : J → Set M) (hw : ∀ j, w j ⊆ K.dom j.1) :
      LocallyFinite fun j => closure (w j) :=
    hlfd.subset fun j => closure_mono (hw j)
  have hA : IsClosed A := (hlf_sub _ fun j => subset_closure.trans (hinner_dom j)).isClosed_iUnion
    fun _ => isClosed_closure
  have hA' : IsClosed A' := (hlf_sub _ fun j => subset_closure.trans (hodd j)).isClosed_iUnion
    fun _ => isClosed_closure
  have hAB : A ⊆ K.block N := iUnion_mono fun j => (hinner_dom j).trans subset_closure
  have hA'B : A' ⊆ K.block N := iUnion_mono fun j => (hodd j).trans subset_closure
  let CN : Set M := C ∪ ⋃ (j) (_ : K.colour j < N), closure (K.core j)
  have hCN : IsClosed CN := by
    refine hC.union ?_
    have e : (⋃ (j) (_ : K.colour j < N), closure (K.core j)) =
        ⋃ j : {j // K.colour j < N}, closure (K.core j.1) :=
      (iUnion_subtype (fun j => K.colour j < N) (fun j => closure (K.core j.1))).symm
    rw [e]
    refine LocallyFinite.isClosed_iUnion (K.locallyFinite.comp_injective
      Subtype.val_injective |>.subset fun j => ?_) fun _ => isClosed_closure
    refine (closure_mono ?_)
    exact subset_closure.trans ((K.core_inner j.1).trans (subset_closure.trans
      ((K.inner_outer j.1).trans (subset_closure.trans (K.outer_dom j.1)))))
  obtain ⟨U₁, hU₁, hCU₁, hU₁s⟩ := normal_exists_closure_subset hCN s.transverse.isOpen s.sub_set
  let U₀ : Set M := s.set \ (A' \ U₁)
  have hU₀ : IsOpen U₀ := s.transverse.isOpen.sdiff (hA'.sdiff hU₁)
  have htriv (j : J) : ∀ x ∈ closure (K.dom j.1), ∃ h : s.map x ∈ ξ.total,
      ξ.bundle.projection ⟨s.map x, h⟩ ∈ K.base j.1 := s.adapted j.1
  have key (j : J) : ∃ (g : C(K.dom j.1, Y))
      (H : (s.map.comp ⟨Subtype.val, continuous_subtype_val⟩).Homotopy g)
      (W : Set (K.dom j.1)) (d : NormalData n (W ∩ g ⁻¹' X)) (Wf G : Set (K.dom j.1)),
      (∀ t x, (∀ k, x.1 ∈ closure (K.dom k) → ∃ h : H (t, x) ∈ ξ.total,
          ξ.bundle.projection ⟨H (t, x), h⟩ ∈ K.base k) ∧
        (x.1 ∈ D → H (t, x) ∈ X → x.1 ∈ ⋃ k, K.core k)) ∧
      IsOpen Wf ∧ (∀ x : K.dom j.1, x.1 ∈ CN ∨ x.1 ∈ closure U₁ \ K.inner j.1 ∨
        x.1 ∉ K.inner j.1 → x ∈ Wf) ∧
      (∀ t, ∀ x ∈ Wf, H (t, x) = s.map x.1) ∧
      (∀ x : K.dom j.1, x.1 ∈ CN ∨ x.1 ∈ closure (K.core j.1) → x ∈ W) ∧
      IsMicrobundleTransverse m g ξ W d.toMicrobundle ∧ IsOpen G ∧
      (∀ x : K.dom j.1, (x.1 ∈ CN ∨ x.1 ∈ closure U₁ \ K.inner j.1) → g x ∈ X → x ∈ G) ∧
      G ⊆ d.total ∧ (∀ x ∈ G, x.1 ∈ s.data.total ∧ (d.retr x).1 = s.data.retr x.1) := by
    let O := K.dom j.1
    have hO : IsOpen O := K.isOpen_dom j.1
    let e := chartAt (Fin m → ℝ) (K.center j.1)
    have hOe : O ⊆ e.source := subset_closure.trans (K.dom_chart j.1)
    let k := e.homeomorphOfImageSubsetSource hOe rfl
    let E : Opens (Fin m → ℝ) := ⟨e '' O, e.isOpen_image_of_subset_source hO hOe⟩
    let ψ : C(E, M) := ⟨fun w => (k.symm w).1, continuous_subtype_val.comp k.symm.continuous⟩
    have hψ : IsOpenEmbedding ψ := hO.isOpenEmbedding_subtypeVal.comp k.symm.isOpenEmbedding
    have hψk (x : O) : ψ (k x) = x.1 := congrArg Subtype.val (k.symm_apply_apply x)
    have hψO (w : E) : ψ w ∈ O := (k.symm w).2
    have hψr : range ψ = O := by
      ext x
      exact ⟨fun ⟨w, hw⟩ => hw ▸ hψO w, fun hx => ⟨k ⟨x, hx⟩, hψk ⟨x, hx⟩⟩⟩
    obtain ⟨d₀, hd₀, hd₀t, hd₀r⟩ := transverse_comap s.transverse ψ hψ
    let ν₀ := d₀.toMicrobundle
    let CE : Set E := ψ ⁻¹' (CN ∪ (closure U₁ \ K.inner j.1))
    let DE : Set E := ψ ⁻¹' closure (K.core j.1)
    let UE : Set E := ψ ⁻¹' s.set
    let VE : Set E := ψ ⁻¹' K.inner j.1
    let fE : C(E, Y) := s.map.comp ψ
    have hCE : IsClosed CE :=
      (hCN.union (isClosed_closure.sdiff (K.isOpen_inner j.1))).preimage ψ.continuous
    have hDE : IsClosed DE := isClosed_closure.preimage ψ.continuous
    have hVE : IsOpen VE := (K.isOpen_inner j.1).preimage ψ.continuous
    have hCUE : CE ⊆ UE := by
      refine preimage_mono (union_subset s.sub_set ?_)
      exact sdiff_subset.trans hU₁s
    have hDVE : DE ⊆ VE := preimage_mono (K.core_inner j.1)
    let Ω : Set (E × Y) := {p | (∀ i, ψ p.1 ∈ closure (K.dom i) → ∃ h : p.2 ∈ ξ.total,
        ξ.bundle.projection ⟨p.2, h⟩ ∈ K.base i) ∧ (ψ p.1 ∈ D → p.2 ∈ X → ψ p.1 ∈ ⋃ i, K.core i)}
    have hΩ : IsOpen Ω := by
      let T (i : K.index) : Set Y := Subtype.val '' (ξ.bundle.projection ⁻¹' K.base i)
      have hT (i) : IsOpen (T i) := ξ.isOpen_total.isOpenMap_subtype_val _
        ((K.isOpen_base i).preimage ξ.bundle.projection.continuous)
      have hTm (i) (y : Y) : (∃ h : y ∈ ξ.total, ξ.bundle.projection ⟨y, h⟩ ∈ K.base i) ↔
          y ∈ T i := by
        constructor
        · rintro ⟨h, hb⟩
          exact ⟨⟨y, h⟩, hb, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          exact ⟨w.2, hw⟩
      let bad (i : K.index) : Set (E × Y) := {p | ψ p.1 ∈ closure (K.dom i) ∧ p.2 ∉ T i}
      have hbad : IsClosed (⋃ i, bad i) := by
        refine LocallyFinite.isClosed_iUnion ?_ fun i =>
          (isClosed_closure.preimage (ψ.continuous.comp continuous_fst)).inter
            ((hT i).isClosed_compl.preimage continuous_snd)
        have h₁ : LocallyFinite fun i => (ψ ∘ (Prod.fst : E × Y → E)) ⁻¹' closure (K.dom i) :=
          K.locallyFinite.preimage_continuous (ψ.continuous.comp continuous_fst)
        exact h₁.subset fun i p hp => hp.1
      have e₂ : Ω = (⋃ i, bad i)ᶜ ∩ (Prod.fst ⁻¹' (ψ ⁻¹' Dᶜ) ∪ Prod.snd ⁻¹' Xᶜ ∪
          Prod.fst ⁻¹' (ψ ⁻¹' ⋃ i, K.core i)) := by
        ext p
        constructor
        · rintro ⟨h₁, h₂⟩
          refine ⟨fun hc => ?_, ?_⟩
          · obtain ⟨i, hi, hni⟩ := mem_iUnion.mp hc
            exact hni ((hTm i _).mp (h₁ i hi))
          · by_cases hD' : ψ p.1 ∈ D
            · by_cases hX' : p.2 ∈ X
              · exact Or.inr (h₂ hD' hX')
              · exact Or.inl (Or.inr hX')
            · exact Or.inl (Or.inl hD')
        · rintro ⟨h₁, h₂⟩
          refine ⟨fun i hi => (hTm i _).mpr (by_contra fun hn => h₁ (mem_iUnion.mpr ⟨i, hi, hn⟩)),
            fun hD' hX' => ?_⟩
          rcases h₂ with (h₂ | h₂) | h₂
          · exact (h₂ hD').elim
          · exact (h₂ hX').elim
          · exact h₂
      rw [e₂]
      exact hbad.isOpen_compl.inter ((((hD.isOpen_compl.preimage ψ.continuous).preimage
        continuous_fst).union (hX.isOpen_compl.preimage continuous_snd)).union
        (((isOpen_iUnion K.isOpen_core).preimage ψ.continuous).preimage continuous_fst))
    have hfΩ (w : E) : (w, fE w) ∈ Ω :=
      ⟨fun i hi => s.adapted i _ hi, fun hD' hX' => s.zeros _ hD' hX'⟩
    have hfB : ∀ z (h : fE z ∈ ξ.total), ξ.bundle.projection ⟨fE z, h⟩ ∈ K.base j.1 := by
      intro z h
      obtain ⟨h', hb⟩ := s.adapted j.1 (ψ z) (subset_closure (hψO z))
      exact hb
    obtain ⟨g, H, hΩH, ⟨Wf, hWf, hCWf, hfix⟩, W, hCW, ν, htr, G, hG, hCG, hGν, hGν₀, hGr⟩ :=
      step_three h1 E hX ξ fE hCE hDE hVE hCUE hDVE ν₀ hd₀ (K.triv j.1)
        (K.isOpenEmbedding_triv j.1) (K.triv_zero j.1) (K.triv_proj j.1) hfB hΩ hfΩ
    let dE := NormalData.ofMicrobundle ν
    let κ : C(O, E) := ⟨k, k.continuous⟩
    have hκ : IsOpenEmbedding κ := k.isOpenEmbedding
    have htrE : IsMicrobundleTransverse m g ξ W dE.toMicrobundle := by
      rw [NormalData.toMicrobundle_ofMicrobundle]
      exact htr
    obtain ⟨dO, hdO, hdOt, hdOr⟩ := transverse_comap htrE κ hκ
    let gO : C(O, Y) := g.comp κ
    have hbase : s.map.comp ⟨Subtype.val, continuous_subtype_val⟩ = fE.comp κ := by
      ext x
      change s.map x.1 = s.map (ψ (k x))
      rw [hψk]
    let HO : (s.map.comp ⟨Subtype.val, continuous_subtype_val⟩).Homotopy gO :=
      { toFun := fun p => H (p.1, k p.2)
        continuous_toFun := H.continuous.comp (continuous_fst.prodMk
          (k.continuous.comp continuous_snd))
        map_zero_left := fun x => by
          change H (0, k x) = s.map x.1
          rw [H.apply_zero]
          change s.map (ψ (k x)) = s.map x.1
          rw [hψk]
        map_one_left := fun x => H.apply_one _ }
    have hmemW (x : O) (hx : x.1 ∈ CN ∨ x.1 ∈ closure (K.core j.1)) : k x ∈ W := by
      refine hCW (hx.imp (fun h => Or.inl ?_) fun h => ?_)
      · rwa [hψk]
      · change ψ (k x) ∈ closure (K.core j.1)
        rwa [hψk]
    have hdOfull (x : O) (hx : k x ∈ dE.total) : x ∈ dO.total :=
      (hdOt x).mpr ⟨hx, by
        have : range κ = univ := k.surjective.range_eq
        rw [this]
        trivial⟩
    refine ⟨gO, HO, κ ⁻¹' W, dO, κ ⁻¹' Wf, κ ⁻¹' G, fun t x => ?_, hWf.preimage κ.continuous,
      fun x hx => ?_, fun t x hx => ?_, hmemW, hdO, hG.preimage κ.continuous, fun x hx hgx => ?_,
      fun x hx => hdOfull x (hGν hx), fun x hx => ?_⟩
    · have h := hΩH t (k x)
      change (∀ i, ψ (k x) ∈ _ → _) ∧ (ψ (k x) ∈ D → _ → ψ (k x) ∈ _) at h
      rw [hψk] at h
      exact h
    · refine hCWf ?_
      rcases hx with h | h | h
      · exact Or.inl (Or.inl (show ψ (k x) ∈ CN from (hψk x).symm ▸ h))
      · exact Or.inl (Or.inr (show ψ (k x) ∈ closure U₁ \ K.inner j.1 from (hψk x).symm ▸ h))
      · exact Or.inr (show ψ (k x) ∉ K.inner j.1 from (hψk x).symm ▸ h)
    · refine (hfix t (k x) hx).trans ?_
      change s.map (ψ (k x)) = s.map x.1
      rw [hψk]
    · exact hCG ⟨show ψ (k x) ∈ CN ∪ (closure U₁ \ K.inner j.1) from (hψk x).symm ▸ hx, hgx⟩
    · have h₁ : k x ∈ ν₀.total := hGν₀ hx
      have h₂ := (hd₀t (k x)).mp h₁
      rw [hψk] at h₂
      refine ⟨h₂.1, ?_⟩
      have h₃ : k x ∈ dE.total := hGν hx
      have h₄ := hdOr x (hdOfull x h₃)
      have h₅ : dE.retr (k x) = d₀.retr (k x) := by
        rw [NormalData.ofMicrobundle_retr ν h₃]
        exact (hGr ⟨k x, hx⟩).trans rfl
      have h₆ := hd₀r (k x) h₁
      rw [hψk] at h₆
      refine Eq.trans ?_ h₆
      have h₇ : dO.retr x = k.symm (dE.retr (k x)) := by
        apply k.injective
        rw [k.apply_symm_apply]
        exact h₄
      rw [h₇, h₅]
      rfl
  choose g H W d Wf G hΩ hWf hWfm hfix hWm htr hG hGm hGd hGr using key
  let ι (j : J) : C(K.dom j.1, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι (j : J) : IsOpenEmbedding (ι j) := (K.isOpen_dom j.1).isOpenEmbedding_subtypeVal
  let pick (x : M) (hx : ∃ j : J, x ∈ K.dom j.1) : J := hx.choose
  have hpick (j : J) (x : M) (hx : x ∈ K.dom j.1) (h : ∃ j : J, x ∈ K.dom j.1) :
      pick x h = j := hdisj _ _ x (subset_closure h.choose_spec) (subset_closure hx)
  let FF (p : unitInterval × M) : Y :=
    if h : ∃ j : J, p.2 ∈ K.dom j.1 then H (pick p.2 h) (p.1, ⟨p.2, h.choose_spec⟩) else s.map p.2
  have hFFin (j : J) (t : unitInterval) (x : K.dom j.1) : FF (t, x.1) = H j (t, x) := by
    have h : ∃ j : J, x.1 ∈ K.dom j.1 := ⟨j, x.2⟩
    have key (i : J) (hi : i = j) (hx : x.1 ∈ K.dom i.1) : H i (t, ⟨x.1, hx⟩) = H j (t, x) := by
      subst hi
      rfl
    change dite _ _ _ = _
    rw [dite_eq_left h]
    exact key _ (hpick j x.1 x.2 h) _
  have hFFfix (t : unitInterval) (x : M) (hx : x ∉ A) : FF (t, x) = s.map x := by
    by_cases h : ∃ j : J, x ∈ K.dom j.1
    · obtain ⟨j, hj⟩ := h
      rw [hFFin j t ⟨x, hj⟩]
      refine hfix j t ⟨x, hj⟩ (hWfm j ⟨x, hj⟩ (Or.inr (Or.inr fun hc => hx ?_)))
      exact mem_iUnion.mpr ⟨j, subset_closure hc⟩
    · exact dite_eq_right h
  have hFFc : Continuous FF := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : ∃ j : J, p.2 ∈ K.dom j.1
    · obtain ⟨j, hj⟩ := hp
      have hk : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) (ι j)) :=
        IsOpenEmbedding.id.prodMap (hι j)
      have hpw : p = Prod.map id (ι j) (p.1, ⟨p.2, hj⟩) := rfl
      rw [hpw, ← hk.continuousAt_iff]
      have h₁ : FF ∘ Prod.map id (ι j) = H j := funext fun q => hFFin j q.1 q.2
      rw [h₁]
      exact (H j).continuous.continuousAt
    · have h₁ : p.2 ∉ A := fun h => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact hp ⟨j, hinner_dom j hj⟩
      have h₂ : ∀ᶠ q : unitInterval × M in 𝓝 p, q.2 ∉ A :=
        continuous_snd.continuousAt.preimage_mem_nhds (hA.isOpen_compl.mem_nhds h₁)
      refine (s.map.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [h₂] with q hq
      exact (hFFfix q.1 q.2 hq).symm
  have hF0 (x : M) : FF (0, x) = s.map x := by
    by_cases h : ∃ j : J, x ∈ K.dom j.1
    · obtain ⟨j, hj⟩ := h
      rw [hFFin j 0 ⟨x, hj⟩]
      exact (H j).apply_zero ⟨x, hj⟩
    · exact dite_eq_right h
  let g' : C(M, Y) := ⟨fun x => FF (1, x), hFFc.comp (continuous_const.prodMk continuous_id)⟩
  let HH : s.map.Homotopy g' :=
    { toFun := FF
      continuous_toFun := hFFc
      map_zero_left := hF0
      map_one_left := fun _ => rfl }
  have hg'in (j : J) (x : K.dom j.1) : g' x.1 = g j x :=
    (hFFin j 1 x).trans ((H j).apply_one x)
  have hg'fix (x : M) (hx : x ∉ A) : g' x = s.map x := hFFfix 1 x hx
  have hg'comp (j : J) : g'.comp (ι j) = g j := ContinuousMap.ext (hg'in j)
  have hpush (j : J) : ∃ d' : NormalData n ((ι j '' W j) ∩ g' ⁻¹' X),
      IsMicrobundleTransverse m g' ξ (ι j '' W j) d'.toMicrobundle ∧
        d'.total = ι j '' (d j).total ∧ ∀ z ∈ (d j).total, d'.retr (ι j z) = ι j ((d j).retr z) := by
    have key (φ : C(K.dom j.1, Y)) (hφ : g'.comp (ι j) = φ)
        (dd : NormalData n (W j ∩ φ ⁻¹' X))
        (ht : IsMicrobundleTransverse m φ ξ (W j) dd.toMicrobundle) :
        ∃ d' : NormalData n ((ι j '' W j) ∩ g' ⁻¹' X),
          IsMicrobundleTransverse m g' ξ (ι j '' W j) d'.toMicrobundle ∧
            d'.total = ι j '' dd.total ∧ ∀ z ∈ dd.total, d'.retr (ι j z) = ι j (dd.retr z) := by
      subst hφ
      exact transverse_map (ι j) (hι j) ht
    exact key (g j) (hg'comp j) (d j) (htr j)
  choose d₁ hd₁ hd₁t hd₁r using hpush
  let Ow (j : J) : Set M := (ι j '' W j) ∩ K.outer j.1
  have hOw (j : J) : IsOpen (Ow j) := (hd₁ j).isOpen.inter (K.isOpen_outer j.1)
  have hOwdom (j : J) : Ow j ⊆ K.dom j.1 := fun x hx => subset_closure.trans (hodd j) hx.2
  have hOwA' (j : J) : Ow j ⊆ A' := fun x hx => mem_iUnion.mpr ⟨j, subset_closure hx.2⟩
  let Wnew : Set M := ⋃ j, Ow j
  have hWnew : IsOpen Wnew := isOpen_iUnion hOw
  let U' : Set M := (U₀ \ A) ∪ Wnew
  have hU' : IsOpen U' := (hU₀.sdiff hA).union hWnew
  have hmemOw (j : J) (x : M) (hx : x ∈ K.dom j.1) (hW : (⟨x, hx⟩ : K.dom j.1) ∈ W j)
      (ho : x ∈ K.outer j.1) : x ∈ Ow j := ⟨⟨⟨x, hx⟩, hW, rfl⟩, ho⟩
  have hcore_outer (j : J) : closure (K.core j.1) ⊆ K.outer j.1 :=
    (K.core_inner j.1).trans (subset_closure.trans (hio j))
  have hsubU' : CN ∪ (⋃ j : J, closure (K.core j.1)) ⊆ U' := by
    rintro c (hc | hc)
    · by_cases hcA : c ∈ A
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hcA
        have hcd := hinner_dom j hj
        exact Or.inr (mem_iUnion.mpr ⟨j, hmemOw j c hcd (hWm j ⟨c, hcd⟩ (Or.inl hc)) (hio j hj)⟩)
      · refine Or.inl ⟨⟨s.sub_set hc, fun h => h.2 (hCU₁ hc)⟩, hcA⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hc
      have hcd := hinner_dom j (subset_closure (K.core_inner j.1 hj))
      exact Or.inr (mem_iUnion.mpr ⟨j, hmemOw j c hcd (hWm j ⟨c, hcd⟩ (Or.inr hj))
        (hcore_outer j hj)⟩)
  let L : Set M := U' ∩ g' ⁻¹' X
  let Lold : Set M := (U₀ \ A) ∩ g' ⁻¹' X
  have holdbase : (s.set ∩ s.map ⁻¹' X) ∩ (U₀ \ A) = L ∩ (U₀ \ A) := by
    ext x
    constructor
    · rintro ⟨⟨-, hx⟩, hU⟩
      exact ⟨⟨Or.inl hU, show g' x ∈ X from (hg'fix x hU.2).symm ▸ hx⟩, hU⟩
    · rintro ⟨⟨-, hx⟩, hU⟩
      exact ⟨⟨hU.1.1, show s.map x ∈ X from hg'fix x hU.2 ▸ hx⟩, hU⟩
  let old₁ : NormalData n (L ∩ (U₀ \ A)) := s.data.restrict (U₀ \ A) (hU₀.sdiff hA) holdbase.symm
  have hnewbase (j : J) : (ι j '' W j ∩ g' ⁻¹' X) ∩ K.outer j.1 = L ∩ Ow j := by
    ext x
    constructor
    · rintro ⟨⟨hW, hx⟩, ho⟩
      exact ⟨⟨Or.inr (mem_iUnion.mpr ⟨j, hW, ho⟩), hx⟩, hW, ho⟩
    · rintro ⟨⟨-, hx⟩, hW, ho⟩
      exact ⟨⟨hW, hx⟩, ho⟩
  have hnewres (j : J) : L ∩ Ow j = (ι j '' W j ∩ g' ⁻¹' X) ∩ K.outer j.1 := (hnewbase j).symm
  let new₁ (j : J) : NormalData n (L ∩ Ow j) :=
    (d₁ j).restrict (K.outer j.1) (K.isOpen_outer j.1) (hnewres j)
  let Gp (j : J) : Set M := ι j '' G j
  have hGp (j : J) : IsOpen (Gp j) := (hι j).isOpenMap _ (hG j)
  let GG : Set M := ⋃ j, Gp j
  have hGG : IsOpen GG := isOpen_iUnion hGp
  have hGpdom (j : J) : Gp j ⊆ K.dom j.1 := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hGpr (j : J) (z : M) (hz : z ∈ Gp j) :
      z ∈ s.data.total ∧ z ∈ (d₁ j).total ∧ (d₁ j).retr z = s.data.retr z := by
    obtain ⟨x, hx, rfl⟩ := hz
    have h := hGr j x hx
    refine ⟨h.1, ?_, (hd₁r j x (hGd j hx)).trans h.2⟩
    rw [hd₁t]
    exact mem_image_of_mem _ (hGd j hx)
  have hover : Lold ∩ (⋃ j, L ∩ Ow j) ⊆ GG := by
    rintro y ⟨⟨⟨hy₀, hyA⟩, hyX⟩, hy⟩
    obtain ⟨j, -, hyW, hyo⟩ := mem_iUnion.mp hy
    have hyd := hOwdom j ⟨hyW, hyo⟩
    have hyA' : y ∈ A' := hOwA' j ⟨hyW, hyo⟩
    have hyU₁ : y ∈ U₁ := by
      by_contra h
      exact hy₀.2 ⟨hyA', h⟩
    have hyin : y ∉ K.inner j.1 := fun h => hyA (mem_iUnion.mpr ⟨j, subset_closure h⟩)
    refine mem_iUnion.mpr ⟨j, ⟨y, hyd⟩, hGm j ⟨y, hyd⟩ (Or.inr ⟨subset_closure hyU₁, hyin⟩) ?_,
      rfl⟩
    rw [← hg'in j ⟨y, hyd⟩]
    exact hyX
  have hsep : SeparatedNhds (Lold \ GG) ((⋃ j, L ∩ Ow j) \ GG) := by
    refine separatedNhds_iff_disjoint.mpr (completely_normal ?_ ?_)
    · refine disjoint_left.mpr fun b hb ⟨hbn, _⟩ => ?_
      obtain ⟨j, -, hbO⟩ := mem_iUnion.mp hbn
      obtain ⟨z, hzO, hzl, hzG⟩ := mem_closure_iff.mp hb (Ow j) (hOw j) hbO
      exact hzG (hover ⟨hzl, mem_iUnion.mpr ⟨j, ⟨Or.inl hzl.1, hzl.2⟩, hzO⟩⟩)
    · refine disjoint_left.mpr fun a ⟨haL, _⟩ ha => ?_
      obtain ⟨z, hzU, hzn, hzG⟩ := mem_closure_iff.mp ha (U₀ \ A) (hU₀.sdiff hA) haL.1
      obtain ⟨j, hzL, -⟩ := mem_iUnion.mp hzn
      exact hzG (hover ⟨⟨hzU, hzL.2⟩, hzn⟩)
  obtain ⟨P, Q, hP, hQ, hLP, hLQ, hPQ⟩ := hsep
  let old (_ : Unit) : Set M := GG ∪ P ∪ A'ᶜ
  have holdE : IsOpen (GG ∪ P ∪ A'ᶜ) := (hGG.union hP).union hA'.isOpen_compl
  have holdsub : L ∩ (U₀ \ A) ⊆ GG ∪ P ∪ A'ᶜ := by
    rintro x ⟨⟨-, hx⟩, hU⟩
    by_cases h : x ∈ GG
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (hLP ⟨⟨hU, hx⟩, h⟩))
  let old₂ := old₁.shrink _ holdE holdsub
  have hnewsub (j : J) : L ∩ Ow j ⊆ GG ∪ Q := by
    intro x hx
    by_cases h : x ∈ GG
    · exact Or.inl h
    · exact Or.inr (hLQ ⟨mem_iUnion.mpr ⟨j, hx⟩, h⟩)
  let new₂ (j : J) := (new₁ j).shrink (GG ∪ Q) (hGG.union hQ) (hnewsub j)
  have hsepF : SeparatedNhds (U' \ Wnew) (L \ (U₀ \ A)) := by
    have hF₂ : L \ (U₀ \ A) ⊆ Wnew := fun x hx => hx.1.1.resolve_left hx.2
    refine separatedNhds_iff_disjoint.mpr (completely_normal ?_ ?_)
    · refine disjoint_left.mpr fun x hx h => ?_
      have h₁ : x ∈ Wnewᶜ :=
        closure_minimal (fun y (hy : y ∈ U' \ Wnew) => hy.2) hWnew.isClosed_compl hx
      exact h₁ (hF₂ h)
    · refine disjoint_left.mpr fun x hx h => ?_
      have h₁ : x ∈ (U₀ \ A)ᶜ :=
        closure_minimal (fun y (hy : y ∈ L \ (U₀ \ A)) => hy.2) (hU₀.sdiff hA).isClosed_compl h
      exact h₁ (hx.1.resolve_right hx.2)
  obtain ⟨O', O'', hO', hO'', hFO', hFO'', hOO⟩ := hsepF
  have hO'cl : ∀ x ∈ closure O', x ∈ L → x ∈ U₀ \ A := by
    intro x hx hxL
    by_contra h
    have h₁ : x ∈ O'' := hFO'' ⟨hxL, h⟩
    exact disjoint_left.mp (hOO.closure_left hO'') hx h₁
  let Tnew : Set M := ⋃ j, (new₂ j).total
  have hTnew : IsOpen Tnew := isOpen_iUnion fun j => (new₂ j).isOpen_total
  have hE₃ : IsOpen (old₂.total ∩ old₂.retr ⁻¹' O' ∪ Tnew) :=
    (old₂.continuousOn_retr.isOpen_inter_preimage old₂.isOpen_total hO').union hTnew
  have hsub₃ : L ∩ (U₀ \ A) ⊆ old₂.total ∩ old₂.retr ⁻¹' O' ∪ Tnew := by
    intro x hx
    by_cases h : x ∈ Wnew
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨j, (new₂ j).subset_total ⟨hx.1, hj⟩⟩)
    · refine Or.inl ⟨old₂.subset_total hx, ?_⟩
      rw [mem_preimage, old₂.retr_eq x hx]
      exact hFO' ⟨hx.1.1, h⟩
  let old₃ := old₂.shrink _ hE₃ hsub₃
  have hE₄ (j : J) : IsOpen
      ((new₂ j).total ∩ (new₂ j).retr ⁻¹' (closure O')ᶜ ∪ old₂.total) :=
    ((new₂ j).continuousOn_retr.isOpen_inter_preimage (new₂ j).isOpen_total
      isClosed_closure.isOpen_compl).union old₂.isOpen_total
  have hsub₄ (j : J) : L ∩ Ow j ⊆
      (new₂ j).total ∩ (new₂ j).retr ⁻¹' (closure O')ᶜ ∪ old₂.total := by
    intro x hx
    by_cases h : x ∈ closure O'
    · exact Or.inr (old₂.subset_total ⟨hx.1, hO'cl x h hx.1⟩)
    · refine Or.inl ⟨(new₂ j).subset_total hx, ?_⟩
      rw [mem_preimage, (new₂ j).retr_eq x hx]
      exact h
  let new₃ (j : J) := (new₂ j).shrink _ (hE₄ j) (hsub₄ j)
  have hagree (j : J) (z : M) (hz₁ : z ∈ old₂.total) (hz₂ : z ∈ (new₂ j).total) :
      z ∈ Gp j ∧ s.data.retr z = (d₁ j).retr z := by
    have hzW : z ∈ Ow j := ⟨(hd₁ j).total_subset hz₂.1.1.1, hz₂.1.1.2⟩
    have h₁ : z ∈ GG := by
      rcases hz₁.2 with (h | h) | h
      · exact h
      · rcases hz₂.2 with h' | h'
        · exact h'
        · exact (disjoint_left.mp hPQ h h').elim
      · exact (h (hOwA' j hzW)).elim
    obtain ⟨k, hk⟩ := mem_iUnion.mp h₁
    have hkj : k = j := hdisj k j z (subset_closure (hGpdom k hk)) (subset_closure (hOwdom j hzW))
    subst hkj
    exact ⟨hk, (hGpr k z hk).2.2.symm⟩
  let Oi : Option J → Set M := fun i => i.elim (U₀ \ A) Ow
  have hOi : ∀ i, IsOpen (Oi i) := fun i => by
    cases i
    exacts [hU₀.sdiff hA, hOw _]
  let di : ∀ i, NormalData n (L ∩ Oi i) := fun i => match i with
    | none => old₃
    | some j => new₃ j
  have hLO : L ⊆ ⋃ i, Oi i := by
    intro x hx
    rcases hx.1 with h | h
    · exact mem_iUnion.mpr ⟨none, h⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some j, hj⟩
  have h₃₂ (z : M) (hz : z ∈ old₃.total) : z ∈ old₂.total := hz.1
  have hn₃₂ (j : J) (z : M) (hz : z ∈ (new₃ j).total) : z ∈ (new₂ j).total := hz.1
  have hnOw (j : J) (z : M) (hz : z ∈ (new₃ j).total) : z ∈ Ow j :=
    have h := hn₃₂ j z hz
    ⟨(hd₁ j).total_subset h.1.1.1, h.1.1.2⟩
  have hrc : ∀ i k, EqOn (di i).retr (di k).retr ((di i).total ∩ (di k).total) := by
    rintro (_ | j) (_ | k) z ⟨hz₁, hz₂⟩
    · rfl
    · exact (hagree k z (h₃₂ z hz₁) (hn₃₂ k z hz₂)).2
    · exact (hagree j z (h₃₂ z hz₂) (hn₃₂ j z hz₁)).2.symm
    · have h : j = k := hdisj j k z (subset_closure (hOwdom j (hnOw j z hz₁)))
        (subset_closure (hOwdom k (hnOw k z hz₂)))
      subst h
      rfl
  let ν := NormalData.iUnion Oi hOi di hLO hrc
  have hνt : ν.total = ⋃ i, (di i).total := rfl
  have hνr (i : Option J) (z : M) (hz : z ∈ (di i).total) : ν.retr z = (di i).retr z :=
    NormalData.iUnion_retr Oi hOi di hLO hrc i hz
  have hgs (x : M) (hx : x ∈ U₀ \ A) : s.map x = g' x := (hg'fix x hx.2).symm
  have holdtr : IsMicrobundleTransverse m g' ξ (U₀ \ A)
      ((old₂.congr (show L ∩ (U₀ \ A) = (U₀ \ A) ∩ g' ⁻¹' X by
        ext x
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inl h.1, h.2⟩, h.1⟩⟩)).toMicrobundle) := by
    have hbA : L ∩ (U₀ \ A) = (U₀ \ A) ∩ s.map ⁻¹' X := by
      rw [← holdbase]
      ext x
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨s.sub_set |> fun _ => h.1.1.1, h.2⟩, h.1⟩⟩
    have h₁ : IsMicrobundleTransverse m s.map ξ (U₀ \ A) (old₂.congr hbA).toMicrobundle :=
      transverse_mono s.transverse (hU₀.sdiff hA) _ (fun z hz => hz.1.1.2) (fun z hz => hz.1.1.1)
        rfl
    exact transverse_congr h₁ (fun x hx => hgs x hx) _ rfl rfl
  have hnewtr (j : J) : IsMicrobundleTransverse m g' ξ (Ow j)
      (((new₂ j).congr (show L ∩ Ow j = Ow j ∩ g' ⁻¹' X by
        ext x
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inr (mem_iUnion.mpr ⟨j, h.1⟩), h.2⟩,
          h.1⟩⟩)).toMicrobundle) := by
    refine transverse_mono (hd₁ j) (hOw j) _ (fun z hz => ?_) (fun z hz => hz.1.1.1) rfl
    exact ⟨(hd₁ j).total_subset hz.1.1.1, hz.1.1.2⟩
  have hνtr : IsMicrobundleTransverse m g' ξ U' ν.toMicrobundle := by
    have hpiece (z : M) (hz : z ∈ ν.total) :
        (z ∈ old₃.total ∧ ν.retr z = old₂.retr z) ∨
          ∃ j, z ∈ (new₃ j).total ∧ ν.retr z = (new₂ j).retr z := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hνt ▸ hz)
      cases i with
      | none => exact Or.inl ⟨hi, hνr none z hi⟩
      | some j => exact Or.inr ⟨j, hi, hνr (some j) z hi⟩
    have hsubU : U₀ \ A ⊆ U' := subset_union_left
    have hOU : ∀ j, Ow j ⊆ U' := fun j => (subset_iUnion Ow j).trans subset_union_right
    refine transverse_of_fibers hU' ν ?_ ?_ ?_ ?_ ?_
    · intro z hz
      rcases hpiece z hz with ⟨h, -⟩ | ⟨j, h, -⟩
      · exact hsubU (holdtr.total_subset (h₃₂ z h))
      · exact hOU j ((hnewtr j).total_subset (hn₃₂ j z h))
    · intro z hz
      rcases hpiece z hz with ⟨h, -⟩ | ⟨j, h, -⟩
      · exact holdtr.mapsTo (h₃₂ z h)
      · exact (hnewtr j).mapsTo (hn₃₂ j z h)
    · intro z hz
      rcases hpiece z hz with ⟨h, hr⟩ | ⟨j, h, hr⟩
      · exact (transverse_retr holdtr (h₃₂ z h) _).trans (congrArg g' hr.symm)
      · exact (transverse_retr (hnewtr j) (hn₃₂ j z h) _).trans (congrArg g' hr.symm)
    · intro z hz w hw hzw
      have hzL := ν.mapsTo_retr hz
      by_cases hc : ν.retr z ∈ closure O'
      · have hxU : ν.retr z ∈ U₀ \ A := hO'cl _ hc hzL
        have hold (u : M) (hu : u ∈ ν.total) (hur : ν.retr u = ν.retr z) :
            u ∈ old₂.total ∧ old₂.retr u = ν.retr z := by
          rcases hpiece u hu with ⟨h, hr⟩ | ⟨j, h, hr⟩
          · exact ⟨h₃₂ u h, hr.symm.trans hur⟩
          · have h₂ : u ∈ old₂.total := by
              rcases h.2 with h' | h'
              · have h₃ : (new₂ j).retr u ∉ closure O' := h'.2
                rw [← hr, hur] at h₃
                exact (h₃ hc).elim
              · exact h'
            exact ⟨h₂, (hagree j u h₂ (hn₃₂ j u h)).2.trans (hr.symm.trans hur)⟩
        have h₁ := hold z hz rfl
        have h₂ := hold w hw hzw.symm
        exact ⟨U₀ \ A, _, holdtr, h₁.1, h₂.1, h₁.2, h₂.2⟩
      · have hxW : ν.retr z ∈ Wnew := by
          by_contra h
          exact hc (subset_closure (hFO' ⟨hzL.1, h⟩))
        obtain ⟨j, hj⟩ := mem_iUnion.mp hxW
        have hnew (u : M) (hu : u ∈ ν.total) (hur : ν.retr u = ν.retr z) :
            u ∈ (new₂ j).total ∧ (new₂ j).retr u = ν.retr z := by
          have huse (k : J) (hk : u ∈ (new₂ k).total) (hkr : (new₂ k).retr u = ν.retr z) :
              u ∈ (new₂ j).total ∧ (new₂ j).retr u = ν.retr z := by
            have h₁ := ((new₂ k).mapsTo_retr hk).2
            rw [hkr] at h₁
            have h₂ : k = j := hdisj k j _ (subset_closure (hOwdom k h₁))
              (subset_closure (hOwdom j hj))
            subst h₂
            exact ⟨hk, hkr⟩
          rcases hpiece u hu with ⟨h, hr⟩ | ⟨k, h, hr⟩
          · rcases h.2 with h' | h'
            · have h₃ : old₂.retr u ∈ O' := h'.2
              rw [← hr, hur] at h₃
              exact (hc (subset_closure h₃)).elim
            · obtain ⟨k, hk⟩ := mem_iUnion.mp h'
              have h₄ := (hagree k u (h₃₂ u h) hk).2
              exact huse k hk (h₄.symm.trans (hr.symm.trans hur))
          · exact huse k (hn₃₂ k u h) (hr.symm.trans hur)
        have h₁ := hnew z hz rfl
        have h₂ := hnew w hw hzw.symm
        exact ⟨Ow j, _, hnewtr j, h₁.1, h₂.1, h₁.2, h₂.2⟩
    · intro z hz
      have hsubν (i : Option J) : (di i).total ⊆ ν.total := fun w hw =>
        hνt ▸ mem_iUnion.mpr ⟨i, hw⟩
      rcases hpiece z hz with ⟨h, hr⟩ | ⟨j, h, hr⟩
      · refine ⟨U₀ \ A, _, old₃.total, holdtr, old₃.isOpen_total, h, h₃₂ z h, hr.symm,
          fun w hw _ hwr => ⟨hsubν none hw, (hνr none w hw).trans ?_⟩⟩
        exact hwr
      · refine ⟨Ow j, _, (new₃ j).total, hnewtr j, (new₃ j).isOpen_total, h, hn₃₂ j z h, hr.symm,
          fun w hw _ hwr => ⟨hsubν (some j) hw, (hνr (some j) w hw).trans ?_⟩⟩
        exact hwr
  have hadapt : ∀ i, ∀ x ∈ closure (K.dom i), ∃ h : g' x ∈ ξ.total,
      ξ.bundle.projection ⟨g' x, h⟩ ∈ K.base i := by
    intro i x hx
    by_cases h : ∃ j : J, x ∈ K.dom j.1
    · obtain ⟨j, hj⟩ := h
      have h₁ := (hΩ j 1 ⟨x, hj⟩).1 i hx
      have h₂ : g' x = H j (1, ⟨x, hj⟩) := hFFin j 1 ⟨x, hj⟩
      rw [h₂]
      exact h₁
    · have h₂ : g' x = s.map x := dite_eq_right h
      rw [h₂]
      exact s.adapted i x hx
  have hzeros : ∀ x ∈ D, g' x ∈ X → x ∈ ⋃ i, K.core i := by
    intro x hxD hxX
    by_cases h : ∃ j : J, x ∈ K.dom j.1
    · obtain ⟨j, hj⟩ := h
      have h₂ : g' x = H j (1, ⟨x, hj⟩) := hFFin j 1 ⟨x, hj⟩
      rw [h₂] at hxX
      exact (hΩ j 1 ⟨x, hj⟩).2 hxD hxX
    · have h₂ : g' x = s.map x := dite_eq_right h
      rw [h₂] at hxX
      exact s.zeros x hxD hxX
  have hsubset : C ∪ (⋃ (i) (_ : K.colour i < N + 1), closure (K.core i)) ⊆ U' := by
    refine union_subset (fun x hx => hsubU' (Or.inl (Or.inl hx))) ?_
    refine iUnion₂_subset fun i hi x hx => hsubU' ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hx⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
  obtain ⟨Gs, hGs, hCGs, hGsd, hGsT, hGsr⟩ := s.agree
  have hagreeNew : ∃ G' : Set M, IsOpen G' ∧ C ∩ g' ⁻¹' X ⊆ G' ∧ G' ⊆ ν.total ∧ G' ⊆ T₀ ∧
      EqOn ν.retr r₀ G' := by
    refine ⟨(Gs ∩ Aᶜ ∩ old₃.total) ∪ ⋃ j, Gs ∩ Gp j ∩ (new₃ j).total,
      ((hGs.inter hA.isOpen_compl).inter old₃.isOpen_total).union
        (isOpen_iUnion fun j => (hGs.inter (hGp j)).inter (new₃ j).isOpen_total), ?_, ?_, ?_, ?_⟩
    · rintro c ⟨hc, hcX⟩
      have hcCN : c ∈ CN := Or.inl hc
      by_cases hcA : c ∈ A
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hcA
        have hcd := hinner_dom j hj
        have hcW : c ∈ Ow j := hmemOw j c hcd (hWm j ⟨c, hcd⟩ (Or.inl hcCN)) (hio j hj)
        have hgX : g j ⟨c, hcd⟩ ∈ X := by
          rw [← hg'in j ⟨c, hcd⟩]
          exact hcX
        have hcG : c ∈ Gp j := ⟨⟨c, hcd⟩, hGm j ⟨c, hcd⟩ (Or.inl hcCN) hgX, rfl⟩
        have hcs : s.map c ∈ X := by
          have h₁ : g j ⟨c, hcd⟩ = s.map c := by
            rw [← (H j).apply_one]
            exact hfix j 1 ⟨c, hcd⟩ (hWfm j ⟨c, hcd⟩ (Or.inl hcCN))
          rwa [h₁] at hgX
        refine Or.inr (mem_iUnion.mpr ⟨j, ⟨hCGs ⟨hc, hcs⟩, hcG⟩, (new₃ j).subset_total
          ⟨⟨hsubU' (Or.inl hcCN), hcX⟩, hcW⟩⟩)
      · have hcs : s.map c ∈ X := hg'fix c hcA ▸ hcX
        refine Or.inl ⟨⟨hCGs ⟨hc, hcs⟩, hcA⟩, old₃.subset_total
          ⟨⟨hsubU' (Or.inl hcCN), hcX⟩, ?_, hcA⟩⟩
        exact ⟨s.sub_set hcCN, fun h => h.2 (hCU₁ hcCN)⟩
    · rintro z (⟨-, hz⟩ | hz)
      · exact hνt ▸ mem_iUnion.mpr ⟨none, hz⟩
      · obtain ⟨j, -, hz⟩ := mem_iUnion.mp hz
        exact hνt ▸ mem_iUnion.mpr ⟨some j, hz⟩
    · rintro z (⟨⟨hz, -⟩, -⟩ | hz)
      · exact hGsT hz
      · obtain ⟨j, ⟨hz, -⟩, -⟩ := mem_iUnion.mp hz
        exact hGsT hz
    · rintro z (⟨⟨hz, -⟩, hzo⟩ | hz)
      · rw [hνr none z hzo]
        exact hGsr hz
      · obtain ⟨j, ⟨hz, hzG⟩, hzn⟩ := mem_iUnion.mp hz
        rw [hνr (some j) z hzn]
        exact (hGpr j z hzG).2.2.trans (hGsr hz)
  let s' : Stage K C r₀ T₀ (N + 1) :=
    { map := g'
      set := U'
      data := ν
      transverse := hνtr
      sub_set := hsubset
      adapted := hadapt
      zeros := hzeros
      agree := hagreeNew }
  have hnotin (x : M) (hx : x ∉ K.block N) : x ∉ A ∧ x ∉ A' ∧ x ∉ Wnew :=
    ⟨fun h => hx (hAB h), fun h => hx (hA'B h), fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact hx (hA'B (hOwA' j hj))⟩
  have hU₀mem (x : M) (hx : x ∉ K.block N) (hxs : x ∈ s.set) : x ∈ U₀ \ A :=
    ⟨⟨hxs, fun h => (hnotin x hx).2.1 h.1⟩, (hnotin x hx).1⟩
  have hfrom (z : M) (hz : z ∈ ν.total) (hzB : z ∉ K.block N) : z ∈ old₃.total := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hνt ▸ hz)
    cases i with
    | none => exact hi
    | some j => exact ((hnotin z hzB).2.2 (mem_iUnion.mpr ⟨j, hnOw j z hi⟩)).elim
  have hsold (z : M) (hz : z ∈ old₃.total) : z ∈ s.data.total ∧ ν.retr z = s.data.retr z :=
    ⟨hz.1.1.1.1, hνr none z hz⟩
  refine ⟨s', HH, ?_, fun t x hx => hFFfix t x (hnotin x hx).1, fun x hx => ?_, fun z hz => ?_,
    fun z _ hz' hzB => (hsold z (hfrom z hz' hzB)).2, fun x hx z hz hzr => ?_⟩
  · have hfixn (x : M) (hx : x ∈ C ∪ Vᶜ) : ∀ᶠ y in 𝓝 x, ∀ t : unitInterval, FF (t, y) = s.map y := by
      by_cases hxA : x ∈ A
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hxA
        have hcd := hinner_dom j hj
        have hxC : x ∈ C := hx.resolve_right (not_not.mpr (K.dom_V j.1 (subset_closure hcd)))
        have hmem : (⟨x, hcd⟩ : K.dom j.1) ∈ Wf j := hWfm j ⟨x, hcd⟩ (Or.inl (Or.inl hxC))
        have h₁ : IsOpen (ι j '' Wf j) := (hι j).isOpenMap _ (hWf j)
        filter_upwards [h₁.mem_nhds ⟨_, hmem, rfl⟩] with y hy t
        obtain ⟨w, hw, rfl⟩ := hy
        exact (hFFin j t w).trans (hfix j t w hw)
      · filter_upwards [hA.isOpen_compl.mem_nhds hxA] with y hy t
        exact hFFfix t y hy
    exact ⟨interior {y | ∀ t : unitInterval, FF (t, y) = s.map y}, isOpen_interior,
      fun x hx => mem_interior_iff_mem_nhds.mpr (hfixn x hx),
      fun t x hx => interior_subset (s := {y | ∀ t : unitInterval, FF (t, y) = s.map y}) hx t⟩
  · have h := hnotin x hx
    constructor
    · rintro (h' | h')
      · exact h'.1.1
      · exact (h.2.2 h').elim
    · intro h'
      exact Or.inl (hU₀mem x hx h')
  · have h := hnotin z hz
    constructor
    · rintro ⟨hzt, hzr⟩
      have hzs : z ∈ s.set := s.transverse.total_subset hzt
      have hrs := s.data.mapsTo_retr hzt
      have hzU := hU₀mem z hz hzs
      have hrU := hU₀mem _ hzr hrs.1
      have hrbase : s.data.retr z ∈ L ∩ (U₀ \ A) := holdbase ▸ ⟨hrs, hrU⟩
      have h₁ : z ∈ old₁.total := ⟨⟨hzt, hzU⟩, hrU⟩
      have h₂ : z ∈ old₂.total := ⟨h₁, Or.inr h.2.1⟩
      have h₃ : z ∈ old₃.total :=
        ⟨h₂, Or.inl ⟨h₂, hFO' ⟨hrbase.1.1, (hnotin _ hzr).2.2⟩⟩⟩
      have h₄ : ν.retr z = s.data.retr z := hνr none z h₃
      exact ⟨hνt ▸ mem_iUnion.mpr ⟨none, h₃⟩, h₄ ▸ hzr⟩
    · rintro ⟨hzt, hzr⟩
      have h₁ := hsold z (hfrom z hzt hz)
      exact ⟨h₁.1, h₁.2 ▸ hzr⟩
  · have hz₃ : z ∈ old₃.total := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hνt ▸ hz)
      cases i with
      | none => exact hi
      | some j =>
        have h₁ := ((new₃ j).mapsTo_retr hi).2
        have h₂ : (new₃ j).retr z = x := (hνr (some j) z hi).symm.trans hzr
        rw [h₂] at h₁
        exact (hx (hA'B (hOwA' j h₁))).elim
    exact ⟨(hsold z hz₃).1, (hsold z hz₃).2.symm.trans hzr⟩

theorem step_four (h1 : StepOne m n) {M Y : Type} [TopologicalSpace M] [MetrizableSpace M]
    [ChartedSpace (Fin m → ℝ) M] [TopologicalSpace Y] {X : Set Y} (hX : IsClosed X)
    (ξ : NormalMicrobundle X n) (f : C(M, Y)) {C D U V : Set M} (hC : IsClosed C)
    (hD : IsClosed D) (hV : IsOpen V) (hCU : C ⊆ U) (hDV : D ⊆ V)
    (ν₀ : NormalMicrobundle (U ∩ f ⁻¹' X) n) (h₀ : IsMicrobundleTransverse m f ξ U ν₀) :
    ∃ (g : C(M, Y)) (F : f.Homotopy g), IsTransversalityHomotopy m F ξ C D U V ν₀ := by
  classical
  obtain ⟨K⟩ := nonempty_chartCover (m := m) hX ξ f hD hV hDV
  let d₀ := NormalData.ofMicrobundle ν₀
  let s₀ : Stage K C d₀.retr ν₀.total 0 :=
    { map := f
      set := U
      data := d₀
      transverse := by
        rw [NormalData.toMicrobundle_ofMicrobundle]
        exact h₀
      sub_set := union_subset hCU (iUnion₂_subset fun _ h => (Nat.not_lt_zero _ h).elim)
      adapted := K.initial
      zeros := K.covers
      agree := ⟨ν₀.total, ν₀.isOpen_total,
        fun x hx => d₀.subset_total ⟨hCU hx.1, hx.2⟩, Subset.rfl, Subset.rfl, fun _ _ => rfl⟩ }
  choose next H hfix hout hset htot hretr hwin using fun (N : ℕ)
    (s : Stage K C d₀.retr ν₀.total N) =>
      exists_next_stage h1 hX K hC hD d₀.retr ν₀.total N s
  let st : ∀ N, Stage K C d₀.retr ν₀.total N := fun N => Nat.rec s₀ (fun k s => next k s) N
  have hst (N : ℕ) : st (N + 1) = next N (st N) := rfl
  let h (N : ℕ) : (st N).map.Homotopy (st (N + 1)).map := H N (st N)
  let S (N : ℕ) : Set M := (⋃ j : {j // N ≤ K.colour j}, closure (K.dom j.1))ᶜ
  have hS (N : ℕ) : IsOpen (S N) :=
    ((K.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion
      fun _ => isClosed_closure).isOpen_compl
  have hSblock (N k : ℕ) (hNk : N ≤ k) (x : M) (hx : x ∈ S N) : x ∉ K.block k := fun hc => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hc
    exact hx (mem_iUnion.mpr ⟨⟨j.1, j.2.symm ▸ hNk⟩, hj⟩)
  have hSmono : Monotone S := fun a b hab x hx hc => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hc
    exact hx (mem_iUnion.mpr ⟨⟨j.1, hab.trans j.2⟩, hj⟩)
  have hScov (x : M) : ∃ N, x ∈ S N := by
    have hfin := K.locallyFinite.point_finite x
    obtain ⟨N, hN⟩ := (hfin.image K.colour).bddAbove
    refine ⟨N + 1, fun hc => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hc
    have h₁ : K.colour j.1 ≤ N := hN (mem_image_of_mem _ hj)
    have h₂ := j.2
    omega
  have hmap (N k : ℕ) (hNk : N ≤ k) (x : M) (hx : x ∈ S N) : (st k).map x = (st N).map x := by
    induction k, hNk using Nat.le_induction with
    | base => rfl
    | succ k hNk ih =>
      have h₁ := (h k).apply_one x
      have h₂ : h k (1, x) = (st k).map x := hout k (st k) 1 x (hSblock N k hNk x hx)
      exact h₁.symm.trans (h₂.trans ih)
  have hmem (N k : ℕ) (hNk : N ≤ k) (x : M) (hx : x ∈ S N) :
      x ∈ (st k).set ↔ x ∈ (st N).set := by
    induction k, hNk using Nat.le_induction with
    | base => exact Iff.rfl
    | succ k hNk ih => exact (hset k (st k) x (hSblock N k hNk x hx)).trans ih
  have hdata (N k : ℕ) (hNk : N ≤ k) (z : M) (hz : z ∈ S N) :
      ((z ∈ (st N).data.total ∧ (st N).data.retr z ∈ S N) ↔
        (z ∈ (st k).data.total ∧ (st k).data.retr z ∈ S N)) ∧
      (z ∈ (st N).data.total → (st N).data.retr z ∈ S N →
        (st k).data.retr z = (st N).data.retr z) := by
    induction k, hNk using Nat.le_induction with
    | base => exact ⟨Iff.rfl, fun _ _ => rfl⟩
    | succ k hNk ih =>
      have hb := hSblock N k hNk z hz
      have step : (z ∈ (st k).data.total ∧ (st k).data.retr z ∈ S N) ↔
          (z ∈ (st (k + 1)).data.total ∧ (st (k + 1)).data.retr z ∈ S N) := by
        constructor
        · rintro ⟨hzt, hzr⟩
          have h₁ := (htot k (st k) z hb).mp ⟨hzt, hSblock N k hNk _ hzr⟩
          have h₂ := hretr k (st k) z hzt h₁.1 hb
          exact ⟨h₁.1, show (next k (st k)).data.retr z ∈ S N from h₂.symm ▸ hzr⟩
        · rintro ⟨hzt, hzr⟩
          have h₁ := (htot k (st k) z hb).mpr ⟨hzt, hSblock N k hNk _ hzr⟩
          have h₂ := hretr k (st k) z h₁.1 hzt hb
          exact ⟨h₁.1, show (st k).data.retr z ∈ S N from h₂ ▸ hzr⟩
      refine ⟨ih.1.trans step, fun hzt hzr => ?_⟩
      have h₁ := ih.1.mp ⟨hzt, hzr⟩
      have h₂ := ih.2 hzt hzr
      have h₃ := (step.mp h₁).1
      exact (hretr k (st k) z h₁.1 h₃ hb).trans h₂
  have hwinner (N k : ℕ) (hNk : N ≤ k) (x : M) (hx : x ∈ S N) (z : M)
      (hz : z ∈ (st k).data.total) (hzr : (st k).data.retr z = x) :
      z ∈ (st N).data.total ∧ (st N).data.retr z = x := by
    induction k, hNk using Nat.le_induction with
    | base => exact ⟨hz, hzr⟩
    | succ k hNk ih =>
      have h₁ := hwin k (st k) x (hSblock N k hNk x hx) z hz hzr
      exact ih h₁.1 h₁.2
  let τ (N : ℕ) : ℝ := 1 - (1 / 2) ^ N
  have hτs (N : ℕ) : τ (N + 1) - τ N = (1 / 2) ^ (N + 1) := by
    simp only [τ, pow_succ]
    ring
  have hτmono (N : ℕ) : τ N ≤ τ (N + 1) := by
    have h₁ : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
    linarith [hτs N]
  let ρ (N : ℕ) (t : unitInterval) : unitInterval :=
    projIcc (0 : ℝ) 1 zero_le_one (((t : ℝ) - τ N) * 2 ^ (N + 1))
  have hρ (N : ℕ) : Continuous (ρ N) :=
    continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).mul continuous_const)
  have hρ0 (N : ℕ) (t : unitInterval) (ht : (t : ℝ) ≤ τ N) : ρ N t = 0 := by
    refine projIcc_of_le_left _ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)
  have hρ1 (N : ℕ) (t : unitInterval) (ht : τ (N + 1) ≤ (t : ℝ)) : ρ N t = 1 := by
    refine projIcc_of_right_le _ ?_
    have h₁ : (1 / 2 : ℝ) ^ (N + 1) ≤ (t : ℝ) - τ N := by linarith [hτs N]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : (0 : ℝ) ≤ 2 ^ (N + 1))
    rwa [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow] at h₂
  let Φ (N : ℕ) : unitInterval × M → Y := Nat.rec (motive := fun _ => unitInterval × M → Y)
    (fun p => f p.2)
    (fun k F p => if (p.1 : ℝ) ≤ τ k then F p else h k (ρ k p.1, p.2)) N
  have hΦs (N : ℕ) (p : unitInterval × M) :
      Φ (N + 1) p = if (p.1 : ℝ) ≤ τ N then Φ N p else h N (ρ N p.1, p.2) := rfl
  have hΦend (N : ℕ) : ∀ t : unitInterval, τ N ≤ (t : ℝ) → ∀ x, Φ N (t, x) = (st N).map x := by
    induction N with
    | zero => exact fun _ _ _ => rfl
    | succ N ih =>
      intro t ht x
      rw [hΦs]
      split_ifs with h'
      · have h₁ : τ (N + 1) ≤ τ N := ht.trans h'
        have h₂ : (0 : ℝ) < (1 / 2) ^ (N + 1) := by positivity
        linarith [hτs N]
      · change h N (ρ N t, x) = _
        rw [hρ1 N t ht, (h N).apply_one]
  have hΦc (N : ℕ) : Continuous (Φ N) := by
    induction N with
    | zero => exact f.continuous.comp continuous_snd
    | succ N ih =>
      change Continuous fun p : unitInterval × M =>
        if (p.1 : ℝ) ≤ τ N then Φ N p else h N (ρ N p.1, p.2)
      refine Continuous.if_le ih ((h N).continuous.comp (((hρ N).comp continuous_fst).prodMk
        continuous_snd)) (continuous_subtype_val.comp continuous_fst) continuous_const
        fun p hp => ?_
      rw [hρ0 N p.1 hp.le, (h N).apply_zero]
      exact hΦend N p.1 hp.ge p.2
  have hΦ0 (N : ℕ) (x : M) : Φ N (0, x) = f x := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [hΦs, ite_eq_left (show ((0 : unitInterval) : ℝ) ≤ τ N from ?_), ih]
      have h₁ : (1 / 2 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      change (0 : ℝ) ≤ 1 - (1 / 2) ^ N
      linarith
  have hΦstab (N k : ℕ) (hNk : N ≤ k) (t : unitInterval) (x : M) (hx : x ∈ S N) :
      Φ k (t, x) = Φ N (t, x) := by
    induction k, hNk using Nat.le_induction with
    | base => rfl
    | succ k hNk ih =>
      rw [hΦs]
      split_ifs with h'
      · exact ih
      · have h₁ : h k (ρ k t, x) = (st k).map x := hout k (st k) _ x (hSblock N k hNk x hx)
        change h k (ρ k t, x) = _
        rw [h₁, ← ih, hΦend k t (le_of_not_ge h')]
  choose ind hind using hScov
  let FF (p : unitInterval × M) : Y := Φ (ind p.2) p
  have hFF (N : ℕ) (t : unitInterval) (x : M) (hx : x ∈ S N) : FF (t, x) = Φ N (t, x) := by
    rcases le_total N (ind x) with h' | h'
    · exact hΦstab N _ h' t x hx
    · exact (hΦstab _ N h' t x (hind x)).symm
  have hFFc : Continuous FF := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h₁ : ∀ᶠ q : unitInterval × M in 𝓝 p, q.2 ∈ S (ind p.2) :=
      continuous_snd.continuousAt.preimage_mem_nhds ((hS _).mem_nhds (hind p.2))
    refine (hΦc (ind p.2)).continuousAt.congr ?_
    filter_upwards [h₁] with q hq
    exact (hFF _ q.1 q.2 hq).symm
  let g : C(M, Y) := ⟨fun x => FF (1, x), hFFc.comp (continuous_const.prodMk continuous_id)⟩
  have hg (N : ℕ) (x : M) (hx : x ∈ S N) : g x = (st N).map x := by
    change FF (1, x) = _
    rw [hFF N 1 x hx]
    refine hΦend N 1 ?_ x
    have h₁ : (0 : ℝ) < (1 / 2) ^ N := by positivity
    change 1 - (1 / 2) ^ N ≤ (1 : ℝ)
    linarith
  let F : f.Homotopy g :=
    { toFun := FF
      continuous_toFun := hFFc
      map_zero_left := fun x => hΦ0 _ x
      map_one_left := fun _ => rfl }
  have hfixn (x : M) (hx : x ∈ C ∪ Vᶜ) : ∀ᶠ y in 𝓝 x, ∀ t : unitInterval, FF (t, y) = f y := by
    have key : ∀ N, ∀ᶠ y in 𝓝 x, ∀ t : unitInterval, Φ N (t, y) = f y ∧ (st N).map y = f y := by
      intro N
      induction N with
      | zero => exact Eventually.of_forall fun _ _ => ⟨rfl, rfl⟩
      | succ N ih =>
        obtain ⟨W, hW, hCW, hWfix⟩ := hfix N (st N)
        filter_upwards [ih, hW.mem_nhds (hCW hx)] with y hy hyW t
        have h₁ (u : unitInterval) : h N (u, y) = f y := (hWfix u y hyW).trans (hy u).2
        refine ⟨?_, ((h N).apply_one y).symm.trans (h₁ 1)⟩
        rw [hΦs]
        split_ifs
        exacts [(hy t).1, h₁ _]
    filter_upwards [key (ind x), (hS (ind x)).mem_nhds (hind x)] with y hy hyS t
    rw [hFF _ t y hyS]
    exact (hy t).1
  let U' : Set M := ⋃ N, (st N).set ∩ S N
  have hU'o : IsOpen U' := isOpen_iUnion fun N => (st N).transverse.isOpen.inter (hS N)
  have hU' (N : ℕ) (x : M) (hx : x ∈ S N) : x ∈ U' ↔ x ∈ (st N).set := by
    constructor
    · intro hxU
      obtain ⟨k, hxk, hxSk⟩ := mem_iUnion.mp hxU
      rcases le_total N k with h' | h'
      · exact (hmem N k h' x hx).mp hxk
      · exact (hmem k N h' x hxSk).mpr hxk
    · exact fun hxN => mem_iUnion.mpr ⟨N, hxN, hx⟩
  have hbase (N : ℕ) : ((st N).set ∩ (st N).map ⁻¹' X) ∩ S N = (U' ∩ g ⁻¹' X) ∩ S N := by
    ext x
    constructor
    · rintro ⟨⟨hxs, hxX⟩, hxS⟩
      exact ⟨⟨(hU' N x hxS).mpr hxs, show g x ∈ X from (hg N x hxS).symm ▸ hxX⟩, hxS⟩
    · rintro ⟨⟨hxs, hxX⟩, hxS⟩
      exact ⟨⟨(hU' N x hxS).mp hxs, show (st N).map x ∈ X from hg N x hxS ▸ hxX⟩, hxS⟩
  let di (N : ℕ) : NormalData n ((U' ∩ g ⁻¹' X) ∩ S N) :=
    (st N).data.restrict (S N) (hS N) (hbase N).symm
  have hdi (N : ℕ) (z : M) : z ∈ (di N).total ↔
      z ∈ (st N).data.total ∧ z ∈ S N ∧ (st N).data.retr z ∈ S N :=
    ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hup (N k : ℕ) (hNk : N ≤ k) (z : M) (hz : z ∈ (di N).total) :
      z ∈ (di k).total ∧ (di k).retr z = (di N).retr z := by
    obtain ⟨hzt, hzS, hzr⟩ := (hdi N z).mp hz
    have h₁ := hdata N k hNk z hzS
    have h₂ := h₁.1.mp ⟨hzt, hzr⟩
    have h₃ := h₁.2 hzt hzr
    exact ⟨(hdi k z).mpr ⟨h₂.1, hSmono hNk hzS, hSmono hNk h₂.2⟩, h₃⟩
  have hrc (a b : ℕ) : EqOn (di a).retr (di b).retr ((di a).total ∩ (di b).total) := by
    rintro z ⟨ha, hb⟩
    rcases le_total a b with h' | h'
    · exact (hup a b h' z ha).2.symm
    · exact (hup b a h' z hb).2
  have hcov : U' ∩ g ⁻¹' X ⊆ ⋃ N, S N := fun x _ => mem_iUnion.mpr ⟨ind x, hind x⟩
  let d := NormalData.iUnion S hS di hcov hrc
  have hdt : d.total = ⋃ N, (di N).total := rfl
  have hdr (N : ℕ) (z : M) (hz : z ∈ (di N).total) : d.retr z = (di N).retr z :=
    NormalData.iUnion_retr S hS di hcov hrc N hz
  let W : Set M := U' ∪ (g ⁻¹' X)ᶜ
  have hW : IsOpen W := hU'o.union (hX.preimage g.continuous).isOpen_compl
  have hWb : U' ∩ g ⁻¹' X = W ∩ g ⁻¹' X := by
    ext x
    exact ⟨fun hx => ⟨Or.inl hx.1, hx.2⟩,
      fun hx => ⟨hx.1.resolve_right (not_not.mpr hx.2), hx.2⟩⟩
  have hpiece (N : ℕ) : ∃ (W' : Set M) (d' : NormalData n (W' ∩ g ⁻¹' X)),
      IsMicrobundleTransverse m g ξ W' d'.toMicrobundle ∧ d'.total = (di N).total ∧
        d'.retr = (di N).retr ∧ W' = (st N).set ∩ S N := by
    let W' : Set M := (st N).set ∩ S N
    have hW' : IsOpen W' := (st N).transverse.isOpen.inter (hS N)
    have hb₁ : (U' ∩ g ⁻¹' X) ∩ S N = W' ∩ (st N).map ⁻¹' X := by
      rw [← hbase N]
      ext x
      exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
    have hb₂ : (U' ∩ g ⁻¹' X) ∩ S N = W' ∩ g ⁻¹' X := by
      rw [hb₁]
      ext x
      exact ⟨fun h => ⟨h.1, show g x ∈ X from (hg N x h.1.2).symm ▸ h.2⟩,
        fun h => ⟨h.1, show (st N).map x ∈ X from hg N x h.1.2 ▸ h.2⟩⟩
    have h₂ : IsMicrobundleTransverse m (st N).map ξ W' ((di N).congr hb₁).toMicrobundle :=
      transverse_mono (st N).transverse hW' _ (fun z hz =>
        ⟨(st N).transverse.total_subset ((hdi N z).mp hz).1, ((hdi N z).mp hz).2.1⟩)
        (fun z hz => ((hdi N z).mp hz).1) rfl
    exact ⟨W', (di N).congr hb₂, transverse_congr h₂ (fun x hx => (hg N x hx.2).symm) _ rfl rfl,
      rfl, rfl, rfl⟩
  have htr : IsMicrobundleTransverse m g ξ W (d.congr hWb).toMicrobundle := by
    have hin (z : M) (hz : z ∈ d.total) : ∃ N, z ∈ (di N).total := mem_iUnion.mp (hdt ▸ hz)
    have hsub (N : ℕ) : (di N).total ⊆ d.total := fun z hz => hdt ▸ mem_iUnion.mpr ⟨N, hz⟩
    have hmaps (N : ℕ) (z : M) (hz : z ∈ (di N).total) : ∃ h : g z ∈ ξ.total,
        (ξ.bundle.projection ⟨g z, h⟩ : Y) = g ((di N).retr z) := by
      obtain ⟨W', d', ht, htt, hrr, -⟩ := hpiece N
      have hz' : z ∈ d'.total := htt.symm ▸ hz
      refine ⟨ht.mapsTo hz', ?_⟩
      rw [← hrr]
      exact transverse_retr ht hz' _
    refine transverse_of_fibers hW (d.congr hWb) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨N, hN⟩ := hin z hz
      have h := (hdi N z).mp hN
      exact Or.inl (mem_iUnion.mpr ⟨N, (st N).transverse.total_subset h.1, h.2.1⟩)
    · intro z hz
      obtain ⟨N, hN⟩ := hin z hz
      exact (hmaps N z hN).1
    · intro z hz
      obtain ⟨N, hN⟩ := hin z hz
      obtain ⟨_, h₁⟩ := hmaps N z hN
      exact h₁.trans (congrArg g (hdr N z hN).symm)
    · intro z hz w hw hzw
      obtain ⟨a, ha⟩ := hin z hz
      obtain ⟨b, hb⟩ := hin w hw
      have h₁ := hup a (max a b) (le_max_left _ _) z ha
      have h₂ := hup b (max a b) (le_max_right _ _) w hb
      obtain ⟨W', d', ht, htt, hrr, -⟩ := hpiece (max a b)
      have e₁ : d'.retr z = d.retr z := by
        rw [hrr]
        exact (hdr _ z h₁.1).symm
      have e₂ : d'.retr w = d.retr w := by
        rw [hrr]
        exact (hdr _ w h₂.1).symm
      exact ⟨W', d', ht, htt.symm ▸ h₁.1, htt.symm ▸ h₂.1, e₁, e₂.trans hzw.symm⟩
    · intro z hz
      obtain ⟨N, hN⟩ := hin z hz
      obtain ⟨W', d', ht, htt, hrr, -⟩ := hpiece N
      have e₁ : d'.retr z = d.retr z := by
        rw [hrr]
        exact (hdr N z hN).symm
      refine ⟨W', d', univ, ht, isOpen_univ, mem_univ _, htt.symm ▸ hN, e₁, fun w _ hw hwr => ?_⟩
      have hwN : w ∈ (di N).total := htt ▸ hw
      refine ⟨hsub N hwN, ?_⟩
      change d.retr w = d.retr z
      rw [hdr N w hwN, ← hrr]
      exact hwr
  refine ⟨g, F, ⟨interior {y | ∀ t : unitInterval, FF (t, y) = f y}, isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (hfixn x hx),
    fun t x hx => interior_subset (s := {y | ∀ t : unitInterval, FF (t, y) = f y}) hx t⟩,
    W, ?_, (d.congr hWb).toMicrobundle, htr, ?_⟩
  · intro x hx
    by_cases hxX : g x ∈ X
    swap
    · exact Or.inr hxX
    refine Or.inl ?_
    rcases hx with hx | hx
    · exact (hU' _ x (hind x)).mpr ((st (ind x)).sub_set (Or.inl hx))
    · have h₁ : (st (ind x)).map x ∈ X := hg _ x (hind x) ▸ hxX
      obtain ⟨j, hj⟩ := mem_iUnion.mp ((st (ind x)).zeros x hx h₁)
      let k := max (ind x) (K.colour j + 1)
      have hk : x ∈ S k := hSmono (le_max_left _ _) (hind x)
      refine (hU' k x hk).mpr ((st k).sub_set (Or.inr ?_))
      exact mem_iUnion₂.mpr ⟨j, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _),
        subset_closure hj⟩
  · choose G hG hCG hGd hGT hGr using fun N => (st N).agree
    refine ⟨⋃ N, G N ∩ (di N).total,
      isOpen_iUnion fun N => (hG N).inter (di N).isOpen_total, fun x hx => ?_,
      iUnion_subset fun N z hz => mem_iUnion.mpr ⟨N, hz.2⟩,
      iUnion_subset fun N z hz => hGT N hz.1, fun z => ?_⟩
    · have hxS := hind x
      have h₁ : (st (ind x)).map x ∈ X := hg _ x hxS ▸ hx.2
      refine mem_iUnion.mpr ⟨ind x, hCG _ ⟨hx.1, h₁⟩, (di (ind x)).subset_total ⟨⟨?_, hx.2⟩, hxS⟩⟩
      exact (hU' _ x hxS).mpr ((st (ind x)).sub_set (Or.inl hx.1))
    · have hzm : z.1 ∈ ⋃ N, G N ∩ (di N).total := z.2
      obtain ⟨N, hzG, hzd⟩ := mem_iUnion.mp hzm
      have h₁ := (hdr N z.1 hzd).trans (hGr N hzG)
      change d.retr z.1 = (ν₀.bundle.projection ⟨z.1, _⟩).val
      rw [h₁]
      exact NormalData.ofMicrobundle_retr ν₀ (hGT N hzG)

end Novikov.Transversality
