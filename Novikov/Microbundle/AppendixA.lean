module

public import Novikov.Microbundle.NormalKeyCase
public import Novikov.Microbundle.IsotopyExtension
public import Novikov.Microbundle.Coloring
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

noncomputable section

open Set Topology Function Filter

namespace Novikov

open TopologicalMicrobundle

universe u

variable {Y Y' : Type u} [TopologicalSpace Y] [TopologicalSpace Y']

theorem isOpen_forall_unitInterval {S : Set (unitInterval × Y)} (hS : IsOpen S) :
    IsOpen {z | ∀ t : unitInterval, (t, z) ∈ S} := by
  have hcl : IsClosed (Prod.snd '' Sᶜ) := isClosedMap_snd_of_compactSpace _ hS.isClosed_compl
  have e : {z | ∀ t : unitInterval, (t, z) ∈ S} = (Prod.snd '' Sᶜ)ᶜ := by
    ext z
    constructor
    · rintro hz ⟨⟨t, z'⟩, hn, rfl⟩; exact hn (hz t)
    · intro hz t
      by_contra hn
      exact hz ⟨(t, z), hn, rfl⟩
  exact e ▸ hcl.isOpen_compl

namespace AmbientIsotopy

variable {X Z : Set Y} (φ : AmbientIsotopy X Z)

theorem continuous_map : Continuous fun w : unitInterval × φ.domain => φ.map w.1 w.2.1 :=
  continuous_snd.comp φ.isOpenEmbedding.continuous

theorem continuousOn_map :
    ContinuousOn (fun w : unitInterval × Y => φ.map w.1 w.2) (univ ×ˢ φ.domain) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let j : ↥((univ : Set unitInterval) ×ˢ φ.domain) → unitInterval × φ.domain := fun w =>
    (w.1.1, ⟨w.1.2, w.2.2⟩)
  have hj : Continuous j := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact φ.continuous_map.comp hj

theorem isOpenEmbedding_one : IsOpenEmbedding fun z : φ.domain => φ.map 1 z.1 := by
  have hc : Continuous fun z : φ.domain => φ.map 1 z.1 :=
    φ.continuous_map.comp (Continuous.prodMk_right 1)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc (fun a b h => ?_) fun U hU => ?_
  · have := φ.isOpenEmbedding.injective
      (a₁ := (1, a)) (a₂ := (1, b)) (Prod.ext rfl h)
    exact (Prod.mk.inj this).2
  · have ho := φ.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hU : IsOpen (univ ×ˢ U))
    have e : (fun z : φ.domain => φ.map 1 z.1) '' U = (fun y => ((1 : unitInterval), y)) ⁻¹'
        ((fun w : unitInterval × φ.domain => (w.1, φ.map w.1 w.2.1)) '' (univ ×ˢ U)) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨(1, z), ⟨mem_univ _, hz⟩, rfl⟩
      · rintro ⟨⟨t, z⟩, ⟨-, hz⟩, h⟩
        obtain ⟨rfl, h⟩ := Prod.mk.inj h
        exact ⟨z, hz, h⟩
    rw [e]
    exact ho.preimage (Continuous.prodMk_right 1)

open Classical in
def inverseOne (y : Y) : Y :=
  if h : ∃ w ∈ φ.domain, φ.map 1 w = y then h.choose else y

theorem inverseOne_map {w : Y} (hw : w ∈ φ.domain) : φ.inverseOne (φ.map 1 w) = w := by
  have h : ∃ v ∈ φ.domain, φ.map 1 v = φ.map 1 w := ⟨w, hw, rfl⟩
  have e : φ.inverseOne (φ.map 1 w) = h.choose := dite_eq_left h
  rw [e]
  have s := h.choose_spec
  exact congrArg Subtype.val (φ.isOpenEmbedding_one.injective
    (a₁ := ⟨_, s.1⟩) (a₂ := ⟨w, hw⟩) s.2)

def chartOne : OpenPartialHomeomorph Y Y where
  toFun := φ.map 1
  invFun := φ.inverseOne
  source := φ.domain
  target := φ.map 1 '' φ.domain
  map_source' _ h := mem_image_of_mem _ h
  map_target' := by
    rintro _ ⟨w, hw, rfl⟩; rwa [φ.inverseOne_map hw]
  left_inv' _ h := φ.inverseOne_map h
  right_inv' := by
    rintro _ ⟨w, hw, rfl⟩; rw [φ.inverseOne_map hw]
  open_source := φ.isOpen_domain
  open_target := by
    have h := φ.isOpenEmbedding_one.isOpen_range
    rwa [show range (fun z : φ.domain => φ.map 1 z.1) = φ.map 1 '' φ.domain from
      (image_eq_range _ _).symm] at h
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact φ.isOpenEmbedding_one.continuous
  continuousOn_invFun := by
    have h : φ.map 1 '' φ.domain = (fun z : φ.domain => φ.map 1 z.1) '' univ := by
      rw [image_univ, image_eq_range]
    rw [h, φ.isOpenEmbedding_one.isInducing.continuousOn_image_iff]
    exact continuous_subtype_val.continuousOn.congr fun z _ => φ.inverseOne_map z.2

def CarriesData (T₀ : Set Y) (π₀ : Y → Y) (T₁ : Set Y) (π₁ : Y → Y) (A : Set Y) : Prop :=
  ∃ G : Set Y, IsOpen G ∧ A ⊆ G ∧ G ⊆ φ.domain ∧ G ⊆ T₀ ∧
    ∀ z ∈ G, φ.map 1 z ∈ T₁ ∧ π₁ (φ.map 1 z) = π₀ z

theorem CarriesData.union {T₀ T₁ : Set Y} {π₀ π₁ : Y → Y} {A B : Set Y}
    (hA : φ.CarriesData T₀ π₀ T₁ π₁ A) (hB : φ.CarriesData T₀ π₀ T₁ π₁ B) :
    φ.CarriesData T₀ π₀ T₁ π₁ (A ∪ B) := by
  obtain ⟨G, hG, hAG, hGd, hGT, h⟩ := hA
  obtain ⟨G', hG', hBG, hGd', hGT', h'⟩ := hB
  exact ⟨G ∪ G', hG.union hG', union_subset_union hAG hBG, union_subset hGd hGd',
    union_subset hGT hGT', fun z hz => hz.elim (h z) (h' z)⟩

def stabilize (s : ℕ) :
    AmbientIsotopy (X ×ˢ ({0} : Set (Fin s → ℝ))) (Z ×ˢ ({0} : Set (Fin s → ℝ))) where
  domain := φ.domain ×ˢ univ
  isOpen_domain := φ.isOpen_domain.prod isOpen_univ
  subset_domain := prod_mono φ.subset_domain (subset_univ _)
  map t z := (φ.map t z.1, z.2)
  isOpenEmbedding := by
    let a : unitInterval × (φ.domain ×ˢ (univ : Set (Fin s → ℝ)) : Set (Y × (Fin s → ℝ))) ≃ₜ
        (unitInterval × φ.domain) × (Fin s → ℝ) :=
      ((Homeomorph.refl _).prodCongr ((Homeomorph.Set.prod φ.domain
        (univ : Set (Fin s → ℝ))).trans
          ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _)))).trans
        (Homeomorph.prodAssoc _ _ _).symm
    let b : (unitInterval × Y) × (Fin s → ℝ) ≃ₜ unitInterval × (Y × (Fin s → ℝ)) :=
      Homeomorph.prodAssoc _ _ _
    exact b.isOpenEmbedding.comp ((φ.isOpenEmbedding.prodMap IsOpenEmbedding.id).comp
      a.isOpenEmbedding)
  zero z hz := Prod.ext (φ.zero _ hz.1) rfl
  fixes t x hx := Prod.ext (φ.fixes t _ hx.1) rfl
  rel := by
    obtain ⟨N, hN, hZ, h⟩ := φ.rel
    exact ⟨N ×ˢ univ, hN.prod isOpen_univ, prod_mono hZ (subset_univ _),
      fun t z hz hd => Prod.ext (h t _ hz.1 hd.1) rfl⟩

def comp (ψ : AmbientIsotopy X Z) : AmbientIsotopy X Z where
  domain := {z | ∀ t : unitInterval, z ∈ φ.domain ∧ φ.map t z ∈ ψ.domain}
  isOpen_domain := by
    have h : IsOpen ((univ ×ˢ φ.domain) ∩
        (fun w : unitInterval × Y => φ.map w.1 w.2) ⁻¹' ψ.domain) :=
      φ.continuousOn_map.isOpen_inter_preimage (isOpen_univ.prod φ.isOpen_domain)
        ψ.isOpen_domain
    have e : {z | ∀ t : unitInterval, z ∈ φ.domain ∧ φ.map t z ∈ ψ.domain} =
        {z | ∀ t : unitInterval, (t, z) ∈ (univ ×ˢ φ.domain) ∩
          (fun w : unitInterval × Y => φ.map w.1 w.2) ⁻¹' ψ.domain} := by
      ext z
      exact forall_congr' fun t =>
        ⟨fun h => ⟨⟨mem_univ _, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [e]; exact isOpen_forall_unitInterval h
  subset_domain x hx t := ⟨φ.subset_domain hx, by
    rw [φ.fixes t x hx]; exact ψ.subset_domain hx⟩
  map t z := ψ.map t (φ.map t z)
  isOpenEmbedding := by
    let D := {z | ∀ t : unitInterval, z ∈ φ.domain ∧ φ.map t z ∈ ψ.domain}
    have hD : D ⊆ φ.domain := fun z hz => (hz 0).1
    have hDo : IsOpen D := by
      have h : IsOpen ((univ ×ˢ φ.domain) ∩
          (fun w : unitInterval × Y => φ.map w.1 w.2) ⁻¹' ψ.domain) :=
        φ.continuousOn_map.isOpen_inter_preimage (isOpen_univ.prod φ.isOpen_domain)
          ψ.isOpen_domain
      have e : D = {z | ∀ t : unitInterval, (t, z) ∈ (univ ×ˢ φ.domain) ∩
            (fun w : unitInterval × Y => φ.map w.1 w.2) ⁻¹' ψ.domain} := by
        ext z
        exact forall_congr' fun t =>
          ⟨fun h => ⟨⟨mem_univ _, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
      rw [e]; exact isOpen_forall_unitInterval h
    have hj : IsOpenEmbedding fun w : unitInterval × D =>
        ((w.1, ⟨w.2.1, hD w.2.2⟩) : unitInterval × φ.domain) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion hD
        (hDo.preimage continuous_subtype_val))
    have h1 := φ.isOpenEmbedding.comp hj
    let k : unitInterval × D → unitInterval × ψ.domain := fun w =>
      (w.1, ⟨φ.map w.1 w.2.1, (w.2.2 w.1).2⟩)
    have hk : IsOpenEmbedding k := by
      have hv : IsOpenEmbedding (Prod.map id Subtype.val :
          unitInterval × ψ.domain → unitInterval × Y) :=
        IsOpenEmbedding.id.prodMap ψ.isOpen_domain.isOpenEmbedding_subtypeVal
      exact (IsOpenEmbedding.of_comp_iff k hv).mp h1
    exact ψ.isOpenEmbedding.comp hk
  zero z hz := by
    rw [φ.zero z (hz 0).1]
    exact ψ.zero z (by
      have := (hz 0).2
      rwa [φ.zero z (hz 0).1] at this)
  fixes t x hx := by rw [φ.fixes t x hx, ψ.fixes t x hx]
  rel := by
    obtain ⟨N, hN, hZ, h⟩ := φ.rel
    obtain ⟨N', hN', hZ', h'⟩ := ψ.rel
    refine ⟨N ∩ N', hN.inter hN', subset_inter hZ hZ', fun t z hz hd => ?_⟩
    have e : φ.map t z = z := h t z hz.1 (hd t).1
    rw [e]
    have := (hd t).2
    rw [e] at this
    exact h' t z hz.2 this

def copy {X' Z' : Set Y} (hX : X' ⊆ X) (hZ : Z' ⊆ Z) : AmbientIsotopy X' Z' where
  domain := φ.domain
  isOpen_domain := φ.isOpen_domain
  subset_domain := hX.trans φ.subset_domain
  map := φ.map
  isOpenEmbedding := φ.isOpenEmbedding
  zero := φ.zero
  fixes t x hx := φ.fixes t x (hX hx)
  rel := by
    obtain ⟨N, hN, h, h'⟩ := φ.rel
    exact ⟨N, hN, hZ.trans h, h'⟩

def transport (h : Y ≃ₜ Y') : AmbientIsotopy (h '' X) (h '' Z) where
  domain := h '' φ.domain
  isOpen_domain := h.isOpenMap _ φ.isOpen_domain
  subset_domain := image_mono φ.subset_domain
  map t w := h (φ.map t (h.symm w))
  isOpenEmbedding := by
    have hm : ∀ w : h '' φ.domain, h.symm w.1 ∈ φ.domain := by
      rintro ⟨_, z, hz, rfl⟩; rwa [h.symm_apply_apply]
    let a : (h '' φ.domain) ≃ₜ φ.domain :=
      { toFun := fun w => ⟨h.symm w.1, hm w⟩
        invFun := fun z => ⟨h z.1, mem_image_of_mem _ z.2⟩
        left_inv := fun w => Subtype.ext (h.apply_symm_apply _)
        right_inv := fun z => Subtype.ext (h.symm_apply_apply _)
        continuous_toFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (h.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact ((Homeomorph.refl unitInterval).prodCongr h).isOpenEmbedding.comp
      (φ.isOpenEmbedding.comp ((Homeomorph.refl unitInterval).prodCongr a).isOpenEmbedding)
  zero := by
    rintro _ ⟨z, hz, rfl⟩
    rw [h.symm_apply_apply, φ.zero z hz]
  fixes t := by
    rintro _ ⟨x, hx, rfl⟩
    rw [h.symm_apply_apply, φ.fixes t x hx]
  rel := by
    obtain ⟨N, hN, hZ, hr⟩ := φ.rel
    refine ⟨h '' N, h.isOpenMap _ hN, image_mono hZ, ?_⟩
    rintro t _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
    rw [h.injective e] at hz'
    rw [h.symm_apply_apply, hr t z hz hz']

theorem transport_carriesData (h : Y ≃ₜ Y') {T₀ T₁ : Set Y} {π₀ π₁ : Y → Y} {A : Set Y}
    (hc : φ.CarriesData T₀ π₀ T₁ π₁ A) :
    (φ.transport h).CarriesData (h '' T₀) (fun w => h (π₀ (h.symm w))) (h '' T₁)
      (fun w => h (π₁ (h.symm w))) (h '' A) := by
  obtain ⟨G, hG, hA, hGd, hGT, hv⟩ := hc
  refine ⟨h '' G, h.isOpenMap _ hG, image_mono hA, image_mono hGd, image_mono hGT, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have e : (φ.transport h).map 1 (h z) = h (φ.map 1 z) := by
    change h (φ.map 1 (h.symm (h z))) = _
    rw [h.symm_apply_apply]
  refine ⟨e ▸ mem_image_of_mem _ (hv z hz).1, ?_⟩
  rw [e]
  simp only [h.symm_apply_apply, (hv z hz).2]

end AmbientIsotopy

namespace NormalMicrobundle

variable {X : Set Y} {k : ℕ}

def HasCharts (X : Set Y) (k : ℕ) (T : Set Y) (π : Y → Y) : Prop :=
  ∀ x ∈ X, ∃ c : OpenPartialHomeomorph Y (X × (Fin k → ℝ)), x ∈ c.source ∧ c.source ⊆ T ∧
    (∀ z ∈ c.source, (c z).1.1 = π z) ∧ ∀ y : X, y.1 ∈ c.source → c y.1 = (y, 0)

def ofProj (T : Set Y) (hT : IsOpen T) (π : Y → Y) (hc : ContinuousOn π T)
    (hm : ∀ z ∈ T, π z ∈ X) (hX : X ⊆ T) (hid : ∀ x ∈ X, π x = x) (hch : HasCharts X k T π) :
    NormalMicrobundle X k where
  total := T
  isOpen_total := hT
  bundle :=
    { sectionMap := ⟨fun x => ⟨x.1, hX x.2⟩, continuous_subtype_val.subtype_mk _⟩
      projection := ⟨fun z => ⟨π z.1, hm z.1 z.2⟩, hc.domRestrict.subtype_mk _⟩
      projection_section := fun x => Subtype.ext (hid x.1 x.2)
      localCoordinates := fun x => by
        have h := hch x.1 x.2
        have : Nonempty T := ⟨⟨x.1, hX x.2⟩⟩
        obtain ⟨c, hx, -, hp, hs⟩ := h
        let j := hT.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : T → Y)
        exact ⟨j.trans c, ⟨mem_univ _, hx⟩, fun z hz => Subtype.ext (hp _ hz.2),
          fun y hy => hs y hy.2⟩ }
  section_eq _ := rfl

theorem ofProj_proj {T : Set Y} {hT : IsOpen T} {π : Y → Y} {hc : ContinuousOn π T}
    {hm : ∀ z ∈ T, π z ∈ X} {hX : X ⊆ T} {hid : ∀ x ∈ X, π x = x} {hch : HasCharts X k T π}
    {z : Y} (hz : z ∈ T) : (ofProj T hT π hc hm hX hid hch).proj z = π z := by
  rw [NormalMicrobundle.proj_eq _ (show z ∈ (ofProj T hT π hc hm hX hid hch).total from hz)]
  rfl

theorem exists_chart_over {X' : Set Y} {T : Set Y} {π : Y → Y} (hch : HasCharts X k T π)
    {O : Set Y} (hO : IsOpen O) (hX : X = X' ∩ O) {x : Y} (hx : x ∈ X) :
    ∃ c : OpenPartialHomeomorph Y (X' × (Fin k → ℝ)), x ∈ c.source ∧ c.source ⊆ T ∧
      (∀ z ∈ c.source, (c z).1.1 = π z) ∧ ∀ y : X', y.1 ∈ c.source → c y.1 = (y, 0) := by
  obtain ⟨c, hxc, hcT, hp, hs⟩ := hch x hx
  have hXX' : X ⊆ X' := hX ▸ inter_subset_left
  have hj : IsOpenEmbedding (Set.inclusion hXX') := by
    refine ⟨IsEmbedding.inclusion hXX', ?_⟩
    have e : range (Set.inclusion hXX') = Subtype.val ⁻¹' O := by
      rw [range_inclusion]
      ext y
      change y.1 ∈ X ↔ y.1 ∈ O
      rw [hX]
      exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
    rw [e]
    exact hO.preimage continuous_subtype_val
  have : Nonempty X := ⟨⟨x, hx⟩⟩
  let j := hj.toOpenPartialHomeomorph (Set.inclusion hXX')
  let d := c.restrOpen O hO
  have hxO : x ∈ O := by rw [hX] at hx; exact hx.2
  refine ⟨d.trans (j.prod (OpenPartialHomeomorph.refl (Fin k → ℝ))),
    ⟨⟨hxc, hxO⟩, mem_univ _, mem_univ _⟩, fun z hz => hcT hz.1.1, fun z hz => hp z hz.1.1,
    fun y hy => ?_⟩
  have hyX : y.1 ∈ X := by rw [hX]; exact ⟨y.2, hy.1.2⟩
  have e := hs ⟨y.1, hyX⟩ hy.1.1
  change (j (c y.1).1, (c y.1).2) = (y, 0)
  rw [e]
  exact Prod.ext (Subtype.ext rfl) rfl

def restrictBase (ν : NormalMicrobundle X k) (O : Set Y) (hO : IsOpen O) :
    NormalMicrobundle (X ∩ O) k :=
  ofProj (ν.total ∩ ν.proj ⁻¹' O) (ν.continuousOn_proj.isOpen_inter_preimage ν.isOpen_total hO)
    ν.proj (ν.continuousOn_proj.mono inter_subset_left)
    (fun _ hz => ⟨ν.proj_mem hz.1, hz.2⟩)
    (fun x hx => ⟨ν.subset_total hx.1, by rw [mem_preimage, ν.proj_self hx.1]; exact hx.2⟩)
    (fun x hx => ν.proj_self hx.1)
    (fun x hx => by
      obtain ⟨c, hxc, hcT, hp, hs⟩ := ν.exists_chart hx.1
      have hXX' : X ∩ O ⊆ X := inter_subset_left
      have hj : IsOpenEmbedding (Set.inclusion hXX') := by
        refine ⟨IsEmbedding.inclusion hXX', ?_⟩
        have e : range (Set.inclusion hXX') = Subtype.val ⁻¹' O := by
          rw [range_inclusion]
          ext y
          exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
        rw [e]
        exact hO.preimage continuous_subtype_val
      have : Nonempty (X ∩ O : Set Y) := ⟨⟨x, hx⟩⟩
      let j := hj.toOpenPartialHomeomorph (Set.inclusion hXX')
      let d := c.restrOpen (ν.total ∩ ν.proj ⁻¹' O)
        (ν.continuousOn_proj.isOpen_inter_preimage ν.isOpen_total hO)
      have hjr : ∀ w : (X ∩ O : Set Y), j.symm (Set.inclusion hXX' w) = w := fun w =>
        hj.toOpenPartialHomeomorph_left_inv _
      have hjt : ∀ a : X, a.1 ∈ O → a ∈ j.target := fun a ha => by
        have : a = Set.inclusion hXX' ⟨a.1, a.2, ha⟩ := Subtype.ext rfl
        rw [this]
        exact j.map_source (mem_univ _)
      have hjv : ∀ a : X, a.1 ∈ O → (j.symm a).1 = a.1 := fun a ha => by
        have e : a = Set.inclusion hXX' ⟨a.1, a.2, ha⟩ := Subtype.ext rfl
        conv_lhs => rw [e]
        rw [hjr]
      refine ⟨d.trans (j.symm.prod (OpenPartialHomeomorph.refl (Fin k → ℝ))), ?_,
        fun z hz => hz.1.2, fun z hz => ?_, fun y hy => ?_⟩
      · have hxT : x ∈ ν.total ∩ ν.proj ⁻¹' O :=
          ⟨ν.subset_total hx.1, by rw [mem_preimage, ν.proj_self hx.1]; exact hx.2⟩
        refine ⟨⟨hxc, hxT⟩, hjt _ ?_, mem_univ _⟩
        change (c x).1.1 ∈ O
        rw [hp x hxc, ν.proj_self hx.1]; exact hx.2
      · have h1 : (c z).1.1 ∈ O := by
          rw [hp z hz.1.1]; exact hz.1.2.2
        exact (hjv _ h1).trans (hp z hz.1.1)
      · have e := hs ⟨y.1, y.2.1⟩ hy.1.1
        change (j.symm (c y.1).1, (c y.1).2) = (y, 0)
        rw [e]
        exact Prod.ext (hjr y) rfl)

theorem restrictBase_proj (ν : NormalMicrobundle X k) (O : Set Y) (hO : IsOpen O) {z : Y}
    (hz : z ∈ (ν.restrictBase O hO).total) : (ν.restrictBase O hO).proj z = ν.proj z :=
  ofProj_proj hz

def push {Z : Set Y} (ν : NormalMicrobundle X k) (φ : AmbientIsotopy X Z) :
    NormalMicrobundle X k :=
  ofProj (φ.chartOne.target ∩ φ.chartOne.symm ⁻¹' ν.total)
    (φ.chartOne.isOpen_inter_preimage_symm ν.isOpen_total)
    (fun z => ν.proj (φ.chartOne.symm z))
    (ν.continuousOn_proj.comp (φ.chartOne.continuousOn_symm.mono inter_subset_left)
      fun _ h => h.2)
    (fun _ hz => ν.proj_mem hz.2)
    (fun x hx => by
      have hxd := φ.subset_domain hx
      have hfix : φ.chartOne x = x := φ.fixes 1 x hx
      have hinv : φ.chartOne.symm x = x := by
        conv_lhs => rw [← hfix]
        exact φ.chartOne.left_inv hxd
      refine ⟨hfix ▸ φ.chartOne.map_source hxd, ?_⟩
      rw [mem_preimage, hinv]; exact ν.subset_total hx)
    (fun x hx => by
      have hfix : φ.chartOne x = x := φ.fixes 1 x hx
      have hinv : φ.chartOne.symm x = x := by
        conv_lhs => rw [← hfix]
        exact φ.chartOne.left_inv (φ.subset_domain hx)
      rw [hinv, ν.proj_self hx])
    (fun x hx => by
      obtain ⟨c, hxc, hcT, hp, hs⟩ := ν.exists_chart hx
      have hfix : ∀ y ∈ X, φ.chartOne.symm y = y ∧ y ∈ φ.chartOne.target := by
        intro y hy
        have h : φ.chartOne y = y := φ.fixes 1 y hy
        refine ⟨?_, h ▸ φ.chartOne.map_source (φ.subset_domain hy)⟩
        conv_lhs => rw [← h]
        exact φ.chartOne.left_inv (φ.subset_domain hy)
      refine ⟨φ.chartOne.symm.trans c, ⟨(hfix x hx).2, ?_⟩,
        fun z hz => ⟨hz.1, hcT hz.2⟩, fun z hz => hp _ hz.2, fun y hy => ?_⟩
      · change φ.chartOne.symm x ∈ c.source
        rw [(hfix x hx).1]; exact hxc
      · have h1 := (hfix y.1 y.2).1
        have h2 : y.1 ∈ c.source := by
          have h3 : φ.chartOne.symm y.1 ∈ c.source := hy.2
          rwa [h1] at h3
        change c (φ.chartOne.symm y.1) = (y, 0)
        rw [h1]; exact hs y h2)

theorem push_carries {Z : Set Y} (ν : NormalMicrobundle X k) (φ : AmbientIsotopy X Z)
    {z : Y} (hd : z ∈ φ.domain) (ht : z ∈ ν.total) :
    φ.map 1 z ∈ (ν.push φ).total ∧ (ν.push φ).proj (φ.map 1 z) = ν.proj z := by
  have h : φ.chartOne.symm (φ.map 1 z) = z := φ.chartOne.left_inv hd
  have hm : φ.map 1 z ∈ (ν.push φ).total :=
    ⟨φ.chartOne.map_source hd, by rw [mem_preimage, h]; exact ht⟩
  refine ⟨hm, ?_⟩
  refine (ofProj_proj hm).trans ?_
  rw [h]

end NormalMicrobundle

def stableTotal (T : Set Y) (s : ℕ) : Set (Y × (Fin s → ℝ)) := T ×ˢ univ

def stableProj (π : Y → Y) (s : ℕ) (z : Y × (Fin s → ℝ)) : Y × (Fin s → ℝ) := (π z.1, 0)

theorem exists_isotopy_on_colour [TopologicalSpace.MetrizableSpace Y] {M : Set Y}
    (hM : IsClosed M) {m k : ℕ} {J : Type u} [TopologicalSpace J] [DiscreteTopology J]
    {Q O : Set Y} (hO : IsOpen O) (hQ : Q = M ∩ O) (ε : Q → J × (Fin m → ℝ))
    (hε : IsOpenEmbedding ε) (η η' : NormalMicrobundle Q k) {C : Set Y}
    (hC : IsClosed ((Subtype.val : Q → Y) ⁻¹' C)) (hCQ : C ⊆ Q) (hη : η.AgreeNear η' C)
    {D : Set Y} (hD : IsClosed D) (hDQ : D ⊆ Q) :
    ∃ Φ : AmbientIsotopy (M ×ˢ ({0} : Set (Fin (m + 1) → ℝ)))
        ((C ∪ (M \ Q)) ×ˢ ({0} : Set (Fin (m + 1) → ℝ))),
      Φ.CarriesData (stableTotal η.total (m + 1)) (stableProj η.proj (m + 1))
        (stableTotal η'.total (m + 1)) (stableProj η'.proj (m + 1)) (D ×ˢ {0}) := by
  classical
  have hQl : IsLocallyClosed Q := ⟨O, M, hO, hM, by rw [hQ, inter_comm]⟩
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨φ, Gφ, hGφ, hQG, hGd, hGt, hGv⟩ :=
    exists_isotopy_of_charted hQl hε η η' hC hη hCQ
  have hMQ : M \ Q = M \ O := by
    rw [hQ]; ext y; exact ⟨fun h => ⟨h.1, fun hO => h.2 ⟨h.1, hO⟩⟩, fun h => ⟨h.1, fun x => h.2 x.2⟩⟩
  have hz0 : IsClosed ({0} : Set (Fin m → ℝ)) := isClosed_singleton
  let M₁ : Set (Y × (Fin m → ℝ)) := M ×ˢ {0}
  let E : Set (Y × (Fin m → ℝ)) := φ.domain \ (M \ O) ×ˢ {0}
  have hE : IsOpen E := φ.isOpen_domain.sdiff ((hM.sdiff hO).prod hz0)
  let f : unitInterval × E → Y × (Fin m → ℝ) := fun w => φ.map w.1 w.2.1
  have hf : IsIsotopyOfOpenEmbeddings f := by
    have hED : E ⊆ φ.domain := sdiff_subset
    have hj : IsOpenEmbedding fun w : unitInterval × E =>
        ((w.1, ⟨w.2.1, hED w.2.2⟩) : unitInterval × φ.domain) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion hED
        (hE.preimage continuous_subtype_val))
    exact φ.isOpenEmbedding.comp hj
  have hfix : ∀ t, ∀ w : E, w.1 ∈ M₁ → f (t, w) = w.1 := by
    rintro t ⟨⟨y, v⟩, hyd, hyM⟩ ⟨hy, hv⟩
    refine φ.fixes t _ ⟨?_, hv⟩
    change y ∈ Q
    rw [hQ]
    exact ⟨hy, by_contra fun h => hyM ⟨⟨hy, h⟩, hv⟩⟩
  have hDE : D ×ˢ ({0} : Set (Fin m → ℝ)) ⊆ E := by
    rintro ⟨y, v⟩ ⟨hy, hv⟩
    refine ⟨φ.subset_domain ⟨hDQ hy, hv⟩, fun h => h.1.2 ?_⟩
    have := hDQ hy
    rw [hQ] at this
    exact this.2
  have hDM : D ×ˢ ({0} : Set (Fin m → ℝ)) ⊆ M₁ := by
    refine prod_mono (hDQ.trans ?_) Subset.rfl
    rw [hQ]; exact inter_subset_left
  obtain ⟨E', H, hE', hME', hHo, hH0, hHfix, ⟨N, hN, hDN, hNE, hHf⟩, ⟨K, hK, hKE, hHK⟩, hHP⟩ :=
    normalMicrobundle_isotopy_extension (W := Y × (Fin m → ℝ)) (M := M₁) (C := D ×ˢ {0})
      (E := E) (hD.prod hz0) hDM hE hDE f hf (fun w => φ.zero _ w.2.1) hfix
  let Hm : unitInterval → (Y × (Fin m → ℝ)) × ℝ → (Y × (Fin m → ℝ)) × ℝ := fun t z =>
    if h : z ∈ E' then H (t, ⟨z, h⟩) else z
  have hHm : ∀ t z (h : z ∈ E'), Hm t z = H (t, ⟨z, h⟩) := fun t z h => dite_eq_left h
  obtain ⟨NC, hNC, hCN, hφid⟩ := φ.rel
  let Φ₀ : AmbientIsotopy (M₁ ×ˢ ({0} : Set ℝ)) (((C ∪ (M \ Q)) ×ˢ {0}) ×ˢ ({0} : Set ℝ)) :=
    { domain := E'
      isOpen_domain := hE'
      subset_domain := hME'
      map := Hm
      isOpenEmbedding := by
        have e : (fun w : unitInterval × E' => (w.1, Hm w.1 w.2.1)) =
            fun w => (w.1, H w) := by
          funext w; rw [hHm w.1 w.2.1 w.2.2]
        rw [e]; exact hHo
      zero := fun z hz => by rw [hHm 0 z hz]; exact hH0 _
      fixes := fun t x hx => by rw [hHm t x (hME' hx)]; exact hHfix t ⟨x, hME' hx⟩ hx
      rel := by
        refine ⟨Prod.fst ⁻¹' (NC ∩ E) ∪ Prod.fst ⁻¹' Kᶜ,
          ((hNC.inter hE).preimage continuous_fst).union (hK.isOpen_compl.preimage continuous_fst),
          ?_, fun t z hz hd => ?_⟩
        · rintro ⟨⟨y, v⟩, r⟩ ⟨⟨hy, hv⟩, -⟩
          rcases hy with hy | hy
          · refine Or.inl ⟨hCN ⟨hy, hv⟩, φ.subset_domain ⟨hCQ hy, hv⟩, fun h => h.1.2 ?_⟩
            have := hCQ hy
            rw [hQ] at this
            exact this.2
          · rw [hMQ] at hy
            exact Or.inr fun h => (hKE h).2 ⟨hy, hv⟩
        · rw [hHm t z hd]
          rcases hz with hz | hz
          · exact hHP (NC ∩ E) (fun t x hx => hφid t _ hx.1 x.2.1) t ⟨z, hd⟩ hz
          · exact hHK t ⟨z, hd⟩ hz }
  have hC₀ : Φ₀.CarriesData (stableTotal η.total m ×ˢ univ)
      (fun z => (stableProj η.proj m z.1, 0)) (stableTotal η'.total m ×ˢ univ)
      (fun z => (stableProj η'.proj m z.1, 0)) ((D ×ˢ {0}) ×ˢ {0}) := by
    refine ⟨N ∩ Prod.fst ⁻¹' Gφ, hN.inter (hGφ.preimage continuous_fst), ?_,
      fun z hz => hNE hz.1, fun z hz => ⟨⟨(hGt hz.2).1, mem_univ _⟩, mem_univ _⟩, fun z hz => ?_⟩
    · rintro z hz
      refine ⟨hDN hz, hQG ⟨hDQ hz.1.1, hz.1.2⟩⟩
    · have hzE := hNE hz.1
      obtain ⟨h, hv⟩ := hHf 1 ⟨z, hzE⟩ hz.1
      have e : Φ₀.map 1 z = (φ.map 1 z.1, z.2) := (hHm 1 z hzE).trans hv
      obtain ⟨h₁, h₂⟩ := hGv z.1 hz.2
      have hz₀ : z.1 ∈ (η.stabilize m).total := hGt hz.2
      rw [η'.stabilize_proj m h₁, η.stabilize_proj m hz₀] at h₂
      rw [e]
      exact ⟨⟨⟨h₁.1, mem_univ _⟩, mem_univ _⟩, Prod.ext h₂ rfl⟩
  let a : ((Fin m → ℝ) × ℝ) ≃ₜ (Fin (m + 1) → ℝ) :=
    ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique (Fin 1) ℝ).symm).trans
      (NormalMicrobundle.appendHomeomorph m 1)
  let h : (Y × (Fin m → ℝ)) × ℝ ≃ₜ Y × (Fin (m + 1) → ℝ) :=
    (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl Y).prodCongr a)
  have ha0 : a 0 = 0 := by
    change NormalMicrobundle.appendHomeomorph m 1 (0, fun _ => 0) = 0
    exact NormalMicrobundle.appendHomeomorph_zero m 1
  have himg : ∀ S : Set Y, h '' ((S ×ˢ ({0} : Set (Fin m → ℝ))) ×ˢ ({0} : Set ℝ)) =
      S ×ˢ {0} := by
    intro S
    ext ⟨y, v⟩
    constructor
    · rintro ⟨⟨⟨y', u⟩, r⟩, ⟨⟨hy, hu⟩, hr⟩, e⟩
      rw [mem_singleton_iff] at hu hr
      subst hu hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hy, ha0⟩
    · rintro ⟨hy, hv⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact ⟨((y, 0), 0), ⟨⟨hy, rfl⟩, rfl⟩, Prod.ext rfl ha0⟩
  have htot : ∀ T : Set Y, h '' (stableTotal T m ×ˢ univ) = stableTotal T (m + 1) := by
    intro T
    ext ⟨y, v⟩
    constructor
    · rintro ⟨⟨⟨y', u⟩, r⟩, ⟨⟨hy, -⟩, -⟩, e⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact ⟨hy, mem_univ _⟩
    · rintro ⟨hy, -⟩
      exact ⟨((y, (a.symm v).1), (a.symm v).2), ⟨⟨hy, mem_univ _⟩, mem_univ _⟩,
        Prod.ext rfl (a.apply_symm_apply v)⟩
  have hproj : ∀ π : Y → Y, (fun w => h (stableProj π m (h.symm w).1, 0)) =
      stableProj π (m + 1) := by
    intro π
    funext w
    exact Prod.ext rfl ha0
  have hc := Φ₀.transport_carriesData h hC₀
  rw [htot, htot, hproj, hproj, himg D] at hc
  refine ⟨(Φ₀.transport h).copy (himg M).symm.subset (himg _).symm.subset, ?_⟩
  exact hc

theorem exists_colour_charts [TopologicalSpace.MetrizableSpace Y] {M : Set Y} (hM : IsClosed M)
    {m : ℕ} [ChartedSpace (Fin m → ℝ) M] :
    ∃ (N : ℕ) (J : Type u) (O D : Fin N → Set Y), (∀ c, IsOpen (O c)) ∧ (∀ c, IsClosed (D c)) ∧
      (∀ c, D c ⊆ M ∩ O c) ∧ M ⊆ ⋃ c, D c ∧
      ∀ c, ∃ ε : (M ∩ O c : Set Y) → J × (Fin m → ℝ), ∀ [TopologicalSpace J] [DiscreteTopology J],
        IsOpenEmbedding ε := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨N, J, P, hPo, hPc, hPd, hPu⟩ := exists_manifold_coloring (m := m) IsEmbedding.id M
    (fun _ : PUnit.{1} => univ) (fun _ => isOpen_univ) (iUnion_const _)
  let Mc : Fin N → Set M := fun c => ⋃ a, P c a
  have hMc : ∀ c, IsOpen (Mc c) := fun c => isOpen_iUnion (hPo c)
  have hMo : ∀ c, ∃ Oc : Set Y, IsOpen Oc ∧ Subtype.val ⁻¹' Oc = Mc c := fun c =>
    isOpen_induced_iff.mp (hMc c)
  choose O hO hOM using hMo
  obtain ⟨F, hFu, hFc, hFM⟩ := exists_iUnion_eq_closed_subset (u := Mc) hMc
    (fun x => (Set.toFinite _)) (by rw [← hPu])
  refine ⟨N, J, O, fun c => Subtype.val '' F c, hO,
    fun c => hM.isClosedMap_subtype_val _ (hFc c), fun c => ?_, fun y hy => ?_, fun c => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    have := hFM c hx
    rwa [← hOM] at this
  · obtain ⟨c, hc⟩ := mem_iUnion.mp (hFu.symm ▸ mem_univ (⟨y, hy⟩ : M))
    exact mem_iUnion.mpr ⟨c, ⟨y, hy⟩, hc, rfl⟩
  · let j : (M ∩ O c : Set Y) → M := fun q => ⟨q.1, q.2.1⟩
    have hj : ∀ q, j q ∈ Mc c := fun q => by
      rw [← hOM]; exact q.2.2
    have hex : ∀ q, ∃ a, j q ∈ P c a := fun q => mem_iUnion.mp (hj q)
    choose a ha using hex
    have hne : ∀ b : J, (P c b).Nonempty → ∃ x : M, P c b ⊆ (chartAt (Fin m → ℝ) x).source :=
      fun b hb => (hPc c b hb).2
    choose x hx using hne
    let ε : (M ∩ O c : Set Y) → J × (Fin m → ℝ) := fun q =>
      (a q, chartAt (Fin m → ℝ) (x (a q) ⟨_, ha q⟩) (j q))
    refine ⟨ε, ?_⟩
    intro _ _
    have huniq : ∀ q b, j q ∈ P c b → a q = b := fun q b hb => by
      by_contra hne
      exact disjoint_left.mp (hPd c _ _ hne) (ha q) hb
    have hεP : ∀ (b : J) (hb : (P c b).Nonempty) q, j q ∈ P c b →
        ε q = (b, chartAt (Fin m → ℝ) (x b hb) (j q)) := by
      intro b hb q hq
      have e := huniq q b hq
      subst e
      rfl
    have hjc : Continuous j := continuous_subtype_val.subtype_mk _
    have hje : IsOpenEmbedding j := by
      refine ⟨⟨⟨?_⟩, fun p q h => Subtype.ext (Subtype.ext_iff.mp h :)⟩, ?_⟩
      · change instTopologicalSpaceSubtype = _
        rw [instTopologicalSpaceSubtype, instTopologicalSpaceSubtype, induced_compose]
        rfl
      · have e : range j = Subtype.val ⁻¹' O c := by
          ext z
          exact ⟨fun ⟨q, hq⟩ => hq ▸ q.2.2, fun hz => ⟨⟨z.1, z.2, hz⟩, rfl⟩⟩
        rw [e]; exact (hO c).preimage continuous_subtype_val
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun p q h => ?_) fun U hU => ?_
    · rw [continuous_iff_continuousAt]
      intro q₀
      have hV : IsOpen (j ⁻¹' P c (a q₀)) := (hPo c _).preimage hjc
      have hn : (P c (a q₀)).Nonempty := ⟨_, ha q₀⟩
      have hc : ContinuousOn ε (j ⁻¹' P c (a q₀)) := by
        refine ContinuousOn.congr (continuousOn_const.prodMk
          ((chartAt (Fin m → ℝ) (x _ hn)).continuousOn.comp hjc.continuousOn
            fun q hq => hx _ hn hq)) fun q hq => hεP _ hn q hq
      exact hc.continuousAt (hV.mem_nhds (ha q₀))
    · have h1 : a p = a q := congrArg Prod.fst h
      have hn : (P c (a p)).Nonempty := ⟨_, ha p⟩
      have hq : j q ∈ P c (a p) := h1 ▸ ha q
      rw [hεP _ hn p (ha p), hεP _ hn q hq] at h
      exact hje.injective ((chartAt (Fin m → ℝ) (x _ hn)).injOn (hx _ hn (ha p))
        (hx _ hn hq) (congrArg Prod.snd h))
    · have e : ε '' U = ⋃ b, ⋃ hb : (P c b).Nonempty, ({b} : Set J) ×ˢ
          (chartAt (Fin m → ℝ) (x b hb) '' (j '' U ∩ P c b)) := by
        ext ⟨b, v⟩
        simp only [mem_iUnion, mem_prod, mem_singleton_iff]
        constructor
        · rintro ⟨q, hq, h⟩
          have hn : (P c (a q)).Nonempty := ⟨_, ha q⟩
          rw [hεP _ hn q (ha q)] at h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨_, hn, rfl, j q, ⟨mem_image_of_mem _ hq, ha q⟩, rfl⟩
        · rintro ⟨b', hn, rfl, z, ⟨⟨q, hq, rfl⟩, hz⟩, rfl⟩
          exact ⟨q, hq, hεP _ hn q hz⟩
      rw [e]
      refine isOpen_iUnion fun b => isOpen_iUnion fun hb => (isOpen_discrete _).prod ?_
      exact (chartAt (Fin m → ℝ) (x b hb)).isOpen_image_of_subset_source
        ((hje.isOpenMap _ hU).inter (hPo c b)) (inter_subset_right.trans (hx b hb))

def AgreeData (T : Set Y) (π : Y → Y) (T' : Set Y) (π' : Y → Y) (A : Set Y) : Prop :=
  ∃ G : Set Y, IsOpen G ∧ A ⊆ G ∧ G ⊆ T ∧ G ⊆ T' ∧ ∀ z ∈ G, π z = π' z

def stableHomeomorph (Y : Type u) [TopologicalSpace Y] (s t : ℕ) :
    (Y × (Fin s → ℝ)) × (Fin t → ℝ) ≃ₜ Y × (Fin (s + t) → ℝ) :=
  (Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl Y).prodCongr (NormalMicrobundle.appendHomeomorph s t))

theorem stableHomeomorph_zero (s t : ℕ) (y : Y) :
    stableHomeomorph Y s t ((y, 0), 0) = (y, 0) :=
  Prod.ext rfl (NormalMicrobundle.appendHomeomorph_zero s t)

theorem stableHomeomorph_image_zero (s t : ℕ) (S : Set Y) :
    stableHomeomorph Y s t '' ((S ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin t → ℝ))) =
      S ×ˢ {0} := by
  ext ⟨y, v⟩
  constructor
  · rintro ⟨⟨⟨y', u⟩, r⟩, ⟨⟨hy, hu⟩, hr⟩, e⟩
    rw [mem_singleton_iff] at hu hr
    subst hu hr
    rw [stableHomeomorph_zero] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hy, rfl⟩
  · rintro ⟨hy, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact ⟨((y, 0), 0), ⟨⟨hy, rfl⟩, rfl⟩, stableHomeomorph_zero s t y⟩

theorem stableHomeomorph_image_total (s t : ℕ) (T : Set Y) :
    stableHomeomorph Y s t '' stableTotal (stableTotal T s) t = stableTotal T (s + t) := by
  ext ⟨y, v⟩
  constructor
  · rintro ⟨⟨⟨y', u⟩, r⟩, ⟨⟨hy, -⟩, -⟩, e⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj e
    exact ⟨hy, mem_univ _⟩
  · rintro ⟨hy, -⟩
    let a := NormalMicrobundle.appendHomeomorph s t
    exact ⟨((y, (a.symm v).1), (a.symm v).2), ⟨⟨hy, mem_univ _⟩, mem_univ _⟩,
      Prod.ext rfl (a.apply_symm_apply v)⟩

def stableHomeomorph₂ (Y : Type u) [TopologicalSpace Y] (s a b : ℕ) :
    ((Y × (Fin s → ℝ)) × (Fin a → ℝ)) × (Fin b → ℝ) ≃ₜ Y × (Fin (s + a + b) → ℝ) :=
  ((stableHomeomorph Y s a).prodCongr (Homeomorph.refl _)).trans (stableHomeomorph Y (s + a) b)

theorem stableHomeomorph₂_zero (s a b : ℕ) (y : Y) :
    stableHomeomorph₂ Y s a b (((y, 0), 0), 0) = (y, 0) := by
  change stableHomeomorph Y (s + a) b (stableHomeomorph Y s a ((y, 0), 0), 0) = _
  rw [stableHomeomorph_zero, stableHomeomorph_zero]

theorem stableHomeomorph₂_image (s a b : ℕ)
    (S : Set ((Y × (Fin s → ℝ)) × (Fin a → ℝ))) (R : Set (Fin b → ℝ)) :
    stableHomeomorph₂ Y s a b '' (S ×ˢ R) =
      stableHomeomorph Y (s + a) b '' ((stableHomeomorph Y s a '' S) ×ˢ R) := by
  change (stableHomeomorph Y (s + a) b ∘ Prod.map (stableHomeomorph Y s a) id) '' (S ×ˢ R) = _
  rw [image_comp, prodMap_image_prod, image_id]

theorem stableHomeomorph₂_image_zero (s a b : ℕ) (S : Set Y) :
    stableHomeomorph₂ Y s a b '' (((S ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin a → ℝ)))
      ×ˢ ({0} : Set (Fin b → ℝ))) = S ×ˢ {0} := by
  rw [stableHomeomorph₂_image, stableHomeomorph_image_zero, stableHomeomorph_image_zero]

theorem stableHomeomorph₂_image_total (s a b : ℕ) (T : Set Y) :
    stableHomeomorph₂ Y s a b '' stableTotal (stableTotal (stableTotal T s) a) b =
      stableTotal T (s + a + b) := by
  change stableHomeomorph₂ Y s a b '' (stableTotal (stableTotal T s) a ×ˢ univ) = _
  rw [stableHomeomorph₂_image, stableHomeomorph_image_total]
  exact stableHomeomorph_image_total (s + a) b T

theorem stableHomeomorph₂_proj (s a b : ℕ) (π : Y → Y) (w : Y × (Fin (s + a + b) → ℝ)) :
    stableHomeomorph₂ Y s a b (stableProj (stableProj (stableProj π s) a) b
      ((stableHomeomorph₂ Y s a b).symm w)) = stableProj π (s + a + b) w := by
  let h := stableHomeomorph₂ Y s a b
  obtain ⟨z, rfl⟩ := h.surjective w
  have h₁ : (h z).1 = z.1.1.1 := rfl
  change h (stableProj (stableProj (stableProj π s) a) b (h.symm (h z))) = (π (h z).1, 0)
  rw [h.symm_apply_apply, h₁]
  exact stableHomeomorph₂_zero s a b _

namespace NormalMicrobundle

variable {X : Set Y} {k : ℕ}

def transport (ν : NormalMicrobundle X k) (h : Y ≃ₜ Y') : NormalMicrobundle (h '' X) k :=
  ofProj (h '' ν.total) (h.isOpenMap _ ν.isOpen_total) (fun w => h (ν.proj (h.symm w)))
    (h.continuous.comp_continuousOn (ν.continuousOn_proj.comp h.symm.continuous.continuousOn
      (by
        rintro _ ⟨z, hz, rfl⟩
        rwa [h.symm_apply_apply])))
    (by
      rintro _ ⟨z, hz, rfl⟩
      rw [h.symm_apply_apply]
      exact mem_image_of_mem _ (ν.proj_mem hz))
    (image_mono ν.subset_total)
    (by
      rintro _ ⟨x, hx, rfl⟩
      rw [h.symm_apply_apply, ν.proj_self hx])
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hxc, hcT, hp, hs⟩ := ν.exists_chart hx
      let e : X ≃ₜ h '' X := h.image X
      refine ⟨h.symm.transOpenPartialHomeomorph (c.transHomeomorph (e.prodCongr
        (Homeomorph.refl _))), ?_, fun w hw => ?_, fun w hw => ?_, fun y hy => ?_⟩
      · change h.symm (h x) ∈ c.source
        rwa [h.symm_apply_apply]
      · have h1 := hcT hw
        exact ⟨_, h1, h.apply_symm_apply w⟩
      · exact congrArg h (hp _ hw)
      · have hy' : h.symm y.1 ∈ c.source := hy
        have hyX : h.symm y.1 ∈ X := by
          obtain ⟨z, hz, hzy⟩ := y.2
          rw [← hzy, h.symm_apply_apply]; exact hz
        have hs' := hs ⟨_, hyX⟩ hy'
        change (e (c (h.symm y.1)).1, (c (h.symm y.1)).2) = (y, 0)
        rw [hs']
        exact Prod.ext (Subtype.ext (h.apply_symm_apply y.1)) rfl)

theorem transport_total (ν : NormalMicrobundle X k) (h : Y ≃ₜ Y') :
    (ν.transport h).total = h '' ν.total :=
  rfl

theorem transport_proj (ν : NormalMicrobundle X k) (h : Y ≃ₜ Y') {w : Y'}
    (hw : w ∈ (ν.transport h).total) : (ν.transport h).proj w = h (ν.proj (h.symm w)) :=
  ofProj_proj hw

def reindex {k' : ℕ} (ν : NormalMicrobundle X k) (h : k = k') : NormalMicrobundle X k' :=
  h ▸ ν

theorem reindex_total {k' : ℕ} (ν : NormalMicrobundle X k) (h : k = k') :
    (ν.reindex h).total = ν.total := by
  subst h; rfl

theorem reindex_proj {k' : ℕ} (ν : NormalMicrobundle X k) (h : k = k') :
    (ν.reindex h).proj = ν.proj := by
  subst h; rfl

def rebase {X' : Set Y} (ν : NormalMicrobundle X k) (h : X = X') : NormalMicrobundle X' k :=
  h ▸ ν

theorem rebase_total {X' : Set Y} (ν : NormalMicrobundle X k) (h : X = X') :
    (ν.rebase h).total = ν.total := by
  subst h; rfl

theorem rebase_proj {X' : Set Y} (ν : NormalMicrobundle X k) (h : X = X') :
    (ν.rebase h).proj = ν.proj := by
  subst h; rfl

end NormalMicrobundle

theorem dimension_le_of_isClosed {m w : ℕ} {W : Type u} [TopologicalSpace W]
    [ChartedSpace (Fin w → ℝ) W] {M : Set W} [ChartedSpace (Fin m → ℝ) M] (x : M) : m ≤ w := by
  by_contra hlt
  rw [not_le] at hlt
  set e := chartAt (Fin m → ℝ) x
  set χ := chartAt (Fin w → ℝ) x.1
  have hx : x ∈ e.source := mem_chart_source _ x
  let U : Set (Fin m → ℝ) := e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' χ.source)
  have hU : IsOpen U := e.isOpen_inter_preimage_symm
    (χ.open_source.preimage continuous_subtype_val)
  have hxU : e x ∈ U := ⟨e.map_source hx, by
    change (e.symm (e x)).1 ∈ χ.source
    rw [e.left_inv hx]; exact mem_chart_source _ _⟩
  let ι : (Fin w → ℝ) → (Fin m → ℝ) := fun v i => if h : i.1 < w then v ⟨i.1, h⟩ else 0
  have hι : Continuous ι := continuous_pi fun i => by
    simp only [ι]
    split_ifs
    exacts [continuous_apply _, continuous_const]
  have hιi : Injective ι := fun a b h => funext fun j => by
    have := congrFun h ⟨j.1, j.2.trans hlt⟩
    simpa only [ι, dite_eq_left j.2] using this
  let f : (Fin m → ℝ) → (Fin m → ℝ) := fun v => ι (χ (e.symm v).1)
  have hfc : ContinuousOn f U := hι.comp_continuousOn (χ.continuousOn.comp
    (continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.mono inter_subset_left))
    fun v hv => hv.2)
  have hfi : InjOn f U := fun a ha b hb h => by
    have h1 := χ.injOn ha.2 hb.2 (hιi h)
    exact e.symm.injOn ha.1 hb.1 (Subtype.ext h1)
  have ho := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl hfc hfi hU
  have hz : ∀ v ∈ f '' U, v ⟨w, hlt⟩ = 0 := by
    rintro _ ⟨v, -, rfl⟩
    exact dite_eq_right (lt_irrefl w)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho (f (e x)) (mem_image_of_mem f hxU)
  have h1 : Function.update (f (e x)) ⟨w, hlt⟩ (δ / 2) ∈ f '' U := by
    refine hb (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr fun i => ?_))
    by_cases hi : i = ⟨w, hlt⟩
    · subst hi
      rw [Function.update_self, hz _ (mem_image_of_mem f hxU), Real.dist_eq, sub_zero,
        abs_of_pos (by positivity)]
      linarith
    · rw [Function.update_of_ne hi, dist_self]; exact hδ
  have h2 := hz _ h1
  rw [Function.update_self] at h2
  linarith

theorem exists_composed_normalMicrobundle {m w s : ℕ} {W : Type u} [TopologicalSpace W]
    [TopologicalSpace.MetrizableSpace W] [ChartedSpace (Fin w → ℝ) W] (hmw : m ≤ w)
    {J : Type u} [TopologicalSpace J] [DiscreteTopology J] {Q : Set W} (hQ : IsLocallyClosed Q)
    (ε : Q → J × (Fin m → ℝ)) (hε : IsOpenEmbedding ε) :
    Nonempty (NormalMicrobundle (((Q ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))))
      (w - m + s + m)) := by
  classical
  by_cases hQe : Q = ∅
  · have hX : ((Q ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))) = ∅ := by
      rw [hQe, empty_prod, empty_prod]
    refine ⟨NormalMicrobundle.ofProj ∅ isOpen_empty id continuousOn_id (fun _ h => h.elim)
      hX.subset (fun x _ => rfl) fun x hx => ?_⟩
    rw [hX] at hx; exact hx.elim
  obtain ⟨q₀, hq₀⟩ := nonempty_iff_ne_empty.mpr hQe
  have : Nonempty Q := ⟨⟨q₀, hq₀⟩⟩
  obtain ⟨Wr, hWr, hQW, r, hr⟩ := exists_retraction_onto_charted hQ ε hε
  let εp := hε.toOpenPartialHomeomorph ε
  have hεs : ∀ q, εp.symm (ε q) = q := fun q => hε.toOpenPartialHomeomorph_left_inv _
  have hεr : ∀ z ∈ range ε, ε (εp.symm z) = z := by
    rintro _ ⟨q, rfl⟩; rw [hεs]
  have hεc : ContinuousOn εp.symm (range ε) := by
    have h := εp.continuousOn_symm
    rwa [show εp.target = range ε by simp [εp]] at h
  let rr : W → Q := fun y => if h : y ∈ Wr then r ⟨y, h⟩ else ⟨q₀, hq₀⟩
  have hrr : ContinuousOn rr Wr := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact r.continuous.congr fun y => (show rr y.1 = r y from dite_eq_left y.2).symm
  have hrrQ : ∀ q : Q, rr q.1 = q := fun q => by
    simp only [rr, dite_eq_left (hQW q.2)]; exact hr q
  let Y := (W × (Fin s → ℝ)) × (Fin m → ℝ)
  let fv : Y → J × (Fin m → ℝ) := fun z => ((ε (rr z.1.1)).1, (ε (rr z.1.1)).2 + z.2)
  have hy : Continuous fun z : Y => z.1.1 := continuous_fst.comp continuous_fst
  have hrc : ContinuousOn (fun z : Y => ε (rr z.1.1)) {z | z.1.1 ∈ Wr} :=
    hε.continuous.comp_continuousOn (hrr.comp hy.continuousOn fun _ h => h)
  have hfvc : ContinuousOn fv {z | z.1.1 ∈ Wr} :=
    (continuous_fst.comp_continuousOn hrc).prodMk
      ((continuous_snd.comp_continuousOn hrc).add continuous_snd.continuousOn)
  let T : Set Y := {z | z.1.1 ∈ Wr} ∩ fv ⁻¹' range ε
  have hT : IsOpen T := hfvc.isOpen_inter_preimage (hWr.preimage hy) hε.isOpen_range
  let π : Y → Y := fun z => (((εp.symm (fv z)).1, 0), 0)
  have hπc : ContinuousOn π T :=
    ((continuous_subtype_val.comp_continuousOn (hεc.comp (hfvc.mono inter_subset_left)
      fun _ h => h.2)).prodMk continuousOn_const).prodMk continuousOn_const
  let X : Set Y := (Q ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))
  have hfvX : ∀ q : Q, fv ((q.1, 0), 0) = ε q := fun q => by
    change ((ε (rr q.1)).1, (ε (rr q.1)).2 + 0) = ε q
    rw [hrrQ, add_zero]
  have hXT : ∀ q : Q, ((q.1, (0 : Fin s → ℝ)), (0 : Fin m → ℝ)) ∈ T := fun q =>
    ⟨hQW q.2, show fv ((q.1, 0), 0) ∈ range ε from (hfvX q) ▸ mem_range_self _⟩
  have hXq : ∀ x ∈ X, ∃ q : Q, x = ((q.1, 0), 0) := by
    rintro ⟨⟨y, u⟩, v⟩ ⟨⟨hy, hu⟩, hv⟩
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    exact ⟨⟨y, hy⟩, rfl⟩
  have hXm : ∀ q : Q, ((q.1, (0 : Fin s → ℝ)), (0 : Fin m → ℝ)) ∈ X := fun q =>
    ⟨⟨q.2, rfl⟩, rfl⟩
  refine ⟨NormalMicrobundle.ofProj T hT π hπc (fun z _ => hXm _)
    (fun x hx => by obtain ⟨q, rfl⟩ := hXq x hx; exact hXT q)
    (fun x hx => by
      obtain ⟨q, rfl⟩ := hXq x hx
      change (((εp.symm (fv ((q.1, 0), 0))).1, 0), 0) = ((q.1, 0), 0)
      rw [hfvX, hεs])
    fun x hx => ?_⟩
  obtain ⟨q, rfl⟩ := hXq x hx
  set χ := chartAt (Fin w → ℝ) q.1 with hχ
  let F : ((Fin w → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (Fin (w - m + s + m) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      omega)
  let bx : X → Q := fun x => ⟨x.1.1.1, x.2.1.1⟩
  have hbxc : Continuous bx := (continuous_fst.comp (continuous_fst.comp
    continuous_subtype_val)).subtype_mk _
  have hbx : ∀ x : X, x.1 = (((bx x).1, 0), 0) := fun x => by
    obtain ⟨q', e⟩ := hXq x.1 x.2
    have h2 : (bx x).1 = q'.1 := by change x.1.1.1 = q'.1; rw [e]
    rw [h2]; exact e
  let P : Y → X := fun z => ⟨π z, hXm _⟩
  let src : Set Y := T ∩ {z | z.1.1 ∈ χ.source} ∩ π ⁻¹' {p | p.1.1 ∈ χ.source}
  let fw : Y → X × (Fin (w - m + s + m) → ℝ) := fun z =>
    (P z, F (χ z.1.1 - χ (π z).1.1, z.1.2))
  let yb : X × (Fin (w - m + s + m) → ℝ) → W := fun a => χ.symm (χ (bx a.1).1 + (F.symm a.2).1)
  let bw : X × (Fin (w - m + s + m) → ℝ) → Y := fun a =>
    ((yb a, (F.symm a.2).2), (ε (bx a.1)).2 - (ε (rr (yb a))).2)
  let tgt : Set (X × (Fin (w - m + s + m) → ℝ)) :=
    {a | (bx a.1).1 ∈ χ.source ∧ χ (bx a.1).1 + (F.symm a.2).1 ∈ χ.target ∧ yb a ∈ Wr ∧
      (ε (rr (yb a))).1 = (ε (bx a.1)).1}
  have hfw : ∀ z ∈ src, yb (fw z) = z.1.1 := by
    intro z hz
    change χ.symm (χ (π z).1.1 + (F.symm (F (χ z.1.1 - χ (π z).1.1, z.1.2))).1) = z.1.1
    rw [F.symm_apply_apply, add_sub_cancel]
    exact χ.left_inv hz.1.2
  have hfvb : ∀ a ∈ tgt, fv (bw a) = ε (bx a.1) := fun a ha =>
    Prod.ext ha.2.2.2 (add_sub_cancel _ _)
  have hyb : ∀ a ∈ tgt, yb a ∈ χ.source := fun a ha => χ.map_target ha.2.1
  have hπb : ∀ a ∈ tgt, π (bw a) = a.1.1 := by
    intro a ha
    change (((εp.symm (fv (bw a))).1, 0), 0) = a.1.1
    rw [hfvb a ha, hεs]
    exact (hbx a.1).symm
  have hmaps : ∀ z ∈ src, fw z ∈ tgt := by
    intro z hz
    have hy := hfw z hz
    have hq : ε (bx (fw z).1) = fv z := hεr _ hz.1.1.2
    refine ⟨hz.2, ?_, hy.symm ▸ hz.1.1.1, ?_⟩
    · change χ (π z).1.1 + (F.symm (F (χ z.1.1 - χ (π z).1.1, z.1.2))).1 ∈ χ.target
      rw [F.symm_apply_apply, add_sub_cancel]
      exact χ.map_source hz.1.2
    · rw [hy, hq]
  have hmapt : ∀ a ∈ tgt, bw a ∈ src := by
    intro a ha
    refine ⟨⟨⟨ha.2.2.1, show fv (bw a) ∈ range ε from (hfvb a ha) ▸ mem_range_self _⟩,
      hyb a ha⟩, ?_⟩
    change (π (bw a)).1.1 ∈ χ.source
    rw [hπb a ha, hbx a.1]; exact ha.1
  have hbwfw : ∀ z ∈ src, bw (fw z) = z := by
    intro z hz
    have hy := hfw z hz
    have hq : ε (bx (fw z).1) = fv z := hεr _ hz.1.1.2
    refine Prod.ext (Prod.ext hy ?_) ?_
    · change (F.symm (F (χ z.1.1 - χ (π z).1.1, z.1.2))).2 = z.1.2
      rw [F.symm_apply_apply]
    · change (ε (bx (fw z).1)).2 - (ε (rr (yb (fw z)))).2 = z.2
      rw [hy, hq]
      exact add_sub_cancel_left _ _
  have hfwbw : ∀ a ∈ tgt, fw (bw a) = a := by
    intro a ha
    have hp := hπb a ha
    refine Prod.ext (Subtype.ext hp) ?_
    change F (χ (yb a) - χ (π (bw a)).1.1, (F.symm a.2).2) = a.2
    have h1 : χ (yb a) = χ (bx a.1).1 + (F.symm a.2).1 := χ.right_inv ha.2.1
    have h2 : (π (bw a)).1.1 = (bx a.1).1 := by rw [hp, hbx a.1]
    rw [h1, h2, add_sub_cancel_left, Prod.mk.eta, F.apply_symm_apply]
  have hsrc : IsOpen src := by
    have h1 : IsOpen (T ∩ {z | z.1.1 ∈ χ.source}) := hT.inter (χ.open_source.preimage hy)
    exact (hπc.mono inter_subset_left).isOpen_inter_preimage h1
      (χ.open_source.preimage (continuous_fst.comp continuous_fst))
  have hbv : Continuous fun a : X × (Fin (w - m + s + m) → ℝ) => (bx a.1).1 :=
    continuous_subtype_val.comp (hbxc.comp continuous_fst)
  have hFs : Continuous fun a : X × (Fin (w - m + s + m) → ℝ) => F.symm a.2 :=
    F.symm.continuous.comp continuous_snd
  have hsum : ContinuousOn (fun a : X × (Fin (w - m + s + m) → ℝ) =>
      χ (bx a.1).1 + (F.symm a.2).1) {a | (bx a.1).1 ∈ χ.source} :=
    (χ.continuousOn.comp hbv.continuousOn fun _ h => h).add
      (continuous_fst.comp hFs).continuousOn
  have hybc : ContinuousOn yb ({a | (bx a.1).1 ∈ χ.source} ∩
      (fun a => χ (bx a.1).1 + (F.symm a.2).1) ⁻¹' χ.target) :=
    χ.continuousOn_symm.comp (hsum.mono inter_subset_left) fun _ h => h.2
  have hbec : Continuous fun a : X × (Fin (w - m + s + m) → ℝ) => ε (bx a.1) :=
    hε.continuous.comp (hbxc.comp continuous_fst)
  have htgt : IsOpen tgt := by
    let A₁ : Set (X × (Fin (w - m + s + m) → ℝ)) := {a | (bx a.1).1 ∈ χ.source} ∩
      (fun a => χ (bx a.1).1 + (F.symm a.2).1) ⁻¹' χ.target
    have h1 : IsOpen A₁ := hsum.isOpen_inter_preimage (χ.open_source.preimage hbv) χ.open_target
    have h2 : IsOpen (A₁ ∩ yb ⁻¹' Wr) := hybc.isOpen_inter_preimage h1 hWr
    have h3 : ContinuousOn (fun a => ((ε (rr (yb a))).1, (ε (bx a.1)).1)) (A₁ ∩ yb ⁻¹' Wr) :=
      (continuous_fst.comp_continuousOn (hε.continuous.comp_continuousOn
        (hrr.comp (hybc.mono inter_subset_left) fun _ h => h.2))).prodMk
        (continuous_fst.comp hbec).continuousOn
    have h4 := h3.isOpen_inter_preimage h2 (isOpen_discrete {p : J × J | p.1 = p.2})
    have e : tgt = A₁ ∩ yb ⁻¹' Wr ∩ (fun a => ((ε (rr (yb a))).1, (ε (bx a.1)).1)) ⁻¹'
        {p : J × J | p.1 = p.2} := by
      ext a
      exact ⟨fun h => ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩,
        fun h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩⟩
    rw [e]; exact h4
  have hPc : ContinuousOn P src :=
    (hπc.mono (inter_subset_left.trans inter_subset_left)).domRestrict.subtype_mk _
      |> fun h => continuousOn_iff_continuous_domRestrict.mpr h
  have hfwc : ContinuousOn fw src := by
    refine hPc.prodMk (F.continuous.comp_continuousOn (ContinuousOn.prodMk (ContinuousOn.sub ?_ ?_)
      (continuous_snd.comp continuous_fst).continuousOn))
    · exact χ.continuousOn.comp hy.continuousOn fun z hz => hz.1.2
    · exact χ.continuousOn.comp (hy.comp_continuousOn (hπc.mono
        (inter_subset_left.trans inter_subset_left))) fun z hz => hz.2
  have hbwc : ContinuousOn bw tgt := by
    have h1 : ContinuousOn yb tgt := hybc.mono fun a ha => ⟨ha.1, ha.2.1⟩
    refine (h1.prodMk (continuous_snd.comp hFs).continuousOn).prodMk
      (ContinuousOn.sub (continuous_snd.comp hbec).continuousOn ?_)
    exact continuous_snd.comp_continuousOn (hε.continuous.comp_continuousOn
      (hrr.comp h1 fun a ha => ha.2.2.1))
  let c : OpenPartialHomeomorph Y (X × (Fin (w - m + s + m) → ℝ)) :=
    { toFun := fw
      invFun := bw
      source := src
      target := tgt
      map_source' := hmaps
      map_target' := hmapt
      left_inv' := hbwfw
      right_inv' := hfwbw
      open_source := hsrc
      open_target := htgt
      continuousOn_toFun := hfwc
      continuousOn_invFun := hbwc }
  have hπx : ∀ q' : Q, π ((q'.1, 0), 0) = ((q'.1, 0), 0) := fun q' => by
    change (((εp.symm (fv ((q'.1, 0), 0))).1, 0), 0) = ((q'.1, 0), 0)
    rw [hfvX, hεs]
  refine ⟨c, ⟨⟨hXT q, mem_chart_source _ _⟩, ?_⟩, fun z hz => hz.1.1, fun z _ => rfl,
    fun y hys => ?_⟩
  · change (π ((q.1, 0), 0)).1.1 ∈ χ.source
    rw [hπx]; exact mem_chart_source _ _
  · change (P y.1, F (χ y.1.1.1 - χ (π y.1).1.1, y.1.1.2)) = (y, 0)
    have e := hbx y
    have hp : π y.1 = y.1 := by rw [e]; exact hπx _
    have hu : y.1.1.2 = 0 := by rw [e]
    refine Prod.ext (Subtype.ext hp) ?_
    change F (χ y.1.1.1 - χ (π y.1).1.1, y.1.1.2) = 0
    rw [hp, sub_self, hu]
    exact F.map_zero

theorem normalMicrobundle_stable_existence {m w : ℕ} {W : Type u} [TopologicalSpace W]
    [TopologicalSpace.MetrizableSpace W] [ChartedSpace (Fin w → ℝ) W] {M : Set W}
    (hM : IsClosed M) [ChartedSpace (Fin m → ℝ) M] {C U : Set M} (hC : IsClosed C)
    (hU : IsOpen U) (hCU : C ⊆ U) (γ : NormalMicrobundle (Subtype.val '' U) (w - m)) :
    ∃ (s : ℕ) (ξ : NormalMicrobundle (M ×ˢ ({0} : Set (Fin s → ℝ))) (w - m + s)),
      ξ.AgreeNear (γ.stabilize s) ((Subtype.val '' C) ×ˢ {0}) := by
  classical
  by_cases hMe : M = ∅
  · have hX : M ×ˢ ({0} : Set (Fin 0 → ℝ)) = ∅ := by rw [hMe, empty_prod]
    have hC0 : (Subtype.val '' C : Set W) = ∅ := eq_empty_of_forall_notMem fun y ⟨x, _, _⟩ => by
      exact eq_empty_iff_forall_notMem.mp hMe _ x.2
    refine ⟨0, NormalMicrobundle.ofProj ∅ isOpen_empty id continuousOn_id (fun _ h => h.elim)
      hX.subset (fun _ _ => rfl) fun x hx => (by rw [hX] at hx; exact hx.elim), ?_⟩
    rw [NormalMicrobundle.agreeNear_iff]
    exact ⟨∅, isOpen_empty, by rw [hC0, empty_prod], empty_subset _, empty_subset _,
      fun _ h => h.elim⟩
  have hmw : m ≤ w := by
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hMe
    exact dimension_le_of_isClosed (W := W) (M := M) ⟨y, hy⟩
  obtain ⟨N, J, O, Dc, hO, hDc, hDO, hMD, hε⟩ := exists_colour_charts (m := m) hM
  obtain ⟨OU, hOU, hOUU⟩ := isOpen_induced_iff.mp hU
  set C' : Set W := Subtype.val '' C with hC'
  have hC'c : IsClosed C' := hM.isClosedMap_subtype_val _ hC
  have hC'M : C' ⊆ M := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hUM : (Subtype.val '' U : Set W) = M ∩ OU := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hOUU] at hx; exact ⟨x.2, hx⟩
    · exact fun h => ⟨⟨y, h.1⟩, by rw [← hOUU]; exact h.2, rfl⟩
  have hC'U : C' ⊆ OU := by
    rintro _ ⟨x, hx, rfl⟩
    have := hCU hx
    rw [← hOUU] at this; exact this
  let A : ℕ → Set W := fun i => C' ∪ ⋃ c : Fin N, ⋃ _ : c.1 < i, Dc c
  have hAc : ∀ i, IsClosed (A i) := fun i => hC'c.union
    (isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ => hDc c)
  have hDM : ∀ c, Dc c ⊆ M := fun c => (hDO c).trans inter_subset_left
  have hAM : ∀ i, A i ⊆ M := fun i y h => by
    rcases h with h | h
    · exact hC'M h
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    exact hDM c (mem_iUnion.mp hc).2
  have hP : ∀ i ≤ N, ∃ (s : ℕ) (Oi : Set W) (_ : IsOpen Oi) (ξ : NormalMicrobundle
      ((M ∩ Oi) ×ˢ ({0} : Set (Fin s → ℝ))) (w - m + s)), A i ⊆ Oi ∧
      AgreeData ξ.total ξ.proj (stableTotal γ.total s) (stableProj γ.proj s) (C' ×ˢ {0}) := by
    intro i
    induction i with
    | zero =>
      intro _
      have eA : A 0 = C' := by
        refine union_eq_left.mpr fun y hy => ?_
        obtain ⟨c, hc⟩ := mem_iUnion.mp hy
        exact absurd (mem_iUnion.mp hc).1 (Nat.not_lt_zero _)
      have eX : (Subtype.val '' U : Set W) ×ˢ ({0} : Set (Fin 0 → ℝ)) =
          (M ∩ OU) ×ˢ {0} := by rw [hUM]
      refine ⟨0, OU, hOU, (γ.stabilize 0).rebase eX, eA ▸ hC'U, γ.total ×ˢ univ,
        γ.isOpen_total.prod isOpen_univ, ?_, ?_, subset_rfl, fun z hz => ?_⟩
      · rintro ⟨y, v⟩ ⟨hy, -⟩
        refine ⟨γ.subset_total ?_, mem_univ _⟩
        rw [hUM]; exact ⟨hC'M hy, hC'U hy⟩
      · rw [NormalMicrobundle.rebase_total]; exact subset_rfl
      · rw [NormalMicrobundle.rebase_proj, γ.stabilize_proj 0 hz]; rfl
    | succ i ih =>
      intro hi
      have hiN : i < N := Nat.lt_of_succ_le hi
      obtain ⟨s, Oi, hOi, ξ, hAOi, Gγ, hGγ, hCG, hGξ, hGγt, hGp⟩ := ih hiN.le
      let c : Fin N := ⟨i, hiN⟩
      obtain ⟨εc, hεc⟩ := hε c
      let : TopologicalSpace J := ⊥
      have : DiscreteTopology J := ⟨rfl⟩
      have hQc : IsLocallyClosed (M ∩ O c) := ⟨O c, M, hO c, hM, inter_comm _ _⟩
      obtain ⟨θ₀⟩ := exists_composed_normalMicrobundle (s := s) hmw hQc εc hεc
      let Y₁ := (W × (Fin s → ℝ)) × (Fin m → ℝ)
      let M₁ : Set Y₁ := (M ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))
      have hM₁ : IsClosed M₁ := (hM.prod isClosed_singleton).prod isClosed_singleton
      let X₁ : Set Y₁ := ((M ∩ Oi) ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))
      let X₂ : Set Y₁ := ((M ∩ O c) ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))
      let ξm : NormalMicrobundle X₁ (w - m + s + m) := ξ.stabilize m
      let θ : NormalMicrobundle X₂ (w - m + s + m) := θ₀
      let PO : Set W → Set Y₁ := fun S => (S ×ˢ univ) ×ˢ univ
      have hPO : ∀ S, IsOpen S → IsOpen (PO S) := fun S hS =>
        (hS.prod isOpen_univ).prod isOpen_univ
      let Q₁ : Set Y₁ := M₁ ∩ PO (Oi ∩ O c)
      have e₁ : X₂ ∩ PO Oi = Q₁ := by
        ext z
        exact ⟨fun h => ⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, ⟨⟨h.2.1.1, h.1.1.1.2⟩,
          mem_univ _⟩, mem_univ _⟩,
          fun h => ⟨⟨⟨⟨h.1.1.1, h.2.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, ⟨h.2.1.1.1, mem_univ _⟩,
            mem_univ _⟩⟩
      have e₂ : X₁ ∩ PO (O c) = Q₁ := by
        ext z
        exact ⟨fun h => ⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2⟩, ⟨⟨h.1.1.1.2, h.2.1.1⟩,
          mem_univ _⟩, mem_univ _⟩,
          fun h => ⟨⟨⟨⟨h.1.1.1, h.2.1.1.1⟩, h.1.1.2⟩, h.1.2⟩, ⟨h.2.1.1.2, mem_univ _⟩,
            mem_univ _⟩⟩
      let η := (θ.restrictBase (PO Oi) (hPO _ hOi)).rebase e₁
      let η' := (ξm.restrictBase (PO (O c)) (hPO _ (hO c))).rebase e₂
      let j : Q₁ → (M ∩ O c : Set W) := fun q =>
        ⟨q.1.1.1, q.2.1.1.1, q.2.2.1.1.2⟩
      have hq0 : ∀ q : Q₁, q.1.1.2 = 0 := fun q => q.2.1.1.2
      have hq1 : ∀ q : Q₁, q.1.2 = 0 := fun q => q.2.1.2
      have hj : IsOpenEmbedding j := by
        have hjc : Continuous j := (continuous_fst.comp (continuous_fst.comp
          continuous_subtype_val)).subtype_mk _
        have hinj : Injective j := fun p q h => by
          refine Subtype.ext (Prod.ext (Prod.ext (Subtype.ext_iff.mp h :) ?_) ?_)
          · rw [hq0 p, hq0 q]
          · rw [hq1 p, hq1 q]
        refine IsOpenEmbedding.of_continuous_injective_isOpenMap hjc hinj fun V hV => ?_
        obtain ⟨V', hV', e⟩ := isOpen_induced_iff.mp hV
        have himg : j '' V = Subtype.val ⁻¹' (Oi ∩ (fun y => (((y, 0), 0) : Y₁)) ⁻¹' V') := by
          ext y
          constructor
          · rintro ⟨q, hq, rfl⟩
            refine ⟨q.2.2.1.1.1, ?_⟩
            have eq : (((q.1.1.1, 0), 0) : Y₁) = q.1 :=
              Prod.ext (Prod.ext rfl (hq0 q).symm) (hq1 q).symm
            change (((q.1.1.1, 0), 0) : Y₁) ∈ V'
            rw [eq]; rw [← e] at hq; exact hq
          · rintro ⟨h1, h2⟩
            have hq : (((y.1, 0), 0) : Y₁) ∈ Q₁ :=
              ⟨⟨⟨y.2.1, rfl⟩, rfl⟩, ⟨⟨h1, y.2.2⟩, mem_univ _⟩, mem_univ _⟩
            exact ⟨⟨_, hq⟩, e ▸ h2, rfl⟩
        rw [himg]
        exact (hOi.inter (hV'.preimage ((Continuous.prodMk_left 0).comp
          (Continuous.prodMk_left 0)))).preimage continuous_subtype_val
      let ε₁ : Q₁ → J × (Fin m → ℝ) := εc ∘ j
      have hε₁ : IsOpenEmbedding ε₁ := hεc.comp hj
      have hηη : η.AgreeNear η' ∅ := by
        rw [NormalMicrobundle.agreeNear_iff]
        exact ⟨∅, isOpen_empty, subset_rfl, empty_subset _, empty_subset _, fun _ h => h.elim⟩
      let D₁ : Set Y₁ := ((A i ∩ Dc c) ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ ({0} : Set (Fin m → ℝ))
      have hD₁ : IsClosed D₁ :=
        (((hAc i).inter (hDc c)).prod isClosed_singleton).prod isClosed_singleton
      have hD₁Q : D₁ ⊆ Q₁ := by
        rintro ⟨⟨y, u⟩, v⟩ ⟨⟨hy, hu⟩, hv⟩
        exact ⟨⟨⟨hDM c hy.2, hu⟩, hv⟩, ⟨⟨hAOi hy.1, (hDO c hy.2).2⟩, mem_univ _⟩, mem_univ _⟩
      obtain ⟨Φ, GΦ, hGΦ, hDG, hGΦd, hGΦT, hGΦv⟩ := exists_isotopy_on_colour hM₁
        (hPO _ (hOi.inter (hO c))) rfl ε₁ hε₁ η η' (C := ∅)
        (by rw [preimage_empty]; exact isClosed_empty) (empty_subset _) hηη hD₁ hD₁Q
      let Y₂ := Y₁ × (Fin (m + 1) → ℝ)
      have hX₂M : X₂ ×ˢ ({0} : Set (Fin (m + 1) → ℝ)) ⊆ M₁ ×ˢ {0} :=
        prod_mono (prod_mono (prod_mono inter_subset_left subset_rfl) subset_rfl) subset_rfl
      let θs := θ.stabilize (m + 1)
      let θ' := θs.push (Φ.copy hX₂M subset_rfl)
      let ξs := ξm.stabilize (m + 1)
      let G' : Set Y₂ := Φ.map 1 '' GΦ
      have hG' : IsOpen G' := Φ.chartOne.isOpen_image_of_subset_source hGΦ hGΦd
      have hG'ag : ∀ z ∈ G', z ∈ θ'.total → z ∈ ξs.total ∧ θ'.proj z = ξs.proj z := by
        rintro _ ⟨y, hy, rfl⟩ hz
        obtain ⟨h₁, h₂⟩ := hGΦv y hy
        have hη : y.1 ∈ η.total := (hGΦT hy).1
        have hη' : (Φ.map 1 y).1 ∈ η'.total := h₁.1
        have hηt : y.1 ∈ θ.total ∧ η.proj y.1 = θ.proj y.1 := by
          have h : y.1 ∈ (θ.restrictBase (PO Oi) (hPO _ hOi)).total := by
            rwa [NormalMicrobundle.rebase_total] at hη
          refine ⟨h.1, ?_⟩
          change ((θ.restrictBase (PO Oi) (hPO _ hOi)).rebase e₁).proj y.1 = _
          rw [NormalMicrobundle.rebase_proj, θ.restrictBase_proj _ _ h]
        have hηt' : (Φ.map 1 y).1 ∈ ξm.total ∧
            η'.proj (Φ.map 1 y).1 = ξm.proj (Φ.map 1 y).1 := by
          have h : (Φ.map 1 y).1 ∈ (ξm.restrictBase (PO (O c)) (hPO _ (hO c))).total := by
            rwa [NormalMicrobundle.rebase_total] at hη'
          refine ⟨h.1, ?_⟩
          change ((ξm.restrictBase (PO (O c)) (hPO _ (hO c))).rebase e₂).proj _ = _
          rw [NormalMicrobundle.rebase_proj, ξm.restrictBase_proj _ _ h]
        have hys : y ∈ θs.total := ⟨hηt.1, mem_univ _⟩
        obtain ⟨p₁, p₂⟩ := θs.push_carries (Φ.copy hX₂M subset_rfl) (hGΦd hy) hys
        have hξs : Φ.map 1 y ∈ ξs.total := ⟨hηt'.1, mem_univ _⟩
        refine ⟨hξs, ?_⟩
        change θ'.proj ((Φ.copy hX₂M subset_rfl).map 1 y) = _
        rw [p₂, θ.stabilize_proj (m + 1) hys, ξm.stabilize_proj (m + 1) hξs]
        refine Prod.ext ?_ rfl
        change θ.proj y.1 = ξm.proj (Φ.map 1 y).1
        rw [← hηt.2, ← hηt'.2]
        exact (congrArg Prod.fst h₂).symm
      let lift : W → Y₂ := fun y => (((y, 0), 0), 0)
      have hlift : Continuous lift := (Continuous.prodMk_left 0).comp
        ((Continuous.prodMk_left 0).comp (Continuous.prodMk_left 0))
      have hliftc : IsClosedEmbedding lift := by
        have h0 : ∀ (Z : Type u) [TopologicalSpace Z] (k : ℕ),
            IsClosedEmbedding (fun z : Z => (z, (0 : Fin k → ℝ))) := fun Z _ k =>
          ⟨isEmbedding_prodMkLeft 0, by
            have e : range (fun z : Z => (z, (0 : Fin k → ℝ))) = Prod.snd ⁻¹' {0} := by
              ext ⟨a, b⟩
              exact ⟨fun ⟨x, h⟩ => (Prod.mk.inj h).2.symm, fun h => ⟨a, Prod.ext rfl h.symm⟩⟩
            rw [e]; exact isClosed_singleton.preimage continuous_snd⟩
        exact (h0 _ _).comp ((h0 _ _).comp (h0 _ _))
      have hA2 : IsClosed (lift '' A i) := hliftc.isClosedMap _ (hAc i)
      have hB2 : IsClosed (lift '' Dc c) := hliftc.isClosedMap _ (hDc c)
      have hABG : lift '' A i ∩ lift '' Dc c ⊆ G' := by
        rintro _ ⟨⟨y, hy, rfl⟩, ⟨y', hy', e⟩⟩
        have ey : y' = y := hliftc.injective e
        have hyM : y ∈ M := hAM i hy
        refine ⟨lift y, ?_, Φ.fixes 1 _ ⟨⟨⟨hyM, rfl⟩, rfl⟩, rfl⟩⟩
        exact hDG ⟨⟨⟨⟨hy, ey ▸ hy'⟩, rfl⟩, rfl⟩, rfl⟩
      let := TopologicalSpace.metrizableSpaceMetric Y₂
      obtain ⟨V₁, V₂, hV₁, hV₂, hAV, hBV, hVd⟩ := normal_separation
        (hA2.sdiff hG') (hB2.sdiff hG') (disjoint_left.mpr fun z hz hz' =>
          hz.2 (hABG ⟨hz.1, hz'.1⟩))
      let U₁ := V₁ ∪ G'
      let U₂ := V₂ ∪ G'
      have hU₁ : IsOpen U₁ := hV₁.union hG'
      have hU₂ : IsOpen U₂ := hV₂.union hG'
      have hUU : ∀ z ∈ U₁, z ∈ U₂ → z ∈ G' := by
        rintro z (h | h) (h' | h')
        · exact absurd h' (disjoint_left.mp hVd h)
        exacts [h', h, h]
      have hAU : lift '' A i ⊆ U₁ := fun z hz => by
        by_cases h : z ∈ G'
        exacts [Or.inr h, Or.inl (hAV ⟨hz, h⟩)]
      have hBU : lift '' Dc c ⊆ U₂ := fun z hz => by
        by_cases h : z ∈ G'
        exacts [Or.inr h, Or.inl (hBV ⟨hz, h⟩)]
      let Onew : Set W := (Oi ∩ lift ⁻¹' U₁) ∪ (O c ∩ lift ⁻¹' U₂)
      have hOnew : IsOpen Onew := (hOi.inter (hU₁.preimage hlift)).union
        ((hO c).inter (hU₂.preimage hlift))
      let X₁' : Set Y₂ := X₁ ×ˢ ({0} : Set (Fin (m + 1) → ℝ))
      let X₂' : Set Y₂ := X₂ ×ˢ ({0} : Set (Fin (m + 1) → ℝ))
      let X : Set Y₂ := (((M ∩ Onew) ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ
        ({0} : Set (Fin m → ℝ))) ×ˢ ({0} : Set (Fin (m + 1) → ℝ))
      have hXl : ∀ z : Y₂, z = lift z.1.1.1 → (z ∈ X₁' ↔ z.1.1.1 ∈ M ∩ Oi) ∧
          (z ∈ X₂' ↔ z.1.1.1 ∈ M ∩ O c) ∧ (z ∈ X ↔ z.1.1.1 ∈ M ∩ Onew) := by
        intro z hz
        have h1 : z.1.1.2 = 0 := by rw [hz]
        have h2 : z.1.2 = 0 := by rw [hz]
        have h3 : z.2 = 0 := by rw [hz]
        exact ⟨⟨fun h => h.1.1.1, fun h => ⟨⟨⟨h, h1⟩, h2⟩, h3⟩⟩,
          ⟨fun h => h.1.1.1, fun h => ⟨⟨⟨h, h1⟩, h2⟩, h3⟩⟩,
          ⟨fun h => h.1.1.1, fun h => ⟨⟨⟨h, h1⟩, h2⟩, h3⟩⟩⟩
      have hzl : ∀ (S : Set W) (z : Y₂), z ∈ ((((M ∩ S) ×ˢ ({0} : Set (Fin s → ℝ))) ×ˢ
          ({0} : Set (Fin m → ℝ))) ×ˢ ({0} : Set (Fin (m + 1) → ℝ))) → z = lift z.1.1.1 := by
        rintro S ⟨⟨⟨y, u⟩, v⟩, t⟩ ⟨⟨⟨-, hu⟩, hv⟩, ht⟩
        rw [mem_singleton_iff] at hu hv ht
        subst hu hv ht
        rfl
      let T₁ : Set Y₂ := (ξs.total ∩ ξs.proj ⁻¹' U₁) ∩ U₁
      let T₂ : Set Y₂ := (θ'.total ∩ θ'.proj ⁻¹' U₂) ∩ U₂
      have hT₁ : IsOpen T₁ :=
        (ξs.continuousOn_proj.isOpen_inter_preimage ξs.isOpen_total hU₁).inter hU₁
      have hT₂ : IsOpen T₂ :=
        (θ'.continuousOn_proj.isOpen_inter_preimage θ'.isOpen_total hU₂).inter hU₂
      let π : Y₂ → Y₂ := fun z => if z ∈ T₁ then ξs.proj z else θ'.proj z
      have hπ₁ : ∀ z ∈ T₁, π z = ξs.proj z := fun z hz => ite_eq_left hz
      have hπ₂ : ∀ z ∈ T₂, π z = θ'.proj z := by
        intro z hz
        by_cases h : z ∈ T₁
        · rw [hπ₁ z h]
          exact (hG'ag z (hUU z h.2 hz.2) hz.1.1).2.symm
        · exact ite_eq_right h
      have hπc : ContinuousOn π (T₁ ∪ T₂) :=
        ContinuousOn.union_of_isOpen
          ((ξs.continuousOn_proj.mono fun z hz => hz.1.1).congr hπ₁)
          ((θ'.continuousOn_proj.mono fun z hz => hz.1.1).congr hπ₂) hT₁ hT₂
      have hX₁X : ∀ z ∈ X₁', z ∈ U₁ → z ∈ X := by
        intro z hz hu
        have e := hzl Oi z hz
        refine (hXl z e).2.2.mpr ⟨((hXl z e).1.mp hz).1, Or.inl ⟨((hXl z e).1.mp hz).2, ?_⟩⟩
        change lift z.1.1.1 ∈ U₁
        rwa [← e]
      have hX₂X : ∀ z ∈ X₂', z ∈ U₂ → z ∈ X := by
        intro z hz hu
        have e := hzl (O c) z hz
        refine (hXl z e).2.2.mpr ⟨((hXl z e).2.1.mp hz).1,
          Or.inr ⟨((hXl z e).2.1.mp hz).2, ?_⟩⟩
        change lift z.1.1.1 ∈ U₂
        rwa [← e]
      have hXsplit : ∀ z ∈ X, (z ∈ X₁' ∧ z ∈ U₁) ∨ (z ∈ X₂' ∧ z ∈ U₂) := by
        intro z hz
        have e := hzl Onew z hz
        rcases ((hXl z e).2.2.mp hz).2 with h | h
        · refine Or.inl ⟨(hXl z e).1.mpr ⟨((hXl z e).2.2.mp hz).1, h.1⟩, ?_⟩
          rw [e]; exact h.2
        · refine Or.inr ⟨(hXl z e).2.1.mpr ⟨((hXl z e).2.2.mp hz).1, h.1⟩, ?_⟩
          rw [e]; exact h.2
      have hm : ∀ z ∈ T₁ ∪ T₂, π z ∈ X := by
        rintro z (hz | hz)
        · rw [hπ₁ z hz]
          exact hX₁X _ (ξs.proj_mem hz.1.1) hz.1.2
        · rw [hπ₂ z hz]
          exact hX₂X _ (θ'.proj_mem hz.1.1) hz.1.2
      have hT₁X : ∀ x ∈ X₁', x ∈ U₁ → x ∈ T₁ := fun x hx hu =>
        ⟨⟨ξs.subset_total hx, by rw [mem_preimage, ξs.proj_self hx]; exact hu⟩, hu⟩
      have hT₂X : ∀ x ∈ X₂', x ∈ U₂ → x ∈ T₂ := fun x hx hu =>
        ⟨⟨θ'.subset_total hx, by rw [mem_preimage, θ'.proj_self hx]; exact hu⟩, hu⟩
      have hXT : X ⊆ T₁ ∪ T₂ := fun x hx => (hXsplit x hx).imp
        (fun h => hT₁X x h.1 h.2) fun h => hT₂X x h.1 h.2
      have hid : ∀ x ∈ X, π x = x := by
        intro x hx
        rcases hXsplit x hx with h | h
        · rw [hπ₁ x (hT₁X x h.1 h.2), ξs.proj_self h.1]
        · rw [hπ₂ x (hT₂X x h.1 h.2), θ'.proj_self h.1]
      have eX₁ : X ∩ U₁ = X₁' ∩ U₁ := by
        ext z
        refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨hX₁X z h.1 h.2, h.2⟩⟩
        rcases hXsplit z h.1 with h1 | h2
        · exact h1.1
        have hzG : z ∈ G' := hUU z h.2 h2.2
        obtain ⟨hξ, hp⟩ := hG'ag z hzG (θ'.subset_total h2.1)
        rw [θ'.proj_self h2.1] at hp
        have := ξs.proj_mem hξ
        rwa [← hp] at this
      let O₂ : Set Y₂ := U₂ ∩ PO (O c) ×ˢ univ
      have hO₂ : IsOpen O₂ := hU₂.inter ((hPO _ (hO c)).prod isOpen_univ)
      have eX₂ : X₂' ∩ O₂ = X ∩ O₂ := by
        ext z
        refine ⟨fun h => ⟨hX₂X z h.1 h.2.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
        have e := hzl Onew z h.1
        exact (hXl z e).2.1.mpr ⟨((hXl z e).2.2.mp h.1).1, h.2.2.1.1.1⟩
      have hch : NormalMicrobundle.HasCharts X (w - m + s + m + (m + 1)) (T₁ ∪ T₂) π := by
        intro x hx
        rcases hXsplit x hx with h | h
        · let ν := ξs.restrictBase U₁ hU₁
          have hxν : x ∈ X₁' ∩ U₁ := ⟨h.1, h.2⟩
          obtain ⟨d, hxd, hdT, hdp, hds⟩ := NormalMicrobundle.exists_chart_over (X' := X)
            (fun x hx => ν.exists_chart hx) hU₁ eX₁.symm hxν
          refine ⟨d.restrOpen U₁ hU₁, ⟨hxd, h.2⟩, fun z hz => ?_, fun z hz => ?_,
            fun y hy => hds y hy.1⟩
          · exact Or.inl ⟨hdT hz.1, hz.2⟩
          · have hzT : z ∈ T₁ := ⟨hdT hz.1, hz.2⟩
            rw [hπ₁ z hzT]
            exact (hdp z hz.1).trans (ξs.restrictBase_proj U₁ hU₁ (hdT hz.1))
        · let ν := θ'.restrictBase O₂ hO₂
          have hxO : x ∈ O₂ := by
            have e := hzl (O c) x h.1
            exact ⟨h.2, ⟨⟨((hXl x e).2.1.mp h.1).2, mem_univ _⟩, mem_univ _⟩, mem_univ _⟩
          obtain ⟨d, hxd, hdT, hdp, hds⟩ := NormalMicrobundle.exists_chart_over (X' := X)
            (fun x hx => ν.exists_chart hx) hO₂ eX₂ (x := x) ⟨h.1, hxO⟩
          have hT : ∀ z ∈ d.source, z ∈ U₂ → z ∈ T₂ := fun z hz hu =>
            ⟨⟨(hdT hz).1, (hdT hz).2.1⟩, hu⟩
          refine ⟨d.restrOpen U₂ hU₂, ⟨hxd, h.2⟩, fun z hz => ?_, fun z hz => ?_,
            fun y hy => hds y hy.1⟩
          · exact Or.inr (hT z hz.1 hz.2)
          · rw [hπ₂ z (hT z hz.1 hz.2)]
            exact (hdp z hz.1).trans (θ'.restrictBase_proj O₂ hO₂ (hdT hz.1))
      let ξ₂ := NormalMicrobundle.ofProj (T₁ ∪ T₂) (hT₁.union hT₂) π hπc hm hXT hid hch
      let h₃ := stableHomeomorph₂ W s m (m + 1)
      have eX : h₃ '' X = (M ∩ Onew) ×ˢ {0} := stableHomeomorph₂_image_zero s m (m + 1) _
      have edim : w - m + s + m + (m + 1) = w - m + (s + m + (m + 1)) := by omega
      let ξ₃ := ((ξ₂.transport h₃).rebase eX).reindex edim
      have hξ₃t : ξ₃.total = h₃ '' (T₁ ∪ T₂) := by
        simp only [ξ₃, NormalMicrobundle.reindex_total, NormalMicrobundle.rebase_total,
          NormalMicrobundle.transport_total]
        rfl
      have hξ₃p : ∀ z ∈ T₁ ∪ T₂, ξ₃.proj (h₃ z) = h₃ (π z) := by
        intro z hz
        have hz' : h₃ z ∈ (ξ₂.transport h₃).total := mem_image_of_mem _ hz
        simp only [ξ₃, NormalMicrobundle.reindex_proj, NormalMicrobundle.rebase_proj]
        rw [ξ₂.transport_proj h₃ hz', h₃.symm_apply_apply]
        exact congrArg h₃ (NormalMicrobundle.ofProj_proj hz)
      have hAsucc : ∀ y ∈ A (i + 1), y ∈ A i ∨ y ∈ Dc c := by
        rintro y (h | h)
        · exact Or.inl (Or.inl h)
        obtain ⟨c', h'⟩ := mem_iUnion.mp h
        obtain ⟨h4, h5⟩ := mem_iUnion.mp h'
        rcases Nat.lt_succ_iff_lt_or_eq.mp h4 with h6 | h6
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨c', h6, h5⟩))
        · have : c' = c := Fin.ext h6
          exact Or.inr (this ▸ h5)
      refine ⟨s + m + (m + 1), Onew, hOnew, ξ₃, fun y hy => ?_, ?_⟩
      · rcases hAsucc y hy with h | h
        · exact Or.inl ⟨hAOi h, hAU (mem_image_of_mem _ h)⟩
        · exact Or.inr ⟨(hDO c h).2, hBU (mem_image_of_mem _ h)⟩
      · let GB : Set Y₂ := T₁ ∩ (fun z : Y₂ => z.1.1) ⁻¹' Gγ
        have hGB : IsOpen GB := hT₁.inter (hGγ.preimage (continuous_fst.comp continuous_fst))
        refine ⟨h₃ '' GB, h₃.isOpenMap _ hGB, ?_, ?_, ?_, ?_⟩
        · rintro ⟨y, u⟩ ⟨hy, hu⟩
          rw [mem_singleton_iff] at hu
          subst hu
          have hyA : y ∈ A i := Or.inl hy
          refine ⟨lift y, ⟨?_, hCG ⟨hy, rfl⟩⟩, stableHomeomorph₂_zero s m (m + 1) y⟩
          exact hT₁X _ ⟨⟨⟨⟨hAM i hyA, hAOi hyA⟩, rfl⟩, rfl⟩, rfl⟩
            (hAU (mem_image_of_mem _ hyA))
        · rw [hξ₃t]
          exact image_mono (inter_subset_left.trans subset_union_left)
        · rw [← stableHomeomorph₂_image_total s m (m + 1) γ.total]
          exact image_mono fun z hz => ⟨⟨hGγt hz.2, mem_univ _⟩, mem_univ _⟩
        · rintro _ ⟨z, hz, rfl⟩
          rw [hξ₃p z (Or.inl hz.1), ← stableHomeomorph₂_proj s m (m + 1) γ.proj]
          change h₃ (π z) = h₃ (stableProj (stableProj (stableProj γ.proj s) m) (m + 1)
            (h₃.symm (h₃ z)))
          rw [h₃.symm_apply_apply, hπ₁ z hz.1]
          refine congrArg h₃ ?_
          have hzs : z ∈ ξs.total := hz.1.1.1
          have hzm : z.1 ∈ ξm.total := hzs.1
          change ξs.proj z = _
          rw [ξm.stabilize_proj (m + 1) hzs]
          refine Prod.ext ?_ rfl
          change ξm.proj z.1 = _
          rw [ξ.stabilize_proj m hzm]
          exact Prod.ext (hGp _ hz.2) rfl
  obtain ⟨s, ON, -, ξ, hAN, hag⟩ := hP N le_rfl
  have eM : M ∩ ON = M := by
    refine inter_eq_left.mpr fun y hy => hAN (Or.inr ?_)
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hMD hy)
    exact mem_iUnion₂.mpr ⟨c, c.2, hc⟩
  have eX : (M ∩ ON) ×ˢ ({0} : Set (Fin s → ℝ)) = M ×ˢ {0} := by rw [eM]
  refine ⟨s, ξ.rebase eX, ?_⟩
  rw [NormalMicrobundle.agreeNear_iff]
  obtain ⟨G, hG, hCG, hGξ, hGγ, hGp⟩ := hag
  refine ⟨G, hG, hCG, ?_, hGγ, fun z hz => ?_⟩
  · rw [NormalMicrobundle.rebase_total]; exact hGξ
  · rw [NormalMicrobundle.rebase_proj, γ.stabilize_proj s (hGγ hz), hGp z hz]
    rfl

end Novikov
