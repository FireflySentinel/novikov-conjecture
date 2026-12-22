module

public import Novikov.Transversality.Glue

@[expose] public section

noncomputable section

open Set Function Topology Filter

namespace Novikov

theorem nonempty_chartedSpace_of_charts {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source) :
    Nonempty (ChartedSpace H X) := by
  choose e he using h
  exact ⟨{ atlas := range e, chartAt := e, mem_chart_source := he,
           chart_mem_atlas := fun x => mem_range_self x }⟩

namespace Transversality

variable {m n : ℕ} {M N Y : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]
  {X : Set Y} {ξ : NormalMicrobundle X n}

theorem transverse_retr {g : C(M, Y)} {W : Set M} {d : NormalData n (W ∩ g ⁻¹' X)}
    (h : IsMicrobundleTransverse m g ξ W d.toMicrobundle) {z : M} (hz : z ∈ d.total)
    (hgz : g z ∈ ξ.total) : (ξ.bundle.projection ⟨g z, hgz⟩ : Y) = g (d.retr z) :=
  h.projection_comm ⟨z, hz⟩

theorem transverse_of_fibers {g : C(M, Y)} {W : Set M} (hW : IsOpen W)
    (d : NormalData n (W ∩ g ⁻¹' X)) (htot : d.total ⊆ W) (hmaps : MapsTo g d.total ξ.total)
    (hcomm : ∀ z (hz : z ∈ d.total),
      (ξ.bundle.projection ⟨g z, hmaps hz⟩ : Y) = g (d.retr z))
    (hinj : ∀ z ∈ d.total, ∀ w ∈ d.total, d.retr z = d.retr w →
      ∃ (W' : Set M) (d' : NormalData n (W' ∩ g ⁻¹' X)),
        IsMicrobundleTransverse m g ξ W' d'.toMicrobundle ∧ z ∈ d'.total ∧ w ∈ d'.total ∧
          d'.retr z = d.retr z ∧ d'.retr w = d.retr z)
    (hopen : ∀ z ∈ d.total, ∃ (W' : Set M) (d' : NormalData n (W' ∩ g ⁻¹' X)) (V : Set M),
      IsMicrobundleTransverse m g ξ W' d'.toMicrobundle ∧ IsOpen V ∧ z ∈ V ∧ z ∈ d'.total ∧
        d'.retr z = d.retr z ∧
        ∀ w ∈ V, w ∈ d'.total → d'.retr w = d.retr z → w ∈ d.total ∧ d.retr w = d.retr z) :
    IsMicrobundleTransverse m g ξ W d.toMicrobundle := by
  refine ⟨hW, htot, ?_, hmaps, fun z => hcomm z.1 z.2, fun x => ?_⟩
  · refine nonempty_chartedSpace_of_charts fun x => ?_
    obtain ⟨W', d', -, h', -, -, hxd, hxr, -⟩ := hopen x.1 (d.subset_total x.2)
    have hxW' : x.1 ∈ W' := by
      have h₁ := (d'.mapsTo_retr hxd).1
      rwa [hxr, d.retr_eq x.1 x.2] at h₁
    obtain ⟨cs⟩ := nonempty_chartedSpace_inter h'.manifold hW
    let S : TopologicalSpace.Opens ↥(W ∩ g ⁻¹' X) :=
      ⟨Subtype.val ⁻¹' W', h'.isOpen.preimage continuous_subtype_val⟩
    have : Nonempty S := ⟨⟨x, hxW'⟩⟩
    let k : S ≃ₜ ↥((W' ∩ g ⁻¹' X) ∩ W) :=
      { toFun := fun a => ⟨a.1.1, ⟨a.2, a.1.2.2⟩, a.1.2.1⟩
        invFun := fun b => ⟨⟨b.1, b.2.2, b.2.1.2⟩, b.2.1.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let e := S.openPartialHomeomorphSubtypeCoe this
    refine ⟨e.symm.trans (k.transOpenPartialHomeomorph (chartAt _ (k ⟨x, hxW'⟩))), ?_⟩
    have h₁ : e.symm x = ⟨x, hxW'⟩ := e.left_inv (x := ⟨x, hxW'⟩) (by simp [e])
    refine ⟨by simp [e, hxW', S], ?_⟩
    change k (e.symm x) ∈ (chartAt _ (k ⟨x, hxW'⟩)).source
    rw [h₁]
    exact mem_chart_source _ _
  · have hxX : g x.1 ∈ X := x.2.2
    let F := {z : d.total // d.toMicrobundle.bundle.projection z = x}
    have hr (z : F) : d.retr z.1.1 = x.1 := congrArg Subtype.val z.2
    let Fb := {w : ξ.total // ξ.bundle.projection w = ⟨g x.1, hxX⟩}
    have hfm (z : F) : ξ.bundle.projection ⟨g z.1.1, hmaps z.1.2⟩ = ⟨g x.1, hxX⟩ :=
      Subtype.ext ((hcomm _ z.1.2).trans (congrArg g (hr z)))
    let f : F → Fb := fun z => ⟨⟨g z.1.1, hmaps z.1.2⟩, hfm z⟩
    change IsOpenEmbedding f
    have hfc : Continuous f :=
      (((g.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _)
    have hfinj : Injective f := by
      intro a b hab
      obtain ⟨W', d', h', had, hbd, har, hbr⟩ :=
        hinj _ a.1.2 _ b.1.2 ((hr a).trans (hr b).symm)
      have hxW' : x.1 ∈ W' := by
        have h₁ := (d'.mapsTo_retr had).1
        rwa [har, hr a] at h₁
      let x' : ↥(W' ∩ g ⁻¹' X) := ⟨x.1, hxW', hxX⟩
      have h₁ := (h'.fiber_isOpenEmbedding x').injective
        (a₁ := ⟨⟨a.1.1, had⟩, Subtype.ext (har.trans (hr a))⟩)
        (a₂ := ⟨⟨b.1.1, hbd⟩, Subtype.ext (hbr.trans (hr a))⟩)
        (Subtype.ext (Subtype.ext (congrArg (fun q : Fb => q.1.1) hab)))
      exact Subtype.ext (Subtype.ext (congrArg
        (fun q : {z : d'.total // d'.toMicrobundle.bundle.projection z = x'} => q.1.1) h₁))
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hfc hfinj fun S hS => ?_
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨z, hzS, rfl⟩
    obtain ⟨W', d', V, h', hV, hzV, hzd, hzr, hsub⟩ := hopen z.1.1 z.1.2
    have hzr' : d'.retr z.1.1 = x.1 := hzr.trans (hr z)
    have hxW' : x.1 ∈ W' := by
      have h₁ := (d'.mapsTo_retr hzd).1
      rwa [hzr'] at h₁
    let x' : ↥(W' ∩ g ⁻¹' X) := ⟨x.1, hxW', hxX⟩
    let F' := {w : d'.total // d'.toMicrobundle.bundle.projection w = x'}
    let f' : F' → Fb := fun w =>
      ⟨⟨g w.1.1, h'.mapsTo w.1.2⟩, Subtype.ext ((transverse_retr h' w.1.2 (h'.mapsTo w.1.2)).trans
        (congrArg g (congrArg Subtype.val w.2)))⟩
    have hf' : IsOpenEmbedding f' := h'.fiber_isOpenEmbedding x'
    obtain ⟨S₀, hS₀, hSe⟩ := isOpen_induced_iff.mp hS
    obtain ⟨S₁, hS₁, hS₀e⟩ := isOpen_induced_iff.mp hS₀
    have hzS₁ : z.1.1 ∈ S₁ := by
      have h₁ : z.1 ∈ S₀ := by
        rw [← hSe] at hzS
        exact hzS
      rw [← hS₀e] at h₁
      exact h₁
    let T : Set F' := (fun w : F' => w.1.1) ⁻¹' (S₁ ∩ V)
    have hT : IsOpen T :=
      (hS₁.inter hV).preimage (continuous_subtype_val.comp continuous_subtype_val)
    let z' : F' := ⟨⟨z.1.1, hzd⟩, Subtype.ext hzr'⟩
    refine mem_of_superset ((hf'.isOpenMap T hT).mem_nhds
      ⟨z', ⟨hzS₁, hzV⟩, rfl⟩) ?_
    rintro _ ⟨w, ⟨hwS, hwV⟩, rfl⟩
    have hwr : d'.retr w.1.1 = x.1 := congrArg Subtype.val w.2
    have h₁ := hsub _ hwV w.1.2 (hwr.trans (hr z).symm)
    refine ⟨⟨⟨w.1.1, h₁.1⟩, Subtype.ext (h₁.2.trans (hr z))⟩, ?_, rfl⟩
    rw [← hSe, mem_preimage, ← hS₀e]
    exact hwS

theorem transverse_mono {g : C(M, Y)} {W W' : Set M}
    {d : NormalData n (W ∩ g ⁻¹' X)} (h : IsMicrobundleTransverse m g ξ W d.toMicrobundle)
    (hW' : IsOpen W') (d' : NormalData n (W' ∩ g ⁻¹' X)) (htot : d'.total ⊆ W')
    (hsub : d'.total ⊆ d.total) (hr : d'.retr = d.retr) :
    IsMicrobundleTransverse m g ξ W' d'.toMicrobundle := by
  refine transverse_of_fibers hW' d' htot (fun z hz => h.mapsTo (hsub hz)) (fun z hz => ?_)
    (fun z hz w hw hzw => ⟨W, d, h, hsub hz, hsub hw, by rw [← hr], by
      rw [← hr]
      exact hzw.symm⟩)
    (fun z hz => ⟨W, d, d'.total, h, d'.isOpen_total, hz, hsub hz, by rw [hr],
      fun w hw _ hwr => ⟨hw, by rw [hr]; rw [hr] at hwr; exact hwr⟩⟩)
  rw [hr]
  exact transverse_retr h (hsub hz) (h.mapsTo (hsub hz))

theorem transverse_comap {g : C(M, Y)} {W : Set M} {d : NormalData n (W ∩ g ⁻¹' X)}
    (h : IsMicrobundleTransverse m g ξ W d.toMicrobundle) (j : C(N, M)) (hj : IsOpenEmbedding j) :
    ∃ d' : NormalData n ((j ⁻¹' W) ∩ (g.comp j) ⁻¹' X),
      IsMicrobundleTransverse m (g.comp j) ξ (j ⁻¹' W) d'.toMicrobundle ∧
        (∀ z, z ∈ d'.total ↔ j z ∈ d.total ∧ d.retr (j z) ∈ range j) ∧
        ∀ z ∈ d'.total, j (d'.retr z) = d.retr (j z) := by
  have hL : (W ∩ range j) ∩ g ⁻¹' X = (W ∩ g ⁻¹' X) ∩ range j := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  let d₁ := d.restrict (range j) hj.isOpen_range hL
  have hLr : (W ∩ range j) ∩ g ⁻¹' X ⊆ range j := fun x hx => hx.1.2
  have hpre : j ⁻¹' ((W ∩ range j) ∩ g ⁻¹' X) = (j ⁻¹' W) ∩ (g.comp j) ⁻¹' X := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, mem_range_self z⟩, hz.2⟩⟩
  let d' := (d₁.comap j hj hLr).congr hpre
  have htot (z : N) : z ∈ d'.total ↔ j z ∈ d.total ∧ d.retr (j z) ∈ range j := by
    change j z ∈ d.total ∩ range j ∩ d.retr ⁻¹' range j ↔ _
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, mem_range_self z⟩, hz.2⟩⟩
  have hjr (z : N) (hz : z ∈ d'.total) : j (d'.retr z) = d.retr (j z) :=
    NormalData.apply_pullRetr ((htot z).mp hz).2
  refine ⟨d', ?_, htot, hjr⟩
  have hbase (x : ↥((j ⁻¹' W) ∩ (g.comp j) ⁻¹' X)) : j x.1 ∈ W ∩ g ⁻¹' X := ⟨x.2.1, x.2.2⟩
  refine ⟨h.isOpen.preimage j.continuous,
    fun z hz => h.total_subset ((htot z).mp hz).1, ?_,
    fun z hz => h.mapsTo ((htot z).mp hz).1, fun z => ?_, fun x => ?_⟩
  · refine nonempty_chartedSpace_of_charts fun x => ?_
    obtain ⟨cs⟩ := nonempty_chartedSpace_inter h.manifold hj.isOpen_range
    let k : ↥((j ⁻¹' W) ∩ (g.comp j) ⁻¹' X) ≃ₜ ↥((W ∩ g ⁻¹' X) ∩ range j) :=
      (hj.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr (by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨hz.1, hz.2⟩, mem_range_self z⟩
        · rintro ⟨hy, z, rfl⟩
          exact ⟨z, ⟨hy.1, hy.2⟩, rfl⟩))
    exact ⟨k.transOpenPartialHomeomorph (chartAt _ (k x)), mem_chart_source
      (ManifoldHalfSpace (m - n)) (k x)⟩
  · change (ξ.bundle.projection ⟨g (j z.1), _⟩ : Y) = g (j (d'.retr z.1))
    rw [hjr z.1 z.2]
    exact transverse_retr h ((htot z.1).mp z.2).1 _
  · let x₀ : ↥(W ∩ g ⁻¹' X) := ⟨j x.1, hbase x⟩
    have hr (z : {z : d'.total // d'.toMicrobundle.bundle.projection z = x}) :
        d.retr (j z.1.1) = j x.1 :=
      (hjr z.1.1 z.1.2).symm.trans (congrArg (fun a : ↥((j ⁻¹' W) ∩ (g.comp j) ⁻¹' X) => j a.1)
        z.2)
    let k : {z : d'.total // d'.toMicrobundle.bundle.projection z = x} →
        {z : d.total // d.toMicrobundle.bundle.projection z = x₀} :=
      fun z => ⟨⟨j z.1.1, ((htot _).mp z.1.2).1⟩, Subtype.ext (hr z)⟩
    have hk : IsOpenEmbedding k := by
      have hcomp : IsEmbedding fun z : {z : d'.total // d'.toMicrobundle.bundle.projection z = x} =>
          j z.1.1 := hj.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      refine ⟨IsEmbedding.of_comp
        (g := fun w : {z : d.total // d.toMicrobundle.bundle.projection z = x₀} => w.1.1)
        (((j.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
          _).subtype_mk _) (continuous_subtype_val.comp continuous_subtype_val) hcomp, ?_⟩
      have hrange : range k = (fun w : {z : d.total // d.toMicrobundle.bundle.projection z = x₀} =>
          w.1.1) ⁻¹' range j := by
        ext w
        constructor
        · rintro ⟨z, rfl⟩
          exact mem_range_self _
        · rintro ⟨u, hu⟩
          have hwr : d.retr w.1.1 = j x.1 := congrArg Subtype.val w.2
          have hut : u ∈ d'.total := (htot u).mpr ⟨hu ▸ w.1.2, by
            rw [hu, hwr]
            exact mem_range_self _⟩
          have hur : d'.retr u = x.1 := hj.injective (by rw [hjr u hut, hu, hwr])
          exact ⟨⟨⟨u, hut⟩, Subtype.ext hur⟩, Subtype.ext (Subtype.ext hu)⟩
      rw [hrange]
      exact hj.isOpen_range.preimage (continuous_subtype_val.comp continuous_subtype_val)
    exact (h.fiber_isOpenEmbedding x₀).comp hk

theorem transverse_map {g : C(M, Y)} (j : C(N, M)) (hj : IsOpenEmbedding j) {W : Set N}
    {d : NormalData n (W ∩ (g.comp j) ⁻¹' X)}
    (h : IsMicrobundleTransverse m (g.comp j) ξ W d.toMicrobundle) :
    ∃ d' : NormalData n ((j '' W) ∩ g ⁻¹' X),
      IsMicrobundleTransverse m g ξ (j '' W) d'.toMicrobundle ∧ d'.total = j '' d.total ∧
        ∀ z ∈ d.total, d'.retr (j z) = j (d.retr z) := by
  have hbase : j '' (W ∩ (g.comp j) ⁻¹' X) = (j '' W) ∩ g ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem j hz.1, hz.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      exact ⟨z, ⟨hz, hx⟩, rfl⟩
  have hW : IsOpen (j '' W) := hj.isOpenMap _ h.isOpen
  rcases isEmpty_or_nonempty N with hN | hN
  · have he : (j '' W) ∩ g ⁻¹' X = ∅ := by
      rw [← hbase]
      exact eq_empty_of_forall_notMem fun x ⟨z, _⟩ => hN.false z
    let d' : NormalData n ((j '' W) ∩ g ⁻¹' X) :=
      { total := ∅
        isOpen_total := isOpen_empty
        subset_total := he ▸ Subset.rfl
        retr := id
        continuousOn_retr := continuousOn_empty _
        mapsTo_retr := mapsTo_empty _ _
        retr_eq := fun _ _ => rfl
        chart := fun x hx => (notMem_empty x (he ▸ hx)).elim }
    refine ⟨d', transverse_of_fibers hW d' (empty_subset _) (mapsTo_empty _ _)
      (fun z hz => (notMem_empty z hz).elim) (fun z hz => (notMem_empty z hz).elim)
      (fun z hz => (notMem_empty z hz).elim), ?_, fun z _ => (hN.false z).elim⟩
    exact (image_eq_empty.mpr (eq_empty_of_forall_notMem fun z _ => hN.false z)).symm
  let d' : NormalData n ((j '' W) ∩ g ⁻¹' X) := (d.map j hj).congr hbase
  have hdt : d'.total = j '' d.total := rfl
  have hdr (z : N) : d'.retr (j z) = j (d.retr z) := d.map_retr j hj z
  refine ⟨d', ?_, hdt, fun z _ => hdr z⟩
  have hmaps : MapsTo g d'.total ξ.total := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.mapsTo hz
  refine ⟨hW, image_mono h.total_subset, ?_, hmaps, ?_, fun x => ?_⟩
  · refine nonempty_chartedSpace_of_charts fun x => ?_
    obtain ⟨cs⟩ := h.manifold
    let k : ↥((j '' W) ∩ g ⁻¹' X) ≃ₜ ↥(W ∩ (g.comp j) ⁻¹' X) :=
      ((hj.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hbase)).symm
    exact ⟨k.transOpenPartialHomeomorph (chartAt _ (k x)), mem_chart_source
      (ManifoldHalfSpace (m - n)) (k x)⟩
  · rintro ⟨_, z, hz, rfl⟩
    change (ξ.bundle.projection ⟨g (j z), _⟩ : Y) = g (d'.retr (j z))
    rw [hdr]
    exact transverse_retr h hz _
  · have hx : x.1 ∈ j '' (W ∩ (g.comp j) ⁻¹' X) := hbase.symm ▸ x.2
    obtain ⟨u, hu, hux⟩ := hx
    let x₀ : ↥(W ∩ (g.comp j) ⁻¹' X) := ⟨u, hu⟩
    let E₁ := {z : d.total // d.toMicrobundle.bundle.projection z = x₀}
    let E₂ := {z : d'.total // d'.toMicrobundle.bundle.projection z = x}
    have hr (z : E₁) : d'.retr (j z.1.1) = x.1 := by
      have h₁ : d.retr z.1.1 = u := congrArg Subtype.val z.2
      rw [hdr, h₁, hux]
    let k : E₁ → E₂ := fun z => ⟨⟨j z.1.1, mem_image_of_mem j z.1.2⟩, Subtype.ext (hr z)⟩
    have hkc : Continuous k :=
      ((j.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _
    have hksur : Surjective k := fun w => by
      obtain ⟨v, hv, hvw⟩ := (show w.1.1 ∈ j '' d.total from w.1.2)
      have hvr : d.retr v = u := by
        refine hj.injective ?_
        rw [← hdr, hvw, hux]
        exact congrArg Subtype.val w.2
      exact ⟨⟨⟨v, hv⟩, Subtype.ext hvr⟩, Subtype.ext (Subtype.ext hvw)⟩
    have hke : IsEmbedding k := by
      have hcomp : IsEmbedding fun z : E₁ => j z.1.1 :=
        hj.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      exact IsEmbedding.of_comp (g := fun w : E₂ => w.1.1) hkc
        (continuous_subtype_val.comp continuous_subtype_val) hcomp
    let e := hke.toHomeomorphOfSurjective hksur
    have hco := (h.fiber_isOpenEmbedding x₀).comp e.symm.isOpenEmbedding
    have hxg : g x.1 = g (j u) := by rw [hux]
    let Fa := {w : ξ.total // ξ.bundle.projection w = ⟨(g.comp j) x₀.1, x₀.2.2⟩}
    let Fb := {w : ξ.total // ξ.bundle.projection w = ⟨g x.1, x.2.2⟩}
    have hF : (⟨(g.comp j) x₀.1, x₀.2.2⟩ : X) = ⟨g x.1, x.2.2⟩ := Subtype.ext hxg.symm
    let c : Fa ≃ₜ Fb := Homeomorph.setCongr
      (s := {w : ξ.total | ξ.bundle.projection w = ⟨(g.comp j) x₀.1, x₀.2.2⟩})
      (t := {w : ξ.total | ξ.bundle.projection w = ⟨g x.1, x.2.2⟩}) (by rw [hF])
    refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp (c.isOpenEmbedding.comp hco)
    obtain ⟨w, rfl⟩ := e.surjective z
    refine Subtype.ext (Subtype.ext ?_)
    change g (j (e.symm (e w)).1.1) = g (j w.1.1)
    rw [e.symm_apply_apply]

theorem NormalData.toMicrobundle_ofMicrobundle {L : Set M} (ν : NormalMicrobundle L n) :
    (NormalData.ofMicrobundle ν).toMicrobundle = ν := by
  obtain ⟨total, hopen, ⟨s, p, hps, hlc⟩, hs⟩ := ν
  have h₁ : (NormalData.ofMicrobundle (NormalMicrobundle.mk total hopen
      ⟨s, p, hps, hlc⟩ hs)).toMicrobundle.bundle.sectionMap = s :=
    ContinuousMap.ext fun x => Subtype.ext (hs x).symm
  have h₂ : (NormalData.ofMicrobundle (NormalMicrobundle.mk total hopen
      ⟨s, p, hps, hlc⟩ hs)).toMicrobundle.bundle.projection = p :=
    ContinuousMap.ext fun z => Subtype.ext (dite_eq_left z.2)
  have ext (b b' : TopologicalMicrobundle L total (Fin n → ℝ)) (h : b.sectionMap = b'.sectionMap)
      (h' : b.projection = b'.projection) : b = b' := by
    cases b
    cases b'
    subst h h'
    rfl
  change NormalMicrobundle.mk total hopen _ _ = _
  congr 1
  exact ext _ _ h₁ h₂

theorem transverse_congr {g g' : C(M, Y)} {W : Set M} {d : NormalData n (W ∩ g ⁻¹' X)}
    (h : IsMicrobundleTransverse m g ξ W d.toMicrobundle) (he : EqOn g g' W)
    (d' : NormalData n (W ∩ g' ⁻¹' X)) (ht : d'.total = d.total) (hr : d'.retr = d.retr) :
    IsMicrobundleTransverse m g' ξ W d'.toMicrobundle := by
  have hb : W ∩ g' ⁻¹' X = W ∩ g ⁻¹' X := by
    ext x
    exact ⟨fun hx => ⟨hx.1, show g x ∈ X from (he hx.1).symm ▸ hx.2⟩,
      fun hx => ⟨hx.1, show g' x ∈ X from he hx.1 ▸ hx.2⟩⟩
  have htW (z : M) (hz : z ∈ d'.total) : z ∈ W := h.total_subset (ht.subset hz)
  have hmaps : MapsTo g' d'.total ξ.total := fun z hz => by
    rw [← he (htW z hz)]
    exact h.mapsTo (ht.subset hz)
  have hrW (z : M) (hz : z ∈ d'.total) : d'.retr z ∈ W := (d'.mapsTo_retr hz).1
  have hcomm (z : M) (hz : z ∈ d'.total) :
      (ξ.bundle.projection ⟨g' z, hmaps hz⟩ : Y) = g' (d'.retr z) := by
    have hzd : z ∈ d.total := ht.subset hz
    have h₁ : (⟨g' z, hmaps hz⟩ : ξ.total) = ⟨g z, h.mapsTo hzd⟩ :=
      Subtype.ext (he (htW z hz)).symm
    rw [h₁, transverse_retr h hzd, ← he (hrW z hz), hr]
  refine ⟨h.isOpen, fun z hz => htW z hz, ?_, hmaps, fun z => hcomm z.1 z.2, fun x => ?_⟩
  · obtain ⟨cs⟩ := h.manifold
    let k : ↥(W ∩ g' ⁻¹' X) ≃ₜ ↥(W ∩ g ⁻¹' X) := Homeomorph.setCongr hb
    exact nonempty_chartedSpace_of_charts fun x =>
      ⟨k.transOpenPartialHomeomorph (chartAt _ (k x)), mem_chart_source
        (ManifoldHalfSpace (m - n)) (k x)⟩
  · let x₀ : ↥(W ∩ g ⁻¹' X) := ⟨x.1, hb ▸ x.2⟩
    have H := h.fiber_isOpenEmbedding x₀
    let e₁ : {z : d'.total // d'.toMicrobundle.bundle.projection z = x} ≃ₜ
        {z : d.total // d.toMicrobundle.bundle.projection z = x₀} :=
      { toFun := fun z => ⟨⟨z.1.1, ht.subset z.1.2⟩, Subtype.ext (by
          have h₁ : d'.retr z.1.1 = x.1 := congrArg Subtype.val z.2
          rw [hr] at h₁
          exact h₁)⟩
        invFun := fun z => ⟨⟨z.1.1, ht.symm.subset z.1.2⟩, Subtype.ext (by
          have h₁ : d.retr z.1.1 = x.1 := congrArg Subtype.val z.2
          change d'.retr z.1.1 = x.1
          rw [hr]
          exact h₁)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _).subtype_mk _
        continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          _).subtype_mk _ }
    have hx : g x.1 = g' x.1 := he x.2.1
    have hF : (⟨g x₀.1, x₀.2.2⟩ : X) = ⟨g' x.1, x.2.2⟩ := Subtype.ext hx
    let c : {w : ξ.total // ξ.bundle.projection w = ⟨g x₀.1, x₀.2.2⟩} ≃ₜ
        {w : ξ.total // ξ.bundle.projection w = ⟨g' x.1, x.2.2⟩} := Homeomorph.setCongr
      (s := {w : ξ.total | ξ.bundle.projection w = ⟨g x₀.1, x₀.2.2⟩})
      (t := {w : ξ.total | ξ.bundle.projection w = ⟨g' x.1, x.2.2⟩}) (by rw [hF])
    refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp
      (c.isOpenEmbedding.comp (H.comp e₁.isOpenEmbedding))
    exact Subtype.ext (Subtype.ext (he (htW _ z.1.2)))

theorem transverse_union [TopologicalSpace.MetrizableSpace M] {g : C(M, Y)} (hX : IsClosed X)
    {W₁ W₂ : Set M} {d₁ : NormalData n (W₁ ∩ g ⁻¹' X)} {d₂ : NormalData n (W₂ ∩ g ⁻¹' X)}
    (h₁ : IsMicrobundleTransverse m g ξ W₁ d₁.toMicrobundle)
    (h₂ : IsMicrobundleTransverse m g ξ W₂ d₂.toMicrobundle) {G : Set M} (hG : IsOpen G)
    (hov : (W₁ ∩ g ⁻¹' X) ∩ (W₂ ∩ g ⁻¹' X) ⊆ G)
    (hr : ∀ z ∈ G, z ∈ d₁.total → z ∈ d₂.total → d₁.retr z = d₂.retr z) :
    ∃ d : NormalData n ((W₁ ∪ W₂) ∩ g ⁻¹' X),
      IsMicrobundleTransverse m g ξ (W₁ ∪ W₂) d.toMicrobundle ∧
      (∀ z ∈ d.total, (z ∈ d₁.total ∧ d.retr z = d₁.retr z) ∨
        (z ∈ d₂.total ∧ d.retr z = d₂.retr z)) ∧
      ∃ O : Set M, IsOpen O ∧ W₁ ∩ g ⁻¹' X ⊆ O ∧
        ∀ z ∈ O, z ∈ d.total → z ∈ d₁.total → d.retr z = d₁.retr z := by
  let := TopologicalSpace.metrizableSpaceMetric M
  have hW₁ := h₁.isOpen
  have hW₂ := h₂.isOpen
  have hgX : IsClosed (g ⁻¹' X) := hX.preimage g.continuous
  let L : Set M := (W₁ ∪ W₂) ∩ g ⁻¹' X
  let L₁ : Set M := W₁ ∩ g ⁻¹' X
  let L₂ : Set M := W₂ ∩ g ⁻¹' X
  have hsep : SeparatedNhds (L₁ \ G) (L₂ \ G) := by
    refine separatedNhds_iff_disjoint.mpr (completely_normal ?_ ?_)
    · refine disjoint_left.mpr fun b hb ⟨hb₂, hbG⟩ => hbG (hov ⟨⟨?_, hb₂.2⟩, hb₂⟩)
      have hbX : b ∈ g ⁻¹' X := hb₂.2
      obtain ⟨z, hz₂, hz₁, hzG⟩ := mem_closure_iff.mp hb W₂ hW₂ hb₂.1
      exact (hzG (hov ⟨hz₁, hz₂, hz₁.2⟩)).elim
    · refine disjoint_left.mpr fun a ⟨ha₁, haG⟩ ha => ?_
      obtain ⟨z, hz₁, hz₂, hzG⟩ := mem_closure_iff.mp ha W₁ hW₁ ha₁.1
      exact hzG (hov ⟨⟨hz₁, hz₂.2⟩, hz₂⟩)
  obtain ⟨P, Q, hP, hQ, hLP, hLQ, hPQ⟩ := hsep
  have hsub₁ : L₁ ⊆ G ∪ P := fun x hx => by
    by_cases h : x ∈ G
    · exact Or.inl h
    · exact Or.inr (hLP ⟨hx, h⟩)
  have hsub₂ : L₂ ⊆ G ∪ Q := fun x hx => by
    by_cases h : x ∈ G
    · exact Or.inl h
    · exact Or.inr (hLQ ⟨hx, h⟩)
  let a := d₁.shrink (G ∪ P) (hG.union hP) hsub₁
  let b := d₂.shrink (G ∪ Q) (hG.union hQ) hsub₂
  have hab (z : M) (ha : z ∈ a.total) (hb : z ∈ b.total) : a.retr z = b.retr z := by
    have hzG : z ∈ G := by
      rcases ha.2 with h | h
      · exact h
      rcases hb.2 with h' | h'
      · exact h'
      · exact (disjoint_left.mp hPQ h h').elim
    exact hr z hzG ha.1 hb.1
  have hsep' : SeparatedNhds (L \ W₂) (L \ W₁) := by
    refine separatedNhds_iff_disjoint.mpr (completely_normal ?_ ?_)
    · refine disjoint_left.mpr fun x hx h => ?_
      have h₃ : x ∈ W₂ᶜ := closure_minimal (fun y (hy : y ∈ L \ W₂) => hy.2) hW₂.isClosed_compl hx
      exact h₃ (h.1.1.resolve_left h.2)
    · refine disjoint_left.mpr fun x hx h => ?_
      have h₃ : x ∈ W₁ᶜ := closure_minimal (fun y (hy : y ∈ L \ W₁) => hy.2) hW₁.isClosed_compl h
      exact h₃ (hx.1.1.resolve_right hx.2)
  obtain ⟨O, O', hO, hO', hFO, hFO', hOO⟩ := hsep'
  have hOcl : ∀ x ∈ closure O, x ∈ L → x ∈ W₁ := by
    intro x hx hxL
    by_contra h
    exact disjoint_left.mp (hOO.closure_left hO') hx (hFO' ⟨hxL, h⟩)
  have hE₁ : IsOpen (a.total ∩ a.retr ⁻¹' O ∪ b.total) :=
    (a.continuousOn_retr.isOpen_inter_preimage a.isOpen_total hO).union b.isOpen_total
  have haL : L ∩ W₁ = L₁ := by
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inl h.1, h.2⟩, h.1⟩⟩
  have hbL : L ∩ W₂ = L₂ := by
    ext x
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Or.inr h.1, h.2⟩, h.1⟩⟩
  have hsub₃ : L₁ ⊆ a.total ∩ a.retr ⁻¹' O ∪ b.total := by
    intro x hx
    by_cases h : x ∈ W₂
    · exact Or.inr (b.subset_total ⟨h, hx.2⟩)
    · refine Or.inl ⟨a.subset_total hx, ?_⟩
      rw [mem_preimage, a.retr_eq x hx]
      exact hFO ⟨⟨Or.inl hx.1, hx.2⟩, h⟩
  let a' := a.shrink _ hE₁ hsub₃
  have hE₂ : IsOpen (b.total ∩ b.retr ⁻¹' (closure O)ᶜ ∪ a.total) :=
    (b.continuousOn_retr.isOpen_inter_preimage b.isOpen_total
      isClosed_closure.isOpen_compl).union a.isOpen_total
  have hsub₄ : L₂ ⊆ b.total ∩ b.retr ⁻¹' (closure O)ᶜ ∪ a.total := by
    intro x hx
    by_cases h : x ∈ closure O
    · exact Or.inr (a.subset_total ⟨hOcl x h ⟨Or.inr hx.1, hx.2⟩, hx.2⟩)
    · refine Or.inl ⟨b.subset_total hx, ?_⟩
      rw [mem_preimage, b.retr_eq x hx]
      exact h
  let b' := b.shrink _ hE₂ hsub₄
  let W : Bool → Set M := fun i => bif i then W₁ else W₂
  have hW (i : Bool) : IsOpen (W i) := by
    cases i
    exacts [hW₂, hW₁]
  let di : ∀ i, NormalData n (L ∩ W i) := fun i => match i with
    | true => a'.congr haL.symm
    | false => b'.congr hbL.symm
  have hcov : L ⊆ ⋃ i, W i := fun x hx => by
    rcases hx.1 with h | h
    · exact mem_iUnion.mpr ⟨true, h⟩
    · exact mem_iUnion.mpr ⟨false, h⟩
  have hrc : ∀ i k, EqOn (di i).retr (di k).retr ((di i).total ∩ (di k).total) := by
    rintro (_ | _) (_ | _) z ⟨hz₁, hz₂⟩
    · rfl
    · exact (hab z hz₂.1 hz₁.1).symm
    · exact hab z hz₁.1 hz₂.1
    · rfl
  let d := NormalData.iUnion W hW di hcov hrc
  have hdt : d.total = ⋃ i, (di i).total := rfl
  have hdr (i : Bool) (z : M) (hz : z ∈ (di i).total) : d.retr z = (di i).retr z :=
    NormalData.iUnion_retr W hW di hcov hrc i hz
  have hpiece (z : M) (hz : z ∈ d.total) :
      (z ∈ a'.total ∧ d.retr z = d₁.retr z) ∨ (z ∈ b'.total ∧ d.retr z = d₂.retr z) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hdt ▸ hz)
    cases i
    · exact Or.inr ⟨hi, hdr false z hi⟩
    · exact Or.inl ⟨hi, hdr true z hi⟩
  have haT : a'.total ⊆ d₁.total := fun z hz => hz.1.1
  have hbT : b'.total ⊆ d₂.total := fun z hz => hz.1.1
  have hsubd (i : Bool) : (di i).total ⊆ d.total := fun z hz => hdt ▸ mem_iUnion.mpr ⟨i, hz⟩
  refine ⟨d, ?_, fun z hz => (hpiece z hz).imp (fun h => ⟨haT h.1, h.2⟩) fun h => ⟨hbT h.1, h.2⟩,
    G ∪ P, hG.union hP, hsub₁, fun z hzO hz hz₁ => ?_⟩
  swap
  · rcases hpiece z hz with ⟨-, h⟩ | ⟨h, hzr⟩
    · exact h
    have hzG : z ∈ G := by
      rcases hzO with h' | h'
      · exact h'
      rcases h.1.2 with h'' | h''
      · exact h''
      · exact (disjoint_left.mp hPQ h' h'').elim
    exact hzr.trans (hr z hzG hz₁ (hbT h)).symm
  refine transverse_of_fibers (hW₁.union hW₂) d ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rcases hpiece z hz with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl (h₁.total_subset (haT h))
    · exact Or.inr (h₂.total_subset (hbT h))
  · intro z hz
    rcases hpiece z hz with ⟨h, -⟩ | ⟨h, -⟩
    · exact h₁.mapsTo (haT h)
    · exact h₂.mapsTo (hbT h)
  · intro z hz
    rcases hpiece z hz with ⟨h, hzr⟩ | ⟨h, hzr⟩
    · exact (transverse_retr h₁ (haT h) _).trans (congrArg g hzr.symm)
    · exact (transverse_retr h₂ (hbT h) _).trans (congrArg g hzr.symm)
  · intro z hz w hw hzw
    have hzL := d.mapsTo_retr hz
    by_cases hc : d.retr z ∈ closure O
    · have hx : d.retr z ∈ W₁ := hOcl _ hc hzL
      have key (u : M) (hu : u ∈ d.total) (hur : d.retr u = d.retr z) :
          u ∈ d₁.total ∧ d₁.retr u = d.retr z := by
        rcases hpiece u hu with ⟨h, hzr⟩ | ⟨h, hzr⟩
        · exact ⟨haT h, hzr.symm.trans hur⟩
        · have h₃ : u ∈ a.total := by
            rcases h.2 with h' | h'
            · have h₄ : d₂.retr u ∉ closure O := h'.2
              rw [← hzr, hur] at h₄
              exact (h₄ hc).elim
            · exact h'
          exact ⟨h₃.1, (hab u h₃ h.1).trans (hzr.symm.trans hur)⟩
      have k₁ := key z hz rfl
      have k₂ := key w hw hzw.symm
      exact ⟨W₁, d₁, h₁, k₁.1, k₂.1, k₁.2, k₂.2⟩
    · have key (u : M) (hu : u ∈ d.total) (hur : d.retr u = d.retr z) :
          u ∈ d₂.total ∧ d₂.retr u = d.retr z := by
        rcases hpiece u hu with ⟨h, hzr⟩ | ⟨h, hzr⟩
        · rcases h.2 with h' | h'
          · have h₄ : d₁.retr u ∈ O := h'.2
            rw [← hzr, hur] at h₄
            exact (hc (subset_closure h₄)).elim
          · exact ⟨h'.1, (hab u h.1 h').symm.trans (hzr.symm.trans hur)⟩
        · exact ⟨hbT h, hzr.symm.trans hur⟩
      have k₁ := key z hz rfl
      have k₂ := key w hw hzw.symm
      exact ⟨W₂, d₂, h₂, k₁.1, k₂.1, k₁.2, k₂.2⟩
  · intro z hz
    rcases hpiece z hz with ⟨h, hzr⟩ | ⟨h, hzr⟩
    · exact ⟨W₁, d₁, a'.total, h₁, a'.isOpen_total, h, haT h, hzr.symm,
        fun w hw _ hwr => ⟨hsubd true hw, (hdr true w hw).trans hwr⟩⟩
    · exact ⟨W₂, d₂, b'.total, h₂, b'.isOpen_total, h, hbT h, hzr.symm,
        fun w hw _ hwr => ⟨hsubd false hw, (hdr false w hw).trans hwr⟩⟩

end Novikov.Transversality
