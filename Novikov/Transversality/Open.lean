module

public import Novikov.Transversality.Glue

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter

namespace Novikov.Transversality

variable {m n : ℕ}

def StepOne (m n : ℕ) : Prop :=
  ∀ (M : Opens (Fin m → ℝ)) (f : C(M, Fin n → ℝ)) (C D U V : Set M), IsClosed C → IsClosed D →
    IsOpen V → C ⊆ U → D ⊆ V → ∀ ν₀ : NormalData n (U ∩ f ⁻¹' {0}), IsZeroTransverse m f U ν₀ →
      ∀ δ : M → ℝ, Continuous δ → (∀ x, 0 < δ x) → HasZeroTransversality m f C D V ν₀ δ

def HasOpenTransversality (m : ℕ) {n : ℕ} {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    (f : C(M, Y)) {X : Set Y} (ξ : NormalMicrobundle X n) (C D U V : Set M)
    (ν₀ : NormalMicrobundle (U ∩ f ⁻¹' X) n) (Ω : Set (M × Y)) : Prop :=
  ∃ (g : C(M, Y)) (F : f.Homotopy g), (∀ t x, (x, F (t, x)) ∈ Ω) ∧
    IsTransversalityHomotopy m F ξ C D U V ν₀

theorem step_three (h1 : StepOne m n) (M : Opens (Fin m → ℝ)) {Y : Type} [TopologicalSpace Y]
    {X : Set Y} (hX : IsClosed X) (ξ : NormalMicrobundle X n) (f : C(M, Y)) {C D U V : Set M}
    (hC : IsClosed C) (hD : IsClosed D) (hV : IsOpen V) (hCU : C ⊆ U) (hDV : D ⊆ V)
    (ν₀ : NormalMicrobundle (U ∩ f ⁻¹' X) n) (h₀ : IsMicrobundleTransverse m f ξ U ν₀)
    {B : Set X} (β : B × (Fin n → ℝ) → ξ.total) (hβ : IsOpenEmbedding β)
    (hβ0 : ∀ b : B, (β (b, 0)).1 = b.1.1) (hβp : ∀ b v, ξ.bundle.projection (β (b, v)) = b.1)
    (hfB : ∀ z (h : f z ∈ ξ.total), ξ.bundle.projection ⟨f z, h⟩ ∈ B)
    {Ω : Set (M × Y)} (hΩ : IsOpen Ω) (hfΩ : ∀ x, (x, f x) ∈ Ω) :
    HasOpenTransversality m f ξ C D U V ν₀ Ω := by
  let βY : B × (Fin n → ℝ) → Y := fun p => (β p).1
  have hβY : IsOpenEmbedding βY := ξ.isOpen_total.isOpenEmbedding_subtypeVal.comp hβ
  let T : Set Y := range βY
  have hT : IsOpen T := hβY.isOpen_range
  let M'' : Opens (Fin m → ℝ) := ⟨Subtype.val '' (f ⁻¹' T),
    M.isOpen.isOpenMap_subtype_val _ (hT.preimage f.continuous)⟩
  have hM'' (z : M'') : z.1 ∈ M := by
    obtain ⟨w, -, hw⟩ := z.2
    exact hw ▸ w.2
  let ι : M'' → M := fun z => ⟨z.1, hM'' z⟩
  have hι : IsOpenEmbedding ι := by
    refine IsOpenEmbedding.of_comp _ M.isOpen.isOpenEmbedding_subtypeVal ?_
    exact M''.isOpen.isOpenEmbedding_subtypeVal
  have hιr : range ι = f ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨u, hu, huw⟩ := w.2
      have : ι w = u := Subtype.ext huw.symm
      rw [this]
      exact hu
    · intro hz
      exact ⟨⟨z.1, z, hz, rfl⟩, rfl⟩
  have hfT (w : M'') : f (ι w) ∈ T := by
    have h : ι w ∈ range ι := mem_range_self w
    rwa [hιr] at h
  have hXT : f ⁻¹' X ⊆ f ⁻¹' T := by
    intro z hz
    have hzt : f z ∈ ξ.total := Transversality.NormalData.mem_total ξ hz
    have hsec : ξ.bundle.sectionMap ⟨f z, hz⟩ = ⟨f z, hzt⟩ :=
      Subtype.ext (ξ.section_eq ⟨f z, hz⟩)
    have hp : ξ.bundle.projection ⟨f z, hzt⟩ = ⟨f z, hz⟩ := by
      rw [← hsec, ξ.bundle.projection_section]
    have hb : (⟨f z, hz⟩ : X) ∈ B := hp ▸ hfB z hzt
    exact ⟨(⟨_, hb⟩, 0), hβ0 ⟨_, hb⟩⟩
  have hfX : IsClosed (f ⁻¹' X) := hX.preimage f.continuous
  obtain ⟨A₀, hA₀, hXA, hAT⟩ := normal_exists_closure_subset hfX (hT.preimage f.continuous) hXT
  let e := hβ.toHomeomorph
  have hmem (w : M'') : (⟨f (ι w), by
      obtain ⟨p, hp⟩ := hfT w
      exact hp ▸ (β p).2⟩ : ξ.total) ∈ range β := by
    obtain ⟨p, hp⟩ := hfT w
    exact ⟨p, Subtype.ext hp⟩
  let ff (w : M'') : B × (Fin n → ℝ) := e.symm ⟨_, hmem w⟩
  have hffc : Continuous ff :=
    e.symm.continuous.comp (((f.continuous.comp hι.continuous).subtype_mk _).subtype_mk _)
  have hff (w : M'') : βY (ff w) = f (ι w) :=
    congrArg (fun q : range β => q.1.1) (e.apply_symm_apply ⟨_, hmem w⟩)
  let f₁ : C(M'', B) := ⟨fun w => (ff w).1, continuous_fst.comp hffc⟩
  let f₂ : C(M'', Fin n → ℝ) := ⟨fun w => (ff w).2, continuous_snd.comp hffc⟩
  have hβX (b : B) (v : Fin n → ℝ) : βY (b, v) ∈ X ↔ v = 0 := by
    constructor
    · intro h
      let x : X := ⟨_, h⟩
      have hsec : ξ.bundle.sectionMap x = β (b, v) := Subtype.ext (ξ.section_eq x)
      have h₁ : x = b.1 := by
        rw [← ξ.bundle.projection_section x, hsec, hβp]
      have h₂ : β (b, v) = β (b, 0) := by
        refine Subtype.ext ?_
        rw [hβ0]
        exact congrArg Subtype.val h₁
      exact congrArg Prod.snd (hβ.injective h₂)
    · rintro rfl
      change (β (b, 0)).1 ∈ X
      rw [hβ0]
      exact b.1.2
  have hzero (w : M'') : f₂ w = 0 ↔ f (ι w) ∈ X := by
    rw [← hff w]
    exact (hβX (ff w).1 (ff w).2).symm
  let d₀ := NormalData.ofMicrobundle ν₀
  let C' : Set M'' := ι ⁻¹' (C ∪ A₀ᶜ)
  let D' : Set M'' := ι ⁻¹' D
  let U' : Set M'' := ι ⁻¹' (U ∪ (f ⁻¹' X)ᶜ)
  let V' : Set M'' := ι ⁻¹' V
  have hL' : ι ⁻¹' (U ∩ f ⁻¹' X) = U' ∩ f₂ ⁻¹' {0} := by
    ext w
    constructor
    · rintro ⟨hu, hx⟩
      exact ⟨Or.inl hu, (hzero w).mpr hx⟩
    · rintro ⟨hu, h0⟩
      have hx := (hzero w).mp h0
      exact ⟨hu.resolve_right (not_not.mpr hx), hx⟩
  have hLr : U ∩ f ⁻¹' X ⊆ range ι := fun z hz => hιr ▸ hXT hz.2
  let d₁ := (d₀.shrink (f ⁻¹' T) (hT.preimage f.continuous) fun z hz => hXT hz.2).comap ι hι hLr
  let ν₁ : NormalData n (U' ∩ f₂ ⁻¹' {0}) := d₁.congr hL'
  have hν₁t : ν₁.total = ι ⁻¹' (d₀.total ∩ f ⁻¹' T) := rfl
  have hν₁r (w : M'') (hw : w ∈ ν₁.total) : ι (ν₁.retr w) = d₀.retr (ι w) := by
    have h₁ : d₀.retr (ι w) ∈ range ι :=
      hLr (d₀.mapsTo_retr hw.1)
    exact NormalData.apply_pullRetr h₁
  have hν₀p (z : M) (hz : z ∈ ν₀.total) : f (d₀.retr z) =
      (ξ.bundle.projection ⟨f z, h₀.mapsTo hz⟩).1 := by
    rw [NormalData.ofMicrobundle_retr ν₀ hz]
    exact (h₀.projection_comm ⟨z, hz⟩).symm
  have hf₁₂ (w : M'') (hw : w ∈ ν₁.total) (h : f (ι w) ∈ ξ.total) :
      ξ.bundle.projection ⟨f (ι w), h⟩ = (f₁ w).1 := by
    have h₁ : (⟨f (ι w), h⟩ : ξ.total) = β (ff w) := Subtype.ext (hff w).symm
    rw [h₁]
    exact hβp _ _
  have hf₁c : ∀ w ∈ ν₁.total, f₁ w = f₁ (ν₁.retr w) := by
    intro w hw
    have h₁ := d₀.mapsTo_retr hw.1
    have h₂ : ν₁.retr w ∈ U' ∩ f₂ ⁻¹' {0} := ν₁.mapsTo_retr hw
    have h₃ : f₂ (ν₁.retr w) = 0 := h₂.2
    have h₄ : f (ι (ν₁.retr w)) = (f₁ w).1.1 := by
      rw [hν₁r w hw, hν₀p _ hw.1, hf₁₂ w hw]
    have h₅ : f (ι (ν₁.retr w)) = (f₁ (ν₁.retr w)).1.1 := by
      rw [← hff (ν₁.retr w)]
      change (β ((ff (ν₁.retr w)).1, f₂ (ν₁.retr w))).1 = _
      rw [h₃]
      exact hβ0 _
    exact Subtype.ext (Subtype.ext (h₄.symm.trans h₅))
  have hν₁ : IsZeroTransverse m f₂ U' ν₁ := by
    refine ⟨((h₀.isOpen.union hfX.isOpen_compl).preimage hι.continuous), fun w hw =>
      Or.inl (h₀.total_subset hw.1), ?_, fun x hx => ?_⟩
    · obtain ⟨cs⟩ := h₀.manifold
      have hr : ∀ w : ↥(U' ∩ f₂ ⁻¹' {0}), ι w.1 ∈ U ∩ f ⁻¹' X := fun w => by
        have : w.1 ∈ ι ⁻¹' (U ∩ f ⁻¹' X) := hL'.symm ▸ w.2
        exact this
      let k : ↥(U' ∩ f₂ ⁻¹' {0}) ≃ₜ ↥(U ∩ f ⁻¹' X) :=
        (Homeomorph.setCongr hL'.symm).trans
          ((hι.isEmbedding.homeomorphImage _).trans
            (Homeomorph.setCongr (image_preimage_eq_of_subset hLr)))
      let ch (x : ↥(U' ∩ f₂ ⁻¹' {0})) : OpenPartialHomeomorph ↥(U' ∩ f₂ ⁻¹' {0})
          (ManifoldHalfSpace (m - n)) := k.transOpenPartialHomeomorph (chartAt _ (k x))
      exact ⟨{ atlas := range ch, chartAt := ch
               mem_chart_source := fun x => mem_chart_source (ManifoldHalfSpace (m - n)) (k x)
               chart_mem_atlas := fun x => mem_range_self x }⟩
    · have hxX : f (ι x) ∈ X := (hzero x).mp hx.2
      have hxU : ι x ∈ U := hx.1.resolve_right (not_not.mpr hxX)
      let x₀ : ↥(U ∩ f ⁻¹' X) := ⟨ι x, hxU, hxX⟩
      have h₂ := h₀.fiber_isOpenEmbedding x₀
      let b : X := ⟨f (ι x), hxX⟩
      have hF₁ (z : {z : ν₁.total // ν₁.retr z = x}) :
          ν₀.bundle.projection ⟨ι z.1.1, z.1.2.1⟩ = x₀ := by
        refine Subtype.ext ?_
        rw [← NormalData.ofMicrobundle_retr ν₀ z.1.2.1, ← hν₁r z.1.1 z.1.2, z.2]
      let j : {z : ν₁.total // ν₁.retr z = x} → {z : ν₀.total // ν₀.bundle.projection z = x₀} :=
        fun z => ⟨⟨ι z.1.1, z.1.2.1⟩, hF₁ z⟩
      have hj : IsOpenEmbedding j := by
        have hcomp : IsEmbedding fun z : {z : ν₁.total // ν₁.retr z = x} => ι z.1.1 :=
          hι.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
        refine ⟨IsEmbedding.of_comp
          (g := fun w : {z : ν₀.total // ν₀.bundle.projection z = x₀} => w.1.1)
          (((hι.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
            _).subtype_mk _) (continuous_subtype_val.comp continuous_subtype_val) hcomp, ?_⟩
        have hr : range j = (fun w : {z : ν₀.total // ν₀.bundle.projection z = x₀} => w.1.1) ⁻¹'
            (f ⁻¹' T) := by
          ext w
          constructor
          · rintro ⟨z, rfl⟩
            exact z.1.2.2
          · intro hw
            obtain ⟨u, hu⟩ := (show w.1.1 ∈ range ι from hιr ▸ hw)
            have huν : u ∈ ν₁.total := by
              change ι u ∈ d₀.total ∩ f ⁻¹' T
              rw [hu]
              exact ⟨w.1.2, hw⟩
            have hur : ν₁.retr u = x := by
              refine hι.injective ?_
              rw [hν₁r u huν, hu]
              rw [NormalData.ofMicrobundle_retr ν₀ w.1.2]
              exact congrArg Subtype.val w.2
            refine ⟨⟨⟨u, huν⟩, hur⟩, Subtype.ext (Subtype.ext hu)⟩
        rw [hr]
        exact (hT.preimage f.continuous).preimage (continuous_subtype_val.comp
          continuous_subtype_val)
      have hG := h₂.comp hj
      let Fb := {w : ξ.total // ξ.bundle.projection w = ⟨f x₀.1, x₀.2.2⟩}
      let k : (Fin n → ℝ) → Fb := fun v => ⟨β ((f₁ x), v), by
        rw [hβp]
        refine Subtype.ext ?_
        have h₃ : f (ι x) = (f₁ x).1.1 := by
          rw [← hff x]
          have h₄ : f₂ x = 0 := hx.2
          change (β ((ff x).1, f₂ x)).1 = _
          rw [h₄]
          exact hβ0 _
        exact h₃.symm⟩
      have hk : IsEmbedding k :=
        IsEmbedding.of_comp ((hβ.continuous.comp (continuous_const.prodMk
          continuous_id)).subtype_mk _) continuous_subtype_val
          (hβ.isEmbedding.comp (isEmbedding_prodMkRight (f₁ x)))
      have hGk (z : {z : ν₁.total // ν₁.retr z = x}) :
          (⟨⟨f (ι z.1.1), h₀.mapsTo z.1.2.1⟩, Subtype.ext ((h₀.projection_comm (j z).1).trans
            (congrArg (fun a : ↥(U ∩ f ⁻¹' X) => f a.1) (j z).2))⟩ : Fb) = k (f₂ z.1.1) := by
        refine Subtype.ext (Subtype.ext ?_)
        change f (ι z.1.1) = βY (f₁ x, f₂ z.1.1)
        rw [← hff z.1.1]
        have h₅ : f₁ z.1.1 = f₁ x := by
          rw [hf₁c z.1.1 z.1.2, z.2]
        change βY (f₁ z.1.1, f₂ z.1.1) = _
        rw [h₅]
      have hco : IsOpenEmbedding (k ∘ fun z : {z : ν₁.total // ν₁.retr z = x} => f₂ z.1.1) :=
        (congrArg IsOpenEmbedding (funext hGk)).mp hG
      have hfc : Continuous fun z : {z : ν₁.total // ν₁.retr z = x} => f₂ z.1.1 :=
        f₂.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
      refine ⟨IsEmbedding.of_comp hfc hk.continuous hco.isEmbedding, ?_⟩
      have hr : range (fun z : {z : ν₁.total // ν₁.retr z = x} => f₂ z.1.1) =
          k ⁻¹' range (k ∘ fun z : {z : ν₁.total // ν₁.retr z = x} => f₂ z.1.1) := by
        rw [range_comp, preimage_image_eq _ hk.injective]
      rw [hr]
      exact hco.isOpen_range.preimage hk.continuous
  have hC' : IsClosed C' := (hC.union hA₀.isClosed_compl).preimage hι.continuous
  have hD' : IsClosed D' := hD.preimage hι.continuous
  have hV' : IsOpen V' := hV.preimage hι.continuous
  have hCU' : C' ⊆ U' := preimage_mono (union_subset_union hCU (compl_subset_compl.mpr hXA))
  have hDV' : D' ⊆ V' := preimage_mono hDV
  have : MetrizableSpace M'' := inferInstance
  let Ω₃ : Set (M'' × B × (Fin n → ℝ)) := (fun p => (ι p.1, βY p.2)) ⁻¹' Ω
  have hΩ₃ : IsOpen Ω₃ := hΩ.preimage
    ((hι.continuous.comp continuous_fst).prodMk (hβY.continuous.comp continuous_snd))
  have hfΩ₃ (w : M'') : (w, f₁ w, f₂ w) ∈ Ω₃ := by
    change (ι w, βY (ff w)) ∈ Ω
    rw [hff]
    exact hfΩ _
  obtain ⟨g₁, g₂, F₁, F₂, hΩF, ⟨Wf, hWf, hCWf, hfix⟩, W, hCDW, ν, hν, hg₁c, G, hG, hCG, hGν,
      hGν₁, hGr⟩ := step_two (m := m) f₁ f₂ hC' hD' hV' hDV' ν₁ hf₁c
    (fun δ hδ hδ0 => h1 M'' f₂ C' D' U' V' hC' hD' hV' hCU' hDV' ν₁ hν₁ δ hδ hδ0) hΩ₃ hfΩ₃
  classical
  let inv (z : M) (hz : z ∈ range ι) : M'' := hz.choose
  have hinv (w : M'') (h : ι w ∈ range ι) : inv (ι w) h = w := hι.injective h.choose_spec
  let gg (z : M) : Y := if hz : z ∈ range ι then βY (g₁ (inv z hz), g₂ (inv z hz)) else f z
  let FF (p : unitInterval × M) : Y :=
    if hz : p.2 ∈ range ι then βY (F₁ (p.1, inv p.2 hz), F₂ (p.1, inv p.2 hz)) else f p.2
  have hggι (w : M'') : gg (ι w) = βY (g₁ w, g₂ w) := by
    simp only [gg, dite_eq_left (mem_range_self w), hinv]
  have hFFι (t : unitInterval) (w : M'') : FF (t, ι w) = βY (F₁ (t, w), F₂ (t, w)) := by
    simp only [FF, dite_eq_left (mem_range_self w), hinv]
  have hggout (z : M) (hz : z ∉ range ι) : gg z = f z := dite_eq_right hz
  have hFFout (t : unitInterval) (z : M) (hz : z ∉ range ι) : FF (t, z) = f z := dite_eq_right hz
  let A₁ : Set M := closure A₀
  have hA₁ : A₁ ⊆ range ι := hιr ▸ hAT
  have hFA (t : unitInterval) (z : M) (hz : z ∉ A₁) : FF (t, z) = f z := by
    by_cases h : z ∈ range ι
    · obtain ⟨w, rfl⟩ := h
      have hwC : w ∈ C' := Or.inr fun h => hz (subset_closure h)
      obtain ⟨e₁, e₂⟩ := hfix t w (hCWf (Or.inl hwC))
      rw [hFFι, e₁, e₂]
      exact hff w
    · exact hFFout t z h
  have hFFc : Continuous FF := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ range ι
    · have hj : IsOpenEmbedding (Prod.map (id : unitInterval → unitInterval) ι) :=
        IsOpenEmbedding.id.prodMap hι
      obtain ⟨w, hw⟩ := hp
      have hpw : p = Prod.map id ι (p.1, w) := Prod.ext rfl hw.symm
      rw [hpw, ← hj.continuousAt_iff]
      have h₁ : FF ∘ Prod.map id ι = fun q => βY (F₁ q, F₂ q) := funext fun q => hFFι q.1 q.2
      rw [h₁]
      exact (hβY.continuous.comp (F₁.continuous.prodMk F₂.continuous)).continuousAt
    · have h₁ : p.2 ∉ A₁ := fun h => hp (hA₁ h)
      have h₂ : ∀ᶠ q : unitInterval × M in 𝓝 p, q.2 ∉ A₁ :=
        continuous_snd.continuousAt.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h₁)
      refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [h₂] with q hq
      exact (hFA q.1 q.2 hq).symm
  have hF0 (z : M) : FF (0, z) = f z := by
    by_cases h : z ∈ range ι
    · obtain ⟨w, rfl⟩ := h
      rw [hFFι, F₁.apply_zero, F₂.apply_zero]
      exact hff w
    · exact hFFout _ _ h
  have hF1 (z : M) : FF (1, z) = gg z := by
    by_cases h : z ∈ range ι
    · obtain ⟨w, rfl⟩ := h
      rw [hFFι, hggι, F₁.apply_one, F₂.apply_one]
    · rw [hFFout _ _ h, hggout _ h]
  have hggc : Continuous gg := by
    have : gg = fun z => FF (1, z) := funext fun z => (hF1 z).symm
    rw [this]
    exact hFFc.comp (continuous_const.prodMk continuous_id)
  let g : C(M, Y) := ⟨gg, hggc⟩
  let F : f.Homotopy g :=
    { toFun := FF
      continuous_toFun := hFFc
      map_zero_left := hF0
      map_one_left := hF1 }
  refine ⟨g, F, fun t z => ?_, ?_⟩
  · change (z, FF (t, z)) ∈ Ω
    by_cases h : z ∈ range ι
    · obtain ⟨w, rfl⟩ := h
      rw [hFFι]
      exact hΩF t w
    · rw [hFFout _ _ h]
      exact hfΩ z
  have hgX : IsClosed (gg ⁻¹' X) := hX.preimage hggc
  have hgXι : gg ⁻¹' X ⊆ range ι := by
    intro z hz
    by_contra h
    rw [mem_preimage, hggout z h] at hz
    exact h (hιr ▸ hXT hz)
  have hgzero (w : M'') : gg (ι w) ∈ X ↔ g₂ w = 0 := by
    rw [hggι]
    exact hβX _ _
  let Wres : Set M := ι '' W ∪ (gg ⁻¹' X)ᶜ
  have hWres : IsOpen Wres := (hι.isOpenMap _ hν.isOpen).union hgX.isOpen_compl
  have hbase : ι '' (W ∩ g₂ ⁻¹' {0}) = Wres ∩ g ⁻¹' X := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, h0⟩, rfl⟩
      exact ⟨Or.inl (mem_image_of_mem ι hw), (hgzero w).mpr h0⟩
    · rintro ⟨hz, hzX⟩
      rcases hz with ⟨w, hw, rfl⟩ | hz
      · exact ⟨w, ⟨hw, (hgzero w).mp hzX⟩, rfl⟩
      · exact (hz hzX).elim
  have hCDres : C ∪ D ⊆ Wres := by
    intro z hz
    by_cases h : gg z ∈ X
    · obtain ⟨w, rfl⟩ := hgXι h
      refine Or.inl (mem_image_of_mem ι (hCDW ?_))
      exact hz.imp (fun hz => Or.inl hz) id
    · exact Or.inr h
  have hGres : C ∩ g ⁻¹' X ⊆ ι '' G := by
    rintro z ⟨hz, hzX⟩
    obtain ⟨w, rfl⟩ := hgXι hzX
    exact mem_image_of_mem ι (hCG ⟨Or.inl hz, (hgzero w).mp hzX⟩)
  refine ⟨⟨ι '' Wf ∪ A₁ᶜ, (hι.isOpenMap _ hWf).union isClosed_closure.isOpen_compl, ?_, ?_⟩,
    Wres, hCDres, ?_⟩
  · intro z hz
    by_cases h : z ∈ A₁
    · obtain ⟨w, rfl⟩ := hA₁ h
      refine Or.inl (mem_image_of_mem ι (hCWf ?_))
      exact hz.imp (fun hz => Or.inl hz) id
    · exact Or.inr h
  · intro t z hz
    change FF (t, z) = f z
    rcases hz with ⟨w, hw, rfl⟩ | hz
    · obtain ⟨e₁, e₂⟩ := hfix t w hw
      rw [hFFι, e₁, e₂]
      exact hff w
    · exact hFA t z hz
  rcases isEmpty_or_nonempty M'' with hem | hne
  · have h₁ : Wres ∩ g ⁻¹' X = ∅ := by
      rw [← hbase]
      exact eq_empty_of_forall_notMem fun z ⟨w, _⟩ => hem.false w
    let d : NormalData n (Wres ∩ g ⁻¹' X) :=
      { total := ∅
        isOpen_total := isOpen_empty
        subset_total := h₁ ▸ Subset.rfl
        retr := id
        continuousOn_retr := continuousOn_empty _
        mapsTo_retr := mapsTo_empty _ _
        retr_eq := fun _ _ => rfl
        chart := fun x hx => (notMem_empty x (h₁ ▸ hx)).elim }
    have he : IsEmpty ↥(Wres ∩ g ⁻¹' X) := isEmpty_coe_sort.mpr h₁
    refine ⟨d.toMicrobundle, ⟨hWres, empty_subset _, ?_, mapsTo_empty _ _,
      fun z => (notMem_empty _ z.2).elim, fun x => he.elim x⟩, ∅, isOpen_empty, ?_,
      empty_subset _, empty_subset _, fun z => (notMem_empty _ z.2).elim⟩
    · exact ⟨ChartedSpace.empty _ _⟩
    · intro z hz
      exact (notMem_empty z (h₁ ▸ ⟨hCDres (Or.inl hz.1), hz.2⟩ : z ∈ (∅ : Set M))).elim
  let d : NormalData n (Wres ∩ g ⁻¹' X) := (ν.map ι hι).congr hbase
  have hdt : d.total = ι '' ν.total := rfl
  have hdr (w : M'') : d.retr (ι w) = ι (ν.retr w) := ν.map_retr ι hι w
  have hgt (w : M'') : gg (ι w) ∈ ξ.total := by
    rw [hggι]
    exact (β _).2
  have hgp (w : M'') : ξ.bundle.projection ⟨gg (ι w), hgt w⟩ = (g₁ w).1 := by
    have h₁ : (⟨gg (ι w), hgt w⟩ : ξ.total) = β (g₁ w, g₂ w) := Subtype.ext (hggι w)
    rw [h₁, hβp]
  have hmaps : MapsTo g d.toMicrobundle.total ξ.total := by
    rintro _ ⟨w, -, rfl⟩
    exact hgt w
  have hcomm : ∀ z : d.toMicrobundle.total,
      (ξ.bundle.projection ⟨g z, hmaps z.2⟩ : Y) = g (d.toMicrobundle.bundle.projection z).val := by
    rintro ⟨_, w, hw, rfl⟩
    have h₁ := ν.mapsTo_retr hw
    have h₂ : g₂ (ν.retr w) = 0 := h₁.2
    change (ξ.bundle.projection ⟨gg (ι w), _⟩ : Y) = gg (d.retr (ι w))
    rw [hgp, hdr, hggι, h₂, ← hg₁c w hw]
    exact (hβ0 _).symm
  have hman : Nonempty (ChartedSpace (ManifoldHalfSpace (m - n)) ↥(Wres ∩ g ⁻¹' X)) := by
    obtain ⟨cs⟩ := hν.manifold
    let k : ↥(Wres ∩ g ⁻¹' X) ≃ₜ ↥(W ∩ g₂ ⁻¹' {0}) :=
      ((hι.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hbase)).symm
    let ch (x : ↥(Wres ∩ g ⁻¹' X)) : OpenPartialHomeomorph ↥(Wres ∩ g ⁻¹' X)
        (ManifoldHalfSpace (m - n)) := k.transOpenPartialHomeomorph (chartAt _ (k x))
    exact ⟨{ atlas := range ch, chartAt := ch
             mem_chart_source := fun x => mem_chart_source (ManifoldHalfSpace (m - n)) (k x)
             chart_mem_atlas := fun x => mem_range_self x }⟩
  refine ⟨d.toMicrobundle, ⟨hWres, ?_, hman, hmaps, hcomm, fun x => ?_⟩, ι '' G,
    hι.isOpenMap _ hG, hGres, image_mono hGν, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact Or.inl (mem_image_of_mem ι (hν.total_subset hw))
  · obtain ⟨u, ⟨huW, hu0⟩, hux⟩ := (show x.1 ∈ ι '' (W ∩ g₂ ⁻¹' {0}) from hbase.symm ▸ x.2)
    have hu : u ∈ W ∩ g₂ ⁻¹' {0} := ⟨huW, hu0⟩
    let E₁ := {z : ν.total // ν.retr z = u}
    let E₂ := {z : d.toMicrobundle.total // d.toMicrobundle.bundle.projection z = x}
    have hmem₂ (z : E₁) : ι z.1.1 ∈ d.total := mem_image_of_mem ι z.1.2
    have hr₂ (z : E₁) : d.retr (ι z.1.1) = x.1 := by
      rw [hdr, z.2, hux]
    let j : E₁ → E₂ := fun z => ⟨⟨ι z.1.1, hmem₂ z⟩, Subtype.ext (hr₂ z)⟩
    have hjc : Continuous j :=
      ((hι.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        _).subtype_mk _
    have hj : IsOpenEmbedding j := by
      have hcomp : IsEmbedding fun z : E₁ => ι z.1.1 :=
        hι.isEmbedding.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      refine ⟨IsEmbedding.of_comp (g := fun w : E₂ => w.1.1) hjc
        (continuous_subtype_val.comp continuous_subtype_val) hcomp, ?_⟩
      have : range j = univ := by
        refine eq_univ_of_forall fun w => ?_
        obtain ⟨v, hv, hvw⟩ := (show w.1.1 ∈ ι '' ν.total from w.1.2)
        have hvr : ν.retr v = u := by
          refine hι.injective ?_
          rw [← hdr, hvw, hux]
          exact congrArg Subtype.val w.2
        exact ⟨⟨⟨v, hv⟩, hvr⟩, Subtype.ext (Subtype.ext hvw)⟩
      rw [this]
      exact isOpen_univ
    let e₁₂ : E₁ ≃ₜ E₂ := (hj.isEmbedding.toHomeomorphOfSurjective fun w => by
      have h₁ : range j = univ := by
        refine eq_univ_of_forall fun w => ?_
        obtain ⟨v, hv, hvw⟩ := (show w.1.1 ∈ ι '' ν.total from w.1.2)
        have hvr : ν.retr v = u := by
          refine hι.injective ?_
          rw [← hdr, hvw, hux]
          exact congrArg Subtype.val w.2
        exact ⟨⟨⟨v, hv⟩, hvr⟩, Subtype.ext (Subtype.ext hvw)⟩
      exact range_eq_univ.mp h₁ w)
    have hxX : gg x.1 = (g₁ u).1.1 := by
      rw [← hux, hggι]
      have h₂ : g₂ u = 0 := hu.2
      rw [h₂]
      exact hβ0 _
    let Fb := {w : ξ.total // ξ.bundle.projection w = ⟨g x.1, x.2.2⟩}
    let k : (Fin n → ℝ) → Fb := fun v => ⟨β (g₁ u, v), by
      rw [hβp]
      exact Subtype.ext hxX.symm⟩
    have hk : IsOpenEmbedding k := by
      refine ⟨IsEmbedding.of_comp ((hβ.continuous.comp (continuous_const.prodMk
        continuous_id)).subtype_mk _) continuous_subtype_val
        (hβ.isEmbedding.comp (isEmbedding_prodMkRight (g₁ u))), ?_⟩
      have hr : range k = (fun w : Fb => w.1) ⁻¹' range β := by
        ext w
        constructor
        · rintro ⟨v, rfl⟩
          exact mem_range_self _
        · rintro ⟨⟨b, v⟩, hbv⟩
          have hb : b = g₁ u := by
            refine Subtype.ext ?_
            have h₃ := w.2
            have h₄ : β (b, v) = w.1 := hbv
            rw [← h₄, hβp] at h₃
            exact h₃.trans (Subtype.ext hxX)
          subst hb
          exact ⟨v, Subtype.ext hbv⟩
      rw [hr]
      exact hβ.isOpen_range.preimage continuous_subtype_val
    have hco := (hk.comp (hν.fiber u hu)).comp e₁₂.symm.isOpenEmbedding
    refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp hco
    obtain ⟨w, rfl⟩ := e₁₂.surjective z
    change k (g₂ (e₁₂.symm (e₁₂ w)).1.1) = _
    rw [e₁₂.symm_apply_apply]
    refine Subtype.ext (Subtype.ext ?_)
    change βY (g₁ u, g₂ w.1.1) = gg (ι w.1.1)
    rw [hggι, hg₁c w.1.1 w.1.2, w.2]
  · rintro _ ⟨w, hw, rfl⟩
    exact (hGν₁ hw).1
  · rintro ⟨_, w, hw, rfl⟩
    change d.retr (ι w) = (ν₀.bundle.projection ⟨ι w, _⟩).val
    rw [hdr, hGr hw, hν₁r w (hGν₁ hw), NormalData.ofMicrobundle_retr ν₀ (hGν₁ hw).1]

end Novikov.Transversality
