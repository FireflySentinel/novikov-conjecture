module

public import Novikov.Microbundle.Homotopy

@[expose] public section

noncomputable section

open Set Topology Filter

namespace Novikov.TopologicalMicrobundle

universe u v w

variable {n : ℕ} {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]

theorem exists_microIsomorphism_of_retraction
    (ζ : TopologicalMicrobundle (unitInterval × X) E (Fin n → ℝ)) (R : E → E) (D : Set E)
    (hD : IsOpen D) (hR : ContinuousOn R D)
    (hs : ∀ a, ζ.sectionMap a ∈ D ∧ R (ζ.sectionMap a) = ζ.sectionMap (0, a.2))
    (hp : ∀ z ∈ D, ζ.projection (R z) = (0, (ζ.projection z).2))
    (hi : ∀ z ∈ D, ∀ w ∈ D, ζ.projection z = ζ.projection w → R z = R w → z = w) :
    ∃ f : MicroIsomorphism ζ (ζ.comap (zeroSlice X)).cylinder, f.map.source ⊆ D ∧
      ∀ z ∈ f.map.source, (f.map z).1 = (ζ.projection z).1 ∧
        (f.map z).2.1 = ((ζ.projection z).2, R z) := by
  classical
  let p := ζ.projection
  let g : E → unitInterval × {w : X × E // zeroSlice X w.1 = ζ.projection w.2} := fun z =>
    if hz : z ∈ D then ((p z).1, ⟨((p z).2, R z), (hp z hz).symm⟩)
    else ((p z).1, (ζ.comap (zeroSlice X)).sectionMap (p z).2)
  have hg : ∀ z (hz : z ∈ D), g z = ((p z).1, ⟨((p z).2, R z), (hp z hz).symm⟩) :=
    fun z hz => dite_eq_left hz
  have hp1 : Continuous fun z => (p z).1 := continuous_fst.comp p.continuous
  have hp2 : Continuous fun z => (p z).2 := continuous_snd.comp p.continuous
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : D =>
        ((p z.1).1, (⟨((p z.1).2, R z.1), (hp z.1 z.2).symm⟩ :
          {w : X × E // zeroSlice X w.1 = ζ.projection w.2})) :=
      (hp1.comp continuous_subtype_val).prodMk
        (((hp2.comp continuous_subtype_val).prodMk hR.domRestrict).subtype_mk _)
    exact this.congr fun z => (hg z.1 z.2).symm
  have hsec : ∀ (a : unitInterval × X) (t : unitInterval) (w : X × E)
      (hw : zeroSlice X w.1 = ζ.projection w.2), t = a.1 → w = (a.2, ζ.sectionMap (0, a.2)) →
      (t, (⟨w, hw⟩ : {w : X × E // zeroSlice X w.1 = ζ.projection w.2})) =
        (ζ.comap (zeroSlice X)).cylinder.sectionMap a := by
    rintro a _ _ hw rfl rfl
    rfl
  have hgs : ∀ a, g (ζ.sectionMap a) = (ζ.comap (zeroSlice X)).cylinder.sectionMap a := by
    intro a
    have h : p (ζ.sectionMap a) = a := ζ.projection_section a
    rw [hg _ (hs a).1]
    exact hsec a _ _ _ (congrArg Prod.fst h) (Prod.ext (congrArg Prod.snd h) (hs a).2)
  obtain ⟨e, he, heD, heq⟩ := exists_openPartialHomeomorph_of_injOn ζ
    (ζ.comap (zeroSlice X)).cylinder (A := univ) hD (fun a _ => (hs a).1) g hgc
    (fun a _ => hgs a)
    (fun z hz => by rw [hg z hz]; rfl)
    (fun z hz w hw h => by
      rw [hg z hz, hg w hw] at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun q => q.2.1) h
      have h₃ := congrArg Prod.fst h₂
      have h₄ := congrArg Prod.snd h₂
      exact hi z hz w hw (Prod.ext h₁ h₃) h₄)
  refine ⟨⟨e, fun a => he a (mem_univ _), fun a => ?_, fun z hz => ?_⟩, heD, fun z hz => ?_⟩
  · exact (heq (he a (mem_univ _))).trans (hgs a)
  · rw [heq hz, hg z (heD hz)]
    rfl
  · rw [heq hz, hg z (heD hz)]
    exact ⟨rfl, rfl⟩

theorem exists_zeroProjection (ζ : TopologicalMicrobundle (unitInterval × X) E (Fin n → ℝ))
    (A : Set (unitInterval × X))
    (f' : MicroIsomorphism (ζ.restrict A) ((ζ.comap (zeroSlice X)).cylinder.restrict A))
    (hf' : ∀ z ∈ f'.map.source, ∀ (x : X) (h : ζ.projection z.1 = (0, x)),
      (f'.map z).1 = (0, ⟨(x, z.1), h.symm⟩)) :
    ∃ q : E → E, ContinuousOn q (Subtype.val '' f'.map.source) ∧
      (∀ a ∈ A, ζ.sectionMap a ∈ Subtype.val '' f'.map.source ∧
        q (ζ.sectionMap a) = ζ.sectionMap (0, a.2)) ∧
      (∀ z ∈ Subtype.val '' f'.map.source, ζ.projection (q z) = (0, (ζ.projection z).2)) ∧
      (∀ z ∈ Subtype.val '' f'.map.source, (ζ.projection z).1 = 0 → q z = z) ∧
      (∀ z ∈ Subtype.val '' f'.map.source, ∀ w ∈ Subtype.val '' f'.map.source,
        ζ.projection z = ζ.projection w → q z = q w → z = w) ∧
      ∀ z ∈ f'.map.source, (f'.map z).1.1 = (ζ.projection z.1).1 ∧
        (f'.map z).1.2.1 = ((ζ.projection z.1).2, q z.1) := by
  classical
  let q : E → E := fun z => if h : ζ.projection z ∈ A then (f'.map ⟨z, h⟩).1.2.1.2 else z
  have hq : ∀ z : ζ.projection ⁻¹' A, q z.1 = (f'.map z).1.2.1.2 := fun z => dite_eq_left z.2
  have hpr : ∀ z ∈ f'.map.source, ((f'.map z).1.1, (f'.map z).1.2.1.1) = ζ.projection z.1 :=
    fun z hz => congrArg Subtype.val (f'.projection_eq z hz)
  have hval : ∀ z ∈ f'.map.source, (f'.map z).1.1 = (ζ.projection z.1).1 ∧
      (f'.map z).1.2.1 = ((ζ.projection z.1).2, q z.1) := fun z hz =>
    ⟨congrArg Prod.fst (hpr z hz), Prod.ext (congrArg Prod.snd (hpr z hz)) (hq z).symm⟩
  refine ⟨q, ?_, fun a ha => ?_, ?_, ?_, ?_, hval⟩
  · rw [IsInducing.subtypeVal.continuousOn_image_iff]
    have hc : ContinuousOn (fun z => (f'.map z).1.2.1.2) f'.map.source :=
      (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val))).comp_continuousOn f'.map.continuousOn
    exact hc.congr fun z _ => hq z
  · have hm := f'.section_mem ⟨a, ha⟩
    refine ⟨⟨_, hm, rfl⟩, ?_⟩
    refine (hq ((ζ.restrict A).sectionMap ⟨a, ha⟩)).trans ?_
    rw [f'.section_eq]
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    have e := (hval z hz).2
    have h := (f'.map z).1.2.2
    rw [e] at h
    exact h.symm
  · rintro _ ⟨z, hz, rfl⟩ h0
    have h : ζ.projection z.1 = (0, (ζ.projection z.1).2) := Prod.ext h0 rfl
    refine (hq z).trans ?_
    rw [hf' z hz _ h]
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hp h
    refine congrArg Subtype.val (f'.map.injOn hz hw (Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))))
    · rw [(hval z hz).1, (hval w hw).1, hp]
    · rw [(hval z hz).2, (hval w hw).2, hp, h]

end Novikov.TopologicalMicrobundle

namespace Novikov

open TopologicalMicrobundle

universe u v w

theorem microbundle_homotopy_relative {n : ℕ} {X : Type u} {E : Type v} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X] [TopologicalSpace E]
    (ζ : TopologicalMicrobundle (unitInterval × X) E (Fin n → ℝ)) {C U : Set X}
    (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (f' : MicroIsomorphism (ζ.restrict (univ ×ˢ U))
      ((ζ.comap (zeroSlice X)).cylinder.restrict (univ ×ˢ U)))
    (hf' : ∀ z ∈ f'.map.source, ∀ (x : X) (h : ζ.projection z.1 = (0, x)),
      (f'.map z).1 = (0, ⟨(x, z.1), h.symm⟩)) :
    ∃ f : MicroIsomorphism ζ (ζ.comap (zeroSlice X)).cylinder,
      (∀ z ∈ f.map.source, ∀ (x : X) (h : ζ.projection z = (0, x)),
        f.map z = (0, ⟨(x, z), h.symm⟩)) ∧
      ∃ W : Set E, IsOpen W ∧ ζ.sectionMap '' (univ ×ˢ C) ⊆ W ∧ W ⊆ f.map.source ∧
        ∀ z ∈ W, ∃ h : ζ.projection z ∈ univ ×ˢ U,
          (⟨z, h⟩ : ζ.projection ⁻¹' (univ ×ˢ U)) ∈ f'.map.source ∧
            f.map z = (f'.map ⟨z, h⟩).1 := by
  classical
  let := IsWellOrder.linearOrder (WellOrderingRel (α := X))
  obtain ⟨q, hqc, hqs, hqp, hq0, hqi, hqf⟩ := ζ.exists_zeroProjection _ f' hf'
  have hp2 : Continuous fun z => (ζ.projection z).2 := continuous_snd.comp ζ.projection.continuous
  have hAo : IsOpen (ζ.projection ⁻¹' (univ ×ˢ U)) :=
    (isOpen_univ.prod hU).preimage ζ.projection.continuous
  set G : Set E := Subtype.val '' f'.map.source with hGdef
  have hG : IsOpen G := hAo.isOpenMap_subtype_val _ f'.map.open_source
  have hGU : ∀ z ∈ G, ζ.projection z ∈ univ ×ˢ U := by
    rintro _ ⟨z, -, rfl⟩; exact z.2
  obtain ⟨N, hN, hCN, hNU⟩ := normal_exists_closure_subset hC hU hCU
  choose W₀ hW₀ hxW₀ χ hχ using fun x => ζ.exists_tubeChart x
  let V : X → Set X := fun x => W₀ x ∩ if x ∈ U then U else (closure N)ᶜ
  have hV : ∀ x, IsOpen (V x) := fun x => by
    refine (hW₀ x).inter ?_
    split_ifs
    exacts [hU, isClosed_closure.isOpen_compl]
  have hxV : ∀ x, x ∈ V x := fun x => by
    refine ⟨hxW₀ x, ?_⟩
    split_ifs with h
    exacts [h, fun hx => h (hNU hx)]
  have hchart : ∀ x, ∃ g : OpenPartialHomeomorph E ((unitInterval × X) × (Fin n → ℝ)),
      ζ.IsChartOver g (univ ×ˢ V x) ∧
        (x ∈ U → ∀ z ∈ g.source, z ∈ G ∧ q z ∈ (χ x).source ∧
          g z = (ζ.projection z, (χ x (q z)).2)) := by
    intro x
    by_cases hx : x ∈ U
    swap
    · exact ⟨χ x, (hχ x).mono (prod_mono Subset.rfl inter_subset_left), fun h => absurd h hx⟩
    have hVU : V x ⊆ U := fun v hv => by
      have := hv.2
      rwa [ite_eq_left hx] at this
    let D : Set E := (G ∩ q ⁻¹' (χ x).source) ∩ {z | (ζ.projection z).2 ∈ V x}
    have hD : IsOpen D := (hqc.isOpen_inter_preimage hG (χ x).open_source).inter
      ((hV x).preimage hp2)
    have hk : ContinuousOn (fun z => (χ x (q z)).2) D :=
      continuous_snd.comp_continuousOn ((χ x).continuousOn.comp
        (hqc.mono fun z hz => hz.1.1) fun z hz => hz.1.2)
    have hsec : ∀ a ∈ univ ×ˢ V x, ζ.sectionMap a ∈ D ∧ (χ x (q (ζ.sectionMap a))).2 = 0 := by
      rintro ⟨t, v⟩ ⟨-, hv⟩
      have h₁ := hqs (t, v) ⟨mem_univ _, hVU hv⟩
      have h₂ := (hχ x).2 (0, v) ⟨mem_univ _, hv.1⟩
      have hps : (ζ.projection (ζ.sectionMap (t, v))).2 = v :=
        congrArg Prod.snd (ζ.projection_section _)
      refine ⟨⟨⟨h₁.1, by rw [mem_preimage, h₁.2]; exact h₂.1⟩, ?_⟩, by rw [h₁.2, h₂.2]⟩
      change (ζ.projection _).2 ∈ V x
      rw [hps]; exact hv
    have hinj : ∀ z ∈ D, ∀ w ∈ D, ζ.projection z = ζ.projection w →
        (χ x (q z)).2 = (χ x (q w)).2 → z = w := by
      intro z hz w hw hp h
      refine hqi z hz.1.1 w hw.1.1 hp ((χ x).injOn hz.1.2 hw.1.2 (Prod.ext ?_ h))
      rw [(hχ x).1 _ hz.1.2, (hχ x).1 _ hw.1.2, hqp z hz.1.1, hqp w hw.1.1, hp]
    obtain ⟨g, hg, hgD, hgf⟩ := ζ.exists_chartOver hD (fun z => (χ x (q z)).2) hk hsec hinj
    exact ⟨g, hg, fun _ z hz => ⟨(hgD hz).1.1, (hgD hz).1.2, hgf z hz⟩⟩
  choose g hg hgU using hchart
  obtain ⟨lam, hlam⟩ := BumpCovering.exists_isSubordinate (s := univ) isClosed_univ V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hxV x⟩)
  obtain ⟨R, D, hD, hRc, hRs, hRp, hR0, hRi, hRq⟩ := exists_retraction (ζ := ζ) (lam := lam)
    (h := g) hlam hg hV
  have hinv : ∀ α, ∀ x ∈ N, x ∈ tsupport (lam α) → ∀ z ∈ (g α).source, ∀ w ∈ (g α).source,
      (ζ.projection z).2 = x → (ζ.projection w).2 = x → z ∈ G → w ∈ G →
      (g α z).2 = (g α w).2 → q z = q w := by
    intro α x hx hxα z hz w hw hzx hwx hzG hwG h
    have hα : α ∈ U := by
      by_contra hα
      have := (hlam α hxα).2
      rw [ite_eq_right hα] at this
      exact this (subset_closure hx)
    obtain ⟨-, hzs, hze⟩ := hgU α hα z hz
    obtain ⟨-, hws, hwe⟩ := hgU α hα w hw
    rw [hze, hwe] at h
    refine (χ α).injOn hzs hws (Prod.ext ?_ h)
    rw [(hχ α).1 _ hzs, (hχ α).1 _ hws, hqp z hzG, hqp w hwG, hzx, hwx]
  obtain ⟨W₁, hW₁, hW₁D, hW₁s, hW₁q⟩ := hRq G q N hG hinv
  obtain ⟨f, hfD, hf⟩ := ζ.exists_microIsomorphism_of_retraction R D hD hRc hRs hRp hRi
  refine ⟨f, fun z hz x h => ?_,
    W₁ ∩ f.map.source ∩ {z | (ζ.projection z).2 ∈ N},
    (hW₁.inter f.map.open_source).inter (hN.preimage hp2), ?_, fun z hz => hz.1.2,
    fun z hz => ?_⟩
  · have hz0 : (ζ.projection z).1 = 0 := congrArg Prod.fst h
    refine Prod.ext ((hf z hz).1.trans hz0) (Subtype.ext ?_)
    rw [(hf z hz).2, hR0 z (hfD hz) hz0]
    exact Prod.ext (congrArg Prod.snd h) rfl
  · rintro _ ⟨⟨t, x⟩, ⟨-, hx⟩, rfl⟩
    have hps : (ζ.projection (ζ.sectionMap (t, x))).2 = x :=
      congrArg Prod.snd (ζ.projection_section _)
    refine ⟨⟨hW₁s t x (hCN hx) fun s => (hqs (s, x) ⟨mem_univ _, hCU hx⟩).1,
      f.section_mem _⟩, ?_⟩
    change (ζ.projection _).2 ∈ N
    rw [hps]; exact hCN hx
  · obtain ⟨hzG, hRG, hqR⟩ := hW₁q z hz.1.1 hz.2
    have hzD := hfD hz.1.2
    have hR : q z = R z := by
      rw [← hqR]
      exact hq0 _ hRG (congrArg Prod.fst (hRp z hzD))
    have hzU := hGU z hzG
    obtain ⟨y, hy, hyz⟩ := hzG
    have hy' : y = ⟨z, hzU⟩ := Subtype.ext hyz
    subst hy'
    refine ⟨hzU, hy, Prod.ext ?_ (Subtype.ext ?_)⟩
    · rw [(hf z hz.1.2).1, (hqf _ hy).1]
    · rw [(hf z hz.1.2).2, (hqf _ hy).2]
      exact Prod.ext rfl hR.symm

end Novikov
