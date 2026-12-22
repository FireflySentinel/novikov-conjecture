module

public import Novikov.TopologicalBordism.Positive
public import Novikov.TopologicalBordism.Bordant

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory
open OAI.Topology.SingularHomology

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

def copyShift (n : ℕ) (R : ℝ) (j : ℕ) : Fin n → ℝ := fun i => if i.val = 0 then 2 * R * j else 0

theorem eq_of_norm_sub_copyShift {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) {y : Fin n → ℝ}
    {i j : ℕ} (hi : ‖y - copyShift n R i‖ < R) (hj : ‖y - copyShift n R j‖ ≤ R) : i = j := by
  have h0 (l : ℕ) : |y ⟨0, hn⟩ - 2 * R * l| ≤ ‖y - copyShift n R l‖ := by
    have h := norm_le_pi_norm (y - copyShift n R l) ⟨0, hn⟩
    have e : (y - copyShift n R l) ⟨0, hn⟩ = y ⟨0, hn⟩ - 2 * R * l := by
      rw [Pi.sub_apply]
      exact congrArg (y ⟨0, hn⟩ - ·) (ite_eq_left rfl)
    rwa [e, Real.norm_eq_abs] at h
  have a := abs_lt.mp ((h0 i).trans_lt hi)
  have b := abs_le.mp ((h0 j).trans hj)
  have h1 : (i : ℝ) < j + 1 := by
    have h : 2 * R * i < 2 * R * (j + 1) := by linarith [a.1, a.2, b.1, b.2]
    exact lt_of_mul_lt_mul_left h (by positivity)
  have h2 : (j : ℝ) < i + 1 := by
    have h : 2 * R * j < 2 * R * (i + 1) := by linarith [a.1, a.2, b.1, b.2]
    exact lt_of_mul_lt_mul_left h (by positivity)
  have h1' : i < j + 1 := by exact_mod_cast h1
  have h2' : j < i + 1 := by exact_mod_cast h2
  omega

theorem pointClass_sum {X ι : Type} [TopologicalSpace X] [Fintype ι] (n : ℕ)
    (c : ι → Chains ℤ X n) (hc : ∀ i, c i ∈ (singularComplex ℤ X).cycles n)
    (hs : ∑ i, c i ∈ (singularComplex ℤ X).cycles n) (x : X) :
    pointClass n (∑ i, c i) hs x = ∑ i, pointClass n (c i) (hc i) x := by
  have e : (⟨∑ i, c i, hs⟩ : (singularComplex ℤ X).cycles n) = ∑ i, ⟨c i, hc i⟩ :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum])
  change (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection.homologyMap n
      ((singularComplex ℤ X).quotientMap n ⟨∑ i, c i, hs⟩) =
    ∑ i, (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection.homologyMap n
      ((singularComplex ℤ X).quotientMap n ⟨c i, hc i⟩)
  rw [e, map_sum, map_sum]

theorem exists_copies (d k N : ℕ) (hn : 0 < d + k)
    {X : Type} [TopologicalSpace X]
    (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X))) {R : ℝ}
    (hR0 : 0 < R) (hR : ∀ y, R ≤ ‖y‖ → g y = infinity (orientedThomBundle k X))
    [ChartedSpace (Fin d → ℝ) (g ⁻¹' zeroSection (orientedThomBundle k X))]
    (ν : NormalMicrobundle (g ⁻¹' zeroSection (orientedThomBundle k X)) k)
    (h : ThomTransverse g ν)
    (m : Chains ℤ (g ⁻¹' zeroSection (orientedThomBundle k X)) d)
    (hm : m ∈ (singularComplex ℤ (g ⁻¹' zeroSection (orientedThomBundle k X))).cycles d)
    (hpos : ∀ (p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + k) → ℝ)) (hp : FiberedFrame ν p), h.Positive p hp →
      ∀ u x (e : p.base u = x), pointClass d m hm x = p.sign u • p.classAt u x e) :
    ∃ (g' : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
      (_ : ChartedSpace (Fin d → ℝ) (g' ⁻¹' zeroSection (orientedThomBundle k X)))
      (ν' : NormalMicrobundle (g' ⁻¹' zeroSection (orientedThomBundle k X)) k)
      (h' : ThomTransverse g' ν')
      (i : Fin N → C(g ⁻¹' zeroSection (orientedThomBundle k X),
        g' ⁻¹' zeroSection (orientedThomBundle k X)))
      (e : (Σ _ : Fin N, g ⁻¹' zeroSection (orientedThomBundle k X)) ≃ₜ
        g' ⁻¹' zeroSection (orientedThomBundle k X))
      (o' : ∀ y : g' ⁻¹' zeroSection (orientedThomBundle k X),
        Relative.Homology ℤ ({y}ᶜ : Set (g' ⁻¹' zeroSection (orientedThomBundle k X))) d)
      (m' : Chains ℤ (g' ⁻¹' zeroSection (orientedThomBundle k X)) d)
      (hm' : m' ∈ (singularComplex ℤ (g' ⁻¹' zeroSection (orientedThomBundle k X))).cycles d),
      (∀ j x, e ⟨j, x⟩ = i j x) ∧ CompatibleLocalClasses d o' ∧
      (∀ (p : ProductFrame (Subtype.val : g' ⁻¹' zeroSection (orientedThomBundle k X) →
          Fin (d + k) → ℝ)) (hp : FiberedFrame ν' p), h'.Positive p hp →
        ∀ u x (c : p.base u = x), o' x = p.sign u • p.classAt u x c) ∧
      (∀ x, pointClass d m' hm' x = o' x) ∧
      m' = ∑ j, Chains.push ℤ (i j) d m ∧
      (∀ y, (∀ j : Fin N, R ≤ ‖y - copyShift (d + k) R j‖) →
        g' y = infinity (orientedThomBundle k X)) ∧
      (∀ (j : Fin N) y, ‖y - copyShift (d + k) R j‖ ≤ R →
        g' y = g (y - copyShift (d + k) R j)) ∧
      ∀ j x, (h'.value (ν'.bundle.sectionMap (i j x))).2 =
        (h.value (ν.bundle.sectionMap x)).2 := by
  classical
  let ξ := orientedThomBundle k X
  let a : Fin N → Fin (d + k) → ℝ := fun j => copyShift (d + k) R j
  have huniq {y : Fin (d + k) → ℝ} {j j' : Fin N} (hj : ‖y - a j‖ < R) (hj' : ‖y - a j'‖ ≤ R) :
      j = j' := Fin.ext (eq_of_norm_sub_copyShift hn hR0 hj hj')
  let f : (Fin (d + k) → ℝ) → MicrobundleThomSpace ξ := fun y =>
    if c : ∃ j, ‖y - a j‖ < R then g (y - a c.choose) else infinity ξ
  have hfar (y : Fin (d + k) → ℝ) (c : ∀ j, R ≤ ‖y - a j‖) : f y = infinity ξ :=
    dite_eq_right fun ⟨j, hj⟩ => absurd hj (not_lt.mpr (c j))
  have hnear (j : Fin N) (y : Fin (d + k) → ℝ) (c : ‖y - a j‖ ≤ R) : f y = g (y - a j) := by
    rcases lt_or_eq_of_le c with c' | c'
    · have he : ∃ j, ‖y - a j‖ < R := ⟨j, c'⟩
      refine (dite_eq_left he).trans ?_
      rw [huniq he.choose_spec c]
    · rw [hR _ c'.ge]
      refine hfar y fun j' => le_of_not_gt fun hj' => ?_
      have e := huniq hj' c
      rw [e, c'] at hj'
      exact lt_irrefl _ hj'
  have hfc : Continuous f := by
    let F : Option (Fin N) → Set (Fin (d + k) → ℝ) := fun o =>
      o.elim {y | ∀ j, R ≤ ‖y - a j‖} fun j => {y | ‖y - a j‖ ≤ R}
    refine (locallyFinite_of_finite F).continuous (eq_univ_of_forall fun y => ?_)
      (fun o => ?_) fun o => ?_
    · by_cases c : ∃ j, ‖y - a j‖ < R
      · obtain ⟨j, hj⟩ := c
        exact mem_iUnion.mpr ⟨some j, hj.le⟩
      · exact mem_iUnion.mpr ⟨none, fun j => le_of_not_gt fun hj => c ⟨j, hj⟩⟩
    · cases o with
      | none =>
        change IsClosed {y | ∀ j, R ≤ ‖y - a j‖}
        rw [ofPred_forall]
        exact isClosed_iInter fun j =>
          isClosed_le continuous_const (continuous_id.sub continuous_const).norm
      | some j => exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
    · cases o with
      | none => exact continuousOn_const.congr fun y hy => hfar y hy
      | some j =>
        exact (g.continuous.comp (continuous_id.sub continuous_const)).continuousOn.congr
          fun y hy => hnear j y hy
  let g' : C(Fin (d + k) → ℝ, MicrobundleThomSpace ξ) := ⟨f, hfc⟩
  let L : Set (Fin (d + k) → ℝ) := g ⁻¹' zeroSection ξ
  let L' : Set (Fin (d + k) → ℝ) := g' ⁻¹' zeroSection ξ
  have hLR (y : Fin (d + k) → ℝ) (hy : y ∈ L) : ‖y‖ < R := by
    by_contra c
    change g y ∈ zeroSection ξ at hy
    rw [hR y (not_lt.mp c)] at hy
    exact infinity_notMem_zeroSection ξ hy
  have hmemL' (j : Fin N) (y : Fin (d + k) → ℝ) (c : ‖y - a j‖ < R) :
      y ∈ L' ↔ y - a j ∈ L := by
    change f y ∈ zeroSection ξ ↔ g (y - a j) ∈ zeroSection ξ
    rw [hnear j y c.le]
  have hL' (y : Fin (d + k) → ℝ) (hy : y ∈ L') : ∃ j, ‖y - a j‖ < R := by
    by_contra c
    change f y ∈ zeroSection ξ at hy
    rw [hfar y fun j => le_of_not_gt fun hj => c ⟨j, hj⟩] at hy
    exact infinity_notMem_zeroSection ξ hy
  have hshift (j : Fin N) (x : L) : x.1 + a j - a j = x.1 := add_sub_cancel_right _ _
  have hshiftR (j : Fin N) (x : L) : ‖x.1 + a j - a j‖ < R := by
    rw [hshift]
    exact hLR _ x.2
  let i : Fin N → C(L, L') := fun j =>
    ⟨fun x => ⟨x.1 + a j, (hmemL' j _ (hshiftR j x)).mpr (by rw [hshift]; exact x.2)⟩,
      Continuous.subtype_mk (continuous_subtype_val.add continuous_const) _⟩
  have hi_inj (j j' : Fin N) (x x' : L) (c : i j x = i j' x') : j = j' ∧ x = x' := by
    have c' : x.1 + a j = x'.1 + a j' := congrArg Subtype.val c
    have e : j = j' := huniq (hshiftR j x) (by rw [c']; exact (hshiftR j' x').le)
    subst e
    exact ⟨rfl, Subtype.ext (add_right_cancel c')⟩
  have hi_surj (y : L') : ∃ j x, i j x = y := by
    obtain ⟨j, hj⟩ := hL' y.1 y.2
    exact ⟨j, ⟨y.1 - a j, (hmemL' j _ hj).mp y.2⟩, Subtype.ext (sub_add_cancel _ _)⟩
  have hi_open (j : Fin N) : IsOpenMap (i j) := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have e : i j '' (Subtype.val ⁻¹' V) =
        Subtype.val ⁻¹' ({y | ‖y - a j‖ < R} ∩ (fun y => y - a j) ⁻¹' V) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hshiftR j x, ?_⟩
        change x.1 + a j - a j ∈ V
        rwa [hshift]
      · rintro ⟨h1, h2⟩
        exact ⟨⟨y.1 - a j, (hmemL' j _ h1).mp y.2⟩, h2, Subtype.ext (sub_add_cancel _ _)⟩
    rw [e]
    exact ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      (hV.preimage (continuous_id.sub continuous_const))).preimage continuous_subtype_val
  have hi_emb (j : Fin N) : IsOpenEmbedding (i j) :=
    .of_continuous_injective_isOpenMap (i j).continuous
      (fun x x' c => (hi_inj j j x x' c).2) (hi_open j)
  let E : (Σ _ : Fin N, L) → L' := fun z => i z.1 z.2
  have hEc : Continuous E := continuous_sigma fun j => (i j).continuous
  have hEo : IsOpenMap E := isOpenMap_sigma.mpr fun j => hi_open j
  have hEb : Function.Bijective E := by
    refine ⟨fun z z' c => ?_, fun y => ?_⟩
    · obtain ⟨h1, h2⟩ := hi_inj z.1 z'.1 z.2 z'.2 c
      exact Sigma.ext h1 (heq_of_eq h2)
    · obtain ⟨j, x, c⟩ := hi_surj y
      exact ⟨⟨j, x⟩, c⟩
  let e : (Σ _ : Fin N, L) ≃ₜ L' :=
    (Equiv.ofBijective E hEb).toHomeomorphOfContinuousOpen hEc hEo
  have hchart (y : L') : ∃ c : OpenPartialHomeomorph L' (Fin d → ℝ), y ∈ c.source := by
    obtain ⟨j, x, rfl⟩ := hi_surj y
    have : Nonempty L := ⟨x⟩
    let t := (hi_emb j).toOpenPartialHomeomorph (i j)
    refine ⟨t.symm.trans (chartAt (Fin d → ℝ) x), ?_, ?_⟩
    · change i j x ∈ t.target
      rw [(hi_emb j).toOpenPartialHomeomorph_target]
      exact mem_range_self x
    · change t.symm (i j x) ∈ (chartAt (Fin d → ℝ) x).source
      rw [(hi_emb j).toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source _ x
  choose ch hch using hchart
  let C' : ChartedSpace (Fin d → ℝ) L' :=
    { atlas := range ch
      chartAt := ch
      mem_chart_source := hch
      chart_mem_atlas := mem_range_self }
  let W : Set (Fin (d + k) → ℝ) := ⋃ j, {y | ‖y - a j‖ < R} ∩ (fun y => y - a j) ⁻¹' ν.total
  have hW : IsOpen W := isOpen_iUnion fun j =>
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      (ν.isOpen_total.preimage (continuous_id.sub continuous_const))
  let V : Set ν.total := {z | ‖z.1‖ < R}
  have hV : IsOpen V := isOpen_lt continuous_subtype_val.norm continuous_const
  have hTmem (j : Fin N) (v : V) : v.1.1 + a j ∈ W := by
    refine mem_iUnion.mpr ⟨j, ?_, ?_⟩
    · change ‖v.1.1 + a j - a j‖ < R
      rw [add_sub_cancel_right]
      exact v.2
    · change v.1.1 + a j - a j ∈ ν.total
      rw [add_sub_cancel_right]
      exact v.1.2
  let T : Fin N → V → W := fun j v => ⟨v.1.1 + a j, hTmem j v⟩
  have hTnear (j : Fin N) (v : V) : ‖(T j v).1 - a j‖ < R := by
    change ‖v.1.1 + a j - a j‖ < R
    rw [add_sub_cancel_right]
    exact v.2
  have hTc (j : Fin N) : Continuous (T j) :=
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_subtype_val).add
      continuous_const) _
  have hTinj (j j' : Fin N) (v v' : V) (c : T j v = T j' v') : j = j' ∧ v = v' := by
    have c' : v.1.1 + a j = v'.1.1 + a j' := congrArg Subtype.val c
    have e : j = j' := huniq (hTnear j v) (by
      change ‖v.1.1 + a j - a j'‖ ≤ R
      rw [c']
      exact (hTnear j' v').le)
    subst e
    exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel c'))⟩
  have hTsurj (z : W) : ∃ j v, T j v = z := by
    obtain ⟨j, h1, h2⟩ := mem_iUnion.mp z.2
    exact ⟨j, ⟨⟨z.1 - a j, h2⟩, h1⟩, Subtype.ext (sub_add_cancel _ _)⟩
  have hTemb (j : Fin N) : IsOpenEmbedding (T j) := by
    refine .of_continuous_injective_isOpenMap (hTc j) (fun v v' c => (hTinj j j v v' c).2)
      fun U hU => ?_
    obtain ⟨U₁, hU₁, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨U₂, hU₂, rfl⟩ := isOpen_induced_iff.mp hU₁
    have e' : T j '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' U₂)) =
        Subtype.val ⁻¹' ({y | ‖y - a j‖ < R} ∩ (fun y => y - a j) ⁻¹' (U₂ ∩ ν.total)) := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨hTnear j v, ?_⟩
        change v.1.1 + a j - a j ∈ U₂ ∩ ν.total
        rw [add_sub_cancel_right]
        exact ⟨hv, v.1.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨z.1 - a j, h3⟩, h1⟩, h2, Subtype.ext (sub_add_cancel _ _)⟩
    rw [e']
    exact ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
      ((hU₂.inter ν.isOpen_total).preimage
        (continuous_id.sub continuous_const))).preimage continuous_subtype_val
  choose J Vz hJ using hTsurj
  let π : W → L' := fun z => i (J z) (ν.bundle.projection (Vz z).1)
  have hπ (j : Fin N) (v : V) : π (T j v) = i j (ν.bundle.projection v.1) := by
    obtain ⟨h1, h2⟩ := hTinj _ _ _ _ (hJ (T j v))
    change i (J (T j v)) (ν.bundle.projection (Vz (T j v)).1) = _
    rw [h1, h2]
  have hπc : Continuous π := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨j, v, rfl⟩ : ∃ j v, T j v = z := ⟨J z, Vz z, hJ z⟩
    refine (hTemb j).continuousAt_iff.mp ?_
    refine ((i j).continuous.comp (ν.bundle.projection.continuous.comp
      continuous_subtype_val)).continuousAt.congr (.of_forall fun w => ?_)
    exact (hπ j w).symm
  have hL'W : L' ⊆ W := by
    intro y hy
    obtain ⟨j, hj⟩ := hL' y hy
    exact mem_iUnion.mpr ⟨j, hj, ν.subset_total ((hmemL' j y hj).mp hy)⟩
  let s : C(L', W) := ⟨fun y => ⟨y.1, hL'W y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hsec (x : L) : ‖(ν.bundle.sectionMap x).1‖ < R := by
    rw [ν.section_eq]
    exact hLR _ x.2
  let sV : L → V := fun x => ⟨ν.bundle.sectionMap x, hsec x⟩
  have hsT (j : Fin N) (x : L) : s (i j x) = T j (sV x) := by
    refine Subtype.ext ?_
    change x.1 + a j = (ν.bundle.sectionMap x).1 + a j
    rw [ν.section_eq]
  have hps (y : L') : π (s y) = y := by
    obtain ⟨j, x, rfl⟩ := hi_surj y
    rw [hsT, hπ]
    change i j (ν.bundle.projection (ν.bundle.sectionMap x)) = i j x
    rw [ν.bundle.projection_section]
  let bundle : TopologicalMicrobundle L' W (Fin k → ℝ) :=
    { sectionMap := s
      projection := ⟨π, hπc⟩
      projection_section := hps
      localCoordinates := fun y => by
        obtain ⟨j, x, rfl⟩ := hi_surj y
        obtain ⟨c, hx, hp, hs⟩ := ν.bundle.localCoordinates x
        have : Nonempty V := ⟨sV x⟩
        have : Nonempty (L × (Fin k → ℝ)) := ⟨(x, 0)⟩
        let tT := (hTemb j).toOpenPartialHomeomorph (T j)
        let tV := (hV.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph (Subtype.val : V → ν.total)
        have hEE : IsOpenEmbedding (Prod.map (i j) (id : (Fin k → ℝ) → Fin k → ℝ)) :=
          (hi_emb j).prodMap IsOpenEmbedding.id
        let tE := hEE.toOpenPartialHomeomorph (Prod.map (i j) (id : (Fin k → ℝ) → Fin k → ℝ))
        have htT (v : V) : tT.symm (T j v) = v :=
          (hTemb j).toOpenPartialHomeomorph_left_inv (T j)
        have htm : tT.target = range (T j) := (hTemb j).toOpenPartialHomeomorph_target (T j)
        have hEs : tE.source = univ := hEE.toOpenPartialHomeomorph_source _
        let e' := tT.symm.trans (tV.trans (c.trans tE))
        have hsrc (v : V) : T j v ∈ e'.source ↔ v.1 ∈ c.source := by
          constructor
          · rintro ⟨-, -, h2⟩
            have h3 : tV (tT.symm (T j v)) ∈ (c.trans tE).source := h2
            rw [htT] at h3
            exact h3.1
          · intro hv
            refine ⟨htm ▸ mem_range_self v, ?_, ?_⟩
            · change tT.symm (T j v) ∈ tV.source
              rw [show tV.source = univ from
                hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _]
              exact mem_univ _
            · change tV (tT.symm (T j v)) ∈ (c.trans tE).source
              rw [htT]
              exact ⟨hv, by
                rw [mem_preimage, hEs]
                exact mem_univ _⟩
        have happ (v : V) : e' (T j v) = (i j (c v.1).1, (c v.1).2) := by
          change tE (c (tV (tT.symm (T j v)))) = _
          rw [htT]
          rfl
        have hrange (z : W) (hz : z ∈ e'.source) : ∃ v, T j v = z := by
          have h1 : z ∈ tT.target := hz.1
          rwa [htm] at h1
        refine ⟨e', ?_, fun z hz => ?_, fun y' hy' => ?_⟩
        · rw [hsT]
          exact (hsrc _).mpr hx
        · obtain ⟨v, rfl⟩ := hrange z hz
          rw [happ]
          change i j (c v.1).1 = π (T j v)
          rw [hπ, hp _ ((hsrc v).mp hz)]
        · obtain ⟨v, hv⟩ := hrange (s y') hy'
          have hv' : v.1.1 + a j = y'.1 := congrArg Subtype.val hv
          have hnr : ‖y'.1 - a j‖ < R := by
            rw [← hv', add_sub_cancel_right]
            exact v.2
          obtain ⟨x', rfl⟩ : ∃ x', i j x' = y' :=
            ⟨⟨y'.1 - a j, (hmemL' j _ hnr).mp y'.2⟩, Subtype.ext (sub_add_cancel _ _)⟩
          have hsx : s (i j x') = T j (sV x') := hsT j x'
          have hmem : ν.bundle.sectionMap x' ∈ c.source := by
            have h1 : T j (sV x') ∈ e'.source := hsx ▸ hy'
            exact (hsrc (sV x')).mp h1
          change e' (s (i j x')) = (i j x', 0)
          rw [hsx, happ]
          change (i j (c (ν.bundle.sectionMap x')).1, (c (ν.bundle.sectionMap x')).2) = _
          rw [hs x' hmem] }
  let ν' : NormalMicrobundle L' k :=
    { total := W
      isOpen_total := hW
      bundle := bundle
      section_eq := fun _ => rfl }
  have hgT (j : Fin N) (v : V) : g' (T j v).1 = g v.1.1 := by
    change f (v.1.1 + a j) = g v.1.1
    rw [hnear j (v.1.1 + a j) (hTnear j v).le, add_sub_cancel_right]
  have hgi (j : Fin N) (x : L) : g' (i j x).1 = g x.1 := by
    change f (x.1 + a j) = g x.1
    rw [hnear j (x.1 + a j) (hshiftR j x).le, hshift]
  have hmaps : MapsTo g' ν'.total (thomNormalMicrobundle ξ).total := by
    intro y hy
    obtain ⟨j, v, e1⟩ : ∃ j v, T j v = ⟨y, hy⟩ := ⟨J _, Vz _, hJ _⟩
    have e2 : (T j v).1 = y := congrArg Subtype.val e1
    rw [← e2, hgT]
    exact h.piece.mapsTo v.1.2
  have hcomm (z : ν'.total) : ((thomNormalMicrobundle ξ).bundle.projection
      ⟨g' z, hmaps z.2⟩ : MicrobundleThomSpace ξ) = g' (ν'.bundle.projection z).1 := by
    obtain ⟨j, v, rfl⟩ : ∃ j v, T j v = z := ⟨J z, Vz z, hJ z⟩
    have e1 : (⟨g' (T j v).1, hmaps (T j v).2⟩ : (thomNormalMicrobundle ξ).total) =
        ⟨g v.1.1, h.piece.mapsTo v.1.2⟩ := Subtype.ext (hgT j v)
    change ((thomNormalMicrobundle ξ).bundle.projection ⟨g' (T j v).1, hmaps (T j v).2⟩ :
      MicrobundleThomSpace ξ) = g' (π (T j v)).1
    rw [e1, hπ, hgi]
    exact h.piece.projection_comm v.1
  have h' : ThomTransverse g' ν' := by
    refine ⟨⟨subset_rfl, hmaps, hcomm, fun y => ?_⟩⟩
    obtain ⟨j, x, rfl⟩ := hi_surj y
    let A := {z : ν'.total // ν'.bundle.projection z = i j x}
    let B := {z : ν.total // ν.bundle.projection z = x}
    have hA (z : A) : ∃ v : V, T j v = z.1 ∧ ν.bundle.projection v.1 = x := by
      obtain ⟨j', v, e1⟩ : ∃ j' v, T j' v = z.1 := ⟨J _, Vz _, hJ _⟩
      have e2 : i j' (ν.bundle.projection v.1) = i j x := by
        rw [← hπ, e1]
        exact z.2
      obtain ⟨e3, e4⟩ := hi_inj _ _ _ _ e2
      subst e3
      exact ⟨v, e1, e4⟩
    have hAnear (z : A) : ‖z.1.1 - a j‖ < R ∧ z.1.1 - a j ∈ ν.total := by
      obtain ⟨v, e1, -⟩ := hA z
      have e2 : v.1.1 + a j = z.1.1 := congrArg Subtype.val e1
      rw [← e2, add_sub_cancel_right]
      exact ⟨v.2, v.1.2⟩
    have hAproj (z : A) : ν.bundle.projection ⟨z.1.1 - a j, (hAnear z).2⟩ = x := by
      obtain ⟨v, e1, e2⟩ := hA z
      have e3 : (⟨z.1.1 - a j, (hAnear z).2⟩ : ν.total) = v.1 := by
        refine Subtype.ext ?_
        change z.1.1 - a j = v.1.1
        rw [← e1]
        exact add_sub_cancel_right _ _
      rw [e3, e2]
    let φ : A → B := fun z => ⟨⟨z.1.1 - a j, (hAnear z).2⟩, hAproj z⟩
    have hBA (w : B) (hw : ‖w.1.1‖ < R) : ν'.bundle.projection (T j ⟨w.1, hw⟩) = i j x := by
      change π (T j ⟨w.1, hw⟩) = i j x
      rw [hπ]
      exact congrArg (i j) w.2
    let G : Set B := {w | ‖w.1.1‖ < R}
    have hG : IsOpen G := isOpen_lt (continuous_subtype_val.comp continuous_subtype_val).norm
      continuous_const
    let ψ : A ≃ₜ G :=
      { toFun := fun z => ⟨φ z, (hAnear z).1⟩
        invFun := fun w => ⟨T j ⟨w.1.1, w.2⟩, hBA w.1 w.2⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (sub_add_cancel _ _))
        right_inv := fun w => Subtype.ext (Subtype.ext (Subtype.ext (add_sub_cancel_right _ _)))
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
          ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const) _) _) _
        continuous_invFun := Continuous.subtype_mk ((hTc j).comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)) _ }
    have hbase : (⟨g' (i j x).1, (i j x).2⟩ : zeroSection ξ) =
        ⟨g x.1, h.piece.subset_preimage x.2⟩ := Subtype.ext (hgi j x)
    let κ : {w : (thomNormalMicrobundle ξ).total //
          (thomNormalMicrobundle ξ).bundle.projection w = ⟨g x.1, h.piece.subset_preimage x.2⟩} ≃ₜ
        {w : (thomNormalMicrobundle ξ).total //
          (thomNormalMicrobundle ξ).bundle.projection w =
            ⟨g' (i j x).1, (i j x).2⟩} :=
      { toFun := fun w => ⟨w.1, w.2.trans hbase.symm⟩
        invFun := fun w => ⟨w.1, w.2.trans hbase⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have H := (κ.isOpenEmbedding.comp (h.piece.fiber_isOpenEmbedding x)).comp
      (hG.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding)
    refine (congrArg IsOpenEmbedding (funext fun z => ?_)).mp H
    refine Subtype.ext (Subtype.ext ?_)
    change g (z.1.1 - a j) = g' z.1.1
    exact (hnear j z.1.1 (hAnear z).1.le).symm
  have hframe (j : Fin N) (x : L) :
      ∃ (p : ProductFrame (Subtype.val : L → Fin (d + k) → ℝ)) (hp : FiberedFrame ν p)
        (q : ProductFrame (Subtype.val : L' → Fin (d + k) → ℝ)) (hq : FiberedFrame ν' q),
        p.base 0 = x ∧ h.Positive p hp ∧ h'.Positive q hq ∧ q.base 0 = i j x ∧
          q.sign 0 = p.sign 0 ∧
          ∀ c c', q.classAt 0 (i j x) c' = (Relative.inducedMap ℤ ({x}ᶜ : Set L)
            ({i j x}ᶜ : Set L') (i j) (fun _ hz e => hz ((hi_emb j).injective e))).homologyMap d
            (p.classAt 0 x c) := by
    obtain ⟨p, hp, hp0, -, hP⟩ := h.exists_positive_frame isOpen_univ x (mem_univ x)
    have hmem : p.total ⁻¹' Metric.ball 0 R ∈ 𝓝 (0 : (Fin d → ℝ) × (Fin k → ℝ)) := by
      refine p.isOpenEmbedding_total.continuous.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds ?_)
      change p.total (0, 0) ∈ Metric.ball 0 R
      rw [p.total_zero, hp0, Metric.mem_ball, dist_zero_right]
      exact hLR _ x.2
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
    let b := OpenPartialHomeomorph.univBall (0 : Fin d → ℝ) r
    have hbs : b.source = univ := OpenPartialHomeomorph.univBall_source 0 r
    have hb : IsOpenEmbedding b := b.isOpenEmbedding hbs
    have hb0 : b 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
    have hbm (v : Fin d → ℝ) : ‖b v‖ ≤ r := by
      have h1 := b.map_source (hbs ▸ mem_univ v)
      rw [OpenPartialHomeomorph.univBall_target 0 hr, Metric.mem_ball, dist_zero_right] at h1
      exact h1.le
    let p₁ := p.reparametrize b hb (squash k r) (isOpenEmbedding_squash k hr) (squash_zero k r)
    have hp₁ : FiberedFrame ν p₁ := fun z => hp (b z.1, squash k r z.2)
    have hP₁ : h.Positive p₁ hp₁ := h.positive_reparametrize p hp hP b hb hr hp₁
    have hsmall (z : (Fin d → ℝ) × (Fin k → ℝ)) : ‖p₁.total z‖ < R := by
      have h1 : (b z.1, squash k r z.2) ∈ Metric.closedBall (0 : (Fin d → ℝ) × (Fin k → ℝ)) r := by
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
        exact max_le (hbm _) (norm_squash_le k hr _)
      have h2 := hsub h1
      rwa [mem_preimage, Metric.mem_ball, dist_zero_right] at h2
    let q : ProductFrame (Subtype.val : L' → Fin (d + k) → ℝ) :=
      { base := fun u => i j (p₁.base u)
        isOpenEmbedding_base := (hi_emb j).comp p₁.isOpenEmbedding_base
        total := fun z => p₁.total z + a j
        isOpenEmbedding_total :=
          (Homeomorph.addRight (a j)).isOpenEmbedding.comp p₁.isOpenEmbedding_total
        total_zero := fun u => congrArg (· + a j) (p₁.total_zero u) }
    let pV (z : (Fin d → ℝ) × (Fin k → ℝ)) : V := ⟨⟨p₁.total z, (hp₁ z).choose⟩, hsmall z⟩
    have hq : FiberedFrame ν' q := fun z => by
      refine ⟨hTmem j (pV z), ?_⟩
      change π (T j (pV z)) = i j (p₁.base z.1)
      rw [hπ]
      exact congrArg (i j) (hp₁ z).choose_spec
    have hfib (u : Fin d → ℝ) (w : Fin k → ℝ) : h'.fiber q hq u w = h.fiber p₁ hp₁ u w := by
      have e1 : h'.value (ThomTransverse.framePoint q hq u w) =
          h.value (ThomTransverse.framePoint p₁ hp₁ u w) := by
        refine (isOpenEmbedding_of ξ).injective ?_
        rw [h'.of_value, h.of_value]
        exact hgT j (pV (u, w))
      exact congrArg Prod.fst e1
    have hQ : h'.Positive q hq := by
      intro u
      have e1 : h'.fiber q hq u = h.fiber p₁ hp₁ u := funext (hfib u)
      have e2 : h'.basePoint q hq u = h.basePoint p₁ hp₁ u := by
        change (orientedUniversalTwist k).projection (h'.fiber q hq u 0) = _
        rw [hfib]
        rfl
      rw [e1, e2]
      exact hP₁ u
    have hp₁0 : p₁.base 0 = x := by
      change p.base (b 0) = x
      rw [hb0, hp0]
    refine ⟨p₁, hp₁, q, hq, hp₁0, hP₁, hQ, congrArg (i j) hp₁0,
      congrArg germDegree (funext fun _ => add_sub_add_right_eq_sub _ _ _), fun c c' => ?_⟩
    have h1 := relativeInducedMap_comp (p₁.shiftedBase 0) (i j)
      (c ▸ p₁.mapsTo_shiftedBase 0)
      (show MapsTo (i j) ({x}ᶜ : Set L) ({i j x}ᶜ : Set L') from
        fun _ hz e => hz ((hi_emb j).injective e)) d (localStandardClass d)
    exact h1.symm
  obtain ⟨o', ho', -, hf'⟩ := h'.exists_orientation
  have hpush (j : Fin N) : Chains.push ℤ (i j) d m ∈ (singularComplex ℤ L').cycles d :=
    (inducedMap ℤ (i j)).maps_cycles hm
  have hsum : ∑ j, Chains.push ℤ (i j) d m ∈ (singularComplex ℤ L').cycles d :=
    Submodule.sum_mem _ fun j _ => hpush j
  have hpt (y : L') : pointClass d (∑ j, Chains.push ℤ (i j) d m) hsum y = o' y := by
    obtain ⟨j, x, rfl⟩ := hi_surj y
    rw [pointClass_sum d _ hpush hsum, Finset.sum_eq_single j]
    · obtain ⟨p, hp, q, hq, hp0, hP, hQ, hq0, hsign, hcls⟩ := hframe j x
      rw [pointClass_push d (i j) (hi_emb j).injective m hm (hpush j) x,
        hpos p hp hP 0 x hp0, map_zsmul, hf' q hq hQ 0 (i j x) hq0, hsign, hcls hp0 hq0]
    · intro j' _ hj'
      refine pointClass_push_of_notMem d (i j') m (hpush j') _ fun ⟨x', c⟩ => hj' ?_
      exact (hi_inj _ _ _ _ c).1
    · exact fun c => absurd (Finset.mem_univ j) c
  refine ⟨g', C', ν', h', i, e, o', _, hsum, fun _ _ => rfl, ho', hf', hpt, rfl, hfar, hnear,
    fun j x => ?_⟩
  have e1 : h'.value (ν'.bundle.sectionMap (i j x)) = h.value (ν.bundle.sectionMap x) := by
    refine (isOpenEmbedding_of ξ).injective ?_
    rw [h'.of_value, h.of_value]
    change g' (i j x).1 = g (ν.bundle.sectionMap x).1
    rw [hgi, ν.section_eq]
  rw [e1]

end Novikov
