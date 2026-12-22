module

public import Novikov.Microbundle.DiffBundle
public import Novikov.Microbundle.Coloring

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov

namespace VectorBundleNeighborhood

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {E : Type*} [TopologicalSpace E] [ChartedSpace (ModelProd H (Fin n → ℝ)) E]
  {ξ : TopologicalMicrobundle M E (Fin n → ℝ)} {B B₁ B₂ B₃ O : Set M}

def Agrees (V₁ : VectorBundleNeighborhood I ξ B₁) (V₂ : VectorBundleNeighborhood I ξ B₂)
    (O : Set M) : Prop :=
  V₁.total ∩ ξ.projection ⁻¹' O = V₂.total ∩ ξ.projection ⁻¹' O ∧
    ∀ φ ∈ V₁.atlas, ∀ ψ ∈ V₂.atlas, ∀ x ∈ O, x ∈ chartBase φ → x ∈ chartBase ψ →
      ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ v, φ (x, v) = ψ (x, L v)

theorem Agrees.mono {V₁ : VectorBundleNeighborhood I ξ B₁}
    {V₂ : VectorBundleNeighborhood I ξ B₂} {O' : Set M} (h : Agrees V₁ V₂ O) (hO : O' ⊆ O) :
    Agrees V₁ V₂ O' := by
  refine ⟨?_, fun φ hφ ψ hψ x hx => h.2 φ hφ ψ hψ x (hO hx)⟩
  have e : ∀ T : Set E, T ∩ ξ.projection ⁻¹' O' =
      T ∩ ξ.projection ⁻¹' O ∩ ξ.projection ⁻¹' O' := fun T => by
    rw [inter_assoc, ← preimage_inter, inter_eq_right.mpr hO]
  rw [e V₁.total, e V₂.total, h.1]

theorem Agrees.symm {V₁ : VectorBundleNeighborhood I ξ B₁}
    {V₂ : VectorBundleNeighborhood I ξ B₂} (h : Agrees V₁ V₂ O) : Agrees V₂ V₁ O := by
  refine ⟨h.1.symm, fun φ hφ ψ hψ x hx hxφ hxψ => ?_⟩
  obtain ⟨L, hL⟩ := h.2 ψ hψ φ hφ x hx hxψ hxφ
  exact ⟨L.symm, fun v => by rw [hL, L.apply_symm_apply]⟩

theorem Agrees.trans {V₁ : VectorBundleNeighborhood I ξ B₁}
    {V₂ : VectorBundleNeighborhood I ξ B₂} {V₃ : VectorBundleNeighborhood I ξ B₃}
    (h₁ : Agrees V₁ V₂ O) (h₂ : Agrees V₂ V₃ O) (hO : O ⊆ B₂) : Agrees V₁ V₃ O := by
  refine ⟨h₁.1.trans h₂.1, fun φ hφ ψ hψ x hx hxφ hxψ => ?_⟩
  obtain ⟨χ, hχ, hxχ⟩ := V₂.cover x (hO hx)
  obtain ⟨L, hL⟩ := h₁.2 φ hφ χ hχ x hx hxφ hxχ
  obtain ⟨L', hL'⟩ := h₂.2 χ hχ ψ hψ x hx hxχ hxψ
  exact ⟨L.trans L', fun v => by rw [hL, hL']; rfl⟩

def restrict (W : VectorBundleNeighborhood I ξ B) (hξ : IsDiffMicrobundle I ξ) (O : Set M)
    (hO : IsOpen O) (hOB : O ⊆ B) : VectorBundleNeighborhood I ξ O where
  total := W.total ∩ ξ.projection ⁻¹' O
  isOpen_total := W.isOpen_proj_preimage hξ hO
  total_subset := inter_subset_right
  section_mem x hx := ⟨W.section_mem x (hOB hx), by
    change ξ.projection (ξ.sectionMap x) ∈ O
    rw [ξ.projection_section]; exact hx⟩
  atlas := (fun φ => φ.restrOpen (O ×ˢ univ) (hO.prod isOpen_univ)) '' W.atlas
  cover x hx := by
    obtain ⟨φ, hφ, h⟩ := W.cover x (hOB hx)
    exact ⟨_, ⟨φ, hφ, rfl⟩, h, hx, mem_univ _⟩
  trivialization := by
    rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨U, hU, -, hs, ht, hp, h0, hf, hb⟩ := W.trivialization φ hφ
    refine ⟨U ∩ O, hU.inter hO, inter_subset_right, ?_, ?_, fun z hz => hp z hz.1,
      fun y hy => h0 y hy.1, hf.mono inter_subset_left, hb.mono inter_subset_left⟩
    · change φ.source ∩ O ×ˢ univ = (U ∩ O) ×ˢ univ
      rw [hs, prod_inter_prod, univ_inter]
    · change φ.target ∩ φ.symm ⁻¹' (O ×ˢ univ) = _
      ext z
      constructor
      · rintro ⟨hz, hzO, -⟩
        have h1 : (φ.symm z).1 = ξ.projection z := by
          rw [← hp _ (φ.map_target hz), φ.right_inv hz]
        rw [ht] at hz
        rw [h1] at hzO
        exact ⟨⟨hz.1, hzO⟩, hz.2, hzO⟩
      · rintro ⟨⟨hz, -⟩, hzU, hzO⟩
        have hzt : z ∈ φ.target := by rw [ht]; exact ⟨hz, hzU⟩
        have h1 : (φ.symm z).1 = ξ.projection z := by
          rw [← hp _ (φ.map_target hzt), φ.right_inv hzt]
        exact ⟨hzt, show (φ.symm z).1 ∈ O from h1 ▸ hzO, mem_univ _⟩
  linear := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx hx'
    exact W.linear φ hφ ψ hψ x hx.1 hx'.1

def glue (V₁ : VectorBundleNeighborhood I ξ B₁) (V₂ : VectorBundleNeighborhood I ξ B₂)
    (h : Agrees V₁ V₂ (B₁ ∩ B₂)) : VectorBundleNeighborhood I ξ (B₁ ∪ B₂) where
  total := V₁.total ∪ V₂.total
  isOpen_total := V₁.isOpen_total.union V₂.isOpen_total
  total_subset := union_subset (V₁.total_subset.trans (preimage_mono subset_union_left))
    (V₂.total_subset.trans (preimage_mono subset_union_right))
  section_mem x hx := hx.imp (V₁.section_mem x) (V₂.section_mem x)
  atlas := V₁.atlas ∪ V₂.atlas
  cover x hx := by
    rcases hx with hx | hx
    · obtain ⟨φ, hφ, h⟩ := V₁.cover x hx
      exact ⟨φ, Or.inl hφ, h⟩
    · obtain ⟨φ, hφ, h⟩ := V₂.cover x hx
      exact ⟨φ, Or.inr hφ, h⟩
  trivialization φ hφ := by
    rcases hφ with hφ | hφ
    · obtain ⟨U, hU, hUB, hs, ht, hp, h0, hf, hb⟩ := V₁.trivialization φ hφ
      refine ⟨U, hU, hUB.trans subset_union_left, hs, ?_, hp, h0, hf, hb⟩
      rw [ht]
      refine Subset.antisymm (inter_subset_inter_left _ subset_union_left) ?_
      rintro z ⟨hz | hz, hzU⟩
      · exact ⟨hz, hzU⟩
      have hm : z ∈ V₂.total ∩ ξ.projection ⁻¹' (B₁ ∩ B₂) :=
        ⟨hz, hUB hzU, V₂.total_subset hz⟩
      rw [← h.1] at hm
      exact ⟨hm.1, hzU⟩
    · obtain ⟨U, hU, hUB, hs, ht, hp, h0, hf, hb⟩ := V₂.trivialization φ hφ
      refine ⟨U, hU, hUB.trans subset_union_right, hs, ?_, hp, h0, hf, hb⟩
      rw [ht]
      refine Subset.antisymm (inter_subset_inter_left _ subset_union_right) ?_
      rintro z ⟨hz | hz, hzU⟩
      swap
      · exact ⟨hz, hzU⟩
      have hm : z ∈ V₁.total ∩ ξ.projection ⁻¹' (B₁ ∩ B₂) :=
        ⟨hz, V₁.total_subset hz, hUB hzU⟩
      rw [h.1] at hm
      exact ⟨hm.1, hzU⟩
  linear φ hφ ψ hψ x hx hx' := by
    have key : ∀ (φ ψ : OpenPartialHomeomorph (M × (Fin n → ℝ)) E), φ ∈ V₁.atlas → ψ ∈ V₂.atlas →
        x ∈ chartBase φ → x ∈ chartBase ψ →
        (∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ v, ψ.symm (φ (x, v)) = (x, L v)) ∧
        ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ v, φ.symm (ψ (x, v)) = (x, L v) := by
      intro φ ψ hφ hψ hx hx'
      obtain ⟨L, hL⟩ := h.2 φ hφ ψ hψ x ⟨V₁.chartBase_subset hφ hx, V₂.chartBase_subset hψ hx'⟩
        hx hx'
      refine ⟨⟨L, fun v => ?_⟩, ⟨L.symm, fun v => ?_⟩⟩
      · rw [hL, ψ.left_inv (V₂.mem_source hψ hx' _)]
      · have e : ψ (x, v) = φ (x, L.symm v) := by rw [hL, L.apply_symm_apply]
        rw [e, φ.left_inv (V₁.mem_source hφ hx _)]
    rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ
    · exact V₁.linear φ hφ ψ hψ x hx hx'
    · exact (key φ ψ hφ hψ hx hx').1
    · exact (key ψ φ hψ hφ hx' hx).2
    · exact V₂.linear φ hφ ψ hψ x hx hx'

theorem Agrees.refl (V : VectorBundleNeighborhood I ξ B) (O : Set M) : Agrees V V O := by
  refine ⟨rfl, fun φ hφ ψ hψ x _ hx hx' => ?_⟩
  obtain ⟨L, hL⟩ := V.coord_change hφ hψ hx hx'
  refine ⟨L, fun v => ?_⟩
  obtain ⟨h1, h2⟩ := V.chart_spec hφ hx v
  have h3 := hL _ h1 h2
  rw [V.coord_chart hφ hx] at h3
  have h4 := V.chart_coord hψ h1 (h2.symm ▸ hx')
  rw [h2, h3] at h4
  exact h4.symm

theorem exists_push [FiniteDimensional ℝ F] [IsManifold I ∞ M] [TopologicalSpace.MetrizableSpace M]
    (W : VectorBundleNeighborhood I ξ B) {Oi : Set M}
    (V : VectorBundleNeighborhood I ξ Oi) (hξ : IsDiffMicrobundle I ξ) {lam : M → ℝ}
    (hlam : ContMDiff I 𝓘(ℝ, ℝ) ∞ lam) (hsupp : closure (support lam) ⊆ Oi) {G : Set M}
    (hGi : G ⊆ Oi) (hG : ∀ x ∈ G, lam x = 1) :
    ∃ W' : VectorBundleNeighborhood I ξ B, Agrees W' V (G ∩ B) := by
  classical
  have hB := W.isOpen_base
  have hOi := V.isOpen_base
  have hp : Continuous ξ.projection := hξ.contMDiff_projection.continuous
  let W₀ := W.restrict hξ (B ∩ Oi) (hB.inter hOi) inter_subset_left
  obtain ⟨h, hs, h0, hpr, hsec, ⟨hi, Ω, hΩ, hhi, hil, hir⟩, himg, hlin⟩ :=
    W₀.exists_isotopy V inter_subset_right hξ
  set Z : Set M := (closure (support lam))ᶜ with hZ
  have hZo : IsOpen Z := isClosed_closure.isOpen_compl
  have hZ0 : ∀ x ∈ Z, lam x = 0 := fun x hx => by
    by_contra hne
    exact hx (subset_closure hne)
  have hZi : ∀ x, x ∉ Oi → x ∈ Z := fun x hx h' => hx (hsupp h')
  let f : E → E := fun z => if ξ.projection z ∈ Oi then h (lam (ξ.projection z)) z else z
  let g : E → E := fun w => if ξ.projection w ∈ Oi then hi (lam (ξ.projection w)) w else w
  have hf1 : ∀ z, ξ.projection z ∈ Oi → f z = h (lam (ξ.projection z)) z :=
    fun z hz => ite_eq_left hz
  have hf0 : ∀ z, ξ.projection z ∉ Oi → f z = z := fun z hz => ite_eq_right hz
  have hg1 : ∀ z, ξ.projection z ∈ Oi → g z = hi (lam (ξ.projection z)) z :=
    fun z hz => ite_eq_left hz
  have hg0 : ∀ z, ξ.projection z ∉ Oi → g z = z := fun z hz => ite_eq_right hz
  have hmem : ∀ z ∈ W.total, ξ.projection z ∈ Oi → z ∈ W₀.total :=
    fun z hz hzi => ⟨hz, W.proj_mem_base hz, hzi⟩
  have hfZ : ∀ z ∈ W.total, ξ.projection z ∈ Z → f z = z ∧ g z = z := by
    intro z hz hzZ
    by_cases hzi : ξ.projection z ∈ Oi
    · have hz₀ := hmem z hz hzi
      refine ⟨by rw [hf1 z hzi, hZ0 _ hzZ, h0 z hz₀], ?_⟩
      have h1 := (hil 0 z hz₀).2
      rw [h0 z hz₀] at h1
      rw [hg1 z hzi, hZ0 _ hzZ, h1]
    · exact ⟨hf0 z hzi, hg0 z hzi⟩
  set S : Set E := {w | ξ.projection w ∈ Oi ∧ (lam (ξ.projection w), w) ∈ Ω} ∪
    (W.total ∩ ξ.projection ⁻¹' Z) with hS
  have hSo : IsOpen S := by
    refine IsOpen.union ?_ (W.isOpen_proj_preimage hξ hZo)
    have hc : Continuous fun w => (lam (ξ.projection w), w) :=
      (hlam.continuous.comp hp).prodMk continuous_id
    exact (hOi.preimage hp).inter (hΩ.preimage hc)
  have hfp : ∀ z ∈ W.total, ξ.projection (f z) = ξ.projection z := by
    intro z hz
    by_cases hzi : ξ.projection z ∈ Oi
    · rw [hf1 z hzi]; exact hpr _ z (hmem z hz hzi)
    · rw [hf0 z hzi]
  have hfS : ∀ z ∈ W.total, f z ∈ S ∧ g (f z) = z := by
    intro z hz
    by_cases hzi : ξ.projection z ∈ Oi
    · have hz₀ := hmem z hz hzi
      have e := hfp z hz
      have h1 := hil (lam (ξ.projection z)) z hz₀
      rw [← hf1 z hzi] at h1
      refine ⟨Or.inl ⟨e.symm ▸ hzi, e.symm ▸ h1.1⟩, ?_⟩
      rw [hg1 _ (e.symm ▸ hzi), e]
      exact h1.2
    · obtain ⟨h1, h2⟩ := hfZ z hz (hZi _ hzi)
      rw [h1]
      exact ⟨Or.inr ⟨hz, hZi _ hzi⟩, h2⟩
  have hSZ : ∀ w ∈ S, ξ.projection w ∈ Z → w ∈ W.total := by
    rintro w (⟨hwi, hwΩ⟩ | hw) hwZ
    swap
    · exact hw.1
    rw [hZ0 _ hwZ] at hwΩ
    obtain ⟨h1, h2⟩ := hir 0 w hwΩ
    rw [h0 _ h1] at h2
    exact h2 ▸ h1.1
  have hgS : ∀ w ∈ S, g w ∈ W.total ∧ f (g w) = w ∧ ξ.projection (g w) = ξ.projection w := by
    intro w hw
    by_cases hwZ : ξ.projection w ∈ Z
    · have hwt := hSZ w hw hwZ
      obtain ⟨h1, h2⟩ := hfZ w hwt hwZ
      rw [h2]
      exact ⟨hwt, h1, rfl⟩
    rcases hw with ⟨hwi, hwΩ⟩ | hw
    swap
    · exact absurd hw.2 hwZ
    obtain ⟨h1, h2⟩ := hir _ w hwΩ
    have e : ξ.projection (hi (lam (ξ.projection w)) w) = ξ.projection w := by
      have h3 := hpr (lam (ξ.projection w)) _ h1
      rw [h2] at h3
      exact h3.symm
    rw [hg1 w hwi]
    refine ⟨h1.1, ?_, e⟩
    rw [hf1 _ (e.symm ▸ hwi), e]
    exact h2
  have hW₀o : IsOpen W₀.total := W₀.isOpen_total
  have hfs : ∀ z ∈ W.total,
      ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ f z := by
    intro z hz
    by_cases hzZ : ξ.projection z ∈ Z
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(W.isOpen_proj_preimage hξ hZo).mem_nhds ⟨hz, hzZ⟩] with y hy
      exact (hfZ y hy.1 hy.2).1
    have hzi : ξ.projection z ∈ Oi := by
      by_contra hc
      exact hzZ (hZi _ hc)
    have h1 := hs.contMDiffAt (x := (lam (ξ.projection z), z))
      (prod_mem_nhds univ_mem (hW₀o.mem_nhds (hmem z hz hzi)))
    have h2 := h1.comp z (f := fun y => (lam (ξ.projection y), y))
      (((hlam _).comp z (hξ.contMDiff_projection z)).prodMk contMDiffAt_id)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(hOi.preimage hp).mem_nhds hzi] with y hy
    exact hf1 y hy
  have hgs : ∀ w ∈ S,
      ContMDiffAt (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ g w := by
    intro w hw
    by_cases hwZ : ξ.projection w ∈ Z
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(W.isOpen_proj_preimage hξ hZo).mem_nhds ⟨hSZ w hw hwZ, hwZ⟩] with y hy
      exact (hfZ y hy.1 hy.2).2
    rcases hw with ⟨hwi, hwΩ⟩ | hw
    swap
    · exact absurd hw.2 hwZ
    have h1 := hhi.contMDiffAt (x := (lam (ξ.projection w), w)) (hΩ.mem_nhds hwΩ)
    have h2 := h1.comp w (f := fun y => (lam (ξ.projection y), y))
      (((hlam _).comp w (hξ.contMDiff_projection w)).prodMk contMDiffAt_id)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(hOi.preimage hp).mem_nhds hwi] with y hy
    exact hg1 y hy
  let ef : OpenPartialHomeomorph E E :=
    { toFun := f
      invFun := g
      source := W.total
      target := S
      map_source' := fun z hz => (hfS z hz).1
      map_target' := fun w hw => (hgS w hw).1
      left_inv' := fun z hz => (hfS z hz).2
      right_inv' := fun w hw => (hgS w hw).2.1
      open_source := W.isOpen_total
      open_target := hSo
      continuousOn_toFun := fun z hz => (hfs z hz).continuousAt.continuousWithinAt
      continuousOn_invFun := fun w hw => (hgs w hw).continuousAt.continuousWithinAt }
  have hfsec : ∀ x ∈ B, f (ξ.sectionMap x) = ξ.sectionMap x := by
    intro x hx
    have e := ξ.projection_section x
    by_cases hxi : x ∈ Oi
    · rw [hf1 _ (e.symm ▸ hxi), hsec _ x ⟨hx, hxi⟩]
    · exact hf0 _ (e.symm ▸ hxi)
  have hsrc : ∀ φ ∈ W.atlas, ∀ q ∈ φ.source, φ q ∈ W.total ∧ ξ.projection (φ q) = q.1 := by
    intro φ hφ q hq
    rw [W.source_eq hφ] at hq
    exact W.chart_spec hφ hq.1 q.2
  have htr : ∀ φ ∈ W.atlas, (φ.trans ef).source = φ.source := fun φ hφ => by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.mpr fun q hq => (hsrc φ hφ q hq).1
  let W' : VectorBundleNeighborhood I ξ B :=
    { total := S
      isOpen_total := hSo
      total_subset := by
        intro w hw
        obtain ⟨h1, -, h3⟩ := hgS w hw
        change ξ.projection w ∈ B
        exact h3 ▸ W.proj_mem_base h1
      section_mem := fun x hx => hfsec x hx ▸ (hfS _ (W.section_mem x hx)).1
      atlas := (fun φ => φ.trans ef) '' W.atlas
      cover := fun x hx => by
        obtain ⟨φ, hφ, h⟩ := W.cover x hx
        exact ⟨_, ⟨φ, hφ, rfl⟩, (htr φ hφ).symm ▸ h⟩
      trivialization := by
        rintro _ ⟨φ, hφ, rfl⟩
        obtain ⟨U, hU, hUB, hsU, htU, -, h0U, hfU, hbU⟩ := W.trivialization φ hφ
        have htg : (φ.trans ef).target = S ∩ ξ.projection ⁻¹' U := by
          rw [OpenPartialHomeomorph.trans_target]
          change S ∩ g ⁻¹' φ.target = _
          ext w
          rw [htU]
          constructor
          · rintro ⟨hw, -, hwU⟩
            rw [mem_preimage, (hgS w hw).2.2] at hwU
            exact ⟨hw, hwU⟩
          · rintro ⟨hw, hwU⟩
            refine ⟨hw, (hgS w hw).1, ?_⟩
            rw [mem_preimage, (hgS w hw).2.2]; exact hwU
        refine ⟨U, hU, hUB, (htr φ hφ).trans hsU, htg, fun q hq => ?_, fun y hy => ?_, ?_, ?_⟩
        · rw [htr φ hφ] at hq
          obtain ⟨h1, h2⟩ := hsrc φ hφ q hq
          exact (hfp _ h1).trans h2
        · change f (φ (y, 0)) = _
          rw [h0U y hy, hfsec y (hUB hy)]
        · rw [htr φ hφ]
          intro q hq
          exact ((hfs _ (hsrc φ hφ q hq).1).comp_contMDiffWithinAt q (hfU q hq) :)
        · intro w hw
          rw [htg] at hw
          have hgt : g w ∈ φ.target := by
            rw [htU]
            refine ⟨(hgS w hw.1).1, ?_⟩
            rw [mem_preimage, (hgS w hw.1).2.2]; exact hw.2
          exact ((hbU.contMDiffAt (φ.open_target.mem_nhds hgt)).comp w
            (hgs w hw.1)).contMDiffWithinAt
      linear := by
        rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx hx'
        rw [htr φ hφ] at hx
        rw [htr ψ hψ] at hx'
        obtain ⟨L, hL⟩ := W.linear φ hφ ψ hψ x hx hx'
        refine ⟨L, fun v => ?_⟩
        have hxv : (x, v) ∈ φ.source := W.mem_source hφ hx v
        change ψ.symm (g (f (φ (x, v)))) = (x, L v)
        rw [(hfS _ (hsrc φ hφ _ hxv).1).2, hL] }
  have hW'src : ∀ φ ∈ W.atlas, chartBase (φ.trans ef) = chartBase φ := fun φ hφ => by
    unfold chartBase
    rw [htr φ hφ]
  refine ⟨W', Subset.antisymm ?_ ?_, ?_⟩
  · rintro w ⟨hw, hwG, hwB⟩
    obtain ⟨h1, h2, h3⟩ := hgS w hw
    have hzi : ξ.projection (g w) ∈ Oi := h3.symm ▸ hGi hwG
    have h4 : h 1 (g w) = w := by
      have h5 := hf1 (g w) hzi
      rw [h2, h3, hG _ hwG] at h5
      exact h5.symm
    have h5 : w ∈ h 1 '' W₀.total := ⟨g w, hmem _ h1 hzi, h4⟩
    rw [himg] at h5
    exact ⟨h5.1, hwG, hwB⟩
  · rintro w ⟨hw, hwG, hwB⟩
    have h5 : w ∈ h 1 '' W₀.total := by
      rw [himg]
      exact ⟨hw, hwB, hGi hwG⟩
    obtain ⟨z, hz, rfl⟩ := h5
    rw [hpr 1 z hz] at hwG hwB
    have e : h 1 z = f z := by
      rw [hf1 z (hGi hwG), hG _ hwG]
    refine ⟨?_, ?_, ?_⟩
    · rw [e]; exact (hfS z hz.1).1
    · rw [hpr 1 z hz]; exact hwG
    · rw [hpr 1 z hz]; exact hwB
  · rintro _ ⟨φ, hφ, rfl⟩ ψ hψ x ⟨hxG, hxB⟩ hxφ hxψ
    rw [hW'src φ hφ] at hxφ
    have hφ₀ : φ.restrOpen ((B ∩ Oi) ×ˢ univ) ((hB.inter hOi).prod isOpen_univ) ∈ W₀.atlas :=
      ⟨φ, hφ, rfl⟩
    have hx₀ : x ∈ chartBase (φ.restrOpen ((B ∩ Oi) ×ˢ univ) ((hB.inter hOi).prod isOpen_univ)) :=
      ⟨hxφ, ⟨hxB, hGi hxG⟩, mem_univ _⟩
    obtain ⟨L, hL⟩ := hlin _ hφ₀ ψ hψ x hx₀ hxψ
    refine ⟨L, fun v => ?_⟩
    obtain ⟨h1, h2⟩ := W.chart_spec hφ hxφ v
    change f (φ (x, v)) = ψ (x, L v)
    rw [hf1 _ (h2.symm ▸ hGi hxG), h2, hG x hxG]
    exact hL v

end VectorBundleNeighborhood

open VectorBundleNeighborhood

end Novikov
