module

public import Novikov.WallSurgery.Tori.Signature.NullFillingFilling

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality Novikov.CollarPinch
open scoped unitInterval NNReal

namespace Novikov.WallSurgery.Tori

namespace FoldData

variable (D : FoldData) {m : ℕ}

def inwardTime (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩

theorem exists_inward :
    ∃ μ : C(D.X, D.X), (∀ a t, μ (D.collar.map (a, t)) = D.collar.map (a, inwardTime t)) ∧
      ∀ x, x ∉ range D.collar.map → μ x = x := by
  classical
  have hcc := D.collar.closedEmbedding
  let e := hcc.isEmbedding.toHomeomorph
  have hτ : Continuous inwardTime :=
    Continuous.subtype_mk ((continuous_const.add continuous_subtype_val).div_const 2) _
  let g : D.bdry × I → D.X := fun p => D.collar.map (p.1, inwardTime p.2)
  have hg : Continuous g := hcc.continuous.comp (continuous_fst.prodMk (hτ.comp continuous_snd))
  let μ : D.X → D.X := fun x =>
    if h : x ∈ range D.collar.map then g (e.symm ⟨x, h⟩) else x
  have h₁ (p : D.bdry × I) : μ (D.collar.map p) = g p := by
    have h : D.collar.map p ∈ range D.collar.map := mem_range_self p
    change dite _ _ _ = _
    rw [dite_eq_left h]
    exact congrArg g (e.symm_apply_apply p)
  have h₂ (x : D.X) (hx : x ∉ range D.collar.map) : μ x = x := dite_eq_right hx
  set O : Set D.X := D.collar.map '' {p | (p.2 : ℝ) < 1} with hO
  have hfix (x : D.X) (hx : x ∉ O) : μ x = x := by
    by_cases hr : x ∈ range D.collar.map
    · obtain ⟨⟨a, t⟩, rfl⟩ := hr
      have ht : (t : ℝ) = 1 :=
        le_antisymm t.2.2 (le_of_not_gt fun h => hx ⟨(a, t), h, rfl⟩)
      rw [h₁]
      refine congrArg (fun u => D.collar.map (a, u)) (Subtype.ext ?_)
      change (1 + (t : ℝ)) / 2 = t
      rw [ht]
      norm_num
    · exact h₂ x hr
  have hc₁ : ContinuousOn μ (range D.collar.map) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (range D.collar.map).domRestrict μ = g ∘ e.symm := funext fun x => dite_eq_left x.2
    rw [this]
    exact hg.comp e.symm.continuous
  have hc₂ : ContinuousOn μ Oᶜ := continuousOn_id.congr hfix
  have hu : range D.collar.map ∪ Oᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ O
    · exact Or.inl (image_subset_range _ _ hx)
    · exact Or.inr hx
  have hμ : Continuous μ := by
    rw [← continuousOn_univ, ← hu]
    exact hc₁.union_of_isClosed hc₂ hcc.isClosed_range D.collar.open_initial.isClosed_compl
  exact ⟨⟨μ, hμ⟩, fun a t => h₁ (a, t), h₂⟩

theorem collar_notMem_bdry (a : D.bdry) {t : I} (ht : (0 : ℝ) < t) :
    D.collar.map (a, t) ∉ D.bdry := fun h => by
  have e : t = 0 := (D.collar.mem_iff _).1 h
  exact ht.ne' (congrArg Subtype.val e)

theorem isPreconnected_collarSegment (a : D.bdry) (u v : I) :
    IsPreconnected ((fun t => D.collar.map (a, t)) '' Icc u v) :=
  isPreconnected_Icc.image _ (D.collar.closedEmbedding.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousOn

theorem dense_compl_range_base : Dense (range D.base)ᶜ := by
  intro v
  by_cases hv : v ∈ range D.base
  swap
  · exact subset_closure hv
  obtain ⟨b, rfl⟩ := hv
  have h : (0 : ℝ≥0) ∈ closure (Ioi (0 : ℝ≥0)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have hc : Continuous fun s : ℝ≥0 => D.end₀ (b, s) :=
    D.isOpenEmbedding_end₀.continuous.comp (continuous_const.prodMk continuous_id)
  rw [← D.end₀_zero]
  refine map_mem_closure (f := fun s : ℝ≥0 => D.end₀ (b, s)) hc h fun s hs ⟨c, hc⟩ => ?_
  have e := D.isOpenEmbedding_end₀.injective ((D.end₀_zero c).trans hc)
  exact (ne_of_gt (show (0 : ℝ≥0) < s from hs)) (Prod.ext_iff.1 e).2.symm

theorem dense_compl_range_base' : Dense (range D.base')ᶜ := by
  intro v
  by_cases hv : v ∈ range D.base'
  swap
  · exact subset_closure hv
  obtain ⟨b, rfl⟩ := hv
  have h : (0 : ℝ≥0) ∈ closure (Ioi (0 : ℝ≥0)) := by
    rw [closure_Ioi]
    exact self_mem_Ici
  have hc : Continuous fun s : ℝ≥0 => D.end₁ (b, s) :=
    D.isOpenEmbedding_end₁.continuous.comp (continuous_const.prodMk continuous_id)
  rw [← D.end₁_zero]
  refine map_mem_closure (f := fun s : ℝ≥0 => D.end₁ (b, s)) hc h fun s hs ⟨c, hc⟩ => ?_
  have e := D.isOpenEmbedding_end₁.injective ((D.end₁_zero c).trans hc)
  exact (ne_of_gt (show (0 : ℝ≥0) < s from hs)) (Prod.ext_iff.1 e).2.symm

def basePoints : Set D.Glued :=
  range (fun v : D.Lower => D.lowerTube (v, 1 / 4)) ∪
    range fun v : D.Higher => D.higherTube (v, 1 / 4)

theorem exists_preconnected_of_notMem_bdry (x₀ : D.Total) (hx₀ : x₀.1 ∉ D.bdry) :
    ∃ Z : Set D.Glued, IsPreconnected Z ∧ Z ⊆ D.endsᶜ ∧ D.proj x₀ ∈ Z ∧
      (Z ∩ D.basePoints).Nonempty := by
  obtain ⟨μ, hμ, hμ'⟩ := D.exists_inward
  set C : Set D.X := connectedComponent x₀.1 with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hzero (a : D.bdry) : D.collar.map (a, 0) = a := D.collar.zero a
  have seg (x : D.X) : ∃ γ : Set D.X, IsPreconnected γ ∧ x ∈ γ ∧ μ x ∈ γ ∧
      (x ∉ D.bdry → γ ⊆ D.bdryᶜ) := by
    by_cases hx : x ∈ range D.collar.map
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx
      have hle : t ≤ inwardTime t := by
        change (t : ℝ) ≤ (1 + (t : ℝ)) / 2
        linarith [t.2.2]
      refine ⟨_, D.isPreconnected_collarSegment a t (inwardTime t),
        ⟨t, left_mem_Icc.2 hle, rfl⟩, ⟨_, right_mem_Icc.2 hle, (hμ a t).symm⟩, fun h => ?_⟩
      have ht : (0 : ℝ) < t := by
        refine lt_of_le_of_ne t.2.1 fun c => h ?_
        have e : t = 0 := Subtype.ext c.symm
        rw [e, hzero]
        exact a.2
      rintro _ ⟨u, hu, rfl⟩
      exact D.collar_notMem_bdry a (ht.trans_le hu.1)
    · refine ⟨{x}, isPreconnected_singleton, rfl, hμ' x hx, fun h => ?_⟩
      rintro _ rfl
      exact h
  have hμC : MapsTo μ C C := by
    intro x hx
    obtain ⟨γ, hγ, h₁, h₂, -⟩ := seg x
    have h := hγ.subset_connectedComponent h₁ h₂
    rw [← connectedComponent_eq hx] at h
    exact h
  have hμb (x : D.X) : μ x ∉ D.bdry := by
    by_cases hx : x ∈ range D.collar.map
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx
      rw [hμ]
      refine D.collar_notMem_bdry a ?_
      change (0 : ℝ) < (1 + (t : ℝ)) / 2
      linarith [t.2.1]
    · rw [hμ' x hx]
      exact fun h => hx ⟨(⟨x, h⟩, 0), hzero ⟨x, h⟩⟩
  have face (a : D.bdry) (ha : a.1 ∈ C) :
      ∃ γ : Set D.X, IsPreconnected γ ∧ γ ⊆ D.bdryᶜ ∧ γ ⊆ C ∧ μ a ∈ γ ∧
        D.collar.map (a, (halfLineCollar (1 / 4)).1) ∈ γ := by
    set t₀ : I := (halfLineCollar (1 / 4)).1 with ht₀
    have h15 : (t₀ : ℝ) = 1 / 5 := by
      change ((1 / 4 : ℝ≥0) : ℝ) / (1 + ((1 / 4 : ℝ≥0) : ℝ)) = 1 / 5
      norm_num
    have hle : t₀ ≤ inwardTime 0 := by
      change (t₀ : ℝ) ≤ (1 + ((0 : I) : ℝ)) / 2
      rw [h15, Set.Icc.coe_zero]
      norm_num
    have hγ := D.isPreconnected_collarSegment a t₀ (inwardTime 0)
    have h₀ : D.collar.map (a, t₀) ∈ (fun t => D.collar.map (a, t)) '' Icc t₀ (inwardTime 0) :=
      ⟨t₀, left_mem_Icc.2 hle, rfl⟩
    have h₁ : μ a ∈ (fun t => D.collar.map (a, t)) '' Icc t₀ (inwardTime 0) := by
      refine ⟨_, right_mem_Icc.2 hle, ?_⟩
      change D.collar.map (a, inwardTime 0) = μ a.1
      rw [← hμ a 0, hzero]
    refine ⟨_, hγ, ?_, ?_, h₁, h₀⟩
    · rintro _ ⟨u, hu, rfl⟩
      refine D.collar_notMem_bdry a (lt_of_lt_of_le ?_ hu.1)
      rw [h15]
      norm_num
    · have h := hγ.subset_connectedComponent h₁
      rw [← connectedComponent_eq (hμC ha)] at h
      exact h
  have hCcore : C ⊆ D.core := D.connectedComponent_subset_core x₀.2
  have hbase : ∃ (a : D.bdry) (ha : a.1 ∈ C), D.proj ⟨D.collar.map (a, (halfLineCollar (1 / 4)).1),
      D.coll_mem_core (hCcore ha) _⟩ ∈ D.basePoints := by
    obtain ⟨y, hy, hyC⟩ := x₀.2
    rcases hy with ⟨v₁, rfl⟩ | ⟨v₁, rfl⟩
    · obtain ⟨v, hvC, hv⟩ := D.dense_compl_range_base.inter_open_nonempty (D.lower ⁻¹' C)
        (hCo.preimage D.lower.continuous) ⟨v₁, hyC⟩
      exact ⟨D.lowerRim ⟨v, hv⟩, hvC, Or.inl ⟨⟨v, hv⟩, rfl⟩⟩
    · obtain ⟨v, hvC, hv⟩ := D.dense_compl_range_base'.inter_open_nonempty (D.upper ⁻¹' C)
        (hCo.preimage D.upper.continuous) ⟨v₁, hyC⟩
      exact ⟨D.higherRim ⟨v, hv⟩, hvC, Or.inr ⟨⟨v, hv⟩, rfl⟩⟩
  obtain ⟨a, ha, hab⟩ := hbase
  obtain ⟨γ, hγ, hxγ, hμγ, hγb⟩ := seg x₀.1
  obtain ⟨δ, hδ, hδb, hδC, hμδ, haδ⟩ := face a ha
  have hγC : γ ⊆ C := hγ.subset_connectedComponent hxγ
  set Y : Set D.X := μ '' C ∪ γ ∪ δ with hY
  have hμCp : IsPreconnected (μ '' C) := isPreconnected_connectedComponent.image _ μ.continuous.continuousOn
  have hxC : x₀.1 ∈ C := mem_connectedComponent
  have hYp : IsPreconnected Y :=
    (hμCp.union (μ x₀.1) (mem_image_of_mem μ hxC) hμγ hγ).union (μ a.1)
      (Or.inl (mem_image_of_mem μ ha)) hμδ hδ
  have hYC : Y ⊆ C := union_subset (union_subset (image_subset_iff.2 hμC) hγC) hδC
  have hYb : Y ⊆ D.bdryᶜ := by
    refine union_subset (union_subset ?_ (hγb hx₀)) hδb
    rintro _ ⟨x, -, rfl⟩
    exact hμb x
  set T : Set D.Total := Subtype.val ⁻¹' Y with hT
  have hTp : IsPreconnected T := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [hT, Subtype.image_preimage_coe, inter_eq_right.2 (hYC.trans hCcore)]
    exact hYp
  refine ⟨D.proj '' T, hTp.image _ D.proj.continuous.continuousOn, ?_,
    mem_image_of_mem _ (show x₀.1 ∈ Y from Or.inl (Or.inr hxγ)), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact D.notMem_ends (hYb hx)
  · exact ⟨_, mem_image_of_mem _ (show D.collar.map (a, (halfLineCollar (1 / 4)).1) ∈ Y from
      Or.inr haδ), hab⟩

theorem exists_preconnected (y : D.Glued) (hy : y ∉ D.ends) :
    ∃ Z : Set D.Glued, IsPreconnected Z ∧ Z ⊆ D.endsᶜ ∧ y ∈ Z ∧ (Z ∩ D.basePoints).Nonempty := by
  obtain ⟨x, rfl⟩ := D.isQuotientMap_mk.surjective y
  by_cases hx : x.1 ∈ D.bdry
  swap
  · exact D.exists_preconnected_of_notMem_bdry x hx
  have hs : x.1 ∈ range D.side := by
    rcases hx with (⟨v, hv⟩ | h) | ⟨v, hv⟩
    · refine absurd (Or.inl ⟨D.glue v, ?_⟩) hy
      rw [D.lowerMap_glue]
      exact congrArg D.proj (Subtype.ext hv)
    · exact h
    · refine absurd (Or.inr ⟨D.mkUpper v, ?_⟩) hy
      rw [D.upperMap_mkUpper]
      exact congrArg D.proj (Subtype.ext hv)
  obtain ⟨⟨b, t⟩, h⟩ := hs
  have e : D.proj (D.boxTotal (b, 0, t)) = D.proj x :=
    congrArg D.proj (Subtype.ext ((D.box_zero b t).trans h))
  have ht : t ≠ 0 ∧ t ≠ 1 := by
    have hn : ¬(t = 0 ∨ t = 1) := fun c => by
      refine hy (e ▸ ?_)
      rw [← D.tube_apply]
      exact (D.tube_mem_ends_iff _ t).2 c
    exact not_or.1 hn
  have hout (s : ℝ≥0) (hs : s ≠ 0) : D.box (b, s, t) ∉ D.bdry := fun c => by
    rcases (D.box_mem_bdry_iff b s t).1 c with h | h | h
    exacts [hs h, ht.1 h, ht.2 h]
  obtain ⟨Z, hZ, hZe, h₁, h₂⟩ :=
    D.exists_preconnected_of_notMem_bdry (D.boxTotal (b, 1, t)) (hout 1 one_ne_zero)
  set L : Set D.Glued := (fun s : ℝ≥0 => D.proj (D.boxTotal (b, s, t))) '' Icc 0 1 with hL
  have hLc : IsPreconnected L :=
    isPreconnected_Icc.image _ (D.proj.continuous.comp (D.continuous_boxTotal.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).continuousOn
  have h1L : D.proj (D.boxTotal (b, 1, t)) ∈ L := ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  refine ⟨L ∪ Z, hLc.union _ h1L h₁ hZ, union_subset ?_ hZe,
    Or.inl ⟨0, left_mem_Icc.2 zero_le_one, e⟩, h₂.mono (inter_subset_inter_left _ subset_union_right)⟩
  rintro _ ⟨s, -, rfl⟩
  rcases eq_or_ne s 0 with rfl | hs
  · change D.proj (D.boxTotal (b, 0, t)) ∉ D.ends
    rw [e]
    exact hy
  · exact D.notMem_ends (hout s hs)

end FoldData

end Novikov.WallSurgery.Tori
