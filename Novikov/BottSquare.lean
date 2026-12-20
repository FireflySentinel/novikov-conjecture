module

public import Novikov.BottClutchTransport
public import Mathlib.Order.Interval.Set.IsoIoo

@[expose] public section

noncomputable section

open Set Filter Matrix Topology
open scoped Classical unitInterval Topology

namespace Novikov.BottIndex

section Collapse

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

def onePointCollapse (f : X → Y) (y : Y) : OnePoint X :=
  if h : y ∈ Set.range f then ↑(Classical.choose h) else OnePoint.infty

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem onePointCollapse_coe {f : X → Y} (hf : Function.Injective f) (x : X) :
    onePointCollapse f (f x)=(x : OnePoint X) := by
  unfold onePointCollapse
  have h : f x ∈ Set.range f := ⟨x,rfl⟩
  rw [dite_eq_left h]
  exact congrArg (fun y : X => (y:OnePoint X)) (hf (Classical.choose_spec h))

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem onePointCollapse_notMem (f : X → Y) {y : Y} (hy : y ∉ Set.range f) :
    onePointCollapse f y=OnePoint.infty := by simp [onePointCollapse,hy]

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem onePointCollapse_preimage {f : X → Y} (hf : Function.Injective f)
    {S : Set (OnePoint X)} (hS : OnePoint.infty ∉ S) :
    onePointCollapse f ⁻¹' S=f '' ((fun x : X => (x:OnePoint X)) ⁻¹' S) := by
  ext y
  constructor
  · intro hy
    by_cases h : y ∈ Set.range f
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,by simpa only [mem_preimage,onePointCollapse_coe hf] using hy,rfl⟩
    · exact (hS (by simpa [mem_preimage,onePointCollapse_notMem f h] using hy)).elim
  · rintro ⟨x,hx,rfl⟩
    simpa only [mem_preimage,onePointCollapse_coe hf] using hx

theorem onePointCollapse_continuous {f : X → Y} (hf : IsOpenEmbedding f) :
    Continuous (onePointCollapse f) := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  by_cases h : OnePoint.infty ∈ S
  · have h' : OnePoint.infty ∉ Sᶜ := by simpa
    have ho : IsOpen (onePointCollapse f ⁻¹' Sᶜ) := by
      rw [onePointCollapse_preimage hf.injective h']
      exact hf.isOpenMap _ (hS.isOpen_compl.preimage OnePoint.continuous_coe)
    simpa only [preimage_compl,isOpen_compl_iff] using ho
  · have hs : S⊆Set.range (fun x : X => (x:OnePoint X)) := by
      intro x hx
      cases x using OnePoint.rec with
      | coe x => exact ⟨x,rfl⟩
      | infty => exact (h hx).elim
    have hc : IsCompact ((fun x : X => (x:OnePoint X)) ⁻¹' S) :=
      (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage_iff hs).mpr hS.isCompact
    rw [onePointCollapse_preimage hf.injective h]
    exact (hc.image hf.continuous).isClosed

end Collapse

def interiorInterval : Set I := {t | (0:ℝ)<(t:ℝ) ∧ (t:ℝ)<1}

theorem interiorInterval_open : IsOpen interiorInterval :=
  (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)

def affineInterior : Set.Ioo (-1:ℝ) 1 ≃ₜ interiorInterval where
  toFun x := ⟨⟨((x:ℝ)+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩,
    by constructor <;> linarith [x.property.1,x.property.2]⟩
  invFun t := ⟨2*(t.val:ℝ)-1,by constructor <;> linarith [t.property.1,t.property.2]⟩
  left_inv x := Subtype.ext (by change 2*((x.val+1)/2)-1=x.val; ring)
  right_inv t := Subtype.ext (Subtype.ext (by change (2*(t.val:ℝ)-1+1)/2=(t.val:ℝ); ring))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.add continuous_const).div_const _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const)

def intervalInteriorHomeo : ℝ ≃ₜ interiorInterval :=
  (orderIsoIooNegOneOne ℝ).toHomeomorph.trans affineInterior

def intervalEmbedding (x : ℝ) : I := (intervalInteriorHomeo x).val

theorem intervalEmbedding_open : IsOpenEmbedding intervalEmbedding :=
  interiorInterval_open.isOpenEmbedding_subtypeVal.comp intervalInteriorHomeo.isOpenEmbedding

theorem intervalEmbedding_range : Set.range intervalEmbedding=interiorInterval := by
  ext t
  constructor
  · rintro ⟨x,rfl⟩
    exact (intervalInteriorHomeo x).property
  · intro ht
    refine ⟨intervalInteriorHomeo.symm ⟨t,ht⟩,?_⟩
    exact congrArg Subtype.val (intervalInteriorHomeo.apply_symm_apply ⟨t,ht⟩)

theorem intervalEmbedding_mono : StrictMono intervalEmbedding := by
  intro x y h
  change ((orderIsoIooNegOneOne ℝ x).val+1)/2 < ((orderIsoIooNegOneOne ℝ y).val+1)/2
  have hh := (orderIsoIooNegOneOne ℝ).strictMono h
  exact div_lt_div_of_pos_right (add_lt_add_left (show (orderIsoIooNegOneOne ℝ x).val < (orderIsoIooNegOneOne ℝ y).val from hh) _) (by norm_num)

def squareEmbedding : ℝ × ℝ → I × I := Prod.map intervalEmbedding intervalEmbedding

theorem squareEmbedding_open : IsOpenEmbedding squareEmbedding :=
  intervalEmbedding_open.prodMap intervalEmbedding_open

def squareToSphere : C(I × I,Cut.Sphere) :=
  ⟨onePointCollapse squareEmbedding,onePointCollapse_continuous squareEmbedding_open⟩

theorem squareToSphere_coe (x y : ℝ) :
    squareToSphere (intervalEmbedding x,intervalEmbedding y)=((x,y):Cut.Sphere) :=
  onePointCollapse_coe squareEmbedding_open.injective (x,y)

theorem squareToSphere_boundary (s t : I) (h : s=0 ∨ s=1 ∨ t=0 ∨ t=1) :
    squareToSphere (s,t)=OnePoint.infty := by
  apply onePointCollapse_notMem
  rintro ⟨⟨x,y⟩,he⟩
  change (intervalEmbedding x,intervalEmbedding y)=(s,t) at he
  have hs : s∈interiorInterval := by
    rw [← intervalEmbedding_range]
    exact ⟨x,congrArg Prod.fst he⟩
  have ht : t∈interiorInterval := by
    rw [← intervalEmbedding_range]
    exact ⟨y,congrArg Prod.snd he⟩
  change (0:ℝ)<(s:ℝ) ∧ (s:ℝ)<1 at hs
  change (0:ℝ)<(t:ℝ) ∧ (t:ℝ)<1 at ht
  rcases h with h|h|h|h <;> subst_vars <;> simp at hs ht

def clippedInterval (l u : ℝ) (_h : l≤u) (t : I) : interiorInterval :=
  ⟨max (intervalEmbedding l) (min (intervalEmbedding u) t),by
    have hl := (intervalInteriorHomeo l).property
    have hu := (intervalInteriorHomeo u).property
    change 0 < max (intervalEmbedding l : ℝ) (min (intervalEmbedding u : ℝ) (t:ℝ)) ∧
      max (intervalEmbedding l : ℝ) (min (intervalEmbedding u : ℝ) (t:ℝ)) < 1
    exact ⟨hl.1.trans_le (le_max_left _ _),max_lt hl.2 ((min_le_left _ _).trans_lt hu.2)⟩⟩

def clippedCoordinate (l u : ℝ) (h : l≤u) (t : I) : ℝ :=
  intervalInteriorHomeo.symm (clippedInterval l u h t)

theorem clippedCoordinate_continuous (l u : ℝ) (h : l≤u) :
    Continuous (clippedCoordinate l u h) := by
  apply intervalInteriorHomeo.continuous_invFun.comp
  apply Continuous.subtype_mk
  exact continuous_const.max (continuous_const.min continuous_id)

theorem clippedCoordinate_zero (l u : ℝ) (h : l≤u) :
    clippedCoordinate l u h 0=l := by
  unfold clippedCoordinate
  have h' : clippedInterval l u h 0=intervalInteriorHomeo l := by
    apply Subtype.ext
    change max (intervalEmbedding l) (min (intervalEmbedding u) 0)=intervalEmbedding l
    rw [min_eq_right (show (0:I) ≤ intervalEmbedding _ from (intervalEmbedding _).property.1),max_eq_left (show (0:I) ≤ intervalEmbedding _ from (intervalEmbedding _).property.1)]
  rw [h',intervalInteriorHomeo.symm_apply_apply]

theorem clippedCoordinate_one (l u : ℝ) (h : l≤u) :
    clippedCoordinate l u h 1=u := by
  unfold clippedCoordinate
  have h' : clippedInterval l u h 1=intervalInteriorHomeo u := by
    apply Subtype.ext
    change max (intervalEmbedding l) (min (intervalEmbedding u) 1)=intervalEmbedding u
    rw [min_eq_left (show intervalEmbedding _ ≤ (1:I) from (intervalEmbedding _).property.2),max_eq_right (intervalEmbedding_mono.monotone h)]
  rw [h',intervalInteriorHomeo.symm_apply_apply]

theorem clippedCoordinate_embed (l u : ℝ) (h : l≤u) (x : ℝ) :
    clippedCoordinate l u h (intervalEmbedding x)=max l (min u x) := by
  unfold clippedCoordinate
  have h' : clippedInterval l u h (intervalEmbedding x)=intervalInteriorHomeo (max l (min u x)) := by
    apply Subtype.ext
    change max (intervalEmbedding l) (min (intervalEmbedding u) (intervalEmbedding x))=_
    change max (intervalEmbedding l) (min (intervalEmbedding u) (intervalEmbedding x))=intervalEmbedding (max l (min u x))
    rw [intervalEmbedding_mono.monotone.map_max,intervalEmbedding_mono.monotone.map_min]
  rw [h',intervalInteriorHomeo.symm_apply_apply]


theorem clippedCoordinate_range (l u : ℝ) (h : l≤u) (t : I) :
    l ≤ clippedCoordinate l u h t ∧ clippedCoordinate l u h t ≤ u := by
  have hc : intervalEmbedding (clippedCoordinate l u h t) = (clippedInterval l u h t).val :=
    congrArg Subtype.val (intervalInteriorHomeo.apply_symm_apply _)
  rw [← intervalEmbedding_mono.le_iff_le, ← intervalEmbedding_mono.le_iff_le,hc]
  exact ⟨le_max_left _ _,max_le (intervalEmbedding_mono.monotone h) (min_le_left _ _)⟩

theorem loop_clipped (x : ℝ) : Cut.loop (max (-1) (min 1 x))=Cut.loop x := by
  by_cases hl : x≤-1
  · rw [max_eq_left ((min_le_right _ _).trans hl),Cut.loop_of_le hl,Cut.loop_of_le le_rfl]
  · by_cases hu : 1≤x
    · rw [min_eq_left hu,max_eq_right (by norm_num),Cut.loop_of_ge hu,Cut.loop_of_ge le_rfl]
    · rw [min_eq_right (le_of_not_ge hu),max_eq_right (le_of_not_ge hl)]

theorem chi_clipped {δ : ℝ} (hδ : 0<δ) (x : ℝ) :
    Cut.chi δ (max (-δ) (min δ x))=Cut.chi δ x := by
  by_cases hl : x≤-δ
  · rw [max_eq_left ((min_le_right _ _).trans hl),Cut.chi_of_le hδ hl,Cut.chi_of_le hδ le_rfl]
  · by_cases hu : δ≤x
    · rw [min_eq_left hu,max_eq_right (by linarith),Cut.chi_of_ge hδ hu,Cut.chi_of_ge hδ le_rfl]
    · rw [min_eq_right (le_of_not_ge hu),max_eq_right (le_of_not_ge hl)]

def squareX : I → ℝ := clippedCoordinate (-1) 1 (by norm_num)

def squareY {δ : ℝ} (hδ : 0<δ) : I → ℝ := clippedCoordinate (-δ) δ (by linarith)

theorem squareX_continuous : Continuous squareX := clippedCoordinate_continuous _ _ _

theorem squareY_continuous {δ : ℝ} (hδ : 0<δ) : Continuous (squareY hδ) :=
  clippedCoordinate_continuous _ _ _

@[simp] theorem squareX_zero : squareX 0 = -1 := clippedCoordinate_zero _ _ _

@[simp] theorem squareX_one : squareX 1 = 1 := clippedCoordinate_one _ _ _

@[simp] theorem squareY_zero {δ : ℝ} (hδ : 0<δ) : squareY hδ 0 = -δ :=
  clippedCoordinate_zero _ _ _

@[simp] theorem squareY_one {δ : ℝ} (hδ : 0<δ) : squareY hδ 1 = δ :=
  clippedCoordinate_one _ _ _

theorem scalarLine_pullback {δ : ℝ} (hδ : 0<δ) (s t : I) :
    Cut.scalarLineAt δ (squareToSphere (s,t))=Cut.scalarLine δ (squareX s) (squareY hδ t) := by
  by_cases hs : s∈interiorInterval
  · by_cases ht : t∈interiorInterval
    · obtain ⟨x,rfl⟩ := (show s∈Set.range intervalEmbedding by rwa [intervalEmbedding_range])
      obtain ⟨y,rfl⟩ := (show t∈Set.range intervalEmbedding by rwa [intervalEmbedding_range])
      rw [squareToSphere_coe]
      change Cut.scalarLine δ x y = _
      unfold squareX squareY
      rw [clippedCoordinate_embed,clippedCoordinate_embed]
      simp only [Cut.scalarLine,loop_clipped,chi_clipped hδ]
    · have ht' : t=0 ∨ t=1 := by
        change ¬ ((0:ℝ)<(t:ℝ) ∧ (t:ℝ)<1) at ht
        by_cases hz : (t:ℝ)=0
        · exact Or.inl (Subtype.ext hz)
        · exact Or.inr (Subtype.ext (le_antisymm t.property.2 (by by_contra! hn; exact ht ⟨lt_of_le_of_ne t.property.1 (Ne.symm hz),hn⟩)))
      rw [squareToSphere_boundary s t (Or.inr (Or.inr ht'))]
      change Column.third ℂ = _
      symm
      apply Cut.scalarLine_of_chi
      rcases ht' with rfl|rfl
      · exact Or.inr (by rw [squareY_zero,Cut.chi_of_le hδ le_rfl])
      · exact Or.inl (by rw [squareY_one,Cut.chi_of_ge hδ le_rfl])
  · have hs' : s=0 ∨ s=1 := by
      change ¬ ((0:ℝ)<(s:ℝ) ∧ (s:ℝ)<1) at hs
      by_cases hz : (s:ℝ)=0
      · exact Or.inl (Subtype.ext hz)
      · exact Or.inr (Subtype.ext (le_antisymm s.property.2 (by by_contra! hn; exact hs ⟨lt_of_le_of_ne s.property.1 (Ne.symm hz),hn⟩)))
    rw [squareToSphere_boundary s t (hs'.elim Or.inl (Or.inr ∘ Or.inl))]
    change Column.third ℂ = _
    symm
    apply Cut.scalarLine_outside_x
    rcases hs' with rfl|rfl <;> simp

def squareArgument {δ : ℝ} (hδ : 0<δ) (s t : I) : ℂ :=
  1+(Cut.chi δ (squareY hδ t):ℂ)*(Cut.loop (squareX s)-1)

theorem squareArgument_continuous {δ : ℝ} (hδ : 0<δ) :
    Continuous (fun st : I × I => squareArgument hδ st.1 st.2) := by
  exact continuous_const.add
    (((Complex.continuous_ofReal.comp (Cut.continuous_chi.comp (squareY_continuous hδ))).comp continuous_snd).mul
      (((Cut.continuous_loop.comp squareX_continuous).comp continuous_fst).sub continuous_const))

@[simp] theorem squareArgument_bottom {δ : ℝ} (hδ : 0<δ) (s : I) :
    squareArgument hδ s 0=Cut.loop (squareX s) := by
  simp [squareArgument,Cut.chi_of_le hδ le_rfl]

@[simp] theorem squareArgument_top {δ : ℝ} (hδ : 0<δ) (s : I) :
    squareArgument hδ s 1=1 := by
  simp [squareArgument,Cut.chi_of_ge hδ le_rfl]

@[simp] theorem squareArgument_left {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareArgument hδ 0 t=1 := by
  simp [squareArgument,Cut.loop_of_le (x := -1) le_rfl]

@[simp] theorem squareArgument_right {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareArgument hδ 1 t=1 := by
  simp [squareArgument,Cut.loop_of_ge (x := 1) le_rfl]

theorem scalarLine_pullback_col {δ : ℝ} (hδ : 0<δ) (s t : I) :
    Cut.scalarLineAt δ (squareToSphere (s,t))=
      Column.proj (squareArgument hδ s t) (star (squareArgument hδ s t)) := by
  rw [scalarLine_pullback]
  rfl

end Novikov.BottIndex
