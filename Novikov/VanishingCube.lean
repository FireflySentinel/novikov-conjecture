module

public import Novikov.BottCoordinateReduction
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.LocallyFinite

@[expose] public section

noncomputable section

open scoped Classical
open Set Filter Topology Metric

namespace Novikov.Cut

section Collapse

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

def collapseEmbedding (e : X → Y) (y : Y) : OnePoint X :=
  if h : y ∈ Set.range e then ((Classical.choose h : X) : OnePoint X) else OnePoint.infty

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem collapseEmbedding_image {e : X → Y} (he : Function.Injective e) (x : X) :
    collapseEmbedding e (e x) = (x : OnePoint X) := by
  unfold collapseEmbedding
  rw [dite_eq_left (Set.mem_range_self x)]
  exact congrArg (fun a : X => (a : OnePoint X)) (he (Classical.choose_spec (Set.mem_range_self x)))

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem collapseEmbedding_outside {e : X → Y} {y : Y} (hy : y ∉ Set.range e) :
    collapseEmbedding e y = OnePoint.infty := by simp [collapseEmbedding,hy]

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
theorem collapseEmbedding_preimage {e : X → Y} (he : Function.Injective e)
    {U : Set (OnePoint X)} (hU : OnePoint.infty ∉ U) :
    collapseEmbedding e ⁻¹' U = e '' ((fun x : X => (x : OnePoint X)) ⁻¹' U) := by
  ext y
  constructor
  · intro hy
    by_cases hy' : y ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hy'
      exact ⟨x,by simpa [collapseEmbedding_image he] using hy,rfl⟩
    · exact (hU (by simpa [collapseEmbedding_outside hy'] using hy)).elim
  · rintro ⟨x,hx,rfl⟩
    simpa [collapseEmbedding_image he] using hx

theorem collapseEmbedding_continuous {e : X → Y} (he : IsOpenEmbedding e) :
    Continuous (collapseEmbedding e) := by
  apply continuous_def.mpr
  intro U hU
  by_cases h : OnePoint.infty ∈ U
  · have hc := (OnePoint.isOpen_iff_of_mem h).mp hU
    rw [← isClosed_compl_iff,← Set.preimage_compl,collapseEmbedding_preimage he.injective (by simpa using h)]
    exact (hc.2.image he.continuous).isClosed
  · rw [collapseEmbedding_preimage he.injective h]
    exact he.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem h).mp hU)

end Collapse

def realShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x-a
  invFun x := x+a
  left_inv _ := sub_add_cancel _ _
  right_inv _ := add_sub_cancel_right _ _
  continuous_toFun := continuous_id.sub continuous_const
  continuous_invFun := continuous_id.add continuous_const

def realCompression (a : ℝ) (x : ℝ) : ℝ :=
  (orderIsoIooNegOneOne ℝ (x-a) : ℝ)

theorem realCompression_openEmbedding (a : ℝ) : IsOpenEmbedding (realCompression a) :=
  isOpen_Ioo.isOpenEmbedding_subtypeVal.comp ((orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding.comp
    (realShift a).isOpenEmbedding)

theorem realCompression_range (a : ℝ) : Set.range (realCompression a)=Set.Ioo (-1:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact (orderIsoIooNegOneOne ℝ (y-a)).property
  · intro hx
    refine ⟨(orderIsoIooNegOneOne ℝ).symm ⟨x,hx⟩+a,?_⟩
    simp [realCompression]

theorem realCompression_strictMono (a : ℝ) : StrictMono (realCompression a) := by
  intro x y h
  exact (orderIsoIooNegOneOne ℝ).strictMono (sub_lt_sub_right h a)

def planeCompression (a : ℝ) : ℝ×ℝ→ℝ×ℝ := Prod.map (realCompression 0) (realCompression a)

theorem planeCompression_openEmbedding (a : ℝ) : IsOpenEmbedding (planeCompression a) :=
  (realCompression_openEmbedding 0).prodMap (realCompression_openEmbedding a)

theorem planeCompression_range (a : ℝ) : Set.range (planeCompression a)=Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1 := by
  rw [planeCompression,Set.range_prodMap,realCompression_range,realCompression_range]

def sphereSquare (a : ℝ) : ℝ×ℝ→Sphere := collapseEmbedding (planeCompression a)

theorem sphereSquare_continuous (a : ℝ) : Continuous (sphereSquare a) :=
  collapseEmbedding_continuous (planeCompression_openEmbedding a)

theorem sphereSquare_compression (a : ℝ) (x : ℝ×ℝ) :
    sphereSquare a (planeCompression a x) = (x : Sphere) :=
  collapseEmbedding_image (planeCompression_openEmbedding a).injective x

theorem sphereSquare_infty (a : ℝ) {x : ℝ×ℝ} :
    sphereSquare a x = OnePoint.infty ↔ x ∉ Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1 := by
  rw [← planeCompression_range a]
  constructor
  · intro he hx
    obtain ⟨w,rfl⟩ := hx
    rw [sphereSquare_compression] at he
    exact OnePoint.coe_ne_infty _ he
  · exact collapseEmbedding_outside

theorem sphereSquare_coe_iff (a : ℝ) (x w : ℝ×ℝ) :
    sphereSquare a x = (w : Sphere) ↔ x = planeCompression a w := by
  constructor
  · intro h
    by_contra h'
    by_cases hx : x∈Set.range (planeCompression a)
    · obtain ⟨v,rfl⟩ := hx
      rw [sphereSquare_compression] at h
      exact h' (congrArg (planeCompression a) (OnePoint.coe_injective h))
    · rw [show sphereSquare a x = OnePoint.infty from collapseEmbedding_outside hx] at h
      exact OnePoint.coe_ne_infty _ h.symm
  · rintro rfl
    exact sphereSquare_compression a w

theorem sphereSquare_closed_surjective (a : ℝ) :
    sphereSquare a '' (Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1)=Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  cases x using OnePoint.rec with
  | coe x =>
    refine ⟨planeCompression a x,?_ ,sphereSquare_compression a x⟩
    have h : planeCompression a x ∈ Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1 := by
      rw [← planeCompression_range a]
      exact Set.mem_range_self _
    exact ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩
  | infty =>
    refine ⟨(1,1),by norm_num,(sphereSquare_infty a).mpr ?_⟩
    norm_num

def squareDomain := Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1

def squareBoundaryCollapse (a : ℝ) : squareDomain→Sphere := fun x=>sphereSquare a x.val

theorem squareBoundaryCollapse_quotient (a : ℝ) : IsQuotientMap (squareBoundaryCollapse a) := by
  let _ : CompactSpace squareDomain := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  refine IsQuotientMap.of_surjective_continuous ?_ ((sphereSquare_continuous a).comp continuous_subtype_val)
  intro x
  have h : x∈sphereSquare a '' squareDomain := by rw [squareDomain,sphereSquare_closed_surjective]; exact Set.mem_univ _
  obtain ⟨w,hw,he⟩ := h
  exact ⟨⟨w,hw⟩,he⟩

theorem squareBoundaryCollapse_fiber (a : ℝ) (x y : squareDomain) :
    squareBoundaryCollapse a x=squareBoundaryCollapse a y ↔
    x=y ∨ (x.val∉Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1 ∧
      y.val∉Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1) := by
  constructor
  · intro h
    by_cases hx : x.val∈Set.Ioo (-1:ℝ) 1 ×ˢ Set.Ioo (-1:ℝ) 1
    · rw [← planeCompression_range a] at hx
      obtain ⟨w,hw⟩ := hx
      have he : squareBoundaryCollapse a x=↑w := (sphereSquare_coe_iff a _ _).mpr hw.symm
      have hy : y.val=planeCompression a w := (sphereSquare_coe_iff a _ _).mp (h.symm.trans he)
      exact Or.inl (Subtype.ext (hw.symm.trans hy.symm))
    · exact Or.inr ⟨hx,(sphereSquare_infty a).mp (h.symm.trans ((sphereSquare_infty a).mpr hx))⟩
  · rintro (rfl|⟨hx,hy⟩)
    · rfl
    · exact ((sphereSquare_infty a).mpr hx).trans ((sphereSquare_infty a).mpr hy).symm

section Radial

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Cube (ι : Type*) [Fintype ι] := Metric.closedBall (0 : ι → ℝ) 1
abbrev CubeBoundary (ι : Type*) [Fintype ι] := Metric.sphere (0 : ι → ℝ) 1
abbrev CubeInterior (ι : Type*) [Fintype ι] := Metric.ball (0 : ι → ℝ) 1

def cubeRadial (x : ι→ℝ) (hx : x≠0) : CubeBoundary ι :=
  ⟨‖x‖⁻¹ • x,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

def extendRadial (f : C(CubeBoundary ι,E)) (x : ι→ℝ) : E :=
  if h : x=0 then 0 else ‖x‖ • f (cubeRadial x h)

theorem extendRadial_boundary (f : C(CubeBoundary ι,E)) (x : CubeBoundary ι) :
    extendRadial f x = f x := by
  have hx : ‖(x : ι→ℝ)‖=1 := by simp
  have hn : (x : ι→ℝ)≠0 := by intro h; simp [h] at hx
  rw [extendRadial,dite_eq_right hn,hx,one_smul]
  congr 1
  apply Subtype.ext
  simp [cubeRadial,hx]

theorem extendRadial_continuous (f : C(CubeBoundary ι,E)) : Continuous (extendRadial f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    let _ : CompactSpace (CubeBoundary ι) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨C,hC⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
    have hn (x : ι→ℝ) : ‖extendRadial f x‖≤‖x‖*max C 0 := by
      by_cases h : x=0
      · simp [h,extendRadial]
      · rw [extendRadial,dite_eq_right h,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((hC _ ⟨cubeRadial x h,rfl⟩).trans (le_max_left _ _)) (norm_nonneg _)
    change Tendsto (extendRadial f) (𝓝 0) (𝓝 (extendRadial f 0))
    rw [show extendRadial f 0=0 by simp [extendRadial]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Continuous fun x : ι→ℝ => ‖x‖*max C 0 := continuous_norm.mul continuous_const
    exact squeeze_zero (fun _=>norm_nonneg _) hn (by simpa using hlim.tendsto 0)
  · have h : ∀ᶠ y in 𝓝 x, y≠0 := IsOpen.mem_nhds isOpen_compl_singleton hx
    let u := fun y : ι→ℝ => ‖y‖⁻¹ • y
    have hu : ContinuousAt u x := (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuous_id.continuousAt
    let D := {y : ι→ℝ | y≠0}
    have hD : IsOpen D := isOpen_compl_singleton
    let U : D → CubeBoundary ι := fun y=>cubeRadial y y.property
    have hU : ContinuousAt U ⟨x,hx⟩ := by
      have hu' : ContinuousAt u (↑(⟨x,hx⟩:D)) := hu
      exact (hu'.comp continuousAt_subtype_val).codRestrict _
    have hcont := (continuous_norm.comp continuous_subtype_val).continuousAt.smul (f.continuous.continuousAt.comp hU)
    have he : ContinuousAt (fun y : D => extendRadial f y.val) ⟨x,hx⟩ := by
      convert hcont using 1
      funext y
      have hy : y.val≠0 := y.property
      simp [extendRadial,hy,U]
    exact (hD.isOpenEmbedding_subtypeVal.continuousAt_iff (g:=extendRadial f) (x:=⟨x,hx⟩)).mp he

end Radial

end Novikov.Cut
