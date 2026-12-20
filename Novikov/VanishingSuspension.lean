module

public import Novikov.VanishingCube

@[expose] public section

noncomputable section

open scoped Classical
open Set Filter Topology Metric

namespace Novikov.Cut

variable {ι : Type*} [Fintype ι]

def openCubeInclusion : CubeInterior ι→Cube ι := Set.inclusion Metric.ball_subset_closedBall

theorem openCubeInclusion_open : IsOpenEmbedding (openCubeInclusion (ι:=ι)) :=
  IsOpenEmbedding.inclusion Metric.ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)

def cubeCollapse : Cube ι→OnePoint (CubeInterior ι) := collapseEmbedding openCubeInclusion

theorem cubeCollapse_continuous : Continuous (cubeCollapse (ι:=ι)) := collapseEmbedding_continuous openCubeInclusion_open

theorem cubeCollapse_interior (x : CubeInterior ι) : cubeCollapse (openCubeInclusion x)=↑x :=
  collapseEmbedding_image openCubeInclusion_open.injective x

theorem cubeCollapse_boundary (x : Cube ι) (hx : ‖x.val‖=1) : cubeCollapse x=OnePoint.infty := by
  apply collapseEmbedding_outside
  rintro ⟨y,hy⟩
  have hnorm : ‖y.val‖<1 := by have h : dist y.val 0 < (1:ℝ) := y.property; rwa [dist_zero_right] at h
  have h := congrArg (fun a : Cube ι=>a.val) hy
  rw [show y.val=x.val from h,hx] at hnorm
  exact lt_irrefl _ hnorm

theorem cubeCollapse_surjective [Nonempty ι] : Function.Surjective (cubeCollapse (ι:=ι)) := by
  intro y
  cases y using OnePoint.rec with
  | coe y => exact ⟨openCubeInclusion y,cubeCollapse_interior y⟩
  | infty =>
    let x : Cube ι := ⟨fun _=>1,by rw [Metric.mem_closedBall,dist_zero_right,pi_norm_const]; norm_num⟩
    refine ⟨x,cubeCollapse_boundary x ?_⟩
    change ‖(fun _ : ι=>1:ι→ℝ)‖=1
    rw [pi_norm_const]
    norm_num

def cubeCollapseMap : C(Cube ι,OnePoint (CubeInterior ι)) := ⟨cubeCollapse,cubeCollapse_continuous⟩

theorem cubeCollapse_quotient [Nonempty ι] : IsQuotientMap (cubeCollapseMap (ι:=ι) : _→_) := by
  let _ : CompactSpace (Cube ι) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : LocallyCompactSpace (CubeInterior ι) :=
    (isOpen_ball.isOpenEmbedding_subtypeVal : IsOpenEmbedding (Subtype.val : CubeInterior ι→(ι→ℝ))).locallyCompactSpace
  exact IsQuotientMap.of_surjective_continuous cubeCollapse_surjective cubeCollapse_continuous

def cubeCompress (x : ι→ℝ) : CubeInterior ι := ⟨fun j=>realCompression 0 (x j),by
  rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]
  intro j
  apply abs_lt.mpr
  change realCompression 0 (x j)∈Set.Ioo (-1:ℝ) 1
  rw [← realCompression_range 0]
  exact Set.mem_range_self _⟩

def cubeExpand (x : CubeInterior ι) (j : ι) : ℝ := (orderIsoIooNegOneOne ℝ).symm ⟨x.val j,by
  have h : ‖x.val‖<1 := by have h : dist x.val 0 < (1:ℝ) := x.property; rwa [dist_zero_right] at h
  exact abs_lt.mp ((norm_le_pi_norm x.val j).trans_lt h)⟩

theorem cubeExpand_compress (x : ι→ℝ) : cubeExpand (cubeCompress x)=x := by
  funext j
  simp [cubeExpand,cubeCompress,realCompression]

theorem cubeCompress_expand (x : CubeInterior ι) : cubeCompress (cubeExpand x)=x := by
  apply Subtype.ext
  funext j
  simp [cubeCompress,cubeExpand,realCompression]

theorem cubeCompress_continuous : Continuous (cubeCompress (ι:=ι)) :=
  (continuous_pi fun j=>(realCompression_openEmbedding 0).continuous.comp (continuous_apply j)).subtype_mk _

theorem cubeExpand_continuous : Continuous (cubeExpand (ι:=ι)) := by
  apply continuous_pi
  intro j
  exact (orderIsoIooNegOneOne ℝ).toHomeomorph.symm.continuous.comp
    (((continuous_apply j).comp continuous_subtype_val).subtype_mk _)

def cubeInteriorHomeomorph : (ι→ℝ) ≃ₜ CubeInterior ι where
  toFun := cubeCompress
  invFun := cubeExpand
  left_inv := cubeExpand_compress
  right_inv := cubeCompress_expand
  continuous_toFun := cubeCompress_continuous
  continuous_invFun := cubeExpand_continuous

section Algebra

variable {Y E : Type*} [TopologicalSpace Y] [TopologicalSpace E] [NonUnitalRing E] [IsTopologicalRing E]
  [StarRing E] [ContinuousStar E] [Module ℂ E] [ContinuousSMul ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] [StarModule ℂ E]

def vanishingFunctions (Z : Set Y) : NonUnitalStarSubalgebra ℂ C(Y,E) where
  carrier := {f | ∀ x ∈ Z, f x=0}
  zero_mem' := by intro x hx; rfl
  add_mem' := by intro f g hf hg x hx; change f x+g x=0; rw [hf x hx,hg x hx,add_zero]
  mul_mem' := by intro f g hf hg x hx; change f x*g x=0; rw [hf x hx,zero_mul]
  smul_mem' := by intro c f hf x hx; change c • f x=0; rw [hf x hx,smul_zero]
  star_mem' := by intro f hf x hx; change star (f x)=0; rw [hf x hx,star_zero]

abbrev cubeVanishing (ι : Type*) [Fintype ι] (E : Type*) [TopologicalSpace E] [NonUnitalRing E]
    [IsTopologicalRing E] [StarRing E] [ContinuousStar E] [Module ℂ E] [ContinuousSMul ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] :=
  vanishingFunctions (E:=E) ({x : Cube ι | ‖x.val‖=1} : Set (Cube ι))

abbrev onePointVanishing (Y : Type*) [TopologicalSpace Y] (E : Type*) [TopologicalSpace E]
    [NonUnitalRing E] [IsTopologicalRing E] [StarRing E] [ContinuousStar E] [Module ℂ E] [ContinuousSMul ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] :=
  vanishingFunctions (E:=E) ({OnePoint.infty} : Set (OnePoint Y))

theorem cubeCollapse_factor (a : cubeVanishing ι E) : Function.FactorsThrough a.val (cubeCollapseMap (ι:=ι)) := by
  intro x y h
  have hnormX : ‖x.val‖≤1 := by have h : dist x.val 0 ≤ (1:ℝ) := x.property; rwa [dist_zero_right] at h
  have hnormY : ‖y.val‖≤1 := by have h : dist y.val 0 ≤ (1:ℝ) := y.property; rwa [dist_zero_right] at h
  rcases lt_or_eq_of_le hnormX with hx|hx <;> rcases lt_or_eq_of_le hnormY with hy|hy
  · let u : CubeInterior ι := ⟨x.val,by simpa [Metric.mem_ball,dist_zero_right] using hx⟩
    let v : CubeInterior ι := ⟨y.val,by simpa [Metric.mem_ball,dist_zero_right] using hy⟩
    change cubeCollapse (openCubeInclusion u)=cubeCollapse (openCubeInclusion v) at h
    rw [cubeCollapse_interior,cubeCollapse_interior] at h
    exact congrArg a.val (Subtype.ext (congrArg (fun a : CubeInterior ι=>a.val) (OnePoint.coe_injective h)))
  · let u : CubeInterior ι := ⟨x.val,by simpa [Metric.mem_ball,dist_zero_right] using hx⟩
    change cubeCollapse (openCubeInclusion u)=cubeCollapse y at h
    rw [cubeCollapse_interior,cubeCollapse_boundary y hy] at h
    exact (OnePoint.coe_ne_infty _ h).elim
  · let v : CubeInterior ι := ⟨y.val,by simpa [Metric.mem_ball,dist_zero_right] using hy⟩
    change cubeCollapse x=cubeCollapse (openCubeInclusion v) at h
    rw [cubeCollapse_boundary x hx,cubeCollapse_interior] at h
    exact (OnePoint.coe_ne_infty _ h.symm).elim
  · rw [a.property x hx,a.property y hy]

def cubeVanishingLift [Nonempty ι] (a : cubeVanishing ι E) : onePointVanishing (CubeInterior ι) E := by
  let f := (cubeCollapse_quotient (ι:=ι)).lift a.val (cubeCollapse_factor a)
  refine ⟨f,?_⟩
  intro y hy
  have he : y=OnePoint.infty := hy
  subst y
  let x : Cube ι := ⟨fun _=>1,by rw [Metric.mem_closedBall,dist_zero_right,pi_norm_const]; norm_num⟩
  have hx : ‖x.val‖=1 := by change ‖(fun _ : ι=>1:ι→ℝ)‖=1; rw [pi_norm_const]; norm_num
  have H := DFunLike.congr_fun ((cubeCollapse_quotient (ι:=ι)).lift_comp a.val (cubeCollapse_factor a)) x
  change f (cubeCollapse x)=a.val x at H
  rw [cubeCollapse_boundary x hx,a.property x hx] at H
  exact H

def cubeVanishingPull (a : onePointVanishing (CubeInterior ι) E) : cubeVanishing ι E :=
  ⟨a.val.comp cubeCollapseMap,fun x hx=>by
    change a.val (cubeCollapse x)=0
    rw [cubeCollapse_boundary x hx]
    exact a.property _ rfl⟩

theorem cubeVanishingPull_lift [Nonempty ι] (a : cubeVanishing ι E) :
    cubeVanishingPull (cubeVanishingLift a)=a := by
  apply Subtype.ext
  exact (cubeCollapse_quotient (ι:=ι)).lift_comp a.val (cubeCollapse_factor a)

theorem cubeVanishingLift_pull [Nonempty ι] (a : onePointVanishing (CubeInterior ι) E) :
    cubeVanishingLift (cubeVanishingPull a)=a := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  obtain ⟨x,rfl⟩ := cubeCollapse_surjective (ι:=ι) y
  exact congrArg (fun b : cubeVanishing ι E => b.val x) (cubeVanishingPull_lift (cubeVanishingPull a))

def cubeVanishingEquiv [Nonempty ι] : cubeVanishing ι E ≃⋆ₐ[ℂ] onePointVanishing (CubeInterior ι) E where
  toFun := cubeVanishingLift
  invFun := cubeVanishingPull
  left_inv := cubeVanishingPull_lift
  right_inv := cubeVanishingLift_pull
  map_add' a b := by
    apply Subtype.ext; apply ContinuousMap.ext; intro y
    obtain ⟨x,rfl⟩ := cubeCollapse_surjective (ι:=ι) y
    exact congrArg (fun c : cubeVanishing ι E => c.val x) (cubeVanishingPull_lift (a+b)) |>.trans
      (congrArg₂ (·+·) (congrArg (fun c : cubeVanishing ι E=>c.val x) (cubeVanishingPull_lift a)).symm
        (congrArg (fun c : cubeVanishing ι E=>c.val x) (cubeVanishingPull_lift b)).symm)
  map_mul' a b := by
    apply Subtype.ext; apply ContinuousMap.ext; intro y
    obtain ⟨x,rfl⟩ := cubeCollapse_surjective (ι:=ι) y
    exact congrArg (fun c : cubeVanishing ι E => c.val x) (cubeVanishingPull_lift (a*b)) |>.trans
      (congrArg₂ (·*·) (congrArg (fun c : cubeVanishing ι E=>c.val x) (cubeVanishingPull_lift a)).symm
        (congrArg (fun c : cubeVanishing ι E=>c.val x) (cubeVanishingPull_lift b)).symm)
  map_smul' c a := by
    apply Subtype.ext; apply ContinuousMap.ext; intro y
    obtain ⟨x,rfl⟩ := cubeCollapse_surjective (ι:=ι) y
    exact congrArg (fun b : cubeVanishing ι E => b.val x) (cubeVanishingPull_lift (c•a)) |>.trans
      (congrArg (c•·) (congrArg (fun b : cubeVanishing ι E=>b.val x) (cubeVanishingPull_lift a)).symm)
  map_star' a := by
    apply Subtype.ext; apply ContinuousMap.ext; intro y
    obtain ⟨x,rfl⟩ := cubeCollapse_surjective (ι:=ι) y
    exact congrArg (fun c : cubeVanishing ι E => c.val x) (cubeVanishingPull_lift (star a)) |>.trans
      (congrArg star (congrArg (fun c : cubeVanishing ι E=>c.val x) (cubeVanishingPull_lift a)).symm)

def onePointVanishingCongr {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) : onePointVanishing Z E ≃⋆ₐ[ℂ] onePointVanishing Y E where
  toFun a := ⟨a.val.comp ⟨e.onePointCongr,e.onePointCongr.continuous⟩,fun x hx=>by
    have he : x=OnePoint.infty := hx
    subst x
    exact a.property _ rfl⟩
  invFun a := ⟨a.val.comp ⟨e.onePointCongr.symm,e.onePointCongr.symm.continuous⟩,fun x hx=>by
    have he : x=OnePoint.infty := hx
    subst x
    exact a.property _ rfl⟩
  left_inv a := by apply Subtype.ext; ext x; change a.val (e.onePointCongr (e.onePointCongr.symm x))=a.val x; exact congrArg a.val (e.onePointCongr.apply_symm_apply x)
  right_inv a := by apply Subtype.ext; ext x; change a.val (e.onePointCongr.symm (e.onePointCongr x))=a.val x; exact congrArg a.val (e.onePointCongr.symm_apply_apply x)
  map_add' _ _ := by apply Subtype.ext; ext x; rfl
  map_mul' _ _ := by apply Subtype.ext; ext x; rfl
  map_smul' _ _ := by apply Subtype.ext; ext x; rfl
  map_star' _ := by apply Subtype.ext; ext x; rfl

def cubeRealSuspension [Nonempty ι] : cubeVanishing ι E ≃⋆ₐ[ℂ] onePointVanishing (ι→ℝ) E :=
  (cubeVanishingEquiv (ι:=ι) (E:=E)).trans (onePointVanishingCongr (E:=E) (cubeInteriorHomeomorph (ι:=ι)))

def valuedVanishing (S : NonUnitalStarSubalgebra ℂ E) (Z : Set Y) : NonUnitalStarSubalgebra ℂ C(Y,E) where
  carrier := {f | (∀ y, f y∈S) ∧ ∀ y∈Z, f y=0}
  zero_mem' := ⟨fun _=>S.zero_mem,fun _ _=>rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨fun y=>S.add_mem (ha.1 y) (hb.1 y),fun y hy=>by change a y+b y=0; rw [ha.2 y hy,hb.2 y hy,add_zero]⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨fun y=>S.mul_mem (ha.1 y) (hb.1 y),fun y hy=>by change a y*b y=0; rw [ha.2 y hy,zero_mul]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨fun y=>S.smul_mem c (ha.1 y),fun y hy=>by change c•a y=0; rw [ha.2 y hy,smul_zero]⟩
  star_mem' := by
    intro a ha
    exact ⟨fun y=>S.star_mem' (ha.1 y),fun y hy=>by change star (a y)=0; rw [ha.2 y hy,star_zero]⟩

def valuedVanishingEquiv (S : NonUnitalStarSubalgebra ℂ E) [ContinuousStar S] (Z : Set Y) :
    valuedVanishing S Z ≃⋆ₐ[ℂ] vanishingFunctions (E:=S) Z where
  toFun f := ⟨⟨fun x=>⟨f.val x,f.property.1 x⟩,f.val.continuous.subtype_mk _⟩,
    fun x hx=>Subtype.ext (f.property.2 x hx)⟩
  invFun f := ⟨⟨fun x=>(f.val x).val,continuous_subtype_val.comp f.val.continuous⟩,
    ⟨fun x=>(f.val x).property,fun x hx=>congrArg Subtype.val (f.property x hx)⟩⟩
  left_inv _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl
  right_inv _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl
  map_add' _ _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl
  map_mul' _ _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl
  map_star' _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl

end Algebra

end Novikov.Cut
