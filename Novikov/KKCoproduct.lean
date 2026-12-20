module

public import Novikov.KKFunctor
public import Novikov.ReducedWittStableContinuity
public import Bost.KK.Coproduct.Object
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public section

noncomputable section

open scoped Classical DirectSum ENNReal
open Bost Bost.KK Bost.KK.Coproduct Bost.LocallyCompact CategoryTheory Set Topology Filter

namespace Novikov.KK


universe u v

private theorem reducedMap_comp_apply_eq {A B D : Type*}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] D) (h : A →⋆ₙₐ[ℂ] D)
    (he : g.comp f = h) (x : ReducedRationalWitt A) :
    reducedRationalWittMap g (reducedRationalWittMap f x) = reducedRationalWittMap h x := by
  rw [← AddMonoidHom.comp_apply, ← reducedRationalWittMap_comp, he]

private theorem addSum_push {J P Q R : Type*} [Fintype J]
    [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid R] (W : P→+R) (F : Q→+R)
    (u : J→P) (v : J→Q) (x : Q) (hx : x=∑ j,v j)
    (h : ∀ j,W (u j)=F (v j)) :
    W (∑ j,u j)=F x := by
  rw [map_sum,hx,map_sum]
  exact Finset.sum_congr rfl fun j _ => h j

section PiDecomposition

variable {J : Type*} [Fintype J] (D : J→Type*)
  [∀ j,NonUnitalRing (D j)] [∀ j,StarRing (D j)] [∀ j,Module ℂ (D j)]
  [∀ j,IsScalarTower ℂ (D j) (D j)] [∀ j,SMulCommClass ℂ (D j) (D j)]
  [∀ j,StarModule ℂ (D j)]

theorem piWitt_decomposition (x : ReducedRationalWitt (∀ j,D j)) :
    x=∑ j, reducedRationalWittMap (piWittSingle D j)
      (reducedRationalWittMap (piWittEval D j) x) := by
  apply (reducedWittPiEquiv D).injective
  funext j
  change reducedRationalWittMap (piWittEval D j) x = reducedRationalWittMap (piWittEval D j) _
  rw [map_sum,Finset.sum_eq_single j]
  · rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,piWittEval_single,
      reducedRationalWittMap_id,AddMonoidHom.id_apply]
  · intro i _ hi
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,piWittEval_single_zero D hi.symm,
      reducedRationalWittMap_zero,AddMonoidHom.zero_apply]
  · simp

end PiDecomposition

variable {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] (X : ι→Obj.{u} ℂ G)

local notation "Z" => (Bost.KK.Coproduct.obj X : StarObj ℂ G)
local notation "CrossA" => (fun i => CrossedProduct (Bost.Statement.GAlgebra.action (Obj.alg (X i))))
local notation "CrossZ" => CrossedProduct (Bost.Statement.GAlgebra.action (Obj.alg (Bost.KK.Coproduct.obj X)))

def truncHom (s : Finset ι) : EquivHom Z Z where
  toHom :=
    { (c0CoefficientTruncate (𝕜:=ℂ) (A:=fun i=>(X i).alg.carrier) s) with
      map_star' a := by
        apply Subtype.ext
        apply lp.ext
        funext i
        change (if i∈s then star (a.val i) else 0)=star (if i∈s then a.val i else 0)
        by_cases hi : i∈s <;> simp [hi] }
  equivariant := c0CoefficientTruncate_equivariant (fun i=>(X i).alg.action) s

@[simp] theorem truncCross_apply (s : Finset ι) (a : CrossZ) (g : G) (i : ι) :
    (crossedMap (truncHom X s) a g).val i = if i∈s then (a g).val i else 0 := rfl

theorem truncCross_idem (s : Finset ι) (a : CrossZ) :
    crossedMap (truncHom X s) (crossedMap (truncHom X s) a) = crossedMap (truncHom X s) a := by
  apply CrossedProduct.ext
  intro g
  apply Subtype.ext
  apply lp.ext
  funext i
  simp only [truncCross_apply]
  by_cases hi : i∈s <;> simp [hi]

def stage (s : Finset ι) : NonUnitalStarSubalgebra ℂ CrossZ := (crossedMap (truncHom X s)).range

theorem stage_mem_iff (s : Finset ι) (a : CrossZ) :
    a∈stage X s ↔ crossedMap (truncHom X s) a=a := by
  constructor
  · rintro ⟨b,rfl⟩
    exact truncCross_idem X s b
  · intro h
    exact ⟨a,h⟩

theorem stage_closed (s : Finset ι) : IsClosed (stage X s : Set CrossZ) := by
  have h : Continuous (crossedMap (truncHom X s)) :=
    CrossedProduct.continuous_coefficientLinearMap (truncHom X s).toHom.toNonUnitalAlgHom
      (EquivHom.norm_le (truncHom X s))
  have he : (stage X s : Set CrossZ)={a | crossedMap (truncHom X s) a=a} :=
    Set.ext fun a=>stage_mem_iff X s a
  rw [he]
  exact isClosed_eq h continuous_id

theorem stage_mono : Monotone (stage X) := by
  intro s t h a ha
  apply (stage_mem_iff X t a).mpr
  obtain ⟨b,rfl⟩ := ha
  apply CrossedProduct.ext
  intro g
  apply Subtype.ext
  apply lp.ext
  funext i
  change (if i∈t then (if i∈s then (b g).val i else 0) else 0)=
    (if i∈s then (b g).val i else 0)
  by_cases hi : i∈s
  · simp [hi,h hi]
  · simp [hi]

theorem truncCross_single (s : Finset ι) (g : G) (a : (Bost.KK.Coproduct.obj X).alg.carrier) :
    crossedMap (truncHom X s) (CrossedProduct.single g a) =
      CrossedProduct.single g ((truncHom X s).toHom a) := by
  apply CrossedProduct.ext
  intro k
  change (truncHom X s).toHom (CrossedProduct.single (α:=(Bost.KK.Coproduct.obj X).alg.action) g a k) = _
  by_cases h : k=g
  · subst k; simp
  · simp only [CrossedProduct.single_apply_of_ne h,map_zero]

theorem stage_dense : Dense (⋃ s, (stage X s : Set CrossZ)) := by
  let U : Submodule ℂ CrossZ :=
    { carrier := ⋃ s, (stage X s : Set CrossZ)
      zero_mem' := Set.mem_iUnion.mpr ⟨∅,zero_mem _⟩
      add_mem' := by
        intro a b ha hb
        obtain ⟨s,hs⟩ := Set.mem_iUnion.mp ha
        obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hb
        exact Set.mem_iUnion.mpr ⟨s∪t,add_mem (stage_mono X Finset.subset_union_left hs)
          (stage_mono X Finset.subset_union_right ht)⟩
      smul_mem' := by
        intro c a ha
        obtain ⟨s,hs⟩ := Set.mem_iUnion.mp ha
        exact Set.mem_iUnion.mpr ⟨s,(stage X s).smul_mem c hs⟩ }
  let T := U.topologicalClosure
  have hs (g : G) (a : (Bost.KK.Coproduct.obj X).alg.carrier) : CrossedProduct.single (α:=(Bost.KK.Coproduct.obj X).alg.action) g a∈T := by
    have hd := dense_iUnion_c0CoefficientStage (𝕜:=ℂ) (A:=fun i=>(X i).alg.carrier) a
    apply closure_minimal _ (U.isClosed_topologicalClosure.preimage
      (CrossedProduct.singleₗ (α:=(Bost.KK.Coproduct.obj X).alg.action) g).continuous) hd
    intro b hb
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hb
    apply U.le_topologicalClosure
    refine Set.mem_iUnion.mpr ⟨s,?_⟩
    apply (stage_mem_iff X s _).mpr
    change crossedMap (truncHom X s) (CrossedProduct.single g b) = CrossedProduct.single g b
    rw [truncCross_single]
    exact congrArg (CrossedProduct.single g) (c0CoefficientTruncate_eq_self hs)
  intro a
  apply U.isClosed_topologicalClosure.mem_of_tendsto (CrossedProduct.hasSum_single a)
  exact Eventually.of_forall fun s=>T.sum_mem fun g _=>hs g (a g)

def coordIn (i : ι) : CrossA i →⋆ₙₐ[ℂ] CrossZ := crossedMap (ιHom X i)

def coordOut (i : ι) : CrossZ →⋆ₙₐ[ℂ] CrossA i := crossedMap (πHom X i)

theorem coordOutIn (i : ι) : (coordOut X i).comp (coordIn X i) = NonUnitalStarAlgHom.id ℂ (CrossA i) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  exact c0CoefficientEval_insert (𝕜:=ℂ) (A:=fun i=>(X i).alg.carrier) i (a g)

theorem coordOutIn_zero {i j : ι} (h : j≠i) :
    (coordOut X j).comp (coordIn X i) = 0 := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  exact c0CoefficientEval_insert_of_ne (𝕜:=ℂ) (A:=fun i=>(X i).alg.carrier) h (a g)

theorem coordIn_orthogonal {i j : ι} (h : i≠j) (a : CrossA i) (b : CrossA j) :
    coordIn X i a * coordIn X j b=0 := by
  apply CrossedProduct.ext
  intro g
  rw [CrossedProduct.mul_apply]
  have hzero (k : G) : coordIn X i a k * (Bost.KK.Coproduct.obj X).alg.action k (coordIn X j b (k⁻¹*g)) = 0 := by
    apply Subtype.ext
    apply lp.ext
    funext l
    change c0CoefficientEval (𝕜:=ℂ) (A:=fun q=>(X q).alg.carrier) l
      (c0CoefficientInsert i (a k)) * (X l).alg.action k
        (c0CoefficientEval (𝕜:=ℂ) (A:=fun q=>(X q).alg.carrier) l
          (c0CoefficientInsert j (b (k⁻¹*g))))=0
    by_cases hl : l=i
    · subst l; rw [c0CoefficientEval_insert_of_ne h,map_zero,mul_zero]
    · rw [c0CoefficientEval_insert_of_ne hl,zero_mul]
  rw [tsum_congr hzero,tsum_zero,CrossedProduct.zero_apply]

def stageEval (s : Finset ι) : CrossZ →⋆ₙₐ[ℂ] (∀ i : s,CrossA i.val) where
  toFun a i := coordOut X i.val a
  map_zero' := funext fun _i=>map_zero _
  map_add' _ _ := funext fun _i=>map_add _ _ _
  map_mul' _ _ := funext fun _i=>map_mul _ _ _
  map_smul' _ _ := funext fun _i=>map_smul _ _ _
  map_star' _ := funext fun _i=>map_star _ _

def stageSum (s : Finset ι) : (∀ i : s,CrossA i.val) →⋆ₙₐ[ℂ] CrossZ where
  toFun a := ∑ i : s,coordIn X i.val (a i)
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]
  map_star' a := by
    simp only [star_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact map_star (coordIn X i.val) (a i)
  map_mul' a b := by
    change (∑ i : s, coordIn X i.val (a i*b i)) =
      (∑ i : s,coordIn X i.val (a i)) * (∑ j : s,coordIn X j.val (b j))
    simp only [Finset.sum_mul,Finset.mul_sum,map_mul]
    apply Finset.sum_congr rfl
    intro i _
    symm
    rw [Finset.sum_eq_single i]
    · intro j _ h
      exact coordIn_orthogonal X (fun e=>h (Subtype.ext e)) _ _
    · simp

theorem stageSum_single (s : Finset ι) (i : s) :
    (stageSum X s).comp (piWittSingle (fun i : s=>CrossA i.val) i) = coordIn X i.val := by
  apply NonUnitalStarAlgHom.ext
  intro a
  change (∑ j : s,coordIn X j.val ((piWittSingle (fun k : s=>CrossA k.val) i a) j))=_
  rw [Finset.sum_eq_single i]
  · have h := DFunLike.congr_fun (piWittEval_single (fun k : s=>CrossA k.val) i) a
    exact congrArg (coordIn X i.val) h
  · intro j _ h
    have h₀ := DFunLike.congr_fun (piWittEval_single_zero (fun k : s=>CrossA k.val) h) a
    exact (congrArg (coordIn X j.val) h₀).trans (map_zero _)
  · simp

theorem stageSum_eval (s : Finset ι) :
    (stageSum X s).comp (stageEval X s) = crossedMap (truncHom X s) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro g
  have hs : (stageSum X s (stageEval X s a)) g =
      ∑ i : s, (coordIn X i.val (coordOut X i.val a)) g :=
    map_sum (CrossedProduct.eval g) _ _
  change (stageSum X s (stageEval X s a)) g = _
  rw [hs]
  change (∑ i : s, c0CoefficientInsert (𝕜:=ℂ) (A:=fun j=>(X j).alg.carrier) i.val
      (c0CoefficientEval i.val (a g))) = c0CoefficientTruncate s (a g)
  have he := c0CoefficientTruncate_eq_sum (𝕜:=ℂ) (A:=fun i=>(X i).alg.carrier) s (a g)
  exact (Finset.sum_attach s (fun i=>c0CoefficientInsert i (c0CoefficientEval i (a g)))).trans he.symm

def wittSum : (⨁ i, ReducedRationalWitt (CrossA i)) →+ ReducedRationalWitt CrossZ :=
  DirectSum.toAddMonoid fun i=>reducedRationalWittMap (coordIn X i)

theorem wittSum_coordinate (i : ι) :
    (reducedRationalWittMap (coordOut X i)).comp (wittSum X) =
      DFinsupp.evalAddMonoidHom (β:=fun j=>ReducedRationalWitt (CrossA j)) i := by
  apply DirectSum.addHom_ext
  intro j a
  change reducedRationalWittMap (coordOut X i) (wittSum X (DirectSum.of _ j a)) =
    DFinsupp.evalAddMonoidHom (β:=fun j=>ReducedRationalWitt (CrossA j)) i
      (DirectSum.of (fun j=>ReducedRationalWitt (CrossA j)) j a)
  have hs : wittSum X (DirectSum.of _ j a) = reducedRationalWittMap (coordIn X j) a :=
    DirectSum.toAddMonoid_of _ _ _
  rw [hs]
  have hcomp := DFunLike.congr_fun (reducedRationalWittMap_comp (coordIn X j) (coordOut X i)) a
  change reducedRationalWittMap ((coordOut X i).comp (coordIn X j)) a =
    reducedRationalWittMap (coordOut X i) (reducedRationalWittMap (coordIn X j) a) at hcomp
  rw [← hcomp]
  change reducedRationalWittMap ((coordOut X i).comp (coordIn X j)) a =
    (DFinsupp.single j a : Π₀ k,ReducedRationalWitt (CrossA k)) i
  by_cases h : i=j
  · subst i
    rw [coordOutIn,reducedRationalWittMap_id,AddMonoidHom.id_apply]
    simp
  · have hz := congrArg (fun f => reducedRationalWittMap f a) (coordOutIn_zero X h)
    have h0 : reducedRationalWittMap (0 : CrossA j →⋆ₙₐ[ℂ] CrossA i) a = 0 :=
      DFunLike.congr_fun reducedRationalWittMap_zero a
    exact hz.trans (h0.trans (DFinsupp.single_eq_of_ne (β:=fun j=>ReducedRationalWitt (CrossA j)) (b:=a) h).symm)

theorem truncation_stageInclusion (s : Finset ι) :
    (crossedMap (truncHom X s)).comp (nonUnitalStageInclusion (stage X) s) =
      nonUnitalStageInclusion (stage X) s := by
  apply NonUnitalStarAlgHom.ext
  intro z
  exact (stage_mem_iff X s z.val).mp z.property

theorem wittSum_stage_component (s : Finset ι) (i : s)
    (a : ReducedRationalWitt (CrossA i.val)) :
    wittSum X (DirectSum.of _ i.val a) =
      reducedRationalWittMap (stageSum X s)
        (reducedRationalWittMap (piWittSingle (fun j : s => CrossA j.val) i) a) := by
  have hs : wittSum X (DirectSum.of _ i.val a) = reducedRationalWittMap (coordIn X i.val) a :=
    DirectSum.toAddMonoid_of _ _ _
  exact hs.trans (reducedMap_comp_apply_eq _ _ _ (stageSum_single X s i) a).symm

theorem wittSum_stage (s : Finset ι) (v : ReducedRationalWitt (∀ i : s, CrossA i.val)) :
    wittSum X (∑ i : s, DirectSum.of _ i.val
      (reducedRationalWittMap (piWittEval (fun j : s => CrossA j.val) i) v)) =
      reducedRationalWittMap (stageSum X s) v := by
  let a (i : s) := reducedRationalWittMap (piWittEval (fun j : s => CrossA j.val) i) v
  exact addSum_push (wittSum X) (reducedRationalWittMap (stageSum X s))
    (fun i : s => DirectSum.of _ i.val (a i))
    (fun i : s => reducedRationalWittMap (piWittSingle (fun j : s => CrossA j.val) i) (a i)) v
    (piWitt_decomposition (fun j : s => CrossA j.val) v)
    (fun i => wittSum_stage_component X s i (a i))

theorem wittSum_stage_fixed (s : Finset ι) (y : ReducedRationalWitt (stage X s)) :
    reducedRationalWittMap (crossedMap (truncHom X s))
        (reducedRationalWittMap (nonUnitalStageInclusion (stage X) s) y) =
      reducedRationalWittMap (nonUnitalStageInclusion (stage X) s) y :=
  reducedMap_comp_apply_eq _ _ _ (truncation_stageInclusion X s) y

theorem wittSum_stage_eval (s : Finset ι) (x : ReducedRationalWitt CrossZ) :
    reducedRationalWittMap (stageSum X s) (reducedRationalWittMap (stageEval X s) x) =
      reducedRationalWittMap (crossedMap (truncHom X s)) x :=
  reducedMap_comp_apply_eq _ _ _ (stageSum_eval X s) x

theorem wittSum_bijective : Function.Bijective (wittSum X) := by
  constructor
  · intro a b hab
    apply DFinsupp.ext
    intro i
    have he := congrArg (reducedRationalWittMap (coordOut X i)) hab
    rw [← AddMonoidHom.comp_apply,← AddMonoidHom.comp_apply,wittSum_coordinate X i] at he
    exact he
  · intro x
    have hD : Directed (·≤·) (stage X) :=
      fun s t=>⟨s∪t,stage_mono X Finset.subset_union_left,stage_mono X Finset.subset_union_right⟩
    obtain ⟨s,y,hy⟩ := ReducedRationalWitt.exists_stage_lift (stage X) hD
      (stage_dense X) (stage_closed X) x
    let v := reducedRationalWittMap (stageEval X s) x
    refine ⟨∑ i : s, DirectSum.of _ i.val
      (reducedRationalWittMap (piWittEval (fun j : s => CrossA j.val) i) v), ?_⟩
    calc
      _ = reducedRationalWittMap (stageSum X s) v := wittSum_stage X s v
      _ = reducedRationalWittMap (crossedMap (truncHom X s)) x := wittSum_stage_eval X s x
      _ = x := (congrArg (reducedRationalWittMap (crossedMap (truncHom X s))) hy.symm).trans
        ((wittSum_stage_fixed X s y).trans hy)


def wittSumEquiv : (⨁ i, ReducedRationalWitt (CrossA i)) ≃+ ReducedRationalWitt CrossZ :=
  AddEquiv.ofBijective (wittSum X) (wittSum_bijective X)

end Novikov.KK
