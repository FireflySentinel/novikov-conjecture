module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Star
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval Topology

namespace Novikov.Banach

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

local instance pathContinuousStar : ContinuousStar C(I,A) :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

def pathBoundaryAlgebra (T : Set I) : NonUnitalStarSubalgebra ℂ C(I,A) where
  carrier := {v | ∀ t ∈ T, v t=0}
  zero_mem' _ _ := rfl
  add_mem' := by intro a b ha hb t ht; change a t+b t=0; rw [ha t ht,hb t ht,add_zero]
  mul_mem' := by intro a b ha hb t ht; change a t*b t=0; rw [ha t ht,hb t ht,mul_zero]
  star_mem' := by intro a ha t ht; change star (a t)=0; rw [ha t ht,star_zero]
  smul_mem' r := by intro v hv t ht; change r • v t=0; rw [hv t ht,smul_zero]

abbrev PathCone (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [ContinuousStar A] [StarModule ℂ A] := pathBoundaryAlgebra (A:=A) ({1} : Set I)

abbrev PathSuspension (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarRing A] [ContinuousStar A] [StarModule ℂ A] := pathBoundaryAlgebra (A:=A) ({0,1} : Set I)

instance pathBoundaryNormedRing (T : Set I) : NonUnitalNormedRing (pathBoundaryAlgebra (A:=A) T) :=
  NonUnitalSubringClass.toNonUnitalNormedRing (pathBoundaryAlgebra (A:=A) T)
instance pathBoundaryNormedSpace (T : Set I) : NormedSpace ℂ (pathBoundaryAlgebra (A:=A) T) :=
  SubmoduleClass.toNormedSpace (pathBoundaryAlgebra (A:=A) T)
instance pathBoundaryRing (T : Set I) : NonUnitalRing (pathBoundaryAlgebra (A:=A) T) :=
  (pathBoundaryAlgebra (A:=A) T).toNonUnitalRing
instance pathBoundaryModule (T : Set I) : Module ℂ (pathBoundaryAlgebra (A:=A) T) :=
  (pathBoundaryAlgebra (A:=A) T).instModule
instance pathBoundaryStarRing (T : Set I) : StarRing (pathBoundaryAlgebra (A:=A) T) :=
  StarMemClass.instStarRing (pathBoundaryAlgebra (A:=A) T)
instance pathBoundaryStarModule (T : Set I) : StarModule ℂ (pathBoundaryAlgebra (A:=A) T) :=
  StarMemClass.instStarModule ℂ (pathBoundaryAlgebra (A:=A) T)
instance pathBoundaryScalarTower (T : Set I) : IsScalarTower ℂ (pathBoundaryAlgebra (A:=A) T) (pathBoundaryAlgebra (A:=A) T) :=
  (pathBoundaryAlgebra (A:=A) T).instIsScalarTower
instance pathBoundarySmulComm (T : Set I) : SMulCommClass ℂ (pathBoundaryAlgebra (A:=A) T) (pathBoundaryAlgebra (A:=A) T) :=
  (pathBoundaryAlgebra (A:=A) T).instSMulCommClass

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] in
theorem pathBoundaryAlgebra_closed (T : Set I) : IsClosed (pathBoundaryAlgebra (A:=A) T : Set C(I,A)) := by
  have h : (pathBoundaryAlgebra (A:=A) T : Set C(I,A))=⋂ t:T, {v : C(I,A) | v t=0} := by
    ext v
    change (∀ t∈T,v t=0) ↔ _
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h t => h t t.property,fun h t ht => h ⟨t,ht⟩⟩
  rw [h]
  exact isClosed_iInter (fun t => isClosed_singleton.preimage (continuous_eval_const (t:I)))

instance pathBoundaryAlgebra_complete [CompleteSpace A] (T : Set I) : CompleteSpace (pathBoundaryAlgebra (A:=A) T) :=
  (pathBoundaryAlgebra_closed T).completeSpace_coe

instance pathBoundaryAlgebra_continuousStar (T : Set I) : ContinuousStar (pathBoundaryAlgebra (A:=A) T) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

def pathBoundaryEvaluation (T : Set I) (t : I) : pathBoundaryAlgebra (A:=A) T →⋆ₙₐ[ℂ] A where
  toFun a := a.val t
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem pathBoundaryEvaluation_continuous (T : Set I) (t : I) : Continuous (pathBoundaryEvaluation (A:=A) T t) :=
  (continuous_eval_const t).comp continuous_subtype_val

theorem pathCone_at_one (a : PathCone A) : a.val 1=0 := a.property 1 (by simp)

theorem pathSuspension_at_zero (a : PathSuspension A) : a.val 0=0 := a.property 0 (by simp)

theorem pathSuspension_at_one (a : PathSuspension A) : a.val 1=0 := a.property 1 (by simp)

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A] in
theorem pathConeEvaluation_surjective : Function.Surjective (pathBoundaryEvaluation (A:=A) {1} 0) := by
  intro a
  let v : C(I,A) := ⟨fun t => ((1-t.val : ℝ):ℂ) • a,
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul continuous_const⟩
  refine ⟨⟨v,fun t ht => ?_⟩,?_⟩
  · obtain rfl : t=1 := Set.mem_singleton_iff.mp ht
    simp [v]
  · change v 0=a
    simp [v]

def pathShift (s t : I) : I :=
  ⟨s.val+(1-s.val)*t.val,add_nonneg s.property.1 (mul_nonneg (sub_nonneg.mpr s.property.2) t.property.1),by
    have h := mul_le_of_le_one_right (sub_nonneg.mpr s.property.2) t.property.2
    linarith⟩

theorem pathShift_continuous : Continuous fun st : I×I => pathShift st.1 st.2 :=
  ((continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

@[simp] theorem pathShift_at_one (s : I) : pathShift s 1=1 := by apply Subtype.ext; change s.val+(1-s.val)*1=1; ring
@[simp] theorem pathShift_zero (t : I) : pathShift 0 t=t := by apply Subtype.ext; change 0+(1-0)*t.val=t.val; simp
@[simp] theorem pathShift_one (t : I) : pathShift 1 t=1 := by apply Subtype.ext; change 1+(1-1)*t.val=1; simp

def pathConeContraction (s : I) : PathCone A →⋆ₙₐ[ℂ] PathCone A where
  toFun v := ⟨v.val.comp ⟨pathShift s,pathShift_continuous.comp (continuous_const.prodMk continuous_id)⟩,fun t ht => by
    obtain rfl : t=1 := Set.mem_singleton_iff.mp ht
    change v.val (pathShift s 1)=0
    rw [pathShift_at_one,pathCone_at_one]⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_star' _ := Subtype.ext (ContinuousMap.ext fun _ => rfl)

theorem pathConeContraction_continuous : Continuous fun st : I × PathCone A => pathConeContraction st.1 st.2 := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
    (pathShift_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

theorem pathConeContraction_zero : pathConeContraction (A:=A) 0=NonUnitalStarAlgHom.id ℂ (PathCone A) := by
  ext v t
  change v.val (pathShift 0 t)=v.val t
  rw [pathShift_zero]

theorem pathConeContraction_one : pathConeContraction (A:=A) 1=0 := by
  ext v t
  change v.val (pathShift 1 t)=0
  rw [pathShift_one,pathCone_at_one]

section Postcompose

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]

def pathBoundaryMap (T : Set I) (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) :
    pathBoundaryAlgebra (A:=A) T →⋆ₙₐ[ℂ] pathBoundaryAlgebra (A:=B) T where
  toFun v := ⟨⟨fun t => f (v.val t),hf.comp v.val.continuous⟩,fun t ht => by
    change f (v.val t)=0
    rw [v.property t ht,map_zero]⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => map_zero f)
  map_add' a b := Subtype.ext (ContinuousMap.ext fun t => map_add f (a.val t) (b.val t))
  map_mul' a b := Subtype.ext (ContinuousMap.ext fun t => map_mul f (a.val t) (b.val t))
  map_smul' r a := Subtype.ext (ContinuousMap.ext fun t => map_smul f r (a.val t))
  map_star' a := Subtype.ext (ContinuousMap.ext fun t => map_star f (a.val t))

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B] in
theorem pathBoundaryMap_continuous_family {Z : Type*} [TopologicalSpace Z] (T : Set I)
    (f : Z → A →⋆ₙₐ[ℂ] B) (hc : Continuous fun p : Z×A => f p.1 p.2)
    (hf : ∀ z, Continuous (f z)) :
    Continuous fun p : Z×pathBoundaryAlgebra (A:=A) T => pathBoundaryMap T (f p.1) (hf p.1) p.2 := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hc.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))

def pathConeSuspensionContraction (s : I) : PathSuspension (PathCone A) →⋆ₙₐ[ℂ] PathSuspension (PathCone A) :=
  pathBoundaryMap {0,1} (pathConeContraction s)
    (pathConeContraction_continuous.comp (continuous_const.prodMk continuous_id))

theorem pathConeSuspensionContraction_continuous :
    Continuous fun p : I×PathSuspension (PathCone A) => pathConeSuspensionContraction (A:=A) p.1 p.2 :=
  pathBoundaryMap_continuous_family (A:=PathCone A) (B:=PathCone A) {0,1} (pathConeContraction (A:=A))
    pathConeContraction_continuous (fun _ => pathConeContraction_continuous.comp (continuous_const.prodMk continuous_id))

theorem pathConeSuspensionContraction_zero :
    pathConeSuspensionContraction (A:=A) 0=NonUnitalStarAlgHom.id ℂ (PathSuspension (PathCone A)) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change pathConeContraction 0 (a.val t)=a.val t
  rw [pathConeContraction_zero]
  rfl

theorem pathConeSuspensionContraction_one : pathConeSuspensionContraction (A:=A) 1=0 := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change pathConeContraction 1 (a.val t)=0
  rw [pathConeContraction_one]
  rfl

end Postcompose

end Novikov.Banach
