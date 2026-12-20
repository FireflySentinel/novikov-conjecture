module

public import Novikov.Vanishing
public import Novikov.BottSupport
public import Novikov.VanishingSplit

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Matrix

namespace Novikov.Cut

variable {G A X Y ι : Type*} [Group G] [MulAction G X] [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

local instance cutSectionModule : Module ℂ C(Y, Matrix ι ι (CutAlgebra α)) :=
  ContinuousMap.module

def labelSupport (x : Y → ι → X) (y : Y) (i j : ι) : Set G :=
  {g | g • x y j=x y i}

omit [TopologicalSpace Y] [Fintype ι] [DecidableEq ι] in
theorem labelSupport_one (x : Y → ι → X) (y : Y) (i : ι) :
    (1 : G) ∈ labelSupport x y i i := by simp [labelSupport]

omit [TopologicalSpace Y] [Fintype ι] [DecidableEq ι] in
theorem labelSupport_mul (x : Y → ι → X) (y : Y) {i j k : ι} {g h : G}
    (hg : g ∈ labelSupport x y i j) (hh : h ∈ labelSupport x y j k) :
    g*h ∈ labelSupport x y i k := by
  change g • x y j = x y i at hg
  change h • x y k = x y j at hh
  change (g*h) • x y k = x y i
  rw [mul_smul,hh,hg]

omit [TopologicalSpace Y] [Fintype ι] [DecidableEq ι] in
theorem labelSupport_inv (x : Y → ι → X) (y : Y) {i j : ι} {g : G}
    (hg : g ∈ labelSupport x y i j) : g⁻¹ ∈ labelSupport x y j i := by
  change g • x y j = x y i at hg
  change g⁻¹ • x y i = x y j
  rw [← hg,inv_smul_smul]

def matchingSectionIdeal (x : Y → ι → X) (Z : Set Y) :
    NonUnitalStarSubalgebra ℂ C(Y, Matrix ι ι (CrossedProduct α)) where
  carrier := {a | (∀ y, CrossedProduct.Matches α (x y) (a y)) ∧ ∀ y ∈ Z, a y=0}
  zero_mem' := ⟨fun _ i j g _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun y => (CrossedProduct.matchingAlgebra α (x y)).add_mem (ha.1 y) (hb.1 y),
      fun y hy => ?_⟩
    change a y+b y=0
    rw [ha.2 y hy,hb.2 y hy,add_zero]
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun y => (CrossedProduct.matchingAlgebra α (x y)).mul_mem (ha.1 y) (hb.1 y),
      fun y hy => ?_⟩
    change a y*b y=0
    rw [ha.2 y hy,zero_mul]
  smul_mem' := by
    intro c a ha
    refine ⟨fun y => (CrossedProduct.matchingAlgebra α (x y)).smul_mem c (ha.1 y),
      fun y hy => ?_⟩
    change c • a y=0
    rw [ha.2 y hy,smul_zero]
  star_mem' := by
    intro a ha
    refine ⟨fun y => CrossedProduct.matches_star α (x y) (ha.1 y),fun y hy => ?_⟩
    change star (a y)=0
    rw [ha.2 y hy,star_zero]

def IsScalarOn (Z : Set Y) (a : C(Y, Matrix ι ι (CutAlgebra α))) : Prop :=
  ∀ y ∈ Z, ∀ i j, (ofLp (a y i j)).snd=0

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] [DecidableEq ι] in
theorem scalarOn_mul {Z : Set Y} {a b : C(Y, Matrix ι ι (CutAlgebra α))}
    (ha : IsScalarOn α Z a) (hb : IsScalarOn α Z b) : IsScalarOn α Z (a*b) := by
  intro y hy i j
  change (ofLp ((a y*b y) i j)).snd=0
  rw [Matrix.mul_apply]
  let f : CutAlgebra α →+ CrossedProduct α :=
    { toFun := fun a => (ofLp a).snd
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change f (∑ k, a y i k*b y k j)=0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro k _
  change ((ofLp (a y i k))*(ofLp (b y k j))).snd=0
  simp [Unitization.snd_mul,ha y hy i k,hb y hy k j]

def matchingSectionAlgebra (x : Y → ι → X) (Z : Set Y) :
    StarSubalgebra ℂ C(Y, Matrix ι ι (CutAlgebra α)) where
  carrier := {a | (∀ y, MatrixSupported (labelSupport x y) (a y)) ∧ IsScalarOn α Z a}
  zero_mem' := ⟨fun y => matrixSupported_zero _,fun _ _ _ _ => rfl⟩
  one_mem' := ⟨fun y => matrixSupported_one (labelSupport_one x y),fun y hy i j => by
    change (ofLp ((1 : Matrix ι ι (CutAlgebra α)) i j)).snd=0
    by_cases h : i=j <;> simp [Matrix.one_apply,h]⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun y => matrixSupported_add (ha.1 y) (hb.1 y),fun y hy i j => ?_⟩
    change (ofLp (a y i j)).snd + (ofLp (b y i j)).snd=0
    rw [ha.2 y hy i j,hb.2 y hy i j,add_zero]
  mul_mem' := by
    intro a b ha hb
    exact ⟨fun y => matrixSupported_mul (ha.1 y) (hb.1 y)
      (fun _ _ _ _ hg _ hh => labelSupport_mul x y hg hh),scalarOn_mul α ha.2 hb.2⟩
  algebraMap_mem' c := by
    constructor
    · intro y
      change MatrixSupported (labelSupport x y) (algebraMap ℂ (Matrix ι ι (CutAlgebra α)) c)
      rw [Algebra.algebraMap_eq_smul_one]
      exact matrixSupported_smul c (matrixSupported_one (labelSupport_one x y))
    · intro y hy i j
      change (ofLp ((algebraMap ℂ (Matrix ι ι (CutAlgebra α)) c) i j)).snd=0
      rw [Matrix.algebraMap_matrix_apply]
      by_cases h : i=j <;> simp [h,WithLp.unitization_algebraMap,Unitization.algebraMap_eq_inl]
  star_mem' := by
    intro a ha
    refine ⟨fun y => matrixSupported_star (fun i j g hg => labelSupport_inv x y hg) (ha.1 y),fun y hy i j => ?_⟩
    change (ofLp (star (a y j i))).snd=0
    rw [unitizationStar_apply]
    exact (congrArg star (ha.2 y hy j i)).trans (star_zero _)

def ScalarMatches (x : Y → ι → X) (y : Y) (M : Matrix ι ι ℂ) : Prop :=
  ∀ i j, x y j ≠ x y i → M i j=0

def scalarMatchingAlgebra (x : Y → ι → X) : StarSubalgebra ℂ C(Y, Matrix ι ι ℂ) where
  carrier := {a | ∀ y, ScalarMatches x y (a y)}
  zero_mem' := fun _ _ _ _ => rfl
  one_mem' := by
    intro y i j h
    change (1 : Matrix ι ι ℂ) i j=0
    exact Matrix.one_apply_ne (fun he => h (he ▸ rfl))
  add_mem' := by
    intro a b ha hb y i j h
    change a y i j+b y i j=0
    rw [ha y i j h,hb y i j h,add_zero]
  mul_mem' := by
    intro a b ha hb y i j h
    change (a y*b y) i j=0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : x y k=x y i
    · rw [hb y k j (fun hj => h (hj.trans hk)),mul_zero]
    · rw [ha y i k hk,zero_mul]
  algebraMap_mem' c := by
    intro y i j h
    change (algebraMap ℂ (Matrix ι ι ℂ) c) i j=0
    have hij : i≠j := fun he => h (he ▸ rfl)
    simp [Matrix.algebraMap_matrix_apply,hij]
  star_mem' := by
    intro a ha y i j h
    change star (a y j i)=0
    rw [ha y j i (Ne.symm h),star_zero]

def scalarPartEntry : CutAlgebra α →⋆ₐ[ℂ] ℂ :=
  { toFun := fun a => (ofLp a).fst
    map_zero' := rfl
    map_one' := rfl
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    map_star' _ := rfl
    commutes' _ := rfl }

theorem continuous_scalarPartEntry : Continuous (scalarPartEntry α) :=
  continuous_fst.comp ((homeomorphProd 1 ℂ (CrossedProduct α)).continuous.comp
    (uniformEquiv_unitization_addEquiv_prod ℂ (CrossedProduct α)).continuous)

def scalarPartFunction (a : C(Y, Matrix ι ι (CutAlgebra α))) : C(Y, Matrix ι ι ℂ) where
  toFun y := (a y).map (scalarPartEntry α)
  continuous_toFun := continuous_matrix fun i j =>
    (continuous_scalarPartEntry α).comp (a.continuous.matrix_elem i j)

def scalarPartMap : C(Y, Matrix ι ι (CutAlgebra α)) →⋆ₐ[ℂ] C(Y, Matrix ι ι ℂ) where
  toFun := scalarPartFunction α
  map_zero' := by ext y i j; rfl
  map_one' := by
    apply ContinuousMap.ext
    intro y
    exact Matrix.map_one (scalarPartEntry α) (map_zero _) (map_one _)
  map_add' a b := by ext y i j; rfl
  map_mul' a b := by
    apply ContinuousMap.ext
    intro y
    exact Matrix.map_mul (f := scalarPartEntry α)
  map_star' a := by ext y i j; rfl
  commutes' c := by
    ext y i j
    change (scalarPartEntry α) ((algebraMap ℂ (Matrix ι ι (CutAlgebra α)) c) i j) =
      (algebraMap ℂ (Matrix ι ι ℂ) c) i j
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> rfl

def scalarLiftFunction (a : C(Y, Matrix ι ι ℂ)) : C(Y, Matrix ι ι (CutAlgebra α)) where
  toFun y := (a y).map (algebraMap ℂ (CutAlgebra α))
  continuous_toFun := continuous_matrix fun i j =>
    (continuous_algebraMap ℂ (CutAlgebra α)).comp (a.continuous.matrix_elem i j)

def scalarLiftMap : C(Y, Matrix ι ι ℂ) →⋆ₐ[ℂ] C(Y, Matrix ι ι (CutAlgebra α)) where
  toFun := scalarLiftFunction α
  map_zero' := by ext y i j; simp [scalarLiftFunction]
  map_one' := by
    apply ContinuousMap.ext
    intro y
    exact Matrix.map_one (algebraMap ℂ (CutAlgebra α)) (map_zero _) (map_one _)
  map_add' a b := by ext y i j; simp [scalarLiftFunction]
  map_mul' a b := by
    apply ContinuousMap.ext
    intro y
    exact Matrix.map_mul (f := algebraMap ℂ (CutAlgebra α))
  map_star' a := by
    apply ContinuousMap.ext
    intro y
    apply Matrix.ext
    intro i j
    exact algebraMap_star_comm (A := CutAlgebra α) (a y j i)
  commutes' c := by
    ext y i j
    change algebraMap ℂ (CutAlgebra α) ((algebraMap ℂ (Matrix ι ι ℂ) c) i j) =
      (algebraMap ℂ (Matrix ι ι (CutAlgebra α)) c) i j
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp

def matchingScalarPart (x : Y → ι → X) (Z : Set Y) :
    matchingSectionAlgebra α x Z →⋆ₐ[ℂ] scalarMatchingAlgebra x where
  toFun a := ⟨scalarPartMap α a.val,by
    intro y i j h
    by_contra hn
    exact h (by
      have ht := (a.property.1 y i j).1 hn
      simpa [labelSupport] using ht)⟩
  map_zero' := Subtype.ext (map_zero (scalarPartMap α))
  map_one' := Subtype.ext (map_one (scalarPartMap α))
  map_add' a b := Subtype.ext ((scalarPartMap α).toAlgHom.map_add' a.val b.val)
  map_mul' a b := Subtype.ext ((scalarPartMap α).toAlgHom.map_mul' a.val b.val)
  map_star' a := Subtype.ext ((scalarPartMap α).map_star' a.val)
  commutes' c := Subtype.ext ((scalarPartMap α).commutes' c)

def matchingScalarLift (x : Y → ι → X) (Z : Set Y) :
    scalarMatchingAlgebra x →⋆ₐ[ℂ] matchingSectionAlgebra α x Z where
  toFun a := ⟨scalarLiftMap α a.val,by
    constructor
    · intro y i j
      refine ⟨fun hn => ?_,fun g hg => ?_⟩
      · simp only [labelSupport,Set.mem_ofPred_eq,one_smul]
        by_contra h
        apply hn
        change (ofLp (algebraMap ℂ (CutAlgebra α) (a.val y i j))).fst=0
        rw [WithLp.unitization_algebraMap,Unitization.algebraMap_eq_inl,Unitization.fst_inl]
        exact a.property y i j h
      · change (ofLp (algebraMap ℂ (CutAlgebra α) (a.val y i j))).snd g=0
        rw [WithLp.unitization_algebraMap,Unitization.algebraMap_eq_inl,Unitization.snd_inl]
        rfl
    · intro y hy i j
      change (ofLp (algebraMap ℂ (CutAlgebra α) (a.val y i j))).snd=0
      rw [WithLp.unitization_algebraMap,Unitization.algebraMap_eq_inl,Unitization.snd_inl]⟩
  map_zero' := Subtype.ext (map_zero (scalarLiftMap α))
  map_one' := Subtype.ext (map_one (scalarLiftMap α))
  map_add' a b := Subtype.ext ((scalarLiftMap α).toAlgHom.map_add' a.val b.val)
  map_mul' a b := Subtype.ext ((scalarLiftMap α).toAlgHom.map_mul' a.val b.val)
  map_star' a := Subtype.ext ((scalarLiftMap α).map_star' a.val)
  commutes' c := Subtype.ext ((scalarLiftMap α).commutes' c)

theorem matchingScalarPart_lift (x : Y → ι → X) (Z : Set Y) :
    (matchingScalarPart α x Z).comp (matchingScalarLift α x Z)=StarAlgHom.id ℂ _ := by
  apply StarAlgHom.ext
  intro a
  apply Subtype.ext
  ext y i j
  change (ofLp (algebraMap ℂ (CutAlgebra α) (a.val y i j))).fst=_
  rw [WithLp.unitization_algebraMap,Unitization.algebraMap_eq_inl,Unitization.fst_inl]
  rfl

def idealPartFunction (a : C(Y, Matrix ι ι (CutAlgebra α))) : C(Y, Matrix ι ι (CrossedProduct α)) where
  toFun y i j := (ofLp (a y i j)).snd
  continuous_toFun := continuous_matrix fun i j =>
    (continuous_banachUnitizationSnd (A := CrossedProduct α)).comp (a.continuous.matrix_elem i j)

def idealInclusionEntry : CrossedProduct α →+ CutAlgebra α where
  toFun a := toLp 1 (Unitization.inr a)
  map_zero' := rfl
  map_add' a b := by
    apply WithLp.ofLp_injective 1
    change Unitization.inr (a+b)=Unitization.inr a+Unitization.inr b
    exact Unitization.inr_add ℂ a b

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem continuous_idealInclusionEntry : Continuous (idealInclusionEntry α) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (by
    intro a
    change ‖toLp 1 (Unitization.inr a : Unitization ℂ (CrossedProduct α))‖ ≤ 1*‖a‖
    rw [WithLp.unitization_norm_def]
    simp)

def idealInclusionFunction (a : C(Y, Matrix ι ι (CrossedProduct α))) : C(Y, Matrix ι ι (CutAlgebra α)) where
  toFun y := (a y).map (idealInclusionEntry α)
  continuous_toFun := continuous_matrix fun i j => (continuous_idealInclusionEntry α).comp (a.continuous.matrix_elem i j)

theorem kernelScalarPart_zero (x : Y → ι → X) (Z : Set Y)
    (a : LTheory.kernelAlgebra (B := matchingSectionAlgebra α x Z) (C := scalarMatchingAlgebra x) (matchingScalarPart α x Z)) (y : Y) (i j : ι) :
    (ofLp (a.val.val y i j)).fst=0 :=
  congrArg (fun b : scalarMatchingAlgebra x => b.val y i j) a.property

def inclusionToMatching (x : Y → ι → X) (Z : Set Y) (a : matchingSectionIdeal α x Z) :
    matchingSectionAlgebra α x Z :=
  ⟨idealInclusionFunction α a.val,by
    constructor
    · intro y i j
      refine ⟨fun hn => ?_,fun g hg => ?_⟩
      · exfalso
        apply hn
        change (Unitization.inr (a.val y i j) : Unitization ℂ (CrossedProduct α)).fst=0
        rfl
      exact a.property.1 y i j g hg
    · intro y hy i j
      change (Unitization.inr (a.val y i j) : Unitization ℂ (CrossedProduct α)).snd=0
      exact congrArg (fun M : Matrix ι ι (CrossedProduct α) => M i j) (a.property.2 y hy)⟩

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] [DecidableEq ι] in
theorem idealPartMatrix_mul {a b : Matrix ι ι (CutAlgebra α)}
    (ha : ∀ i j, (ofLp (a i j)).fst=0) (hb : ∀ i j, (ofLp (b i j)).fst=0) :
    (a*b).map (banachUnitizationSnd (A := CrossedProduct α)) =
      a.map (banachUnitizationSnd (A := CrossedProduct α)) *
        b.map (banachUnitizationSnd (A := CrossedProduct α)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change ((ofLp (a i k))*(ofLp (b k j))).snd=(ofLp (a i k)).snd*(ofLp (b k j)).snd
  simp [Unitization.snd_mul,ha i k,hb k j]

section KernelEquiv

abbrev matchingKernelRing (x : Y → ι → X) (Z : Set Y) :
    NonUnitalRing (LTheory.kernelAlgebra (B := matchingSectionAlgebra α x Z)
      (C := scalarMatchingAlgebra x) (matchingScalarPart α x Z)) := by
  let B := matchingSectionAlgebra α x Z
  letI : Ring B := SubringClass.toRing B
  letI : Algebra ℂ B := StarSubalgebra.algebra B
  letI : Module ℂ B := Algebra.toModule
  exact NonUnitalStarSubalgebra.toNonUnitalRing _

def matchingKernelEquiv (x : Y → ι → X) (Z : Set Y) :
    let K := LTheory.kernelAlgebra (B := matchingSectionAlgebra α x Z) (C := scalarMatchingAlgebra x)
      (matchingScalarPart α x Z)
    let D := matchingSectionIdeal α x Z
    @StarAlgEquiv ℂ K D
      (matchingKernelRing α x Z).toAdd D.toNonUnitalRing.toAdd
      (matchingKernelRing α x Z).toMul D.toNonUnitalRing.toMul
      K.instModule.toSMul D.instModule.toSMul (StarMemClass.instStar K) (StarMemClass.instStar D) := by
  let K := LTheory.kernelAlgebra (B := matchingSectionAlgebra α x Z) (C := scalarMatchingAlgebra x)
    (matchingScalarPart α x Z)
  let D := matchingSectionIdeal α x Z
  let kernelRing := matchingKernelRing α x Z
  letI : NonUnitalRing K := kernelRing
  letI : Add K := kernelRing.toAdd
  letI : AddMonoid K := kernelRing.toAddCommGroup.toAddMonoid
  letI : AddCommMonoid K := kernelRing.toAddCommGroup.toAddCommMonoid
  letI : Mul K := kernelRing.toMul
  letI : SMul ℂ K := K.instModule.toSMul
  letI : Star K := StarMemClass.instStar K
  change K ≃⋆ₐ[ℂ] D
  exact {
    toFun a := ⟨idealPartFunction α a.val.val,
      ⟨fun y i j g hg => (a.val.property.1 y i j).2 g hg,
        fun y hy => Matrix.ext fun i j => a.val.property.2 y hy i j⟩⟩
    invFun a := ⟨inclusionToMatching α x Z a,by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro y
      apply Matrix.ext
      intro i j
      rfl⟩
    left_inv a := by
      apply Subtype.ext
      apply Subtype.ext
      apply ContinuousMap.ext
      intro y
      apply Matrix.ext
      intro i j
      apply WithLp.ofLp_injective 1
      apply Unitization.ext
      · exact (kernelScalarPart_zero α x Z a y i j).symm
      · rfl
    right_inv _ := by rfl
    map_add' _ _ := by rfl
    map_mul' a b := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro y
      change (a.val.val y*b.val.val y).map (banachUnitizationSnd (A := CrossedProduct α)) =
        (a.val.val y).map (banachUnitizationSnd (A := CrossedProduct α)) *
          (b.val.val y).map (banachUnitizationSnd (A := CrossedProduct α))
      exact idealPartMatrix_mul α (kernelScalarPart_zero α x Z a y) (kernelScalarPart_zero α x Z b y)
    map_star' _ := by rfl
    map_smul' _ _ := by rfl }

end KernelEquiv

end Novikov.Cut
