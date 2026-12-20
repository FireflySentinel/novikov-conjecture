module

public import NovikovDefinitions.ProjectionWeightedProduct

public import Novikov.RawFamilyNormalForm
public import Mathlib.Data.Matrix.Basis

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords
open scoped ContinuousMap

def ProjectionWeightedProduct.rawProduct (W : ProjectionWeightedProduct) (i k j : Fin 4)
    (a : Fin (W.terms i k).length) (b : Fin (W.terms k j).length) : RawSeries :=
  mulRaw (W.terms i k)[a].2.2.1 (parityTransform (W.terms i k)[a].1 (W.terms k j)[b].2.2).1

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

structure ProjectionWeightedRepresentation (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (W : ProjectionWeightedProduct) : Prop where
  entry : ∀ (R : RegularPathConnection G) (hc : ∀ τ, TestMulCongruence R τ α p)
      (hs : ∀ τ, TestStarCongruence R τ α p) (v : ProjectionPathTime) (i j : Fin 4),
    actualProjectionPathDifference hc hs v i j =
      weightedSeriesSum R (projectionConnectionTime v) α p (W.terms i j) v
  product : ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) i k j a b,
    TestEq R τ α p (W.rawProduct i k j a b) (W.product i k j a b).1

theorem exists_projectionWeightedProduct (hp : p*p=p) :
    ∃ W : ProjectionWeightedProduct, ProjectionWeightedRepresentation α p W := by
  choose M hM hMe using fun i j : Fin 4 =>
    actualProjectionPath_fixedExpansion (α:=α) (p:=p) hp i j
  choose L hL hLe using fun i j : Fin 4 =>
    weightedSeries_normalRepresentatives (G:=G) (A:=A) (M i j) (hM i j)
  have hm (i k j : Fin 4) (a : Fin (L i k).length) (b : Fin (L k j).length) :
      ∃ z : AdmissibleSeries, (∀ m q, q∈z.1 m → NormalWord q.word) ∧
        (∀ s, HasSideSupport z.1 s 2) ∧
        ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1),
          TestEq R τ α p (mulRaw (L i k)[a].2.2.1
            (parityTransform (L i k)[a].1 (L k j)[b].2.2).1) z.1 := by
    obtain ⟨z,hn,hs,he⟩ := parityProduct_normalRepresentative (G:=G) (A:=A)
      (L i k)[a].1 (L i k)[a].2.2 (L k j)[b].2.2
    exact ⟨z,hn,fun s => hs s 2 (Or.inl ((hL i k _ (List.getElem_mem _)).2 s)),
      fun R τ => he R τ α p hp⟩
  choose r hrn hrs hre using hm
  let W : ProjectionWeightedProduct :=
    ⟨L,r,fun i j b hb => (hL i j b hb).1,fun i j b hb => (hL i j b hb).2,hrn,hrs⟩
  refine ⟨W,⟨?_,fun R τ i k j a b => hre i k j a b R τ⟩⟩
  intro R hc hs v i j
  exact (hMe i j R hc hs v).trans (hLe i j R (projectionConnectionTime v) α p hp v)

omit [Countable G] in
theorem weightedSeriesSum_fin {B : Type*} [TopologicalSpace B]
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (L : List (WeightedSeriesTerm B)) (v : B) :
    weightedSeriesSum R τ α p L v =
      ∑ a : Fin L.length, L[a].2.1 v • SkewMonoidAlgebra.single L[a].1
        ((0:ℝ),ofSeries R τ α p L[a].2.2) := by
  unfold weightedSeriesSum
  rw [← List.ofFn_getElem_eq_map,List.sum_ofFn]
  rfl

def ProjectionWeightedProduct.sumProducts (W : ProjectionWeightedProduct) (R : RegularPathConnection G)
    (τ : Set.Icc (0:ℝ) 1) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (v : ProjectionPathTime) (i j : Fin 4) : ProjectionOperatorAlgebra R τ α p :=
  ∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
    ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) •
      SkewMonoidAlgebra.single ((W.terms i k)[a].1 * (W.terms k j)[b].1)
        ((0:ℝ),ofSeries R τ α p (W.product i k j a b))

omit [Countable G] in
theorem ProjectionWeightedRepresentation.mul_entries {W : ProjectionWeightedProduct}
    (H : ProjectionWeightedRepresentation α p W) (R : RegularPathConnection G)
    (hc : ∀ τ, TestMulCongruence R τ α p) (hs : ∀ τ, TestStarCongruence R τ α p)
    (v : ProjectionPathTime) (i j : Fin 4) :
    let τ := projectionConnectionTime v
    letI := projectionOperatorRing (hc τ)
    (actualProjectionPathDifference hc hs v * actualProjectionPathDifference hc hs v) i j =
      W.sumProducts R τ α p v i j := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  change (actualProjectionPathDifference hc hs v * actualProjectionPathDifference hc hs v) i j =
    W.sumProducts R τ α p v i j
  rw [Matrix.mul_apply]
  simp_rw [H.entry R hc hs v,weightedSeriesSum_fin]
  unfold ProjectionWeightedProduct.sumProducts
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [weightedProjectionSingle_mul (hc τ)]
  have he := (ofSeries_eq_iff R τ α p
    ((W.terms i k)[a].2.2.mul (parityTransform (W.terms i k)[a].1 (W.terms k j)[b].2.2))
    (W.product i k j a b)).mpr (H.product R τ i k j a b)
  rw [he]

theorem projectionZero_single (B : Type*) [Ring B] :
    (projectionZero : Matrix (Fin 4) (Fin 4) B) = Matrix.single 3 3 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projectionZero,Matrix.single]

theorem projectionZero_mul_entry {B : Type*} [Ring B]
    (F : Matrix (Fin 4) (Fin 4) B) (i j : Fin 4) :
    ((projectionZero : Matrix (Fin 4) (Fin 4) B) * F) i j = if i=3 then F 3 j else 0 := by
  rw [projectionZero_single]
  by_cases h : i=3
  · subst i; simp
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h F,ite_eq_right h]

theorem mul_projectionZero_entry {B : Type*} [Ring B]
    (F : Matrix (Fin 4) (Fin 4) B) (i j : Fin 4) :
    (F * (projectionZero : Matrix (Fin 4) (Fin 4) B)) i j = if j=3 then F i 3 else 0 := by
  rw [projectionZero_single]
  by_cases h : j=3
  · subst j; simp
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h F,ite_eq_right h]

theorem projectionDifference_linear_entry {B : Type*} [Ring B] [Module ℝ B]
    (F : Matrix (Fin 4) (Fin 4) B) (i j : Fin 4) :
    let Z : Matrix (Fin 4) (Fin 4) B := projectionZero
    (F-Z*F-F*Z) i j = (1-(if i=3 then 1 else 0)-(if j=3 then 1 else 0):ℝ) • F i j := by
  let Z : Matrix (Fin 4) (Fin 4) B := projectionZero
  change (F-Z*F-F*Z) i j = _
  have hL : (Z*F) i j = (if i=3 then (1:ℝ) else 0) • F i j := by
    rw [projectionZero_mul_entry]
    by_cases hi : i=3 <;> simp [hi]
  have hR : (F*Z) i j = (if j=3 then (1:ℝ) else 0) • F i j := by
    rw [mul_projectionZero_entry]
    by_cases hj : j=3 <;> simp [hj]
  rw [Matrix.sub_apply,Matrix.sub_apply,hL,hR,sub_smul,sub_smul,one_smul]

private theorem difference_projection_product {B : Type*} [Ring B] (a b : B)
    (ha : a*a=a) (hb : b*b=b) :
    (a-b)*(a-b) = (a-b)-b*(a-b)-(a-b)*b := by
  noncomm_ring [ha,hb]

theorem actualProjectionPathDifference_mul
    (R : RegularPathConnection G) (hc : ∀ τ, TestMulCongruence R τ α p)
    (hs : ∀ τ, TestStarCongruence R τ α p) (hp : p*p=p) (v : ProjectionPathTime) :
    let τ := projectionConnectionTime v
    letI := projectionOperatorRing (hc τ)
    let F := actualProjectionPathDifference hc hs v
    F*F = F-projectionZero*F-F*projectionZero := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  have hE := (actualProjectionPath_valid hc hs hp v).1.1
  have hZ : (projectionZero : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p)) *
      projectionZero = projectionZero := by
    rw [projectionZero_single]
    simp
  exact difference_projection_product _ _ hE hZ

omit [Countable G] in
private def projectionCoeffHom (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α) (g : ParityIndex) :
    ProjectionOperatorAlgebra R τ α p →+ ℝ × OperatorAlgebra R τ α p where
  toFun a := a.coeff g
  map_zero' := rfl
  map_add' a b := by rw [SkewMonoidAlgebra.coeff_add]; rfl

omit [Countable G] in
private theorem projectionCoeffHom_weightedSingle (R : RegularPathConnection G)
    (τ : Set.Icc (0:ℝ) 1) (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (g k : ParityIndex) (w : ℝ) (b : OperatorAlgebra R τ α p) :
    projectionCoeffHom R τ α p g (w • SkewMonoidAlgebra.single k ((0:ℝ),b)) =
      (0,if k=g then w • b else 0) := by
  by_cases h : k=g <;>
    simp [projectionCoeffHom,h,SkewMonoidAlgebra.coeff_smul,SkewMonoidAlgebra.coeff_single]
  rfl

private theorem sum_zero_prod {ι B : Type*} [AddCommMonoid B] (s : Finset ι) (f : ι → B) :
    (∑ a ∈ s, ((0:ℝ),f a)) = (0,∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha,ih]

omit [Countable G] in
theorem ProjectionWeightedProduct.sumProducts_coeff (W : ProjectionWeightedProduct)
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (v : ProjectionPathTime) (i j : Fin 4) (g : ParityIndex) :
    (W.sumProducts R τ α p v i j).coeff g =
      (0,∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
        if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
          ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) • ofSeries R τ α p (W.product i k j a b)
        else 0) := by
  classical
  change projectionCoeffHom R τ α p g (W.sumProducts R τ α p v i j) = _
  unfold ProjectionWeightedProduct.sumProducts
  simp_rw [_root_.map_sum,projectionCoeffHom_weightedSingle,sum_zero_prod]

omit [Countable G] in
theorem weightedSeriesSum_coeff_fin {B : Type*} [TopologicalSpace B]
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1) (α : Bost.IsometricAction ℂ G A)
    (p : Bost.CrossedProduct α) (L : List (WeightedSeriesTerm B)) (v : B) (g : ParityIndex) :
    (weightedSeriesSum R τ α p L v).coeff g =
      (0,∑ a : Fin L.length, if L[a].1=g then L[a].2.1 v • ofSeries R τ α p L[a].2.2 else 0) := by
  change projectionCoeffHom R τ α p g (weightedSeriesSum R τ α p L v) = _
  rw [weightedSeriesSum_fin]
  simp_rw [_root_.map_sum,projectionCoeffHom_weightedSingle,sum_zero_prod]

theorem ProjectionWeightedRepresentation.projectionIdentity_coeff {W : ProjectionWeightedProduct}
    (H : ProjectionWeightedRepresentation α p W) (R : RegularPathConnection G)
    (hc : ∀ τ, TestMulCongruence R τ α p) (hs : ∀ τ, TestStarCongruence R τ α p)
    (hp : p*p=p) (v : ProjectionPathTime) (i j : Fin 4) (g : ParityIndex) :
    let τ := projectionConnectionTime v
    letI := projectionOperatorRing (hc τ)
    let F : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := actualProjectionPathDifference hc hs v
    let Z : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := projectionZero
    ((F-Z*F-F*Z) i j).coeff g =
      (0,∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
        if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
          ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) • ofSeries R τ α p (W.product i k j a b)
        else 0) := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  let F := actualProjectionPathDifference hc hs v
  let Z : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := projectionZero
  change ((F-Z*F-F*Z) i j).coeff g = _
  rw [← actualProjectionPathDifference_mul R hc hs hp v,H.mul_entries R hc hs v i j]
  exact W.sumProducts_coeff R τ α p v i j g

theorem ProjectionWeightedRepresentation.projectionIdentity_scalarCoeff {W : ProjectionWeightedProduct}
    (H : ProjectionWeightedRepresentation α p W) (R : RegularPathConnection G)
    (hc : ∀ τ, TestMulCongruence R τ α p) (hs : ∀ τ, TestStarCongruence R τ α p)
    (hp : p*p=p) (v : ProjectionPathTime) (i j : Fin 4) (g : ParityIndex) :
    let τ := projectionConnectionTime v
    (∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
        if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
          ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) • ofSeries R τ α p (W.product i k j a b)
        else 0) = (1-(if i=3 then 1 else 0)-(if j=3 then 1 else 0):ℝ) •
      (∑ a : Fin (W.terms i j).length, if (W.terms i j)[a].1=g then
        (W.terms i j)[a].2.1 v • ofSeries R τ α p (W.terms i j)[a].2.2 else 0) := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  let F := actualProjectionPathDifference hc hs v
  let Z : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := projectionZero
  have h := H.projectionIdentity_coeff R hc hs hp v i j g
  change ((F-Z*F-F*Z) i j).coeff g = _ at h
  rw [projectionDifference_linear_entry F i j] at h
  dsimp only [F] at h
  rw [H.entry R hc hs v i j,
    SkewMonoidAlgebra.coeff_smul,Finsupp.smul_apply,weightedSeriesSum_coeff_fin] at h
  exact (congrArg Prod.snd h).symm

theorem ProjectionWeightedRepresentation.projectionIdentity_evaluate {W : ProjectionWeightedProduct}
    (H : ProjectionWeightedRepresentation α p W) (R : RegularPathConnection G)
    (hc : ∀ τ, TestMulCongruence R τ α p) (hs : ∀ τ, TestStarCongruence R τ α p)
    (hp : p*p=p) (v : ProjectionPathTime) (i j : Fin 4) (g : ParityIndex)
    (x y : ChartTestValue G) (h : G) :
    let τ := projectionConnectionTime v
    letI := projectionOperatorRing (hc τ)
    let F := actualProjectionPathDifference hc hs v
    let Z : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := projectionZero
    (((F-Z*F-F*Z) i j).coeff g).2.1 x y h =
      ∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
        if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
          ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) •
            evaluateSeries (R.connection τ) α p (W.product i k j a b).1 x y h
        else 0 := by
  let τ := projectionConnectionTime v
  let instRing := projectionOperatorRing (hc τ)
  let F := actualProjectionPathDifference hc hs v
  let Z : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := projectionZero
  change (((F-Z*F-F*Z) i j).coeff g).2.1 x y h = _
  rw [H.projectionIdentity_coeff R hc hs hp v i j g]
  simp only [Submodule.coe_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> rfl

end Novikov.PathCalculus

namespace Novikov.Cut

open Bost PathCalculus
open scoped Matrix Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]

omit [α.PreservesStar] in
theorem exists_projectionWeightedProduct (p : Matrix d d (CutAlgebra α)) (hp : p*p=p) :
    ∃ W : ProjectionWeightedProduct,
      ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W := by
  apply PathCalculus.exists_projectionWeightedProduct
  rw [← map_mul,hp]

theorem projectionWeightedProduct_coeff {W : ProjectionWeightedProduct} (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (H : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (v : ProjectionPathTime) (i j : Fin 4) (g : ParityIndex) :
    let τ := projectionConnectionTime v
    let hc := operator_test_mul p J hJ hJJ hp hidem R
    let hs := operator_test_star p J hJ hJJ hp R
    letI := projectionOperatorRing (hc τ)
    let F := actualProjectionPathDifference hc hs v
    let Z : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ (wordAction α d) (coefficientLift α d p)) :=
      projectionZero
    ((F-Z*F-F*Z) i j).coeff g =
      (0,∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
        if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
          ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) •
            ofSeries R τ (wordAction α d) (coefficientLift α d p) (W.product i k j a b)
        else 0) := by
  have hlift : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    rw [← map_mul,hidem]
  exact H.projectionIdentity_coeff R (operator_test_mul p J hJ hJJ hp hidem R)
    (operator_test_star p J hJ hJJ hp R) hlift v i j g

theorem projectionWeightedProduct_scalarCoeff {W : ProjectionWeightedProduct} (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p)
    (H : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (v : ProjectionPathTime) (i j : Fin 4) (g : ParityIndex) :
    let τ := projectionConnectionTime v
    (∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
        if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
          ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) •
            ofSeries R τ (wordAction α d) (coefficientLift α d p) (W.product i k j a b)
        else 0) = (1-(if i=3 then 1 else 0)-(if j=3 then 1 else 0):ℝ) •
      (∑ a : Fin (W.terms i j).length, if (W.terms i j)[a].1=g then
        (W.terms i j)[a].2.1 v •
          ofSeries R τ (wordAction α d) (coefficientLift α d p) (W.terms i j)[a].2.2 else 0) := by
  have hlift : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    rw [← map_mul,hidem]
  exact H.projectionIdentity_scalarCoeff R (operator_test_mul p J hJ hJJ hp hidem R)
    (operator_test_star p J hJ hJJ hp R) hlift v i j g

end Novikov.Cut
