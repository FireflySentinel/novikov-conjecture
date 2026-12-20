module

public import NovikovDefinitions.ProjectionWeightedProduct

public import Novikov.FlatProjectionPath
public import Novikov.NormalWordOrder

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open scoped ContinuousMap ContDiff

variable {B : Type*} [TopologicalSpace B]

def weightedRawFamily (f : C(B,ℝ)) (s : RawSeries) : RawFamily B := fun m =>
  (s m).map fun q => ⟨q.word,q.length_eq,fun b u => f b * q.multiplier u⟩

theorem familyAt_weightedRawFamily (f : C(B,ℝ)) (s : RawSeries) (b : B) :
    familyAt (weightedRawFamily f s) b = smulRaw (f b) s := by
  funext m
  simp [weightedRawFamily,familyAt,smulRaw,FamilyWord.atParam,List.map_map,Function.comp_def]

theorem weightedRawFamily_admissible [CompactSpace B] (f : C(B,ℝ)) {s : RawSeries}
    (hs : IsAdmissible s) : IsAdmissibleFamily (weightedRawFamily f s) := by
  obtain ⟨T,c,C,hT,hC,hcount,hword⟩ := hs
  let M : ℝ := max 1 ‖f‖
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨T,c,fun j => M * C j,hT,fun j => mul_nonneg hM₀ (hC j),?_,?_⟩
  · intro m j
    rw [weightedRawFamily,List.length_map,mul_pow]
    exact (hcount m j).trans (le_mul_of_one_le_left (pow_nonneg (hC j) _) (one_le_pow₀ hM))
  · intro m q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hshape,hsmooth,hsupport,hbound⟩ := hword m b hb
    refine ⟨hshape,fun v => contDiffOn_const.mul hsmooth,?_,?_,?_⟩
    · intro v u hu ht
      simp [hsupport u hu ht]
    · intro v l u hu
      change |coordDerivs l (fun u => f v * b.multiplier u) u| ≤ (M * C l.length)^(m+1)
      rw [coordDerivs_const_mul,abs_mul,mul_pow]
      have hweight : |f v| ≤ M :=
        (ContinuousMap.norm_coe_le_norm f v).trans (le_max_right _ _)
      exact mul_le_mul (hweight.trans (le_self_pow₀ hM (Nat.succ_ne_zero _)))
        (hbound l u hu) (abs_nonneg _) (pow_nonneg hM₀ _)
    · intro l u _
      change Continuous fun v => coordDerivs l (fun u => f v * b.multiplier u) u
      simp_rw [coordDerivs_const_mul]
      exact f.continuous.mul continuous_const

theorem weightedRawFamily_sideSupport (f : C(B,ℝ)) {s : RawSeries} {side : Novikov.PathCalculus.Side}
    {T : ℝ} (hs : HasSideSupport s side T) (b : B) :
    HasSideSupport (familyAt (weightedRawFamily f s) b) side T := by
  rw [familyAt_weightedRawFamily]
  exact smulRaw_sideSupport _ _ _ _ hs

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open IntegratedWords SkewMonoidAlgebra
open scoped ContinuousMap

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem sideParityRaw_normalWord (s : Side) {a : RawSeries}
    (ha : ∀ m q, q∈a m → NormalWord q.word) :
    ∀ m q, q∈sideParityRaw s a m → NormalWord q.word := by
  intro m q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact ha m r hr

theorem parityTransform_normalWord (g : ParityIndex) {a : AdmissibleSeries}
    (ha : ∀ m q, q∈a.1 m → NormalWord q.word) :
    ∀ m q, q∈(parityTransform g a).1 m → NormalWord q.word := by
  unfold parityTransform
  split_ifs <;> solve
    | exact ha
    | exact sideParityRaw_normalWord _ ha
    | exact sideParityRaw_normalWord _ (sideParityRaw_normalWord _ ha)

theorem parityProduct_normalRepresentative (g : ParityIndex) (a b : AdmissibleSeries) :
    ∃ z : AdmissibleSeries, (∀ m q, q∈z.1 m → NormalWord q.word) ∧
      (∀ s T, HasSideSupport a.1 s T ∨ HasSideSupport b.1 s T → HasSideSupport z.1 s T) ∧
      ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
        (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α), p*p=p →
        ∀ x y h,
          evaluateSeries (R.connection τ) α p (mulRaw a.1 (parityTransform g b).1) x y h =
            evaluateSeries (R.connection τ) α p z.1 x y h := by
  obtain ⟨z,hn,hs,he⟩ := admissible_normal_form (G:=G) (A:=A) (a.mul (parityTransform g b))
  refine ⟨z,fun m q hq => (hn m q hq).normalWord,?_,he⟩
  intro s T h
  apply hs s T
  rcases h with ha|hb
  · exact mulRaw_sideSupport_left _ _ _ _ ha
  · exact mulRaw_sideSupport_right _ _ _ _ (parityTransform_support g b s hb)

theorem weightedSeries_normalRepresentatives {B : Type*} [TopologicalSpace B]
    (L : List (ParityIndex × C(B,ℝ) × AdmissibleSeries))
    (hL : ∀ b∈L, ∀ s, HasSideSupport b.2.2.1 s 2) :
    ∃ M : List (ParityIndex × C(B,ℝ) × AdmissibleSeries),
      (∀ b∈M, (∀ m q, q∈b.2.2.1 m → NormalWord q.word) ∧ ∀ s, HasSideSupport b.2.2.1 s 2) ∧
      ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
        (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α), p*p=p → ∀ v,
          (L.map fun b => b.2.1 v • single b.1 ((0:ℝ),ofSeries R τ α p b.2.2)).sum =
            (M.map fun b => b.2.1 v • single b.1 ((0:ℝ),ofSeries R τ α p b.2.2)).sum := by
  induction L with
  | nil => exact ⟨[],by simp,fun _ _ _ _ _ _ => rfl⟩
  | cons b L ih =>
    obtain ⟨z,hn,hs,he⟩ := admissible_normal_form (G:=G) (A:=A) b.2.2
    obtain ⟨M,hM,hE⟩ := ih (fun a ha => hL a (List.mem_cons_of_mem _ ha))
    refine ⟨(b.1,b.2.1,z)::M,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨fun m q hq => (hn m q hq).normalWord,fun s => hs s 2 (hL b (by simp) s)⟩
      · exact hM a ha
    · intro R τ α p hp v
      have hs := (ofSeries_eq_iff R τ α p b.2.2 z).mpr (he R τ α p hp)
      simp only [List.map_cons,List.sum_cons,hs,hE R τ α p hp v]

theorem actualProjectionPath_weightedNormalRepresentatives
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (hp : p*p=p) (i j : Fin 4) :
    ∃ L : List (ParityIndex × C(ProjectionPathTime,ℝ) × AdmissibleSeries),
      (∀ b∈L, (∀ m q, q∈b.2.2.1 m → NormalWord q.word) ∧ ∀ s, HasSideSupport b.2.2.1 s 2) ∧
      ∀ v, actualProjectionPathDifference hc hs v i j =
        (L.map fun b => b.2.1 v • single b.1
          (0,ofSeries R (projectionConnectionTime v) α p b.2.2)).sum := by
  obtain ⟨L,hL,hE⟩ := actualProjectionPath_weightedRepresentatives hc hs hp i j
  obtain ⟨M,hM,he⟩ := weightedSeries_normalRepresentatives (G:=G) (A:=A) L hL
  exact ⟨M,hM,fun v => (hE v).trans (he R (projectionConnectionTime v) α p hp v)⟩

theorem actualProjectionPath_uniformNormalRepresentatives
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (hp : p*p=p) (i j : Fin 4) :
    ∃ L : List (ParityIndex × RawFamily ProjectionPathTime),
      (∀ b∈L, IsAdmissibleFamily b.2 ∧ (∀ v s, HasSideSupport (familyAt b.2 v) s 2) ∧
        ∀ v m q, q∈familyAt b.2 v m → NormalWord q.word) ∧
      ∀ v x y h,
        evaluateParityOperator (actualProjectionPathDifference hc hs v i j) x y h =
          (L.map (fun b => rightParityOutput b.1 y • evaluateSeries (R.connection (projectionConnectionTime v)) α p
            (familyAt b.2 v) (rightParityInput b.1 x) y h)).sum := by
  obtain ⟨M,hM,hE⟩ := actualProjectionPath_weightedNormalRepresentatives hc hs hp i j
  refine ⟨M.map (fun b => (b.1,weightedRawFamily b.2.1 b.2.2.1)),?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hn,hs⟩ := hM a ha
    refine ⟨weightedRawFamily_admissible _ a.2.2.2,fun v s => weightedRawFamily_sideSupport _ (hs s) v,?_⟩
    intro v m q hq
    rw [familyAt_weightedRawFamily] at hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact hn m r hr
  · intro v x y h
    rw [hE v,evaluateParityOperator_weightedSeries,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply,familyAt_weightedRawFamily,evaluateSeries_smulRaw]
    exact smul_comm _ _ _

omit [Countable G] in
theorem weightedSeries_coeff {τ : Set.Icc (0:ℝ) 1} {B : Type*} [TopologicalSpace B]
    (L : List (ParityIndex × C(B,ℝ) × AdmissibleSeries)) (v : B) (g : ParityIndex) :
    ((L.map fun b => b.2.1 v • single b.1 ((0:ℝ),ofSeries R τ α p b.2.2)).sum).coeff g =
      ((0:ℝ),((L.filter fun b => b.1 = g).map fun b => b.2.1 v • ofSeries R τ α p b.2.2).sum) := by
  classical
  induction L with
  | nil => rfl
  | cons b L ih =>
    by_cases h : b.1 = g <;>
      simp [h,ih,coeff_add,coeff_smul,coeff_single]

theorem actualProjectionPath_weightedNormalCoefficients
    (hc : ∀ τ,TestMulCongruence R τ α p) (hs : ∀ τ,TestStarCongruence R τ α p)
    (hp : p*p=p) (i j : Fin 4) :
    ∃ L : List (ParityIndex × C(ProjectionPathTime,ℝ) × AdmissibleSeries),
      (∀ b∈L, (∀ m q, q∈b.2.2.1 m → NormalWord q.word) ∧ ∀ s, HasSideSupport b.2.2.1 s 2) ∧
      ∀ v g, (actualProjectionPathDifference hc hs v i j).coeff g =
        (0,((L.filter fun b => b.1 = g).map fun b => b.2.1 v •
          ofSeries R (projectionConnectionTime v) α p b.2.2).sum) := by
  obtain ⟨L,hL,hE⟩ := actualProjectionPath_weightedNormalRepresentatives hc hs hp i j
  exact ⟨L,hL,fun v g => by rw [hE v,weightedSeries_coeff]⟩

def WeightedSeriesTerm.mul {B : Type*} [TopologicalSpace B]
    (a b : WeightedSeriesTerm B) : WeightedSeriesTerm B :=
  (a.1*b.1,a.2.1*b.2.1,a.2.2.mul (parityTransform a.1 b.2.2))

def weightedSeriesMul {B : Type*} [TopologicalSpace B]
    (L M : List (WeightedSeriesTerm B)) : List (WeightedSeriesTerm B) :=
  L.flatMap (fun a => M.map (WeightedSeriesTerm.mul a ·))

def weightedSeriesSum {B : Type*} [TopologicalSpace B]
    (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
    (L : List (WeightedSeriesTerm B)) (v : B) : ProjectionOperatorAlgebra R τ α p :=
  (L.map fun b => b.2.1 v • single b.1 (0,ofSeries R τ α p b.2.2)).sum

omit [Countable G] in
theorem weightedSeriesSum_mul {B : Type*} [TopologicalSpace B] {τ : Set.Icc (0:ℝ) 1}
    (hc : TestMulCongruence R τ α p) (L M : List (WeightedSeriesTerm B)) (v : B) :
    letI := projectionOperatorRing hc
    weightedSeriesSum R τ α p (weightedSeriesMul L M) v =
      weightedSeriesSum R τ α p L v * weightedSeriesSum R τ α p M v := by
  let instRing := projectionOperatorRing hc
  let ev (a : WeightedSeriesTerm B) : ProjectionOperatorAlgebra R τ α p :=
    a.2.1 v • single a.1 (0,ofSeries R τ α p a.2.2)
  have hm (a : WeightedSeriesTerm B) : weightedSeriesSum R τ α p (M.map (WeightedSeriesTerm.mul a ·)) v =
      ev a * weightedSeriesSum R τ α p M v := by
    induction M with
    | nil => simp [weightedSeriesSum]
    | cons b M ih =>
      change ev (WeightedSeriesTerm.mul a b) + weightedSeriesSum R τ α p (M.map (WeightedSeriesTerm.mul a ·)) v =
        ev a * (ev b + weightedSeriesSum R τ α p M v)
      rw [ih,mul_add]
      have he : ev (WeightedSeriesTerm.mul a b) = ev a * ev b :=
        (weightedProjectionSingle_mul hc a.1 b.1 (a.2.1 v) (b.2.1 v) a.2.2 b.2.2).symm
      rw [he]
  induction L with
  | nil => simp [weightedSeriesMul,weightedSeriesSum]
  | cons a L ih =>
    change weightedSeriesSum R τ α p ((M.map (WeightedSeriesTerm.mul a ·)) ++ weightedSeriesMul L M) v =
      (ev a + weightedSeriesSum R τ α p L v) * weightedSeriesSum R τ α p M v
    have ha : weightedSeriesSum R τ α p ((M.map (WeightedSeriesTerm.mul a ·)) ++ weightedSeriesMul L M) v =
        weightedSeriesSum R τ α p (M.map (WeightedSeriesTerm.mul a ·)) v +
          weightedSeriesSum R τ α p (weightedSeriesMul L M) v := by
      simp only [weightedSeriesSum,List.map_append,List.sum_append]
    rw [ha,hm,ih,add_mul]

theorem weightedSeriesMul_sideSupport {B : Type*} [TopologicalSpace B]
    {L M : List (WeightedSeriesTerm B)} {s : Side} {T : ℝ}
    (h : (∀ a∈L, HasSideSupport a.2.2.1 s T) ∨ (∀ b∈M, HasSideSupport b.2.2.1 s T)) :
    ∀ q∈weightedSeriesMul L M, HasSideSupport q.2.2.1 s T := by
  intro q hq
  obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
  rcases h with h|h
  · exact mulRaw_sideSupport_left _ _ _ _ (h a ha)
  · exact mulRaw_sideSupport_right _ _ _ _ (parityTransform_support a.1 b.2.2 s (h b hb))

theorem weightedSeriesMul_normalRepresentatives {B : Type*} [TopologicalSpace B]
    (L M : List (WeightedSeriesTerm B))
    (h : ∀ s, (∀ a∈L, HasSideSupport a.2.2.1 s 2) ∨ (∀ b∈M, HasSideSupport b.2.2.1 s 2)) :
    ∃ N : List (WeightedSeriesTerm B),
      (∀ a∈N, (∀ m q, q∈a.2.2.1 m → NormalWord q.word) ∧ ∀ s, HasSideSupport a.2.2.1 s 2) ∧
      ∀ (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
        (α : Bost.IsometricAction ℂ G A) (p : Bost.CrossedProduct α)
        (hc : TestMulCongruence R τ α p), p*p=p → ∀ v,
          letI := projectionOperatorRing hc
          weightedSeriesSum R τ α p L v * weightedSeriesSum R τ α p M v =
            weightedSeriesSum R τ α p N v := by
  obtain ⟨N,hN,hE⟩ := weightedSeries_normalRepresentatives (G:=G) (A:=A) (weightedSeriesMul L M)
    (fun a ha s => weightedSeriesMul_sideSupport (h s) a ha)
  refine ⟨N,hN,fun R τ α p hc hp v =>?_⟩
  let instRing := projectionOperatorRing hc
  exact (weightedSeriesSum_mul hc L M v).symm.trans (hE R τ α p hp v)

end Novikov.PathCalculus

namespace Novikov.Cut

open Bost PathCalculus IntegratedWords SkewMonoidAlgebra
open scoped Matrix Matrix.Norms.Operator ContinuousMap

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]

theorem actualProjectionPath_weightedNormalCoefficients (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p) (i j : Fin 4) :
    let hc := operator_test_mul p J hJ hJJ hp hidem R
    let hs := operator_test_star p J hJ hJJ hp R
    ∃ L : List (WeightedSeriesTerm ProjectionPathTime),
      (∀ b∈L, (∀ m q, q∈b.2.2.1 m → NormalWord q.word) ∧ ∀ s, HasSideSupport b.2.2.1 s 2) ∧
      ∀ v g, (actualProjectionPathDifference hc hs v i j).coeff g =
        (0,((L.filter fun b => b.1 = g).map fun b => b.2.1 v •
          ofSeries R (projectionConnectionTime v) (wordAction α d) (coefficientLift α d p) b.2.2).sum) := by
  have hlift : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    rw [← map_mul,hidem]
  exact PathCalculus.actualProjectionPath_weightedNormalCoefficients
    (operator_test_mul p J hJ hJJ hp hidem R) (operator_test_star p J hJ hJJ hp R) hlift i j

theorem actualProjectionPath_uniformNormalRepresentatives (R : RegularPathConnection G)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p) (i j : Fin 4) :
    let hc := operator_test_mul p J hJ hJJ hp hidem R
    let hs := operator_test_star p J hJ hJJ hp R
    ∃ L : List (ParityIndex × RawFamily ProjectionPathTime),
      (∀ b∈L, IsAdmissibleFamily b.2 ∧ (∀ v s, HasSideSupport (familyAt b.2 v) s 2) ∧
        ∀ v m q, q∈familyAt b.2 v m → NormalWord q.word) ∧
      ∀ v x y h, evaluateParityOperator (actualProjectionPathDifference hc hs v i j) x y h =
        (L.map fun b => rightParityOutput b.1 y • evaluateSeries (R.connection (projectionConnectionTime v))
          (wordAction α d) (coefficientLift α d p) (familyAt b.2 v)
          (rightParityInput b.1 x) y h).sum := by
  have hlift : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    rw [← map_mul,hidem]
  exact PathCalculus.actualProjectionPath_uniformNormalRepresentatives
    (operator_test_mul p J hJ hJJ hp hidem R) (operator_test_star p J hJ hJJ hp R) hlift i j

end Novikov.Cut
