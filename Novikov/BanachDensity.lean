module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Analysis.Complex.Basic
public import Novikov.BanachEven
public import Novikov.BanachC0
public import Novikov.ReducedWittMonotoneLimit

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Classical BigOperators ZeroAtInfty

namespace Novikov.Banach

private theorem exists_upper_stage {I A : Type*} [Nonempty I] [Preorder A]
    (S : I → A) (hS : Directed (· ≤ ·) S) (F : Finset I) : ∃ i, ∀ j ∈ F, S j ≤ S i := by
  induction F using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,by simp⟩
  | insert i F hi ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hik,hjk⟩ := hS i j
    refine ⟨k,fun l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact hik
    · exact (hj l hl).trans hjk

section CompactSections

variable {X E I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
  (S : I → NonUnitalStarSubalgebra ℂ E)

omit [CompactSpace X] [T2Space X] [StarRing E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
private theorem finite_partition_approximation {J : Type*} [Fintype J]
    (f : C(X,E)) (a : J → E) (δ : ℝ)
    (ρ : PartitionOfUnity J X) (hρ : ρ.IsSubordinate (fun j => {x | dist (f x) (a j)<δ}))
    (x : X) :
    ‖(∑ j, ((ρ j x : ℝ):ℂ) • a j) - f x‖ ≤ δ := by
  have hs : ∑ j, ρ j x=1 := by
    exact ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  have hs' : ∑ j, ((ρ j x : ℝ):ℂ)=1 := by exact_mod_cast hs
  have he : (∑ j, ((ρ j x : ℝ):ℂ) • a j)-f x=∑ j, ((ρ j x : ℝ):ℂ) • (a j-f x) := by
    rw [Finset.sum_congr rfl (fun j _ => smul_sub _ _ _), Finset.sum_sub_distrib, ← Finset.sum_smul, hs', one_smul]
  rw [he]
  calc
    _ ≤ ∑ j, ‖((ρ j x : ℝ):ℂ) • (a j-f x)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ρ j x*δ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ρ.nonneg j x)]
      by_cases hz : ρ j x=0
      · simp [hz]
      · have hx : x ∈ tsupport (ρ j) := subset_closure hz
        have hd : dist (f x) (a j)<δ := hρ j hx
        have hnorm : ‖a j-f x‖≤δ := by simpa only [← dist_eq_norm, dist_comm] using hd.le
        exact mul_le_mul_of_nonneg_left hnorm (ρ.nonneg j x)
    _ = δ := by rw [← Finset.sum_mul,hs,one_mul]

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] in
theorem exists_compact_section_stage (hS : Directed (· ≤ ·) S)
    (hDense : Dense (⋃ i, (S i : Set E))) (f : C(X,E)) {ε : ℝ} (hε : 0<ε) :
    ∃ (i : I) (g : C(X,E)), (∀ x,g x ∈ S i) ∧ ‖g-f‖<ε := by
  have : Nonempty I := by
    obtain ⟨a,ha,_⟩ := hDense.exists_dist_lt (0:E) zero_lt_one
    obtain ⟨i,_⟩ := mem_iUnion.mp ha
    exact ⟨i⟩
  let δ := ε/2
  have hδ : 0<δ := by positivity
  have h (x : X) : ∃ (a : E) (i : I), a ∈ S i ∧ dist (f x) a < δ := by
    obtain ⟨a,ha,hd⟩ := hDense.exists_dist_lt (f x) hδ
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact ⟨a,i,hi,hd⟩
  choose a ind hm hd using h
  let U (j : X) : Set X := {x | dist (f x) (a j)<δ}
  have hOpen (j : X) : IsOpen (U j) := isOpen_lt (f.continuous.dist continuous_const) continuous_const
  have hCover : univ ⊆ ⋃ j,U j := fun x _ => mem_iUnion.mpr ⟨x,hd x⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  have hFc : univ ⊆ ⋃ j : F, U j := by
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hj,hj'⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hj'⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun j : F => U j) (fun j => hOpen j) hFc
  obtain ⟨i,hi⟩ := exists_upper_stage S hS (F.image ind)
  let g : C(X,E) :=
    ⟨fun x => ∑ j : F, ((ρ j x : ℝ):ℂ) • a j, by
      exact continuous_finsetSum _ fun j _ =>
        (Complex.continuous_ofReal.comp (ρ j).continuous).smul continuous_const⟩
  refine ⟨i,g,fun x => ?_,?_⟩
  · change (∑ j : F, ((ρ j x : ℝ):ℂ) • a j) ∈ S i
    exact sum_mem fun j _ => (S i).smul_mem _ (hi (ind j) (Finset.mem_image.mpr ⟨j,j.property,rfl⟩) (hm j))
  · refine (ContinuousMap.norm_le (g-f) hδ.le).mpr (fun x => ?_) |>.trans_lt (by dsimp [δ]; linarith)
    exact finite_partition_approximation f (fun j : F => a j) δ ρ hρ x

end CompactSections

section SectionsVanishingAtInfinity

variable {Y E I : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]

def suspensionStage (S : NonUnitalStarSubalgebra ℂ E) : NonUnitalStarSubalgebra ℂ C₀(Y,E) where
  carrier := {f | ∀ y,f y ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' ha hb y := S.add_mem (ha y) (hb y)
  mul_mem' ha hb y := S.mul_mem (ha y) (hb y)
  smul_mem' c _ ha y := S.smul_mem c (ha y)
  star_mem' ha y := S.star_mem' (ha y)

omit [T2Space Y] [LocallyCompactSpace Y] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] in
theorem suspensionStage_mono {S T : NonUnitalStarSubalgebra ℂ E} (h : S≤T) :
    suspensionStage (Y:=Y) S ≤ suspensionStage (Y:=Y) T := by
  intro f hf
  change ∀ y, f y∈S at hf
  change ∀ y, f y∈T
  exact fun y => h (hf y)

omit [T2Space Y] [LocallyCompactSpace Y] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] in
theorem suspensionStage_closed (S : NonUnitalStarSubalgebra ℂ E) (hS : IsClosed (S : Set E)) :
    IsClosed (suspensionStage (Y:=Y) S : Set C₀(Y,E)) := by
  have hs : (suspensionStage (Y:=Y) S : Set C₀(Y,E)) = ⋂ y : Y, {f | f y ∈ S} := by
    ext f
    change (∀ y, f y∈S) ↔ _
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hs]
  apply isClosed_iInter
  intro y
  exact hS.preimage ((BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous)

omit [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E] in
theorem suspensionStage_dense (S : I → NonUnitalStarSubalgebra ℂ E) (hS : Directed (· ≤ ·) S)
    (hDense : Dense (⋃ i, (S i : Set E))) :
    Dense (⋃ i, (suspensionStage (Y:=Y) (S i) : Set C₀(Y,E))) := by
  refine Metric.dense_iff.mpr fun f ε hε => ?_
  let F : C(OnePoint Y,E) := OnePoint.continuousMapMk f.toContinuousMap 0 (by
    rw [coclosedCompact_eq_cocompact]
    exact f.zero_at_infty')
  have hF₀ : F OnePoint.infty=0 := rfl
  obtain ⟨i,g,hg,herr⟩ := exists_compact_section_stage S hS hDense F (ε:=ε/3) (by positivity)
  let g₀ : C(OnePoint Y,E) := g-ContinuousMap.const _ (g OnePoint.infty)
  have hg₀ : g₀ OnePoint.infty=0 := sub_self _
  let g' : C₀(Y,E) :=
    { toFun := fun y => g₀ (y : OnePoint Y)
      continuous_toFun := g₀.continuous.comp OnePoint.continuous_coe
      zero_at_infty' := by
        have H := ((OnePoint.continuous_iff g₀).mp g₀.continuous).1
        rwa [coclosedCompact_eq_cocompact,hg₀] at H }
  have hmem : g' ∈ suspensionStage (S i) := by
    change ∀ y : Y, g y-g OnePoint.infty∈S i
    exact fun y => (S i).sub_mem (hg y) (hg OnePoint.infty)
  refine ⟨g',?_,mem_iUnion.mpr ⟨i,hmem⟩⟩
  have hnorm : ‖g OnePoint.infty‖≤‖g-F‖ := by
    have h := ContinuousMap.norm_coe_le_norm (g-F) OnePoint.infty
    change ‖g OnePoint.infty-F OnePoint.infty‖≤‖g-F‖ at h
    simpa only [hF₀,sub_zero] using h
  have hpoint (y : OnePoint Y) : ‖g₀ y-F y‖≤2*‖g-F‖ := by
    have hy : ‖g y-F y‖≤‖g-F‖ := ContinuousMap.norm_coe_le_norm (g-F) y
    change ‖g y-g OnePoint.infty-F y‖≤2*‖g-F‖
    rw [sub_right_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  have herr' : ‖g'-f‖≤2*‖g-F‖ := by
    change ‖(g'-f).toBCF‖≤2*‖g-F‖
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun y => hpoint y)
  rw [Metric.mem_ball,dist_eq_norm]
  exact herr'.trans_lt (by linarith)

def suspendedReducedWittLimitEquiv [CompleteSpace E] [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
    (S : I → NonUnitalStarSubalgebra ℂ E) (hS : Monotone S)
    (hDense : Dense (⋃ i, (S i : Set E))) (hClosed : ∀ i, IsClosed (S i : Set E)) :
    MonotoneReducedWittLimit (fun i => suspensionStage (Y:=Y) (S i))
      (fun _ _ h => suspensionStage_mono (hS h)) ≃+ ReducedRationalWitt C₀(Y,E) := by
  letI : ContinuousStar C₀(Y,E) := suspensionContinuousStar (Y:=Y) (E:=E)
  exact monotoneReducedWittLimitEquiv (fun i => suspensionStage (S i)) (fun _ _ h => suspensionStage_mono (hS h))
    (suspensionStage_dense S (fun i j => by
      obtain ⟨k,hik,hjk⟩ := exists_ge_ge i j
      exact ⟨k,hS hik,hS hjk⟩) hDense)
    (fun i => suspensionStage_closed (S i) (hClosed i))

end SectionsVanishingAtInfinity

section EvenSuspended

variable {Y E : Type} {I : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]
  [CompleteSpace E] [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]

def suspendedReducedLEvenLimitEquiv (S : I → NonUnitalStarSubalgebra ℂ E) (hS : Monotone S)
    (k : ℤ) (hDense : Dense (⋃ i, (S i : Set E))) (hClosed : ∀ i, IsClosed (S i : Set E)) :
    MonotoneReducedLEvenLimit (fun i => suspensionStage (Y:=Y) (S i))
      (fun _ _ h => suspensionStage_mono (hS h)) k ≃+ ReducedProjectiveRationalL C₀(Y,E) (2*k) := by
  letI : ContinuousStar C₀(Y,E) := suspensionContinuousStar (Y:=Y) (E:=E)
  exact monotoneReducedLEvenLimitEquiv (fun i => suspensionStage (S i)) (fun _ _ h => suspensionStage_mono (hS h)) k
    (suspensionStage_dense S (fun i j => by
      obtain ⟨l,hil,hjl⟩ := exists_ge_ge i j
      exact ⟨l,hS hil,hS hjl⟩) hDense)
    (fun i => suspensionStage_closed (S i) (hClosed i))

end EvenSuspended

end Novikov.Banach
