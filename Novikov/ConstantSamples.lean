module

public import Novikov.RowPartition
public import Novikov.SampleMoment

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Function Filter Sampling Bost
open scoped Topology Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G] {n : ℕ} {δ : ℝ} (hδ : 0 < δ)

def constantRow (g : G) : RowIndex G :=
  ⟨⟨0,⟨fun _ => g,fun i => i.elim0⟩,∅⟩,
    ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩⟩⟩

omit [SeminormedGroup G] in
theorem constantRow_injective : Injective (constantRow (G := G)) := by
  intro g h e
  exact congrArg (fun i : RowIndex G => i.1.2.1.val (Fin.last i.1.1)) e

theorem constantRow_retained (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    constantRow g.val ∈ retainRows G n := by
  rw [mem_retainRows]
  refine ⟨Nat.zero_le _,?_⟩
  have hg : dist (g:G) 1 ≤ (n:ℝ)^2 := g.property
  simpa only [constantRow,labelsVariation,dist_self,Finset.sum_const_zero,zero_add] using hg

namespace RowSample

theorem constantSample_exists (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    ∃ i : RowSample G n hδ, point i = constantRow g.val := by
  have hm : constantRow g.val ∈ ⋃ i : RowSample G n hδ, cell i := by
    rw [cover]
    exact constantRow_retained g
  obtain ⟨i,hi⟩ := mem_iUnion.mp hm
  have he : (point i).1.1 = 0 := by
    have hl := label_eq hi
    exact (congrArg Sigma.fst hl).symm
  rw [singleton_of_constant i he] at hi
  exact ⟨i,(mem_singleton_iff.mp hi).symm⟩

def constantSample (g : Metric.closedBall (1:G) ((n:ℝ)^2)) : RowSample G n hδ :=
  Classical.choose (constantSample_exists hδ g)

@[simp] theorem point_constantSample (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    point (constantSample hδ g) = constantRow g.val := Classical.choose_spec (constantSample_exists hδ g)

def constantEmbedding : Metric.closedBall (1:G) ((n:ℝ)^2) ↪ RowSample G n hδ where
  toFun := constantSample hδ
  inj' := by
    intro g h e
    apply Subtype.ext
    exact constantRow_injective (by simpa using congrArg point e)

theorem constantSample_degree (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    (point (constantSample hδ g)).degree = 0 := by
  rw [point_constantSample]
  rfl

theorem constantSample_singleton (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    cell (constantSample hδ g) = {constantRow g.val} := by
  rw [singleton_of_constant _ (by rw [point_constantSample]; rfl),point_constantSample]

end RowSample

variable {A d : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [Fintype d] [DecidableEq d]

def RowSample.sampleProjectionCoefficient (p : CoefficientAlgebra α d) (i : RowSample G n hδ) : CoefficientAlgebra α d :=
  extendColumnCoefficients (RowSample.constantEmbedding hδ) (fun g => projectionCoefficient p g.val) i

omit [DecidableEq d] in
theorem RowSample.sampleProjectionCoefficient_at (p : CoefficientAlgebra α d)
    (g : Metric.closedBall (1:G) ((n:ℝ)^2)) :
    sampleProjectionCoefficient hδ p (constantSample hδ g) = projectionCoefficient p g.val :=
  extendColumnCoefficients_at (constantEmbedding hδ) _ g

omit [DecidableEq d] in
theorem RowSample.sampleProjectionCoefficient_outside (p : CoefficientAlgebra α d) (i : RowSample G n hδ)
    (hi : i ∉ Set.range (constantEmbedding hδ)) : sampleProjectionCoefficient hδ p i=0 :=
  extendColumnCoefficients_outside (constantEmbedding hδ) _ hi

omit [DecidableEq d] in
theorem RowSample.sampleProjectionCoefficient_zero (p : CoefficientAlgebra α d) (i : RowSample G n hδ)
    (hi : (point i).monomial ≠ ∅) : sampleProjectionCoefficient hδ p i=0 := by
  apply sampleProjectionCoefficient_outside hδ
  rintro ⟨g,rfl⟩
  apply hi
  rw [show point ((constantEmbedding hδ) g) = constantRow g.val from point_constantSample hδ g]
  rfl

theorem RowSample.sampleProjectionCoefficient_corner (p : CoefficientAlgebra α d) (hp : p*p=p)
    (i : RowSample G n hδ) : p*sampleProjectionCoefficient hδ p i=sampleProjectionCoefficient hδ p i := by
  by_cases hi : i ∈ Set.range (constantEmbedding hδ)
  · obtain ⟨g,rfl⟩ := hi
    rw [show (constantEmbedding hδ) g = constantSample hδ g from rfl,sampleProjectionCoefficient_at]
    exact projectionCoefficient_corner p hp g.val
  · simp [sampleProjectionCoefficient_outside hδ p i hi]

omit [DecidableEq d] in
theorem RowSample.sampleProjectionCoefficient_sum (p : CoefficientAlgebra α d)
    [Fintype (Metric.closedBall (1:G) ((n:ℝ)^2))] [Fintype (RowSample G n hδ)] :
    ∑ i : RowSample G n hδ, sampleProjectionCoefficient hδ p i =
      ∑ g : Metric.closedBall (1:G) ((n:ℝ)^2), projectionCoefficient p g.val :=
  sum_extendColumnCoefficients (constantEmbedding hδ) (fun g => projectionCoefficient p g.val)

omit [DecidableEq d] in
theorem RowSample.sampleProjectionCoefficient_tendsto {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (p : CoefficientAlgebra α d) (hp : p*p=p)
    (hball : ∀ n : ℕ, (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    [∀ n, Fintype (RowSample G n (hδ n))] :
    Tendsto (fun n => ∑ i : RowSample G n (hδ n), sampleProjectionCoefficient (hδ n) p i) atTop (𝓝 p) := by
  let L (n : ℕ) := (hball n).toFinset
  have hL (g : G) : ∀ᶠ n in atTop, g ∈ L n := by
    obtain ⟨N,hN⟩ := exists_nat_ge (dist g 1)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hNn : (N:ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
    dsimp only [L]
    rw [Set.Finite.mem_toFinset]
    exact (hN.trans hNn).trans (by nlinarith)
  apply (truncatedProjectionCoefficient_tendsto p hp L hL).congr
  intro n
  let _ := (hball n).fintype
  rw [sampleProjectionCoefficient_sum]
  exact Finset.sum_subtype _ (fun _ => Set.Finite.mem_toFinset _ ) _

end Novikov.PathCalculus
