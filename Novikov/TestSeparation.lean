module

public import NovikovDefinitions.Separation

public import Novikov.BumpMultiply
public import Novikov.TestIntegration

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory MeasureTheory.VectorMeasure
open scoped VectorMeasure
open Novikov.PathCalculus

variable {G : Type*} [Group G] [Countable G]

abbrev PairTestIndex (G : Type*) := PathTestIndex G ⊕ PathTestIndex G

def pairWordTests (l : List (PairTestIndex G)) (F H : TestForm G) :
    TestForm G × TestForm G :=
  match l with
  | [] => (F,H)
  | Sum.inl a :: l => let p := pairWordTests l F H
                     (bumpMultiplyTest a.1 a.2 p.1,p.2)
  | Sum.inr b :: l => let p := pairWordTests l F H
                     (p.1,bumpMultiplyTest b.1 b.2 p.2)

def pairWordFunction (l : List (PairTestIndex G)) :
    BoundedContinuousFunction (CylinderCoordinates (PairTestIndex G)) ℝ :=
  (l.map cylinderCoordinate).prod

omit [Countable G] in
theorem pairWordTests_eval (l : List (PairTestIndex G)) (F H : TestForm G)
    (i : RowIndex G × RowIndex G) :
    i.1.eval (pairWordTests l F H).1.charts * i.2.eval (pairWordTests l F H).2.charts =
      pairWordFunction l (pathPairCoordinates (rowPairPaths i)) *
        (i.1.eval F.charts * i.2.eval H.charts) := by
  induction l with
  | nil => simp [pairWordTests,pairWordFunction]
  | cons j l ih =>
      rcases j with a | b
      · simp only [pairWordTests,bumpMultiplyTest_eval,pairWordFunction,List.map_cons,List.prod_cons,
          BoundedContinuousFunction.mul_apply]
        change pathTest i.1.path a.1 a.2 * _ * _ =
          pathTest i.1.path a.1 a.2 * _ * _
        rw [mul_assoc,ih]
        simp [pairWordFunction,mul_assoc]
      · simp only [pairWordTests,bumpMultiplyTest_eval,pairWordFunction,List.map_cons,List.prod_cons,
          BoundedContinuousFunction.mul_apply]
        change _ * (pathTest i.2.path b.1 b.2 * _) =
          pathTest i.2.path b.1 b.2 * _ * _
        rw [mul_left_comm,ih]
        simp [pairWordFunction,mul_assoc]

omit [Group G] [Countable G] in
theorem cylinder_monomial_span (f : BoundedContinuousFunction (CylinderCoordinates (PairTestIndex G)) ℝ)
    (hf : f ∈ cylinderPolynomials (PairTestIndex G)) :
    f ∈ Submodule.span ℝ (Set.range (pairWordFunction (G := G))) := by
  have hstar : star (Set.range (cylinderCoordinate (ι := PairTestIndex G))) =
      Set.range (cylinderCoordinate (ι := PairTestIndex G)) := by
    have he : ∀ g : BoundedContinuousFunction (CylinderCoordinates (PairTestIndex G)) ℝ,
        star g=g := by
      intro g
      ext x
      exact star_trivial _
    ext f
    constructor
    · intro hf
      have h := Set.mem_star.mp hf
      simpa [he] using h
    · intro hf
      exact Set.mem_star.mpr (by simpa [he] using hf)
  have hh : (cylinderPolynomials (PairTestIndex G)).toSubalgebra.toSubmodule =
      Submodule.span ℝ (Submonoid.closure
        (Set.range (cylinderCoordinate (ι := PairTestIndex G))) : Set _) := by
    rw [cylinderPolynomials, StarAlgebra.adjoin_eq_span,hstar,Set.union_self]
  apply Submodule.span_mono _ (show f ∈ _ by rw [← hh]; exact hf)
  intro f hf
  obtain ⟨l,hl,rfl⟩ := Submonoid.exists_list_of_mem_closure hf
  clear hf
  have h : ∃ m : List (PairTestIndex G), m.map cylinderCoordinate = l := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons f l ih =>
        obtain ⟨a,ha⟩ := hl f List.mem_cons_self
        obtain ⟨m,hm⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact ⟨a::m,by simp [ha,hm]⟩
  obtain ⟨m,hm⟩ := h
  exact ⟨m,by simp [pairWordFunction,hm]⟩

end Novikov.Sampling

namespace Novikov

open Set MeasureTheory MeasureTheory.VectorMeasure Sampling
open scoped VectorMeasure
open Novikov.PathCalculus

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

theorem separation_of_bounded_tests
    (μ ν : VectorMeasure (RowIndex G × RowIndex G) D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (htests : ∀ F H : TestForm G,
      Measurable (fun i : RowIndex G × RowIndex G => i.1.eval F.charts * i.2.eval H.charts) →
      (∃ C : ℝ, ∀ i : RowIndex G × RowIndex G, ‖i.1.eval F.charts * i.2.eval H.charts‖ ≤ C) →
      (∫ᵛ i, i.1.eval F.charts * i.2.eval H.charts ∂•μ) =
      (∫ᵛ i, i.1.eval F.charts * i.2.eval H.charts ∂•ν)) :
    μ = ν := by
  let Δ := μ-ν
  have : IsFiniteMeasure Δ.variation := isFiniteMeasure_of_le _ variation_sub_le
  apply separation_of_differential_polynomials μ ν
  intro k l a b L f hf
  let η : RowIndex G × RowIndex G → ℝ :=
    fun i => differentialProduct a i.1 * differentialProduct b i.2
  have hη : Measurable η :=
    ((differentialProduct_measurable a).comp measurable_fst).mul
      ((differentialProduct_measurable b).comp measurable_snd)
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * Fintype.card (Equiv.Perm (Fin l))
  have hC : 0 ≤ C := by positivity
  have hηb (i : RowIndex G × RowIndex G) : ‖η i‖ ≤ C := by
    unfold η C
    rw [norm_mul]
    exact mul_le_mul (differentialProduct_bound _ _) (differentialProduct_bound _ _) (norm_nonneg _) (by positivity)
  have hiη : Δ.Integrable η :=
    Integrable.of_bound hη.aestronglyMeasurable C (ae_of_all _ hηb)
  let δ := differentialMeasure Δ η
  have : IsFiniteMeasure δ.variation := differentialMeasure_finite Δ η hiη
  let ξ := (δ.map rowPairPaths).map pathPairCoordinates
  have : IsFiniteMeasure ξ.variation := inferInstance
  let ζ := ξ.mapRange (L : D →+ ℝ) L.continuous
  have : IsFiniteMeasure ζ.variation := scalarMeasure_finite ξ L
  let coord := pathPairCoordinates ∘ (rowPairPaths (G := G))
  have hcoord : Measurable coord := pathPairCoordinates_measurable.comp rowPairPaths_measurable
  let E := BoundedContinuousFunction (CylinderCoordinates (PairTestIndex G)) ℝ
  have hfi (w : E) : ζ.Integrable (fun x => w x) :=
    Integrable.of_bound w.continuous.measurable.aestronglyMeasurable ‖w‖ (ae_of_all _ w.norm_coe_le_norm)
  have ht (w : E) :
      (∫ᵛ x, w x ∂<•ζ) = L (∫ᵛ i, w (coord i) * η i ∂•Δ) := by
    rw [integral_scalarMeasure_bounded ξ L w w.continuous.measurable ‖w‖ (norm_nonneg _) w.norm_coe_le_norm]
    have h1 : (δ.map rowPairPaths).Integrable (fun x => w (pathPairCoordinates x)) :=
      Integrable.of_bound (w.continuous.measurable.comp pathPairCoordinates_measurable).aestronglyMeasurable
        ‖w‖ (ae_of_all _ fun x => w.norm_coe_le_norm _)
    have h2 : δ.Integrable (fun x => w (coord x)) :=
      Integrable.of_bound (w.continuous.measurable.comp hcoord).aestronglyMeasurable
        ‖w‖ (ae_of_all _ fun x => w.norm_coe_le_norm _)
    unfold ξ
    rw [VectorMeasure.integral_map pathPairCoordinates_measurable w.continuous.measurable.aestronglyMeasurable h1,
      VectorMeasure.integral_map (B := ContinuousLinearMap.lsmul ℝ ℝ (E := D))
        (f := fun x : Path G × Path G => w (pathPairCoordinates x)) rowPairPaths_measurable
        (w.continuous.measurable.comp pathPairCoordinates_measurable).aestronglyMeasurable h2]
    change L (∫ᵛ x, w (coord x) ∂•(differentialMeasure Δ η)) = _
    rw [integral_density_bounded Δ η hiη (fun x => w (coord x))
      (w.continuous.measurable.comp hcoord) ‖w‖ (norm_nonneg _) (fun x => w.norm_coe_le_norm _)]
  have hzero (w : List (PairTestIndex G)) : ∫ᵛ x, pairWordFunction w x ∂<•ζ = 0 := by
    let p := pairWordTests w (bumpWedgeTest a) (bumpWedgeTest b)
    have he (i : RowIndex G × RowIndex G) :
        i.1.eval p.1.charts * i.2.eval p.2.charts = (pairWordFunction w) (coord i) * η i := by
      rw [show p = pairWordTests w (bumpWedgeTest a) (bumpWedgeTest b) from rfl,pairWordTests_eval,
        bumpWedgeTest_eval,bumpWedgeTest_eval]
      rfl
    have he' : (fun i => i.1.eval p.1.charts * i.2.eval p.2.charts) =
        fun i => (pairWordFunction w) (coord i) * η i := funext he
    have hM : Measurable (fun i => (pairWordFunction w) (coord i) * η i) :=
      ((pairWordFunction w).continuous.measurable.comp hcoord).mul hη
    have hb (i : RowIndex G × RowIndex G) : ‖(pairWordFunction w) (coord i)*η i‖ ≤ ‖pairWordFunction w‖ * C := by
      rw [norm_mul]
      exact mul_le_mul ((pairWordFunction w).norm_coe_le_norm _) (hηb i) (norm_nonneg _) (norm_nonneg _)
    have hμ : μ.Integrable (fun i => (pairWordFunction w) (coord i)*η i) :=
      Integrable.of_bound hM.aestronglyMeasurable _ (ae_of_all _ hb)
    have hν : ν.Integrable (fun i => (pairWordFunction w) (coord i)*η i) :=
      Integrable.of_bound hM.aestronglyMeasurable _ (ae_of_all _ hb)
    have hh := htests p.1 p.2 (he'.symm ▸ hM)
      ⟨‖pairWordFunction w‖ * C,fun i => by rw [he i]; exact hb i⟩
    rw [he'] at hh
    rw [ht (pairWordFunction w)]
    unfold Δ
    rw [VectorMeasure.integral_sub_vectorMeasure hμ hν,hh,sub_self,_root_.map_zero]
  change ∫ᵛ x, f x ∂<•ζ = 0
  have hspan := cylinder_monomial_span f hf
  clear hf
  induction hspan using Submodule.span_induction with
  | mem w hw =>
      obtain ⟨l,rfl⟩ := hw
      exact hzero l
  | zero => simp
  | add w z hw hz ihw ihz =>
      simp only [BoundedContinuousFunction.add_apply]
      rw [VectorMeasure.integral_fun_add (hfi w) (hfi z),ihw,ihz,add_zero]
  | smul c w hw ih =>
      simp only [BoundedContinuousFunction.smul_apply]
      rw [VectorMeasure.integral_fun_smul,ih,smul_zero]

theorem separation
    (μ ν : VectorMeasure (RowIndex G × RowIndex G) D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (htests : ∀ F H : TestForm G,
      (∫ᵛ i, i.1.eval F.charts * i.2.eval H.charts ∂•μ) =
      (∫ᵛ i, i.1.eval F.charts * i.2.eval H.charts ∂•ν)) :
    μ = ν := by
  exact separation_of_bounded_tests μ ν (fun F H _ _ => htests F H)

end Novikov

namespace Novikov

open MeasureTheory MeasureTheory.VectorMeasure
open scoped VectorMeasure
open Novikov.PathCalculus Sampling

variable {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

end Novikov
