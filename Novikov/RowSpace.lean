module

public import NovikovDefinitions.Rows

public import Novikov.ReducedCharts
public import Novikov.PathSeparation
public import Novikov.PathTests

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory Set
open Novikov.Sampling

variable {G : Type*} {n : ℕ}

theorem openCuts_open (n : ℕ) : IsOpen {v : Fin n → ℝ | Chart.Interior v} := by
  have eq : {v : Fin n → ℝ | Chart.Interior v} =
      (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {v | v i < v j}) ∩
        (⋂ i : Fin n, {v | v i ∈ Ioo (-1 : ℝ) 0}) := by
    ext v
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Chart.Interior, mem_Ioo]
    exact ⟨fun h => ⟨fun _ _ hij => h.1 hij,h.2⟩,fun h => ⟨fun i j => h.1 i j,h.2⟩⟩
  rw [eq]
  apply IsOpen.inter
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt (continuous_apply i) (continuous_apply j)
  · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

instance openCuts_standard (n : ℕ) : StandardBorelSpace (OpenCuts n) :=
  (openCuts_open n).measurableSet.standardBorel

theorem labelChart_reduced (l : JumpLabels G n) (v : OpenCuts n) :
    (labelChart l v).Reduced := ⟨v.property,l.property⟩

theorem labelChart_path_measurable (l : JumpLabels G n) :
    Measurable fun v : OpenCuts n => (labelChart l v).path := by
  change @Measurable _ _ _ (MeasurableSpace.comap pathTestCoordinates _) _
  rw [measurable_comap_iff]
  have eq : (pathTestCoordinates ∘ fun v : OpenCuts n => (labelChart l v).path) =
      (chartCoordinates l.val ∘ Subtype.val) :=
    funext fun v => (chartCoordinates_eq_pathCoordinates (labelChart l v)).symm
  rw [eq]
  exact measurable_pi_iff.mpr (fun j =>
    ((continuous_apply j).comp ((chartCoordinates_continuous l.val).comp continuous_subtype_val)).measurable)

theorem labelChart_path_injective (l : JumpLabels G n) :
    Function.Injective fun v : OpenCuts n => (labelChart l v).path := by
  intro v w h
  exact Subtype.ext (congrArg Chart.cuts ((labelChart_reduced l v).unique
    (labelChart_reduced l w) h))

theorem measurable_of_sigma {ι E : Type*} {U : ι → Type*}
    [MeasurableSpace E] [∀ i, MeasurableSpace (U i)] {f : (Σ i, U i) → E}
    (h : ∀ i, Measurable fun x => f ⟨i,x⟩) : Measurable f := by
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.mpr fun i => h i hS

theorem measurable_sigma_mk {ι : Type*} {U : ι → Type*}
    [∀ i, MeasurableSpace (U i)] (i : ι) : Measurable (Sigma.mk (β := U) i) := by
  intro S hS
  exact MeasurableSpace.measurableSet_iInf.mp hS i

namespace RowIndex

theorem weight_pos {ζ : ℝ} (hζ : 0 < ζ) {N : ℕ} (hN : 0 < N)
    (κ : ℝ) (V : Path G → ℝ) (i : RowIndex G) : 0 < i.weight κ ζ N V := by
  unfold weight
  positivity

theorem reduced (i : RowIndex G) : i.chart.Reduced := labelChart_reduced _ _

theorem card_jumps (i : RowIndex G) : i.path.jumps.card = i.1.1 :=
  i.reduced.card_jumps

theorem monomial_axes (i : RowIndex G) : i.monomial ⊆ chartAxes i.1.1 := by
  intro j hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hj
  change (k.val:ℤ) ∈ Finset.Ico 0 (i.1.1:ℤ)
  rw [Finset.mem_Ico]
  omega

theorem ext {i j : RowIndex G} (hp : i.path = j.path) (hm : i.monomial = j.monomial) :
    i = j := by
  have he : i.1.1 = j.1.1 := i.card_jumps.symm.trans
    ((congrArg (fun p => p.jumps.card) hp).trans j.card_jumps)
  rcases i with ⟨⟨n,l,I⟩,v⟩
  rcases j with ⟨⟨n',l',I'⟩,v'⟩
  change n=n' at he
  subst n'
  have e := (labelChart_reduced l v).unique (labelChart_reduced l' v') hp
  have e₁ : l = l' := Subtype.ext (congrArg Chart.labels e)
  have e₂ : v = v' := Subtype.ext (congrArg Chart.cuts e)
  have e₃ : I = I' := Finset.map_injective (axisIndex _) hm
  subst l' v' I'
  rfl

theorem measurable_path : Measurable (path (G := G)) :=
  measurable_of_sigma fun k => labelChart_path_measurable k.2.1

theorem measurable_monomial : Measurable (monomial (G := G)) :=
  measurable_of_sigma fun k => by
    change Measurable (fun _ : OpenCuts k.1 => k.2.2.map (axisIndex k.1))
    exact measurable_const

theorem embedding [Group G] [Countable G] :
    MeasurableEmbedding (fun i : RowIndex G => (i.path,i.monomial)) := by
  let f : RowIndex G → Path G × Finset ℤ := fun i => (i.path,i.monomial)
  have hinj : Function.Injective f :=
    fun _ _ h => ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hmeas : Measurable f := measurable_path.prodMk measurable_monomial
  refine ⟨hinj,hmeas,?_⟩
  intro S hS
  change MeasurableSet (f '' S)
  have h : f '' S = ⋃ k : RowLabel G, (f ∘ Sigma.mk k) '' ((fun v : OpenCuts k.1 => (⟨k,v⟩ : RowIndex G)) ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨⟨k,v⟩,hv,rfl⟩
      exact mem_iUnion.mpr ⟨k,v,hv,rfl⟩
    · intro hx
      obtain ⟨k,v,hv,rfl⟩ := mem_iUnion.mp hx
      exact ⟨⟨k,v⟩,hv,rfl⟩
  rw [h]
  refine MeasurableSet.iUnion fun k => ?_
  have hmk : Measurable (fun v : OpenCuts k.1 => (⟨k,v⟩ : RowIndex G)) :=
    measurable_sigma_mk (U := fun k : RowLabel G => OpenCuts k.1) k
  exact (hmk hS).image_of_measurable_injOn (hmeas.comp hmk) (hinj.comp sigma_mk_injective).injOn



@[simp] theorem ofPath_path (p : Path G) (I : Finset (Fin p.jumps.card)) :
    (ofPath p I).path = p := Chart.canonical_path p

@[simp] theorem ofPath_monomial (p : Path G) (I : Finset (Fin p.jumps.card)) :
    (ofPath p I).monomial = I.map (axisIndex _) := rfl

end RowIndex

end Novikov.PathCalculus
