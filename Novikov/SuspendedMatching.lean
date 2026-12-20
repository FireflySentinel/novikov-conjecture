module

public import Novikov.SuspensionFunctor
public import Novikov.VanishingMatching
public import Novikov.VanishingCellFiltration

@[expose] public section

noncomputable section

open scoped Classical Matrix Pointwise
open Bost Matrix Set Topology

namespace Bost.CrossedProduct

open Novikov Novikov.Cut

variable {G A X ι Y : Type*} [Group G] [MulAction G X] [Fintype ι]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]
  [TopologicalSpace Y]

instance matchingAlgebraContinuousStar (x : ι→X) : ContinuousStar (matchingAlgebra α x) where
  continuous_star := (continuous_star.comp continuous_subtype_val).subtype_mk _

theorem orbitBlockEquiv_continuous (x : ι→X) : Continuous (orbitBlockEquiv α x) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous fun P=>orbitAssembleMatrix α x P i j
  simp only [orbitAssembleMatrix_apply]
  split
  · rename_i h
    have hc : Continuous (fun P : ∀ c : RowOrbits (G:=G) x, matchingAlgebra α (componentLabels (G:=G) x c) =>
        (P (rowComponent (G:=G) x i)).val) :=
      continuous_subtype_val.comp (continuous_apply _)
    exact hc.matrix_elem ⟨i,rfl⟩ ⟨j,h.symm⟩
  · exact continuous_const

theorem orbitBlockEquiv_symm_continuous (x : ι→X) : Continuous (orbitBlockEquiv α x).symm := by
  apply continuous_pi
  intro c
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact continuous_subtype_val.matrix_elem i.val j.val

open scoped Matrix.Norms.Elementwise in
theorem stabilizerMatrixAlgEquiv_symm_norm (x : X) (s : ι→G)
    (M : Matrix ι ι (CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype))) :
    ‖(stabilizerMatrixAlgEquiv α x s).symm M‖=‖M‖ := by
  let e := stabilizerMatrixAlgEquiv α x s
  have h (i j : ι) : ‖(e.symm M).val i j‖=‖M i j‖ := by
    change ‖translate α (s i)⁻¹ (s j)⁻¹ (extend (MulAction.stabilizer G x).subtype Subtype.val_injective (M i j))‖=‖M i j‖
    rw [norm_translate]
    exact norm_extend (α:=α) (MulAction.stabilizer G x).subtype Subtype.val_injective (M i j)
  change ‖(e.symm M).val‖=‖M‖
  apply le_antisymm
  · apply (Matrix.norm_le_iff (norm_nonneg _)).2
    intro i j
    rw [h]
    exact Matrix.norm_entry_le_entrywise_sup_norm M
  · apply (Matrix.norm_le_iff (norm_nonneg _)).2
    intro i j
    rw [← h]
    exact Matrix.norm_entry_le_entrywise_sup_norm (e.symm M).val

open scoped Matrix.Norms.Elementwise in
theorem stabilizerMatrixAlgEquiv_symm_isometry (x : X) (s : ι→G) :
    Isometry (stabilizerMatrixAlgEquiv α x s).symm :=
  AddMonoidHomClass.isometry_of_norm _ (stabilizerMatrixAlgEquiv_symm_norm α x s)

open scoped Matrix.Norms.Elementwise in
theorem stabilizerMatrixAlgEquiv_symm_continuous (x : X) (s : ι→G) :
    Continuous (stabilizerMatrixAlgEquiv α x s).symm := (stabilizerMatrixAlgEquiv_symm_isometry α x s).continuous

open scoped Matrix.Norms.Elementwise in
theorem stabilizerMatrixAlgEquiv_continuous (x : X) (s : ι→G) :
    Continuous (stabilizerMatrixAlgEquiv α x s) := by
  let e := stabilizerMatrixAlgEquiv α x s
  have he := (stabilizerMatrixAlgEquiv_symm_isometry α x s).isEmbedding.isInducing
  apply he.continuous_iff.mpr
  change Continuous (e.symm ∘ e)
  convert continuous_id using 1
  funext a
  exact e.symm_apply_apply a

end Bost.CrossedProduct

namespace Novikov.Cut

section SuspensionInstances

variable {Y D : Type*} [TopologicalSpace Y] [NonUnitalNormedRing D] [NormedSpace ℂ D] [CompleteSpace D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

instance suspensionContinuousStar : ContinuousStar (onePointVanishing Y D) where
  continuous_star := by
    have hc : Continuous (fun f : C(OnePoint Y,D)=>star f) :=
      (⟨star,continuous_star⟩ : C(D,D)).continuous_postcomp
    exact (hc.comp continuous_subtype_val).subtype_mk _

instance suspensionComplete : CompleteSpace (onePointVanishing Y D) := by
  have h : IsClosed ({a : C(OnePoint Y,D) | a OnePoint.infty=0} : Set C(OnePoint Y,D)) :=
    isClosed_singleton.preimage (continuous_eval_const _)
  have he : (onePointVanishing Y D : Set C(OnePoint Y,D))={a | a OnePoint.infty=0} := by
    ext a
    constructor
    · intro ha
      exact ha OnePoint.infty rfl
    · intro ha y hy
      have he : y=OnePoint.infty := hy
      subst y
      exact ha
  rw [← he] at h
  exact h.completeSpace_coe

end SuspensionInstances

section SuspensionWitt

variable {Y E D : Type*} [TopologicalSpace Y]
  [TopologicalSpace E] [NonUnitalRing E] [IsTopologicalRing E] [StarRing E] [ContinuousStar E]
  [Module ℂ E] [ContinuousSMul ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]
  [TopologicalSpace D] [NonUnitalRing D] [IsTopologicalRing D] [StarRing D] [ContinuousStar D]
  [Module ℂ D] [ContinuousSMul ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

private theorem suspensionWitt_vanishes_of_equiv (e : E ≃⋆ₐ[ℂ] D) (he : Continuous e)
    (he' : Continuous e.symm) (h : Subsingleton (ReducedRationalWitt (onePointVanishing Y D))) :
    Subsingleton (ReducedRationalWitt (onePointVanishing Y E)) := by
  let := h
  exact (reducedRationalWittEquiv (suspensionMapEquiv (Y := Y) e he he')).injective.subsingleton

end SuspensionWitt

section SuspensionPiWitt

variable {Y I : Type*} [TopologicalSpace Y] [Fintype I] {F : I → Type*}
  [∀ i, TopologicalSpace (F i)] [∀ i, NonUnitalRing (F i)] [∀ i, IsTopologicalRing (F i)]
  [∀ i, StarRing (F i)] [∀ i, ContinuousStar (F i)] [∀ i, Module ℂ (F i)]
  [∀ i, ContinuousSMul ℂ (F i)] [∀ i, IsScalarTower ℂ (F i) (F i)]
  [∀ i, SMulCommClass ℂ (F i) (F i)] [∀ i, StarModule ℂ (F i)]

private theorem suspendedPi_vanishes
    (h : ∀ i, Subsingleton (ReducedRationalWitt (onePointVanishing Y (F i)))) :
    Subsingleton (ReducedRationalWitt (onePointVanishing Y (∀ i, F i))) := by
  let := reducedWitt_pi_vanishes (fun i => onePointVanishing Y (F i)) h
  exact (reducedRationalWittEquiv (suspensionPiEquiv (Y := Y) (F := F))).injective.subsingleton

end SuspensionPiWitt

variable {G A X ι Y : Type*} [Group G] [MulAction G X] [Fintype ι] [DecidableEq ι]
  [NonUnitalCStarAlgebra A] (α : IsometricAction ℂ G A) [α.PreservesStar]
  [TopologicalSpace Y]

theorem suspended_stabilizer_vanishes (x : X) (s : ι→G) (k : ι)
    (h : Subsingleton (ReducedRationalWitt (onePointVanishing Y
      (CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype))))) :
    Subsingleton (ReducedRationalWitt (onePointVanishing Y
      (CrossedProduct.matchingAlgebra α (fun i=>s i • x)))) := by
  let D := CrossedProduct (α.restrict (MulAction.stabilizer G x).subtype)
  let _ : Subsingleton (ReducedRationalWitt (Matrix ι ι (onePointVanishing Y D))) :=
    reducedWitt_matrix_vanishes k h
  have hMatrix : Subsingleton (ReducedRationalWitt (onePointVanishing Y (Matrix ι ι D))) :=
    (reducedRationalWittEquiv (matrixSuspensionEquiv (Y:=Y) (d:=ι) (E:=D))).injective.subsingleton
  exact suspensionWitt_vanishes_of_equiv (Y := Y)
    (E := CrossedProduct.matchingAlgebra α (fun i => s i • x)) (D := Matrix ι ι D)
    (CrossedProduct.stabilizerMatrixAlgEquiv α x s)
    (CrossedProduct.stabilizerMatrixAlgEquiv_continuous α x s)
    (CrossedProduct.stabilizerMatrixAlgEquiv_symm_continuous α x s) hMatrix

private theorem suspended_matching_component_vanishes (x : ι → X)
    (hFinite : ∀ i, Finite (MulAction.stabilizer G (x i)))
    (h : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing Y (CrossedProduct (α.restrict H.subtype)))))
    (c : CrossedProduct.RowOrbits (G := G) x) :
    Subsingleton (ReducedRationalWitt (onePointVanishing Y
      (CrossedProduct.matchingAlgebra α (CrossedProduct.componentLabels (G := G) x c)))) := by
  let i := CrossedProduct.componentRepresentative (G := G) x c
  let C := CrossedProduct.ComponentRows (G := G) x c
  let k : C := ⟨i, CrossedProduct.componentRepresentative_mem x c⟩
  let s := CrossedProduct.componentTranslation (G := G) x c
  have hs : (fun j : C => s j • x i) = CrossedProduct.componentLabels (G := G) x c :=
    funext (CrossedProduct.componentTranslation_smul x c)
  have hC := suspended_stabilizer_vanishes (Y := Y) α (x i) s k (h (MulAction.stabilizer G (x i)) (hFinite i))
  exact (congrArg (fun y : C → X => Subsingleton (ReducedRationalWitt (onePointVanishing Y
    (CrossedProduct.matchingAlgebra α y)))) hs).mp hC

theorem suspended_matching_vanishes (x : ι→X)
    (hFinite : ∀ i, Finite (MulAction.stabilizer G (x i)))
    (h : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing Y (CrossedProduct (α.restrict H.subtype))))) :
    Subsingleton (ReducedRationalWitt (onePointVanishing Y (CrossedProduct.matchingAlgebra α x))) := by
  let F : CrossedProduct.RowOrbits (G:=G) x → Type _ := fun c=>CrossedProduct.matchingAlgebra α (CrossedProduct.componentLabels (G:=G) x c)
  have hProduct := suspendedPi_vanishes (Y := Y) (F := F)
    (suspended_matching_component_vanishes (Y := Y) α x hFinite h)
  exact suspensionWitt_vanishes_of_equiv (Y := Y) (E := CrossedProduct.matchingAlgebra α x)
    (D := ∀ c, F c) (CrossedProduct.orbitBlockEquiv α x).symm
    (CrossedProduct.orbitBlockEquiv_symm_continuous α x) (CrossedProduct.orbitBlockEquiv_continuous α x) hProduct

theorem cellMatching_suspension_vanishes {m : ℕ} (p : CellPattern m) (z : ι→EFin G) (hp : cellPositive p)
    (h : ∀ H : Subgroup G, Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (CellCoord p→ℝ) (CrossedProduct (α.restrict H.subtype))))) :
    Subsingleton (ReducedRationalWitt (onePointVanishing (CellCoord p→ℝ) (cellMatching (α:=α) p z))) := by
  have hx : (0 : CellCoord p→ℝ)∈Metric.ball 0 1 := by simp
  have hi := cellChart_mem_interior p hx
  have hz := (cellInterior_off_zero _ hi).mpr hp
  have he := cellLabels_interior p z hi
  have h' := suspended_matching_vanishes (Y:=CellCoord p→ℝ) α (cutLabels z (cellChart p 0))
    (cutLabels_stabilizer_finite z hz) h
  exact (congrArg (fun x : ι→Fin m→Set G=>Subsingleton (ReducedRationalWitt
    (onePointVanishing (CellCoord p→ℝ) (CrossedProduct.matchingAlgebra α x)))) he).mp h'

end Novikov.Cut
