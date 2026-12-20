module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.ProjectionWeightedProduct
public import Novikov.ProjectionSampleClass
public import Novikov.ProjectionGradeSample

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling IntegratedWords Filter
open scoped Matrix.Norms.Operator Classical

namespace ProjectionWeightedProduct

variable (W : ProjectionWeightedProduct)

def rightTransformed : W.ProductIndex → AdmissibleSeries
  | ⟨i,k,j,a,b⟩ => parityTransform (W.terms i k)[a].1 (W.terms k j)[b].2.2

theorem normalTerms (i j : Fin 4) : NormalProjectionTerms (W.terms i j) :=
  fun b hb => ⟨W.normal i j b hb,W.support i j b hb⟩

theorem syntaxBounds : ∃ D T s, 1 ≤ D ∧ 1 ≤ T ∧ W.SyntaxBounds D T s := by
  let L : W.EntryIndex ⊕ W.ProductIndex ⊕ (Fin 4 × Fin 4 × ParityIndex) →
      RawFamily ProjectionPathTime :=
    Sum.elim (fun a => constantFamily _ (W.entryTerm a).2.2.1)
      (Sum.elim (fun z => constantFamily _ (W.productTerm z).1)
        fun t => weightedGradeFamily t.2.2 (W.terms t.1 t.2.1))
  have ha : ∀ i, IsAdmissibleFamily (L i) := by
    rintro (a|z|t)
    · exact constantFamily_admissible _ (W.entryTerm a).2.2.2
    · exact constantFamily_admissible _ (W.productTerm z).2
    · exact weightedGradeFamily_admissible _ _
  obtain ⟨D,T,s,hD,hT,hL⟩ := kernelSyntax_finite L ha
  refine ⟨D,T,s,hD,hT,⟨?_,?_,?_⟩⟩
  · intro i j a
    rw [← familyAt_constant (W.terms i j)[a].2.2.1 curvedTime]
    exact hL (.inl ⟨i,j,a⟩) curvedTime
  · intro i k j a b
    rw [← familyAt_constant (W.product i k j a b).1 curvedTime]
    exact hL (.inr (.inl ⟨i,k,j,a,b⟩)) curvedTime
  · intro v i j g
    rw [← familyAt_weightedGrade]
    exact hL (.inr (.inr (i,j,g))) v

theorem weightBounds :
    ∃ (K : ℕ) (M : ℝ), 0 ≤ M ∧ (∀ i j, (W.terms i j).length ≤ K) ∧
      ∀ (v : ProjectionPathTime) i j (a : Fin (W.terms i j).length), ‖(W.terms i j)[a].2.1 v‖ ≤ M := by
  obtain ⟨K,hK⟩ := (Set.finite_range fun i : Fin 4 × Fin 4 => (W.terms i.1 i.2).length).bddAbove
  obtain ⟨M,hM⟩ := (Set.finite_range fun a : W.EntryIndex => ‖(W.entryTerm a).2.1‖).bddAbove
  refine ⟨K,max 0 M,le_max_left _ _,fun i j => hK ⟨(i,j),rfl⟩,?_⟩
  intro v i j a
  exact (ContinuousMap.norm_coe_le_norm _ _).trans
    ((hM ⟨⟨i,j,a⟩,rfl⟩).trans (le_max_right _ _))

end ProjectionWeightedProduct

end Novikov.PathCalculus
