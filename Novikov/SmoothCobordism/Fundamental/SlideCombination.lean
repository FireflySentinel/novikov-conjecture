module

public import Novikov.SmoothCobordism.Fundamental.CoreClass
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves

@[expose] public section

noncomputable section

open Set Function Matrix OAI.Topology.SingularHomology

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering Inverse HandleHomology

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {x : c.total}

theorem coverTerm_add_right (A : Set c.total) (n : ℕ)
    (v : MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (a b : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverTerm A n v (a + b) = coverTerm A n v a + coverTerm A n v b := by
  unfold coverTerm Finsupp.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  change v.coeff h • coverAct A n h (a + b) =
    v.coeff h • coverAct A n h a + v.coeff h • coverAct A n h b
  rw [map_add]
  exact smul_add _ _ _

theorem coverTerm_zero_right (A : Set c.total) (n : ℕ)
    (v : MonoidAlgebra ℤ (FundamentalGroup c.total x)) :
    coverTerm A n v (0 : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) = 0 :=
  Finset.sum_eq_zero fun h _ => by
    change v.coeff h • coverAct A n h 0 = 0
    rw [map_zero]
    exact smul_zero _

theorem coverCombination_update_add {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Set c.total)
    (n : ℕ) (u : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : ι → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) (i j : ι) :
    coverCombination A n u (update e i (e i + e j)) =
      coverCombination A n (u ᵥ* (1 + Matrix.single i j 1)) e := by
  have hu : u ᵥ* (1 + Matrix.single i j 1) = u + Pi.single j (u i) := by
    rw [vecMul_add, vecMul_one]
    refine congrArg (u + ·) (funext fun b => ?_)
    change ∑ a, u a * Matrix.single i j (1 : MonoidAlgebra ℤ (FundamentalGroup c.total x)) a b = _
    rw [Finset.sum_eq_single i (fun a _ ha => by
      rw [Matrix.single_apply_of_row_ne ha.symm, mul_zero]) fun h => (h (Finset.mem_univ i)).elim]
    by_cases hb : b = j
    · subst hb
      rw [Matrix.single_apply_same, mul_one, Pi.single_eq_same]
    · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hb), mul_zero, Pi.single_eq_of_ne hb]
  have he : update e i (e i + e j) = e + Pi.single i (e j) := by
    funext b
    by_cases hb : b = i
    · subst hb
      rw [update_self, Pi.add_apply, Pi.single_eq_same]
    · rw [update_of_ne hb, Pi.add_apply, Pi.single_eq_of_ne hb, add_zero]
  change ∑ b, coverTerm A n (u b) (update e i (e i + e j) b) =
    ∑ b, coverTerm A n ((u ᵥ* (1 + Matrix.single i j 1)) b) (e b)
  rw [hu, he]
  simp only [Pi.add_apply, coverTerm_add_right, coverTerm_add, Finset.sum_add_distrib]
  refine congrArg _ ?_
  rw [Finset.sum_eq_single i (fun b _ hb => by
      rw [Pi.single_eq_of_ne hb, coverTerm_zero_right]) fun h => (h (Finset.mem_univ i)).elim,
    Finset.sum_eq_single j (fun b _ hb => by
      rw [Pi.single_eq_of_ne hb]
      rfl) fun h => (h (Finset.mem_univ j)).elim, Pi.single_eq_same, Pi.single_eq_same]

theorem coverCombination_map {ι : Type*} [Fintype ι] {A A' : Set c.total} (n : ℕ)
    (h : MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A'))
    (u : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : ι → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverCombination A' n u (fun a => (Relative.inducedMap ℤ _ _
        (ContinuousMap.id (PathCover x)) h).homologyMap n (e a)) =
      (Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) h).homologyMap n
        (coverCombination A n u e) := by
  have hact : ∀ (γ : FundamentalGroup c.total x)
      (w : Relative.Homology ℤ (coverProj c x ⁻¹' A) n),
      coverAct A' n γ ((Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) h).homologyMap
          n w) =
        (Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) h).homologyMap n
          (coverAct A n γ w) := by
    intro γ w
    have hmap : MapsTo (coverDeck γ) (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A') := fun a ha =>
      h (mapsTo_coverDeck A γ ha)
    exact (relative_apply_comp (ContinuousMap.id (PathCover x)) (coverDeck γ) (coverDeck γ) rfl h
      (mapsTo_coverDeck A' γ) hmap n w).trans (relative_apply_comp (coverDeck γ)
        (ContinuousMap.id (PathCover x)) (coverDeck γ) rfl (mapsTo_coverDeck A γ) h hmap n w).symm
  unfold coverCombination
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  change (u a).coeff γ • coverAct A' n γ
      ((Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) h).homologyMap n (e a)) =
    (Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) h).homologyMap n
      ((u a).coeff γ • coverAct A n γ (e a))
  rw [map_zsmul, hact]

end Novikov.SmoothCobordism.Slide
