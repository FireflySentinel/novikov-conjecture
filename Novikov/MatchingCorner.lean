module

public import Novikov.FiniteResolved

@[expose] public section

noncomputable section

open Matrix Bost Bost.CrossedProduct

namespace Novikov

variable {ι κ R : Type*} [NonUnitalRing R]

def extendMatrix (e : ι ↪ κ) (M : Matrix ι ι R) : Matrix κ κ R :=
  Matrix.of (fun k l => Function.extend e
    (fun i => Function.extend e (M i) 0 l) 0 k)

@[simp] theorem extendMatrix_apply (e : ι ↪ κ) (M : Matrix ι ι R) (i j : ι) :
    extendMatrix e M (e i) (e j) = M i j := by
  simp [extendMatrix, e.injective.extend_apply]

theorem extendMatrix_left_zero (e : ι ↪ κ) (M : Matrix ι ι R) (k l : κ)
    (hk : k ∉ Set.range e) : extendMatrix e M k l = 0 := by
  change Function.extend e (fun i => Function.extend e (M i) 0 l) 0 k = 0
  rw [Function.extend_apply' _ _ _ hk]
  rfl

theorem extendMatrix_right_zero (e : ι ↪ κ) (M : Matrix ι ι R) (k l : κ)
    (hl : l ∉ Set.range e) : extendMatrix e M k l = 0 := by
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    change Function.extend e (fun i => Function.extend e (M i) 0 l) 0 (e i) = 0
    rw [e.injective.extend_apply]
    exact Function.extend_apply' _ _ _ hl
  · exact extendMatrix_left_zero e M k l hk

theorem extendMatrix_zero (e : ι ↪ κ) : extendMatrix e (0 : Matrix ι ι R) = 0 := by
  apply Matrix.ext
  intro k l
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [extendMatrix_apply, Matrix.zero_apply, Matrix.zero_apply]
    · exact extendMatrix_right_zero _ _ _ _ hl
  · exact extendMatrix_left_zero _ _ _ _ hk

theorem extendMatrix_add (e : ι ↪ κ) (M N : Matrix ι ι R) :
    extendMatrix e (M+N) = extendMatrix e M + extendMatrix e N := by
  apply Matrix.ext
  intro k l
  rw [Matrix.add_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      simp only [extendMatrix_apply, Matrix.add_apply]
    · rw [extendMatrix_right_zero _ _ _ _ hl, extendMatrix_right_zero _ _ _ _ hl,
        extendMatrix_right_zero _ _ _ _ hl, add_zero]
  · rw [extendMatrix_left_zero _ _ _ _ hk, extendMatrix_left_zero _ _ _ _ hk,
      extendMatrix_left_zero _ _ _ _ hk, add_zero]

theorem extendMatrix_mul [Fintype ι] [Fintype κ] (e : ι ↪ κ) (M N : Matrix ι ι R) :
    extendMatrix e (M*N) = extendMatrix e M * extendMatrix e N := by
  classical
  apply Matrix.ext
  intro k l
  rw [Matrix.mul_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [extendMatrix_apply, Matrix.mul_apply]
      calc
        _ = ∑ q ∈ Finset.univ.map e, extendMatrix e M (e i) q * extendMatrix e N q (e j) := by
          rw [Finset.sum_map]
          simp only [extendMatrix_apply]
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro q _ hq
          have hn : q ∉ Set.range e := by
            rintro ⟨a, rfl⟩
            exact hq (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
          rw [extendMatrix_right_zero _ _ _ _ hn, zero_mul]
    · rw [extendMatrix_right_zero _ _ _ _ hl]
      simp [extendMatrix_right_zero _ _ _ _ hl]
  · rw [extendMatrix_left_zero _ _ _ _ hk]
    simp [extendMatrix_left_zero _ _ _ _ hk]

theorem extendMatrix_star [StarRing R] (e : ι ↪ κ) (M : Matrix ι ι R) :
    extendMatrix e (star M) = star (extendMatrix e M) := by
  apply Matrix.ext
  intro k l
  rw [Matrix.star_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [extendMatrix_apply, extendMatrix_apply, Matrix.star_apply]
    · rw [extendMatrix_right_zero _ _ _ _ hl, extendMatrix_left_zero _ _ _ _ hl, star_zero]
  · rw [extendMatrix_left_zero _ _ _ _ hk, extendMatrix_right_zero _ _ _ _ hk, star_zero]

theorem extendMatrix_smul [Module ℂ R] (e : ι ↪ κ) (r : ℂ) (M : Matrix ι ι R) :
    extendMatrix e (r • M) = r • extendMatrix e M := by
  apply Matrix.ext
  intro k l
  rw [Matrix.smul_apply]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [extendMatrix_apply, extendMatrix_apply, Matrix.smul_apply]
    · rw [extendMatrix_right_zero _ _ _ _ hl, extendMatrix_right_zero _ _ _ _ hl, smul_zero]
  · rw [extendMatrix_left_zero _ _ _ _ hk, extendMatrix_left_zero _ _ _ _ hk, smul_zero]



theorem extendMatrix_id (M : Matrix ι ι R) : extendMatrix (Function.Embedding.refl ι) M = M := by
  apply Matrix.ext
  intro i j
  exact extendMatrix_apply (Function.Embedding.refl ι) M i j

variable {μ : Type*}

theorem extendMatrix_comp (e : ι ↪ κ) (f : κ ↪ μ) (M : Matrix ι ι R) :
    extendMatrix f (extendMatrix e M) = extendMatrix (e.trans f) M := by
  apply Matrix.ext
  intro k l
  by_cases hk : k ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hk
    by_cases hl : l ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hl
      rw [extendMatrix_apply]
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a,rfl⟩ := hi
        by_cases hj : j ∈ Set.range e
        · obtain ⟨b,rfl⟩ := hj
          exact (extendMatrix_apply e M a b).trans ((extendMatrix_apply (e.trans f) M a b).symm)
        · rw [extendMatrix_right_zero _ _ _ _ hj, extendMatrix_right_zero]
          rintro ⟨a,ha⟩
          exact hj ⟨a,f.injective ha⟩
      · rw [extendMatrix_left_zero _ _ _ _ hi, extendMatrix_left_zero]
        rintro ⟨a,ha⟩
        exact hi ⟨a,f.injective ha⟩
    · rw [extendMatrix_right_zero _ _ _ _ hl, extendMatrix_right_zero]
      rintro ⟨a,ha⟩
      exact hl ⟨e a,ha⟩
  · rw [extendMatrix_left_zero _ _ _ _ hk, extendMatrix_left_zero]
    rintro ⟨a,ha⟩
    exact hk ⟨e a,ha⟩
variable [Fintype ι] [Fintype κ] [Fintype μ]

variable {G A S : Type*} [Group G] [NonUnitalCStarAlgebra A] [MulAction G S]
variable (α : IsometricAction ℂ G A) [α.PreservesStar]


omit [α.PreservesStar] [Fintype κ] in
theorem extendMatrix_matches (e : ι ↪ κ) {x : ι → S} {y : κ → S}
    (h : ∀ i, y (e i) = x i) {M : Matrix ι ι (CrossedProduct α)} (hM : Matches α x M) :
    Matches α y (extendMatrix e M) := by
  intro k l g hg
  by_cases hk : k ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hk
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      rw [extendMatrix_apply]
      exact hM i j g (by simpa [h i, h j] using hg)
    · rw [extendMatrix_right_zero _ _ _ _ hl, CrossedProduct.zero_apply]
  · rw [extendMatrix_left_zero _ _ _ _ hk, CrossedProduct.zero_apply]

def matchingCornerMap (e : ι ↪ κ) {x : ι → S} {y : κ → S} (h : ∀ i, y (e i) = x i) :
    matchingAlgebra α x →⋆ₙₐ[ℂ] matchingAlgebra α y where
  toFun M := ⟨extendMatrix e M.val, extendMatrix_matches α e h M.property⟩
  map_zero' := Subtype.ext (extendMatrix_zero e)
  map_add' M N := Subtype.ext (extendMatrix_add e M.val N.val)
  map_mul' M N := Subtype.ext (extendMatrix_mul e M.val N.val)
  map_smul' r M := Subtype.ext (extendMatrix_smul e r M.val)
  map_star' M := Subtype.ext (extendMatrix_star e M.val)


theorem matchingCornerMap_id (x : ι → S) : matchingCornerMap α (Function.Embedding.refl ι)
    (x := x) (y := x) (fun _ => rfl) = NonUnitalStarAlgHom.id ℂ (matchingAlgebra α x) := by
  apply NonUnitalStarAlgHom.ext
  intro M
  exact Subtype.ext (extendMatrix_id M.val)

theorem matchingCornerMap_comp (e : ι ↪ κ) (f : κ ↪ μ) {x : ι → S} {y : κ → S} {z : μ → S}
    (he : ∀ i, y (e i) = x i) (hf : ∀ j, z (f j) = y j) :
    (matchingCornerMap α f hf).comp (matchingCornerMap α e he) =
      matchingCornerMap α (e.trans f) (fun i => (hf (e i)).trans (he i)) := by
  apply NonUnitalStarAlgHom.ext
  intro M
  exact Subtype.ext (extendMatrix_comp e f M.val)

end Novikov
