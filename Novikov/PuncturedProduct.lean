module

public import Novikov.ContractibleHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology unitInterval ContinuousMap

namespace Novikov

universe u

variable (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

abbrev puncturedSpace := {x : E // x ≠ 0}

def puncturedProductSlit (ε : ℝ) : Set (ℝ × E) := {x | 0 < ε*x.1 ∨ x.2 ≠ 0}

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma puncturedProductSlit_starConvex (ε : ℝ) (hε : ε ≠ 0) :
    StarConvex ℝ (ε,(0 : E)) (puncturedProductSlit E ε) := by
  intro y hy a b ha hb hab
  change 0 < ε * (a*ε+b*y.1) ∨ a • (0 : E)+b • y.2 ≠ 0
  by_cases hb0 : b = 0
  · left
    have ha1 : a = 1 := by linarith
    rw [hb0,ha1]
    simpa using mul_self_pos.mpr hε
  · have hbpos := lt_of_le_of_ne hb (Ne.symm hb0)
    rcases hy with hy | hy
    · left
      have hpos : 0 < b*(ε*y.1) := mul_pos hbpos hy
      have hnonneg : 0 ≤ a*(ε*ε) := mul_nonneg ha (mul_self_nonneg ε)
      rw [mul_add,show ε*(a*ε)=a*(ε*ε) by ring,show ε*(b*y.1)=b*(ε*y.1) by ring]
      linarith
    · right
      rw [smul_zero,zero_add]
      exact smul_ne_zero hb0 hy

omit [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma puncturedProductSlit_subset (ε : ℝ) : puncturedProductSlit E ε ⊆ Set.ofPred (fun x : ℝ × E => x ≠ 0) := by
  intro x hx hzero
  subst x
  rcases hx with hx | hx
  · change 0 < ε * 0 at hx
    linarith
  · exact hx rfl

omit [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma puncturedProductSlit_open (ε : ℝ) : IsOpen (puncturedProductSlit E ε) := by
  change IsOpen (Set.ofPred (fun x : ℝ × E => 0 < ε*x.1) ∪ Set.ofPred (fun x : ℝ × E => x.2 ≠ 0))
  exact (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union (isOpen_ne_fun continuous_snd continuous_const)

def puncturedProductCover (ε : ℝ) : Set (puncturedSpace (ℝ×E)) :=
  (Subtype.val : puncturedSpace (ℝ×E) → ℝ×E) ⁻¹' puncturedProductSlit E ε

omit [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma puncturedProductCover_open (ε : ℝ) : IsOpen (puncturedProductCover E ε) :=
  (puncturedProductSlit_open E ε).preimage continuous_subtype_val

omit [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma puncturedProductCover_union : puncturedProductCover E 1 ∪ puncturedProductCover E (-1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x.1.2 = 0
  · have hx₁ : x.1.1 ≠ 0 := fun h => x.2 (Prod.ext h hx)
    rcases lt_or_gt_of_ne hx₁ with h | h
    · right
      left
      linarith
    · left
      left
      linarith
  · left
    exact Or.inr hx

def puncturedProductCoverHomeomorph (ε : ℝ) : puncturedProductCover E ε ≃ₜ puncturedProductSlit E ε where
  toFun x := ⟨x.1.1,x.2⟩
  invFun x := ⟨⟨x.1,puncturedProductSlit_subset E ε x.2⟩,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

omit [T2Space E] in
lemma puncturedProductCover_contractible (ε : ℝ) (hε : ε ≠ 0) : ContractibleSpace (puncturedProductCover E ε) := by
  have : ContractibleSpace (puncturedProductSlit E ε) :=
    (puncturedProductSlit_starConvex E ε hε).contractibleSpace ⟨(ε,0),Or.inl (mul_self_pos.mpr hε)⟩
  exact (puncturedProductCoverHomeomorph E ε).contractibleSpace

omit [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma puncturedProductCover_inter_iff (x : puncturedSpace (ℝ×E)) :
    x ∈ puncturedProductCover E 1 ∩ puncturedProductCover E (-1) ↔ x.1.2 ≠ 0 := by
  constructor
  · intro hx hzero
    rcases hx.1 with h | h
    · rcases hx.2 with h' | h'
      · change 0 < (1:ℝ)*x.1.1 at h
        change 0 < (-1:ℝ)*x.1.1 at h'
        linarith
      · exact h' hzero
    · exact h hzero
  · intro h
    exact ⟨Or.inr h,Or.inr h⟩

def puncturedProductIntersectionHomeomorph : (puncturedProductCover E 1 ∩ puncturedProductCover E (-1) : Set (puncturedSpace (ℝ×E))) ≃ₜ (ℝ × puncturedSpace E) where
  toFun x := (x.1.1.1,⟨x.1.1.2,(puncturedProductCover_inter_iff E x.1).mp x.2⟩)
  invFun x := ⟨⟨(x.1,x.2.1),fun h => x.2.2 (congrArg Prod.snd h)⟩,⟨Or.inr x.2.2,Or.inr x.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _).subtype_mk _

def realProductHomotopyEquiv (Y : Type u) [TopologicalSpace Y] : (ℝ × Y) ≃ₕ Y where
  toFun := ⟨Prod.snd,continuous_snd⟩
  invFun := ⟨fun y => (0,y),continuous_const.prodMk continuous_id⟩
  left_inv := ⟨{
    toFun := fun t => ((t.1 : ℝ)*t.2.1,t.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp
  }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl _⟩

def puncturedProductIntersectionHomotopyEquiv :
    (puncturedProductCover E 1 ∩ puncturedProductCover E (-1) : Set (puncturedSpace (ℝ×E))) ≃ₕ puncturedSpace E :=
  (puncturedProductIntersectionHomeomorph E).toHomotopyEquiv.trans (realProductHomotopyEquiv (puncturedSpace E))

end Novikov
