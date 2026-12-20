module

public import Novikov.CompactDualityLocalSpaces
public import Novikov.CompactDualityDirectedCover
public import Novikov.ConvexOpenCovers

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex TopologicalSpace
open scoped Classical Topology

namespace Novikov

universe u v

variable {X : TopCat.{u}} [T2Space X]

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_cover (d : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V = Set.univ)
    (hA : HasCompactDuality (TopCat.of U) d) (hB : HasCompactDuality (TopCat.of V) d) (hW : HasCompactDuality (TopCat.of (U∩V : Set X)) d) :
    HasCompactDuality X d := by
  intro z hz
  exact compactDualityGluing z U V hU hV hcov (hA _ (compactHomologyClasses_restrict_nonzero z hz U hU))
    (hB _ (compactHomologyClasses_restrict_nonzero z hz V hV)) (hW _ (compactHomologyClasses_restrict_nonzero z hz (U∩V) (hU.inter hV)))

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_union (d : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hA : HasCompactDuality (TopCat.of U) d) (hB : HasCompactDuality (TopCat.of V) d) (hW : HasCompactDuality (TopCat.of (U∩V : Set X)) d) :
    HasCompactDuality (TopCat.of (U∪V : Set X)) d := by
  let T := U∪V
  let A := (Subtype.val : T → X) ⁻¹' U
  let B := (Subtype.val : T → X) ⁻¹' V
  have ha : IsOpen A := hU.preimage continuous_subtype_val
  have hb : IsOpen B := hV.preimage continuous_subtype_val
  have hc : A∪B = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _,fun _ => x.2⟩
  have eA : U ≃ₜ A := nestedOpenHomeomorph T U Set.subset_union_left
  have eB : V ≃ₜ B := nestedOpenHomeomorph T V Set.subset_union_right
  have eW : (U∩V : Set X) ≃ₜ (A∩B : Set T) := nestedOpenHomeomorph T (U∩V) (Set.inter_subset_left.trans Set.subset_union_left)
  exact hasCompactDuality_cover (X := TopCat.of T) d A B ha hb hc (hasCompactDuality_homeomorph eA hA)
    (hasCompactDuality_homeomorph eB hB) (hasCompactDuality_homeomorph eW hW)

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_directed {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (d : ℕ) (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i)
    (hdual : ∀ i, HasCompactDuality (TopCat.of (U i)) d) : HasCompactDuality X d := by
  intro z hz
  exact compactDuality_directed z U hmono hU hcov (fun i => hdual i _ (compactHomologyClasses_restrict_nonzero z hz (U i) (hU i)))

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_directed_union {ι : Type v} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (d : ℕ) (U : ι → Set X) (hmono : Monotone U) (hU : ∀ i, IsOpen (U i))
    (hdual : ∀ i, HasCompactDuality (TopCat.of (U i)) d) : HasCompactDuality (TopCat.of (⋃ i, U i)) d := by
  let W := ⋃ i, U i
  let V : ι → Set W := fun i => (Subtype.val : W → X) ⁻¹' U i
  have hv : Monotone V := fun i j hij => Set.preimage_mono (hmono hij)
  have hv' : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcov : (Set.univ : Set W) ⊆ ⋃ i, V i := by
    intro x _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.2
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hD (i : ι) : HasCompactDuality (TopCat.of (V i)) d :=
    hasCompactDuality_homeomorph (nestedOpenHomeomorph W (U i) (Set.subset_iUnion U i)) (hdual i)
  exact hasCompactDuality_directed (X := TopCat.of W) d V hv hv' hcov hD

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_finiteOpenUnion {ι : Type v} (d : ℕ) (P : Set X → Prop)
    (hP : ∀ A, P A → IsOpen A ∧ HasCompactDuality (TopCat.of A) d)
    (hInter : ∀ A B, P A → P B → P (A∩B)) (F : Finset ι) (U : ι → Set X) (hU : ∀ i ∈ F, P (U i)) :
    HasCompactDuality (TopCat.of (⋃ i ∈ F, U i)) d := by
  let R (A : Set X) := IsOpen A ∧ HasCompactDuality (TopCat.of A) d
  have hEmpty : R ∅ := ⟨isOpen_empty,hasCompactDuality_empty (TopCat.of (∅ : Set X)) d⟩
  have hUnion (A B : Set X) (hA : R A) (hB : R B) (hW : R (A∩B)) : R (A∪B) :=
    ⟨hA.1.union hB.1,hasCompactDuality_union d A B hA.1 hB.1 hA.2 hB.2 hW.2⟩
  exact (predicate_finite_union_of_intersections R P hInter hP hEmpty hUnion F U hU).2

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_openUnion {ι : Type v} (d : ℕ) (P : Set X → Prop)
    (hP : ∀ A, P A → IsOpen A ∧ HasCompactDuality (TopCat.of A) d)
    (hInter : ∀ A B, P A → P B → P (A∩B)) (U : ι → Set X) (hU : ∀ i, P (U i)) :
    HasCompactDuality (TopCat.of (⋃ i, U i)) d := by
  classical
  let V : Finset ι → Set X := fun F => ⋃ i ∈ F, U i
  have hVm : Monotone V := by
    intro F G h x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hFi,hi⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨h hFi,hi⟩⟩
  have hVo (F : Finset ι) : IsOpen (V F) := isOpen_iUnion (fun i => isOpen_iUnion (fun _ => (hP _ (hU i)).1))
  have hD (F : Finset ι) : HasCompactDuality (TopCat.of (V F)) d := hasCompactDuality_finiteOpenUnion d P hP hInter F U (fun i _ => hU i)
  have hEq : (⋃ F, V F) = ⋃ i, U i := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨F,hF⟩ := Set.mem_iUnion.mp hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hF
      obtain ⟨_,hi⟩ := Set.mem_iUnion.mp hi
      exact Set.mem_iUnion.mpr ⟨i,hi⟩
    · intro x hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨{i},Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_singleton_self i,hi⟩⟩⟩
  rw [←hEq]
  exact hasCompactDuality_directed_union d V hVm hVo hD

set_option backward.isDefEq.respectTransparency false in
theorem hasCompactDuality_euclidean_open (d : ℕ) (W : Set (euclideanSpace d)) (hW : IsOpen W) : HasCompactDuality (TopCat.of W) d := by
  rw [open_union_boundedConvexOpen W hW]
  apply hasCompactDuality_openUnion (X := euclideanSpace d) d (BoundedConvexOpen (E := Fin d → ℝ))
  · intro U hU
    refine ⟨hU.1,?_⟩
    by_cases he : U.Nonempty
    · exact hasCompactDuality_homeomorph (openBoundedConvexHomeomorph U hU.1 hU.2.1 hU.2.2 he) (hasCompactDuality_euclidean d)
    · rw [Set.not_nonempty_iff_eq_empty] at he
      subst U
      exact hasCompactDuality_empty (TopCat.of (∅ : Set (euclideanSpace d))) d
  · exact fun _ _ => boundedConvexOpen_inter
  · exact fun i => i.2.1

end Novikov
