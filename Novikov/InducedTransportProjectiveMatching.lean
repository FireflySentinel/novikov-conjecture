module

public import Novikov.InducedTransportProjectiveFunctor
public import Novikov.ReducedFormationExactness
public import Novikov.InducedTransportFiniteSupport

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct CategoryTheory
open scoped Classical Matrix.Norms.Operator TensorProduct

namespace Novikov.InducedTransportProjective

open FiniteTransportProjectives ProjectiveLFunctor LTheory

section Natural

variable {P Q R S : Type}
  [NonUnitalRing P] [StarRing P] [Module ℂ P] [IsScalarTower ℂ P P] [SMulCommClass ℂ P P] [StarModule ℂ P]
  [NonUnitalRing Q] [StarRing Q] [Module ℂ Q] [IsScalarTower ℂ Q Q] [SMulCommClass ℂ Q Q] [StarModule ℂ Q]
  [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
  [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]

def projectiveIntoUnitalL (j : P →⋆ₙₐ[ℂ] R) (n : ℤ) (a : ReducedProjectiveRationalL P n) :
    rationalProjectiveRingL R n :=
  reducedProjectiveRationalUnitalEquiv R n (reducedProjectiveRationalLMap j n a)

theorem projectiveIntoUnitalL_natural (j : P →⋆ₙₐ[ℂ] R) (j' : Q →⋆ₙₐ[ℂ] S)
    (f : P →⋆ₙₐ[ℂ] Q) (g : R →⋆ₙₐ[ℂ] S) (h : g.comp j=j'.comp f)
    (n : ℤ) (a : ReducedProjectiveRationalL P n) :
    rationalRingLMap (NonUnitalStarRingHom.ofClass g) n (projectiveIntoUnitalL j n a)=
      projectiveIntoUnitalL j' n (reducedProjectiveRationalLMap f n a) := by
  unfold projectiveIntoUnitalL
  rw [reducedProjectiveRationalUnitalEquiv_natural]
  exact congrArg (reducedProjectiveRationalUnitalEquiv S n) (map_square_apply j g f j' h n a)

theorem projectiveIntoUnitalL_natural_unital (j : P →⋆ₙₐ[ℂ] R) (j' : Q →⋆ₙₐ[ℂ] S)
    (f : P →⋆ₙₐ[ℂ] Q) (g : R →⋆ₐ[ℂ] S) (h : g.toNonUnitalStarAlgHom.comp j=j'.comp f)
    (n : ℤ) (a : ReducedProjectiveRationalL P n) :
    rationalProjectiveRingLMap g.toRingHom (map_star g) n (projectiveIntoUnitalL j n a)=
      projectiveIntoUnitalL j' n (reducedProjectiveRationalLMap f n a) := by
  exact (DFunLike.congr_fun (rationalRingLMap_of_unital g.toRingHom (map_star g) n)
    (projectiveIntoUnitalL j n a)).symm.trans
    (projectiveIntoUnitalL_natural j j' f g.toNonUnitalStarAlgHom h n a)

end Natural

section Kernel

variable {P R S : Type}
  [NonUnitalRing P] [StarRing P] [Module ℂ P] [IsScalarTower ℂ P P] [SMulCommClass ℂ P P] [StarModule ℂ P]
  [NonUnitalRing R] [StarRing R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]
  [NonUnitalRing S] [StarRing S] [Module ℂ S] [IsScalarTower ℂ S S] [SMulCommClass ℂ S S] [StarModule ℂ S]

variable (f : R →⋆ₙₐ[ℂ] S) (n : ℤ)

def mapToReducedKernel (j : P →⋆ₙₐ[ℂ] R) (hj : f.comp j=0) :
    ReducedProjectiveRationalL P n →ₗ[ℤ] (reducedProjectiveRationalLMap f n).ker :=
  (reducedProjectiveRationalLMap j n).codRestrict _ fun a => by
    apply LinearMap.mem_ker.mpr
    exact (map_comp_apply_eq j f 0 hj n a).trans (DFunLike.congr_fun (map_zero_hom n) a)

end Kernel

section SplitKernel

variable {R S : Type}
  [NonUnitalNormedRing R] [NormedSpace ℂ R] [completeR : CompleteSpace R] [StarRing R] [starR : ContinuousStar R]
  [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [StarModule ℂ R]
  [NonUnitalRing S] [Module ℂ S] [StarRing S]
  [IsScalarTower ℂ S S] [SMulCommClass ℂ S S] [StarModule ℂ S]

variable (f : R →⋆ₙₐ[ℂ] S) (s : S →⋆ₙₐ[ℂ] R) (hs : f.comp s=NonUnitalStarAlgHom.id ℂ S)
    (n : ℤ)

def splitKernelMap : ReducedProjectiveRationalL (nonUnitalKernel f) n →ₗ[ℤ]
    (reducedProjectiveRationalLMap f n).ker :=
  (reducedProjectiveRationalLMap (nonUnitalKernelInclusion f) n).codRestrict _ (fun x =>
    (reducedProjectiveL_split_kernel_exact f s hs n _).mpr ⟨x,rfl⟩)

theorem splitKernelMap_surjective :
    Function.Surjective (splitKernelMap f s hs n) := by
  intro a
  obtain ⟨b,hb⟩ := (reducedProjectiveL_split_kernel_exact f s hs n a.val).mp a.property
  exact ⟨b,Subtype.ext hb⟩

variable {P : Type} [NonUnitalRing P] [StarRing P] [Module ℂ P]
  [IsScalarTower ℂ P P] [SMulCommClass ℂ P P] [StarModule ℂ P]

include s hs in
theorem mapToReducedKernel_surjective (j : P →⋆ₙₐ[ℂ] R) (hj : f.comp j=0)
    (E : P ≃⋆ₐ[ℂ] nonUnitalKernel f) (hE : (nonUnitalKernelInclusion f).comp E.toNonUnitalStarAlgHom=j) :
    Function.Surjective (mapToReducedKernel f n j hj) := by
  intro b
  obtain ⟨c,hc⟩ := (reducedProjectiveL_split_kernel_exact f s hs n b.val).mp b.property
  obtain ⟨a,ha⟩ := lift_via_equiv E (nonUnitalKernelInclusion f) j hE n c b.val hc
  exact ⟨a,Subtype.ext ha⟩

end SplitKernel

section UnitalMatching

variable {G S R T ι : Type} [Group G] [MulAction G S] [Fintype ι]
  [CStarAlgebra R] [CStarAlgebra T]
  (α : IsometricAction ℂ G R) (β : IsometricAction ℂ G T) [α.PreservesStar] [β.PreservesStar]
  (x : ι → S)

theorem matchingUnitalComplete : CompleteSpace (matchingUnitalAlgebra α x) := by
  let : CompleteSpace (CrossedProduct α) := Bost.CrossedProduct.instCompleteSpace
  let : CompleteSpace (Matrix ι ι (CrossedProduct α)) := Matrix.instCompleteSpace _ _ _
  exact (isClosed_matchingAlgebra α x).isComplete.completeSpace_coe

theorem matchingUnitalStar : ContinuousStar (matchingUnitalAlgebra α x) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

theorem matchingCoefficient_continuous (f : R →⋆ₐ[ℂ] T) (hf : ∀ g a, f (α g a)=β g (f a)) :
    Continuous (matchingUnitalCoefficientHom α β x f hf) := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  let hnorm := NonUnitalStarAlgHom.norm_apply_le f
  let f' := f.toNonUnitalStarAlgHom.toNonUnitalAlgHom
  change Continuous (fun a : matchingUnitalAlgebra α x => coefficientLinearMap
    (α:=α) (β:=β) f' hnorm (a.val i j))
  exact (continuous_coefficientLinearMap (α:=α) (β:=β) f' hnorm).comp
    (continuous_subtype_val.matrix_elem i j)

end UnitalMatching

section ReducedMatching

variable {G S A ι : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A] [Fintype ι]
  (α : IsometricAction ℂ G A) [α.PreservesStar] (x : ι → S)

theorem matchingInclusion_comp_aug :
    (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom.comp (matchingUnitizationInclusion α x)=0 := by
  apply NonUnitalStarAlgHom.ext
  intro a
  exact (matchingUnitizationInclusion_range α x).le ⟨a,rfl⟩

def matchingReducedKernelMap (n : ℤ) :
    ReducedProjectiveRationalL (matchingAlgebra α x) n →ₗ[ℤ]
      (reducedProjectiveRationalLMap (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom n).ker := by
  let R := matchingUnitalAlgebra (cstarUnitizationAction α) x
  let T := matchingUnitalAlgebra (AlgebraicTransport.trivialAction (G:=G)) x
  let P := matchingAlgebra α x
  let f : R →⋆ₙₐ[ℂ] T := (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom
  let j : P →⋆ₙₐ[ℂ] R := matchingUnitizationInclusion α x
  have hj : f.comp j=0 := matchingInclusion_comp_aug α x
  exact mapToReducedKernel (P:=P) (R:=R) (S:=T) f n j hj

theorem matchingReducedKernelMap_surjective (n : ℤ) : Function.Surjective (matchingReducedKernelMap α x n) := by
  let R := matchingUnitalAlgebra (cstarUnitizationAction α) x
  let T := matchingUnitalAlgebra (AlgebraicTransport.trivialAction (G:=G)) x
  let P := matchingAlgebra α x
  let f : R →⋆ₙₐ[ℂ] T := (matchingUnitizationAugmentation α x).toNonUnitalStarAlgHom
  let k : T →⋆ₙₐ[ℂ] R := (matchingUnitizationScalar α x).toNonUnitalStarAlgHom
  let E : P ≃⋆ₐ[ℂ] nonUnitalKernel f := matchingUnitizationNonUnitalKernelEquiv α x
  let j : P →⋆ₙₐ[ℂ] R := matchingUnitizationInclusion α x
  have h : f.comp k=NonUnitalStarAlgHom.id ℂ T := matchingUnitizationNonUnital_split α x
  have hj : f.comp j=0 := matchingInclusion_comp_aug α x
  have hE : (nonUnitalKernelInclusion f).comp E.toNonUnitalStarAlgHom=j := rfl
  have hcomplete : CompleteSpace R := matchingUnitalComplete (cstarUnitizationAction α) x
  have hstar : ContinuousStar R := matchingUnitalStar (cstarUnitizationAction α) x
  change Function.Surjective (mapToReducedKernel (P:=P) (R:=R) (S:=T) f n j hj)
  exact mapToReducedKernel_surjective (R:=R) (S:=T) (P:=P)
    (completeR:=hcomplete) (starR:=hstar) f k h n j hj E hE

def matchingProjectiveKernelMap (n : ℤ) :
    ReducedProjectiveRationalL (matchingAlgebra α x) n →ₗ[ℤ]
      (rationalProjectiveRingLMap (matchingUnitizationAugmentation α x).toRingHom
        (map_star (matchingUnitizationAugmentation α x)) n).ker :=
  (unitalProjectiveKernelEquiv (matchingUnitizationAugmentation α x) n).toLinearMap.comp
    (matchingReducedKernelMap α x n)

def labelledProjectiveMap (n : ℤ) :
    ReducedProjectiveRationalL (matchingAlgebra α x) n →ₗ[ℤ] ReducedLabelledTransportL α x n :=
  (labelledReducedStageKernelEquiv α x n).symm.toLinearMap.comp (matchingProjectiveKernelMap α x n)

theorem labelledProjectiveMap_surjective (n : ℤ) : Function.Surjective (labelledProjectiveMap α x n) :=
  (labelledReducedStageKernelEquiv α x n).symm.surjective.comp
    ((unitalProjectiveKernelEquiv (matchingUnitizationAugmentation α x) n).surjective.comp
      (matchingReducedKernelMap_surjective α x n))

theorem labelledProjectiveMap_apply (n : ℤ) (a : ReducedProjectiveRationalL (matchingAlgebra α x) n) :
    labelledTransportRationalLEquiv (cstarUnitizationAction α) x n (labelledProjectiveMap α x n a).val=
      reducedProjectiveRationalUnitalEquiv (matchingUnitalAlgebra (cstarUnitizationAction α) x) n
        (reducedProjectiveRationalLMap (matchingUnitizationInclusion α x) n a) := by
  have h := congrArg Subtype.val ((labelledReducedStageKernelEquiv α x n).apply_symm_apply
    (matchingProjectiveKernelMap α x n a))
  exact h

end ReducedMatching

section Transition

variable {G S A ι κ : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A] [Fintype ι] [Fintype κ]
    (α : IsometricAction ℂ G A) [α.PreservesStar] (e : ι ↪ κ) (y : κ → S)

set_option backward.isDefEq.respectTransparency false in
theorem labelledProjectiveMap_corner (n : ℤ) (a : ReducedProjectiveRationalL (matchingAlgebra α (y ∘ e)) n) :
    labelledReducedTransitionLMap α e y n (labelledProjectiveMap α (y ∘ e) n a)=
      labelledProjectiveMap α y n (reducedProjectiveRationalLMap (matchingCornerMap α e (fun _=>rfl)) n a) := by
  let U := cstarUnitizationAction α
  let b := labelledProjectiveMap α (y ∘ e) n a
  let j := matchingUnitizationInclusion α (y ∘ e)
  let j' := matchingUnitizationInclusion α y
  let f := matchingCornerMap α e (x:=y ∘ e) (y:=y) (fun _=>rfl)
  let g := matchingUnitalCorner α e y
  let m := rationalRingLMap (labelledMatchingCorner U e y) n
  apply Subtype.ext
  apply (labelledTransportRationalLEquiv U y n).injective
  calc
    _ = m (labelledTransportRationalLEquiv U (y ∘ e) n b.val) :=
      (labelledTransportRationalLEquiv_corner U e y n b.val).symm
    _ = m (projectiveIntoUnitalL j n a) :=
      congrArg m (labelledProjectiveMap_apply α (y ∘ e) n a)
    _ = projectiveIntoUnitalL j' n (reducedProjectiveRationalLMap f n a) :=
      projectiveIntoUnitalL_natural j j' f g (matchingUnitizationInclusion_corner α e y) n a
    _ = _ := (labelledProjectiveMap_apply α y n (reducedProjectiveRationalLMap f n a)).symm

end Transition

section Induced

variable {G S A ι : Type} [Group G] [MulAction G S] [NonUnitalCStarAlgebra A] [Fintype ι]
    (H : Subgroup G) (β : IsometricAction ℂ H A) [β.PreservesStar] (x : ι → S)

set_option backward.isDefEq.respectTransparency false in
theorem labelledProjectiveMap_induced (n : ℤ) (a : ReducedProjectiveRationalL (matchingAlgebra β x) n) :
    labelledReducedInducedLMap H β x n (labelledProjectiveMap β x n a)=
      labelledProjectiveMap (inducedAction H β) x n
        (reducedProjectiveRationalLMap (baseTransportMatrixMap H β x) n a) := by
  let U := cstarUnitizationAction (inducedAction H β)
  let V := cstarUnitizationAction β
  let b := labelledProjectiveMap β x n a
  let j := matchingUnitizationInclusion β x
  let j' := matchingUnitizationInclusion (inducedAction H β) x
  let f := baseTransportMatrixMap H β x
  let g := matchingInducedCornerHom H β x
  let m := rationalProjectiveRingLMap g.toRingHom (map_star g) n
  apply Subtype.ext
  apply (labelledTransportRationalLEquiv U x n).injective
  calc
    _ = m (labelledTransportRationalLEquiv V x n b.val) :=
      labelledInducedRationalLMap_matching H β x n b.val
    _ = m (projectiveIntoUnitalL j n a) := congrArg m (labelledProjectiveMap_apply β x n a)
    _ = projectiveIntoUnitalL j' n (reducedProjectiveRationalLMap f n a) :=
      projectiveIntoUnitalL_natural_unital j j' f g (matchingInducedCornerHom_inclusion H β x) n a
    _ = _ := (labelledProjectiveMap_apply (inducedAction H β) x n
      (reducedProjectiveRationalLMap f n a)).symm

end Induced

end Novikov.InducedTransportProjective
