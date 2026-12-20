module

public import Novikov.Banach
public import Novikov.BanachCofiberNatural
public import Novikov.WittNaturalEndomorphism
public import Novikov.StableRationalHurewicz
public import Novikov.StableHurewiczKernel
public import Novikov.StableHurewiczSurjectivity
public import Novikov.ComplexRingLPeriodicity
public import Novikov.LZeroMiddleFinish

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex
open Novikov.LTheory
open scoped TensorProduct ComplexOrder CStarAlgebra unitInterval

namespace Novikov.Banach

theorem complexRingUniqueHalf (R : Type) [Ring R] [Algebra ℂ R] :
    AdditiveAdjoint.ProjectiveHomUniqueHalf (C := Mat_ (SingleObj R)) := by
  let : Algebra ℝ R := Algebra.compHom R (algebraMap ℝ ℂ)
  exact AdditiveAdjoint.middleRealUniqueHalf (R := R)

theorem stableRingRationalHurewicz_bijective (R : Type) [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] (n : ℤ) : Function.Bijective (stableRingRationalHurewicz (R := R)
      (complexRingUniqueHalf R) (complexRingProjectiveImaginary R) n) := by
  have key (m k : ℤ) (h : -k = m) : Function.Bijective (stableRingRationalHurewiczAt
      (complexRingUniqueHalf R) (complexRingProjectiveImaginary R) m k h) := by
    subst m
    exact ⟨stableHurewicz_injective _ _ _ _, stableHurewicz_surjective _ _ _ _⟩
  exact key _ _ _

section Hurewicz


def ringHurewiczEquiv (R : Type) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (n : ℤ) :
    rationalProjectiveRingL R n ≃+ (stableRingChains R).homology n :=
  AddEquiv.ofBijective (stableRingRationalHurewicz (R := R) (complexRingUniqueHalf R)
    (complexRingProjectiveImaginary R) n).toAddMonoidHom
    (stableRingRationalHurewicz_bijective R n)

theorem ringHurewiczEquiv_natural {R S : Type} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S] (g : R →+* S)
    (hg : ∀ x, g (star x) = star (g x)) (n : ℤ) (x : rationalProjectiveRingL R n) :
    homologyMap (stableRingChainMap g hg) n (ringHurewiczEquiv R n x) =
      ringHurewiczEquiv S n (rationalProjectiveRingLMap g hg n x) :=
  stableRingRationalHurewicz_natural _ _ _ _ g hg n x

variable (B : Type) [NonUnitalRing B] [StarRing B] [Module ℂ B] [StarModule ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

theorem coneHurewicz_augmentation (n : ℤ) (x : rationalProjectiveRingL (Unitization ℂ B) n) :
    homologyMap (stableAugmentation B) n (ringHurewiczEquiv (Unitization ℂ B) n x) =
      ringHurewiczEquiv ℂ n (projectiveAugmentationMap B n x) :=
  ringHurewiczEquiv_natural (Unitization.fstHom ℂ B).toRingHom
    (fun t => Unitization.fst_star t) n x

def coneHurewicz (n : ℤ) :
    ReducedProjectiveRationalL B n ≃+ (stableReducedRingChains B).homology n :=
  stableReducedProjectiveLHurewicz B n (ringHurewiczEquiv (Unitization ℂ B) n)
    (ringHurewiczEquiv ℂ n) (coneHurewicz_augmentation B n)

variable {B}
variable {B' : Type} [NonUnitalRing B'] [StarRing B'] [Module ℂ B'] [StarModule ℂ B']
  [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']

theorem coneHurewicz_natural (f : B →⋆ₙₐ[ℂ] B') (n : ℤ) (x : ReducedProjectiveRationalL B n) :
    homologyMap (stableReducedRingMap f) n (coneHurewicz B n x) =
      coneHurewicz B' n (reducedProjectiveRationalLMap f n x) :=
  stableReducedProjectiveLHurewicz_natural B' n (ringHurewiczEquiv (Unitization ℂ B') n)
    (ringHurewiczEquiv ℂ n) (coneHurewicz_augmentation B' n)
    (ringHurewiczEquiv (Unitization ℂ B) n) (coneHurewicz_augmentation B n) f
    (fun t => ringHurewiczEquiv_natural _ (map_star (Unitization.starMap f)) n t) x

end Hurewicz

section Abstract

universe u

variable {X Y Z : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i : X ⟶ Y) (q : Y ⟶ Z) (h : i ≫ q = 0)
  (n : ℤ) {LZ LX : Type*} [AddCommGroup LZ] [AddCommGroup LX] (a : LZ ≃+ LX)
  (b : LX ≃+ X.homology (n - 1)) (c : LZ ≃+ Z.homology n)
  (hδ : Function.Bijective (cofiberHomologyBoundary i n))

def cofiberLift : LZ ≃+ (homotopyCofiber i).homology n :=
  (a.trans b).trans (AddEquiv.ofBijective _ hδ).symm

theorem cofiberLift_boundary (x : LZ) :
    cofiberHomologyBoundary i n (cofiberLift i n a b hδ x) = b (a x) :=
  (AddEquiv.ofBijective _ hδ).apply_symm_apply _

def cofiberEndomorphism : LZ →+ LZ :=
  c.symm.toAddMonoidHom.comp ((mapHomologyAdd (extensionChainCofiberMap i q h) n).comp
    (cofiberLift i n a b hδ).toAddMonoidHom)

theorem cofiberEndomorphism_spec (x : LZ) :
    c (cofiberEndomorphism i q h n a b c hδ x) =
      homologyMap (extensionChainCofiberMap i q h) n (cofiberLift i n a b hδ x) :=
  c.apply_symm_apply _

theorem cofiberMap_eq_endomorphism (z : (homotopyCofiber i).homology n) :
    homologyMap (extensionChainCofiberMap i q h) n z =
      c (cofiberEndomorphism i q h n a b c hδ ((cofiberLift i n a b hδ).symm z)) := by
  rw [cofiberEndomorphism_spec, AddEquiv.apply_symm_apply]

include c a b hδ in
theorem cofiberMap_bijective
    (hτ : Function.Bijective (cofiberEndomorphism i q h n a b c hδ)) :
    Function.Bijective (homologyMap (extensionChainCofiberMap i q h) n) := by
  have he : ⇑(homologyMap (extensionChainCofiberMap i q h) n) =
      c ∘ cofiberEndomorphism i q h n a b c hδ ∘ (cofiberLift i n a b hδ).symm :=
    funext (cofiberMap_eq_endomorphism i q h n a b c hδ)
  rw [he]
  exact c.bijective.comp (hτ.comp (cofiberLift i n a b hδ).symm.bijective)

theorem cofiberMap_eq_zero (hτ : ∀ x, cofiberEndomorphism i q h n a b c hδ x = 0) :
    homologyMap (extensionChainCofiberMap i q h) n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change homologyMap (extensionChainCofiberMap i q h) n z = 0
  rw [cofiberMap_eq_endomorphism i q h n a b c hδ, hτ, map_zero]

variable {X' Y' Z' : ChainComplex (ModuleCat.{u} ℚ) ℤ} (i' : X' ⟶ Y') (q' : Y' ⟶ Z')
  (h' : i' ≫ q' = 0) {LZ' LX' : Type*} [AddCommGroup LZ'] [AddCommGroup LX'] (a' : LZ' ≃+ LX')
  (b' : LX' ≃+ X'.homology (n - 1)) (c' : LZ' ≃+ Z'.homology n)
  (hδ' : Function.Bijective (cofiberHomologyBoundary i' n))
  (s : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (lz : LZ → LZ') (lx : LX → LX')

theorem cofiberEndomorphism_natural (hi : s ≫ i' = i ≫ v) (hq : q ≫ w = v ≫ q')
    (ha : ∀ x, lx (a x) = a' (lz x)) (hb : ∀ y, homologyMap s (n - 1) (b y) = b' (lx y))
    (hc : ∀ x, homologyMap w n (c x) = c' (lz x)) (x : LZ) :
    cofiberEndomorphism i' q' h' n a' b' c' hδ' (lz x) =
      lz (cofiberEndomorphism i q h n a b c hδ x) := by
  have hlift : cofiberLift i' n a' b' hδ' (lz x) =
      homologyMap (extensionChainCofiberSquareMap i i' s v hi) n (cofiberLift i n a b hδ x) := by
    apply hδ'.injective
    rw [cofiberLift_boundary, cofiberHomologyBoundary_natural, cofiberLift_boundary, hb, ha]
  have hm := congrArg (fun g => homologyMap g n)
    (extensionChainCofiberMap_natural i q h i' q' h' s v w hi hq)
  simp only [homologyMap_comp] at hm
  apply c'.injective
  rw [cofiberEndomorphism_spec, hlift, ← hc, cofiberEndomorphism_spec]
  exact (ConcreteCategory.congr_hom hm (cofiberLift i n a b hδ x)).symm

end Abstract

section Cone

variable (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]

abbrev coneEnd : PathCone D →⋆ₙₐ[ℂ] D := pathBoundaryEvaluation {1} 0

omit [CompleteSpace D] in
theorem coneEnd_continuous : Continuous (coneEnd D) := pathBoundaryEvaluation_continuous _ _

omit [CompleteSpace D] in
theorem coneEnd_surjective : Function.Surjective (coneEnd D) := pathConeEvaluation_surjective

theorem coneL_bijective (n : ℤ) :
    Function.Bijective (reducedLConnecting (coneEnd D) (coneEnd_continuous D)
      (coneEnd_surjective D) n) := by
  have h := reducedLConnecting_exact (coneEnd D) (coneEnd_continuous D) (coneEnd_surjective D) n
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, hz⟩ := (h.1 x).mp hx
    have := pathConeProjectiveL_subsingleton (A := D) n
    rw [← hz, Subsingleton.elim z 0, map_zero]
  · intro y
    have := pathConeProjectiveL_subsingleton (A := D) (n - 1)
    exact (h.2 y).mp (Subsingleton.elim _ _)

theorem coneChains_subsingleton (n : ℤ) :
    Subsingleton ((stableReducedRingChains (PathCone D)).homology n) := by
  have := pathConeProjectiveL_subsingleton (A := D) n
  exact (coneHurewicz (PathCone D) n).symm.toEquiv.subsingleton

theorem coneBoundary_bijective (n : ℤ) :
    Function.Bijective (cofiberHomologyBoundary
      (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))) n) := by
  let i := stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, hz⟩ := (cofiberHomology_exact_at_cofiber_boundary i n x).mp hx
    have := coneChains_subsingleton D n
    rw [← hz, Subsingleton.elim z 0, map_zero]
  · intro y
    have := coneChains_subsingleton D (n - 1)
    exact (cofiberHomology_exact_at_shifted_source i n y).mp (Subsingleton.elim _ _)

def coneConnecting (n : ℤ) : ReducedProjectiveRationalL D n ≃+
    ReducedProjectiveRationalL (nonUnitalKernel (coneEnd D)) (n - 1) :=
  AddEquiv.ofBijective _ (coneL_bijective D n)

def coneEndomorphism (n : ℤ) :
    ReducedProjectiveRationalL D n →+ ReducedProjectiveRationalL D n :=
  cofiberEndomorphism (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))
    (stableReducedRingMap (coneEnd D)) (stableReducedKernel_comp_zero (coneEnd D)) n
    (coneConnecting D n) (coneHurewicz (nonUnitalKernel (coneEnd D)) (n - 1))
    (coneHurewicz D n) (coneBoundary_bijective D n)

variable (E : Type) [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E]
  [SMulCommClass ℂ E E] [StarRing E] [StarModule ℂ E] [ContinuousStar E] [CompleteSpace E]

theorem coneEndomorphism_natural (f : D →⋆ₙₐ[ℂ] E) (hf : Continuous f) (n : ℤ)
    (x : ReducedProjectiveRationalL D n) :
    coneEndomorphism E n (reducedProjectiveRationalLMap f n x) =
      reducedProjectiveRationalLMap f n (coneEndomorphism D n x) := by
  let v := pathBoundaryMap ({1} : Set I) f hf
  have hv : Continuous v := by
    apply Continuous.subtype_mk
    exact (ContinuousMap.continuous_postcomp ⟨f, hf⟩).comp continuous_subtype_val
  have hsq : (coneEnd E).comp v = f.comp (coneEnd D) := by
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  let w := extensionKernelMap (coneEnd D) (coneEnd E) v f hsq
  have h₁ : (nonUnitalKernelInclusion (coneEnd E)).comp w =
      v.comp (nonUnitalKernelInclusion (coneEnd D)) := by
    apply NonUnitalStarAlgHom.ext
    intro a
    rfl
  exact cofiberEndomorphism_natural
    (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))
    (stableReducedRingMap (coneEnd D)) (stableReducedKernel_comp_zero (coneEnd D)) n
    (coneConnecting D n) (coneHurewicz (nonUnitalKernel (coneEnd D)) (n - 1))
    (coneHurewicz D n) (coneBoundary_bijective D n)
    (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd E)))
    (stableReducedRingMap (coneEnd E)) (stableReducedKernel_comp_zero (coneEnd E))
    (coneConnecting E n) (coneHurewicz (nonUnitalKernel (coneEnd E)) (n - 1))
    (coneHurewicz E n) (coneBoundary_bijective E n)
    (stableReducedRingMap w) (stableReducedRingMap v) (stableReducedRingMap f)
    (reducedProjectiveRationalLMap f n) (reducedProjectiveRationalLMap w (n - 1))
    (by rw [stableReducedRingMap_comp, stableReducedRingMap_comp, h₁])
    (by rw [stableReducedRingMap_comp, stableReducedRingMap_comp, hsq])
    (reducedLConnecting_natural (coneEnd D) (coneEnd E) v f hsq hv hf (coneEnd_continuous D)
      (coneEnd_continuous E) (coneEnd_surjective D) (coneEnd_surjective E) n)
    (coneHurewicz_natural w (n - 1)) (coneHurewicz_natural f n) x

omit E

theorem coneEndomorphism_bijective_even
    (hne : ∀ m : ℤ, homologyMap (stableBanachExtensionCofiberMap (coneEnd ℂ)) (2 * m) ≠ 0)
    (m : ℤ) : Function.Bijective (coneEndomorphism D (2 * m)) := by
  let T (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] :
      ReducedRationalWitt A →+ ReducedRationalWitt A :=
    (reducedWittEvenEquiv A m).symm.toLinearMap.toAddMonoidHom.comp
      ((coneEndomorphism A (2 * m)).comp
        (reducedWittEvenEquiv A m).toLinearMap.toAddMonoidHom)
  have hT (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A]
      (x : ReducedRationalWitt A) :
      reducedWittEvenEquiv A m (T A x) =
        coneEndomorphism A (2 * m) (reducedWittEvenEquiv A m x) :=
    (reducedWittEvenEquiv A m).apply_symm_apply _
  obtain ⟨μ, hμ⟩ := reducedRationalWitt_natural_multiplier T (fun A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f hf x => by
    apply (reducedWittEvenEquiv B m).injective
    rw [hT, ← reducedWittEvenEquiv_natural, coneEndomorphism_natural A B f hf,
      ← reducedWittEvenEquiv_natural, hT])
  have hμ0 : μ ≠ 0 := by
    intro h0
    apply hne m
    refine cofiberMap_eq_zero
      (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd ℂ)))
      (stableReducedRingMap (coneEnd ℂ)) (stableReducedKernel_comp_zero (coneEnd ℂ)) (2 * m)
      (coneConnecting ℂ (2 * m)) (coneHurewicz (nonUnitalKernel (coneEnd ℂ)) (2 * m - 1))
      (coneHurewicz ℂ (2 * m)) (coneBoundary_bijective ℂ (2 * m)) (fun z => ?_)
    change coneEndomorphism ℂ (2 * m) z = 0
    obtain ⟨x, rfl⟩ := (reducedWittEvenEquiv ℂ m).surjective z
    have h : T ℂ x = 0 := by
      apply Subtype.ext
      rw [hμ, h0, zero_smul, ZeroMemClass.coe_zero]
    rw [← hT, h, map_zero]
  have hb : Function.Bijective (T D) := by
    constructor
    · intro x y h
      have e : μ • x.val = μ • y.val := by rw [← hμ, ← hμ, h]
      exact Subtype.ext (smul_right_injective _ hμ0 e)
    · intro y
      have hy : μ⁻¹ • y.val ∈ LinearMap.ker (RationalWitt.map (augmentation D)) := by
        apply LinearMap.mem_ker.mpr
        have h : RationalWitt.map (augmentation D) y.val = 0 := y.property
        rw [RationalWitt.map_rat_smul_eq, h, smul_zero]
      refine ⟨⟨μ⁻¹ • y.val, hy⟩, Subtype.ext ?_⟩
      rw [hμ]
      exact smul_inv_smul₀ hμ0 y.val
  have he : ⇑(coneEndomorphism D (2 * m)) =
      reducedWittEvenEquiv D m ∘ T D ∘ (reducedWittEvenEquiv D m).symm := by
    funext z
    change _ = reducedWittEvenEquiv D m (T D ((reducedWittEvenEquiv D m).symm z))
    rw [hT, LinearEquiv.apply_symm_apply]
  rw [he]
  exact (reducedWittEvenEquiv D m).bijective.comp
    (hb.comp (reducedWittEvenEquiv D m).symm.bijective)

theorem identityCone_homologyMap_bijective_even
    (hne : ∀ m : ℤ, homologyMap (stableBanachExtensionCofiberMap (coneEnd ℂ)) (2 * m) ≠ 0)
    (m : ℤ) :
    Function.Bijective (homologyMap (stableBanachExtensionCofiberMap (coneEnd D)) (2 * m)) :=
  cofiberMap_bijective (stableReducedRingMap (nonUnitalKernelInclusion (coneEnd D)))
    (stableReducedRingMap (coneEnd D)) (stableReducedKernel_comp_zero (coneEnd D)) (2 * m)
    (coneConnecting D (2 * m)) (coneHurewicz (nonUnitalKernel (coneEnd D)) (2 * m - 1))
    (coneHurewicz D (2 * m)) (coneBoundary_bijective D (2 * m))
    (coneEndomorphism_bijective_even D hne m)

end Cone

end Novikov.Banach
