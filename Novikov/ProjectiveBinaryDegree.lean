module

public import Novikov.ProjectiveBinaryFibers
public import Novikov.ProjectiveFactorTopClassLocalGenerator
public import Novikov.FinitePointRelativeHomology
public import Novikov.IntegralLocalPairMap

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Set Topology
open scoped BigOperators Classical TensorProduct ChangeOfRings

namespace Novikov

def rationalSingularHomologyToFree (X : TopCat.{0}) (q : ℕ) :
    rationalHomology X q →ₗ[ℚ] (freeSimplicialComplex (TopCat.toSSet.obj X)).homology q :=
  (homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom q).hom

theorem rationalSingularHomologyToFree_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ) (a : rationalHomology X q) :
    homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) q (rationalSingularHomologyToFree X q a) =
      rationalSingularHomologyToFree Y q (rationalHomologyMap f q a) := by
  have h := congrArg (fun t => homologyMap t q) (simpChainFreeComplexIso_natural (TopCat.toSSet.map f)).symm
  rw [homologyMap_comp,homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h a

theorem projectiveFactorPermute_affine {n : ℕ} (z : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    projectiveFactorPermute e (projectiveFactorAffineMap n z)=projectiveFactorAffineMap n (z ∘ e) := rfl

theorem projectiveFactorPermute_binaryProduct {n : ℕ} (e : Equiv.Perm (Fin n)) :
    projectiveFactorPermute e ≫ projectiveBinaryProductMap n = projectiveBinaryProductMap n := by
  apply ConcreteCategory.hom_ext
  intro p
  exact projectiveBinaryProduct_comp_perm p e

theorem projectiveFactorPermute_sheet {n : ℕ} (V : Fin n → Set ℂ) (e : Equiv.Perm (Fin n)) :
    Set.MapsTo (projectiveFactorPermute e) (projectiveBinarySheet V) (projectiveBinarySheet (V ∘ e)) := by
  rintro p ⟨z,hz,rfl⟩
  exact ⟨z ∘ e,fun i _ => hz (e i) (Set.mem_univ _),(projectiveFactorPermute_affine z e).symm⟩

theorem projectiveFactorPermute_puncture {n : ℕ} (z : Fin n → ℂ) (e : Equiv.Perm (Fin n)) :
    Set.MapsTo (projectiveFactorPermute e) ({projectiveFactorAffineMap n z}ᶜ)
      ({projectiveFactorAffineMap n (z ∘ e)}ᶜ) := by
  intro p hp he
  apply hp
  have hh : projectiveFactorPermute e p=projectiveFactorPermute e (projectiveFactorAffineMap n z) :=
    (Set.mem_singleton_iff.mp he).trans (projectiveFactorPermute_affine z e).symm
  apply Set.mem_singleton_iff.mpr
  funext i
  have hi := congrFun hh (e.symm i)
  change p (e (e.symm i))=projectiveFactorAffineMap n z (e (e.symm i)) at hi
  rwa [e.apply_symm_apply] at hi

theorem projectiveBinary_sheet_point {n : ℕ} {z : Fin n → ℂ} {V : Fin n → Set ℂ}
    (hz : ∀ i, z i∈V i) (e : Equiv.Perm (Fin n)) :
    projectiveFactorAffineMap n (z ∘ e)∈projectiveBinarySheet (V ∘ e) :=
  ⟨z ∘ e,fun i _ => hz (e i),rfl⟩

private theorem projectiveBinary_permutation_local
    (n : ℕ) (a : rationalHomology (complexProjectiveTop 1) 2) (ha : complexProjectiveFirstChernClass 1 a≠0)
    (z : Fin (n+1) → ℂ) (e : Equiv.Perm (Fin (n+1))) :
    let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
    let q := 2*(n+1)
    let b := rationalSingularHomologyToFree X q (projectiveFactorTopClass a n)
    homologyMap (relativePairComplexMap (projectiveFactorPermute e) _ _ (projectiveFactorPermute_puncture z e)) q
      (homologyMap (relativeSingularComplexProjection ({projectiveFactorAffineMap (n+1) z}ᶜ : Set X)) q b)
    =
    homologyMap (relativeSingularComplexProjection ({projectiveFactorAffineMap (n+1) (z ∘ e)}ᶜ : Set X)) q b := by
  dsimp only
  have h := congrArg (fun t => homologyMap t (2*(n+1)))
    (relativePairComplexMap_projection (projectiveFactorPermute e) _ _ (projectiveFactorPermute_puncture z e))
  rw [homologyMap_comp,homologyMap_comp] at h
  refine (ConcreteCategory.congr_hom h _).trans ?_
  rw [ConcreteCategory.comp_apply,rationalSingularHomologyToFree_natural,projectiveFactorTopClass_permute a ha e]

theorem projectiveBinary_localPush_sum
    (n : ℕ) (a : rationalHomology (complexProjectiveTop 1) 2) (ha : complexProjectiveFirstChernClass 1 a≠0)
    (z : Fin (n+1) → ℂ) (hz : Function.Injective z) (V : Fin (n+1) → Set ℂ)
    (ho : ∀ i, IsOpen (V i)) (hc : ∀ i, z i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) :
    let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
    let Y := complexProjectiveTop (n+1)
    let f := projectiveBinaryProductMap (n+1)
    let x (e : Equiv.Perm (Fin (n+1))) := projectiveFactorAffineMap (n+1) (z ∘ e)
    let y := projectiveMonicAffineMap (n+1) (binaryRootCoefficients z)
    let W (e : Equiv.Perm (Fin (n+1))) := projectiveBinarySheet (V ∘ e)
    let hn (e : Equiv.Perm (Fin (n+1))) := projectiveBinarySheet_open (fun i => ho (e i))
    let hx (e : Equiv.Perm (Fin (n+1))) := projectiveBinary_sheet_point hc e
    let hmap (e : Equiv.Perm (Fin (n+1))) := finitePointNeighborhood_mapsTo_complement (f:=f) (y:=y) x W hx
      (projectiveBinarySheet_perm_disjoint hd) (projectiveBinaryProduct_regular_fiber hz) e
    let q := 2*(n+1)
    let b := rationalSingularHomologyToFree X q (projectiveFactorTopClass a n)
    homologyMap (relativeSingularComplexProjection ({y}ᶜ : Set Y)) q
      (rationalSingularHomologyToFree Y q (rationalHomologyMap f q (projectiveFactorTopClass a n))) =
    (n+1).factorial • (pointNeighborhoodLocalPush f (W (Equiv.refl _)) (hn (Equiv.refl _))
      (x (Equiv.refl _)) (hx (Equiv.refl _)) y (hmap (Equiv.refl _)) q
      (homologyMap (relativeSingularComplexProjection ({x (Equiv.refl _)}ᶜ : Set X)) q b)) := by
  dsimp only
  let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
  let Y := complexProjectiveTop (n+1)
  let f := projectiveBinaryProductMap (n+1)
  let x (e : Equiv.Perm (Fin (n+1))) := projectiveFactorAffineMap (n+1) (z ∘ e)
  let y := projectiveMonicAffineMap (n+1) (binaryRootCoefficients z)
  let W (e : Equiv.Perm (Fin (n+1))) := projectiveBinarySheet (V ∘ e)
  let hn (e : Equiv.Perm (Fin (n+1))) := projectiveBinarySheet_open (fun i => ho (e i))
  let hx (e : Equiv.Perm (Fin (n+1))) := projectiveBinary_sheet_point hc e
  let hD := projectiveBinarySheet_perm_disjoint hd
  let hf := projectiveBinaryProduct_regular_fiber hz
  let q := 2*(n+1)
  let b := rationalSingularHomologyToFree X q (projectiveFactorTopClass a n)
  let hmap (e : Equiv.Perm (Fin (n+1))) := finitePointNeighborhood_mapsTo_complement (f:=f) (y:=y) x W hx hD hf e
  let bLoc (e : Equiv.Perm (Fin (n+1))) := homologyMap (relativeSingularComplexProjection ({x e}ᶜ : Set X)) q b
  let B (e : Equiv.Perm (Fin (n+1))) := pointNeighborhoodLocalPush f (W e) (hn e) (x e) (hx e) y (hmap e) q (bLoc e)
  change homologyMap (relativeSingularComplexProjection ({y}ᶜ : Set Y)) q
    (rationalSingularHomologyToFree Y q (rationalHomologyMap f q (projectiveFactorTopClass a n))) =
      (n+1).factorial • B (Equiv.refl _)
  rw [←rationalSingularHomologyToFree_natural,
    finitePointRelativePush_sum (f:=f) (y:=y) x W hn hx hD hf q b]
  change (∑ e, B e)=(n+1).factorial • B (Equiv.refl _)
  have hB (e : Equiv.Perm (Fin (n+1))) : B e=B (Equiv.refl _) := by
    have hr := projectiveFactorPermute_puncture z e
    have he := projectiveBinary_permutation_local n a ha z e
    have h := pointNeighborhoodLocalPush_natural f f (projectiveFactorPermute e)
      (projectiveFactorPermute_binaryProduct e) (W (Equiv.refl _)) (W e) (hn (Equiv.refl _)) (hn e)
      (x (Equiv.refl _)) (hx (Equiv.refl _)) (x e) (hx e) y hr (projectiveFactorPermute_sheet V e)
      (hmap (Equiv.refl _)) (hmap e) q (bLoc (Equiv.refl _))
    change pointNeighborhoodLocalPush f (W e) (hn e) (x e) (hx e) y (hmap e) q
      (homologyMap (relativePairComplexMap (projectiveFactorPermute e) _ _ hr) q (bLoc (Equiv.refl _))) = _ at h
    exact (congrArg (pointNeighborhoodLocalPush f (W e) (hn e) (x e) (hx e) y (hmap e) q) he).symm.trans h
  rw [show (∑ e, B e)=(∑ _ : Equiv.Perm (Fin (n+1)), B (Equiv.refl _)) from Finset.sum_congr rfl (fun e _ => hB e),
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]

theorem pointNeighborhoodLocalPush_integral {X Y : TopCat.{0}} [T2Space X]
    (f : X ⟶ Y) (U : Set X) (ho : IsOpen U) (x : X) (hx : x∈U) (y : Y)
    (hf : Set.MapsTo (singularSubspaceIncl U ≫ f)
      ((Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X)) ({y}ᶜ : Set Y)) (q : ℕ)
    (b : localIntegralHomology X x q) :
    ∃ c : localIntegralHomology Y y q, pointNeighborhoodLocalPush f U ho x hx y hf q
      ((integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b)) =
        (integralRationalLocalHomologyIso Y y q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] c) := by
  let U' := TopCat.of U
  let x' : U' := ⟨x,hx⟩
  let A : Set X := {x}ᶜ
  let A' : Set U' := {x'}ᶜ
  let B : Set Y := {y}ᶜ
  let P := (Subtype.val : U → X) ⁻¹' A
  let i := singularSubspaceIncl U
  let j := i ≫ f
  have hP : P=A' := puncture_preimage hx
  have hi : Set.MapsTo i P A := fun _ ha => ha
  have hi' : Set.MapsTo i A' A := hP ▸ hi
  have hj' : Set.MapsTo j A' B := hP ▸ hf
  have hOpen : IsOpenEmbedding i := ho.isOpenEmbedding_subtypeVal
  have : IsIso (homologyMap (localIntegralPairChainMap i hi') q) :=
    localIntegralPair_isIso_of_openEmbedding i hOpen rfl hi' q
  let E := asIso (homologyMap (localIntegralPairChainMap i hi') q)
  let b' := E.inv b
  have hE : homologyMap (localIntegralPairChainMap i hi') q b'=b :=
    ConcreteCategory.congr_hom E.inv_hom_id b
  refine ⟨homologyMap (localIntegralPairChainMap j hj') q b',?_⟩
  let a' := (integralRationalLocalHomologyIso U' x' q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b')
  let e := pointNeighborhoodRelativeHomologyIso U ho x hx q
  let L := eqToHom (congrArg (relativeSingularComplex (X:=U')) hP.symm)
  let H := homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) q
  have hI : H.map (relativePairComplexMap i A' A hi') a' =
    (integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b) := by
    have h := localIntegralPairHomology_rationalized i hi' q b'
    rw [hE] at h
    exact h
  have hJ : H.map (relativePairComplexMap j A' B hj') a' =
    (integralRationalLocalHomologyIso Y y q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ]
      (homologyMap (localIntegralPairChainMap j hj') q b')) :=
    localIntegralPairHomology_rationalized j hj' q b'
  have hcastI : L ≫ relativeSubspaceComplexMap A U=relativePairComplexMap i A' A hi' :=
    relativePairComplexMap_source_congr hP.symm hi
  have hcastJ : L ≫ relativePairComplexMap j P B hf=relativePairComplexMap j A' B hj' :=
    relativePairComplexMap_source_congr hP.symm hf
  have hLocal : e.inv ((integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b))=
      H.map L a' := by
    apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
    have h := congrArg H.map hcastI
    rw [H.map_comp] at h
    exact (ConcreteCategory.congr_hom e.inv_hom_id _).trans
      (hI.symm.trans (ConcreteCategory.congr_hom h.symm a'))
  change H.map (relativePairComplexMap j P B hf)
    (e.inv ((integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b)))=_
  rw [hLocal]
  have h := congrArg H.map hcastJ
  rw [H.map_comp] at h
  exact (ConcreteCategory.congr_hom h a').trans hJ

theorem rationalizedFundamentalLocalEquiv_integral {d : ℕ} (M : ClosedOrientedManifold.{0} d) (x : M.space)
    (b : localIntegralHomology M.space x d) :
    rationalizedFundamentalLocalEquiv M x
      ((integralRationalLocalHomologyIso M.space x d).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b)) =
    (((Classical.choose (M.localOrientation x)) b : ℤ) : ℚ) := by
  unfold rationalizedFundamentalLocalEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply]
  change ULift.moduleEquiv (rationalizedIntegralCoefficientIso.hom ((rationalizationFunctor.map
    (integralLocalOrientationLift M x).hom) ((integralRationalLocalHomologyIso M.space x d).toLinearEquiv.symm
      ((integralRationalLocalHomologyIso M.space x d).toLinearEquiv ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b))))) = _
  have h := (integralRationalLocalHomologyIso M.space x d).toLinearEquiv.symm_apply_apply
    ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] b)
  refine (congrArg (fun t => ULift.moduleEquiv (rationalizedIntegralCoefficientIso.hom
    ((rationalizationFunctor.map (integralLocalOrientationLift M x).hom) t))) h).trans ?_
  rw [ModuleCat.ExtendScalars.map_tmul]
  change ULift.moduleEquiv (rationalizedIntegralCoefficientIso.hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ]
    (ULift.up ((Classical.choose (M.localOrientation x)) b)))) = _
  rw [rationalizedIntegralCoefficientIso_tmul]
  simp only [ULift.moduleEquiv_apply,Int.smul_one_eq_cast]

def rationalLocalize (X : TopCat.{0}) (x : X) (q : ℕ) :
    rationalHomology X q →ₗ[ℚ] rationalLocalHomology X x q :=
  (homologyMap (relativeSingularComplexProjection ({x}ᶜ : Set X)) q).hom.comp
    (rationalSingularHomologyToFree X q)

theorem rationalLocalize_natural {X Y : TopCat.{0}} {x : X} {y : Y} (f : X ⟶ Y)
    (hf : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (q : ℕ) (a : rationalHomology X q) :
    rationalLocalize Y y q (rationalHomologyMap f q a) =
      homologyMap (relativePairComplexMap f _ _ hf) q (rationalLocalize X x q a) := by
  change homologyMap (relativeSingularComplexProjection ({y}ᶜ : Set Y)) q
      (rationalSingularHomologyToFree Y q (rationalHomologyMap f q a)) = _
  rw [←rationalSingularHomologyToFree_natural]
  have h := congrArg (fun t => homologyMap t q) (relativePairComplexMap_projection f _ _ hf).symm
  rw [homologyMap_comp,homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h (rationalSingularHomologyToFree X q a)

theorem rationalLocalize_integral {X : TopCat.{0}} (x : X) (q : ℕ) (a : integralHomology X q) :
    rationalLocalize X x q (integralToRationalHomology X q a) =
      (integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ]
        (localIntegralHomologyMap X x q a)) := by
  have h : integralToRationalHomology X q a =
      (integralRationalHomologyIso X q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] a) := by
    rw [integralToRationalHomology_unit]
    rfl
  rw [h]
  exact (rationalizedIntegralLocalClass_projection X x q a).symm

theorem manifoldFundamentalClass_multiple_local {d : ℕ} (M : ClosedOrientedManifold.{0} d) (x : M.space)
    (h : Module.finrank ℚ (rationalHomology M.space d)=1) (a : rationalHomology M.space d) :
    a=rationalizedFundamentalLocalEquiv M x (rationalLocalize M.space x d a) • M.rationalFundamentalClass := by
  let f := (rationalizedFundamentalLocalEquiv M x).toLinearMap.comp (rationalLocalize M.space x d)
  have hf : f M.rationalFundamentalClass=1 := manifoldRationalFundamentalClass_local_orientation M x
  have hn : M.rationalFundamentalClass≠0 := by
    intro hz
    rw [hz,map_zero] at hf
    exact zero_ne_one hf
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero' M.rationalFundamentalClass hn).mp h a
  have he : f a=t := by rw [←ht,map_smul,hf,smul_eq_mul,mul_one]
  change a=f a • M.rationalFundamentalClass
  rw [he]
  exact ht.symm

theorem rationalLocalize_of_integral {X : TopCat.{0}} (x : X) (q : ℕ) (b : rationalHomology X q)
    (a : integralHomology X q) (h : integralToRationalHomology X q a = b) :
    rationalLocalize X x q b =
      (integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ]
        (localIntegralHomologyMap X x q a)) := by
  subst h
  exact rationalLocalize_integral x q a

theorem localPush_fundamental_multiple {d N : ℕ} {X Y : TopCat.{0}} [T2Space X]
    (M : ClosedOrientedManifold.{0} d) (e : M.space ≃ₜ Y) (f : X ⟶ Y)
    (U : Set X) (ho : IsOpen U) (x : X) (hx : x∈U) (y : Y)
    (hmap : Set.MapsTo (singularSubspaceIncl U ≫ f)
      ((Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X)) ({y}ᶜ : Set Y))
    (hr : Module.finrank ℚ (rationalHomology M.space d)=1)
    (b : rationalHomology X d) (a₀ : integralHomology X d)
    (h₀ : integralToRationalHomology X d a₀ = b)
    (H : rationalLocalize Y y d (rationalHomologyMap f d b) =
      N • pointNeighborhoodLocalPush f U ho x hx y hmap d (rationalLocalize X x d b)) :
    ∃ m : ℤ, rationalHomologyMap (f ≫ TopCat.ofHom (e.symm : ContinuousMap Y M.space)) d b =
      ((N : ℚ) * (m : ℚ)) • M.rationalFundamentalClass := by
  obtain ⟨c,hc'⟩ := pointNeighborhoodLocalPush_integral f U ho x hx y hmap d
    (localIntegralHomologyMap X x d a₀)
  rw [rationalLocalize_of_integral x d b a₀ h₀,hc'] at H
  let g : Y ⟶ M.space := TopCat.ofHom (e.symm : ContinuousMap Y M.space)
  let y' := e.symm y
  have hg : Set.MapsTo g ({y}ᶜ : Set Y) ({y'}ᶜ : Set M.space) := fun _ ht he =>
    ht (Set.mem_singleton_iff.mpr (e.symm.injective (Set.mem_singleton_iff.mp he)))
  let c' := homologyMap (localIntegralPairChainMap g hg) d c
  have heval : rationalLocalize M.space y' d (rationalHomologyMap (f ≫ g) d b) =
      N • ((integralRationalLocalHomologyIso M.space y' d).hom
        ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] c')) := by
    rw [rationalHomologyMap_comp,LinearMap.comp_apply,rationalLocalize_natural g hg,H,map_nsmul]
    exact congrArg (N • ·) (localIntegralPairHomology_rationalized g hg d c)
  refine ⟨(Classical.choose (M.localOrientation y')) c',?_⟩
  change rationalHomologyMap (f ≫ g) d b = _
  rw [manifoldFundamentalClass_multiple_local M y' hr (rationalHomologyMap (f ≫ g) d b),
    heval,map_nsmul,rationalizedFundamentalLocalEquiv_integral,nsmul_eq_mul]

theorem projectiveBinaryProduct_fundamental_multiple
    (n : ℕ) (M : ClosedOrientedManifold.{0} (2*(n+1)))
    (e : M.space ≃ₜ complexProjectiveTop (n+1))
    (a : rationalHomology (complexProjectiveTop 1) 2) (ha : complexProjectiveFirstChernClass 1 a≠0)
    (a₀ : integralHomology (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (2*(n+1)))
    (h₀ : integralToRationalHomology (TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)) (2*(n+1)) a₀ =
      projectiveFactorTopClass a n) :
    ∃ m : ℤ, rationalHomologyMap (projectiveBinaryProductMap (n+1) ≫
      TopCat.ofHom (e.symm : ContinuousMap (complexProjectiveTop (n+1)) M.space))
      (2*(n+1)) (projectiveFactorTopClass a n) =
        (((n+1).factorial : ℚ) * (m : ℚ)) • M.rationalFundamentalClass := by
  let X := TopCat.of (Fin (n+1) → ComplexProjectiveSpace 2)
  let Y := complexProjectiveTop (n+1)
  let f := projectiveBinaryProductMap (n+1)
  let z (i : Fin (n+1)) : ℂ := i.val
  have hz : Function.Injective z := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨V',ho',hd'⟩ := (Set.finite_range z).t2_separation
  let V (i : Fin (n+1)) := V' (z i)
  have ho (i : Fin (n+1)) : IsOpen (V i) := (ho' (z i)).2
  have hc (i : Fin (n+1)) : z i∈V i := (ho' (z i)).1
  have hd : Pairwise fun i j => Disjoint (V i) (V j) := fun i j hij =>
    hd' (Set.mem_range_self i) (Set.mem_range_self j) (hz.ne hij)
  have hr : Module.finrank ℚ (rationalHomology M.space (2*(n+1)))=1 :=
    (rationalHomologyEquivOfHomotopy e.toHomotopyEquiv (2*(n+1))).finrank_eq.trans
      ((complexProjectiveHomologyEvenEquiv (n+1) (n+1) le_rfl).finrank_eq.trans (Module.finrank_self ℚ))
  exact localPush_fundamental_multiple (N := (n+1).factorial) M e f _ _ _ _ _ _ hr
    (projectiveFactorTopClass a n) a₀ h₀ (projectiveBinary_localPush_sum n a ha z hz V ho hc hd)

end Novikov
