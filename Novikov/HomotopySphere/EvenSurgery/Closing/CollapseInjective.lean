module

public import Novikov.SerreClass.Projection.SphereClass
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.HomotopySphere.StandardSphere
public import Novikov.HomotopySphere.ContractibleBound
public import Novikov.HomotopySphere.Framed.Obstruction.Pontryagin
public import Novikov.HigherSignature
public import Novikov.HomotopySphere.OddSurgery.Linking.Sphere
public import Novikov.SerreClass.Element.PlaneClass
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval CategoryTheory CategoryTheory.Limits
open OAI.Topology.SingularHomology
open Novikov.HomotopySphere

namespace Novikov.HomotopySphere.EvenSurgery.Closing

theorem bijective_injectiveLocalHomologyMap_of_isOpenEmbedding {X Y : TopCat.{0}} [T1Space Y]
    (f : X ⟶ Y) (hf : IsOpenEmbedding f) (x : X) (n : ℕ) :
    Bijective (injectiveLocalHomologyMap f hf.injective x n) := by
  have hm : MapsTo f.hom ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) := fun z hz h => hz (hf.injective h)
  set q := Relative.inducedMap ℤ ({x}ᶜ : Set X) ({f x}ᶜ : Set Y) f.hom hm with hq
  have qi : q.QuasiIso := by
    have pre : f.hom ⁻¹' ({f x}ᶜ : Set Y) = ({x}ᶜ : Set X) := by
      ext z
      exact not_congr hf.injective.eq_iff
    have h := Relative.excision ℤ f.hom (V := ({f x}ᶜ : Set Y)) isOpen_compl_singleton hf
      (by
        refine eq_univ_of_forall fun y => ?_
        by_cases e : y = f x
        · exact Or.inl ⟨x, e.symm⟩
        · exact Or.inr e)
    have gen : ∀ (U : Set X) (_ : f.hom ⁻¹' ({f x}ᶜ : Set Y) = U) (hm' : MapsTo f.hom U ({f x}ᶜ : Set Y)),
        (Relative.inducedMap ℤ U ({f x}ᶜ : Set Y) f.hom hm').QuasiIso := by
      intro U hU hm'
      subst hU
      exact h
    exact gen _ pre hm
  have square : (integralLocalChainOAI_iso X x).hom ≫ oaiIntegralChainMap q =
      cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
          (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
          (integralSingularChainFunctor.map (_root_.Novikov.HomotopySphere.puncturedMap f hf.injective x))
          (integralSingularChainFunctor.map f)
          (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) ≫
        (integralLocalChainOAI_iso Y (f x)).hom := by
    refine (cancel_epi (cokernel.π _)).mp ?_
    have levels : oaiIntegralRelativeProjection X ({x}ᶜ : Set X) ≫ oaiIntegralChainMap q =
        oaiIntegralChainMap (inducedMap ℤ f.hom) ≫
          oaiIntegralRelativeProjection Y ({f x}ᶜ : Set Y) := by
      apply HomologicalComplex.Hom.ext
      funext k
      refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
      rfl
    let πX := cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
    let πY := cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y (f x)))
    let om := oaiIntegralChainMap (inducedMap ℤ f.hom)
    let pY := oaiIntegralRelativeProjection Y ({f x}ᶜ : Set Y)
    have left : πX ≫ (integralLocalChainOAI_iso X x).hom ≫ oaiIntegralChainMap q =
        ((integralSingularOAI_iso X).hom ≫ om) ≫ pY :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ oaiIntegralChainMap q) (integralLocalChainOAI_iso_projection X x)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg ((integralSingularOAI_iso X).hom ≫ ·) levels).trans
              (Category.assoc _ _ _).symm)))
    refine left.trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (integralLocalChainOAI_iso Y (f x)).hom) (cokernel.π_desc _ _ _)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (integralSingularChainFunctor.map f ≫ ·)
              (integralLocalChainOAI_iso_projection Y (f x))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ pY) (integralSingularOAI_iso_natural f))))))
  have comm : ∀ a, integralLocalHomologyEquiv Y (f x) n
      (injectiveLocalHomologyMap f hf.injective x n a) =
      q.homologyMap n (integralLocalHomologyEquiv X x n a) := by
    intro a
    let F := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
    have h := (F.map_comp _ _).symm.trans ((congrArg F.map square).trans (F.map_comp _ _))
    have e := ConcreteCategory.congr_hom h a
    exact (congrArg (oaiIntegralHomologyEquiv (Relative.complex ℤ ({f x}ᶜ : Set Y)) n)
      e.symm).trans (oaiIntegralHomologyEquiv_natural q n _)
  have e : (injectiveLocalHomologyMap f hf.injective x n :
      localIntegralHomology X x n → localIntegralHomology Y (f x) n) =
      (integralLocalHomologyEquiv Y (f x) n).symm ∘ q.homologyMap n ∘
        integralLocalHomologyEquiv X x n := by
    funext a
    exact (integralLocalHomologyEquiv Y (f x) n).eq_symm_apply.2 (comm a)
  rw [e]
  exact (integralLocalHomologyEquiv Y (f x) n).symm.bijective.comp
    ((qi n).comp (integralLocalHomologyEquiv X x n).bijective)
theorem injective_cohomology_of_collapse {m : ℕ} (T : ClosedOrientedManifold.{0} (m + 2))
    (c : C(T.space, OnePoint (Fin (m + 2) → ℝ))) (g : (Fin (m + 2) → ℝ) → T.space)
    (go : IsOpenEmbedding g) (cg : ∀ v, c (g v) = (v : OnePoint (Fin (m + 2) → ℝ)))
    (only : ∀ (z) (v : Fin (m + 2) → ℝ), c z = (v : OnePoint (Fin (m + 2) → ℝ)) → z = g v) :
    Injective (rationalCohomologyMap (TopCat.ofHom c) (m + 2)) := by
  obtain ⟨S, ⟨φ⟩⟩ := exists_standardSphere_data.{0} (n := m + 2) (by omega)
  let k : OnePoint (Fin (m + 2) → ℝ) ≃ₜ S.space :=
    (onePointEquivSphereOfFinrankEq (ι := Fin (m + 2 + 1)) (V := Fin (m + 2) → ℝ)
      (by rw [Module.finrank_fin_fun, Fintype.card_fin])).trans φ.toHomeomorph.symm
  let f : C(T.space, S.space) := (k : C(OnePoint (Fin (m + 2) → ℝ), S.space)).comp c
  have main : Injective (rationalCohomologyMap (TopCat.ofHom f) (m + 2)) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    set y₀ : T.space := g 0 with hy₀
    set F : T.space ⟶ S.space := TopCat.ofHom f with hF
    have : T2Space T.space := T.hausdorff
    set w := integralHomologyMap F (m + 2) T.fundamentalClass with hw
    have fiber : ∀ z : T.space, F z = F y₀ → z = y₀ := by
      intro z h
      have h' : c z = c (g 0) := k.injective h
      rw [cg] at h'
      exact only z 0 h'
    set p : TopCat.of ({y₀}ᶜ : Set T.space) ⟶ TopCat.of ({F y₀}ᶜ : Set S.space) :=
      TopCat.ofHom ⟨fun z => ⟨F z.1, fun e => z.2 (fiber _ e)⟩,
        (F.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hp
    set γ := cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion T.space y₀))
      (integralSingularChainFunctor.map (puncturedSpaceInclusion S.space (F y₀)))
      (integralSingularChainFunctor.map p) (integralSingularChainFunctor.map F)
      (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) with hγ
    have hπ : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion T.space y₀)) ≫
          γ = integralSingularChainFunctor.map F ≫
        cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion S.space (F y₀))) :=
      cokernel.π_desc _ _ _
    have natural : localIntegralHomologyMap S.space (F y₀) (m + 2) w =
        HomologicalComplex.homologyMap γ (m + 2)
          (localIntegralHomologyMap T.space y₀ (m + 2) T.fundamentalClass) := by
      have e := congrArg (fun q => HomologicalComplex.homologyMap q (m + 2)) hπ
      simp only [HomologicalComplex.homologyMap_comp] at e
      exact (ConcreteCategory.congr_hom e T.fundamentalClass).symm
    set j : TopCat.of (Fin (m + 2) → ℝ) ⟶ T.space := TopCat.ofHom ⟨g, go.continuous⟩ with hj
    have jo : IsOpenEmbedding j := go
    have Fo : IsOpenEmbedding (j ≫ F) := by
      have e : (j ≫ F : (Fin (m + 2) → ℝ) → S.space) = k ∘ ((↑) : (Fin (m + 2) → ℝ) →
          OnePoint (Fin (m + 2) → ℝ)) := funext fun v => congrArg k (cg v)
      change IsOpenEmbedding (j ≫ F : (Fin (m + 2) → ℝ) → S.space)
      rw [e]
      exact k.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    have key : cokernel.map (integralSingularChainFunctor.map
          (puncturedSpaceInclusion (TopCat.of (Fin (m + 2) → ℝ)) (0 : Fin (m + 2) → ℝ)))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion T.space y₀))
        (integralSingularChainFunctor.map
          (_root_.Novikov.HomotopySphere.puncturedMap j jo.injective (0 : Fin (m + 2) → ℝ)))
        (integralSingularChainFunctor.map j)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) ≫ γ =
        cokernel.map (integralSingularChainFunctor.map
          (puncturedSpaceInclusion (TopCat.of (Fin (m + 2) → ℝ)) (0 : Fin (m + 2) → ℝ)))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion S.space (F y₀)))
        (integralSingularChainFunctor.map
          (_root_.Novikov.HomotopySphere.puncturedMap (j ≫ F) Fo.injective
            (0 : Fin (m + 2) → ℝ)))
        (integralSingularChainFunctor.map (j ≫ F))
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) := by
      refine (cancel_epi (cokernel.π _)).mp ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ γ) (cokernel.π_desc _ _ _)).trans ?_
      rw [Category.assoc, hπ, ← Category.assoc, ← Functor.map_comp]
      exact (cokernel.π_desc _ _ _).symm
    have γbij : Bijective (HomologicalComplex.homologyMap γ (m + 2)) := by
      have b₁ := bijective_injectiveLocalHomologyMap_of_isOpenEmbedding j jo
        (0 : Fin (m + 2) → ℝ) (m + 2)
      have b₂ := bijective_injectiveLocalHomologyMap_of_isOpenEmbedding (j ≫ F) Fo
        (0 : Fin (m + 2) → ℝ) (m + 2)
      have e := congrArg (fun q => HomologicalComplex.homologyMap q (m + 2)) key
      simp only [HomologicalComplex.homologyMap_comp] at e
      have comp : (HomologicalComplex.homologyMap γ (m + 2)).hom ∘
          injectiveLocalHomologyMap j jo.injective (0 : Fin (m + 2) → ℝ) (m + 2) =
          injectiveLocalHomologyMap (j ≫ F) Fo.injective (0 : Fin (m + 2) → ℝ) (m + 2) :=
        funext fun a => ConcreteCategory.congr_hom e a
      refine ⟨fun a b h => ?_, fun y => ?_⟩
      · obtain ⟨a', rfl⟩ := b₁.2 a
        obtain ⟨b', rfl⟩ := b₁.2 b
        refine congrArg _ (b₂.1 ?_)
        rw [← comp]
        exact h
      · obtain ⟨a, ha⟩ := b₂.2 y
        refine ⟨injectiveLocalHomologyMap j jo.injective (0 : Fin (m + 2) → ℝ) (m + 2) a, ?_⟩
        rw [← ha, ← comp]
        rfl
    obtain ⟨i⟩ : Nonempty (integralHomology S.space (m + 2) ≃ₗ[ℤ] ℤ) := by
      obtain ⟨eS⟩ := S.homotopyEquivSphere
      have eS' : ContinuousMap.HomotopyEquiv S.space (SmoothCobordism.HandleSphere (m + 3)) := eS
      obtain ⟨s⟩ := (OddSurgery.exists_homology_sphere_equiv m).1
      exact ⟨(OddSurgery.homologyEquiv S.space (m + 2)).trans
        ((LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv eS' (m + 2))).trans s)⟩
    obtain ⟨eS, heS⟩ := S.localOrientation (F y₀)
    obtain ⟨eT, heT⟩ := T.localOrientation y₀
    let G := LinearEquiv.ofBijective (HomologicalComplex.homologyMap γ (m + 2)).hom γbij
    have unit₁ : IsUnit (eS (localIntegralHomologyMap S.space (F y₀) (m + 2) w)) := by
      have e : localIntegralHomologyMap T.space y₀ (m + 2) T.fundamentalClass = eT.symm 1 :=
        eT.injective (by rw [heT, eT.apply_symm_apply])
      let A : ℤ ≃ₗ[ℤ] ℤ := (eT.symm.trans G).trans eS
      have a1 : eS (localIntegralHomologyMap S.space (F y₀) (m + 2) w) = A 1 := by
        rw [natural, e]
        rfl
      rw [a1]
      refine IsUnit.of_mul_eq_one (A.symm 1) ?_
      have h := A.apply_symm_apply 1
      have l : A (A.symm 1) = A.symm 1 * A 1 := by
        conv_lhs => rw [show A.symm 1 = A.symm 1 • (1 : ℤ) by rw [smul_eq_mul, mul_one]]
        rw [map_zsmul, smul_eq_mul]
      rw [l, mul_comm] at h
      exact h
    have unit₂ : IsUnit (i w) := by
      set ψ : integralHomology S.space (m + 2) →ₗ[ℤ] ℤ :=
        eS.toLinearMap.comp (localIntegralHomologyMap S.space (F y₀) (m + 2)) with hψ
      have gen : w = i w • i.symm 1 := by
        refine i.injective ?_
        rw [map_zsmul, i.apply_symm_apply, smul_eq_mul, mul_one]
      have val : ψ w = i w * ψ (i.symm 1) := by
        conv_lhs => rw [gen]
        rw [map_zsmul, smul_eq_mul]
      change IsUnit (ψ w) at unit₁
      rw [val] at unit₁
      exact isUnit_of_mul_isUnit_left unit₁
    have sign : w = S.fundamentalClass ∨ w = -S.fundamentalClass := by
      have v := isUnit_fundamentalClass S i
      rcases Int.isUnit_iff.1 unit₂ with h | h <;> rcases Int.isUnit_iff.1 v with h' | h'
      · exact Or.inl (i.injective (h.trans h'.symm))
      · exact Or.inr (i.injective (by rw [map_neg, h, h', neg_neg]))
      · exact Or.inr (i.injective (by rw [map_neg, h, h']))
      · exact Or.inl (i.injective (h.trans h'.symm))
    have : PathConnectedSpace S.space := S.pathConnectedSpace (by omega)
    refine eq_zero_of_apply_rationalFundamentalClass S.toClosedOrientedManifold a ?_
    have push : rationalHomologyMap F (m + 2) T.rationalFundamentalClass =
        integralToRationalHomology S.space (m + 2) w :=
      ConcreteCategory.congr_hom (integralToRationalHomology_natural F (m + 2)) T.fundamentalClass
    have zero : a (rationalHomologyMap F (m + 2) T.rationalFundamentalClass) = 0 :=
      LinearMap.congr_fun ha T.rationalFundamentalClass
    rw [push] at zero
    change a (integralToRationalHomology S.space (m + 2) S.fundamentalClass) = 0
    rcases sign with h | h
    · rwa [h] at zero
    · rw [h, map_neg] at zero
      exact neg_eq_zero.1 ((map_neg a _).symm.trans zero)
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  set K : TopCat.of (OnePoint (Fin (m + 2) → ℝ)) ⟶ S.space :=
    TopCat.ofHom (k : C(OnePoint (Fin (m + 2) → ℝ), S.space)) with hK
  set K' : S.space ⟶ TopCat.of (OnePoint (Fin (m + 2) → ℝ)) :=
    TopCat.ofHom (k.symm : C(S.space, OnePoint (Fin (m + 2) → ℝ))) with hK'
  have inv : K ≫ K' = 𝟙 _ := TopCat.hom_ext (ContinuousMap.ext fun x => k.symm_apply_apply x)
  have split : TopCat.ofHom f = TopCat.ofHom c ≫ K := rfl
  have back : rationalCohomologyMap K (m + 2) (rationalCohomologyMap K' (m + 2) a) = a := by
    rw [← Novikov.Serre.cohomologyMap_comp, inv]
    have i : rationalHomologyMap (𝟙 (TopCat.of (OnePoint (Fin (m + 2) → ℝ)))) (m + 2) =
        LinearMap.id := by
      unfold rationalHomologyMap
      rw [CategoryTheory.Functor.map_id]
      rfl
    unfold rationalCohomologyMap
    rw [i]
    rfl
  have z : rationalCohomologyMap (TopCat.ofHom f) (m + 2) (rationalCohomologyMap K' (m + 2) a) =
      0 := by
    rw [split, Novikov.Serre.cohomologyMap_comp, back]
    exact ha
  have h := main (z.trans (map_zero _).symm)
  rw [← back, h, map_zero]

end Novikov.HomotopySphere.EvenSurgery.Closing
