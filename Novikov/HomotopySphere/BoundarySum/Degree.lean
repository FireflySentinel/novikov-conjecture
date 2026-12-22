module

public import Novikov.HomotopySphere.SumDefinition
public import Novikov.HomotopySphere.ContractibleBound
public import Novikov.HomotopySphere.OddSurgery.Linking.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open OAI.Topology.SingularHomology

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (HandleSphere)

variable {m : ℕ}

theorem map_fundamentalClass_of_collapse {M₁ M₂ M : OrientedHomotopySphere.{u} (m + 2)}
    (h : ConnectedSum M₁ M₂ M) (f : C(M.space, M₁.space)) (hf : ∀ a, f (h.old₁ a) = a.1)
    (x : puncture M₁ (h.disc₁ (ballCenter (m + 2))))
    (hx : ∀ y, f y = x.1 → y = h.old₁ x) :
    integralHomologyMap (TopCat.ofHom f) (m + 2) M.fundamentalClass = M₁.fundamentalClass := by
  set y := h.old₁ x with hy
  set g : TopCat.of ({y}ᶜ : Set M.space) ⟶ TopCat.of ({x.1}ᶜ : Set M₁.space) :=
    TopCat.ofHom ⟨fun z => ⟨f z.1, fun e => z.2 (hx _ e)⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ with hg
  set γ := cokernel.map (integralSingularChainFunctor.map (puncturedSpaceInclusion M.space y))
    (integralSingularChainFunctor.map (puncturedSpaceInclusion M₁.space x.1))
    (integralSingularChainFunctor.map g) (integralSingularChainFunctor.map (TopCat.ofHom f))
    (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) with hγ
  have hπ : cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion M.space y)) ≫ γ =
      integralSingularChainFunctor.map (TopCat.ofHom f) ≫
        cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion M₁.space x.1)) :=
    cokernel.π_desc _ _ _
  obtain ⟨c, hc₁, hc₂⟩ := h.old₁_preservesOrientation x
  have hcomp : injectiveLocalHomologyMap (Y := M₁.space)
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective x (m + 2) c =
      HomologicalComplex.homologyMap γ (m + 2)
        (injectiveLocalHomologyMap (Y := M.space)
          (TopCat.ofHom ⟨h.old₁, h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩)
          h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective x (m + 2) c) := by
    set j : TopCat.of (puncture M₁ (h.disc₁ (ballCenter (m + 2)))) ⟶ M.space :=
      TopCat.ofHom ⟨h.old₁, h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩ with hj
    set v : TopCat.of (puncture M₁ (h.disc₁ (ballCenter (m + 2)))) ⟶ M₁.space :=
      TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hv
    have hjv : j ≫ TopCat.ofHom f = v := TopCat.hom_ext (ContinuousMap.ext hf)
    have key : cokernel.map (integralSingularChainFunctor.map
          (puncturedSpaceInclusion (TopCat.of (puncture M₁ (h.disc₁ (ballCenter (m + 2))))) x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion M.space y))
        (integralSingularChainFunctor.map (puncturedMap j
          h.old₁_isSmoothOpenEmbedding.isOpenEmbedding.injective x))
        (integralSingularChainFunctor.map j)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) ≫ γ =
        cokernel.map (integralSingularChainFunctor.map
          (puncturedSpaceInclusion (TopCat.of (puncture M₁ (h.disc₁ (ballCenter (m + 2))))) x))
        (integralSingularChainFunctor.map (puncturedSpaceInclusion M₁.space x.1))
        (integralSingularChainFunctor.map (puncturedMap v Subtype.val_injective x))
        (integralSingularChainFunctor.map v)
        (by rw [← Functor.map_comp, ← Functor.map_comp]; rfl) := by
      refine (cancel_epi (cokernel.π _)).mp ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ γ) (cokernel.π_desc _ _ _)).trans ?_
      rw [Category.assoc, hπ, ← Category.assoc, ← Functor.map_comp, hjv]
      exact (cokernel.π_desc _ _ _).symm
    have e := congrArg (fun q => HomologicalComplex.homologyMap q (m + 2)) key
    simp only [HomologicalComplex.homologyMap_comp] at e
    exact (ConcreteCategory.congr_hom e c).symm
  have hloc : localIntegralHomologyMap M₁.space x.1 (m + 2)
      (integralHomologyMap (TopCat.ofHom f) (m + 2) M.fundamentalClass) =
      localIntegralHomologyMap M₁.space x.1 (m + 2) M₁.fundamentalClass := by
    refine Eq.trans ?_ hc₁
    rw [hcomp, hc₂]
    have e := congrArg (fun q => HomologicalComplex.homologyMap q (m + 2)) hπ
    simp only [HomologicalComplex.homologyMap_comp] at e
    exact (ConcreteCategory.congr_hom e M.fundamentalClass).symm
  obtain ⟨i⟩ : Nonempty (integralHomology M₁.space (m + 2) ≃ₗ[ℤ] ℤ) := by
    obtain ⟨eS⟩ := M₁.homotopyEquivSphere
    have eS' : ContinuousMap.HomotopyEquiv M₁.space (HandleSphere (m + 3)) := eS
    obtain ⟨s⟩ := (OddSurgery.exists_homology_sphere_equiv m).1
    exact ⟨(OddSurgery.homologyEquiv M₁.space (m + 2)).trans
      ((LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv eS' (m + 2))).trans s)⟩
  set w := integralHomologyMap (TopCat.ofHom f) (m + 2) M.fundamentalClass with hw
  obtain ⟨e, he⟩ := M₁.localOrientation x.1
  set ψ : integralHomology M₁.space (m + 2) →ₗ[ℤ] ℤ :=
    e.toLinearMap.comp (localIntegralHomologyMap M₁.space x.1 (m + 2)) with hψ
  have hgen (a : integralHomology M₁.space (m + 2)) : a = i a • i.symm 1 := by
    refine i.injective ?_
    rw [map_zsmul, i.apply_symm_apply, smul_eq_mul, mul_one]
  have hval (a : integralHomology M₁.space (m + 2)) : ψ a = i a * ψ (i.symm 1) := by
    conv_lhs => rw [hgen a]
    rw [map_zsmul, smul_eq_mul]
  have h₁ : ψ M₁.fundamentalClass = 1 := he
  have h₂ : ψ w = 1 := (congrArg e hloc).trans he
  have h₃ : ψ (i.symm 1) ≠ 0 := fun h0 => by
    rw [hval, h0, mul_zero] at h₁
    exact zero_ne_one h₁
  refine i.injective (mul_right_cancel₀ h₃ ?_)
  rw [← hval, ← hval, h₁, h₂]

end Novikov.HomotopySphere
