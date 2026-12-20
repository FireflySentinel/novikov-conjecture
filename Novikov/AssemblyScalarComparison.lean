module

public import Novikov.AssemblyReducedSource
public import Novikov.VanishingParity
public import Novikov.ProjectiveProduct
public import Novikov.CrossedUnitizationKernel

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Bost Novikov.ProjectiveLFunctor
open scoped TensorProduct

namespace Novikov

variable (G : Type) [Group G]

def scalarUnitizationProjection : Unitization ℂ ℂ →⋆ₐ[ℂ] ℂ :=
  Unitization.starLift (NonUnitalStarAlgHom.id ℂ ℂ)

theorem scalarUnitizationProjection_apply (a : Unitization ℂ ℂ) :
    scalarUnitizationProjection a = a.fst+a.snd := by
  simp [scalarUnitizationProjection,Unitization.starLift]

theorem scalarUnitizationAction_trivial (g : G) (a : Unitization ℂ ℂ) :
    cstarUnitizationAction (AlgebraicTransport.trivialAction (G := G)) g a = a := by
  apply Unitization.ext
  · exact cstarUnitizationActionHom_fst _ _ _
  · change (cstarUnitizationActionHom (AlgebraicTransport.trivialAction (G:=G)) g a).snd = a.snd
    rw [cstarUnitizationActionHom_snd]
    rfl

theorem scalarUnitizationProjection_equivariant (g : G) (a : Unitization ℂ ℂ) :
    scalarUnitizationProjection (cstarUnitizationAction
      (AlgebraicTransport.trivialAction (G:=G)) g a) =
      AlgebraicTransport.trivialAction (G:=G) g (scalarUnitizationProjection a) := by
  rw [scalarUnitizationAction_trivial]
  rfl

abbrev ScalarCrossedProduct := CrossedProduct (AlgebraicTransport.trivialAction (G:=G))

abbrev ScalarUnitizationCrossedProduct :=
  CrossedProduct (cstarUnitizationAction (AlgebraicTransport.trivialAction (G:=G)))

def scalarCrossedProjection : ScalarUnitizationCrossedProduct G →⋆ₙ+* ScalarCrossedProduct G :=
  NonUnitalStarRingHom.ofClass (unitalCrossedCoefficientMap
    (cstarUnitizationAction (AlgebraicTransport.trivialAction (G:=G)))
    (AlgebraicTransport.trivialAction (G:=G)) scalarUnitizationProjection
    (scalarUnitizationProjection_equivariant G))

def scalarCrossedAugmentation : ScalarUnitizationCrossedProduct G →⋆ₙ+* ScalarCrossedProduct G :=
  NonUnitalStarRingHom.ofClass (crossedCStarUnitizationAugmentation
    (AlgebraicTransport.trivialAction (G:=G)))

theorem scalarCrossedProjection_apply (a : ScalarUnitizationCrossedProduct G) (g : G) :
    scalarCrossedProjection G a g = (a g).fst+(a g).snd :=
  scalarUnitizationProjection_apply (a g)

theorem scalarCrossedAugmentation_apply (a : ScalarUnitizationCrossedProduct G) (g : G) :
    scalarCrossedAugmentation G a g = (a g).fst := rfl

def scalarCrossedProductHom :
    ScalarUnitizationCrossedProduct G →⋆ₙ+* (ScalarCrossedProduct G × ScalarCrossedProduct G) where
  toFun a := (scalarCrossedProjection G a,scalarCrossedAugmentation G a)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' a b := Prod.ext (map_add _ a b) (map_add _ a b)
  map_mul' a b := Prod.ext (map_mul _ a b) (map_mul _ a b)
  map_star' a := Prod.ext (map_star _ a) (map_star _ a)

theorem scalarCrossedProductHom_bijective : Function.Bijective (scalarCrossedProductHom G) := by
  constructor
  · intro a b hab
    apply CrossedProduct.ext
    intro g
    have h₁ := congrArg (fun z : ScalarCrossedProduct G × ScalarCrossedProduct G => z.1 g) hab
    have h₂ := congrArg (fun z : ScalarCrossedProduct G × ScalarCrossedProduct G => z.2 g) hab
    change scalarCrossedProjection G a g = scalarCrossedProjection G b g at h₁
    change scalarCrossedAugmentation G a g = scalarCrossedAugmentation G b g at h₂
    rw [scalarCrossedProjection_apply,scalarCrossedProjection_apply] at h₁
    rw [scalarCrossedAugmentation_apply,scalarCrossedAugmentation_apply] at h₂
    refine Unitization.ext h₂ (add_left_cancel (a := (a g).fst) ?_)
    exact h₁.trans (congrArg (fun t => t+(b g).snd) h₂.symm)
  · rintro ⟨x,y⟩
    let α := AlgebraicTransport.trivialAction (G:=G)
    let a := crossedCStarUnitizationInclusion α (x-y)+crossedCStarUnitizationSection α y
    have ha (g : G) : a g = Unitization.inr (x g-y g)+Unitization.inl (y g) := rfl
    refine ⟨a,Prod.ext ?_ ?_⟩
    · apply CrossedProduct.ext
      intro g
      change scalarCrossedProjection G a g = x g
      rw [scalarCrossedProjection_apply,ha]
      change (0+y g)+((x g-y g)+0)=x g
      rw [zero_add,add_zero,add_sub_cancel]
    · apply CrossedProduct.ext
      intro g
      change scalarCrossedAugmentation G a g = y g
      rw [scalarCrossedAugmentation_apply,ha]
      change 0+y g=y g
      exact zero_add _

def scalarCrossedProductEquiv :
    ScalarUnitizationCrossedProduct G ≃⋆+* (ScalarCrossedProduct G × ScalarCrossedProduct G) :=
  StarRingEquiv.ofBijective (scalarCrossedProductHom G) (scalarCrossedProductHom_bijective G)

def rationalScalarCrossedProductEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] RingL (ScalarUnitizationCrossedProduct G) n) ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] RingL (ScalarCrossedProduct G) n) × (ℚ ⊗[ℤ] RingL (ScalarCrossedProduct G) n) :=
  (rationalRingLEquiv (scalarCrossedProductEquiv G) n).trans (rationalProjectiveProductEquiv n)

theorem rationalScalarCrossedProductEquiv_fst (n : ℤ)
    (x : ℚ ⊗[ℤ] RingL (ScalarUnitizationCrossedProduct G) n) :
    (rationalScalarCrossedProductEquiv G n x).1 = rationalRingLMap (scalarCrossedProjection G) n x := by
  let e := scalarCrossedProductEquiv G
  let R := ScalarCrossedProduct G
  have h := DFunLike.congr_fun (rationalProjectiveProductEquiv_fst (R:=R) (S:=R) n)
    (rationalRingLMap e.toNonUnitalStarRingHom n x)
  refine h.trans ?_
  rw [← LinearMap.comp_apply,← rationalRingLMap_comp]
  rfl

theorem rationalScalarCrossedProductEquiv_snd (n : ℤ)
    (x : ℚ ⊗[ℤ] RingL (ScalarUnitizationCrossedProduct G) n) :
    (rationalScalarCrossedProductEquiv G n x).2 = rationalRingLMap (scalarCrossedAugmentation G) n x := by
  let e := scalarCrossedProductEquiv G
  let R := ScalarCrossedProduct G
  have h := DFunLike.congr_fun (rationalProjectiveProductEquiv_snd (R:=R) (S:=R) n)
    (rationalRingLMap e.toNonUnitalStarRingHom n x)
  refine h.trans ?_
  rw [← LinearMap.comp_apply,← rationalRingLMap_comp]
  rfl

theorem rationalScalarCrossedKernel_bijective (n : ℤ) :
    Function.Bijective ((rationalRingLMap (scalarCrossedProjection G) n).domRestrict
      (LinearMap.ker (rationalRingLMap (scalarCrossedAugmentation G) n))) := by
  let e := rationalScalarCrossedProductEquiv G n
  constructor
  · intro x y h
    apply Subtype.ext
    apply e.injective
    apply Prod.ext
    · rw [rationalScalarCrossedProductEquiv_fst,rationalScalarCrossedProductEquiv_fst]
      exact h
    · rw [rationalScalarCrossedProductEquiv_snd,rationalScalarCrossedProductEquiv_snd]
      exact x.property.trans y.property.symm
  · intro x
    let y := e.symm (x,0)
    have hy : e y = (x,0) := e.apply_symm_apply _
    have haug : rationalRingLMap (scalarCrossedAugmentation G) n y=0 := by
      rw [← rationalScalarCrossedProductEquiv_snd]
      exact congrArg Prod.snd hy
    refine ⟨⟨y,haug⟩,?_⟩
    change rationalRingLMap (scalarCrossedProjection G) n y=x
    rw [← rationalScalarCrossedProductEquiv_fst]
    exact congrArg Prod.fst hy

variable (valid : StrictProjectiveAdTransport)

def scalarOrbitUnreducedProjection :
    transportOrbitProjectiveSpectrum valid (cstarUnitizationAction (AlgebraicTransport.trivialAction (G:=G))) ⟶
      completedProjectiveSpectrumDiagram valid G :=
  transportOrbitCoefficientSpectrumMap valid (cstarUnitizationAction (AlgebraicTransport.trivialAction (G:=G)))
    (AlgebraicTransport.trivialAction (G:=G)) scalarUnitizationProjection (scalarUnitizationProjection_equivariant G)

def scalarOrbitSpectrumProjection :
    reducedOrbitRationalSpectrumDiagram valid (AlgebraicTransport.trivialAction (G:=G)) ⟶
      completedProjectiveSpectrumDiagram valid G := by
  let α := AlgebraicTransport.trivialAction (G:=G)
  let ψ := scalarOrbitUnreducedProjection G valid
  refine {
    app := fun K => kernel.ι ((transportOrbitAugmentationSpectrumMap valid α).app K) ≫ ψ.app K
    naturality := ?_ }
  intro K L f
  change (reducedOrbitRationalSpectrumDiagram valid α).map f ≫
      kernel.ι ((transportOrbitAugmentationSpectrumMap valid α).app L) ≫ ψ.app L =
      (kernel.ι ((transportOrbitAugmentationSpectrumMap valid α).app K) ≫ ψ.app K) ≫
        (completedProjectiveSpectrumDiagram valid G).map f
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun m => m ≫ ψ.app L) (reducedOrbitRationalSpectrumDiagram_map_ι valid α f)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => kernel.ι ((transportOrbitAugmentationSpectrumMap valid α).app K) ≫ m)
          (ψ.naturality f)).trans (Category.assoc _ _ _).symm)))

theorem scalarOrbitSpectrumProjection_quasiIso_of_comparison (K : Orbit G) (H : Subgroup G)
    (a : ∀ n, ((transportOrbitProjectiveSpectrum valid
      (cstarUnitizationAction (AlgebraicTransport.trivialAction (G:=G)))).obj K).homology n ≃+
        (ℚ ⊗[ℤ] RingL (ScalarUnitizationCrossedProduct H) n))
    (b : ∀ n, ((completedProjectiveSpectrumDiagram valid G).obj K).homology n ≃+
        (ℚ ⊗[ℤ] RingL (ScalarCrossedProduct H) n))
    (ha : ∀ n x, b n (homologyMap ((transportOrbitAugmentationSpectrumMap valid
      (AlgebraicTransport.trivialAction (G:=G))).app K) n x) =
        rationalRingLMap (scalarCrossedAugmentation H) n (a n x))
    (hp : ∀ n x, b n (homologyMap ((scalarOrbitUnreducedProjection G valid).app K) n x) =
        rationalRingLMap (scalarCrossedProjection H) n (a n x)) :
    QuasiIso ((scalarOrbitSpectrumProjection G valid).app K) := by
  constructor
  intro n
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let α := AlgebraicTransport.trivialAction (G:=G)
  let q := (transportOrbitAugmentationSpectrumMap valid α).app K
  let s := (transportOrbitScalarSpectrumMap valid α).app K
  have hs : s ≫ q=𝟙 _ := congrArg (fun f => f.app K) (transportOrbitAugmentationSpectrum_split valid α)
  let c := Banach.splitKernelHomologyEquiv q s hs n
  let P := rationalRingLMap (scalarCrossedProjection H) n
  let Q := rationalRingLMap (scalarCrossedAugmentation H) n
  let π := homologyMap ((scalarOrbitSpectrumProjection G valid).app K) n
  let t : (kernel q).homology n → LinearMap.ker Q := fun x =>
    ⟨a n (c x).val, LinearMap.mem_ker.mpr
      ((ha n _).symm.trans ((b n).map_eq_zero_iff.mpr (c x).property))⟩
  have ht : Function.Bijective t := by
    constructor
    · intro x y hxy
      exact c.injective (Subtype.ext ((a n).injective (congrArg Subtype.val hxy)))
    · intro x
      let y := (a n).symm x.val
      have hy : homologyMap q n y=0 := by
        apply (b n).injective
        rw [ha,(b n).map_zero,AddEquiv.apply_symm_apply]
        exact x.property
      exact ⟨c.symm ⟨y,hy⟩,Subtype.ext (by simp [t,y])⟩
  have hπ (x : (kernel q).homology n) : b n (π x) = P.domRestrict (LinearMap.ker Q) (t x) := by
    change b n (homologyMap (kernel.ι q ≫ (scalarOrbitUnreducedProjection G valid).app K) n x)=_
    rw [homologyMap_comp]
    exact hp n (homologyMap (kernel.ι q) n x)
  have hπ' : Function.Bijective ((b n) ∘ π) := by
    have h := (rationalScalarCrossedKernel_bijective H n).comp ht
    exact (congrArg Function.Bijective (funext hπ)).mpr h
  exact ((b n).bijective.of_comp_iff' π).mp hπ'

theorem completedAssembly_of_scalarReduced
    (h : ∀ K : Orbit G, QuasiIso ((scalarOrbitSpectrumProjection G valid).app K))
    (ha : QuasiIso (orbitAssemblyChainMap G
      (reducedOrbitRationalSpectrumDiagram valid (AlgebraicTransport.trivialAction (G:=G))))) :
    QuasiIso (orbitAssemblyChainMap G (completedProjectiveSpectrumDiagram valid G)) := by
  let p := scalarOrbitSpectrumProjection G valid
  let P := (Orbit.FiniteOrbits G).ι
  have : QuasiIso (rationalSpectrumBarNatMap (Functor.whiskerLeft P p)) :=
    rationalSpectrumBarNatMap_quasiIso _ (fun K => h K.obj)
  have : QuasiIso (p.app (Orbit.terminal G)) := h _
  have := ha
  apply (quasiIso_iff_comp_left (rationalSpectrumBarNatMap (Functor.whiskerLeft P p)) _).mp
  rw [KK.orbitAssemblyChainMap_natural]
  infer_instance

end Novikov
