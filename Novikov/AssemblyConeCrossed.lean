module

public import Novikov.AssemblyConeContractible
public import Novikov.KKFunctor
public import Novikov.CrossedProduct.CoefficientMap
public import NovikovDefinitions.OrbitCoefficient
public import Bost.MeyerNest.KKCone.Paths

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Bost Bost.CrossedProduct Bost.MeyerNest
open Novikov.LTheory
open scoped ComplexOrder CStarAlgebra unitInterval

namespace Novikov.Banach

variable {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G)

def crossedMap {X Y : KK.Obj.{0} ℂ G} (f : KK.EquivHom X Y) :
    CrossedProduct (X.alg.action.restrict H.subtype) →⋆ₙₐ[ℂ]
      CrossedProduct (Y.alg.action.restrict H.subtype) :=
  mapStarCoefficients f.toHom f.norm_le (fun h x => f.equivariant h.val x)

theorem crossedMap_apply {X Y : KK.Obj.{0} ℂ G} (f : KK.EquivHom X Y)
    (a : CrossedProduct (X.alg.action.restrict H.subtype)) (h : H) :
    crossedMap H f a h=f.toHom (a h) := rfl

theorem crossedProduct_norm_eq_tsum {K A : Type*} [Group K] [NonUnitalNormedRing A] [NormedSpace ℂ A]
    {α : IsometricAction ℂ K A} (a : CrossedProduct α) : ‖a‖=∑' k, ‖a k‖ :=
  Bost.CrossedProduct.norm_eq_tsum a

section Cone

variable (B : KK.Obj.{0} ℂ G)

theorem coneInclusion_injective :
    Function.Injective (KKCone.incl (KK.EquivHom.id B)).toHom := by
  intro a b h
  apply Loop.atTime_injective
  intro t
  rw [← KKCone.eval_incl (KK.EquivHom.id B),← KKCone.eval_incl (KK.EquivHom.id B),h]

theorem coneProjection_surjective :
    Function.Surjective (KKCone.proj (KK.EquivHom.id B)).toHom := by
  intro b
  let p : C(I,B.alg.carrier) := ⟨fun t => ((t : ℝ) : ℂ) • b,
    (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
  refine ⟨⟨(b,p),?_,?_⟩,rfl⟩
  · change (((0 : I) : ℝ) : ℂ) • b=0
    rw [Set.Icc.coe_zero,Complex.ofReal_zero,zero_smul]
  · change (((1 : I) : ℝ) : ℂ) • b=b
    rw [Set.Icc.coe_one,Complex.ofReal_one,one_smul]

theorem crossedCone_proj_incl :
    (crossedMap H (KKCone.proj (KK.EquivHom.id B))).comp
      (crossedMap H (KKCone.incl (KK.EquivHom.id B)))=0 := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply CrossedProduct.ext
  intro h
  exact KKCone.proj_incl (KK.EquivHom.id B) (a h)

def crossedConePathValue (a : CrossedProduct
    ((KKCone.obj (KK.EquivHom.id B)).alg.action.restrict H.subtype)) :
    C(I,CrossedProduct (B.alg.action.restrict H.subtype)) where
  toFun t := crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)) a
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro t₀
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    let φ (t : I) := (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)).toHom
    have hn (t : I) : ‖crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)) a-
        crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t₀)) a‖=
        ∑' h : H, ‖φ t (a h)-φ t₀ (a h)‖ :=
      crossedProduct_norm_eq_tsum _
    simp only [hn]
    have h := tendsto_tsum_of_dominated_convergence (𝓕:=nhds t₀)
      (f:=fun t (h : H) => ‖φ t (a h)-φ t₀ (a h)‖) (g:=fun _ => (0 : ℝ))
      (bound:=fun h => 2*‖a h‖) (a.summable_norm.mul_left 2) (fun h => by
        have hc : Continuous fun t : I => φ t (a h) :=
          (KKCone.eval_continuous (KK.EquivHom.id B) (a h)).comp unitInterval.continuous_symm
        exact tendsto_iff_norm_sub_tendsto_zero.mp (hc.tendsto t₀)) (Filter.Eventually.of_forall
        (fun t h => by
          rw [norm_norm,two_mul]
          exact (norm_sub_le _ _).trans (add_le_add
            ((KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)).norm_le (a h))
            ((KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t₀)).norm_le (a h)))))
    rwa [tsum_zero] at h

def crossedConePath :
    CrossedProduct ((KKCone.obj (KK.EquivHom.id B)).alg.action.restrict H.subtype) →⋆ₙₐ[ℂ]
      PathCone (CrossedProduct (B.alg.action.restrict H.subtype)) where
  toFun a := ⟨crossedConePathValue H B a,by
    intro t ht
    obtain rfl : t=1 := ht
    change crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm 1)) a=0
    rw [unitInterval.symm_one]
    apply CrossedProduct.ext
    intro h
    exact KKCone.eval_zero (KK.EquivHom.id B) (a h)⟩
  map_smul' c a := Subtype.ext (ContinuousMap.ext fun t =>
    map_smul (crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t))) c a)
  map_zero' := Subtype.ext (ContinuousMap.ext fun t =>
    map_zero (crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t))))
  map_add' a b := Subtype.ext (ContinuousMap.ext fun t =>
    map_add (crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t))) a b)
  map_mul' a b := Subtype.ext (ContinuousMap.ext fun t =>
    map_mul (crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t))) a b)
  map_star' a := Subtype.ext (ContinuousMap.ext fun t =>
    map_star (crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t))) a)

theorem crossedConePath_continuous : Continuous (crossedConePath H B) := by
  refine AddMonoidHomClass.continuous_of_bound (crossedConePath H B) 1 (fun a => ?_)
  rw [one_mul]
  change ‖crossedConePathValue H B a‖≤‖a‖
  refine (ContinuousMap.norm_le _ (norm_nonneg a)).mpr (fun t => ?_)
  change ‖crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)) a‖≤‖a‖
  rw [crossedProduct_norm_eq_tsum,crossedProduct_norm_eq_tsum]
  have hle (h : H) : ‖crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)) a h‖≤‖a h‖ :=
    (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm t)).norm_le (a h)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle a.summable_norm).tsum_le_tsum hle
    a.summable_norm

theorem identityCone_crossed_cofiberMap_bijective
    (hE : ∀ n, Subsingleton (ReducedProjectiveRationalL
      (CrossedProduct ((KKCone.obj (KK.EquivHom.id B)).alg.action.restrict H.subtype)) n)) (n : ℤ)
    (hθ : Function.Bijective (homologyMap (stableBanachExtensionCofiberMap
      (coneEnd (CrossedProduct (B.alg.action.restrict H.subtype)))) n)) :
    Function.Bijective (homologyMap (extensionChainCofiberMap
      (stableReducedRingMap (crossedMap H (KKCone.incl (KK.EquivHom.id B))))
      (stableReducedRingMap (crossedMap H (KKCone.proj (KK.EquivHom.id B))))
      (stableReducedRingMap_comp_zero _ _ (crossedCone_proj_incl H B))) n) := by
  have hisometry (d : B.susp.alg.carrier) : ‖(KKCone.incl (KK.EquivHom.id B)).toHom d‖=‖d‖ :=
    NonUnitalStarAlgHom.norm_map (KKCone.incl (KK.EquivHom.id B)).toHom (coneInclusion_injective B) d
  refine contractibleExtension_cofiberMap_bijective _ _ ?_ ?_ ?_ (crossedCone_proj_incl H B) ?_
    (crossedConePath H B) (crossedConePath_continuous H B) ?_ hE n hθ
  · exact continuous_coefficientLinearMap (KKCone.proj (KK.EquivHom.id B)).toHom.toNonUnitalAlgHom
      (KKCone.proj (KK.EquivHom.id B)).norm_le
  · exact mapCoefficients_surjective (KKCone.proj (KK.EquivHom.id B)).toHom.toNonUnitalAlgHom
      (KKCone.proj (KK.EquivHom.id B)).norm_le
      (fun h x => (KKCone.proj (KK.EquivHom.id B)).equivariant h.val x) (coneProjection_surjective B)
  · exact mapCoefficients_injective (KKCone.incl (KK.EquivHom.id B)).toHom.toNonUnitalAlgHom
      hisometry (fun h x => (KKCone.incl (KK.EquivHom.id B)).equivariant h.val x)
  · intro e he
    have h := mapCoefficients_range_eq_ker
      (α := (KKCone.obj (KK.EquivHom.id B)).alg.action.restrict H.subtype)
      (β := B.alg.action.restrict H.subtype) (δ := B.susp.alg.action.restrict H.subtype)
      (KKCone.proj (KK.EquivHom.id B)).toHom.toNonUnitalAlgHom
      (KKCone.proj (KK.EquivHom.id B)).norm_le
      (fun h x => (KKCone.proj (KK.EquivHom.id B)).equivariant (Subgroup.subtype H h) x)
      (KKCone.incl (KK.EquivHom.id B)).toHom.toNonUnitalAlgHom hisometry
      (fun h x => (KKCone.incl (KK.EquivHom.id B)).equivariant (Subgroup.subtype H h) x)
      (fun a => by
        constructor
        · intro ha
          exact Cone.exists_incl (KKCone.hom (KK.EquivHom.id B)) a ha
        · rintro ⟨d,rfl⟩
          exact KKCone.proj_incl (KK.EquivHom.id B) d)
    exact h.ge he
  · apply NonUnitalStarAlgHom.ext
    intro a
    change crossedMap H (KKCone.eval (KK.EquivHom.id B) (unitInterval.symm 0)) a=
      crossedMap H (KKCone.proj (KK.EquivHom.id B)) a
    rw [unitInterval.symm_zero]
    apply CrossedProduct.ext
    intro h
    exact KKCone.eval_one (KK.EquivHom.id B) (a h)

end Cone

end Novikov.Banach
