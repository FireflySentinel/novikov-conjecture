module

public import Novikov.BottReducedSuspension
public import Novikov.C0Postcomposition

@[expose] public section

noncomputable section

open scoped ZeroAtInfty

namespace Novikov.BottPeriodicity

open Cut LTheory

section WittComposition

variable {X Y Z : Type*}
  [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X]
  [SMulCommClass ℂ X X] [StarModule ℂ X]
  [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y]
  [SMulCommClass ℂ Y Y] [StarModule ℂ Y]
  [NonUnitalRing Z] [StarRing Z] [Module ℂ Z] [IsScalarTower ℂ Z Z]
  [SMulCommClass ℂ Z Z] [StarModule ℂ Z]

theorem reducedWittMap_comp_apply (f : X →⋆ₙₐ[ℂ] Y) (g : Y →⋆ₙₐ[ℂ] Z)
    (x : ReducedRationalWitt X) :
    reducedRationalWittMap (g.comp f) x = reducedRationalWittMap g (reducedRationalWittMap f x) :=
  DFunLike.congr_fun (reducedRationalWittMap_comp f g) x

end WittComposition

variable {A B : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B)

theorem scalarKernelEquiv_natural_val (x : ReducedRationalWitt A) :
    RationalWitt.map (NonUnitalStarRingHom.ofClass (unitizedBanachStarMap f)) (scalarKernelEquiv x).val =
      (scalarKernelEquiv (reducedRationalWittMap f x)).val := by
  change RationalWitt.map (NonUnitalStarRingHom.ofClass (unitizedBanachStarMap f))
    (RationalWitt.map (banachUnitizationEquiv (A := A)).symm.toNonUnitalStarRingHom x.val) =
    RationalWitt.map (banachUnitizationEquiv (A := B)).symm.toNonUnitalStarRingHom
      (RationalWitt.map (unitizationStarMap f) x.val)
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← LinearMap.comp_apply,← RationalWitt.map_comp,
    unitizedBanachStarMap_square]

variable [ContinuousStar A] [ContinuousStar B]

def onePointCoefficientMap {Y : Type*} [TopologicalSpace Y] (hf : Continuous f) :
    onePointVanishing Y A →⋆ₙₐ[ℂ] onePointVanishing Y B where
  toFun a := ⟨⟨fun y => f (a.val y), hf.comp a.val.continuous⟩, fun y hy => by
    change f (a.val y) = 0
    rw [a.property y hy, map_zero]⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => map_zero f)
  map_add' a b := Subtype.ext (ContinuousMap.ext fun x => map_add f (a.val x) (b.val x))
  map_mul' a b := Subtype.ext (ContinuousMap.ext fun x => map_mul f (a.val x) (b.val x))
  map_smul' c a := Subtype.ext (ContinuousMap.ext fun x => map_smul f c (a.val x))
  map_star' a := Subtype.ext (ContinuousMap.ext fun x => map_star f (a.val x))

theorem sphereCoefficientEmbedding_natural (hf : Continuous f) :
    (basedSphereMap (unitizedBanachStarMap f) (continuous_unitizedBanachStarMap f hf)).comp
      sphereCoefficientEmbedding = sphereCoefficientEmbedding.comp (onePointCoefficientMap f hf) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact unitizedBanachStarMap_inclusion f (a.val t)

private theorem sphereCoefficientEmbedding_witt_natural (hf : Continuous f)
    (w : ReducedRationalWitt (onePointVanishing (ℝ × ℝ) A)) :
    reducedRationalWittMap (sphereCoefficientEmbedding (A := B))
      (reducedRationalWittMap (onePointCoefficientMap f hf) w) =
    reducedRationalWittMap (basedSphereMap (unitizedBanachStarMap f) (continuous_unitizedBanachStarMap f hf))
      (reducedRationalWittMap (sphereCoefficientEmbedding (A := A)) w) := by
  let φ := basedSphereMap (unitizedBanachStarMap f) (continuous_unitizedBanachStarMap f hf)
  let i := sphereCoefficientEmbedding (A := A)
  let j := sphereCoefficientEmbedding (A := B)
  let f₀ := onePointCoefficientMap (Y := ℝ × ℝ) f hf
  have h := congrArg
    (fun g : onePointVanishing (ℝ × ℝ) A →⋆ₙₐ[ℂ] BasedSphere (Novikov.BanachUnitization B) =>
      (reducedRationalWittMap g).toFun w) (sphereCoefficientEmbedding_natural f hf)
  exact (reducedWittMap_comp_apply f₀ j w).symm.trans
    (h.symm.trans (reducedWittMap_comp_apply i φ w))

variable [CompleteSpace A] [CompleteSpace B]

theorem reducedBottSphereEquiv_natural (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (x : ReducedRationalWitt A) :
    reducedRationalWittMap (onePointCoefficientMap f hf) (reducedBottSphereEquiv hδ x) =
      reducedBottSphereEquiv hδ (reducedRationalWittMap f x) := by
  apply reducedSphereCoefficientEmbedding_injective
  let w := reducedBottSphereEquiv hδ x
  let φ := unitizedBanachStarMap f
  let hφ := continuous_unitizedBanachStarMap f hf
  let φ₀ := basedSphereMap φ hφ
  let i := sphereCoefficientEmbedding (A := A)
  let j := sphereCoefficientEmbedding (A := B)
  calc
    reducedRationalWittMap j (reducedRationalWittMap (onePointCoefficientMap f hf) w) =
        reducedRationalWittMap φ₀ (reducedRationalWittMap i w) :=
      sphereCoefficientEmbedding_witt_natural f hf w
    _ = reducedRationalWittMap φ₀
        (basedWittBott (R := Novikov.BanachUnitization A) hδ (scalarKernelEquiv x).val) :=
      congrArg (reducedRationalWittMap φ₀).toFun (reducedBottSphereEquiv_compute hδ x)
    _ = basedWittBott (R := Novikov.BanachUnitization B) hδ
        (RationalWitt.map (NonUnitalStarRingHom.ofClass φ) (scalarKernelEquiv x).val) :=
      basedWittBott_natural φ hφ hδ (scalarKernelEquiv x).val
    _ = basedWittBott (R := Novikov.BanachUnitization B) hδ
        (scalarKernelEquiv (reducedRationalWittMap f x)).val :=
      congrArg (basedWittBott (R := Novikov.BanachUnitization B) hδ).toFun
        (scalarKernelEquiv_natural_val f x)
    _ = reducedRationalWittMap j (reducedBottSphereEquiv hδ (reducedRationalWittMap f x)) :=
      (reducedBottSphereEquiv_compute hδ (reducedRationalWittMap f x)).symm

omit [CompleteSpace A] [CompleteSpace B] in
theorem onePointVanishingEquivC0_natural {Y : Type*} [TopologicalSpace Y] [T2Space Y] (hf : Continuous f) :
    (NonUnitalStarAlgHom.ofClass (onePointVanishingEquivC0 (Y := Y))).comp (onePointCoefficientMap f hf) =
      (Novikov.KK.postcomposeC0 f hf).comp (NonUnitalStarAlgHom.ofClass onePointVanishingEquivC0) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro y
  rfl

theorem reducedBottSuspensionEquiv_natural (hf : Continuous f) {δ : ℝ} (hδ : 0 < δ)
    (x : ReducedRationalWitt A) :
    reducedRationalWittMap (Novikov.KK.postcomposeC0 f hf) (reducedBottSuspensionEquiv hδ x) =
      reducedBottSuspensionEquiv hδ (reducedRationalWittMap f x) := by
  have hn := congrArg (fun k => reducedRationalWittMap k (reducedBottSphereEquiv hδ x))
    (onePointVanishingEquivC0_natural (Y := ℝ × ℝ) f hf)
  simpa only [reducedRationalWittMap_comp, AddMonoidHom.comp_apply, reducedBottSphereEquiv_natural f hf,
    reducedBottSuspensionEquiv, AddEquiv.trans_apply, reducedRationalWittEquiv_apply] using hn.symm

end Novikov.BottPeriodicity
