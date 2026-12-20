module

public import Novikov.AssemblyOrbitKK
public import Novikov.StableRationalHurewicz
public import Novikov.TransportImaginary
public import Novikov.StableHurewiczKernel
public import Novikov.StableHurewiczSurjectivity
public import Novikov.AssemblyScalarComparison

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Bost
open scoped TensorProduct

namespace Novikov.KK

open AdditiveAdjoint

variable {G A B S : Type} [Group G] [MulAction G S] [CStarAlgebra A] [CStarAlgebra B]
    (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B) [α.PreservesStar] [β.PreservesStar]

def transportStableRationalHurewiczAt (n k : ℤ) (h : -k=n) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) →ₗ[ℚ] (transportProjectiveChains (S:=S) α).homology n := by
  subst n
  exact canonicalStableRationalHurewicz (transportAdjointData α)
    (karoubiComplexUniqueHalf (C:=Mat_ (TransportCategory.Obj α S))) (transportProjectiveImaginary α) k

theorem transportStableRationalHurewiczAt_bijective (n k : ℤ) (h : -k=n) :
    Function.Bijective (transportStableRationalHurewiczAt (S:=S) α n k h) := by
  subst n
  exact ⟨stableHurewicz_injective _ _ _ _,stableHurewicz_surjective _ _ _ _⟩

abbrev transportStableRationalHurewicz (n : ℤ) :
    (ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) →ₗ[ℚ] (transportProjectiveChains (S:=S) α).homology n :=
  transportStableRationalHurewiczAt α n (-n) (neg_neg n)

variable (f : A →⋆ₐ[ℂ] B) (hf : ∀ g a, f (α g a) = β g (f a))

private theorem transportStableRationalHurewiczAt_coefficient (valid : StrictProjectiveAdTransport)
    (n k : ℤ) (h : -k=n) (x : ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :
    homologyMap (transportCoefficientSpectrumMap (S:=S) valid α β f hf) n
      (transportStableRationalHurewiczAt α n k h x) =
    transportStableRationalHurewiczAt β n k h (rationalTransportCoefficientLMap α β f hf n x) := by
  subst n
  exact canonicalStableRationalHurewicz_natural (transportCoefficientFunctor (S:=S) α β f hf)
    (transportAdjointData α) (transportAdjointData β) (transportCoefficientFunctor_adjoint α β f hf) _
    (projectiveStableMapOfValidity_spec _ _ _ (transportCoefficientFunctor_adjoint α β f hf)
      (valid _ _ _ (transportCoefficientFunctor_adjoint α β f hf)))
    (karoubiComplexUniqueHalf (C:=Mat_ (TransportCategory.Obj α S))) (transportProjectiveImaginary α)
    (karoubiComplexUniqueHalf (C:=Mat_ (TransportCategory.Obj β S))) (transportProjectiveImaginary β) k x

theorem transportStableRationalHurewicz_coefficient (valid : StrictProjectiveAdTransport)
    (n : ℤ) (x : ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :
    homologyMap (transportCoefficientSpectrumMap (S:=S) valid α β f hf) n
      (transportStableRationalHurewicz α n x) =
    transportStableRationalHurewicz β n (rationalTransportCoefficientLMap α β f hf n x) :=
  transportStableRationalHurewiczAt_coefficient α β f hf valid n (-n) (neg_neg n) x

private theorem transportStableRationalHurewiczAt_orbit {T : Type} [MulAction G T]
    (valid : StrictProjectiveAdTransport) (u : S →[G] T)
    (n k : ℤ) (h : -k=n) (x : ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :
    homologyMap (transportProjectiveChainMap valid α u) n (transportStableRationalHurewiczAt α n k h x) =
      transportStableRationalHurewiczAt α n k h (rationalTransportLMap α u n x) := by
  subst n
  exact canonicalStableRationalHurewicz_natural (TransportCategory.mapObjects (α:=α) u)
    (transportAdjointData α) (transportAdjointData α) (transportObjectsAdjoint α u) _
    (projectiveStableMapOfValidity_spec _ _ _ (transportObjectsAdjoint α u)
      (valid _ _ _ (transportObjectsAdjoint α u)))
    (karoubiComplexUniqueHalf (C:=Mat_ (TransportCategory.Obj α S))) (transportProjectiveImaginary α)
    (karoubiComplexUniqueHalf (C:=Mat_ (TransportCategory.Obj α T))) (transportProjectiveImaginary α) k x

theorem transportStableRationalHurewicz_orbit {T : Type} [MulAction G T]
    (valid : StrictProjectiveAdTransport) (u : S →[G] T) (n : ℤ)
    (x : ℚ ⊗[ℤ] TransportProjectiveL (S:=S) α n) :
    homologyMap (transportProjectiveChainMap valid α u) n (transportStableRationalHurewicz α n x) =
      transportStableRationalHurewicz α n (rationalTransportLMap α u n x) :=
  transportStableRationalHurewiczAt_orbit α valid u n (-n) (neg_neg n) x

def assemblyTransportIdentification_of_hurewicz (valid : StrictProjectiveAdTransport)
    (h : ∀ {R : Type} [CStarAlgebra R] (γ : IsometricAction ℂ G R) [γ.PreservesStar] (K : Orbit G)
      (j : ℤ), Function.Bijective (transportStableRationalHurewicz (S:=G ⧸ K.subgroup) γ j)) :
    AssemblyTransportHomologyIdentification (G:=G) valid where
  iso γ _ K j :=
    (LinearEquiv.ofBijective (transportStableRationalHurewicz (S:=G ⧸ K.subgroup) γ j) (h γ K j)).symm
  coefficient γ γ' _ _ u hu K j x := by
    let e := LinearEquiv.ofBijective (transportStableRationalHurewicz (S:=G ⧸ K.subgroup) γ j) (h γ K j)
    let e' := LinearEquiv.ofBijective (transportStableRationalHurewicz (S:=G ⧸ K.subgroup) γ' j) (h γ' K j)
    change e'.symm _ = _
    apply e'.injective
    refine (e'.apply_symm_apply _).trans ?_
    have ht := transportStableRationalHurewicz_coefficient (S:=G ⧸ K.subgroup) γ γ' u hu valid j (e.symm x)
    exact (congrArg (fun y => homologyMap (transportCoefficientSpectrumMap valid γ γ' u hu) j y)
      (e.apply_symm_apply x)).symm.trans ht
  orbit := @fun _ _ γ _ K L u j x => by
    let e := LinearEquiv.ofBijective (transportStableRationalHurewicz (S:=G ⧸ K.subgroup) γ j) (h γ K j)
    let e' := LinearEquiv.ofBijective (transportStableRationalHurewicz (S:=G ⧸ L.subgroup) γ j) (h γ L j)
    change e'.symm _ = _
    apply e'.injective
    refine (e'.apply_symm_apply _).trans ?_
    have ht := transportStableRationalHurewicz_orbit γ valid u j (e.symm x)
    exact (congrArg (fun y => homologyMap (transportProjectiveChainMap valid γ u) j y)
      (e.apply_symm_apply x)).symm.trans ht

theorem scalarOrbitProjection_of_transportHomology {valid : StrictProjectiveAdTransport}
    (e : AssemblyTransportHomologyIdentification (G:=G) valid) (K : Orbit G) :
    QuasiIso ((scalarOrbitSpectrumProjection G valid).app K) := by
  let β := AlgebraicTransport.trivialAction (G:=G)
  let α := cstarUnitizationAction β
  let s : G ⧸ K.subgroup := ((1:G) : G ⧸ K.subgroup)
  let H := MulAction.stabilizer G s
  let A (n : ℤ) := isotropyRationalLGroupEquiv α (isotropyUnitizationObj β s) n
  let B (n : ℤ) := isotropyRationalLGroupEquiv β (isotropyScalarObj s) n
  let a (n : ℤ) := (e.iso α K n).toAddEquiv.trans (A n).symm.toAddEquiv
  let b (n : ℤ) := (e.iso β K n).toAddEquiv.trans (B n).symm.toAddEquiv
  have h (f : Unitization ℂ ℂ →⋆ₐ[ℂ] ℂ) (hf : ∀ g x, f (α g x) = β g (f x))
      (n : ℤ) (x : ((transportOrbitProjectiveSpectrum valid α).obj K).homology n) :
      b n (homologyMap ((transportOrbitCoefficientSpectrumMap valid α β f hf).app K) n x) =
        ProjectiveLFunctor.rationalRingLMap
          (NonUnitalStarRingHom.ofClass (restrictCrossedUnitalCoefficientHom α β f hf H)) n (a n x) := by
    let g := restrictCrossedUnitalCoefficientHom α β f hf H
    change (B n).symm (e.iso β K n (homologyMap ((transportOrbitCoefficientSpectrumMap valid α β f hf).app K) n x)) =
      ProjectiveLFunctor.rationalRingLMap (NonUnitalStarRingHom.ofClass g) n (a n x)
    apply (B n).injective
    rw [LinearEquiv.apply_symm_apply, e.coefficient]
    have h₁ := transportCoefficient_isotropyRational_natural α β f hf s n (a n x)
    change rationalTransportCoefficientLMap (S:=G ⧸ K.subgroup) α β f hf n
        (A n ((A n).symm (e.iso α K n x))) =
      B n (rationalProjectiveRingLMap g.toRingHom (map_star g) n (a n x)) at h₁
    rw [LinearEquiv.apply_symm_apply] at h₁
    exact h₁.trans (congrArg (B n) (DFunLike.congr_fun
      (ProjectiveLFunctor.rationalRingLMap_of_unital g.toRingHom (map_star g) n).symm (a n x)))
  apply scalarOrbitSpectrumProjection_quasiIso_of_comparison G valid K H a b
  · exact h transportUnitizationAugmentation (transportUnitizationAugmentation_equivariant β)
  · exact h scalarUnitizationProjection (scalarUnitizationProjection_equivariant G)

end Novikov.KK
