module

public import Novikov.AlgebraicOrbitIsotropy
public import Novikov.BanachEven
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

@[expose] public section

noncomputable section

open CategoryTheory Opposite AlgebraicTopology HomologicalComplex
open scoped Classical Simplicial TensorProduct DirectSum

namespace Novikov

universe u

section WittEven

variable (R : Type u) [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

def integerWittEvenEquiv (k : ℤ) : Witt R ≃+ RingProjectiveL R (2*k) :=
  (wittSymmetricLEquiv R).trans
    (((linearPeriodicityIterate (RingProjectiveL R)
      (fun n => (complexRingLPeriodicity R n).toIntLinearEquiv) 0 k).trans
      (linearPeriodicityTransport (RingProjectiveL R) (zero_add _))).toAddEquiv)

variable {R} {S : Type u} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]

theorem integerWittEvenEquiv_natural (f : R →⋆ₐ[ℂ] S) (k : ℤ) (x : Witt R) :
    projectiveRingLMap f.toRingHom (map_star f) (2*k) (integerWittEvenEquiv R k x) =
      integerWittEvenEquiv S k (Witt.map (NonUnitalStarRingHom.ofClass f) x) := by
  let m (n : ℤ) := (projectiveRingLMap f.toRingHom (map_star f) n).toIntLinearMap
  have hn (n : ℤ) (z : RingProjectiveL R n) :
      m (n+2) (complexRingLPeriodicity R n z) = complexRingLPeriodicity S n (m n z) :=
    DFunLike.congr_fun (complexRingLPeriodicity_natural f n) z
  unfold integerWittEvenEquiv
  change m (2*k) (linearPeriodicityTransport (RingProjectiveL R) (zero_add _)
    (linearPeriodicityIterate (RingProjectiveL R) (fun n => (complexRingLPeriodicity R n).toIntLinearEquiv) 0 k
      (wittSymmetricLEquiv R x))) =
    linearPeriodicityTransport (RingProjectiveL S) (zero_add _)
      (linearPeriodicityIterate (RingProjectiveL S) (fun n => (complexRingLPeriodicity S n).toIntLinearEquiv) 0 k
        (wittSymmetricLEquiv S (Witt.map (NonUnitalStarRingHom.ofClass f) x)))
  rw [Banach.linearPeriodicityTransport_natural m,
    Banach.linearPeriodicityIterate_natural m (fun n => (complexRingLPeriodicity R n).toIntLinearEquiv)
      (fun n => (complexRingLPeriodicity S n).toIntLinearEquiv) hn]
  exact congrArg (fun z => linearPeriodicityTransport (RingProjectiveL S) (zero_add _)
    (linearPeriodicityIterate (RingProjectiveL S) (fun n => (complexRingLPeriodicity S n).toIntLinearEquiv) 0 k z))
    (DFunLike.congr_fun (wittToSymmetricL_natural f.toRingHom (map_star f)) x)

end WittEven

instance groupRingComplexStarModule (G : Type u) [Group G] :
    StarModule ℂ (MonoidAlgebra ℂ G) where
  star_smul r a := by
    ext g
    change star (r * a.coeff g⁻¹) = star r * star (a.coeff g⁻¹)
    rw [star_mul,mul_comm]

section OrbitCharacter

variable {G : Type u} [Group G] (H : Subgroup G)

def algebraicOrbitWittEvenEquiv (k : ℤ) :
    Witt (MonoidAlgebra ℂ H) ≃+ AlgebraicTransportProjectiveL G (G ⧸ H) (2*k) :=
  (integerWittEvenEquiv (MonoidAlgebra ℂ H) k).trans (algebraicOrbitIsotropyLGroupEquiv H (2*k))

variable {H} {K : Subgroup G} (f : (G ⧸ H) →[G] (G ⧸ K))

def algebraicOrbitMapGroupRingStarAlgHom : MonoidAlgebra ℂ H →⋆ₐ[ℂ] MonoidAlgebra ℂ K where
  __ := MonoidAlgebra.mapDomainAlgHom ℂ ℂ (algebraicOrbitMapSubgroupHom f)
  map_star' := algebraicOrbitMapGroupRingHom_star f

theorem algebraicOrbitWittEvenEquiv_natural (k : ℤ) (x : Witt (MonoidAlgebra ℂ H)) :
    algebraicTransportLMap G (G ⧸ H) f (2*k) (algebraicOrbitWittEvenEquiv H k x) =
      algebraicOrbitWittEvenEquiv K k (Witt.map (groupRingStarHom (algebraicOrbitMapSubgroupHom f)) x) := by
  have h := DFunLike.congr_fun (algebraicOrbitIsotropyLMap_natural f (2*k))
    (integerWittEvenEquiv (MonoidAlgebra ℂ H) k x)
  exact h.trans (congrArg (algebraicOrbitIsotropyLMap K (2*k))
    (integerWittEvenEquiv_natural (algebraicOrbitMapGroupRingStarAlgHom f) k x))

variable (H)

def complexAlgebraicOrbitCharacter [Fintype H] (k : ℤ) :
    ℂ ⊗[ℤ] AlgebraicTransportProjectiveL G (G ⧸ H) (2*k) ≃ₗ[ℂ] (ConjClasses H →₀ ℂ) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
      (algebraicOrbitWittEvenEquiv H k).symm.toIntLinearEquiv).trans
    (finiteComplexGroupRingWittCharacterIso H)

variable {H}

theorem complexAlgebraicOrbitCharacter_natural [Fintype H] [Fintype K] (k : ℤ) :
    (complexAlgebraicOrbitCharacter K k).toLinearMap.comp
      (TensorProduct.AlgebraTensorModule.map (LinearMap.id (R:=ℂ))
        (algebraicTransportLMap G (G ⧸ H) f (2*k)).toIntLinearMap) =
    (Finsupp.lmapDomain ℂ ℂ (ConjClasses.map (algebraicOrbitMapSubgroupHom f))).comp
      (complexAlgebraicOrbitCharacter H k).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  obtain ⟨y,rfl⟩ := (algebraicOrbitWittEvenEquiv H k).surjective x
  simp only [LinearMap.comp_apply,TensorProduct.AlgebraTensorModule.map_tmul,LinearMap.id_apply]
  change complexAlgebraicOrbitCharacter K k
    (z ⊗ₜ[ℤ] algebraicTransportLMap G (G ⧸ H) f (2*k) (algebraicOrbitWittEvenEquiv H k y)) = _
  rw [algebraicOrbitWittEvenEquiv_natural]
  change finiteComplexGroupRingWittCharacterIso K
    (z ⊗ₜ[ℤ] (algebraicOrbitWittEvenEquiv K k).symm (algebraicOrbitWittEvenEquiv K k
      (Witt.map (groupRingStarHom (algebraicOrbitMapSubgroupHom f)) y))) =
    Finsupp.lmapDomain ℂ ℂ (ConjClasses.map (algebraicOrbitMapSubgroupHom f))
      (finiteComplexGroupRingWittCharacterIso H
        (z ⊗ₜ[ℤ] (algebraicOrbitWittEvenEquiv H k).symm (algebraicOrbitWittEvenEquiv H k y)))
  simp only [AddEquiv.symm_apply_apply]
  exact DFunLike.congr_fun
    (finiteComplexGroupRingWittCharacterIso_naturality (algebraicOrbitMapSubgroupHom f))
    (z ⊗ₜ[ℤ] y)

theorem rationalAlgebraicOrbit_odd_subsingleton (H : Subgroup G) [Finite H] (n : ℤ) (hn : Odd n) :
    Subsingleton (ℚ ⊗[ℤ] AlgebraicTransportProjectiveL G (G ⧸ H) n) := by
  let _ : Subsingleton (ℚ ⊗[ℤ] RingProjectiveL (MonoidAlgebra ℂ H) n) :=
    finiteGroupRationalProjectiveL_odd_subsingleton H n hn
  let e := TensorProduct.congr (LinearEquiv.refl ℤ ℚ)
    (algebraicOrbitIsotropyLGroupEquiv H n).toIntLinearEquiv
  exact ⟨fun x y => e.symm.injective (Subsingleton.elim _ _)⟩

end OrbitCharacter

end Novikov
