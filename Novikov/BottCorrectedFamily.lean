module

public import Novikov.BottHomotopy
public import Novikov.BottRate

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix Bost WithLp

namespace Novikov.Cut

open HermitianFormData

variable {G A ι : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [α.PreservesStar] [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "Mtx" => Matrix ι ι B

theorem correctedSphereTower_continuous (q : RingSeminorm Mtx) (hq : Continuous ⇑q)
    (hentry : ∀ a i j, ‖a i j‖ ≤ q a) (J v : Mtx) (hJJ : J*J=1)
    (z : ι→ EFin G) {m : ℕ} (hm : 0 < m)
    (hsmall : ∀ p : I×(Fin m→Sphere),
      4*(copySeminorm q m) (sphereTower J v z m p.1 m p.2 -
        sphereTower J v z m p.1 m p.2*sphereTower J v z m p.1 m p.2) < 1) :
    Continuous fun p : I×(Fin m→Sphere) => correctedSphereTower J v z m p.1 p.2 := by
  exact continuous_idemFix_seminorm (copySeminorm q m) (Nat.cast_nonneg _)
    (copySeminorm_op_le q hentry m) (copySeminorm_continuous q hq m)
    (continuous_sphereTower J v hJJ z hm m) hsmall

theorem correctedSphereTower_idem_seminorm (q : RingSeminorm Mtx)
    (hentry : ∀ a i j, ‖a i j‖ ≤ q a) (J v : Mtx) (z : ι→ EFin G) (m : ℕ)
    (s : I) (x : Fin m→Sphere)
    (hsmall : 4*(copySeminorm q m) (sphereTower J v z m s m x -
      sphereTower J v z m s m x*sphereTower J v z m s m x) < 1) :
    correctedSphereTower J v z m s x * correctedSphereTower J v z m s x =
      correctedSphereTower J v z m s x :=
  idemFix_mul_self_seminorm (copySeminorm q m) (copySeminorm_op_le q hentry m) hsmall

theorem correctedSphereTower_orthogonal (J v : Mtx) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hvJ : vᴴ*J=J*v) (z : ι→ EFin G)
    (hJpos : ∀ i k, z i ≠ z k → J i k=0) (m : ℕ) (s : I) (x : Fin m→Sphere) :
    (correctedSphereTower J v z m s x)ᴴ * blockPairing J m =
      blockPairing J m * correctedSphereTower J v z m s x := by
  let P := Matrix (IndexCopies ι m) (IndexCopies ι m) B
  let _ : @ContinuousStar P (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar P (instTopologicalSpaceMatrix) inferInstance)
  exact star_idemFix_intertwine (sphereTower_orthogonal hJ hJJ hvJ z hJpos m s m x)

def correctedSphereFamilyForm (q : RingSeminorm Mtx) (hq : Continuous ⇑q)
    (hentry : ∀ a i j, ‖a i j‖ ≤ q a) (J v : Mtx) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hvJ : vᴴ*J=J*v) (z : ι→ EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m)
    (hsmall : ∀ p : I×(Fin m→Sphere),
      4*(copySeminorm q m) (sphereTower J v z m p.1 m p.2 -
        sphereTower J v z m p.1 m p.2*sphereTower J v z m p.1 m p.2) < 1) (s : I) :
    HermitianFormData C(Fin m→Sphere,B) (IndexCopies ι m) :=
  familyProjectionForm (fun p : I×(Fin m→Sphere) => correctedSphereTower J v z m p.1 p.2)
    (correctedSphereTower_continuous q hq hentry J v hJJ z hm hsmall)
    (blockPairing J m) (blockPairing_star hJ m) (blockPairing_sq hJJ m)
    (fun p => correctedSphereTower_idem_seminorm q hentry J v z m p.1 p.2 (hsmall p))
    (fun p => correctedSphereTower_orthogonal J v hJ hJJ hvJ z hJpos m p.1 p.2) s

theorem correctedSphereFamilyClass_constant (q : RingSeminorm Mtx) (hq : Continuous ⇑q)
    (hentry : ∀ a i j, ‖a i j‖ ≤ q a) (J v : Mtx) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hvJ : vᴴ*J=J*v) (z : ι→ EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m)
    (hsmall : ∀ p : I×(Fin m→Sphere),
      4*(copySeminorm q m) (sphereTower J v z m p.1 m p.2 -
        sphereTower J v z m p.1 m p.2*sphereTower J v z m p.1 m p.2) < 1) :
    Witt.ofData (correctedSphereFamilyForm q hq hentry J v hJ hJJ hvJ z hJpos hm hsmall 1) =
    Witt.ofData (correctedSphereFamilyForm q hq hentry J v hJ hJJ hvJ z hJpos hm hsmall 0) :=
  familyProjectionClass_constant _ _ _ _ _ _ _ _ _

end Novikov.Cut
