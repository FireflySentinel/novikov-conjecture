module

public import Novikov.WallSurgery.Tori.Signature.SphereTorus
public import Novikov.WallSurgery.Tori.Signature.TorusBordism
public import Novikov.TopologicalNovikov.Smooth

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open scoped Manifold ContDiff TensorProduct

namespace Novikov.WallSurgery.Tori

open PontryaginDef

def torusSignature {d n : ℕ} {G : Type} [Group G]
    (g : TopCat.of (Torus n) ⟶ classifyingSpace G)
    (z : Σ M : ClosedOrientedManifold.{0} d, M.space ⟶ TopCat.of (Torus n)) (u : ℤˣ) :
    RingProjectiveL (MonoidAlgebra ℂ G) d :=
  complexSymmetricSignature (unitOrientation z.1 u u.isUnit) (z.2 ≫ g)

theorem torusSignature_add_eq_zero {d n : ℕ} {G : Type} [Group G]
    (g : TopCat.of (Torus n) ⟶ classifyingSpace G)
    (N : Fin 2 → ClosedOrientedManifold.{0} d) (f : ∀ i, (N i).space ⟶ TopCat.of (Torus n))
    (u : ℤˣ) (W : TopologicalFilling (Y := TopCat.of (Torus n)) N ![-(u : ℤ), (u : ℤ)] f) :
    torusSignature g ⟨N 0, f 0⟩ (-u) + torusSignature g ⟨N 1, f 1⟩ u = 0 := by
  have hε : ∀ i, IsUnit ((![-(u : ℤ), (u : ℤ)] : Fin 2 → ℤ) i) :=
    Fin.forall_fin_two.2 ⟨u.isUnit.neg, u.isUnit⟩
  let W' : TopologicalFilling (Y := classifyingSpace G) N ![-(u : ℤ), (u : ℤ)]
      (fun i => f i ≫ g) :=
    { W with
      map := W.map ≫ g
      map_boundary := fun i y => congrArg g (W.map_boundary i y) }
  have hsig := W'.sum_complexSymmetricSignature_eq_zero hε
  rw [Fin.sum_univ_two] at hsig
  exact hsig

theorem torusSignature_one_eq_neg_one {d k n : ℕ} {G : Type} [Group G]
    (g : TopCat.of (Torus n) ⟶ classifyingSpace G)
    (z z' : Σ M : ClosedOrientedManifold.{0} d, M.space ⟶ TopCat.of (Torus n))
    (h : ∀ u : ℤˣ, ∃ (N : Fin 2 → ClosedOrientedManifold.{0} d)
      (f : ∀ i, (N i).space ⟶ TopCat.of (Torus n)),
      Nonempty (TopologicalFilling (Y := TopCat.of (Torus n)) N ![-(u : ℤ), (u : ℤ)] f) ∧
      (⟨N 0, f 0⟩ : Σ M : ClosedOrientedManifold.{0} d, M.space ⟶ TopCat.of (Torus n)) = z ∧
      (⟨N 1, f 1⟩ : Σ M : ClosedOrientedManifold.{0} d, M.space ⟶ TopCat.of (Torus n)) = z')
    (hd : d = k + n + 1)
    (hS : ∃ ψ : ContinuousMap.HomotopyEquiv z'.1.space (SphereModel k × Torus n),
      z'.2 = TopCat.ofHom (ContinuousMap.snd.comp ψ.toFun)) :
    torusSignature g z 1 = torusSignature g z (-1) := by
  have hsum (u : ℤˣ) : torusSignature g z (-u) + torusSignature g z' u = 0 := by
    obtain ⟨N, f, ⟨W⟩, h0, h1⟩ := h u
    rw [← h0, ← h1]
    exact torusSignature_add_eq_zero g N f u W
  have hz' : torusSignature g z' 1 = torusSignature g z' (-1) := by
    obtain ⟨M, b⟩ := z'
    obtain ⟨ψ, hψ⟩ := hS
    change b = _ at hψ
    subst hd
    rw [hψ]
    exact complexSymmetricSignature_unitOrientation_neg_of_sphereTorus M ψ g 1 isUnit_one
  have h₁ := hsum 1
  have h₂ := hsum (-1)
  rw [neg_neg] at h₂
  rw [hz'] at h₁
  exact add_right_cancel (h₂.trans h₁.symm)

theorem cupProduct_eq_zero_of_torusSignature {d n : ℕ} {G : Type} [Group G] [Countable G]
    (g : TopCat.of (Torus n) ⟶ classifyingSpace G) (r : classifyingSpace G ⟶ TopCat.of (Torus n))
    (hgr : g ≫ r = 𝟙 _) (M : ClosedOrientedManifold.{0} d) (hM : IsSmoothAtlas M)
    (a : M.space ⟶ TopCat.of (Torus n))
    (hσ : torusSignature g ⟨M, a⟩ 1 = torusSignature g ⟨M, a⟩ (-1))
    (j : ℕ) (hj : 0 < j) (hjd : 4 * j ≤ d)
    (x : rationalCohomology (TopCat.of (Torus n)) (d - 4 * j))
    (L : rationalCohomology M.space (4 * j)) (hL : IsSmoothHirzebruchLClass M j L)
    (h : d - 4 * j + 4 * j = d) :
    rationalCupProduct M.space (d - 4 * j) (4 * j) d h
      (rationalCohomologyMap a (d - 4 * j) x) L M.rationalFundamentalClass = 0 := by
  have hsig : (1 : ℤ) • complexSymmetricSignatureStableClass
        (unitOrientation M 1 isUnit_one) (a ≫ g) =
      (1 : ℤ) • complexSymmetricSignatureStableClass
        (unitOrientation M (-1) isUnit_one.neg) (a ≫ g) := by
    rw [complexSymmetricSignatureStableClass_eq_hurewicz,
      complexSymmetricSignatureStableClass_eq_hurewicz]
    exact congrArg (fun s => (1 : ℤ) • stableRingRationalHurewicz _ _ _ ((1 : ℚ) ⊗ₜ[ℤ] s)) hσ
  have e : rationalCohomologyMap (a ≫ g) (d - 4 * j) (rationalCohomologyMap r (d - 4 * j) x) =
      rationalCohomologyMap a (d - 4 * j) x := by
    rw [rationalCohomologyMap_map, Category.assoc, hgr, Category.comp_id]
  have key := cupCharacteristicNumber_eq_of_stableClass_smul_eq G
    (unitOrientation M 1 isUnit_one) (unitOrientation M (-1) isUnit_one.neg)
    hM hM (a ≫ g) (a ≫ g) 1 1 hsig j hjd hj (rationalCohomologyMap r (d - 4 * j) x) L L
    (isSmoothHirzebruchLClass_unitOrientation M 1 isUnit_one j L hL)
    (isSmoothHirzebruchLClass_unitOrientation M (-1) isUnit_one.neg j L hL)
  unfold cupCharacteristicNumber at key
  change (1 : ℚ) * rationalCupProduct M.space (d - 4 * j) (4 * j) d h
      (rationalCohomologyMap (a ≫ g) (d - 4 * j) (rationalCohomologyMap r (d - 4 * j) x)) L
      (unitOrientation M 1 isUnit_one).rationalFundamentalClass =
    (1 : ℚ) * rationalCupProduct M.space (d - 4 * j) (4 * j) d h
      (rationalCohomologyMap (a ≫ g) (d - 4 * j) (rationalCohomologyMap r (d - 4 * j) x)) L
      (unitOrientation M (-1) isUnit_one.neg).rationalFundamentalClass at key
  rw [e, unitOrientation_rationalFundamentalClass, unitOrientation_rationalFundamentalClass,
    one_smul, neg_smul, one_smul, map_neg, one_mul, one_mul] at key
  linarith

end Novikov.WallSurgery.Tori
