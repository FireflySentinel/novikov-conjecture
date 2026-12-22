module

public import Novikov.WallSurgery.Tori.CobordismObstruction
public import Novikov.WallSurgery.Odd.Statements
public import Novikov.RealLocalHomology
public import Novikov.WallSurgery.Tori.Signature.NullFillingNumber
public import Novikov.WallSurgery.Tori.Signature.NullFillingSignature

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant)

variable {k n : ℕ} {y : StructureRep k n} {c : Cobordism y y} {m : c.Marking}

theorem Cobordism.exists_homotopyEquiv_of_hasObstruction_zero (h : 5 ≤ k + n)
    (hc : c.HasObstruction 0) (hm : k + 1 + n = k + n + 1) :
    ∃ Q : NormalMap.{0} c.data.1.bundle (k + n + 1), NormalBordant (hm ▸ c.normalMap) Q ∧
      ∃ h : ContinuousMap.HomotopyEquiv Q.manifold (Target (k + 1) n), ⇑h.toFun = Q.map := by
  obtain ⟨j, h₁, h₂, a, ⟨P, hP, Q, hPQ, hQ⟩, h₀⟩ := hc
  have ha : a = 0 := (oddWall (FreeAbelian n) h₂).injective (h₀.symm.trans (map_zero _).symm)
  have hX := isPoincarePair_targetChain (j := k + 1) (n := n) (N := 2 * j) (by omega) (by omega)
  obtain ⟨R, hQR, e, hR⟩ := (Odd.hasInvariant_eq_zero_iff (k := j) (by omega) hX Q hQ).1 ha
  have hb := _root_.Novikov.WallSurgery.Normal.NormalBordant.trans hPQ hQR
  rw [hP] at hb
  have key : ∀ (d : ℕ), d = k + n → ∀ (h₁ : k + 1 + n = d + 1)
      (N : NormalMap.{0} c.data.1.bundle (d + 1)), NormalBordant (h₁ ▸ c.normalMap) N →
      (∃ h : ContinuousMap.HomotopyEquiv N.manifold (Target (k + 1) n), ⇑h.toFun = N.map) →
      ∃ Q : NormalMap.{0} c.data.1.bundle (k + n + 1), NormalBordant (hm ▸ c.normalMap) Q ∧
        ∃ h : ContinuousMap.HomotopyEquiv Q.manifold (Target (k + 1) n), ⇑h.toFun = Q.map := by
    rintro d rfl h₁ N hb hN
    exact ⟨N, hb, hN⟩
  exact key (2 * j) (by omega) h₁ _ hb ⟨e, hR⟩

theorem Cobordism.Closure.cupNumber_eq_zero_of_hasObstruction (h : 5 ≤ k + n)
    (C : Cobordism.Closure m) (hc : c.HasObstruction 0) (p j : ℕ) (hp : p + 4 * j = k + n + 1)
    (hj : 0 < j) (x : rationalCohomology (TopCat.of (Torus n)) p)
    (L : rationalCohomology C.manifold.space (4 * j))
    (hL : IsSmoothHirzebruchLClass C.manifold j L) :
    rationalCupProduct C.manifold.space p (4 * j) (k + n + 1) hp
      (rationalCohomologyMap (TopCat.ofHom C.torus) p x) L C.manifold.rationalFundamentalClass =
      0 := by
  obtain ⟨w, hw, hfund, hpres⟩ := C.exists_foldData
  rcases isEmpty_or_nonempty C.manifold.space with hE | hE
  · have h1 : C.manifold.fundamentalClass = 0 :=
      (integralAbsoluteHomologyEquiv C.manifold.space (k + n + 1)).injective
        (Subsingleton.elim _ _)
    have e : C.manifold.rationalFundamentalClass = 0 := by
      change integralToRationalHomology C.manifold.space (k + n + 1)
        C.manifold.fundamentalClass = 0
      rw [h1, map_zero]
    rw [e, map_zero]
  have hm : k + 1 + n = k + n + 1 := Nat.add_right_comm k 1 n
  obtain ⟨Q, hb, heq⟩ := Cobordism.exists_homotopyEquiv_of_hasObstruction_zero h hc hm
  obtain ⟨M, hS, hfill⟩ := C.exists_fillings w hw hfund h _ Q hb heq (hpres _ hm)
  obtain ⟨g, r, hgr⟩ := exists_torus_classifyingSpace n
  have : Countable (FreeAbelian n) := inferInstanceAs (Countable (Fin n → ℤ))
  have hσ := torusSignature_one_eq_neg_one (k := k) g ⟨C.manifold, TopCat.ofHom C.torus⟩
    ⟨M, TopCat.ofHom (ContinuousMap.snd.comp hS.toFun)⟩ hfill rfl ⟨hS, rfl⟩
  obtain rfl : p = k + n + 1 - 4 * j := by omega
  exact cupProduct_eq_zero_of_torusSignature g r hgr C.manifold C.smooth
    (TopCat.ofHom C.torus) hσ j hj (by omega) x L hL hp

end Novikov.WallSurgery.Tori
