module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery
public import Novikov.HomotopySphere.OddSurgery.Connectivity
public import Novikov.HomotopySphere.OddSurgery.Parity.Boundary
public import Novikov.HomotopySphere.OddSurgery.Parity.Trace
public import Novikov.HomotopySphere.OddSurgery.Parity.Count
public import Novikov.HomotopySphere.OddSurgery.Linking.Assembly
public import Novikov.HomotopySphere.EvenSurgery.Pair
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

open Set Function Metric Topology AddSubgroup
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization SurgeryTube Surgery
  HandleSphere)

variable {k : ℕ}

theorem exists_filling_isConnectedBelow (hk : 2 ≤ k) (M : OrientedHomotopySphere.{u} (2 * k))
    (V : Filling k M.toCompactManifold) :
    ∃ W : Filling k M.toCompactManifold, IsConnectedBelow k W.total := by
  have : Nonempty M.toCompactManifold := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  obtain ⟨W, c, -, hpar, hconn, -⟩ := EvenSurgery.Closing.exists_connected_bordant (n := 2 * k)
    (k := k) (by omega) (by omega) (by omega) V.boundary V.isParallelizable
  exact ⟨⟨W, c.boundary₁, hpar⟩, hconn⟩

theorem not_finite_homology_of_even (hk : 2 ≤ k) (heven : Even k)
    (M : OrientedHomotopySphere.{u} (2 * k)) (V : Filling k M.toCompactManifold)
    (h : IsConnectedBelow k V.total) [Finite V.homology]
    {T : SurgeryTube V.total (k + 1) k} {W : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (s : Surgery T W) : ¬Finite (integralHomology (TopCat.of W) k) := by
  intro hfin
  have hW := isConnectedBelow_of_surgery hk h s
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have : Nonempty M.toCompactManifold := by
    obtain ⟨e⟩ := M.homotopyEquivSphere
    exact ⟨e.invFun ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : PathConnectedSpace V.total := h.1
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  have torsion (A : Type u) [AddCommGroup A] [Finite A] (a : A) : ∃ N : ℕ, N ≠ 0 ∧ N • a = 0 :=
    ⟨addOrderOf a, (addOrderOf_pos a).ne', addOrderOf_nsmul_eq_zero a⟩
  have rational {X : TopCat.{u}} [Finite (integralHomology X (m + 2))] :
      Subsingleton (Homology ℚ X (m + 2)) := by
    refine Parity.subsingleton_rational fun a => ?_
    obtain ⟨N, hN, ha⟩ := torsion _ ((homologyEquiv X (m + 2)).symm a)
    refine ⟨N, hN, ?_⟩
    have := congrArg (homologyEquiv X (m + 2)) ha
    rwa [map_nsmul, LinearEquiv.apply_symm_apply, map_zero] at this
  have : Finite (integralHomology (TopCat.of V.total) (m + 2)) :=
    inferInstanceAs (Finite V.homology)
  have hVk : Subsingleton (Homology ℚ V.total (m + 2)) := rational (X := TopCat.of V.total)
  have hWk : Subsingleton (Homology ℚ W (m + 2)) := rational (X := TopCat.of W)
  have hB : Subsingleton (Homology ℚ M.toCompactManifold (m + 1)) := by
    have := EvenSurgery.subsingleton_homology_of_homotopySphere (j := m + 1) M (by omega)
      (by omega)
    refine Parity.subsingleton_rational fun a => ⟨1, one_ne_zero, ?_⟩
    exact Subsingleton.elim (α := Homology ℤ M.space (m + 1)) _ _
  have hVk' : Subsingleton (Homology ℚ V.total (m + 2 + 1)) := by
    let β := V.boundary
    have hβ := β.isSmoothEmbedding.isEmbedding
    have : Subsingleton (Homology ℚ (range β.toFun) (m + 1)) :=
      (Parity.homologyEquivOfHomotopy hβ.toHomeomorph.toHomotopyEquiv
        (m + 1)).symm.injective.subsingleton
    have := Parity.subsingleton_relative (range β.toFun) (m + 1)
    obtain ⟨z, hz⟩ := EvenSurgery.exists_relativeFundamentalChain (n := 2 * m + 3) β
    exact Parity.subsingleton_homology_of_duality (j := m + 1)
      (LefschetzDuality.isCollaredManifold_range_boundaryParametrization β) hz (by omega)
  obtain ⟨c, -, ⟨τ⟩⟩ := WallSurgery.Normal.exists_surgeryTrace V.boundary s
  have := Parity.simplyConnectedSpace_trace τ
  obtain ⟨x, hx0, hspan⟩ := Parity.exists_generator_homology_trace τ
  have : Subsingleton (Homology ℚ (Parity.cobordismBoundary c) (m + 2)) :=
    Parity.subsingleton_homology_cobordismBoundary c (m + 1)
  have hcol := Parity.isCollaredManifold_boundary_cobordism (m := 2 * (m + 2)) c.total
  obtain ⟨z, hz⟩ := Parity.exists_isFundamentalChain_of_simplyConnected hcol
  refine Parity.false_of_skew_pairing (j := m + 2) hcol hz (by omega) ?_ x hx0 hspan fun y => ?_
  · exact Even.add_one heven
  · have : Subsingleton ((supportedComplex ℚ (Parity.cobordismBoundary c)).complex.Homology
        (m + 2)) :=
      (Relative.subspaceEquiv ℚ (Parity.cobordismBoundary c) (m + 2)).symm.injective.subsingleton
    exact ((supportedComplex ℚ (Parity.cobordismBoundary c)).shortExact.exact_right (m + 2) y).1
      (Subsingleton.elim _ _)

theorem exists_linkingForm (hk : 2 ≤ k) (hodd : Odd k) (M : OrientedHomotopySphere.{u} (2 * k))
    (V : Filling k M.toCompactManifold) (h : IsConnectedBelow k V.total) [Finite V.homology] :
    ∃ L : V.homology →+ V.homology →+ AddCircle (1 : ℚ),
      (∀ x y, L x y = L y x) ∧ (∀ x, (∀ y, L x y = 0) → x = 0) ∧
      ∀ x : V.homology, x ≠ 0 → ∃ l' : ℤ,
        L x x = ((l' / addOrderOf x : ℚ) : AddCircle (1 : ℚ)) ∧
        ∀ j : ℤ, Even j →
          ∃ (T : SurgeryTube V.total (k + 1) k)
            (W : CompactManifold.{u} (manifoldModel (2 * k + 1))) (s : Surgery T W),
            IsParallelizable W ∧ coreClasses T = zmultiples x ∧
            (∃ y, beltClasses s = zmultiples y ∧
              addOrderOf y = (l' - addOrderOf x * j).natAbs) ∧
            Nat.card (integralHomology (TopCat.of W) k ⧸
                doubles (integralHomology (TopCat.of W) k)) ≠
              Nat.card (V.homology ⧸ doubles V.homology) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hm : 1 ≤ m := by
    obtain ⟨t, ht⟩ := hodd
    omega
  obtain ⟨L, hsymm, hnd, hL⟩ := exists_linkingForm_surgery hodd M V h
  refine ⟨L, hsymm, hnd, fun x _ => ?_⟩
  obtain ⟨l', hl', hj⟩ := hL x
  refine ⟨l', hl', fun j hjeven => ?_⟩
  obtain ⟨T, W, s, hpar, hcore, hbelt, B, c, τ, η, n, ha, hr, ⟨Gs⟩⟩ := hj j hjeven
  exact ⟨T, W, s, hpar, hcore, hbelt, Parity.card_doubles_surgery_ne hm M V h s
    (isConnectedBelow_of_surgery hk h s) c τ η n ha hr Gs⟩

end Novikov.HomotopySphere.OddSurgery
