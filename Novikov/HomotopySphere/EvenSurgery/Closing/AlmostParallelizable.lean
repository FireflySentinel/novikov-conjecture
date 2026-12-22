module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BottRotation
public import Novikov.HomotopySphere.EvenSurgery.Closing.Level
public import Novikov.HomotopySphere.EvenSurgery.Closing.Transport
public import Novikov.HomotopySphere.EvenSurgery.Closing.Index
public import Novikov.HomotopySphere.EvenSurgery.Closing.Lift

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (closedModel CompactManifold HandleSphere)
open Closing

theorem exists_almostParallelizable_signature_ne_zero (j : ℕ) :
    ∃ (N : ClosedOrientedManifold.{0} (4 * (j + 1)))
      (M : CompactManifold.{0} (closedModel (4 * j + 3 + 1))) (_ : M ≃ₜ N.space)
      (d : Closing.Disc M),
      ConnectedSpace M ∧ IsParallelizable d.exterior ∧
        OddSurgery.IsConnectedBelow (2 * (j + 1)) d.exterior ∧ ordinarySignature N ≠ 0 := by
  have hs : 0 < 4 * j + 3 := by omega
  have : NeZero (4 * j + 3) := ⟨by omega⟩
  obtain ⟨b, bsmooth, b1, bnull, hb⟩ := exists_bott_rotation j (4 * j + 3) (4 * j + 6) hs (by omega) (by omega) (by omega)
  obtain ⟨S, ⟨e⟩⟩ := exists_standardSphere_data.{0} (n := 4 * j + 3) (by omega)
  obtain ⟨V, β, hV, hVc, F, ν, φh, hν, hM, φs, φ0, φi, φν⟩ :=
    exists_framed_level (4 * j + 3) (4 * j + 6) hs (by omega) S e b bsmooth bnull
  obtain ⟨κ, hκ, hκ0⟩ : ∃ κ : S.space × EuclideanHalfSpace 1 → V,
      SmoothCobordism.IsSmoothOpenEmbedding ((closedModel (4 * j + 3)).prod (𝓡∂ 1))
        (manifoldModel (4 * j + 3 + 1)) κ ∧ ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x :=
    exists_collar β.isSmoothEmbedding β.range_eq.le
  have hcollar : MatrixHomotopic
      (boundaryMatrix F (fun u => β.toFun (e.symm u)) (collarNormal e β κ))
      (boundaryMatrix F (fun u => β.toFun (e.symm u)) ν) :=
    matrixHomotopic_collarNormal e β κ hκ hκ0 F rfl ν hν φh φs φ0
      (fun x => (congrArg (fun y => φh (β.toFun y)) (e.symm_apply_apply x)).symm.trans (φi (e x)))
      φν
  obtain ⟨V', β', κ', hV', hconn, hκ', hκ'0, J, F', hM'⟩ :=
    exists_connected_framed (4 * j + 3) (2 * (j + 1)) (4 * j + 6 + 1) (by omega) (by omega)
      (by omega) S e V β F κ hκ hκ0
  have : PathConnectedSpace V' := hconn.1
  obtain ⟨Em, hEm, hext⟩ :=
    exists_stabilized_embedding (4 * j + 3 + 1) (4 * j + 6 + 1) J
  let D := (rotationExtensionMap Em hEm).comp b
  have Db : D (basePoint (4 * j + 3) hs) = 1 := by
    exact (congrArg (rotationExtensionMap Em hEm) b1).trans
      (Subtype.ext (rotationExtension_one Em))
  have hD : MatrixEquivalent
      (boundaryMatrix F' (fun u => β'.toFun (e.symm u)) (collarNormal e β' κ'))
      (fun u => (D u : Matrix (Fin (4 * j + 3 + 1 + (4 * j + 6 + 1 + J)))
        (Fin (4 * j + 3 + 1 + (4 * j + 6 + 1 + J))) ℝ)) := by
    have h := ((hcollar.equivalent.trans hM).stab J).cast
      (Nat.add_assoc (4 * j + 3 + 1) (4 * j + 6 + 1) J)
    have h' := hM'.trans h
    have q : (fun u => (D u : Matrix (Fin (4 * j + 3 + 1 + (4 * j + 6 + 1 + J)))
        (Fin (4 * j + 3 + 1 + (4 * j + 6 + 1 + J))) ℝ)) =
        fun u => castMatrix (Nat.add_assoc (4 * j + 3 + 1) (4 * j + 6 + 1) J)
          (stabMatrix (Closing.blockDiag (4 * j + 3 + 1) (4 * j + 6 + 1) (b u).1) J) :=
      funext fun u => (hext (b u).1).symm
    rw [q]
    exact h'
  obtain ⟨ρ, hρ, -⟩ := exists_reducedMap hs
  set g := (cubeSphereModel (4 * j + 3)).descLoop
    (clutchLoop hs D Db (cubeLoop hs)) with hg
  have gρ (u) (t : unitInterval) : g (ρ (u, t)) = clutchPlane (D u) (Real.pi / 2 * (t : ℝ)) := by
    obtain ⟨x, rfl⟩ := surjective_sphereCube hs u
    rw [hρ]
    refine ((cubeSphereModel (4 * j + 3)).descLoop_map _ _).trans ?_
    change clutchPlane (D (sphereCube (4 * j + 3) hs
      (Fin.init (Fin.snoc x t : Fin (4 * j + 3 + 1) → unitInterval))))
      (Real.pi / 2 * ((Fin.snoc x t : Fin (4 * j + 3 + 1) → unitInterval)
        (Fin.last (4 * j + 3)) : ℝ)) = _
    rw [Fin.init_snoc, Fin.snoc_last]
  obtain ⟨N, M, eM, d, hMc, ⟨h⟩, hpar, hsig⟩ :=
    exists_capped_signature_ne_zero j (4 * j + 6 + 1 + J) hs S e V' β' κ' hκ' hκ'0 F'
      (collarNormal e β' κ') (isTransverse_collarNormal e β' κ' hκ' hκ'0) (fun _ => rfl) D hD g ρ
      hρ gρ (hb _ Em hEm D Db (fun _ => rfl))
  refine ⟨N, M, eM, d, hMc, hpar, ?_, hsig⟩
  have : PathConnectedSpace d.exterior :=
    h.symm.surjective.pathConnectedSpace h.symm.continuous
  exact ⟨this, fun i hi hik x =>
    subsingleton_homotopyGroup_of_homeomorph h i x (hconn.2 i hi hik (h x))⟩

end Novikov.HomotopySphere.EvenSurgery
