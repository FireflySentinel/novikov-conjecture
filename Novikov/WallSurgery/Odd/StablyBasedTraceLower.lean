module

public import Novikov.WallSurgery.Odd.StablyBasedTraceBasis
public import Novikov.WallSurgery.Odd.StablyBasedTraceLocal
public import Novikov.HomotopySphere.OddSurgery.Parity.Trace

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery
  openUnitBall)
open Novikov.HomotopySphere.OddSurgery.Parity (HandleCell cellMap isOpenEmbedding_cellMap
  range_old_union_range_cellMap cellMap_mem_range_old oldEquiv)

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (2 * k + 1))}
  {B : CompactManifold.{u} (closedModel (2 * k))} {T : SurgeryTube V (k + 1) k}
  {s : Surgery T V'} {c : RelativeCobordism V V' B}

instance (k : ℕ) : LocallyPathConnectedSpace (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (convex_ball _ _).locallyPathConnectedSpace

instance (k : ℕ) :
    LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (convex_closedBall _ _).locallyPathConnectedSpace

def handleBall (τ : SurgeryTrace T s c) : C(BallCell k, c.total) :=
  ⟨cellMap τ.handle, (isOpenEmbedding_cellMap τ.handle).continuous⟩

theorem isOpenEmbedding_handleBall (τ : SurgeryTrace T s c) : IsOpenEmbedding (handleBall τ) :=
  isOpenEmbedding_cellMap τ.handle

theorem handleBall_preimage_old (τ : SurgeryTrace T s c) :
    handleBall τ ⁻¹' range τ.handle.old = ballCellLower k :=
  Set.ext fun p => cellMap_mem_range_old τ.handle p

theorem exists_lowerSheetEquiv (τ : SurgeryTrace T s c)
    {E Γ : Type u} [TopologicalSpace E] [Group Γ] [MulAction Γ E] [ContinuousConstSMul Γ E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p Γ)
    (hm : ∀ g : Γ, MapsTo (deckMap (E := E) g) (p ⁻¹' range c.lower) (p ⁻¹' range c.lower))
    (n : ℕ) :
    ∃ Θ : (Γ →₀ Relative.Homology ℤ (ballCellLower k) n) ≃ₗ[ℤ]
        Relative.Homology ℤ (p ⁻¹' range c.lower) n,
      ∀ (g : Γ) z, Θ (Finsupp.single g z) =
        (Relative.inducedMap ℤ (p ⁻¹' range c.lower) (p ⁻¹' range c.lower) (deckMap g)
          (hm g)).homologyMap n (Θ (Finsupp.single 1 z)) := by
  let U : Set c.total := range τ.handle.old
  let N : Set c.total := range (handleBall τ)
  have hU : IsOpen U := τ.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have hN : IsOpen N := (isOpenEmbedding_handleBall τ).isOpen_range
  have cover : N ∪ U = univ := by
    rw [union_comm]
    exact range_old_union_range_cellMap τ.handle
  let oe := oldEquiv τ.handle
  have low (x : V) : ((x, 0) : V × unitInterval) ∈ τ.tube.complement :=
    τ.mem_complement x 0 (by norm_num)
  have AU : range c.lower ⊆ U := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨(x, 0), low x⟩, (τ.lower_eq x (low x)).symm⟩
  let at_ : U → V × unitInterval := fun y => (oe.symm y).1
  have at_c : Continuous at_ :=
    (show Continuous fun a : τ.tube.complement => (show V × unitInterval from a.1) from
      continuous_subtype_val).comp oe.symm.continuous
  have mem (l : I) (a : τ.tube.complement) :
      (((show V × unitInterval from a.1).1, unitInterval.symm l *
        (show V × unitInterval from a.1).2) : V × unitInterval) ∈ τ.tube.complement := by
    by_cases hl : (l : ℝ) = 0
    · have : l = 0 := Subtype.ext hl
      rw [this, unitInterval.symm_zero, one_mul]
      exact a.2
    · refine τ.mem_complement _ _ ?_
      change (1 - (l : ℝ)) * ((show V × unitInterval from a.1).2 : ℝ) < 1
      have h0 : 0 < (l : ℝ) := lt_of_le_of_ne l.2.1 (Ne.symm hl)
      exact (mul_le_of_le_one_right (sub_nonneg.2 l.2.2)
        (show V × unitInterval from a.1).2.2.2).trans_lt (by linarith)
  let move : I × U → τ.tube.complement := fun w =>
    ⟨(((show V × unitInterval from (oe.symm w.2).1)).1, unitInterval.symm w.1 *
      ((show V × unitInterval from (oe.symm w.2).1)).2), mem w.1 (oe.symm w.2)⟩
  have mc : Continuous move := by
    have h : Continuous fun w : I × U => (show V × unitInterval from at_ w.2) :=
      at_c.comp continuous_snd
    refine IsInducing.subtypeVal.continuous_iff.2 ?_
    exact (continuous_fst.comp h).prodMk
      ((unitInterval.continuous_symm.comp continuous_fst).mul (continuous_snd.comp h))
  let R : C(I × U, U) := ⟨fun w => oe (move w), oe.continuous.comp mc⟩
  have R0 (y : U) : R (0, y) = y := by
    change oe (move (0, y)) = y
    have e : move (0, y) = oe.symm y := by
      refine Subtype.ext (Prod.ext rfl ?_)
      change unitInterval.symm 0 * _ = _
      rw [unitInterval.symm_zero, one_mul]
    rw [e, oe.apply_symm_apply]
  have R1 (y : U) : (R (1, y)).1 ∈ range c.lower := by
    refine ⟨((show V × unitInterval from (oe.symm y).1)).1, ?_⟩
    refine (τ.lower_eq _ (low _)).trans (congrArg τ.handle.old (Subtype.ext (Prod.ext rfl ?_)))
    change (0 : unitInterval) = unitInterval.symm 1 * _
    rw [unitInterval.symm_one, zero_mul]
  have RA (l : I) (y : U) (hy : y.1 ∈ range c.lower) : R (l, y) = y := by
    obtain ⟨x, hx⟩ := hy
    have ey : oe.symm y = ⟨(x, 0), low x⟩ := by
      refine oe.symm_apply_eq.2 (Subtype.ext ?_)
      exact hx.symm.trans (τ.lower_eq x (low x))
    have e : move (l, y) = oe.symm y := by
      refine Subtype.ext (Prod.ext rfl ?_)
      change unitInterval.symm l * ((show V × unitInterval from (oe.symm y).1)).2 =
        ((show V × unitInterval from (oe.symm y).1)).2
      have h0 : ((show V × unitInterval from (oe.symm y).1)).2 = 0 := by
        rw [ey]
      rw [h0, mul_zero]
    change oe (move (l, y)) = y
    rw [e, oe.apply_symm_apply]
  have h := exists_sheetEquiv p hp (handleBall τ) (isOpenEmbedding_handleBall τ) U N hU hN cover
    Subset.rfl ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl) (fun y => y.2) (fun _ y _ => y.2)
    (fun _ _ hy => hy) (range c.lower) AU R R0 R1 RA hm n
  rw [handleBall_preimage_old τ] at h
  exact h

def lowerLocalEquiv (k : ℕ) :
    ℤ ≃ₗ[ℤ] Relative.Homology ℤ (ballCellLower k) (k + 1) :=
  (modelHomologyEquiv k).symm.trans
    ((LinearEquiv.ofBijective _ (quasiIso_modelToBall k (k + 1))).trans
      (LinearEquiv.ofBijective _ (quasiIso_lowerCellMap k (k + 1))))

theorem subsingleton_lowerLocal (k n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ (ballCellLower k) n) := by
  have := subsingleton_modelHomology k n hn
  exact ((LinearEquiv.ofBijective _ (quasiIso_modelToBall k n)).trans
    (LinearEquiv.ofBijective _ (quasiIso_lowerCellMap k n))).symm.injective.subsingleton

end Novikov.WallSurgery.Odd
