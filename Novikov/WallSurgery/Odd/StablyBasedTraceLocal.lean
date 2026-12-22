module

public import Novikov.WallSurgery.Odd.StablyBasedTraceCover
public import Novikov.IntegralEuclideanLocalHomology
public import OAI.Topology.LocalHomology
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.LocalHomology
open scoped unitInterval

namespace Novikov.WallSurgery.Odd

def euclideanBallHomeomorph (n : ℕ) :
    (Fin n → ℝ) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.toHomeomorph.trans
    Homeomorph.unitBall

theorem euclideanBallHomeomorph_eq_zero_iff (n : ℕ) (v : Fin n → ℝ) :
    ((euclideanBallHomeomorph n v : ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) = 0 ↔ v = 0 := by
  change ((Homeomorph.unitBall (WithLp.toLp 2 v) : ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n)) = 0 ↔ v = 0
  have h0 : ((Homeomorph.unitBall (0 : EuclideanSpace ℝ (Fin n)) :
      ball (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) = 0 :=
    Homeomorph.coe_unitBall_apply_zero
  constructor
  · intro h
    have e : Homeomorph.unitBall (WithLp.toLp 2 v) =
        Homeomorph.unitBall (0 : EuclideanSpace ℝ (Fin n)) := Subtype.ext (h.trans h0.symm)
    exact (WithLp.toLp_eq_zero 2).1 (Homeomorph.unitBall.injective e)
  · rintro rfl
    exact h0

abbrev BallCell (k : ℕ) :=
  ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1

def ballCellLower (k : ℕ) : Set (BallCell k) := {c | c.1.1 ≠ 0}

def ballCellUpper (k : ℕ) : Set (BallCell k) := {c | c.2.1 ≠ 0}

instance (k : ℕ) : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩

instance (k : ℕ) : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

def modelToBall (k : ℕ) :
    C(Fin (k + 1) → ℝ, ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
  ⟨euclideanBallHomeomorph (k + 1), (euclideanBallHomeomorph (k + 1)).continuous⟩

theorem quasiIso_modelToBall (k : ℕ) :
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (k + 1) → ℝ))
      {x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | x.1 ≠ 0} (modelToBall k)
      (fun v hv h => hv ((euclideanBallHomeomorph_eq_zero_iff _ v).1 h))).QuasiIso := by
  let e := euclideanBallHomeomorph (k + 1)
  let g : C(ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Fin (k + 1) → ℝ) := ⟨e.symm, e.symm.continuous⟩
  refine quasiIso_relative_of_pairEquiv (modelToBall k) g _ _ _
    (fun x hx h => hx ?_)
    { toFun := fun w => w.2
      continuous_toFun := continuous_snd
      map_zero_left := fun v => (e.symm_apply_apply v).symm
      map_one_left := fun _ => rfl }
    (fun _ _ h => h)
    { toFun := fun w => w.2
      continuous_toFun := continuous_snd
      map_zero_left := fun x => (e.apply_symm_apply x).symm
      map_one_left := fun _ => rfl }
    (fun _ _ h => h)
  have h2 := (euclideanBallHomeomorph_eq_zero_iff (k + 1) (e.symm x)).2 h
  change ((e (e.symm x) : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    EuclideanSpace ℝ (Fin (k + 1))) = 0 at h2
  rwa [e.apply_symm_apply] at h2

def lowerCellMap (k : ℕ) : C(ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, BallCell k) :=
  ⟨fun x => (x, ⟨0, mem_closedBall_self zero_le_one⟩), continuous_id.prodMk continuous_const⟩

theorem quasiIso_lowerCellMap (k : ℕ) :
    (Relative.inducedMap ℤ {x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | x.1 ≠ 0}
      (ballCellLower k) (lowerCellMap k) (fun _ h => h)).QuasiIso := by
  have hs (s : I) (z : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      (s : ℝ) • z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans (mem_closedBall_zero_iff.1 z.2)
  refine quasiIso_relative_of_pairEquiv (lowerCellMap k) ⟨Prod.fst, continuous_fst⟩ _ _ _
    (fun _ h => h) (ContinuousMap.Homotopy.refl _) (fun _ _ h => h)
    { toFun := fun w => (w.2.1, ⟨(w.1 : ℝ) • w.2.2.1, hs w.1 w.2.2⟩)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun c => Prod.ext rfl (Subtype.ext (zero_smul ℝ _))
      map_one_left := fun c => Prod.ext rfl (Subtype.ext (one_smul ℝ _)) }
    (fun _ _ h => h)

def upperCellMap (k : ℕ) : C(ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, BallCell k) :=
  ⟨fun z => (⟨0, mem_ball_self one_pos⟩, ⟨z.1, ball_subset_closedBall z.2⟩),
    continuous_const.prodMk (continuous_subtype_val.subtype_mk _)⟩

theorem quasiIso_upperCellMap (k : ℕ) :
    (Relative.inducedMap ℤ {x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | x.1 ≠ 0}
      (ballCellUpper k) (upperCellMap k) (fun _ h => h)).QuasiIso := by
  have half (z : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      (1 / 2 : ℝ) • z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    have h := mem_closedBall_zero_iff.1 z.2
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have pos (s : I) : (0 : ℝ) < (1 + s) / 2 ∧ ((1 + s) / 2 : ℝ) ≤ 1 := by
    have h0 := s.2.1
    have h1 := s.2.2
    constructor <;> linarith
  have mb (s : I) (z : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      ((1 + s) / 2 : ℝ) • z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (pos s).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pos s).2).trans_lt (mem_ball_zero_iff.1 z.2)
  have mc (s : I) (z : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
      ((1 + s) / 2 : ℝ) • z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (pos s).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pos s).2).trans (mem_closedBall_zero_iff.1 z.2)
  let g : C(BallCell k, ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
    ⟨fun c => ⟨(1 / 2 : ℝ) • c.2.1, half c.2⟩,
      ((continuous_const (y := (1 / 2 : ℝ))).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have gmaps : MapsTo g (ballCellUpper k)
      {x : ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 | x.1 ≠ 0} := fun c hc =>
    smul_ne_zero (by norm_num) hc
  have scalar : ∀ s : I, Continuous fun w : I × ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 =>
      ((1 + (w.1 : ℝ)) / 2) := fun _ =>
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const _
  let H : (g.comp (upperCellMap k)).Homotopy (ContinuousMap.id _) :=
    { toFun := fun w => ⟨((1 + (w.1 : ℝ)) / 2) • w.2.1, mb w.1 w.2⟩
      continuous_toFun := ((scalar 0).smul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by
        change ((1 + ((0 : I) : ℝ)) / 2) • z.1 = (1 / 2 : ℝ) • z.1
        rw [Set.Icc.coe_zero, add_zero])
      map_one_left := fun z => Subtype.ext (by
        change ((1 + ((1 : I) : ℝ)) / 2) • z.1 = z.1
        rw [Set.Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_smul]) }
  let K : ((upperCellMap k).comp g).Homotopy (ContinuousMap.id _) :=
    { toFun := fun w => (⟨(w.1 : ℝ) • w.2.1.1, by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg w.1.2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) w.1.2.2).trans_lt
            (mem_ball_zero_iff.1 w.2.1.2)⟩, ⟨((1 + (w.1 : ℝ)) / 2) • w.2.2.1, mc w.1 w.2.2⟩)
      continuous_toFun := by
        have hs : Continuous fun w : I × BallCell k => (w.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        exact ((hs.smul (continuous_subtype_val.comp
          (continuous_fst.comp continuous_snd))).subtype_mk _).prodMk
          ((((continuous_const.add hs).div_const _).smul (continuous_subtype_val.comp
            (continuous_snd.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun c => Prod.ext (Subtype.ext (zero_smul ℝ _)) (Subtype.ext (by
        change ((1 + ((0 : I) : ℝ)) / 2) • c.2.1 = (1 / 2 : ℝ) • c.2.1
        rw [Set.Icc.coe_zero, add_zero]))
      map_one_left := fun c => Prod.ext (Subtype.ext (one_smul ℝ _)) (Subtype.ext (by
        change ((1 + ((1 : I) : ℝ)) / 2) • c.2.1 = c.2.1
        rw [Set.Icc.coe_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, one_smul])) }
  exact quasiIso_relative_of_pairEquiv (upperCellMap k) g _ _ _ gmaps H
    (fun s z hz => smul_ne_zero (pos s).1.ne' hz) K
    (fun s c hc => smul_ne_zero (pos s).1.ne' hc)

def modelHomologyEquiv (k : ℕ) :
    Relative.Homology ℤ ({0}ᶜ : Set (Fin (k + 1) → ℝ)) (k + 1) ≃ₗ[ℤ] ℤ :=
  (DimensionShift.shiftEquiv ℤ (Fin (k + 1) → ℝ) k).symm.trans
    ((homeomorphEquiv ℤ (DimensionShift.splitCoordinate (k + 1)) 0 0
      (DimensionShift.splitCoordinate_zero _) (k + 2)).symm.trans
      (oaiLocalEuclideanTopEquiv ℤ k))

theorem subsingleton_modelHomology (k n : ℕ) (h : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ ({0}ᶜ : Set (Fin (k + 1) → ℝ)) n) :=
  DimensionShift.subsingleton_off_dimension ℤ k n h

def upperLocalEquiv (k : ℕ) :
    ℤ ≃ₗ[ℤ] Relative.Homology ℤ (ballCellUpper k) (k + 1) :=
  (modelHomologyEquiv k).symm.trans
    ((LinearEquiv.ofBijective _ (quasiIso_modelToBall k (k + 1))).trans
      (LinearEquiv.ofBijective _ (quasiIso_upperCellMap k (k + 1))))

theorem subsingleton_upperLocal (k n : ℕ) (hn : n ≠ k + 1) :
    Subsingleton (Relative.Homology ℤ (ballCellUpper k) n) := by
  have := subsingleton_modelHomology k n hn
  exact ((LinearEquiv.ofBijective _ (quasiIso_modelToBall k n)).trans
    (LinearEquiv.ofBijective _ (quasiIso_upperCellMap k n))).symm.injective.subsingleton

end Novikov.WallSurgery.Odd
