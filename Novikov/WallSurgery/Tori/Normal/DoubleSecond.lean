module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass
public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.Normal.DoubleProjector

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (glueInl glueInr)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

theorem exists_collar_big (k0 : 0 < k) :
    ∃ x : y.manifold, 3 / 4 < ‖discVec y x‖ ∧ F.P x = F.P₀ := by
  obtain ⟨c, hc⟩ := exists_collar_quarter (k := k) (n := n) k0
  refine ⟨y.collar.toFun c, ?_, F.collar_P c (by rw [hc]; norm_num)⟩
  unfold discVec
  rw [y.collar.map_toFun, norm_collarPoint, hc]
  norm_num

theorem normalProj_eq (k0 : 0 < k) : F.normalProj = 1 - F.P₀.1 := by
  obtain ⟨x, hx, hP⟩ := F.exists_collar_big k0
  have h := F.jProj_twisted (le_refl 0) x hx (discVec y x)
  have e : F.twisted 0 (discVec y x) (1 - (F.P x).1) = 1 - (F.P x).1 := by
    unfold twisted
    rw [F.twistMatrix_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
  rw [e, orthProj_of_symm (F.P_proj x) (by rw [transpose_sub, transpose_one, (F.P x).2.1]),
    hP] at h
  exact h.symm

include F in
theorem complement_spec (Q : NormalGrass m K) : (1 - Q.1)ᵀ = 1 - Q.1 ∧
    (1 - Q.1) * (1 - Q.1) = 1 - Q.1 ∧ (1 - Q.1).trace = (k + n + r : ℕ) := by
  refine ⟨by rw [transpose_sub, transpose_one, Q.2.1], ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Q.2.2.1, sub_self,
      sub_zero]
  · rw [trace_sub, trace_one, Fintype.card_fin, trace_P, F.rank]
    push_cast
    ring

theorem homotopy_matched (G : C(y.manifold, NormalGrass m K))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) (a : CoreInterior y)
    (b : outerSet k n) (hab : Matched y a b) (τ : unitInterval) : H (τ, a.val) = F.P₀ := by
  have big := outer_norm y hab
  have hH : H (τ, a.val) = F.P a.val := H.eq_fst τ big.le
  rw [hH]
  obtain ⟨c, hc⟩ := exists_collar_eq y (q := a.val)
    ((by norm_num : (1 / 2 : ℝ) < 7 / 8).trans big)
  have s : (c.1.2.2 : ℝ) < 1 / 2 := by
    have e : ‖discVec y a.val‖ = 1 - (c.1.2.2 : ℝ) / 2 := by
      rw [← hc]
      unfold discVec
      rw [y.collar.map_toFun, norm_collarPoint]
    linarith
  rw [← hc]
  exact F.collar_P c s

def secondField (G : C(y.manifold, NormalGrass m K))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) (τ : unitInterval) :
    Double y → Matrix (Fin m) (Fin m) ℝ :=
  glueLift (isPartialMatching_matched y) (fun a : CoreInterior y => 1 - (H (τ, a.val)).1)
    (fun _ : outerSet k n => 1 - F.P₀.1) (fun a b hab =>
      congrArg (fun Q : NormalGrass m K => 1 - Q.1) (F.homotopy_matched G H a b hab τ))

theorem secondField_core (G : C(y.manifold, NormalGrass m K))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) (τ : unitInterval)
    (a : CoreInterior y) :
    F.secondField G H τ (glueInl (isPartialMatching_matched y) a) = 1 - (H (τ, a.val)).1 :=
  glueLift_inl (isPartialMatching_matched y) _ _ (fun a b hab =>
    congrArg (fun Q : NormalGrass m K => 1 - Q.1) (F.homotopy_matched G H a b hab τ)) a

theorem secondField_outer (G : C(y.manifold, NormalGrass m K))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) (τ : unitInterval)
    (b : outerSet k n) :
    F.secondField G H τ (glueInr (isPartialMatching_matched y) b) = 1 - F.P₀.1 :=
  glueLift_inr (isPartialMatching_matched y) _ _ (fun a b hab =>
    congrArg (fun Q : NormalGrass m K => 1 - Q.1) (F.homotopy_matched G H a b hab τ)) b

theorem isProjField_secondField (G : C(y.manifold, NormalGrass m K))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) :
    IsProjField (k + n + r) (fun p : unitInterval × Double y => F.secondField G H p.1 p.2) := by
  have all : ∀ (p : unitInterval × Double y),
      (F.secondField G H p.1 p.2)ᵀ = F.secondField G H p.1 p.2 ∧
      F.secondField G H p.1 p.2 * F.secondField G H p.1 p.2 = F.secondField G H p.1 p.2 ∧
        (F.secondField G H p.1 p.2).trace = (k + n + r : ℕ) := by
    rintro ⟨τ, z⟩
    rcases glued_cases (isPartialMatching_matched y) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change (F.secondField G H τ (glueInl (isPartialMatching_matched y) a))ᵀ = _ ∧ _
      rw [F.secondField_core]
      exact F.complement_spec (H (τ, a.val))
    · change (F.secondField G H τ (glueInr (isPartialMatching_matched y) b))ᵀ = _ ∧ _
      rw [F.secondField_outer]
      exact F.complement_spec F.P₀
  refine ⟨?_, fun p => (all p).1, fun p => (all p).2.1, fun p => (all p).2.2⟩
  have h1 : Continuous fun p : unitInterval × CoreInterior y =>
      F.secondField G H p.1 (glueInl (isPartialMatching_matched y) p.2) := by
    simp only [F.secondField_core]
    have c : Continuous fun p : unitInterval × CoreInterior y => (p.1, p.2.val) :=
      continuous_fst.prodMk
        (SmoothCobordism.Slide.ManifoldInterior.continuous_val.comp continuous_snd)
    have h : Continuous fun p : unitInterval × CoreInterior y => H (p.1, p.2.val) :=
      H.continuous.comp c
    exact continuous_const.sub (continuous_subtype_val.comp h)
  have h2 : Continuous fun p : unitInterval × outerSet k n =>
      F.secondField G H p.1 (glueInr (isPartialMatching_matched y) p.2) := by
    simp only [F.secondField_outer]
    exact continuous_const
  exact continuous_prod_glued (isPartialMatching_matched y)
    (isSmoothMatching_matched y).isOpenMatching h1 h2

end NormalFraming

end Novikov.WallSurgery.Tori
