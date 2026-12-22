module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass
public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.Normal.DoubleProjectorSpec
public import Novikov.WallSurgery.Tori.Normal.DoubleSecond

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix Novikov.PontryaginDef

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (glueInl glueInr)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

theorem isFrameClass_projField (k0 : 0 < k) (Γ : C(SphereProduct k n, NormalGrass m K))
    (hΓ : ∀ z ∈ outerSet k n, Γ z = F.P₀) (G : C(y.manifold, NormalGrass m K))
    (hG : ∀ x, G x = Γ (doubleMap (y.map x)))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) {j : ℕ}
    {c : LinearStableCochain j} {a : rationalCohomology (TopCat.of (SphereProduct k n)) j}
    (ha : IsFrameClass (d := k + n + r) (fun z => 1 - (Γ z).1) c a) :
    IsFrameClass (d := k + n + r) (F.projField 1) c
      (rationalCohomologyMap (TopCat.ofHom (Double.map y) :
        TopCat.of (Double y) ⟶ TopCat.of (SphereProduct k n)) j a) := by
  have first := F.isProjField_projField
  have second := F.isProjField_secondField G H
  have zero : (fun z => F.projField 0 z) = fun z => F.secondField G H 0 z := by
    funext z
    rcases glued_cases (isPartialMatching_matched y) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [F.projField_core, F.secondField_core]
      have h0 : H (0, a.val) = F.P a.val := H.apply_zero a.val
      have e : F.twisted 0 (discVec y a.val) (1 - (F.P a.val).1) = 1 - (F.P a.val).1 := by
        unfold twisted
        rw [F.twistMatrix_zero, inv_one, Matrix.one_mul, Matrix.mul_one]
      unfold coreProj
      rw [h0, show ((0 : unitInterval) : ℝ) = 0 from rfl, e]
      exact orthProj_of_symm (F.P_proj _) (by rw [transpose_sub, transpose_one, (F.P a.val).2.1])
    · rw [F.projField_outer, F.secondField_outer]
      exact F.normalProj_eq k0
  have one : (fun z => F.secondField G H 1 z) = (fun z => 1 - (Γ z).1) ∘ Double.map y := by
    funext z
    rcases glued_cases (isPartialMatching_matched y) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [F.secondField_core]
      change 1 - (H (1, a.val)).1 = 1 - (Γ (doubleMap (y.map a.val))).1
      have h1 : H (1, a.val) = G a.val := H.apply_one a.val
      rw [h1, hG]
    · rw [F.secondField_outer]
      change 1 - F.P₀.1 = 1 - (Γ b.1).1
      rw [hΓ b.1 b.2]
  have pulled := ha.comp (⟨Double.map y, (Double.map y).continuous⟩ :
    C(Double y, SphereProduct k n))
  have at0 : IsProjField (k + n + r) (fun z : Double y => F.secondField G H 0 z) :=
    second.comp ((ContinuousMap.const (Double y) (0 : unitInterval)).prodMk
      (ContinuousMap.id (Double y)))
  obtain ⟨b, hb⟩ := exists_isFrameClass (c := c) at0
  have pulled' : IsFrameClass (d := k + n + r) (fun z => F.secondField G H 1 z) c
      (rationalCohomologyMap (TopCat.ofHom (Double.map y) :
        TopCat.of (Double y) ⟶ TopCat.of (SphereProduct k n)) j a) := by
    rw [one]
    exact pulled
  have e1 := IsFrameClass.homotopy second hb pulled'
  rw [e1, ← zero] at hb
  have at1 : IsProjField (k + n + r) (fun z : Double y => F.projField 1 z) :=
    first.comp ((ContinuousMap.const (Double y) (1 : unitInterval)).prodMk
      (ContinuousMap.id (Double y)))
  obtain ⟨d, hd⟩ := exists_isFrameClass (c := c) at1
  have e2 := IsFrameClass.homotopy first hb hd
  rw [e2]
  exact hd

end NormalFraming

end Novikov.WallSurgery.Tori
