module

public import Novikov.WallSurgery.Tori.Normal.DoubleClass
public import Novikov.WallSurgery.Tori.Normal.DoubleHomotopy
public import Novikov.WallSurgery.Tori.Normal.DoubleProjectorCont

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n r m K : ℕ} {y : StructureRep k n}

namespace NormalFraming

variable (F : NormalFraming y r m K)

theorem coreProj_spec (τ : unitInterval) (x : y.manifold) :
    (F.coreProj τ x)ᵀ = F.coreProj τ x ∧ F.coreProj τ x * F.coreProj τ x = F.coreProj τ x ∧
      (F.coreProj τ x).trace = (k + n + r : ℕ) := by
  have idem : F.twisted τ (discVec y x) (1 - (F.P x).1) *
      F.twisted τ (discVec y x) (1 - (F.P x).1) = F.twisted τ (discVec y x) (1 - (F.P x).1) :=
    F.twisted_idem τ.2.1 _ (F.P_proj x)
  refine ⟨(orthProj_spec idem).1, orthProj_idem idem, ?_⟩
  unfold coreProj
  rw [trace_orthProj idem, F.trace_twisted τ.2.1, F.trace_complement]

theorem normalProj_spec : (F.normalProj)ᵀ = F.normalProj ∧
    F.normalProj * F.normalProj = F.normalProj ∧ F.normalProj.trace = (k + n + r : ℕ) := by
  refine ⟨(orthProj_spec F.jProj_idem).1, orthProj_idem F.jProj_idem, ?_⟩
  unfold normalProj
  rw [trace_orthProj F.jProj_idem, F.trace_jProj]

theorem isProjField_projField : IsProjField (k + n + r)
    (fun p : unitInterval × Double y => F.projField p.1 p.2) := by
  have all : ∀ (p : unitInterval × Double y), (F.projField p.1 p.2)ᵀ = F.projField p.1 p.2 ∧
      F.projField p.1 p.2 * F.projField p.1 p.2 = F.projField p.1 p.2 ∧
        (F.projField p.1 p.2).trace = (k + n + r : ℕ) := by
    rintro ⟨τ, z⟩
    rcases glued_cases (isPartialMatching_matched y) z with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · change (F.projField τ (_root_.Novikov.WallSurgery.Normal.glueInl
          (isPartialMatching_matched y) a))ᵀ = _ ∧ _
      rw [F.projField_core]
      exact F.coreProj_spec τ a.val
    · change (F.projField τ (_root_.Novikov.WallSurgery.Normal.glueInr
          (isPartialMatching_matched y) b))ᵀ = _ ∧ _
      rw [F.projField_outer]
      exact F.normalProj_spec
  refine ⟨?_, fun p => (all p).1, fun p => (all p).2.1, fun p => (all p).2.2⟩
  have h1 : Continuous fun p : unitInterval × CoreInterior y =>
      F.projField p.1 (_root_.Novikov.WallSurgery.Normal.glueInl (isPartialMatching_matched y)
        p.2) := by
    simp only [F.projField_core]
    exact Continuous.comp (g := fun q : unitInterval × y.manifold => F.coreProj q.1 q.2)
      (f := fun p : unitInterval × CoreInterior y => (p.1, p.2.val)) F.continuous_coreProj
      (continuous_fst.prodMk
        (SmoothCobordism.Slide.ManifoldInterior.continuous_val.comp continuous_snd))
  have h2 : Continuous fun p : unitInterval × outerSet k n =>
      F.projField p.1 (_root_.Novikov.WallSurgery.Normal.glueInr (isPartialMatching_matched y)
        p.2) := by
    simp only [F.projField_outer]
    exact continuous_const
  exact continuous_prod_glued (isPartialMatching_matched y)
    (isSmoothMatching_matched y).isOpenMatching h1 h2

end NormalFraming

end Novikov.WallSurgery.Tori
