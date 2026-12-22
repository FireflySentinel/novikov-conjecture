module

public import Novikov.WallSurgery.Tori.CobordismOfEquivTransport

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold closedModel)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal
  (ProjectionBundle StableFraming appendStab liftTo contMDiffAt_liftTo ModelEmbedding Recharted
    toRecharted ofRecharted injective_mfderiv_of_eventually contMDiffAt_interval)

variable {k n : ℕ} (y : StructureRep k n)

variable {y' : StructureRep k n} (D : FaceHomotopy y y')

theorem exists_faceHomotopyEquiv :
    ∃ w : ContinuousMap.HomotopyEquiv (FaceProduct y) (Target (k + 1) n),
      ⇑w.toFun = faceMap y D := by
  have c1 : Continuous fun p : FaceProduct y => (p.val y).1 :=
    continuous_fst.comp (FaceProduct.continuous_val y)
  have c2 : Continuous fun p : FaceProduct y => (p.val y).2 :=
    continuous_snd.comp (FaceProduct.continuous_val y)
  set pr : C(FaceProduct y, y.manifold) := ⟨fun p => (p.val y).1, c1⟩ with hpr
  have z0 : ∀ x : y.manifold, (0 : ℝ) ^ 2 ≤ faceHeight y x := fun x => by
    rw [zero_pow two_ne_zero]
    exact faceHeight_nonneg y x
  set zs : C(y.manifold, FaceProduct y) := ⟨fun x => ⟨(x, 0), z0 x⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩ with hzs
  have shrink : ∀ (t : unitInterval) (p : FaceProduct y),
      ((t : ℝ) * (p.val y).2) ^ 2 ≤ faceHeight y (p.val y).1 := fun t p => by
    refine le_trans ?_ (FaceProduct.sq_le y p)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ t.2.1 t.2.2)
  have retract : (zs.comp pr).Homotopic (ContinuousMap.id (FaceProduct y)) :=
    ⟨{ toFun := fun q => ⟨((q.2.val y).1, (q.1 : ℝ) * (q.2.val y).2), shrink q.1 q.2⟩
       continuous_toFun := Continuous.subtype_mk ((c1.comp continuous_snd).prodMk
         ((continuous_subtype_val.comp continuous_fst).mul (c2.comp continuous_snd))) _
       map_zero_left := fun p => Subtype.ext (Prod.ext rfl (zero_mul _))
       map_one_left := fun p => Subtype.ext (Prod.ext rfl (one_mul _)) }⟩
  let A : ContinuousMap.HomotopyEquiv (FaceProduct y) y.manifold :=
    ⟨pr, zs, retract, ContinuousMap.Homotopic.refl _⟩
  obtain ⟨u, hu⟩ := y.isHomotopyEquiv
  obtain ⟨d⟩ := ContractibleSpace.hequiv (Disc k) (Disc (k + 1))
  set E : ContinuousMap.HomotopyEquiv (FaceProduct y) (Target (k + 1) n) :=
    (A.trans u).trans (d.prodCongr (ContinuousMap.HomotopyEquiv.refl (Torus n))) with hE
  have value : ∀ p : FaceProduct y,
      E.toFun p = (d.toFun (y.map (p.val y).1).1, (y.map (p.val y).1).2) := fun p => by
    change (d.toFun (u.toFun (p.val y).1).1, (u.toFun (p.val y).1).2) = _
    rw [hu]
  have mem : ∀ q : unitInterval × FaceProduct y,
      (1 - (q.1 : ℝ)) • ((faceMap y D q.2).1 : EuclideanSpace ℝ (Fin (k + 1))) +
        (q.1 : ℝ) • ((d.toFun (y.map (q.2.val y).1).1 : Disc (k + 1)) :
          EuclideanSpace ℝ (Fin (k + 1))) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun q => (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) (faceMap y D q.2).1.2
      (d.toFun (y.map (q.2.val y).1).1).2 (sub_nonneg.2 q.1.2.2) q.1.2.1
      (sub_add_cancel 1 (q.1 : ℝ))
  have near : (faceMap y D).Homotopic E.toFun := by
    have d0 : Continuous fun q : unitInterval × FaceProduct y =>
        ((faceMap y D q.2).1 : EuclideanSpace ℝ (Fin (k + 1))) :=
      continuous_subtype_val.comp (continuous_fst.comp ((faceMap y D).continuous.comp
        continuous_snd))
    have d1 : Continuous fun q : unitInterval × FaceProduct y =>
        ((d.toFun (y.map (q.2.val y).1).1 : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) :=
      continuous_subtype_val.comp (d.toFun.continuous.comp (continuous_fst.comp
        (y.map.continuous.comp (c1.comp continuous_snd))))
    have t0 : Continuous fun q : unitInterval × FaceProduct y => (q.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine ⟨{ toFun := fun q => (⟨_, mem q⟩, (D.homotopy (faceSlide y q, faceBase y q.2)).2)
              continuous_toFun := (Continuous.subtype_mk
                (((continuous_const.sub t0).smul d0).add (t0.smul d1)) _).prodMk
                (continuous_faceSlide y D)
              map_zero_left := fun p => ?_
              map_one_left := fun p => ?_ }⟩
    · refine Prod.ext (Subtype.ext ?_) (faceSlide_zero y D p)
      change (1 - (0 : ℝ)) • ((faceMap y D p).1 : EuclideanSpace ℝ (Fin (k + 1))) +
        (0 : ℝ) • _ = _
      rw [sub_zero, one_smul, zero_smul, add_zero]
    · rw [value]
      refine Prod.ext (Subtype.ext ?_) (faceSlide_end y D p)
      change (1 - (1 : ℝ)) • _ + (1 : ℝ) •
        ((d.toFun (y.map (p.val y).1).1 : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
  exact ⟨⟨faceMap y D, E.invFun,
    (ContinuousMap.Homotopic.comp (.refl E.invFun) near).trans E.left_inv,
    (ContinuousMap.Homotopic.comp near (.refl E.invFun)).trans E.right_inv⟩, rfl⟩

end Novikov.WallSurgery.Tori
