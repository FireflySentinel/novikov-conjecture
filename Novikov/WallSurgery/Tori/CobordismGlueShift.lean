module

public import Novikov.WallSurgery.Tori.CobordismNormal

@[expose] public section

noncomputable section

open Set Function

namespace Novikov.WallSurgery.Tori

theorem exists_intertwining_transport {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P : C(unitInterval × X, V →L[ℝ] V)) (hP : ∀ q v, P q (P q v) = P q v) :
    ∃ u : C(X, V →L[ℝ] V), (∀ x v, P (1, x) (u x v) = u x (P (0, x) v)) ∧
      (∀ x, BijOn (u x) {v | P (0, x) v = v} {v | P (1, x) v = v}) ∧
      ∀ x, (∀ t, P (t, x) = P (0, x)) → u x = 1 := by
  obtain ⟨u, hu, hφ⟩ := exists_unit_intertwine (R := C(X, V →L[ℝ] V)) P.curry fun t =>
    ContinuousMap.ext fun x => ContinuousLinearMap.ext fun v => hP (t, x) v
  have h₃ : ∀ x v, u.val x (P (0, x) v) = P (1, x) (u.val x v) := fun x v =>
    DFunLike.congr_fun (DFunLike.congr_fun hu x) v
  have h₁ : ∀ x v, u.inv x (u.val x v) = v := fun x v =>
    DFunLike.congr_fun (DFunLike.congr_fun u.inv_val x) v
  have h₂ : ∀ x v, u.val x (u.inv x v) = v := fun x v =>
    DFunLike.congr_fun (DFunLike.congr_fun u.val_inv x) v
  refine ⟨u.val, fun x v => (h₃ x v).symm, fun x => ?_, fun x hx => hφ _
    ((Pi.evalRingHom (fun _ : X => V →L[ℝ] V) x).comp ContinuousMap.coeFnRingHom)
    fun t => hx t⟩
  have inj : Injective (u.val x) := LeftInverse.injective (h₁ x)
  refine ⟨fun v hv => ?_, inj.injOn, fun w hw => ⟨u.inv x w, inj ?_, h₂ x w⟩⟩
  · change P (1, x) (u.val x v) = u.val x v
    rw [← h₃, show P (0, x) v = v from hv]
  · rw [h₃, h₂]
    exact hw

end Novikov.WallSurgery.Tori
