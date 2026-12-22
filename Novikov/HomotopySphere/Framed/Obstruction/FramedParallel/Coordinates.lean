module

public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.HomotopySphere.SphereLemmas
public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

def frameOne (m : ℕ) : (Fin 1 → ℝ) →L[ℝ] (Fin (m+1) → ℝ) :=
  ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.proj 0 else 0

def frameKeep (n m : ℕ) :
    ((Fin n → ℝ) × (Fin (m+1) → ℝ)) →L[ℝ] (Fin n → ℝ) × (Fin (m+1) → ℝ) :=
  (ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap
    ((frameOne m).comp (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.proj 0))

def frameTail (m : ℕ) : (Fin (m+1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m)).comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ)

def frameLift (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin (m+1) → ℝ) :=
  (ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i :
    (Fin m → ℝ) →L[ℝ] (Fin (m+1) → ℝ)).comp
      (EuclideanSpace.equiv (Fin m) ℝ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ))

theorem frameOne_zero (m : ℕ) (a : Fin 1 → ℝ) : frameOne m a 0 = a 0 := by
  change (if (0 : Fin (m+1)) = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
    (0 : Fin 1) else 0) a = a 0
  rw [ite_eq_left rfl]
  rfl

theorem frameOne_succ (m : ℕ) (a : Fin 1 → ℝ) (j : Fin m) : frameOne m a j.succ = 0 := by
  change (if j.succ = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
    (0 : Fin 1) else 0) a = 0
  rw [ite_eq_right (Fin.succ_ne_zero j)]
  rfl

theorem injective_frameOne (m : ℕ) : Injective (frameOne m) := by
  intro a b hab
  funext j
  rw [Subsingleton.elim j 0]
  have h := congrFun hab 0
  rwa [frameOne_zero, frameOne_zero] at h

theorem frameOne_add_frameLift_frameTail (m : ℕ) (w : Fin (m+1) → ℝ) :
    frameOne m (fun _ => w 0) + frameLift m (frameTail m w) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change frameOne m (fun _ => w 0) 0 + 0 = w 0
    rw [frameOne_zero, add_zero]
  · change frameOne m (fun _ => w 0) j.succ + w j.succ = w j.succ
    rw [frameOne_succ, zero_add]

theorem frameTail_frameLift (m : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    frameTail m (frameLift m c) = c := by
  apply (EuclideanSpace.equiv (Fin m) ℝ).injective
  rfl

theorem frameTail_frameOne (m : ℕ) (a : Fin 1 → ℝ) : frameTail m (frameOne m a) = 0 := by
  apply (EuclideanSpace.equiv (Fin m) ℝ).injective
  rw [map_zero]
  funext j
  change frameOne m a j.succ = 0
  exact frameOne_succ m a j

theorem frameKeep_frameKeep (n m : ℕ) (z : (Fin n → ℝ) × (Fin (m+1) → ℝ)) :
    frameKeep n m (frameKeep n m z) = frameKeep n m z := by
  refine Prod.ext rfl ?_
  change frameOne m (fun _ => frameOne m (fun _ => z.2 0) 0) = frameOne m fun _ => z.2 0
  rw [frameOne_zero]

theorem frameKeep_frameLift (n m : ℕ) (c : EuclideanSpace ℝ (Fin m)) :
    frameKeep n m (0, frameLift m c) = 0 := by
  refine Prod.ext rfl ?_
  change frameOne m (fun _ => frameLift m c 0) = 0
  have h : frameLift m c 0 = 0 := rfl
  rw [h]
  exact map_zero (frameOne m)

end Novikov.HomotopySphere
