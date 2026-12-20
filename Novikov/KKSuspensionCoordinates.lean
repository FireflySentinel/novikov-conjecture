module

public import Novikov.KKSuspension
public import Mathlib.Order.Interval.Set.IsoIoo

@[expose] public section

noncomputable section

open Bost Bost.KK Bost.Statement Bost.Criterion Set Topology unitInterval
open scoped ZeroAtInfty

namespace Novikov.KK

def affineIntervalHomeomorph : Ioo (-1 : ℝ) 1 ≃ₜ {x : unitInterval // 0 < (x : ℝ) ∧ (x : ℝ) < 1} where
  toFun x :=
    have h₀ : 0 < ((x : ℝ) + 1) / 2 := by linarith [x.property.1]
    have h₁ : ((x : ℝ) + 1) / 2 < 1 := by linarith [x.property.2]
    ⟨⟨((x : ℝ) + 1) / 2, h₀.le, h₁.le⟩, h₀, h₁⟩
  invFun x := ⟨2 * (x.val : ℝ) - 1, by
    constructor <;> linarith [x.property.1, x.property.2]⟩
  left_inv x := by
    apply Subtype.ext
    change 2 * (((x : ℝ) + 1) / 2) - 1 = (x : ℝ)
    ring
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (2 * (x.val : ℝ) - 1 + 1) / 2 = (x.val : ℝ)
    ring
  continuous_toFun :=
    ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _ |>.subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).sub
      continuous_const).subtype_mk (fun x => by
        change 2 * (x.val : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1
        constructor <;> linarith [x.property.1, x.property.2])

theorem mem_openCube (m : ℕ) (x : Fin m → unitInterval) :
    x ∈ openCube m ↔ ∀ i, 0 < (x i : ℝ) ∧ (x i : ℝ) < 1 := by
  constructor
  · intro h i
    have hi : ¬ (x i = 0 ∨ x i = 1) := fun q => h ⟨i,q⟩
    exact ⟨lt_of_le_of_ne (x i).property.1 (fun q => hi (Or.inl (Subtype.ext q.symm))),
      lt_of_le_of_ne (x i).property.2 (fun q => hi (Or.inr (Subtype.ext q)))⟩
  · rintro h ⟨i,hi⟩
    rcases hi with hi|hi
    · exact (ne_of_gt (h i).1) (congrArg Subtype.val hi)
    · exact (ne_of_lt (h i).2) (congrArg Subtype.val hi)

def openCubePiHomeomorph (m : ℕ) :
    (Fin m → {x : unitInterval // 0 < (x : ℝ) ∧ (x : ℝ) < 1}) ≃ₜ openCube m where
  toFun x := ⟨fun i => (x i).val, (mem_openCube m _).mpr fun i => (x i).property⟩
  invFun x i := ⟨x.val i, (mem_openCube m x.val).mp x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  continuous_invFun := continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _

def realOpenCubeHomeomorph (m : ℕ) : (Fin m → ℝ) ≃ₜ openCube m :=
  (Homeomorph.piCongrRight fun _ : Fin m =>
    (orderIsoIooNegOneOne ℝ).toHomeomorph.trans affineIntervalHomeomorph).trans (openCubePiHomeomorph m)

section Reparametrization

variable {T U E D : Type*} [TopologicalSpace T] [TopologicalSpace U]
  [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E] [ContinuousStar E]
  [NonUnitalNormedRing D] [NormedSpace ℂ D] [StarRing D] [ContinuousStar D]

def reparametrizeC0 (h : T ≃ₜ U) : C₀(U,E) ≃⋆ₐ[ℂ] C₀(T,E) where
  toFun a := a.comp h.toCocompactMap
  invFun a := a.comp h.symm.toCocompactMap
  left_inv a := ZeroAtInftyContinuousMap.ext fun x => congrArg a (h.apply_symm_apply x)
  right_inv a := ZeroAtInftyContinuousMap.ext fun x => congrArg a (h.symm_apply_apply x)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

theorem reparametrizeC0_postcompose (h : T ≃ₜ U) (f : E →⋆ₙₐ[ℂ] D) (hf : Continuous f) :
    (NonUnitalStarAlgHom.ofClass (reparametrizeC0 h)).comp (postcomposeC0 f hf) =
      (postcomposeC0 f hf).comp (NonUnitalStarAlgHom.ofClass (reparametrizeC0 h)) := by
  apply NonUnitalStarAlgHom.ext
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rfl

end Reparametrization

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

def F0EuclideanSuspensionEquiv (m : ℕ) (X : Obj.{u} ℂ G) :
    (F0 (G := G)).obj (X.suspN m : StarObj ℂ G) ≃+
      ReducedRationalWitt C₀(Fin m → ℝ, representative (X : StarObj ℂ G)) :=
  (F0SuspensionEquiv m X).trans (reducedRationalWittEquiv (reparametrizeC0 (realOpenCubeHomeomorph m)))

theorem F0EuclideanSuspensionEquiv_natural (m : ℕ) {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (a : (F0 (G := G)).obj (X.suspN m : StarObj ℂ G)) :
    F0EuclideanSuspensionEquiv m Y ((F0 (G := G)).map (X := (X.suspN m : StarObj ℂ G))
      (Y := (Y.suspN m : StarObj ℂ G)) (f.suspN m) a) =
    reducedRationalWittMap
      (postcomposeC0 (crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f)
        (CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le))
      (F0EuclideanSuspensionEquiv m X a) := by
  let k := crossedMap (X := (X : StarObj ℂ G)) (Y := (Y : StarObj ℂ G)) f
  let hk : Continuous k :=
    CrossedProduct.continuous_coefficientLinearMap f.toHom.toNonUnitalAlgHom f.norm_le
  have h := congrArg (fun g => reducedRationalWittMap g (F0SuspensionEquiv m X a))
    (reparametrizeC0_postcompose (realOpenCubeHomeomorph m) k hk)
  simpa only [F0EuclideanSuspensionEquiv, AddEquiv.trans_apply, F0SuspensionEquiv_natural,
    reducedRationalWittEquiv_apply, reducedRationalWittMap_comp, AddMonoidHom.comp_apply] using h

end Novikov.KK
