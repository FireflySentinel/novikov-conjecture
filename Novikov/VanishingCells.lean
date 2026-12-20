module

public import Novikov.VanishingCellFiltration
public import Novikov.VanishingC0

@[expose] public section

noncomputable section

open Bost WithLp Set Filter Topology Metric
open scoped Classical Matrix Pointwise ZeroAtInfty

namespace Novikov.Cut

section Exactness

variable {B D : Type*} [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [StarModule ℂ B] [NonUnitalRing D] [StarRing D] [Module ℂ D]
  [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

private theorem reducedWitt_vanish_of_surjective (f : B →⋆ₙₐ[ℂ] D) (hf : Function.Surjective f)
    (hK : Subsingleton (ReducedRationalWitt (LTheory.nonUnitalKernel f)))
    (hD : Subsingleton (ReducedRationalWitt D)) : Subsingleton (ReducedRationalWitt B) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  have ha : reducedRationalWittMap f a = 0 := hD.elim _ _
  obtain ⟨b, hb⟩ := (LTheory.nonUnital_rational_kernel_exact f hf a).mp ha
  rw [← hb, show b = 0 from hK.elim _ _, map_zero]

end Exactness

section Matching

variable {G A ι : Type*} [Group G] [Fintype ι]
  [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]

def cellSuspensionEquivCube {m : ℕ} (z : ι→EFin G) (p : CellPattern m) :
    cellSuspension (α:=α) z p ≃⋆ₐ[ℂ] cubeVanishing (CellCoord p) (cellMatching (α:=α) p z) :=
  valuedVanishingEquiv (cellMatching (α:=α) p z) {x : Cube (CellCoord p) | ‖x.val‖=1}

theorem cellPositive_nonempty {m : ℕ} {p : CellPattern m} (hp : cellPositive p) : Nonempty (CellCoord p) :=
  let j := Classical.choose hp
  ⟨Sum.inl j⟩

def cellSuspensionEquivReal {m : ℕ} (z : ι→EFin G) (p : CellPattern m) (hp : cellPositive p) :
    cellSuspension (α:=α) z p ≃⋆ₐ[ℂ] onePointVanishing (CellCoord p→ℝ) (cellMatching (α:=α) p z) := by
  letI := cellPositive_nonempty hp
  exact (cellSuspensionEquivCube (α:=α) z p).trans (cubeRealSuspension (ι:=CellCoord p) (E:=cellMatching (α:=α) p z))

def cellSuspensionEquivC0 {m : ℕ} (z : ι→EFin G) (p : CellPattern m) (hp : cellPositive p) :
    cellSuspension (α:=α) z p ≃⋆ₐ[ℂ] C₀(CellCoord p→ℝ,cellMatching (α:=α) p z) :=
  (cellSuspensionEquivReal (α:=α) z p hp).trans
    (onePointVanishingEquivC0 (Y:=CellCoord p→ℝ) (E:=cellMatching (α:=α) p z))

local instance cellRealSuspensionAdd {m : ℕ} (z : ι → EFin G) (k : ℕ) :
    ∀ p : CutCell m k, Add (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z)) :=
  fun p => (NonUnitalStarSubalgebra.toNonUnitalRing
    (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z))).toAddCommGroup.toAdd

local instance cellRealSuspensionMul {m : ℕ} (z : ι → EFin G) (k : ℕ) :
    ∀ p : CutCell m k, Mul (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z)) :=
  fun p => (NonUnitalStarSubalgebra.toNonUnitalRing
    (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z))).toMul

local instance cellRealSuspensionSMul {m : ℕ} (z : ι → EFin G) (k : ℕ) :
    ∀ p : CutCell m k, SMul ℂ (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z)) :=
  fun p => (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z)).instModule.toSMul

local instance cellRealSuspensionStar {m : ℕ} (z : ι → EFin G) (k : ℕ) :
    ∀ p : CutCell m k, Star (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z)) :=
  fun p => StarMemClass.instStar (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z))

def cutSkeletonKernelEquivReal {m : ℕ} (z : ι→EFin G) (k : ℕ) :
    skeletonKernel (m:=m) (α:=α) z k ≃⋆ₐ[ℂ]
      (∀ p : CutCell m k, onePointVanishing (CellCoord p.val→ℝ) (cellMatching (α:=α) p.val z)) :=
  (cutSkeletonKernelEquiv (m:=m) (α:=α) z k).trans
    { toFun := fun a p=>cellSuspensionEquivReal (α:=α) z p.val p.property.1 (a p)
      invFun := fun a p=>(cellSuspensionEquivReal (α:=α) z p.val p.property.1).symm (a p)
      left_inv := fun _a=>funext fun p=>(cellSuspensionEquivReal (α:=α) z p.val p.property.1).symm_apply_apply _
      right_inv := fun _a=>funext fun p=>(cellSuspensionEquivReal (α:=α) z p.val p.property.1).apply_symm_apply _
      map_add' := fun a b=>funext fun p=>map_add (cellSuspensionEquivReal (α:=α) z p.val p.property.1) (a p) (b p)
      map_mul' := fun a b=>funext fun p=>map_mul (cellSuspensionEquivReal (α:=α) z p.val p.property.1) (a p) (b p)
      map_smul' := fun a b=>funext fun p=>map_smul (cellSuspensionEquivReal (α:=α) z p.val p.property.1) a (b p)
      map_star' := fun a=>funext fun p=>map_star (cellSuspensionEquivReal (α:=α) z p.val p.property.1) (a p) }

theorem cutSkeletonIdeal_zero_subsingleton {m : ℕ} (z : ι→EFin G) :
    Subsingleton (cutSkeletonIdeal (m:=m) (α:=α) z 0) := by
  constructor
  intro a b
  apply Subtype.ext
  apply ContinuousMap.ext
  intro s
  have hs : s.val∈cutZeroSet m := cutSkeleton_zero m ▸ s.property
  exact (a.property.2 s hs).trans (b.property.2 s hs).symm

private theorem cellSuspension_witt_vanishes {m : ℕ} (z : ι → EFin G) (p : CellPattern m)
    (hp : cellPositive p) (h : Subsingleton (ReducedRationalWitt
      (onePointVanishing (CellCoord p → ℝ) (cellMatching (α := α) p z)))) :
    Subsingleton (ReducedRationalWitt (cellSuspension (α := α) z p)) := by
  let := h
  let e := reducedRationalWittEquiv (A := cellSuspension (α := α) z p)
    (B := onePointVanishing (CellCoord p → ℝ) (cellMatching (α := α) p z))
    (cellSuspensionEquivReal (α := α) z p hp)
  exact e.injective.subsingleton

private theorem skeletonKernel_witt_vanishes {m : ℕ} (z : ι → EFin G) (k : ℕ)
    (h : ∀ p : CutCell m k, Subsingleton (ReducedRationalWitt
      (onePointVanishing (CellCoord p.val → ℝ) (cellMatching (α := α) p.val z)))) :
    Subsingleton (ReducedRationalWitt (skeletonKernel (m := m) (α := α) z k)) := by
  let := reducedWitt_pi_vanishes (fun p : CutCell m k => cellSuspension (α := α) z p.val)
    (fun p => cellSuspension_witt_vanishes (α := α) z p.val p.property.1 (h p))
  let e := reducedRationalWittEquiv (A := skeletonKernel (m := m) (α := α) z k)
    (B := ∀ p : CutCell m k, cellSuspension (α := α) z p.val)
    (cutSkeletonKernelEquiv (m := m) (α := α) z k)
  exact e.injective.subsingleton

theorem cutSkeletonIdeal_vanish_of_suspensions {m : ℕ} (z : ι→EFin G)
    (hv : ∀ k (p : CutCell m k), Subsingleton (ReducedRationalWitt
      (onePointVanishing (CellCoord p.val→ℝ) (cellMatching (α:=α) p.val z)))) :
    ∀ k, Subsingleton (ReducedRationalWitt (cutSkeletonIdeal (m:=m) (α:=α) z k)) := by
  intro k
  induction k with
  | zero =>
    let _ := cutSkeletonIdeal_zero_subsingleton (m:=m) (α:=α) z
    exact reducedWitt_subsingleton_of_subsingleton
  | succ k ih =>
    exact reducedWitt_vanish_of_surjective
      (B := cutSkeletonIdeal (m := m) (α := α) z (k + 1))
      (D := cutSkeletonIdeal (m := m) (α := α) z k)
      (skeletonRestrict (m := m) (α := α) z k) (skeletonRestrict_surjective (m := m) (α := α) z k)
      (skeletonKernel_witt_vanishes (m := m) (α := α) z k (hv k)) ih

def fullSkeletonInclusion (m : ℕ) : Sigma m→cutSkeleton m (2*m) := fun s=>⟨s,(cutSkeleton_full m).symm ▸ Set.mem_univ s⟩

theorem fullSkeletonInclusion_continuous (m : ℕ) : Continuous (fullSkeletonInclusion m) := continuous_id.subtype_mk _

def fullSkeletonIdealEquiv {m : ℕ} (z : ι→EFin G) :
    cutSkeletonIdeal (m:=m) (α:=α) z (2*m) ≃⋆ₐ[ℂ] matchingSectionIdeal α (cutLabels z) (cutZeroSet m) where
  toFun a := ⟨a.val.comp ⟨fullSkeletonInclusion m,fullSkeletonInclusion_continuous m⟩,
    ⟨fun s=>a.property.1 (fullSkeletonInclusion m s),fun s hs=>a.property.2 (fullSkeletonInclusion m s) hs⟩⟩
  invFun a := ⟨a.val.comp ⟨Subtype.val,continuous_subtype_val⟩,
    ⟨fun s=>a.property.1 s.val,fun s hs=>a.property.2 s.val hs⟩⟩
  left_inv _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl
  right_inv _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl
  map_add' _ _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl
  map_mul' _ _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl
  map_smul' _ _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl
  map_star' _ := by apply Subtype.ext; apply ContinuousMap.ext; intro x; rfl

theorem cutIdeal_vanish_of_suspensions {m : ℕ} (z : ι→EFin G)
    (hv : ∀ k (p : CutCell m k), Subsingleton (ReducedRationalWitt
      (onePointVanishing (CellCoord p.val→ℝ) (cellMatching (α:=α) p.val z)))) :
    Subsingleton (ReducedRationalWitt (matchingSectionIdeal α (cutLabels z) (cutZeroSet m))) := by
  let _ := cutSkeletonIdeal_vanish_of_suspensions (α:=α) z hv (2*m)
  exact (reducedRationalWittEquiv (fullSkeletonIdealEquiv (α:=α) z)).symm.injective.subsingleton

end Matching
end Novikov.Cut
