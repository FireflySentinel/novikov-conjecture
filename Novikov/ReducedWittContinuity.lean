module

public import NovikovDefinitions.Banach

public import Novikov.WittEquiv
public import Novikov.WittContinuity
public import Novikov.BanachUnitizationStar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.NonUnitalSubalgebra

@[expose] public section

noncomputable section

namespace Novikov

open WithLp

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A] [ContinuousStar A]
  [CompleteSpace A]

abbrev BanachUnitization (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℂ A] :=
  WithLp 1 (Unitization ℂ A)

instance : ContinuousStar (BanachUnitization A) where
  continuous_star := by
    let e : BanachUnitization A ≃ₜ ℂ × A :=
      (WithLp.uniformEquiv_unitization_addEquiv_prod ℂ A).toHomeomorph.trans
        (WithLp.homeomorphProd 1 ℂ A)
    change Continuous (fun x : BanachUnitization A => e.symm (star (e x).1, star (e x).2))
    exact e.symm.continuous.comp
      (((continuous_star.comp continuous_fst).prodMk (continuous_star.comp continuous_snd)).comp e.continuous)

def banachUnitizationEquiv : BanachUnitization A ≃⋆+* Unitization ℂ A where
  toEquiv := WithLp.equiv 1 (Unitization ℂ A)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_star' _ := rfl

def banachUnitizationSnd : BanachUnitization A →+ A where
  toFun x := (WithLp.ofLp x).snd
  map_zero' := rfl
  map_add' _ _ := rfl

omit [StarRing A] [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] in
theorem continuous_banachUnitizationSnd : Continuous (banachUnitizationSnd (A := A)) :=
  AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by
    change ‖(WithLp.ofLp x).snd‖ ≤ 1 * ‖x‖
    rw [one_mul, WithLp.unitization_norm_def]
    exact le_add_of_nonneg_left (norm_nonneg _))

def unitizedStage (S : NonUnitalStarSubalgebra ℂ A) : StarSubalgebra ℝ (BanachUnitization A) where
  carrier := {x | (WithLp.ofLp x).snd ∈ S}
  zero_mem' := S.zero_mem
  one_mem' := S.zero_mem
  add_mem' := fun ha hb => S.add_mem ha hb
  mul_mem' := by
    intro a b ha hb
    exact S.add_mem (S.add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)) (S.mul_mem ha hb)
  algebraMap_mem' _ := S.zero_mem
  star_mem' := fun ha => S.star_mem' ha

omit [ContinuousStar A] [CompleteSpace A] in
theorem unitizedStage_closed (S : NonUnitalStarSubalgebra ℂ A) (hS : IsClosed (S : Set A)) :
    IsClosed (unitizedStage S : Set (BanachUnitization A)) :=
  hS.preimage continuous_banachUnitizationSnd

omit [ContinuousStar A] [CompleteSpace A] in
theorem unitizedStage_mono {S T : NonUnitalStarSubalgebra ℂ A} (h : S ≤ T) :
    unitizedStage S ≤ unitizedStage T :=
  fun _ hp => h hp

def unitizedStageEquiv (S : NonUnitalStarSubalgebra ℂ A) :
    Unitization ℂ S ≃⋆+* unitizedStage S where
  toFun x := ⟨WithLp.toLp 1 (Unitization.mk (x.fst, x.snd.val)), x.snd.property⟩
  invFun x := Unitization.mk ((WithLp.ofLp x.val).fst, ⟨(WithLp.ofLp x.val).snd, x.property⟩)
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_star' _ := Subtype.ext rfl

variable {I : Type*} [Nonempty I] (S : I → NonUnitalStarSubalgebra ℂ A)

omit [ContinuousStar A] [CompleteSpace A] [Nonempty I] in
theorem directed_unitizedStage (hD : Directed (· ≤ ·) S) :
    Directed (· ≤ ·) (fun i => unitizedStage (S i)) := by
  intro i j
  obtain ⟨k, hik, hjk⟩ := hD i j
  exact ⟨k, unitizedStage_mono hik, unitizedStage_mono hjk⟩

omit [ContinuousStar A] [CompleteSpace A] [Nonempty I] in
theorem dense_unitizedStage (hDense : Dense (⋃ i, (S i : Set A))) :
    Dense (⋃ i, (unitizedStage (S i) : Set (BanachUnitization A))) := by
  apply Metric.dense_iff.mpr
  intro x ε hε
  obtain ⟨a, ha, hd⟩ := hDense.exists_dist_lt (WithLp.ofLp x).snd hε
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  let y : BanachUnitization A := WithLp.toLp 1 (Unitization.mk ((WithLp.ofLp x).fst, a))
  refine ⟨y, ?_, Set.mem_iUnion.mpr ⟨i, hi⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, WithLp.unitization_norm_def]
  change ‖(WithLp.ofLp x).fst - (WithLp.ofLp x).fst‖ + ‖(WithLp.ofLp x).snd - a‖ < ε
  simpa [dist_eq_norm] using hd

omit [ContinuousStar A] [CompleteSpace A] [Nonempty I] in
theorem unitizedStage_inclusion_comp (i : I) :
    (stageInclusion (fun j => unitizedStage (S j)) i).comp (unitizedStageEquiv (S i)).toNonUnitalStarRingHom =
      (banachUnitizationEquiv (A := A)).symm.toNonUnitalStarRingHom.comp
        (unitizationStarMap (nonUnitalStageInclusion S i)) := by
  apply NonUnitalStarRingHom.ext
  intro x
  induction x using Unitization.ind with
  | inl_add_inr r a =>
    change WithLp.toLp 1 _ = WithLp.toLp 1
      (Unitization.starMap (nonUnitalStageInclusion S i) (Unitization.inl r + Unitization.inr a))
    rw [map_add, Unitization.starMap_inl, Unitization.starMap_inr, Unitization.algebraMap_eq_inl]
    rfl

theorem ReducedRationalWitt.exists_stage_lift
    (hD : Directed (· ≤ ·) S) (hDense : Dense (⋃ i, (S i : Set A)))
    (hClosed : ∀ i, IsClosed (S i : Set A)) (x : ReducedRationalWitt A) :
    ∃ (i : I) (y : ReducedRationalWitt (S i)),
      reducedRationalWittMap (nonUnitalStageInclusion S i) y = x := by
  let T := fun i => unitizedStage (S i)
  let e : Unitization ℂ A ≃⋆+* BanachUnitization A := (banachUnitizationEquiv (A := A)).symm
  obtain ⟨i, z, hz⟩ := RationalWitt.exists_stage_lift T (directed_unitizedStage S hD)
    (dense_unitizedStage S hDense) (fun i => unitizedStage_closed (S i) (hClosed i))
    (rationalWittEquiv e x.val)
  let y := rationalWittEquiv (unitizedStageEquiv (S i)).symm z
  have hmap : RationalWitt.map (unitizationStarMap (nonUnitalStageInclusion S i)) y = x.val := by
    have hh : RationalWitt.map (stageInclusion T i) z =
      RationalWitt.map e.toNonUnitalStarRingHom x.val := hz
    have hh' : RationalWitt.map (stageInclusion T i)
        (RationalWitt.map (unitizedStageEquiv (S i)).toNonUnitalStarRingHom y) =
          RationalWitt.map e.toNonUnitalStarRingHom x.val := by
      rw [show RationalWitt.map (unitizedStageEquiv (S i)).toNonUnitalStarRingHom y = z from
        RationalWitt.map_inverse (unitizedStageEquiv (S i)).symm z]
      exact hh
    rw [← LinearMap.comp_apply, ← RationalWitt.map_comp, unitizedStage_inclusion_comp,
      RationalWitt.map_comp, LinearMap.comp_apply] at hh'
    have h' := congrArg (RationalWitt.map e.symm.toNonUnitalStarRingHom) hh'
    change RationalWitt.map e.symm.toNonUnitalStarRingHom
      (RationalWitt.map e.toNonUnitalStarRingHom (RationalWitt.map (unitizationStarMap (nonUnitalStageInclusion S i)) y)) =
        RationalWitt.map e.symm.toNonUnitalStarRingHom (RationalWitt.map e.toNonUnitalStarRingHom x.val) at h'
    rwa [RationalWitt.map_inverse, RationalWitt.map_inverse] at h'
  have hy : y ∈ (RationalWitt.map (augmentation (S i))).ker := by
    apply LinearMap.mem_ker.mpr
    rw [← augmentation_unitizationStarMap (nonUnitalStageInclusion S i),
      RationalWitt.map_comp, LinearMap.comp_apply, hmap]
    exact LinearMap.mem_ker.mp x.property
  exact ⟨i, ⟨y, hy⟩, Subtype.ext hmap⟩

end Novikov
