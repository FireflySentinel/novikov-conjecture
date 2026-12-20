module

public import Novikov.Vanishing
public import Novikov.ReducedWittContinuity

@[expose] public section

noncomputable section

namespace Bost.CrossedProduct

open Novikov

variable {G A : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def subgroupStarInclusion (H : Subgroup G) : CrossedProduct (α.restrict H.subtype) →⋆ₙₐ[ℂ] CrossedProduct α where
  __ := extendStarHom α H.subtype Subtype.val_injective
  map_smul' c a := extend_smul H.subtype Subtype.val_injective c a

def subgroupStarSupport (H : Subgroup G) : NonUnitalStarSubalgebra ℂ (CrossedProduct α) :=
  (subgroupStarInclusion α H).range

omit [StarModule ℂ A] in
theorem mem_subgroupStarSupport (H : Subgroup G) (a : CrossedProduct α) :
    a ∈ subgroupStarSupport α H ↔ ∀ g, g ∉ H → a g = 0 := by
  rw [subgroupStarSupport, NonUnitalStarAlgHom.mem_range]
  constructor
  · rintro ⟨b, rfl⟩ g hg
    exact extend_apply_of_notMem H.subtype Subtype.val_injective b (fun ⟨h, hh⟩ => hg (hh ▸ h.property))
  · intro h
    exact ⟨subgroupEntry α H a, extend_subgroupEntry α H a h⟩

omit [StarModule ℂ A] in
theorem subgroupStarSupport_mono {H K : Subgroup G} (h : H ≤ K) : subgroupStarSupport α H ≤ subgroupStarSupport α K := by
  intro a ha
  rw [mem_subgroupStarSupport] at ha ⊢
  exact fun g hg => ha g (fun hg' => hg (h hg'))

omit [StarModule ℂ A] in
theorem subgroupStarSupport_closed (H : Subgroup G) : IsClosed (subgroupStarSupport α H : Set (CrossedProduct α)) := by
  have he : (subgroupStarSupport α H : Set (CrossedProduct α)) = ⋂ (g : G) (_ : g ∉ H), {a | a g = 0} := by
    ext a
    exact (mem_subgroupStarSupport α H a).trans (by simp)
  rw [he]
  exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (continuous_eval g) continuous_const

def subgroupStarSupportEquiv (H : Subgroup G) : CrossedProduct (α.restrict H.subtype) ≃⋆ₐ[ℂ] subgroupStarSupport α H :=
  StarAlgEquiv.ofInjective' (subgroupStarInclusion α H) (isometry_extend H.subtype Subtype.val_injective).injective

abbrev FGSubgroup (G : Type*) [Group G] := {H : Subgroup G // H.FG}

instance : Nonempty (FGSubgroup G) := ⟨⟨⊥, Subgroup.FG.bot⟩⟩

omit [StarModule ℂ A] in
theorem directed_fgStarSupports : Directed (· ≤ ·) (fun H : FGSubgroup G => subgroupStarSupport α H.val) := by
  intro H K
  exact ⟨⟨H.val ⊔ K.val, H.property.sup K.property⟩, subgroupStarSupport_mono α le_sup_left,
    subgroupStarSupport_mono α le_sup_right⟩

omit [StarModule ℂ A] in
theorem dense_fgStarSupports : Dense (⋃ H : FGSubgroup G, (subgroupStarSupport α H.val : Set (CrossedProduct α))) := by
  apply Metric.dense_iff.mpr
  intro a ε hε
  obtain ⟨H,hH,b,hb⟩ := exists_finitelyGeneratedSubgroup_approx α a ε hε
  exact ⟨extend H.subtype Subtype.val_injective b, hb,
    Set.mem_iUnion.mpr ⟨⟨H,hH⟩, NonUnitalStarAlgHom.mem_range_self _ b⟩⟩

theorem reducedRationalWitt_vanishes_of_fg_subgroups
    (h : ∀ H : Subgroup G, H.FG → Subsingleton (ReducedRationalWitt (CrossedProduct (α.restrict H.subtype)))) :
    Subsingleton (ReducedRationalWitt (CrossedProduct α)) := by
  let S := fun H : FGSubgroup G => subgroupStarSupport α H.val
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨H,y,hy⟩ := ReducedRationalWitt.exists_stage_lift S (directed_fgStarSupports α)
    (dense_fgStarSupports α) (fun H => subgroupStarSupport_closed α H.val) x
  let e := reducedRationalWittEquiv (subgroupStarSupportEquiv α H.val)
  let := h H.val H.property
  have hy0 : y = 0 := e.symm.injective (Subsingleton.elim _ _)
  rwa [hy0, map_zero, eq_comm] at hy

end Bost.CrossedProduct

namespace Bost.CrossedProduct

variable {G H A : Type*} [Group G] [Group H] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def domainStarEquiv (f : H ≃* G) : CrossedProduct (α.restrict f.toMonoidHom) ≃⋆ₐ[ℂ] CrossedProduct α := by
  let g : CrossedProduct (α.restrict f.toMonoidHom) →⋆ₙₐ[ℂ] CrossedProduct α :=
    { extendStarHom α f.toMonoidHom f.injective with
      map_smul' := extend_smul f.toMonoidHom f.injective }
  refine StarAlgEquiv.ofBijective g ⟨(isometry_extend f.toMonoidHom f.injective).injective,?_⟩
  intro b
  let a : CrossedProduct (α.restrict f.toMonoidHom) :=
    mk (fun h => b (f h)) (b.summable_norm.comp_injective f.injective)
  refine ⟨a,?_⟩
  ext j
  obtain ⟨h,rfl⟩ := f.surjective j
  exact extend_apply f.toMonoidHom f.injective a h

omit [StarModule ℂ A] in
theorem domainStarEquiv_isometry (f : H ≃* G) : Isometry (domainStarEquiv α f) :=
  isometry_extend f.toMonoidHom f.injective

end Bost.CrossedProduct
