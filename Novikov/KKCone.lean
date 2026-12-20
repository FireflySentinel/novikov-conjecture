module

public import Novikov.KKExactness
public import Novikov.KKPullbackWitt
public import Bost.MeyerNest.KKCone.Exact

@[expose] public section

noncomputable section

open Bost Bost.KK Bost.MeyerNest CategoryTheory unitInterval

namespace Novikov.KK

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)

local notation "CObj" => KKCone.obj f
local notation "DObj" => KKCone.obj (EquivHom.id Y)
local notation "proj" => KKCone.proj f
local notation "eval" => KKCone.proj (EquivHom.id Y)

def conePathHom : EquivHom CObj DObj where
  toHom := {
    toFun := fun a=>⟨(f.toHom a.val.1,a.val.2),a.property.1,a.property.2⟩
    map_zero' := Subtype.ext (Prod.ext (map_zero f.toHom) rfl)
    map_add' _ _ := Subtype.ext (Prod.ext (map_add f.toHom _ _) rfl)
    map_mul' _ _ := Subtype.ext (Prod.ext (map_mul f.toHom _ _) rfl)
    map_smul' _ _ := Subtype.ext (Prod.ext (map_smul f.toHom _ _) rfl)
    map_star' _ := Subtype.ext (Prod.ext (map_star f.toHom _) rfl) }
  equivariant k a := Subtype.ext (Prod.ext (f.equivariant k a.val.1) rfl)

theorem coneProj_surjective : Function.Surjective (proj).toHom := by
  intro a
  let p : C(I,Y.alg.carrier) := ⟨fun t=> (t.val : ℝ) • f.toHom a,continuous_subtype_val.smul continuous_const⟩
  exact ⟨⟨(a,p),by change (0:ℝ) • f.toHom a=0; simp,by change (1:ℝ) • f.toHom a=f.toHom a; simp⟩,rfl⟩

local notation "P" => pullbackAlgebra (crossedMap f) (crossedMap eval)

def coneCrossedTo (a : representative (CObj : StarObj ℂ G)) : P :=
  ⟨(crossedMap proj a,crossedMap (conePathHom f) a),by
    apply CrossedProduct.ext
    intro k
    rfl⟩

def coneCrossedFrom (b : P) : representative (CObj : StarObj ℂ G) :=
  CrossedProduct.mk (fun k=>⟨(b.val.1 k,(b.val.2 k).val.2),(b.val.2 k).property.1,
    (b.val.2 k).property.2.trans
      (congrArg (fun a : representative (Y : StarObj ℂ G)=>a k) b.property).symm⟩)
    ((b.val.1.summable_norm.add b.val.2.summable_norm).of_nonneg_of_le
      (fun _=>norm_nonneg _) (fun k=>by
        change max ‖b.val.1 k‖ ‖(b.val.2 k).val.2‖ ≤ ‖b.val.1 k‖+‖b.val.2 k‖
        exact max_le (le_add_of_nonneg_right (norm_nonneg _))
          ((norm_snd_le (b.val.2 k).val).trans (le_add_of_nonneg_left (norm_nonneg _)))))

def coneCrossedEquiv : representative (CObj : StarObj ℂ G) ≃⋆ₐ[ℂ] P where
  toFun := coneCrossedTo f
  invFun := coneCrossedFrom f
  left_inv a := by apply CrossedProduct.ext; intro k; exact Subtype.ext (Prod.ext rfl rfl)
  right_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · apply CrossedProduct.ext
      intro k
      rfl
    · apply CrossedProduct.ext
      intro k
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun a : representative (Y : StarObj ℂ G)=>a k) b.property
      · rfl
  map_add' a b := Subtype.ext (Prod.ext (map_add (crossedMap proj) _ _)
    (map_add (crossedMap (conePathHom f)) _ _))
  map_mul' a b := Subtype.ext (Prod.ext (map_mul (crossedMap proj) _ _)
    (map_mul (crossedMap (conePathHom f)) _ _))
  map_smul' c a := Subtype.ext (Prod.ext (map_smul (crossedMap proj) _ _)
    (map_smul (crossedMap (conePathHom f)) _ _))
  map_star' a := Subtype.ext (Prod.ext (map_star (crossedMap proj) _)
    (map_star (crossedMap (conePathHom f)) _))

theorem coneCrossedEquiv_proj :
    (pullbackFst (crossedMap f) (crossedMap eval)).comp (coneCrossedEquiv f).toNonUnitalStarAlgHom =
      crossedMap proj := rfl

theorem reduced_cone_exact [Subsingleton (ReducedRationalWitt (representative (DObj : StarObj ℂ G)))]
    (x : ReducedRationalWitt (representative (X : StarObj ℂ G))) :
    reducedRationalWittMap (crossedMap f) x=0 ↔ ∃ y,
      reducedRationalWittMap (crossedMap proj) y=x := by
  have he := reduced_pullback_exact (crossedMap f) (crossedMap eval)
    (crossedMap_surjective eval (coneProj_surjective (EquivHom.id Y))) x
  constructor
  · intro hx
    obtain ⟨w,hw⟩ := he.mp hx
    obtain ⟨y,rfl⟩ := (reducedRationalWittEquiv (coneCrossedEquiv f)).surjective w
    refine ⟨y,?_⟩
    change reducedRationalWittMap (pullbackFst (crossedMap f) (crossedMap eval))
      (reducedRationalWittMap (coneCrossedEquiv f).toNonUnitalStarAlgHom y)=x at hw
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,coneCrossedEquiv_proj] at hw
    exact hw
  · rintro ⟨y,hy⟩
    apply he.mpr
    refine ⟨reducedRationalWittEquiv (coneCrossedEquiv f) y,?_⟩
    change reducedRationalWittMap (pullbackFst (crossedMap f) (crossedMap eval))
      (reducedRationalWittMap (coneCrossedEquiv f).toNonUnitalStarAlgHom y)=x
    rw [← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,coneCrossedEquiv_proj,hy]

theorem reduced_cone_exact_left
    (x : ReducedRationalWitt (representative (CObj : StarObj ℂ G))) :
    reducedRationalWittMap (crossedMap proj) x=0 ↔ ∃ y,
      reducedRationalWittMap (crossedMap (KKCone.incl f)) y=x := by
  apply F0_exact_middle («I»:=(Y.susp : StarObj ℂ G)) (E:=(CObj : StarObj ℂ G))
    (Q:=(X : StarObj ℂ G)) (KKCone.incl f) proj
  · exact Bost.MeyerNest.Cone.incl_injective (KKCone.hom f)
  · intro a
    constructor
    · exact Bost.MeyerNest.Cone.exists_incl (KKCone.hom f) a
    · rintro ⟨b,rfl⟩
      rfl
  · exact coneProj_surjective f

end Novikov.KK
