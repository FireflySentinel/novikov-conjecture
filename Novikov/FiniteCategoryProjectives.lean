module

public import Novikov.ProjectiveAdjointMap
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical TensorProduct

namespace Novikov.FiniteCategoryProjectives

universe v

variable {C : Type} [Category.{v} C] [Preadditive C] [Fintype C]
variable (d : AdditiveAdjoint C)

abbrev generator (C : Type) [Category.{v} C] [Preadditive C] [Fintype C] : Mat_ C := ⟨C,id⟩

def GeneratorRing (_ : AdditiveAdjoint C) : Type v := End (generator C)

instance : Ring (GeneratorRing d) := inferInstanceAs (Ring (End (generator C)))

def generatorHom (a : GeneratorRing d) : generator C ⟶ generator C := (show End (generator C) from a).asHom

def ofGeneratorHom (a : generator C ⟶ generator C) : GeneratorRing d := End.of a

@[simp] theorem generatorHom_of (a : generator C ⟶ generator C) : generatorHom d (ofGeneratorHom d a)=a := rfl

@[simp] theorem ofGeneratorHom_hom (a : GeneratorRing d) : ofGeneratorHom d (generatorHom d a)=a := rfl

instance : StarRing (GeneratorRing d) where
  star a := ofGeneratorHom d (d.matrixAdjoint (generatorHom d a))
  star_involutive a := by
    change ofGeneratorHom d (d.matrixAdjoint (d.matrixAdjoint (generatorHom d a)))=a
    rw [AdditiveAdjoint.matrixAdjoint_adj,ofGeneratorHom_hom]
  star_mul a b := by
    change ofGeneratorHom d (d.matrixAdjoint (generatorHom d b≫generatorHom d a)) =
      ofGeneratorHom d (d.matrixAdjoint (generatorHom d a)≫d.matrixAdjoint (generatorHom d b))
    rw [AdditiveAdjoint.matrixAdjoint_comp]
  star_add a b := by
    change ofGeneratorHom d (d.matrixAdjoint (generatorHom d a+generatorHom d b)) =
      ofGeneratorHom d (d.matrixAdjoint (generatorHom d a)+d.matrixAdjoint (generatorHom d b))
    exact congrArg (ofGeneratorHom d) (map_add (d.matrixAdjointData.adj _ _) _ _)

abbrev pointObj (x : C) : Mat_ C := ⟨PUnit,fun _ => x⟩

def pointMap {x y : C} (f : x ⟶ y) : pointObj x ⟶ pointObj y := fun _ _ => f

def pointInclusion (x : C) : pointObj x ⟶ generator C := fun _ i =>
  if h : x=i then eqToHom h else 0

def pointProjection (x : C) : generator C ⟶ pointObj x := fun i _ =>
  if h : i=x then eqToHom h else 0

theorem pointInclusion_adjoint (x : C) : d.matrixAdjoint (pointInclusion x) = pointProjection x := by
  apply Mat_.hom_ext
  intro i j
  change d.adj x i (if h : x=i then eqToHom h else 0) = (if h : i=x then eqToHom h else 0)
  by_cases h : x=i
  · subst i
    simp only [dite_eq_left rfl,eqToHom_refl,d.adj_id]
  · rw [dite_eq_right h,dite_eq_right (Ne.symm h),map_zero]

theorem pointInclusion_projection (x : C) : pointInclusion x ≫ pointProjection x = 𝟙 (pointObj x) := by
  apply Mat_.hom_ext
  intro i j
  have h : i=j := Subsingleton.elim _ _
  subst j
  rw [Mat_.comp_apply,Mat_.id_apply_self]
  rw [Finset.sum_eq_single x]
  · simp [pointInclusion,pointProjection]
  · intro b _ hb
    simp [pointInclusion,pointProjection,Ne.symm hb, hb]
  · simp

def corner (x y : C) (f : x ⟶ y) : GeneratorRing d :=
  ofGeneratorHom d (pointProjection x ≫ pointMap f ≫ pointInclusion y)

theorem corner_entry (x y : C) (f : x ⟶ y) : generatorHom d (corner d x y f) x y=f := by
  simp [corner,pointProjection,pointMap,pointInclusion,Mat_.comp_apply]

theorem corner_entry_zero (x y i j : C) (f : x ⟶ y) (h : i≠x ∨ j≠y) :
    generatorHom d (corner d x y f) i j=0 := by
  rcases h with hi|hj
  · simp [corner,pointProjection,hi,Mat_.comp_apply]
  · simp [corner,pointInclusion,Ne.symm hj,Mat_.comp_apply]

theorem corner_zero (x y : C) : corner d x y 0=0 := by
  change ofGeneratorHom d (pointProjection x≫pointMap (0 : x ⟶ y)≫pointInclusion y)=ofGeneratorHom d 0
  congr 1
  have h : pointMap (0 : x ⟶ y)=0 := rfl
  rw [h,← Category.assoc,comp_zero,zero_comp]

theorem corner_add (x y : C) (f g : x ⟶ y) : corner d x y (f+g)=corner d x y f+corner d x y g := by
  change ofGeneratorHom d (pointProjection x≫pointMap (f+g)≫pointInclusion y)=
    ofGeneratorHom d (pointProjection x≫pointMap f≫pointInclusion y+pointProjection x≫pointMap g≫pointInclusion y)
  congr 1
  have h : pointMap (f+g)=pointMap f+pointMap g := rfl
  rw [h,← Category.assoc,comp_add,add_comp]
  simp only [Category.assoc]

theorem corner_mul (x y z : C) (f : x ⟶ y) (g : y ⟶ z) :
    corner d x z (f≫g)=corner d y z g * corner d x y f := by
  change ofGeneratorHom d (pointProjection x≫pointMap (f≫g)≫pointInclusion z)=
    ofGeneratorHom d ((pointProjection x≫pointMap f≫pointInclusion y)≫pointProjection y≫pointMap g≫pointInclusion z)
  congr 1
  have h : pointMap (f≫g)=pointMap f≫pointMap g := by
    apply Mat_.hom_ext
    intro i j
    simp [pointMap,Mat_.comp_apply]
  rw [h]
  simp only [Category.assoc]
  rw [← Category.assoc (pointInclusion y),pointInclusion_projection,Category.id_comp]

theorem corner_star (x y : C) (f : x ⟶ y) :
    corner d y x (d.adj x y f)=star (corner d x y f) := by
  change ofGeneratorHom d (pointProjection y≫pointMap (d.adj x y f)≫pointInclusion x) =
    ofGeneratorHom d (d.matrixAdjoint (pointProjection x≫pointMap f≫pointInclusion y))
  congr 1
  have hx : d.matrixAdjoint (pointProjection x)=pointInclusion x := by
    rw [← pointInclusion_adjoint d x,AdditiveAdjoint.matrixAdjoint_adj]
  have h : d.matrixAdjoint (pointMap f)=pointMap (d.adj x y f) := rfl
  rw [AdditiveAdjoint.matrixAdjoint_comp,AdditiveAdjoint.matrixAdjoint_comp,hx,pointInclusion_adjoint,h,Category.assoc]

def cornerAddHom (x y : C) : (x ⟶ y) →+ GeneratorRing d where
  toFun := corner d x y
  map_zero' := corner_zero d x y
  map_add' := corner_add d x y

abbrev Free := Mat_ (SingleObj (GeneratorRing d))

abbrev padObj (X : Mat_ C) : Free d := ⟨X.ι,fun _ => SingleObj.star (GeneratorRing d)⟩

def padHom {X Y : Mat_ C} (f : X ⟶ Y) : padObj d X ⟶ padObj d Y :=
  fun i j => corner d (X.X i) (Y.X j) (f i j)

theorem padHom_comp {X Y Z : Mat_ C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    padHom d (f≫g)=padHom d f≫padHom d g := by
  apply Mat_.hom_ext
  intro i j
  change cornerAddHom d (X.X i) (Z.X j) (∑ k : Y.ι, f i k≫g k j) =
    ∑ k : Y.ι, corner d (Y.X k) (Z.X j) (g k j)*corner d (X.X i) (Y.X k) (f i k)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun k _ => corner_mul d _ _ _ (f i k) (g k j))

theorem padHom_adjoint {X Y : Mat_ C} (f : X ⟶ Y) :
    padHom d (d.matrixAdjoint f)=(singleObjAdjointData (GeneratorRing d)).matrixAdjoint (padHom d f) := by
  apply Mat_.hom_ext
  intro j i
  exact corner_star d _ _ (f i j)

abbrev flattenObj (X : Free d) : Mat_ C := ⟨X.ι × C,fun i => i.2⟩

def flattenHom {X Y : Free d} (f : X ⟶ Y) : flattenObj d X ⟶ flattenObj d Y :=
  fun i j => generatorHom d (f i.1 j.1) i.2 j.2

def generatorEntryAddHom (x z : C) : GeneratorRing d →+ (x ⟶ z) where
  toFun a := generatorHom d a x z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem flattenHom_comp {X Y Z : Free d} (f : X ⟶ Y) (g : Y ⟶ Z) :
    flattenHom d (f≫g)=flattenHom d f≫flattenHom d g := by
  apply Mat_.hom_ext
  rintro ⟨i,x⟩ ⟨j,z⟩
  let F (k : Y.ι) : GeneratorRing d := f i k
  let G (k : Y.ι) : GeneratorRing d := g k j
  change generatorHom d (∑ k : Y.ι, G k*F k) x z =
    ∑ t : Y.ι×C, generatorHom d (f i t.1) x t.2 ≫ generatorHom d (g t.1 j) t.2 z
  change generatorEntryAddHom d x z (∑ k : Y.ι, G k*F k) = _
  rw [map_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rfl

theorem flattenHom_adjoint {X Y : Free d} (f : X ⟶ Y) :
    flattenHom d ((singleObjAdjointData (GeneratorRing d)).matrixAdjoint f)=d.matrixAdjoint (flattenHom d f) := rfl

open ProjectiveLFunctor

def padAdjointMap : AdjointMap d.matrixAdjointData (singleObjAdjointData (GeneratorRing d)).matrixAdjointData where
  obj := padObj d
  map := {
    toFun := padHom d
    map_zero' := by apply Mat_.hom_ext; intro i j; exact corner_zero d _ _
    map_add' := by intro f g; apply Mat_.hom_ext; intro i j; exact corner_add d _ _ (f i j) (g i j) }
  map_comp := padHom_comp d
  map_adj := padHom_adjoint d

def flattenAdjointMap : AdjointMap (singleObjAdjointData (GeneratorRing d)).matrixAdjointData d.matrixAdjointData where
  obj := flattenObj d
  map := { toFun := flattenHom d, map_zero' := rfl, map_add' := fun _ _ => rfl }
  map_comp := flattenHom_comp d
  map_adj := flattenHom_adjoint d

def padFlattenInclusion (X : Mat_ C) : X ⟶ flattenObj d (padObj d X) := fun i j =>
  if h : i=j.1 ∧ X.X i=j.2 then eqToHom h.2 else 0

theorem padFlattenInclusion_same (X : Mat_ C) (i : X.ι) :
    (padFlattenInclusion d X) i (i,X.X i)=𝟙 (X.X i) := by
  change dite (i=i ∧ X.X i=X.X i) _ _ = _
  rw [dite_eq_left ⟨rfl,rfl⟩,eqToHom_refl]

theorem padFlattenInclusion_other (X : Mat_ C) (i j : X.ι) (x : C) (h : i≠j ∨ X.X i≠x) :
    (padFlattenInclusion d X) i (j,x)=0 := by
  unfold padFlattenInclusion
  exact dite_eq_right (fun e => h.elim (fun hi => hi e.1) (fun hx => hx e.2))

theorem padFlattenInclusion_isometric (X : Mat_ C) :
    padFlattenInclusion d X≫d.matrixAdjoint (padFlattenInclusion d X)=𝟙 X := by
  apply Mat_.hom_ext
  intro i j
  change (∑ k : X.ι×C, padFlattenInclusion d X i k ≫ d.adj (X.X j) k.2 (padFlattenInclusion d X j k)) = (𝟙 X) i j
  rw [Finset.sum_eq_single (i,X.X i)]
  · rw [padFlattenInclusion_same]
    by_cases e : i=j
    · subst j
      rw [padFlattenInclusion_same,d.adj_id,Category.id_comp,Mat_.id_apply_self]
    · rw [padFlattenInclusion_other d X j i _ (.inl (Ne.symm e)),map_zero,comp_zero,Mat_.id_apply_of_ne _ _ _ e]
  · rintro ⟨k,x⟩ _ h
    have e : i≠k ∨ X.X i≠x := by
      by_cases e : i=k
      · subst k
        exact Or.inr (fun ex => h (Prod.ext rfl ex.symm))
      · exact Or.inl e
    rw [padFlattenInclusion_other d X i k x e,zero_comp]
  · simp

theorem padFlattenInclusion_compresses {X Y : Mat_ C} (f : X ⟶ Y) :
    d.matrixAdjoint (padFlattenInclusion d X)≫f≫padFlattenInclusion d Y=flattenHom d (padHom d f) := by
  apply Mat_.hom_ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  change (∑ k : X.ι, d.adj (X.X k) x (padFlattenInclusion d X k (i,x)) ≫
    ∑ l : Y.ι, f k l≫padFlattenInclusion d Y l (j,y)) =
      generatorHom d (corner d (X.X i) (Y.X j) (f i j)) x y
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases ex : x=X.X i
      · subst x
        by_cases ey : y=Y.X j
        · subst y
          rw [padFlattenInclusion_same,padFlattenInclusion_same,d.adj_id,Category.id_comp,Category.comp_id,corner_entry]
        · rw [padFlattenInclusion_other d Y j j _ (.inr (Ne.symm ey)),comp_zero,comp_zero,corner_entry_zero d _ _ _ _ _ (.inr ey)]
      · rw [padFlattenInclusion_other d X i i _ (.inr (Ne.symm ex)),map_zero,zero_comp,corner_entry_zero d _ _ _ _ _ (.inl ex)]
    · intro l _ hl
      rw [padFlattenInclusion_other d Y l j y (.inl hl),comp_zero]
    · simp
  · intro k _ hk
    rw [padFlattenInclusion_other d X k i x (.inl hk),map_zero,zero_comp]
  · simp

def padFlattenUnitaryInclusion : ((padAdjointMap d).comp (flattenAdjointMap d)).UnitaryInclusion where
  inclusion := padFlattenInclusion d
  isometric := padFlattenInclusion_isometric d
  compresses := padFlattenInclusion_compresses d

def generatorProjection (x : C) : GeneratorRing d := corner d x x (𝟙 x)

theorem generatorProjection_star (x : C) : star (generatorProjection d x)=generatorProjection d x := by
  unfold generatorProjection
  rw [← corner_star,d.adj_id]

theorem generatorProjection_sq (x : C) : generatorProjection d x*generatorProjection d x=generatorProjection d x := by
  unfold generatorProjection
  rw [← corner_mul,Category.id_comp]

theorem generatorProjection_sum : ∑ x : C, generatorProjection d x=1 := by
  apply (Function.LeftInverse.injective (ofGeneratorHom_hom d))
  apply Mat_.hom_ext
  intro i j
  change generatorEntryAddHom d i j (∑ x : C, generatorProjection d x) = (𝟙 (generator C)) i j
  rw [map_sum,Finset.sum_eq_single i]
  · change generatorHom d (corner d i i (𝟙 i)) i j = _
    by_cases h : i=j
    · subst j
      rw [corner_entry,Mat_.id_apply_self]
      rfl
    · rw [corner_entry_zero d _ _ _ _ _ (.inr (Ne.symm h)),Mat_.id_apply_of_ne _ _ _ h]
  · intro x _ hx
    exact corner_entry_zero d _ _ _ _ _ (.inl (Ne.symm hx))
  · simp

omit [Fintype C] in
theorem pointMap_id (x : C) : pointMap (𝟙 x)=𝟙 (pointObj x) := by
  apply Mat_.hom_ext
  intro i j
  have h : i=j := Subsingleton.elim _ _
  subst j
  exact (Mat_.id_apply_self (pointObj x) i).symm

theorem pointEntryMap (x y : C) (a : GeneratorRing d) :
    pointInclusion x≫generatorHom d a≫pointProjection y = pointMap (generatorHom d a x y) := by
  apply Mat_.hom_ext
  intro i j
  change (∑ k : C, pointInclusion x i k ≫ ∑ l : C, generatorHom d a k l≫pointProjection y l j) = generatorHom d a x y
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y]
    · simp [pointInclusion,pointProjection]
    · intro l _ hl
      simp [pointProjection,hl]
    · simp
  · intro k _ hk
    simp [pointInclusion,Ne.symm hk]
  · simp

theorem generatorProjection_compress (x y : C) (a : GeneratorRing d) :
    generatorProjection d y*a*generatorProjection d x=corner d x y (generatorHom d a x y) := by
  change ofGeneratorHom d ((pointProjection x≫pointMap (𝟙 x)≫pointInclusion x)≫
    generatorHom d a≫pointProjection y≫pointMap (𝟙 y)≫pointInclusion y) =
      ofGeneratorHom d (pointProjection x≫pointMap (generatorHom d a x y)≫pointInclusion y)
  congr 1
  rw [pointMap_id,pointMap_id]
  simp only [Category.id_comp]
  calc
    _ = pointProjection x≫(pointInclusion x≫generatorHom d a≫pointProjection y)≫pointInclusion y := by
      simp only [Category.assoc]
    _ = _ := by rw [pointEntryMap]

def flattenPadInclusion (X : Free d) : X ⟶ padObj d (flattenObj d X) := fun i j =>
  if i=j.1 then generatorProjection d j.2 else 0

theorem flattenPadInclusion_isometric (X : Free d) :
    flattenPadInclusion d X≫(singleObjAdjointData (GeneratorRing d)).matrixAdjoint (flattenPadInclusion d X)=𝟙 X := by
  apply Mat_.hom_ext
  intro i j
  change (∑ k : X.ι×C, star (if j=k.1 then generatorProjection d k.2 else 0) *
    (if i=k.1 then generatorProjection d k.2 else 0)) = (𝟙 X) i j
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · by_cases h : i=j
    · subst j
      simp only [ite_true,generatorProjection_star,generatorProjection_sq,generatorProjection_sum,Mat_.id_apply_self]
      rfl
    · simp [Ne.symm h,Mat_.id_apply_of_ne _ _ _ h]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem flattenPadInclusion_compresses {X Y : Free d} (f : X ⟶ Y) :
    (singleObjAdjointData (GeneratorRing d)).matrixAdjoint (flattenPadInclusion d X)≫f≫flattenPadInclusion d Y =
      padHom d (flattenHom d f) := by
  apply Mat_.hom_ext
  rintro ⟨i,x⟩ ⟨j,y⟩
  let a (k : X.ι) (l : Y.ι) : GeneratorRing d := f k l
  change (∑ k : X.ι, (∑ l : Y.ι, (if l=j then generatorProjection d y else 0)*a k l) *
    star (if k=i then generatorProjection d x else 0)) = corner d x y (generatorHom d (a i j) x y)
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [ite_true,generatorProjection_star]
      exact generatorProjection_compress d x y (a i j)
    · intro l _ hl
      simp [hl]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

def flattenPadUnitaryInclusion : ((flattenAdjointMap d).comp (padAdjointMap d)).UnitaryInclusion where
  inclusion := flattenPadInclusion d
  isometric := flattenPadInclusion_isometric d
  compresses := flattenPadInclusion_compresses d

def finiteCategoryProjectiveLEquiv (n : ℤ) :
    d.matrixAdjointData.ProjectiveSymmetricL n ≃+
      (singleObjAdjointData (GeneratorRing d)).matrixAdjointData.ProjectiveSymmetricL n where
  toFun := ProjectiveLFunctor.projectiveSymmetricLMap (padAdjointMap d).duality n
  invFun := ProjectiveLFunctor.projectiveSymmetricLMap (flattenAdjointMap d).duality n
  left_inv x := DFunLike.congr_fun ((padAdjointMap d).projectiveSymmetricLMap_comp_eq_id (flattenAdjointMap d)
    (padFlattenUnitaryInclusion d) n) x
  right_inv x := DFunLike.congr_fun ((flattenAdjointMap d).projectiveSymmetricLMap_comp_eq_id (padAdjointMap d)
    (flattenPadUnitaryInclusion d) n) x
  map_add' := map_add (ProjectiveLFunctor.projectiveSymmetricLMap (padAdjointMap d).duality n)

def finiteCategoryRationalProjectiveLEquiv (n : ℤ) :
    (ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL n) ≃ₗ[ℤ]
      (ℚ ⊗[ℤ] (singleObjAdjointData (GeneratorRing d)).matrixAdjointData.ProjectiveSymmetricL n) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (finiteCategoryProjectiveLEquiv d n).toIntLinearEquiv

end Novikov.FiniteCategoryProjectives
