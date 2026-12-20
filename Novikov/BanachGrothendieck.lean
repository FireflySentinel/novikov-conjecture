module

public import Novikov.ProjectiveProduct

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

namespace Novikov.Banach

universe u v w

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [Preadditive C] [Preadditive D]

structure SplitSum (P Q X : C) where
  i : P ⟶ X
  j : Q ⟶ X
  p : X ⟶ P
  q : X ⟶ Q
  ip : i ≫ p=𝟙 P
  jq : j ≫ q=𝟙 Q
  iq : i ≫ q=0
  jp : j ≫ p=0
  total : p ≫ i + q ≫ j=𝟙 X

inductive SplitKZeroRelation (C : Type u) [Category.{v} C] [Preadditive C] :
    FreeAbelianGroup C → Prop
  | iso (P Q : C) (e : P ≅ Q) : SplitKZeroRelation C (FreeAbelianGroup.of P-FreeAbelianGroup.of Q)
  | sum (P Q X : C) (e : SplitSum P Q X) :
      SplitKZeroRelation C (FreeAbelianGroup.of X-FreeAbelianGroup.of P-FreeAbelianGroup.of Q)

def splitKZeroRelations (C : Type u) [Category.{v} C] [Preadditive C] :
    AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure {x | SplitKZeroRelation C x}

abbrev SplitKZero (C : Type u) [Category.{v} C] [Preadditive C] :=
  FreeAbelianGroup C ⧸ splitKZeroRelations C

def kZeroClass (P : C) : SplitKZero C :=
  QuotientAddGroup.mk' _ (FreeAbelianGroup.of P)

theorem kZeroClass_iso {P Q : C} (e : P ≅ Q) : kZeroClass P=kZeroClass Q := by
  apply sub_eq_zero.mp
  rw [kZeroClass,kZeroClass,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.iso P Q e))

theorem kZeroClass_sum {P Q X : C} (e : SplitSum P Q X) :
    kZeroClass X=kZeroClass P+kZeroClass Q := by
  apply sub_eq_zero.mp
  rw [← sub_sub,kZeroClass,kZeroClass,kZeroClass,← map_sub,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (.sum P Q X e))

theorem kZeroClass_hom_ext {V : Type*} [AddCommGroup V] {f g : SplitKZero C →+ V}
    (h : ∀ P, f (kZeroClass P)=g (kZeroClass P)) : f=g := by
  let q := QuotientAddGroup.mk' (splitKZeroRelations C)
  have heq : f.comp q=g.comp q := FreeAbelianGroup.lift_ext _ _ h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (splitKZeroRelations C) x
  exact DFunLike.congr_fun heq y

def splitKZeroLift {V : Type*} [AddCommGroup V] (f : C → V)
    (hIso : ∀ {P Q : C}, (P ≅ Q) → f P=f Q)
    (hSum : ∀ {P Q X : C}, SplitSum P Q X → f X=f P+f Q) : SplitKZero C →+ V :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift f) (by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    cases hx with
    | iso P Q e =>
      change (FreeAbelianGroup.lift f) _=0
      simp [hIso e]
    | sum P Q X e =>
      change (FreeAbelianGroup.lift f) _=0
      simp only [map_sub,FreeAbelianGroup.lift_apply_of,hSum e]
      abel)

theorem splitKZeroLift_class {V : Type*} [AddCommGroup V] (f : C → V)
    (hIso : ∀ {P Q : C}, (P ≅ Q) → f P=f Q)
    (hSum : ∀ {P Q X : C}, SplitSum P Q X → f X=f P+f Q) (P : C) :
    splitKZeroLift f hIso hSum (kZeroClass P)=f P :=
  FreeAbelianGroup.lift_apply_of _ _

def SplitSum.map {P Q X : C} (s : SplitSum P Q X) (F : C ⥤ D) [F.Additive] :
    SplitSum (F.obj P) (F.obj Q) (F.obj X) where
  i := F.map s.i
  j := F.map s.j
  p := F.map s.p
  q := F.map s.q
  ip := by rw [← F.map_comp,s.ip,F.map_id]
  jq := by rw [← F.map_comp,s.jq,F.map_id]
  iq := by rw [← F.map_comp,s.iq,F.map_zero]
  jp := by rw [← F.map_comp,s.jp,F.map_zero]
  total := by rw [← F.map_comp,← F.map_comp,← F.map_add,s.total,F.map_id]

def splitKZeroMap (F : C ⥤ D) [F.Additive] : SplitKZero C →+ SplitKZero D :=
  splitKZeroLift (fun P => kZeroClass (F.obj P)) (fun e => kZeroClass_iso (F.mapIso e))
    (fun e => kZeroClass_sum (e.map F))

@[simp] theorem splitKZeroMap_class (F : C ⥤ D) [F.Additive] (P : C) :
    splitKZeroMap F (kZeroClass P)=kZeroClass (F.obj P) :=
  splitKZeroLift_class (fun X => kZeroClass (F.obj X)) (fun e => kZeroClass_iso (F.mapIso e))
    (fun e => kZeroClass_sum (e.map F)) P

variable (d : AdditiveAdjoint C)

def SplitSum.projectiveDual {P Q X : Karoubi C} (e : SplitSum P Q X) :
    SplitSum (d.projectiveDualObj P) (d.projectiveDualObj Q) (d.projectiveDualObj X) where
  i := d.projectiveAdjoint e.p
  j := d.projectiveAdjoint e.q
  p := d.projectiveAdjoint e.i
  q := d.projectiveAdjoint e.j
  ip := by rw [← d.projectiveAdjoint_comp,e.ip,d.projectiveAdjoint_id]
  jq := by rw [← d.projectiveAdjoint_comp,e.jq,d.projectiveAdjoint_id]
  iq := by rw [← d.projectiveAdjoint_comp,e.jp]; exact map_zero (d.projectiveAdjointHom _ _)
  jp := by rw [← d.projectiveAdjoint_comp,e.iq]; exact map_zero (d.projectiveAdjointHom _ _)
  total := by
    rw [← d.projectiveAdjoint_comp,← d.projectiveAdjoint_comp,← d.projectiveAdjoint_add,
      e.total,d.projectiveAdjoint_id]

def splitKZeroDual : SplitKZero (Karoubi C) →+ SplitKZero (Karoubi C) :=
  splitKZeroLift (fun P => kZeroClass (d.projectiveDualObj P))
    (fun e => kZeroClass_iso (d.projectiveDuality.mapIso e.op).symm)
    (fun e => kZeroClass_sum (e.projectiveDual d))

@[simp] theorem splitKZeroDual_class (P : Karoubi C) :
    splitKZeroDual d (kZeroClass P)=kZeroClass (d.projectiveDualObj P) :=
  splitKZeroLift_class (fun X => kZeroClass (d.projectiveDualObj X))
    (fun e => kZeroClass_iso (d.projectiveDuality.mapIso e.op).symm)
    (fun e => kZeroClass_sum (e.projectiveDual d)) P

theorem splitKZeroDual_sq :
    (splitKZeroDual d).comp (splitKZeroDual d)=AddMonoidHom.id (SplitKZero (Karoubi C)) := by
  apply kZeroClass_hom_ext
  intro P
  rw [AddMonoidHom.comp_apply,splitKZeroDual_class,splitKZeroDual_class,d.projectiveDualObj_dual,
    AddMonoidHom.id_apply]

theorem splitKZeroMap_dual {d' : AdditiveAdjoint D} {F : Karoubi C ⥤ Karoubi D} [F.Additive]
    (H : ProjectiveLFunctor.DualityCompatibility F d d') :
    (splitKZeroMap F).comp (splitKZeroDual d)=(splitKZeroDual d').comp (splitKZeroMap F) := by
  apply kZeroClass_hom_ext
  intro P
  simp only [AddMonoidHom.comp_apply,splitKZeroMap_class,splitKZeroDual_class]
  exact kZeroClass_iso (H.dualIso P)

section Milnor

open ProjectiveLFunctor

variable {R S T : Type u} [Ring R] [StarRing R] [Ring S] [StarRing S] [Ring T] [StarRing T]

abbrev ProjectiveKZero (R : Type u) [Ring R] := SplitKZero (Karoubi (RingFree R))

def projectiveKZeroMap (f : R →⋆ₙ+* S) : ProjectiveKZero R →+ ProjectiveKZero S :=
  splitKZeroMap (entrywiseAdjointMap f).projectiveFunctor

theorem projectiveKZeroMap_dual (f : R →⋆ₙ+* S) :
    (projectiveKZeroMap f).comp (splitKZeroDual (ringAdjoint R))=
      (splitKZeroDual (ringAdjoint S)).comp (projectiveKZeroMap f) :=
  splitKZeroMap_dual (ringAdjoint R) (entrywiseAdjointMap f).duality

def milnorKZeroImage (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) : AddSubgroup (ProjectiveKZero T) :=
  (projectiveKZeroMap f).range ⊔ (projectiveKZeroMap g).range

abbrev MilnorKZeroDefect (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) := ProjectiveKZero T ⧸ milnorKZeroImage f g

theorem milnorKZeroImage_dual (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) :
    milnorKZeroImage f g ≤ (milnorKZeroImage f g).comap (splitKZeroDual (ringAdjoint T)) := by
  apply sup_le
  · rintro _ ⟨x,rfl⟩
    change splitKZeroDual (ringAdjoint T) (projectiveKZeroMap f x) ∈ milnorKZeroImage f g
    exact (le_sup_left : (projectiveKZeroMap f).range ≤ milnorKZeroImage f g)
      ⟨splitKZeroDual (ringAdjoint R) x,DFunLike.congr_fun (projectiveKZeroMap_dual f) x⟩
  · rintro _ ⟨x,rfl⟩
    change splitKZeroDual (ringAdjoint T) (projectiveKZeroMap g x) ∈ milnorKZeroImage f g
    exact (le_sup_right : (projectiveKZeroMap g).range ≤ milnorKZeroImage f g)
      ⟨splitKZeroDual (ringAdjoint S) x,DFunLike.congr_fun (projectiveKZeroMap_dual g) x⟩

def milnorKZeroDefectDual (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) : MilnorKZeroDefect f g →+ MilnorKZeroDefect f g :=
  QuotientAddGroup.map _ _ (splitKZeroDual (ringAdjoint T)) (milnorKZeroImage_dual f g)

theorem milnorKZeroDefectDual_sq (f : R →⋆ₙ+* T) (g : S →⋆ₙ+* T) :
    Function.LeftInverse (milnorKZeroDefectDual f g) (milnorKZeroDefectDual f g) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (milnorKZeroImage f g) z
  change QuotientAddGroup.mk' (milnorKZeroImage f g)
    (splitKZeroDual (ringAdjoint T) (splitKZeroDual (ringAdjoint T) x))=
      QuotientAddGroup.mk' (milnorKZeroImage f g) x
  exact congrArg (QuotientAddGroup.mk' (milnorKZeroImage f g)) (DFunLike.congr_fun (splitKZeroDual_sq (ringAdjoint T)) x)

end Milnor

end Novikov.Banach
