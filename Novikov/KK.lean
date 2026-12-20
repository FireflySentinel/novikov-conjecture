module

public import Novikov.KKFunctor
public import Novikov.KKExactness
public import Novikov.KKStabilization
public import Novikov.KKCoproduct
public import Novikov.KKSuspensionCoordinates
public import Novikov.KKPullback
public import Novikov.KKCone
public import Bost.Criterion.Universal
public import Bost.KK.Coproduct.Universal
public import Bost.MeyerNest.KKCone
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

noncomputable section

open scoped Classical DirectSum
open CategoryTheory CategoryTheory.Limits Bost.KK Bost.Criterion

namespace Novikov.KK

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def F0Lift : Obj.{u} ℂ G ⥤ AddCommGrpCat.{max u v} :=
  meyerLift F0 F0_homotopyInvariant F0_stable F0_splitExact

instance : (F0Lift (G:=G)).Additive :=
  meyerLift_additive F0 F0_homotopyInvariant F0_stable F0_splitExact

theorem F0Lift_obj (X : StarObj.{u} ℂ G) :
    (F0Lift (G:=G)).obj (toKK.obj X) = F0.obj X := rfl

theorem F0Lift_map_ofHom {X Y : StarObj.{u} ℂ G} (f : X ⟶ Y) :
    (F0Lift (G:=G)).map (toKK.map f) = F0.map f :=
  meyerLift_map_ofHom F0 F0_homotopyInvariant F0_stable F0_splitExact f

theorem F0Lift_coneId_subsingleton (Y : Obj.{u} ℂ G) :
    Subsingleton (ReducedRationalWitt (representative
      (Bost.MeyerNest.KKCone.obj (EquivHom.id Y) : StarObj ℂ G))) := by
  have : IsIso (ofHom (EquivHom.id Y)) := by rw [ofHom_id]; infer_instance
  have hz := Bost.MeyerNest.KKCone.cone_id_zero (EquivHom.id Y)
  have h := congrArg (F0Lift (G:=G)).map hz
  rw [(F0Lift (G:=G)).map_id,CategoryTheory.Functor.map_zero] at h
  refine ⟨fun a b=>?_⟩
  have ha := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) a
  have hb := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom h) b
  exact ha.trans hb.symm

theorem F0Lift_cone_exact {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (x : (F0Lift (G:=G)).obj X) :
    (F0Lift (G:=G)).map (ofHom f) x=0 ↔ ∃ y,
      (F0Lift (G:=G)).map (ofHom (Bost.MeyerNest.KKCone.proj f)) y=x := by
  have : Subsingleton (ReducedRationalWitt (representative
      (Bost.MeyerNest.KKCone.obj (EquivHom.id Y) : StarObj ℂ G))) :=
    F0Lift_coneId_subsingleton Y
  change (F0Lift (G:=G)).map (toKK.map (X:=(X : StarObj ℂ G)) (Y:=(Y : StarObj ℂ G)) f) x=0 ↔
    ∃ y,(F0Lift (G:=G)).map (toKK.map (X:=(Bost.MeyerNest.KKCone.obj f : StarObj ℂ G))
      (Y:=(X : StarObj ℂ G)) (Bost.MeyerNest.KKCone.proj f)) y=x
  rw [F0Lift_map_ofHom (X:=(X : StarObj ℂ G)) (Y:=(Y : StarObj ℂ G)) f,
    F0Lift_map_ofHom (X:=(Bost.MeyerNest.KKCone.obj f : StarObj ℂ G)) (Y:=(X : StarObj ℂ G))
      (Bost.MeyerNest.KKCone.proj f)]
  exact reduced_cone_exact f x

theorem F0Lift_cone_exact_left {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (x : (F0Lift (G:=G)).obj (Bost.MeyerNest.KKCone.obj f)) :
    (F0Lift (G:=G)).map (ofHom (Bost.MeyerNest.KKCone.proj f)) x=0 ↔ ∃ y,
      (F0Lift (G:=G)).map (ofHom (Bost.MeyerNest.KKCone.incl f)) y=x := by
  change (F0Lift (G:=G)).map (toKK.map (X:=(Bost.MeyerNest.KKCone.obj f : StarObj ℂ G))
    (Y:=(X : StarObj ℂ G)) (Bost.MeyerNest.KKCone.proj f)) x=0 ↔
    ∃ y,(F0Lift (G:=G)).map (toKK.map (X:=(Y.susp : StarObj ℂ G))
      (Y:=(Bost.MeyerNest.KKCone.obj f : StarObj ℂ G)) (Bost.MeyerNest.KKCone.incl f)) y=x
  rw [F0Lift_map_ofHom (X:=(Bost.MeyerNest.KKCone.obj f : StarObj ℂ G)) (Y:=(X : StarObj ℂ G))
    (Bost.MeyerNest.KKCone.proj f),
    F0Lift_map_ofHom (X:=(Y.susp : StarObj ℂ G)) (Y:=(Bost.MeyerNest.KKCone.obj f : StarObj ℂ G))
      (Bost.MeyerNest.KKCone.incl f)]
  exact reduced_cone_exact_left f x

theorem F0Lift_susp_exact {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    (x : (F0Lift (G:=G)).obj Y.susp) :
    (F0Lift (G:=G)).map (ofHom (Bost.MeyerNest.KKCone.incl f)) x=0 ↔
      ∃ y,(F0Lift (G:=G)).map (ofHom f.susp) y=x := by
  let L : Obj.{u} ℂ G ⥤ AddCommGrpCat.{max u v} := F0Lift
  let em := L.map (ofHom (Bost.MeyerNest.KKCone.embed f))
  let re := L.map (ofHom (Bost.MeyerNest.KKCone.retract f))
  let pr := L.map (ofHom (Bost.MeyerNest.KKCone.proj (Bost.MeyerNest.KKCone.proj f)))
  let inc := L.map (ofHom (Bost.MeyerNest.KKCone.incl f))
  let ic := L.map (ofHom (Bost.MeyerNest.KKCone.incl (Bost.MeyerNest.KKCone.proj f)))
  let sf := L.map (ofHom f.susp)
  have hp : em ≫ pr=inc := by
    change L.map _ ≫ L.map _=L.map _
    rw [← L.map_comp,← ofHom_comp]
    congr 1
  have hr : em ≫ re=𝟙 _ := by
    change L.map _ ≫ L.map _=_
    rw [← L.map_comp,Bost.MeyerNest.KKCone.embed_retract,L.map_id]
  have hs : re ≫ em=𝟙 _ := by
    change L.map _ ≫ L.map _=_
    rw [← L.map_comp,Bost.MeyerNest.KKCone.retract_embed,L.map_id]
  have hi : ic ≫ re= -sf := by
    change L.map _ ≫ L.map _= -L.map _
    rw [← L.map_comp,Bost.MeyerNest.KKCone.incl_retract,L.map_neg]
  have hp' (a : L.obj Y.susp) : pr (em a)=inc a :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hp) a
  have hr' (a : L.obj Y.susp) : re (em a)=a :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hr) a
  have hs' (a : L.obj (Bost.MeyerNest.KKCone.obj (Bost.MeyerNest.KKCone.proj f))) : em (re a)=a :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hs) a
  have hi' (a : L.obj X.susp) : re (ic a)= -sf a :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hi) a
  have he (a : L.obj Y.susp) : pr (em a)=0 ↔ ∃ y,ic y=em a :=
    F0Lift_cone_exact_left (Bost.MeyerNest.KKCone.proj f) (em a)
  change inc x=0 ↔ ∃ y,sf y=x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (he x).mp ((hp' x).trans hx)
    refine ⟨-y,?_⟩
    exact (sf.hom.map_neg y).trans ((hi' y).symm.trans ((congrArg re hy).trans (hr' x)))
  · rintro ⟨y,rfl⟩
    rw [← hp']
    apply (he (sf y)).mpr
    refine ⟨-y,?_⟩
    apply Function.LeftInverse.injective hs'
    rw [hi',show sf (-y)= -(sf y) from sf.hom.map_neg y,neg_neg,hr']

theorem exact_of_commuting_isos {A₁ A₂ A₃ B₁ B₂ B₃ : AddCommGrpCat.{w}}
    {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃} {f' : B₁ ⟶ B₂} {g' : B₂ ⟶ B₃}
    (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (e₃ : A₃ ≅ B₃)
    (hf : f ≫ e₂.hom = e₁.hom ≫ f') (hg : g ≫ e₃.hom = e₂.hom ≫ g')
    (h : Function.Exact f g) : Function.Exact f' g' := by
  have hf' (x : A₁) : e₂.hom (f x) = f' (e₁.hom x) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hf) x
  have hg' (x : A₂) : e₃.hom (g x) = g' (e₂.hom x) :=
    DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hg) x
  have h₂ := ConcreteCategory.bijective_of_isIso e₂.hom
  have h₃ := ConcreteCategory.bijective_of_isIso e₃.hom
  intro b
  obtain ⟨a,rfl⟩ := h₂.surjective b
  constructor
  · intro ha
    have hz : g a = 0 := h₃.injective ((hg' a).trans (ha.trans (map_zero e₃.hom.hom).symm))
    obtain ⟨w,hw⟩ := (h a).mp hz
    exact ⟨e₁.hom w, (hf' w).symm.trans (congrArg e₂.hom hw)⟩
  · rintro ⟨w,hw⟩
    obtain ⟨t,rfl⟩ := (ConcreteCategory.bijective_of_isIso e₁.hom).surjective w
    have ht : f t = a := h₂.injective ((hf' t).trans hw)
    rw [← hg', (h a).mpr ⟨t,ht⟩]
    exact map_zero e₃.hom.hom

open Bost.MeyerNest in
theorem F0Lift_exact_of_coneIso {X Y : Obj.{u} ℂ G} (f : EquivHom X Y)
    {d : Stable.CTri (KKCone.S : Obj.{u} ℂ G ⥤ _)}
    (e : Stable.CTri.Iso KKCone.S (KKCone.tri f) d) :
    Function.Exact ((F0Lift (G := G)).map d.u) ((F0Lift (G := G)).map d.v) ∧
    Function.Exact ((F0Lift (G := G)).map d.v) ((F0Lift (G := G)).map d.w) ∧
    Function.Exact ((F0Lift (G := G)).map (KKCone.S.map d.w)) ((F0Lift (G := G)).map d.u) := by
  let L : Obj.{u} ℂ G ⥤ AddCommGrpCat.{max u v} := F0Lift
  let S : Obj.{u} ℂ G ⥤ Obj.{u} ℂ G := KKCone.S
  have hu : L.map (KKCone.tri f).u ≫ (L.mapIso e.γ).hom =
      (L.mapIso (S.mapIso e.β)).hom ≫ L.map d.u := by
    change L.map (KKCone.tri f).u ≫ L.map e.γ.hom = L.map (S.map e.β.hom) ≫ L.map d.u
    rw [← L.map_comp, ← L.map_comp, e.comm_u]
  have hv : L.map (KKCone.tri f).v ≫ (L.mapIso e.α).hom =
      (L.mapIso e.γ).hom ≫ L.map d.v := by
    change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
    rw [← L.map_comp, ← L.map_comp, e.comm_v]
  have hw : L.map (KKCone.tri f).w ≫ (L.mapIso e.β).hom =
      (L.mapIso e.α).hom ≫ L.map d.w := by
    change L.map _ ≫ L.map _ = L.map _ ≫ L.map _
    rw [← L.map_comp, ← L.map_comp, e.comm_w]
  have hs : L.map (S.map (KKCone.tri f).w) ≫ (L.mapIso (S.mapIso e.β)).hom =
      (L.mapIso (S.mapIso e.α)).hom ≫ L.map (S.map d.w) := by
    change L.map (S.map _) ≫ L.map (S.map _) = L.map (S.map _) ≫ L.map (S.map _)
    rw [← L.map_comp, ← L.map_comp, ← S.map_comp, ← S.map_comp, e.comm_w]
  have h : Function.Exact (L.map (S.map (KKCone.tri f).w)) (L.map (KKCone.tri f).u) := by
    change Function.Exact (L.map (suspension.map (ofHom f))) (L.map (ofHom (KKCone.incl f)))
    rw [suspension_map_ofHom]
    exact F0Lift_susp_exact f
  exact ⟨exact_of_commuting_isos (L.mapIso (S.mapIso e.β)) (L.mapIso e.γ) (L.mapIso e.α)
      hu hv (F0Lift_cone_exact_left f),
    exact_of_commuting_isos (L.mapIso e.γ) (L.mapIso e.α) (L.mapIso e.β) hv hw (F0Lift_cone_exact f),
    exact_of_commuting_isos (L.mapIso (S.mapIso e.α)) (L.mapIso (S.mapIso e.β)) (L.mapIso e.γ)
      hs hu h⟩

open Bost.MeyerNest in
theorem F0Lift_exact_on_coneClass {d : Stable.CTri (KKCone.S : Obj.{u} ℂ G ⥤ _)}
    (hd : KKCone.coneClass.mem d) :
    Function.Exact ((F0Lift (G := G)).map d.u) ((F0Lift (G := G)).map d.v) ∧
    Function.Exact ((F0Lift (G := G)).map d.v) ((F0Lift (G := G)).map d.w) ∧
    Function.Exact ((F0Lift (G := G)).map (KKCone.S.map d.w)) ((F0Lift (G := G)).map d.u) := by
  obtain ⟨t, ht, ⟨e⟩⟩ := (KKCone.coneClass_mem_iff d).mp hd
  have ht' : ∃ (X Y : Obj.{u} ℂ G) (f : EquivHom X Y), t = KKCone.tri f := by
    simpa only [KKCone.gen, Set.mem_ofPred_eq] using ht
  obtain ⟨_, _, f, rfl⟩ := ht'
  exact F0Lift_exact_of_coneIso f e.symm

variable {ι : Type} [Countable ι] (X : ι→Obj.{u} ℂ G)

local notation "L" => (F0Lift (G:=G))
local notation "S" => (Bost.KK.Coproduct.obj X)

theorem F0Lift_injection (i : ι) :
    (L).map (ofHom (Bost.KK.Coproduct.ιHom X i)) =
      AddCommGrpCat.ofHom (reducedRationalWittMap (coordIn X i)) := by
  exact F0Lift_map_ofHom (X:=(X i : StarObj ℂ G)) (Y:=(S : StarObj ℂ G))
    (Bost.KK.Coproduct.ιHom X i)

def liftedCofan : Cofan (fun i=> (L).obj (X i)) :=
  Cofan.mk ((L).obj S) (fun i=>(L).map (ofHom (Bost.KK.Coproduct.ιHom X i)))

def liftedCofanDesc (t : Cofan (fun i=>(L).obj (X i))) : (L).obj S ⟶ t.pt :=
  AddCommGrpCat.ofHom ((DirectSum.toAddMonoid fun i=>(t.inj i).hom).comp (wittSumEquiv X).symm.toAddMonoidHom)

theorem wittSumEquiv_incl (i : ι) (a : (L).obj (X i)) :
    wittSumEquiv X (DirectSum.of _ i a) = reducedRationalWittMap (coordIn X i) a :=
  DirectSum.toAddMonoid_of _ _ _

theorem liftedCofan_fac (t : Cofan (fun i=>(L).obj (X i))) (i : ι) :
    (liftedCofan X).inj i ≫ liftedCofanDesc X t = t.inj i := by
  ext a
  change (liftedCofanDesc X t) ((L).map (ofHom (Bost.KK.Coproduct.ιHom X i)) a) = t.inj i a
  rw [F0Lift_injection]
  change DirectSum.toAddMonoid (fun i=>(t.inj i).hom)
    ((wittSumEquiv X).symm (reducedRationalWittMap (coordIn X i) a)) = _
  rw [← wittSumEquiv_incl X i, AddEquiv.symm_apply_apply]
  exact DirectSum.toAddMonoid_of (fun j=>(t.inj j).hom) i a

theorem liftedCofan_uniq (t : Cofan (fun i=>(L).obj (X i))) (f : (L).obj S ⟶ t.pt)
    (hf : ∀ i,(liftedCofan X).inj i ≫ f=t.inj i) : f=liftedCofanDesc X t := by
  have he : f.hom.comp (wittSum X) = (liftedCofanDesc X t).hom.comp (wittSum X) := by
    apply DirectSum.addHom_ext
    intro i a
    change f (wittSum X (DirectSum.of _ i a)) =
      liftedCofanDesc X t (wittSum X (DirectSum.of _ i a))
    rw [show wittSum X (DirectSum.of _ i a)=reducedRationalWittMap (coordIn X i) a from
      wittSumEquiv_incl X i a]
    have h₁ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hf i)) a
    have h₂ := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (liftedCofan_fac X t i)) a
    change f ((liftedCofan X).inj i a) = t.inj i a at h₁
    change liftedCofanDesc X t ((liftedCofan X).inj i a) = t.inj i a at h₂
    rw [show (liftedCofan X).inj i = (L).map (ofHom (Bost.KK.Coproduct.ιHom X i)) from rfl,
      F0Lift_injection] at h₁ h₂
    exact h₁.trans h₂.symm
  ext a
  obtain ⟨b,rfl⟩ := (wittSumEquiv X).surjective a
  exact DFunLike.congr_fun he b

def liftedCofan_isColimit : IsColimit (liftedCofan X) :=
  Cofan.IsColimit.mk _ (liftedCofanDesc X) (liftedCofan_fac X) (liftedCofan_uniq X)

instance preservesCoproduct : PreservesColimit (Discrete.functor X) L := by
  apply preservesColimit_of_preserves_colimit_cocone (Bost.KK.Coproduct.isColimit X)
  exact (isColimitMapCoconeCofanMkEquiv _ _ _).symm (liftedCofan_isColimit X)

instance preservesCountableCoproducts : PreservesColimitsOfShape (Discrete ι) (F0Lift (G:=G)) :=
  preservesColimitsOfShape_of_discrete _

end Novikov.KK
