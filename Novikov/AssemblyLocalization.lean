module

public import Novikov.CompactLocalization
public import Mathlib.Algebra.FiveLemma

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest

namespace Novikov.KK

universe u v

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
  {F T : ℤ → Obj.{u} ℂ G ⥤ AddCommGrpCat.{v}} (η : ∀ j, F j ⟶ T j)

def AssemblyEquivalenceAt (X : Obj.{u} ℂ G) : Prop :=
  ∀ j, IsIso ((η j).app X)

variable {X Y : Obj.{u} ℂ G} {η}

theorem AssemblyEquivalenceAt.iso (h : AssemblyEquivalenceAt η X) (e : X ≅ Y) :
    AssemblyEquivalenceAt η Y := by
  intro j
  letI := h j
  have he : (η j).app Y = (F j).map e.inv ≫ (η j).app X ≫ (T j).map e.hom := by
    rw [← (η j).naturality e.hom, ← Category.assoc, ← Functor.map_comp,
      e.inv_hom_id, (F j).map_id, Category.id_comp]
  rw [he]
  infer_instance

private theorem naturalAddMonoidComm (j : ℤ) {A B : Obj.{u} ℂ G} (f : A ⟶ B) :
    ((T j).map f).hom.comp ((η j).app A).hom =
      ((η j).app B).hom.comp ((F j).map f).hom :=
  congrArg AddCommGrpCat.Hom.hom ((η j).naturality f).symm

private theorem fiveLemma {j : ℤ} {A B C D E : Obj.{u} ℂ G}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (k : D ⟶ E)
    (hf₁ : Function.Exact ((F j).map f) ((F j).map g))
    (hf₂ : Function.Exact ((F j).map g) ((F j).map h))
    (hf₃ : Function.Exact ((F j).map h) ((F j).map k))
    (ht₁ : Function.Exact ((T j).map f) ((T j).map g))
    (ht₂ : Function.Exact ((T j).map g) ((T j).map h))
    (ht₃ : Function.Exact ((T j).map h) ((T j).map k))
    (ha : IsIso ((η j).app A)) (hb : IsIso ((η j).app B))
    (hd : IsIso ((η j).app D)) (he : IsIso ((η j).app E)) :
    IsIso ((η j).app C) := by
  letI := ha
  letI := hb
  letI := hd
  letI := he
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    ((F j).map f).hom ((F j).map g).hom ((F j).map h).hom ((F j).map k).hom
    ((T j).map f).hom ((T j).map g).hom ((T j).map h).hom ((T j).map k).hom
    ((η j).app A).hom ((η j).app B).hom ((η j).app C).hom ((η j).app D).hom
    ((η j).app E).hom (naturalAddMonoidComm (η := η) j f) (naturalAddMonoidComm (η := η) j g)
    (naturalAddMonoidComm (η := η) j h) (naturalAddMonoidComm (η := η) j k)
    hf₁ hf₂ hf₃ ht₁ ht₂ ht₃
    (ConcreteCategory.bijective_of_isIso ((η j).app A)).2
    (ConcreteCategory.bijective_of_isIso ((η j).app B))
    (ConcreteCategory.bijective_of_isIso ((η j).app D))
    (ConcreteCategory.bijective_of_isIso ((η j).app E)).1

theorem AssemblyEquivalenceAt.sum {ι : Type} [Countable ι]
    (A : ι → Obj.{u} ℂ G) (hA : ∀ i, AssemblyEquivalenceAt η (A i))
    (hf : ∀ j, PreservesColimit (Discrete.functor A) (F j))
    (ht : ∀ j, PreservesColimit (Discrete.functor A) (T j)) :
    AssemblyEquivalenceAt η (∐ A) := by
  intro j
  letI := hf j
  letI := ht j
  let p : Discrete.functor A ⋙ F j ⟶ Discrete.functor A ⋙ T j :=
    Functor.whiskerLeft (Discrete.functor A) (η j)
  haveI : ∀ a, IsIso (p.app a) := fun a => hA a.as j
  haveI : IsIso p := NatIso.isIso_of_isIso_app p
  have he : colimit.post (Discrete.functor A) (F j) ≫ (η j).app (∐ A) =
      colimMap p ≫ colimit.post (Discrete.functor A) (T j) := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_post_assoc, ι_colimMap_assoc, colimit.ι_post]
    exact (η j).naturality ((colimit.ι (Discrete.functor A)) i)
  have hi : (η j).app (∐ A) = inv (colimit.post (Discrete.functor A) (F j)) ≫
      colimMap p ≫ colimit.post (Discrete.functor A) (T j) := by
    rw [← he, IsIso.inv_hom_id_assoc]
  rw [hi]
  exact inferInstance

def ConeExactFamily (F : ℤ → Obj.{u} ℂ G ⥤ AddCommGrpCat.{v}) : Prop :=
  ∀ j {A B : Obj.{u} ℂ G} (f : EquivHom A B),
    Function.Exact ((F j).map (suspension.map (ofHom f))) ((F j).map (ofHom (KKCone.incl f))) ∧
    Function.Exact ((F j).map (ofHom (KKCone.incl f))) ((F j).map (ofHom (KKCone.proj f))) ∧
    Function.Exact ((F j).map (ofHom (KKCone.proj f))) ((F j).map (ofHom f))

variable (hf : ConeExactFamily F) (ht : ConeExactFamily T)
    (hs : ∀ A, AssemblyEquivalenceAt η A.susp ↔ AssemblyEquivalenceAt η A)

include hf ht hs in
theorem AssemblyEquivalenceAt.cofiber {A B Q : Obj.{u} ℂ G}
    (f : EquivHom A B) (e : Q.susp ≅ KKCone.obj f)
    (hA : AssemblyEquivalenceAt η A) (hB : AssemblyEquivalenceAt η B) :
    AssemblyEquivalenceAt η Q := by
  have hAs := (hs A).mpr hA
  have hBs := (hs B).mpr hB
  have hC : AssemblyEquivalenceAt η (KKCone.obj f) := by
    intro j
    exact fiveLemma (η := η) (suspension.map (ofHom f)) (ofHom (KKCone.incl f))
      (ofHom (KKCone.proj f)) (ofHom f) (hf j f).1 (hf j f).2.1 (hf j f).2.2
      (ht j f).1 (ht j f).2.1 (ht j f).2.2 (hAs j) (hBs j) (hA j) (hB j)
  exact (hs Q).mp (hC.iso e.symm)

variable
    (hpF : ∀ {ι : Type} [Countable ι] (A : ι → Obj.{u} ℂ G) (j : ℤ),
      PreservesColimit (Discrete.functor A) (F j))
    (hpT : ∀ {ι : Type} [Countable ι] (A : ι → Obj.{u} ℂ G) (j : ℤ),
      PreservesColimit (Discrete.functor A) (T j))
    (hi : ∀ (H : FiniteSubgroup G) (A : Obj.{u} ℂ H.1),
      AssemblyEquivalenceAt η (compactInduced H A))

include hf ht hs hpF hpT hi in
theorem CompactGenerated.assemblyEquivalenceAt (h : CompactGenerated X) :
    AssemblyEquivalenceAt η X := by
  induction h with
  | induced H A => exact hi H A
  | iso e _ ih => exact ih.iso e
  | cofiber f e _ _ hA hB => exact AssemblyEquivalenceAt.cofiber hf ht hs f e hA hB
  | sum A _ ih => exact AssemblyEquivalenceAt.sum A ih (hpF A) (hpT A)

theorem ConeExactFamily.iso_of_zero_cone (hF : ConeExactFamily F)
    (eF : ∀ j, suspension ⋙ F j ≅ F (j+1))
    {A B : Obj.{u} ℂ G} (f : EquivHom A B)
    (hzero : ∀ j, Subsingleton ((F j).obj (KKCone.obj f))) (j : ℤ) :
    IsIso ((F j).map (ofHom f)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply (injective_iff_map_eq_zero ((F j).map (ofHom f)).hom).mpr
    intro x hx
    obtain ⟨y,hy⟩ := ((hF j f).2.2 x).mp hx
    haveI := hzero j
    rw [Subsingleton.elim y 0,map_zero] at hy
    exact hy.symm
  · have hS (m : ℤ) : Function.Surjective ((F m).map (suspension.map (ofHom f))) := by
      intro y
      haveI := hzero m
      exact ((hF m f).1 y).mp (Subsingleton.elim _ _)
    have he (m : ℤ) : Function.Surjective ((F (m+1)).map (ofHom f)) := by
      let e := eF m
      intro y
      obtain ⟨x,hx⟩ := hS m ((e.app B).inv y)
      refine ⟨(e.app A).hom x,?_⟩
      have hc := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (e.hom.naturality (ofHom f))) x
      change (e.app B).hom ((F m).map (suspension.map (ofHom f)) x) =
        (F (m+1)).map (ofHom f) ((e.app A).hom x) at hc
      rw [← hc, hx]
      exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (e.app B).inv_hom_id) y
    obtain ⟨m, rfl⟩ : ∃ m, j = m+1 := ⟨j-1, by omega⟩
    exact he m

include hf ht hpF hpT hi hs in
theorem assemblyEquivalence_of_finite_restriction
    (eF : ∀ j, suspension ⋙ F j ≅ F (j+1))
    (eT : ∀ j, suspension ⋙ T j ≅ T (j+1))
    (hnF : ∀ A, TrivialOnFinite A → ∀ j, Subsingleton ((F j).obj A))
    (hnT : ∀ A, TrivialOnFinite A → ∀ j, Subsingleton ((T j).obj A))
    (A : Obj.{u} ℂ G) :
    AssemblyEquivalenceAt η A := by
  obtain ⟨P,N,f,hP,_,⟨e⟩,hN⟩ := exists_localizing_triangle A
  have hP' := hP.assemblyEquivalenceAt hf ht hs hpF hpT hi
  have hC_F (j : ℤ) : Subsingleton ((F j).obj (KKCone.obj f)) := by
    haveI := hnF N hN (j+1)
    let i := (eF j).app N
    haveI : Subsingleton ((F j).obj N.susp) :=
      (ConcreteCategory.bijective_of_isIso i.hom).injective.subsingleton
    exact (ConcreteCategory.bijective_of_isIso ((F j).mapIso e).inv).injective.subsingleton
  have hC_T (j : ℤ) : Subsingleton ((T j).obj (KKCone.obj f)) := by
    haveI := hnT N hN (j+1)
    let i := (eT j).app N
    haveI : Subsingleton ((T j).obj N.susp) :=
      (ConcreteCategory.bijective_of_isIso i.hom).injective.subsingleton
    exact (ConcreteCategory.bijective_of_isIso ((T j).mapIso e).inv).injective.subsingleton
  intro j
  haveI := hP' j
  haveI := hf.iso_of_zero_cone eF f hC_F j
  haveI := ht.iso_of_zero_cone eT f hC_T j
  have he : (η j).app A =
      inv ((F j).map (ofHom f)) ≫ (η j).app P ≫ (T j).map (ofHom f) := by
    rw [← (η j).naturality (ofHom f),← Category.assoc,IsIso.inv_hom_id,Category.id_comp]
  rw [he]
  infer_instance

end Novikov.KK
