module

public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial TensorProduct Classical

namespace Novikov.MultiCocycle

universe u

abbrev Face (s n : ℕ) : Type := Fin (s+1) ↪o Fin (n+1)

abbrev face {s : ℕ} (i : Fin (s+2)) : Fin (s+1) ↪o Fin (s+2) := Fin.succAboveOrderEmb i

theorem hom_sum_apply {M N : AddCommGrpCat.{u}} {ι : Type*} (t : Finset ι) (f : ι → (M ⟶ N))
    (x : M) : (∑ i ∈ t, f i).hom x = ∑ i ∈ t, (f i).hom x := by
  change (AddCommGrpCat.homAddEquiv (∑ i ∈ t, f i)) x = _
  rw [map_sum,AddMonoidHom.finsetSum_apply]
  rfl

theorem face_sum_face {A : Type u} [AddCommGroup A] (s : ℕ) (F : Face s (s+2) → A) :
    ∑ i : Fin (s+3), ∑ k : Fin (s+2),
      (-1:ℤ)^i.val • (-1:ℤ)^k.val • F ((face k).trans (face i)) = 0 := by
  let X : SimplicialObject AddCommGrpCat.{0} := SSet.stdSimplex.obj ⦋s+2⦌ ⋙ AddCommGrpCat.free
  let x : X _⦋s+2⦌ := FreeAbelianGroup.of (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋s+2⦌))
  let φ : (⦋s⦌ ⟶ ⦋s+2⦌) → A := fun g =>
    if h : StrictMono g.toOrderHom then F (OrderEmbedding.ofStrictMono _ h) else 0
  let Φ : X _⦋s⦌ →+ A := FreeAbelianGroup.lift
    (fun y : (SSet.stdSimplex.obj ⦋s+2⦌).obj (op ⦋s⦌) => φ (SSet.stdSimplex.objEquiv y))
  have h := AlgebraicTopology.AlternatingFaceMapComplex.d_squared X s
  have h' := congrArg (fun f => Φ (f.hom x)) h
  have e : ∀ (i : Fin (s+3)) (k : Fin (s+2)),
      Φ ((X.δ k).hom ((X.δ i).hom x)) = F ((face k).trans (face i)) := by
    intro i k
    have e1 : (X.δ k).hom ((X.δ i).hom x) = FreeAbelianGroup.of
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k ≫ SimplexCategory.δ i) :
          (SSet.stdSimplex.obj ⦋s+2⦌).obj (op ⦋s⦌)) := rfl
    have hm : StrictMono (SimplexCategory.δ k ≫ SimplexCategory.δ i).toOrderHom :=
      (face i).strictMono.comp (face k).strictMono
    rw [e1]
    refine (FreeAbelianGroup.lift_apply_of _ _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact (dite_eq_left hm).trans (congrArg F (DFunLike.ext _ _ fun _ => rfl))
  refine Eq.trans ?_ (h'.trans (map_zero Φ))
  simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD,AddCommGrpCat.hom_comp,
    AddMonoidHom.comp_apply,hom_sum_apply,AddCommGrpCat.hom_zsmul,
    AddMonoidHom.smul_apply,map_sum,map_zsmul,Finset.smul_sum,e]

def cob {A : Type u} [AddCommGroup A] {s n : ℕ} : (Face s n → A) →+ (Face (s+1) n → A) where
  toFun F τ := ∑ i : Fin (s+2), (-1:ℤ)^i.val • F ((face i).trans τ)
  map_zero' := funext fun τ => Finset.sum_eq_zero fun i _ => smul_zero _
  map_add' F G := funext fun τ => by
    simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem cob_apply {A : Type u} [AddCommGroup A] {s n : ℕ} (F : Face s n → A) (τ : Face (s+1) n) :
    cob F τ = ∑ i : Fin (s+2), (-1:ℤ)^i.val • F ((face i).trans τ) := rfl

theorem cob_cob {A : Type u} [AddCommGroup A] {s n : ℕ} (F : Face s n → A) :
    cob (cob F) = 0 := by
  funext τ
  have h := face_sum_face s (fun e => F (e.trans τ))
  rw [cob_apply,Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
  rw [cob_apply,Finset.smul_sum]
  rfl

def pull {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) {s m n : ℕ}
    (f : Fin (m+1) →o Fin (n+1)) : (Face s n → A) →+ (Face s m → B) where
  toFun F σ := if h : StrictMono (fun a => f (σ a)) then φ (F (OrderEmbedding.ofStrictMono _ h))
    else 0
  map_zero' := funext fun σ => by
    simp only [Pi.zero_apply,map_zero,dite_eq_ite,ite_self]
  map_add' F G := funext fun σ => by
    simp only [Pi.add_apply,map_add]
    split_ifs
    · rfl
    · rw [add_zero]

theorem pull_apply {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) {s m n : ℕ}
    (f : Fin (m+1) →o Fin (n+1)) (F : Face s n → A) (σ : Face s m) :
    pull φ f F σ = if h : StrictMono (fun a => f (σ a)) then
      φ (F (OrderEmbedding.ofStrictMono _ h)) else 0 := rfl

theorem cob_pull {A B : Type u} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) {s m n : ℕ}
    (f : Fin (m+1) →o Fin (n+1)) (F : Face s n → A) :
    cob (pull φ f F) = pull φ f (cob F) := by
  funext τ
  rw [cob_apply,pull_apply]
  by_cases h : StrictMono (fun a => f (τ a))
  · rw [dite_eq_left h,cob_apply,map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h' : StrictMono (fun a => f (((face i).trans τ) a)) := h.comp (face i).strictMono
    rw [pull_apply,dite_eq_left h',map_zsmul]
    rfl
  rw [dite_eq_right h]
  obtain ⟨a,ha⟩ : ∃ a : Fin (s+1), f (τ a.castSucc) = f (τ a.succ) := by
    by_contra hcon
    push Not at hcon
    refine h (Fin.strictMono_iff_lt_succ.mpr (fun a => ?_))
    exact lt_of_le_of_ne (f.monotone (τ.monotone Fin.castSucc_lt_succ.le)) (hcon a)
  have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
  have hz : ∀ i, i ≠ a.castSucc ∧ i ≠ a.succ →
      (-1:ℤ)^i.val • pull φ f F ((face i).trans τ) = 0 := by
    intro i hi
    have h' : ¬StrictMono (fun b => f (((face i).trans τ) b)) := by
      intro hm
      obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (x:=a.castSucc) (y:=i) hi.1.symm
      obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq (x:=a.succ) (y:=i) hi.2.symm
      have hxy : x < y := by
        apply (face i).lt_iff_lt.mp
        change i.succAbove x < i.succAbove y
        rw [hx,hy]
        exact Fin.castSucc_lt_succ
      have h1 := hm hxy
      change f (τ (i.succAbove x)) < f (τ (i.succAbove y)) at h1
      rw [hx,hy,ha] at h1
      exact lt_irrefl _ h1
    rw [pull_apply,dite_eq_right h',smul_zero]
  have hfun : (fun b => f (((face a.castSucc).trans τ) b)) =
      (fun b => f (((face a.succ).trans τ) b)) := by
    funext b
    change f (τ (a.castSucc.succAbove b)) = f (τ (a.succ.succAbove b))
    rcases lt_trichotomy b a with hb | hb | hb
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hb),
        Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hb)
          Fin.castSucc_lt_succ)]
    · rw [hb,Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      exact ha.symm
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_lt_castSucc_iff.mpr hb).le,
        Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hb)]
  have heq : pull φ f F ((face a.castSucc).trans τ) = pull φ f F ((face a.succ).trans τ) := by
    have key : ∀ e e' : Face s m, (fun b => f (e b)) = (fun b => f (e' b)) →
        pull φ f F e = pull φ f F e' := by
      intro e e' hef
      rw [pull_apply,pull_apply]
      by_cases he : StrictMono (fun b => f (e b))
      · have he' : StrictMono (fun b => f (e' b)) := hef ▸ he
        rw [dite_eq_left he,dite_eq_left he']
        exact congrArg (fun x => φ (F x)) (DFunLike.ext _ _ fun b => congrFun hef b)
      · have he' : ¬StrictMono (fun b => f (e' b)) := hef ▸ he
        rw [dite_eq_right he,dite_eq_right he']
    exact key _ _ hfun
  rw [Fintype.sum_eq_add a.castSucc a.succ hne hz,heq,Fin.val_castSucc,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,add_neg_cancel]

def cochains (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) :
    SimplicialObject AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of (Face s n.unop.len → Y.obj n)
  map f := AddCommGrpCat.ofHom (pull (Y.map f).hom f.unop.toOrderHom)
  map_id n := by
    refine AddCommGrpCat.ext (fun F => funext fun σ => ?_)
    change pull (Y.map (𝟙 n)).hom (𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom F σ = F σ
    have h : StrictMono (fun a => (𝟙 n.unop : n.unop ⟶ n.unop).toOrderHom (σ a)) := σ.strictMono
    rw [pull_apply,dite_eq_left h,Y.map_id]
    rfl
  map_comp {a b c} f g := by
    refine AddCommGrpCat.ext (fun F => funext fun σ => ?_)
    change pull (Y.map (f ≫ g)).hom (g.unop ≫ f.unop).toOrderHom F σ =
      pull (Y.map g).hom g.unop.toOrderHom (pull (Y.map f).hom f.unop.toOrderHom F) σ
    rw [pull_apply,pull_apply]
    by_cases h : StrictMono (fun x => (g.unop ≫ f.unop).toOrderHom (σ x))
    · have h1 : StrictMono (fun x => g.unop.toOrderHom (σ x)) := by
        intro x y hxy
        refine lt_of_le_of_ne (g.unop.toOrderHom.monotone (σ.strictMono hxy).le) (fun e => ?_)
        exact (h hxy).ne (congrArg f.unop.toOrderHom e)
      have h2 : StrictMono (fun x => f.unop.toOrderHom
          (OrderEmbedding.ofStrictMono _ h1 x)) := h
      rw [dite_eq_left h,dite_eq_left h1,pull_apply,dite_eq_left h2,Y.map_comp]
      rfl
    · rw [dite_eq_right h]
      split_ifs with h1
      · have h2 : ¬StrictMono (fun x => f.unop.toOrderHom
            (OrderEmbedding.ofStrictMono _ h1 x)) := h
        rw [pull_apply,dite_eq_right h2,map_zero]
      · rfl

def cocycleSub (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) (n : SimplexCategoryᵒᵖ) :
    AddSubgroup (Face s n.unop.len → Y.obj n) :=
  (cob (A := Y.obj n) (s := s) (n := n.unop.len)).ker

theorem cocycleSub_pull (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (F : Face s n.unop.len → Y.obj n) (hF : F ∈ cocycleSub s Y n) :
    pull (Y.map f).hom f.unop.toOrderHom F ∈ cocycleSub s Y m := by
  change cob (pull (Y.map f).hom f.unop.toOrderHom F) = 0
  rw [cob_pull]
  have h : cob F = 0 := hF
  rw [h,map_zero]

def cocycles (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) :
    SimplicialObject AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of (cocycleSub s Y n)
  map f := AddCommGrpCat.ofHom (((pull (Y.map f).hom f.unop.toOrderHom).comp
    (cocycleSub s Y _).subtype).codRestrict (cocycleSub s Y _)
      (fun F => cocycleSub_pull s Y f F.val F.property))
  map_id n := by
    refine AddCommGrpCat.ext (fun F => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((cochains s Y).map_id n) F.val
  map_comp f g := by
    refine AddCommGrpCat.ext (fun F => Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((cochains s Y).map_comp f g) F.val

def incl (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) : cocycles s Y ⟶ cochains s Y where
  app n := AddCommGrpCat.ofHom (cocycleSub s Y n).subtype
  naturality _ _ _ := rfl

def differential (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) :
    cochains s Y ⟶ cocycles (s+1) Y where
  app n := AddCommGrpCat.ofHom (cob.codRestrict (cocycleSub (s+1) Y n)
    (fun F => cob_cob F))
  naturality n m f := by
    refine AddCommGrpCat.ext (fun F => Subtype.ext ?_)
    exact cob_pull (Y.map f).hom f.unop.toOrderHom F

def bd (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) : Y _⦋n+1⦌ →+ Y _⦋n⦌ :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD Y n).hom

theorem bd_apply (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (x : Y _⦋n+1⦌) :
    bd Y n x = ∑ i : Fin (n+2), (-1:ℤ)^i.val • (Y.δ i).hom x := by
  exact hom_sum_apply _ _ x

theorem bd_bd (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (x : Y _⦋n+2⦌) :
    bd Y n (bd Y (n+1) x) = 0 :=
  ConcreteCategory.congr_hom (AlgebraicTopology.AlternatingFaceMapComplex.d_squared Y n) x

theorem bd_natural {Y Z : SimplicialObject AddCommGrpCat.{u}} (φ : Y ⟶ Z) (n : ℕ) (x : Y _⦋n+1⦌) :
    bd Z n ((φ.app _).hom x) = (φ.app _).hom (bd Y n x) := by
  rw [bd_apply,bd_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul]
  exact congrArg _ (ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ i).op) x).symm

def IsCyc (Y : SimplicialObject AddCommGrpCat.{u}) : (n : ℕ) → Y _⦋n⦌ → Prop
  | 0, _ => True
  | n+1, x => bd Y n x = 0

def Acyc (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) : Prop :=
  ∀ x : Y _⦋n⦌, IsCyc Y n x → ∃ w, bd Y n w = x

theorem acyc_of_subsingleton (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)
    [Subsingleton (Y _⦋n⦌)] : Acyc Y n :=
  fun _ _ => ⟨0,Subsingleton.elim _ _⟩

theorem acyc_of_iso {Y Z : SimplicialObject AddCommGrpCat.{u}} (e : Y ≅ Z) (n : ℕ) (h : Acyc Z n) :
    Acyc Y n := by
  intro x hx
  have hinv : ∀ (m : SimplexCategoryᵒᵖ) (y : Y.obj m), (e.inv.app m).hom ((e.hom.app m).hom y) = y :=
    fun m y => ConcreteCategory.congr_hom (e.hom_inv_id_app m) y
  have hc : IsCyc Z n ((e.hom.app _).hom x) := by
    cases n with
    | zero => trivial
    | succ n =>
      have h0 : bd Y n x = 0 := hx
      change bd Z n _ = 0
      rw [bd_natural,h0,map_zero]
  obtain ⟨w,hw⟩ := h _ hc
  refine ⟨(e.inv.app _).hom w,?_⟩
  rw [bd_natural,hw,hinv]

theorem acyc_cochains (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) :
    Acyc (cochains s Y) n := by
  let C := cochains s Y
  let H : ∀ n : ℕ, ℕ → (C _⦋n⦌ ⟶ C _⦋n⦌) := fun n k => AddCommGrpCat.ofHom
    { toFun := fun (F : Face s n → Y _⦋n⦌) σ => if (σ (Fin.last s)).val < k then F σ else 0
      map_zero' := funext fun σ => ite_self _
      map_add' := fun (F G : Face s n → Y _⦋n⦌) => funext fun σ => by
        change (if (σ (Fin.last s)).val < k then F σ + G σ else 0) =
          (if (σ (Fin.last s)).val < k then F σ else 0) +
            (if (σ (Fin.last s)).val < k then G σ else 0)
        split_ifs
        · rfl
        · rw [add_zero] }
  have H0 : ∀ n, H n 0 = 0 := by
    intro n
    refine AddCommGrpCat.ext (fun F => funext fun σ => ?_)
    change (if (σ (Fin.last s)).val < 0 then (F : Face s n → Y _⦋n⦌) σ else 0) = 0
    exact ite_eq_right (Nat.not_lt_zero _)
  have Htop : ∀ n, H n (n+1) = 𝟙 _ := by
    intro n
    refine AddCommGrpCat.ext (fun F => funext fun σ => ?_)
    change (if (σ (Fin.last s)).val < n+1 then (F : Face s n → Y _⦋n⦌) σ else 0) =
      (F : Face s n → Y _⦋n⦌) σ
    exact ite_eq_left (σ (Fin.last s)).isLt
  have Hδ : ∀ (n k : ℕ) (j : Fin (n+2)),
      H (n+1) k ≫ C.δ j = C.δ j ≫ H n (if j.val < k then k-1 else k) := by
    intro n k j
    refine AddCommGrpCat.ext (fun F => funext fun σ => ?_)
    have h : StrictMono (fun a => (SimplexCategory.δ j).toOrderHom (σ a)) :=
      (Fin.succAboveOrderEmb j).strictMono.comp σ.strictMono
    have hv : ((SimplexCategory.δ j).toOrderHom (σ (Fin.last s))).val < k ↔
        (σ (Fin.last s)).val < if j.val < k then k-1 else k := by
      change (j.succAbove (σ (Fin.last s))).val < k ↔ _
      unfold Fin.succAbove
      simp only [Fin.lt_def,Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
    change (if h : StrictMono (fun a => (SimplexCategory.δ j).toOrderHom (σ a)) then
          (Y.δ j).hom ((H (n+1) k).hom F (OrderEmbedding.ofStrictMono _ h)) else 0) =
        if (σ (Fin.last s)).val < (if j.val < k then k-1 else k) then
          (if h : StrictMono (fun a => (SimplexCategory.δ j).toOrderHom (σ a)) then
            (Y.δ j).hom (F (OrderEmbedding.ofStrictMono _ h)) else 0) else 0
    rw [dite_eq_left h,dite_eq_left h]
    change (Y.δ j).hom (if ((SimplexCategory.δ j).toOrderHom (σ (Fin.last s))).val < k
      then _ else 0) = _
    simp only [hv]
    split_ifs <;> first
      | rfl
      | exact map_zero _
  have Hσ : ∀ (n k : ℕ) (j : Fin (n+1)),
      H n k ≫ C.σ j = C.σ j ≫ H (n+1) (if j.val < k then k+1 else k) := by
    intro n k j
    refine AddCommGrpCat.ext (fun F => funext fun σ => ?_)
    have hv : ((SimplexCategory.σ j).toOrderHom (σ (Fin.last s))).val < k ↔
        (σ (Fin.last s)).val < if j.val < k then k+1 else k := by
      change (j.predAbove (σ (Fin.last s))).val < k ↔ _
      unfold Fin.predAbove
      simp only [Fin.lt_def,Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_pred,Fin.coe_castPred] at * <;> omega
    change (if h : StrictMono (fun a => (SimplexCategory.σ j).toOrderHom (σ a)) then
          (Y.σ j).hom ((H n k).hom F (OrderEmbedding.ofStrictMono _ h)) else 0) =
        if (σ (Fin.last s)).val < (if j.val < k then k+1 else k) then
          (if h : StrictMono (fun a => (SimplexCategory.σ j).toOrderHom (σ a)) then
            (Y.σ j).hom (F (OrderEmbedding.ofStrictMono _ h)) else 0) else 0
    by_cases h : StrictMono (fun a => (SimplexCategory.σ j).toOrderHom (σ a))
    · rw [dite_eq_left h,dite_eq_left h]
      change (Y.σ j).hom (if ((SimplexCategory.σ j).toOrderHom (σ (Fin.last s))).val < k
        then _ else 0) = _
      simp only [hv]
      split_ifs <;> first
        | rfl
        | exact map_zero _
    · rw [dite_eq_right h,dite_eq_right h,ite_self]
  have Hδ1 : ∀ (n k : ℕ) (j : Fin (n+2)), j.val < k →
      H (n+1) k ≫ C.δ j = C.δ j ≫ H n (k-1) := by
    intro n k j h
    rw [Hδ,ite_eq_left h]
  have Hδ2 : ∀ (n k : ℕ) (j : Fin (n+2)), ¬j.val < k →
      H (n+1) k ≫ C.δ j = C.δ j ≫ H n k := by
    intro n k j h
    rw [Hδ,ite_eq_right h]
  have Hσ1 : ∀ (n k : ℕ) (j : Fin (n+1)), j.val < k →
      H n k ≫ C.σ j = C.σ j ≫ H (n+1) (k+1) := by
    intro n k j h
    rw [Hσ,ite_eq_left h]
  have Hσ2 : ∀ (n k : ℕ) (j : Fin (n+1)), ¬j.val < k →
      H n k ≫ C.σ j = C.σ j ≫ H (n+1) k := by
    intro n k j h
    rw [Hσ,ite_eq_right h]
  let T : SimplicialObject.Homotopy (𝟙 C) 0 :=
    { h := fun {n} i => C.σ i ≫ H (n+1) (i.val+1)
      h_zero_comp_δ_zero := fun n => by
        rw [Category.assoc,Hδ1 n _ 0 (by simp),← Category.assoc]
        have e : H n ((0 : Fin (n+1)).val+1-1) = 0 := H0 n
        rw [e,Limits.comp_zero]
        rfl
      h_last_comp_δ_last := fun n => by
        have e : C.σ (Fin.last n) ≫ C.δ (Fin.last (n+1)) = 𝟙 _ := by
          rw [← Fin.succ_last]
          exact C.δ_comp_σ_succ
        rw [Category.assoc,Hδ2 n _ (Fin.last (n+1)) (by simp),← Category.assoc,e,Category.id_comp]
        exact Htop n
      h_succ_comp_δ_castSucc_of_lt := fun {n} i j hij => by
        have h1 : i.castSucc.val < j.succ.val+1 := by
          have := Fin.le_def.mp hij
          simp only [Fin.val_castSucc,Fin.val_succ] at this ⊢
          omega
        have h2 : j.succ.val+1-1 = j.val+1 := by simp
        rw [Category.assoc,Hδ1 (n+1) _ _ h1,h2,← Category.assoc,C.δ_comp_σ_of_le hij,
          Category.assoc]
      h_succ_comp_δ_castSucc_succ := fun {n} j => by
        have h1 : j.castSucc.succ.val < j.succ.val+1 := by simp
        have h2 : ¬j.castSucc.succ.val < j.castSucc.val+1 := by simp
        have h3 : j.succ.val+1-1 = j.castSucc.val+1 := by simp
        have e1 : C.σ j.succ ≫ C.δ j.castSucc.succ = 𝟙 _ := by
          rw [Fin.succ_castSucc]
          exact C.δ_comp_σ_self
        have e2 : C.σ j.castSucc ≫ C.δ j.castSucc.succ = 𝟙 _ := C.δ_comp_σ_succ
        rw [Category.assoc,Category.assoc,Hδ1 (n+1) _ _ h1,Hδ2 (n+1) _ _ h2,h3,
          ← Category.assoc,← Category.assoc,e1,e2]
      h_castSucc_comp_δ_succ_of_lt := fun {n} i j hji => by
        have h1 : ¬i.succ.val < j.castSucc.val+1 := by
          have := Fin.lt_def.mp hji
          simp only [Fin.val_castSucc,Fin.val_succ] at this ⊢
          omega
        have h2 : j.castSucc.val+1 = j.val+1 := by simp
        rw [Category.assoc,Hδ2 (n+1) _ _ h1,← Category.assoc,C.δ_comp_σ_of_gt hji,
          Category.assoc,h2]
      h_comp_σ_castSucc_of_le := fun {n} i j hij => by
        have h1 : i.castSucc.val < j.val+1 := by
          have := Fin.le_def.mp hij
          simp only [Fin.val_castSucc]
          omega
        have h2 : j.succ.val+1 = j.val+1+1 := by simp
        rw [Category.assoc,Hσ1 (n+1) _ _ h1,← Category.assoc,C.σ_comp_σ hij,Category.assoc,h2]
      h_comp_σ_succ_of_lt := fun {n} i j hji => by
        have h1 : ¬i.succ.val < j.val+1 := by
          have := Fin.le_def.mp hji
          simp only [Fin.val_succ]
          omega
        have h2 : j.castSucc.val+1 = j.val+1 := by simp
        rw [Category.assoc,Hσ2 (n+1) _ _ h1,← Category.assoc,← C.σ_comp_σ hji,Category.assoc,h2] }
  intro x hx
  have hc := T.toChainHomotopy.comm n
  have hzero : ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{u}).map
      (0 : C ⟶ C)).f n = 0 := rfl
  have hid : ((AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{u}).map (𝟙 C)).f n =
      𝟙 _ := rfl
  rw [hzero,hid,add_zero] at hc
  cases n with
  | zero =>
    rw [prevD_eq (j' := 1) (w := by simp),dNext_eq_zero _ _ (by simp),zero_add,
      AlgebraicTopology.alternatingFaceMapComplex_obj_d] at hc
    exact ⟨_,(ConcreteCategory.congr_hom hc x).symm⟩
  | succ n =>
    rw [dNext_eq (i' := n) (w := by simp),prevD_eq (j' := n+2) (w := by simp),
      AlgebraicTopology.alternatingFaceMapComplex_obj_d,
      AlgebraicTopology.alternatingFaceMapComplex_obj_d] at hc
    have h := ConcreteCategory.congr_hom hc x
    have hx' : (AlgebraicTopology.AlternatingFaceMapComplex.objD C n).hom x = 0 := hx
    change (show C _⦋n+1⦌ from x) = (show C _⦋n+1⦌ from (T.toChainHomotopy.hom n (n+1)).hom
        ((AlgebraicTopology.AlternatingFaceMapComplex.objD C n).hom x)) +
      (show C _⦋n+1⦌ from (AlgebraicTopology.AlternatingFaceMapComplex.objD C (n+1)).hom
        ((T.toChainHomotopy.hom (n+1) (n+2)).hom x)) at h
    rw [hx',map_zero,zero_add] at h
    exact ⟨_,h.symm⟩

theorem cons_strictMono {s n : ℕ} (σ : Face s n) (h : 0 < σ 0) :
    StrictMono (Fin.cons 0 σ : Fin (s+2) → Fin (n+1)) := by
  intro a b hab
  induction b using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hab).elim
  | succ b =>
    induction a using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,Fin.cons_succ]
      exact h.trans_le (σ.monotone (Fin.zero_le _))
    | succ a =>
      rw [Fin.cons_succ,Fin.cons_succ]
      exact σ.strictMono (Fin.succ_lt_succ_iff.mp hab)

def consFace {s n : ℕ} (σ : Face s n) (h : 0 < σ 0) : Face (s+1) n :=
  OrderEmbedding.ofStrictMono _ (cons_strictMono σ h)

theorem consFace_apply {s n : ℕ} (σ : Face s n) (h : 0 < σ 0) (a : Fin (s+2)) :
    consFace σ h a = Fin.cons (α := fun _ => Fin (n+1)) 0 σ a := by
  rw [consFace,OrderEmbedding.coe_ofStrictMono]

def coneFace {s n : ℕ} {A : Type u} [AddCommGroup A] : (Face (s+1) n → A) →+ (Face s n → A) where
  toFun G σ := if h : 0 < σ 0 then G (consFace σ h) else 0
  map_zero' := funext fun σ => by
    simp only [Pi.zero_apply,dite_eq_ite,ite_self]
  map_add' F G := funext fun σ => by
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · rw [add_zero]

theorem cob_coneFace {A : Type u} [AddCommGroup A] {s n : ℕ} (G : Face (s+1) n → A)
    (hG : cob G = 0) : cob (coneFace G) = G := by
  funext τ
  rw [cob_apply]
  by_cases h0 : τ 0 = 0
  · rw [Fin.sum_univ_succ,Finset.sum_eq_zero,add_zero]
    · have h1 : 0 < ((face (0 : Fin (s+2))).trans τ) 0 := by
        change 0 < τ ((0 : Fin (s+2)).succAbove 0)
        rw [Fin.zero_succAbove,← h0]
        exact τ.strictMono (Fin.succ_pos _)
      rw [Fin.val_zero,pow_zero,one_smul]
      refine (dite_eq_left h1).trans (congrArg G (DFunLike.ext _ _ fun a => ?_))
      induction a using Fin.cases with
      | zero =>
        rw [consFace_apply,Fin.cons_zero]
        exact h0.symm
      | succ a =>
        rw [consFace_apply,Fin.cons_succ]
        change τ ((0 : Fin (s+2)).succAbove a) = τ a.succ
        rw [Fin.zero_succAbove]
    · intro i _
      have h1 : ¬0 < ((face i.succ).trans τ) 0 := by
        change ¬0 < τ (i.succ.succAbove 0)
        rw [Fin.succ_succAbove_zero,h0]
        exact lt_irrefl _
      change (-1:ℤ)^(i.succ).val • coneFace G ((face i.succ).trans τ) = 0
      rw [show coneFace G ((face i.succ).trans τ) = 0 from dite_eq_right h1,smul_zero]
  · have hpos : 0 < τ 0 := Fin.pos_iff_ne_zero.mpr h0
    let ρ : Face (s+2) n := consFace τ hpos
    have h := congrFun hG ρ
    rw [cob_apply,Fin.sum_univ_succ,Pi.zero_apply,Fin.val_zero,pow_zero,one_smul] at h
    have e0 : (face (0 : Fin (s+3))).trans ρ = τ := by
      refine DFunLike.ext _ _ fun a => ?_
      change consFace τ hpos ((0 : Fin (s+3)).succAbove a) = τ a
      rw [consFace_apply,Fin.zero_succAbove,Fin.cons_succ]
    have e : ∀ i : Fin (s+2), coneFace G ((face i).trans τ) = G ((face i.succ).trans ρ) := by
      intro i
      have h1 : 0 < ((face i).trans τ) 0 := hpos.trans_le (τ.monotone (Fin.zero_le _))
      refine (dite_eq_left h1).trans (congrArg G (DFunLike.ext _ _ fun a => ?_))
      induction a using Fin.cases with
      | zero =>
        change consFace ((face i).trans τ) h1 0 = consFace τ hpos (i.succ.succAbove 0)
        rw [consFace_apply,consFace_apply,Fin.succ_succAbove_zero,Fin.cons_zero,Fin.cons_zero]
      | succ a =>
        change consFace ((face i).trans τ) h1 a.succ = consFace τ hpos (i.succ.succAbove a.succ)
        rw [consFace_apply,consFace_apply,Fin.succ_succAbove_succ,Fin.cons_succ,Fin.cons_succ]
        rfl
    rw [e0] at h
    rw [eq_neg_of_add_eq_zero_left h,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [e,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,neg_neg]

theorem acyc_cocycles_succ (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ)
    (h : Acyc (cocycles s Y) n) : Acyc (cocycles (s+1) Y) (n+1) := by
  intro x hx
  have hinj : ∀ m, Function.Injective ((incl s Y).app m).hom := fun _ => Subtype.val_injective
  have hx' : bd (cocycles (s+1) Y) n x = 0 := hx
  let w0 : (cochains s Y) _⦋n+1⦌ := coneFace (A := Y _⦋n+1⦌) (s := s) x.val
  have hw : ((differential s Y).app (op ⦋n+1⦌)).hom w0 = x :=
    Subtype.ext (cob_coneFace (A := Y _⦋n+1⦌) x.val x.property)
  have hz : cob (bd (cochains s Y) n w0 : Face s n → Y _⦋n⦌) = 0 := by
    have h1 := bd_natural (differential s Y) n w0
    rw [hw,hx'] at h1
    exact (congrArg Subtype.val h1).symm
  let y : (cocycles s Y) _⦋n⦌ := ⟨bd (cochains s Y) n w0,hz⟩
  have hy : IsCyc (cocycles s Y) n y := by
    cases n with
    | zero => trivial
    | succ n =>
      change bd (cocycles s Y) n y = 0
      refine hinj _ ?_
      rw [← bd_natural,map_zero]
      exact bd_bd (cochains s Y) n w0
  obtain ⟨z,hz'⟩ := h y hy
  have hzd : bd (cochains s Y) n (((incl s Y).app _).hom z) = bd (cochains s Y) n w0 := by
    rw [bd_natural,hz']
    rfl
  have hc : IsCyc (cochains s Y) (n+1) (w0 - ((incl s Y).app _).hom z) := by
    change bd (cochains s Y) n _ = 0
    rw [map_sub,hzd,sub_self]
  obtain ⟨v,hv⟩ := acyc_cochains s Y (n+1) _ hc
  refine ⟨((differential s Y).app _).hom v,?_⟩
  rw [bd_natural,hv,map_sub,hw]
  have h0 : ((differential s Y).app (op ⦋n+1⦌)).hom (((incl s Y).app _).hom z) = 0 :=
    Subtype.ext z.property
  rw [h0,sub_zero]

theorem acyc_cocycles_zero (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (h : Acyc Y n) :
    Acyc (cocycles 0 Y) n := by
  have hcob : ∀ (m : SimplexCategoryᵒᵖ) (a : Y.obj m),
      (fun _ : Face 0 m.unop.len => a) ∈ cocycleSub 0 Y m := by
    intro m a
    change cob (fun _ : Face 0 m.unop.len => a) = 0
    funext τ
    rw [cob_apply,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_zsmul,
      add_neg_cancel,Pi.zero_apply]
  let c : Y ⟶ cocycles 0 Y :=
    { app := fun m => AddCommGrpCat.ofHom (
        { toFun := fun a : Y.obj m => (⟨fun _ => a,hcob m a⟩ : cocycleSub 0 Y m)
          map_zero' := rfl
          map_add' := fun _ _ => rfl })
      naturality := fun m m' f => by
        refine AddCommGrpCat.ext (fun a => Subtype.ext (funext fun σ => ?_))
        have h : StrictMono (fun x => f.unop.toOrderHom (σ x)) := by
          intro x y hxy
          rw [show x = y from Fin.ext (by omega)] at hxy
          exact (lt_irrefl _ hxy).elim
        change (Y.map f).hom a = pull (Y.map f).hom f.unop.toOrderHom (fun _ => a) σ
        rw [pull_apply,dite_eq_left h] }
  let v : ∀ m : ℕ, Face 0 m := fun m => OrderEmbedding.ofStrictMono (fun _ => 0) (fun x y hxy => by
    rw [show x = y from Fin.ext (by omega)] at hxy
    exact (lt_irrefl _ hxy).elim)
  have hsurj : ∀ (m : ℕ) (x : (cocycles 0 Y) _⦋m⦌),
      (c.app _).hom (x.val (v m)) = x := by
    intro m x
    refine Subtype.ext (funext fun σ => ?_)
    change x.val (v m) = x.val σ
    rcases eq_or_lt_of_le (Fin.zero_le (σ 0)) with h0 | h0
    · refine congrArg x.val (DFunLike.ext _ _ fun a => ?_)
      rw [show a = 0 from Fin.ext (by omega)]
      exact h0
    have hτ : StrictMono (![0,σ 0] : Fin 2 → Fin (m+1)) := by
      refine Fin.strictMono_iff_lt_succ.mpr (fun a => ?_)
      rw [show a = 0 from Fin.ext (by omega)]
      exact h0
    have h1 := congrFun (show cob x.val = 0 from x.property) (OrderEmbedding.ofStrictMono _ hτ)
    rw [cob_apply,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_zsmul,
      Pi.zero_apply,← sub_eq_add_neg,sub_eq_zero] at h1
    have e0 : (face (0 : Fin 2)).trans (OrderEmbedding.ofStrictMono _ hτ) = σ := by
      refine DFunLike.ext _ _ fun a => ?_
      rw [show a = 0 from Fin.ext (by omega)]
      rfl
    have e1 : (face (1 : Fin 2)).trans (OrderEmbedding.ofStrictMono _ hτ) = v m := by
      refine DFunLike.ext _ _ fun a => ?_
      rw [show a = 0 from Fin.ext (by omega)]
      rfl
    rw [e0,e1] at h1
    exact h1.symm
  have hinj : ∀ m : ℕ, Function.Injective (c.app (op ⦋m⦌)).hom :=
    fun m a b hab => congrFun (congrArg Subtype.val hab) (v m)
  intro x hx
  have hc : IsCyc Y n (x.val (v n)) := by
    cases n with
    | zero => trivial
    | succ n =>
      have h0 : bd (cocycles 0 Y) n x = 0 := hx
      change bd Y n _ = 0
      refine hinj n ?_
      rw [← bd_natural,hsurj,map_zero,h0]
  obtain ⟨w,hw⟩ := h _ hc
  refine ⟨(c.app _).hom w,?_⟩
  rw [bd_natural,hw,hsurj]

theorem acyc_cocycles (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (h : Acyc Y n) :
    Acyc (cocycles s Y) (n+s) := by
  induction s with
  | zero => exact acyc_cocycles_zero Y n h
  | succ s ih => exact acyc_cocycles_succ s Y (n+s) ih

theorem subsingleton_cocycles (s : ℕ) (Y : SimplicialObject AddCommGrpCat.{u}) (n : ℕ) (h : n < s) :
    Subsingleton ((cocycles s Y) _⦋n⦌) := by
  have : IsEmpty (Face s n) := by
    refine ⟨fun σ => ?_⟩
    have h1 := Fintype.card_le_of_injective σ σ.injective
    rw [Fintype.card_fin,Fintype.card_fin] at h1
    omega
  exact inferInstanceAs (Subsingleton (cocycleSub s Y (op ⦋n⦌)))

theorem acyc_of_constant (Y : SimplicialObject AddCommGrpCat.{u}) (A : AddCommGrpCat.{u})
    (e : Y ≅ (Functor.const _).obj A) (n : ℕ) (hn : n ≠ 0) : Acyc Y n := by
  refine acyc_of_iso e n ?_
  intro x hx
  have h : ∀ (m : ℕ) (y : A), bd ((Functor.const _).obj A) m y =
      (if Even (m+2) then (0:ℤ) else 1) • y := by
    intro m y
    rw [bd_apply]
    change ∑ i : Fin (m+2), (-1:ℤ)^i.val • y = _
    rw [← Finset.sum_smul,Fin.sum_univ_eq_sum_range (fun i => (-1:ℤ)^i),neg_one_geom_sum]
  cases n with
  | zero => exact (hn rfl).elim
  | succ m =>
    have hx' : (if Even (m+2) then (0:ℤ) else 1) • (x : A) = 0 := (h m x).symm.trans hx
    by_cases hm : Even (m+2)
    · refine ⟨x,(h (m+1) x).trans ?_⟩
      have h3 : ¬Even (m+1+2) := by
        rw [show m+1+2 = (m+2)+1 by omega,Nat.even_add_one]
        exact not_not_intro hm
      rw [ite_eq_right h3,one_smul]
    · rw [ite_eq_right hm,one_smul] at hx'
      exact ⟨0,(map_zero _).trans hx'.symm⟩

section Tower

variable (r : ℕ) (G : Type u) [AddCommGroup G]

def base : SimplicialObject AddCommGrpCat.{u} := (Functor.const _).obj (AddCommGrpCat.of G)

abbrev Z (n : SimplexCategoryᵒᵖ) : Type u := cocycleSub r (base G) n

def zmap {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : Z r G n →+ Z r G m :=
  ((cocycles r (base G)).map f).hom

abbrev QZ (n : SimplexCategoryᵒᵖ) : Type u := ℚ ⊗[ℤ] Z r G n

def qmap {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : QZ r G n →ₗ[ℚ] QZ r G m :=
  (zmap r G f).toIntLinearMap.baseChange ℚ

theorem qmap_id (n : SimplexCategoryᵒᵖ) : qmap r G (𝟙 n) = LinearMap.id := by
  have h : (zmap r G (𝟙 n)).toIntLinearMap = LinearMap.id :=
    LinearMap.ext (fun x => ConcreteCategory.congr_hom ((cocycles r (base G)).map_id n) x)
  rw [qmap,h,LinearMap.baseChange_id]

theorem qmap_comp {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    qmap r G (f ≫ g) = (qmap r G g).comp (qmap r G f) := by
  have h : (zmap r G (f ≫ g)).toIntLinearMap =
      (zmap r G g).toIntLinearMap.comp (zmap r G f).toIntLinearMap :=
    LinearMap.ext (fun x => ConcreteCategory.congr_hom ((cocycles r (base G)).map_comp f g) x)
  rw [qmap,qmap,qmap,h,LinearMap.baseChange_comp]

abbrev E (k : ℕ) (n : SimplexCategoryᵒᵖ) : Type u := ⨂[ℚ] _ : Fin k, QZ r G n

def emap (k : ℕ) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) : E r G k n →ₗ[ℚ] E r G k m :=
  PiTensorProduct.map (fun _ => qmap r G f)

theorem emap_tprod (k : ℕ) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : Fin k → QZ r G n) :
    emap r G k f (PiTensorProduct.tprod ℚ x) =
      PiTensorProduct.tprod ℚ (fun i => qmap r G f (x i)) :=
  PiTensorProduct.map_tprod _ _

def tensorObj (k : ℕ) : SimplicialObject AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of (E r G k n)
  map f := AddCommGrpCat.ofHom (emap r G k f).toAddMonoidHom
  map_id n := by
    refine AddCommGrpCat.ext (fun x => ?_)
    change PiTensorProduct.map (fun _ : Fin k => qmap r G (𝟙 n)) x = x
    rw [qmap_id,PiTensorProduct.map_id]
    rfl
  map_comp f g := by
    refine AddCommGrpCat.ext (fun x => ?_)
    change PiTensorProduct.map (fun _ : Fin k => qmap r G (f ≫ g)) x =
      PiTensorProduct.map (fun _ : Fin k => qmap r G g)
        (PiTensorProduct.map (fun _ : Fin k => qmap r G f) x)
    rw [qmap_comp,PiTensorProduct.map_comp]
    rfl

abbrev U : Type u := ℚ ⊗[ℤ] G

def coefObj (k : ℕ) : SimplicialObject AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of (U G ⊗[ℚ] E r G k n)
  map f := AddCommGrpCat.ofHom ((emap r G k f).lTensor (U G)).toAddMonoidHom
  map_id n := by
    refine AddCommGrpCat.ext (fun x => ?_)
    have h : emap r G k (𝟙 n) = LinearMap.id := by
      rw [emap,qmap_id,PiTensorProduct.map_id]
    change (emap r G k (𝟙 n)).lTensor (U G) x = x
    rw [h,LinearMap.lTensor_id]
    rfl
  map_comp f g := by
    refine AddCommGrpCat.ext (fun x => ?_)
    have h : emap r G k (f ≫ g) = (emap r G k g).comp (emap r G k f) := by
      rw [emap,qmap_comp,PiTensorProduct.map_comp]
      rfl
    change (emap r G k (f ≫ g)).lTensor (U G) x =
      (emap r G k g).lTensor (U G) ((emap r G k f).lTensor (U G) x)
    rw [h,LinearMap.lTensor_comp]
    rfl

theorem acyc_coefObj (k n : ℕ) (h : Acyc (tensorObj r G k) n) : Acyc (coefObj r G k) n := by
  let d : ∀ m, E r G k (op ⦋m+1⦌) →ₗ[ℚ] E r G k (op ⦋m⦌) := fun m =>
    ∑ i : Fin (m+2), (-1:ℤ)^i.val • emap r G k (SimplexCategory.δ i).op
  have hd : ∀ (m : ℕ) (x : (tensorObj r G k) _⦋m+1⦌), bd (tensorObj r G k) m x = d m x := by
    intro m x
    rw [bd_apply]
    have e2 := LinearMap.sum_apply Finset.univ
      (fun i : Fin (m+2) => (-1:ℤ)^i.val • emap r G k (SimplexCategory.δ i).op)
      (show E r G k (op ⦋m+1⦌) from x)
    exact (e2.trans (Finset.sum_congr rfl fun i _ => rfl)).symm
  have hd' : ∀ (m : ℕ) (x : (coefObj r G k) _⦋m+1⦌),
      bd (coefObj r G k) m x = (d m).lTensor (U G) x := by
    intro m x
    have e : (d m).lTensor (U G) =
        ∑ i : Fin (m+2), (-1:ℤ)^i.val • (emap r G k (SimplexCategory.δ i).op).lTensor (U G) := by
      change LinearMap.lTensorHom (U G) (d m) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_zsmul]
      rfl
    rw [bd_apply,e]
    have e2 := LinearMap.sum_apply Finset.univ
      (fun i : Fin (m+2) => (-1:ℤ)^i.val •
        (emap r G k (SimplexCategory.δ i).op).lTensor (U G))
      (show U G ⊗[ℚ] E r G k (op ⦋m+1⦌) from x)
    exact (e2.trans (Finset.sum_congr rfl fun i _ => rfl)).symm
  cases n with
  | zero =>
    have hs : Function.Surjective (d 0) := by
      intro x
      obtain ⟨w,hw⟩ := h x trivial
      exact ⟨w,(hd 0 w).symm.trans hw⟩
    intro x _
    obtain ⟨w,hw⟩ := LinearMap.lTensor_surjective (U G) hs x
    exact ⟨w,(hd' 0 w).trans hw⟩
  | succ n =>
    have hex : Function.Exact (d (n+1)) (d n) := by
      intro x
      constructor
      · intro hx
        obtain ⟨w,hw⟩ := h x ((hd n x).trans hx)
        exact ⟨w,(hd (n+1) w).symm.trans hw⟩
      · rintro ⟨w,rfl⟩
        exact (hd n _).symm.trans ((congrArg (bd (tensorObj r G k) n) (hd (n+1) w).symm).trans
          (bd_bd (tensorObj r G k) n w))
    intro x hx
    have hx' : (d n).lTensor (U G) x = 0 := (hd' n x).symm.trans hx
    obtain ⟨w,hw⟩ := ((Module.Flat.lTensor_exact (U G) hex) x).mp hx'
    exact ⟨w,(hd' (n+1) w).trans hw⟩

end Tower

section Split

variable {s : ℕ} {G : Type u} [AddCommGroup G]

def baseFace (n : ℕ) (b : Face s n) : G →+ Z (s+1) G (op ⦋n⦌) where
  toFun g := ⟨cob (Pi.single b g),cob_cob _⟩
  map_zero' := Subtype.ext (by
    change cob (Pi.single b (0:G)) = 0
    rw [Pi.single_zero,map_zero])
  map_add' x y := Subtype.ext (by
    change cob (Pi.single b (x+y)) = cob (Pi.single b x) + cob (Pi.single b y)
    rw [← map_add,← Pi.single_add])

def faceSign (n : ℕ) (b : Face s n) (c : Face (s+1) n) : ℤ :=
  ∑ i : Fin (s+2), (-1:ℤ)^i.val • if (face i).trans c = b then (1:ℤ) else 0

theorem cob_single_apply {n : ℕ} {A : Type u} [AddCommGroup A] (b : Face s n) (g : A)
    (c : Face (s+1) n) : cob (Pi.single b g) c = faceSign n b c • g := by
  rw [cob_apply,faceSign,Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Pi.single_apply,smul_assoc,ite_smul,one_smul,zero_smul]

theorem reconstruct {n : ℕ} {A : Type u} [AddCommGroup A] (F : Face (s+1) n → A) (hF : cob F = 0)
    (c : Face (s+1) n) : ∑ b : Face s n, faceSign n b c • coneFace F b = F c := by
  have h : ∑ b : Face s n, cob (Pi.single b (coneFace F b)) = F := by
    rw [← map_sum,Finset.univ_sum_single,cob_coneFace F hF]
  conv_rhs => rw [← h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl (fun b _ => (cob_single_apply b _ c).symm)

end Split

section Iso

variable (s : ℕ) (G : Type u) [AddCommGroup G]

def qeval {n : SimplexCategoryᵒᵖ} (c : Face (s+1) n.unop.len) : QZ (s+1) G n →ₗ[ℚ] U G :=
  ((Pi.evalAddMonoidHom (fun _ => G) c).comp
    (cocycleSub (s+1) (base G) n).subtype).toIntLinearMap.baseChange ℚ

theorem qeval_tmul {n : SimplexCategoryᵒᵖ} (c : Face (s+1) n.unop.len) (q : ℚ) (z : Z (s+1) G n) :
    qeval s G c (q ⊗ₜ z) = q ⊗ₜ z.val c := rfl

def qbase (n : ℕ) (b : Face s n) : U G →ₗ[ℚ] QZ (s+1) G (op ⦋n⦌) :=
  (baseFace (G := G) n b).toIntLinearMap.baseChange ℚ

theorem qbase_tmul (n : ℕ) (b : Face s n) (q : ℚ) (g : G) :
    qbase s G n b (q ⊗ₜ g) = q ⊗ₜ baseFace n b g := rfl

theorem qeval_qbase {n : ℕ} (b : Face s n) (c : Face (s+1) n) (u : U G) :
    qeval s G (n := op ⦋n⦌) c (qbase s G n b u) = faceSign n b c • u := by
  induction u using TensorProduct.inductionOn with
  | tmul q g =>
    rw [qbase_tmul,qeval_tmul]
    have e : (baseFace n b g).val c = faceSign n b c • g := cob_single_apply b g c
    exact (congrArg (fun a : G => q ⊗ₜ[ℤ] a) e).trans (TensorProduct.tmul_smul _ _ _)
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

def coneEval {n : ℕ} (b : Face s n) : QZ (s+1) G (op ⦋n⦌) →ₗ[ℚ] U G :=
  if h : 0 < b 0 then qeval s G (n := op ⦋n⦌) (consFace b h) else 0

theorem sum_qbase_coneEval (n : ℕ) (x : QZ (s+1) G (op ⦋n⦌)) :
    ∑ b : Face s n, qbase s G n b (coneEval s G b x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul q z =>
    have h : ∀ b : Face s n, qbase s G n b (coneEval s G b (q ⊗ₜ z)) =
        q ⊗ₜ baseFace n b (coneFace (A := G) (s := s) (n := n) z.val b) := by
      intro b
      unfold coneEval
      by_cases h : 0 < b 0
      · rw [dite_eq_left h]
        change qbase s G n b (q ⊗ₜ z.val (consFace b h)) = _
        refine (qbase_tmul s G n b q _).trans ?_
        have e : coneFace (A := G) (s := s) (n := n) z.val b = z.val (consFace b h) :=
          dite_eq_left h
        exact congrArg (fun g => q ⊗ₜ baseFace n b g) e.symm
      · rw [dite_eq_right h,LinearMap.zero_apply,map_zero]
        have e : coneFace (A := G) (s := s) (n := n) z.val b = 0 := dite_eq_right h
        rw [e,map_zero,TensorProduct.tmul_zero]
    rw [Finset.sum_congr rfl (fun b _ => h b),← TensorProduct.tmul_sum]
    refine congrArg (fun z => q ⊗ₜ[ℤ] z) (Subtype.ext ?_)
    rw [AddSubgroup.val_finsetSum]
    change ∑ b : Face s n, cob (Pi.single b (coneFace (A := G) (s := s) (n := n) z.val b)) = z.val
    rw [← map_sum,Finset.univ_sum_single]
    exact cob_coneFace (A := G) (s := s) (n := n) z.val z.property
  | add x y hx hy =>
    simp only [map_add,Finset.sum_add_distrib,hx,hy]

def uncons (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    E (s+1) G (k+1) n →ₗ[ℚ] QZ (s+1) G n ⊗[ℚ] E (s+1) G k n :=
  PiTensorProduct.lift (LinearMap.uncurryLeft
    ({ toFun := fun a => (TensorProduct.mk ℚ (QZ (s+1) G n) (E (s+1) G k n) a).compMultilinearMap
          (PiTensorProduct.tprod ℚ)
       map_add' := fun a b => by
          refine MultilinearMap.ext (fun x => ?_)
          simp only [LinearMap.compMultilinearMap_apply,TensorProduct.mk_apply,
            add_apply,TensorProduct.add_tmul]
       map_smul' := fun q a => by
          refine MultilinearMap.ext (fun x => ?_)
          simp only [LinearMap.compMultilinearMap_apply,TensorProduct.mk_apply,
            smul_apply,TensorProduct.smul_tmul',RingHom.id_apply] } :
      QZ (s+1) G n →ₗ[ℚ] MultilinearMap ℚ (fun _ : Fin k => QZ (s+1) G n)
        (QZ (s+1) G n ⊗[ℚ] E (s+1) G k n)))

theorem uncons_tprod (k : ℕ) (n : SimplexCategoryᵒᵖ) (x : Fin (k+1) → QZ (s+1) G n) :
    uncons s G k n (PiTensorProduct.tprod ℚ x) =
      x 0 ⊗ₜ PiTensorProduct.tprod ℚ (fun i : Fin k => x i.succ) := by
  rw [uncons,PiTensorProduct.lift.tprod]
  rfl

def consMap (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    QZ (s+1) G n ⊗[ℚ] E (s+1) G k n →ₗ[ℚ] E (s+1) G (k+1) n :=
  TensorProduct.lift (PiTensorProduct.lift.toLinearMap ∘ₗ
    (PiTensorProduct.tprod ℚ (s := fun _ : Fin (k+1) => QZ (s+1) G n)).curryLeft)

theorem consMap_tprod (k : ℕ) (n : SimplexCategoryᵒᵖ) (a : QZ (s+1) G n)
    (y : Fin k → QZ (s+1) G n) :
    consMap s G k n (a ⊗ₜ PiTensorProduct.tprod ℚ y) =
      PiTensorProduct.tprod ℚ (Fin.cons a y : Fin (k+1) → QZ (s+1) G n) := by
  rw [consMap,TensorProduct.lift.tmul,LinearMap.comp_apply,LinearEquiv.coe_coe,
    PiTensorProduct.lift.tprod]
  rfl

theorem consMap_uncons (k : ℕ) (n : SimplexCategoryᵒᵖ) (x : E (s+1) G (k+1) n) :
    consMap s G k n (uncons s G k n x) = x := by
  have h : (consMap s G k n).comp (uncons s G k n) = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext (fun x => ?_))
    change consMap s G k n (uncons s G k n (PiTensorProduct.tprod ℚ x)) =
      PiTensorProduct.tprod ℚ x
    rw [uncons_tprod,consMap_tprod]
    exact congrArg _ (Fin.cons_self_tail x)
  exact LinearMap.congr_fun h x

theorem uncons_consMap (k : ℕ) (n : SimplexCategoryᵒᵖ)
    (x : QZ (s+1) G n ⊗[ℚ] E (s+1) G k n) : uncons s G k n (consMap s G k n x) = x := by
  have h : (uncons s G k n).comp (consMap s G k n) = LinearMap.id := by
    refine TensorProduct.ext (LinearMap.ext (fun a => PiTensorProduct.ext
      (MultilinearMap.ext (fun y => ?_))))
    change uncons s G k n (consMap s G k n (a ⊗ₜ PiTensorProduct.tprod ℚ y)) =
      a ⊗ₜ PiTensorProduct.tprod ℚ y
    rw [consMap_tprod,uncons_tprod]
    simp only [Fin.cons_zero,Fin.cons_succ]
  exact LinearMap.congr_fun h x

theorem uncons_emap (k : ℕ) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : E (s+1) G (k+1) n) :
    uncons s G k m (emap (s+1) G (k+1) f x) =
      TensorProduct.map (qmap (s+1) G f) (emap (s+1) G k f) (uncons s G k n x) := by
  have h : (uncons s G k m).comp (emap (s+1) G (k+1) f) =
      (TensorProduct.map (qmap (s+1) G f) (emap (s+1) G k f)).comp (uncons s G k n) := by
    refine PiTensorProduct.ext (MultilinearMap.ext (fun x => ?_))
    change uncons s G k m (emap (s+1) G (k+1) f (PiTensorProduct.tprod ℚ x)) =
      TensorProduct.map (qmap (s+1) G f) (emap (s+1) G k f)
        (uncons s G k n (PiTensorProduct.tprod ℚ x))
    rw [emap_tprod,uncons_tprod,uncons_tprod,TensorProduct.map_tmul,emap_tprod]
  exact LinearMap.congr_fun h x

def theta (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    E (s+1) G (k+1) n →+ (Face (s+1) n.unop.len → U G ⊗[ℚ] E (s+1) G k n) where
  toFun x c := (qeval s G c).rTensor (E (s+1) G k n) (uncons s G k n x)
  map_zero' := funext fun c => by rw [map_zero,map_zero,Pi.zero_apply]
  map_add' x y := funext fun c => by rw [map_add,map_add,Pi.add_apply]

theorem cob_theta (k : ℕ) (n : SimplexCategoryᵒᵖ) (x : E (s+1) G (k+1) n) :
    cob (theta s G k n x) = 0 := by
  funext τ
  have h : ∑ i : Fin (s+3), (-1:ℤ)^i.val • qeval s G (n := n) ((face i).trans τ) = 0 := by
    refine TensorProduct.AlgebraTensorModule.ext (fun q z => ?_)
    rw [LinearMap.sum_apply,LinearMap.zero_apply]
    let v : Face (s+1) n.unop.len → G := z.val
    have e : ∀ i : Fin (s+3), ((-1:ℤ)^i.val • qeval s G (n := n) ((face i).trans τ)) (q ⊗ₜ z) =
        q ⊗ₜ[ℤ] ((-1:ℤ)^i.val • v ((face i).trans τ)) := by
      intro i
      rw [LinearMap.smul_apply,qeval_tmul]
      exact (TensorProduct.tmul_smul (M := ℚ) (N := G) _ _ _).symm
    refine (Finset.sum_congr rfl (fun i _ => e i)).trans ?_
    refine (TensorProduct.tmul_sum (R := ℤ) (M := ℚ) (N := G) q Finset.univ
      (fun i : Fin (s+3) => (-1:ℤ)^i.val • v ((face i).trans τ))).symm.trans ?_
    have hz : ∑ i : Fin (s+3), (-1:ℤ)^i.val • v ((face i).trans τ) = 0 :=
      congrFun (show cob v = 0 from z.property) τ
    exact (congrArg (fun a : G => q ⊗ₜ[ℤ] a) hz).trans (TensorProduct.tmul_zero _ _)
  have h' := congrArg (fun f : QZ (s+1) G n →ₗ[ℚ] U G =>
    LinearMap.rTensorHom (E (s+1) G k n) f (uncons s G k n x)) h
  simp only [map_sum,map_zsmul,map_zero,LinearMap.sum_apply,
    LinearMap.zero_apply] at h'
  exact h'

def rho (k : ℕ) (n : ℕ) (F : Face (s+1) n → U G ⊗[ℚ] E (s+1) G k (op ⦋n⦌)) :
    E (s+1) G (k+1) (op ⦋n⦌) :=
  consMap s G k (op ⦋n⦌)
    (∑ b : Face s n, (qbase s G n b).rTensor (E (s+1) G k (op ⦋n⦌)) (coneFace F b))

theorem theta_rho (k n : ℕ) (F : Face (s+1) n → U G ⊗[ℚ] E (s+1) G k (op ⦋n⦌))
    (hF : cob F = 0) : theta s G k (op ⦋n⦌) (rho s G k n F) = F := by
  funext c
  change (qeval s G (n := op ⦋n⦌) c).rTensor _ (uncons s G k _ (rho s G k n F)) = F c
  rw [rho,uncons_consMap,map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun b _ => ?_)) (reconstruct F hF c)
  have h : ∀ y : U G ⊗[ℚ] E (s+1) G k (op ⦋n⦌),
      (qeval s G (n := op ⦋n⦌) c).rTensor _ ((qbase s G n b).rTensor _ y) = faceSign n b c • y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul u e => rw [LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,qeval_qbase,
        TensorProduct.smul_tmul']
    | add x y hx hy =>
      rw [map_add,map_add,hx,hy]
      exact (smul_add _ _ _).symm
  exact h _

theorem rho_theta (k n : ℕ) (x : E (s+1) G (k+1) (op ⦋n⦌)) :
    rho s G k n (theta s G k (op ⦋n⦌) x) = x := by
  have h : ∀ b : Face s n, (qbase s G n b).rTensor (E (s+1) G k (op ⦋n⦌))
        (coneFace (theta s G k (op ⦋n⦌) x) b) =
      ((qbase s G n b).comp (coneEval s G b)).rTensor _ (uncons s G k _ x) := by
    intro b
    rw [LinearMap.rTensor_comp_apply]
    refine congrArg _ ?_
    unfold coneEval
    by_cases hb : 0 < b 0
    · rw [dite_eq_left hb]
      exact dite_eq_left hb
    · rw [dite_eq_right hb,LinearMap.rTensor_zero,LinearMap.zero_apply]
      exact dite_eq_right hb
  have hsum : ∑ b : Face s n, (qbase s G n b).comp (coneEval s G b) = LinearMap.id := by
    refine LinearMap.ext (fun y => ?_)
    rw [LinearMap.sum_apply]
    exact sum_qbase_coneEval s G n y
  have h' := congrArg (fun f : QZ (s+1) G (op ⦋n⦌) →ₗ[ℚ] QZ (s+1) G (op ⦋n⦌) =>
    LinearMap.rTensorHom (E (s+1) G k (op ⦋n⦌)) f (uncons s G k _ x)) hsum
  simp only [map_sum,LinearMap.sum_apply] at h'
  rw [rho,Finset.sum_congr rfl (fun b _ => h b)]
  refine Eq.trans (congrArg _ (h'.trans ?_)) (consMap_uncons s G k _ x)
  change (LinearMap.id : QZ (s+1) G (op ⦋n⦌) →ₗ[ℚ] _).rTensor _ (uncons s G k _ x) = _
  rw [LinearMap.rTensor_id,LinearMap.id_apply]

theorem qeval_qmap {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (c : Face (s+1) m.unop.len) :
    (qeval s G c).comp (qmap (s+1) G f) =
      if h : StrictMono (fun a => f.unop.toOrderHom (c a)) then
        qeval s G (n := n) (OrderEmbedding.ofStrictMono _ h) else 0 := by
  refine TensorProduct.AlgebraTensorModule.ext (fun q z => ?_)
  have e : (qeval s G c).comp (qmap (s+1) G f) (q ⊗ₜ z) = q ⊗ₜ (zmap (s+1) G f z).val c := rfl
  rw [e]
  have e' : (zmap (s+1) G f z).val c =
      pull ((base G).map f).hom f.unop.toOrderHom z.val c := rfl
  rw [e',pull_apply]
  split_ifs with h
  · rfl
  · exact TensorProduct.tmul_zero _ _

def thetaEquiv (k n : ℕ) : E (s+1) G (k+1) (op ⦋n⦌) ≃+
    cocycleSub (s+1) (coefObj (s+1) G k) (op ⦋n⦌) where
  toFun x := ⟨theta s G k (op ⦋n⦌) x,cob_theta s G k _ x⟩
  invFun F := rho s G k n F.val
  left_inv x := rho_theta s G k n x
  right_inv F := Subtype.ext (theta_rho s G k n F.val F.property)
  map_add' x y := Subtype.ext (map_add (theta s G k (op ⦋n⦌)) x y)

def tensorIso (k : ℕ) : tensorObj (s+1) G (k+1) ≅ cocycles (s+1) (coefObj (s+1) G k) :=
  NatIso.ofComponents (fun n => (thetaEquiv s G k n.unop.len).toAddCommGrpIso) (fun {n m} f => by
    refine AddCommGrpCat.ext (fun x => Subtype.ext (funext fun c => ?_))
    change (qeval s G (n := m) c).rTensor _ (uncons s G k m
        (emap (s+1) G (k+1) f (show E (s+1) G (k+1) n from x))) =
      pull ((coefObj (s+1) G k).map f).hom f.unop.toOrderHom (theta s G k n x) c
    rw [uncons_emap s G k f (show E (s+1) G (k+1) n from x)]
    refine Eq.trans ?_ (pull_apply _ _ _ _).symm
    have h1 : ∀ y : QZ (s+1) G n ⊗[ℚ] E (s+1) G k n,
        (qeval s G (n := m) c).rTensor _
          (TensorProduct.map (qmap (s+1) G f) (emap (s+1) G k f) y) =
        TensorProduct.map ((qeval s G (n := m) c).comp (qmap (s+1) G f)) (emap (s+1) G k f) y := by
      intro y
      rw [LinearMap.rTensor,← LinearMap.comp_apply,← TensorProduct.map_comp,LinearMap.id_comp]
    refine (h1 _).trans ?_
    rw [qeval_qmap]
    split_ifs with h
    · have h2 : ∀ y : QZ (s+1) G n ⊗[ℚ] E (s+1) G k n,
          TensorProduct.map (qeval s G (n := n) (OrderEmbedding.ofStrictMono _ h))
              (emap (s+1) G k f) y =
            (emap (s+1) G k f).lTensor (U G)
              ((qeval s G (n := n) (OrderEmbedding.ofStrictMono _ h)).rTensor _ y) := by
        intro y
        induction y using TensorProduct.inductionOn with
        | tmul a e => rfl
        | add y z hy hz => simp only [map_add,hy,hz]
      exact h2 _
    · rw [TensorProduct.map_zero_left,LinearMap.zero_apply]
      rfl)

def emptyIso : tensorObj (s+1) G 0 ≅
    (Functor.const SimplexCategoryᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℚ)) :=
  NatIso.ofComponents (fun n => ((PiTensorProduct.isEmptyEquiv (R := ℚ)
      (s := fun _ : Fin 0 => QZ (s+1) G n) (Fin 0)).toAddEquiv.trans
        AddEquiv.ulift.symm).toAddCommGrpIso) (fun {n m} f => by
    refine AddCommGrpCat.ext (fun x => ?_)
    change ULift.up (PiTensorProduct.isEmptyEquiv (Fin 0) (emap (s+1) G 0 f x)) =
      ULift.up (PiTensorProduct.isEmptyEquiv (Fin 0) x)
    have h : (PiTensorProduct.isEmptyEquiv (R := ℚ) (s := fun _ : Fin 0 => QZ (s+1) G m)
        (Fin 0)).toLinearMap.comp (emap (s+1) G 0 f) =
        (PiTensorProduct.isEmptyEquiv (R := ℚ) (s := fun _ : Fin 0 => QZ (s+1) G n)
          (Fin 0)).toLinearMap := by
      refine PiTensorProduct.ext (MultilinearMap.ext (fun x => ?_))
      change PiTensorProduct.isEmptyEquiv (Fin 0) (emap (s+1) G 0 f (PiTensorProduct.tprod ℚ x)) =
        PiTensorProduct.isEmptyEquiv (Fin 0) (PiTensorProduct.tprod ℚ x)
      rw [emap_tprod,PiTensorProduct.isEmptyEquiv_apply_tprod,
        PiTensorProduct.isEmptyEquiv_apply_tprod]
    exact congrArg ULift.up (LinearMap.congr_fun h x))

theorem acyc_tensorObj (k n : ℕ) (hn : n ≠ k*(s+1)) : Acyc (tensorObj (s+1) G k) n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_mul] at hn
    exact acyc_of_constant _ _ (emptyIso s G) n hn
  | succ k ih =>
    refine acyc_of_iso (tensorIso s G k) n ?_
    by_cases h : n < s+1
    · have := subsingleton_cocycles (s+1) (coefObj (s+1) G k) n h
      exact acyc_of_subsingleton _ n
    · obtain ⟨m,rfl⟩ : ∃ m, n = m+(s+1) := ⟨n-(s+1),by omega⟩
      refine acyc_cocycles (s+1) _ m (acyc_coefObj (s+1) G k m (ih m (fun e => hn ?_)))
      rw [e,Nat.succ_mul]

theorem tensor_exact (k n : ℕ) (hn : n+1 ≠ k*(s+1)) (x : E (s+1) G k (op ⦋n+1⦌))
    (hx : ∑ i : Fin (n+2), (-1:ℤ)^i.val • emap (s+1) G k (SimplexCategory.δ i).op x = 0) :
    ∃ w : E (s+1) G k (op ⦋n+2⦌),
      ∑ i : Fin (n+3), (-1:ℤ)^i.val • emap (s+1) G k (SimplexCategory.δ i).op w = x := by
  have h : ∀ (m : ℕ) (y : E (s+1) G k (op ⦋m+1⦌)), bd (tensorObj (s+1) G k) m y =
      ∑ i : Fin (m+2), (-1:ℤ)^i.val • emap (s+1) G k (SimplexCategory.δ i).op y := by
    intro m y
    exact (bd_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => rfl)
  obtain ⟨w,hw⟩ := acyc_tensorObj s G k (n+1) hn x ((h n x).trans hx)
  exact ⟨w,(h (n+1) w).symm.trans hw⟩

end Iso

end Novikov.MultiCocycle
