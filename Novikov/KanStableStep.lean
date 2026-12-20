module

public import Novikov.KanHomotopyAddition
public import Novikov.KanShuffle

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Classical Simplicial

namespace Novikov

universe u

variable (X : SemiSimplexCategoryᵒᵖ ⥤ Type u)

structure PointedKan where
  pt : ∀ n : ℕ, X.obj (op ⦋n⦌ₛ)
  sface_pt : ∀ (n m : ℕ) (f : Fin (m+1) ↪o Fin (n+1)), sface X f (pt n) = pt m
  kan : ∀ (n : ℕ) (i : Fin (n+2)) (y : Fin (n+2) → X.obj (op ⦋n⦌ₛ)),
    (∀ j l, j ≠ i → l ≠ i → ∀ (m : ℕ) (f g : Fin (m+1) ↪o Fin (n+1)),
      f.trans (cofaceEmb j) = g.trans (cofaceEmb l) → sface X f (y j) = sface X g (y l)) →
    ∃ x : X.obj (op ⦋n+1⦌ₛ), ∀ j, j ≠ i → sface X (cofaceEmb j) x = y j

theorem succAbove_le_of_coface_eq {m n : ℕ} (f g : Fin (m+1) ↪o Fin (n+1)) {j l : Fin (n+2)}
    (hjl : j ≠ l) (h : f.trans (cofaceEmb j) = g.trans (cofaceEmb l)) : m+1 ≤ n := by
  have h1 : chainImage (f.trans (cofaceEmb j)) ⊆ (Finset.univ.erase j).erase l := by
    intro x hx
    obtain ⟨a,rfl⟩ := (mem_chainImage _ _).mp hx
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩⟩
    · rw [h]
      exact Fin.succAbove_ne l (g a)
    · exact Fin.succAbove_ne j (f a)
  have h2 := Finset.card_le_card h1
  rw [chainImage_card,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjl.symm,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at h2
  omega

theorem emb_trans_cancel {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    (φ : β ↪o γ) (f g : α ↪o β) (h : f.trans φ = g.trans φ) : f = g :=
  DFunLike.ext _ _ fun a => φ.injective (DFunLike.congr_fun h a)

theorem exists_emb_factor {α β γ : Type*} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
    (φ : β ↪o γ) (c : α ↪o γ) (h : ∀ a, ∃ b, φ b = c a) : ∃ c' : α ↪o β, c'.trans φ = c := by
  choose f hf using h
  refine ⟨OrderEmbedding.ofMapLEIff f (fun a b => ?_),DFunLike.ext _ _ hf⟩
  rw [← φ.le_iff_le,hf,hf,c.le_iff_le]

theorem emb_self {n : ℕ} (e : Fin (n+1) ↪o Fin (n+1)) : e = RelEmbedding.refl _ :=
  DFunLike.ext _ _ fun _ => le_antisymm e.strictMono.apply_le e.strictMono.le_apply

theorem exists_coface_factor {a n : ℕ} (e : Fin (a+1) ↪o Fin (n+2)) (j : Fin (n+2))
    (h : ∀ x, e x ≠ j) : ∃ e' : Fin (a+1) ↪o Fin (n+1), e'.trans (cofaceEmb j) = e :=
  exists_emb_factor (cofaceEmb j) e (fun x => Fin.exists_succAbove_eq (h x))

theorem exists_missed_ne {a n : ℕ} (e : Fin (a+1) ↪o Fin (n+2)) (h : a < n) (i : Fin (n+2)) :
    ∃ j, j ≠ i ∧ ∀ x, e x ≠ j := by
  by_contra hc
  push Not at hc
  have h1 : Finset.univ.erase i ⊆ chainImage e := fun j hj =>
    (mem_chainImage _ _).mpr (hc j (Finset.mem_erase.mp hj).1)
  have h2 := Finset.card_le_card h1
  rw [chainImage_card,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    Fintype.card_fin] at h2
  omega

theorem exists_eq_coface {n : ℕ} (e : Fin (n+1) ↪o Fin (n+2)) : ∃ j, e = cofaceEmb j := by
  obtain ⟨j,hj⟩ : ∃ j, ∀ x, e x ≠ j := by
    by_contra hc
    push Not at hc
    have h := Fintype.card_le_of_surjective e hc
    simp only [Fintype.card_fin] at h
    omega
  obtain ⟨e',he'⟩ := exists_coface_factor e j hj
  refine ⟨j,?_⟩
  rw [← he',emb_self e']
  rfl

theorem coface_comm {n : ℕ} (a b : Fin (n+2)) (h : a ≤ b) :
    (cofaceEmb a).trans (cofaceEmb b.succ) = (cofaceEmb b).trans (cofaceEmb a.castSucc) := by
  refine DFunLike.ext _ _ (fun t => ?_)
  change b.succ.succAbove (a.succAbove t) = a.castSucc.succAbove (b.succAbove t)
  have h1 := Fin.succAbove_succAbove_succAbove_predAbove b.succ a t
  have h2 : b.succ.succAbove a = a.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)
  have h3 : a.predAbove b.succ = b := by
    rw [Fin.predAbove_of_castSucc_lt a b.succ (Fin.castSucc_lt_succ_iff.mpr h),Fin.pred_succ]
  rw [h2,h3] at h1
  exact h1.symm

theorem coface_eq_of_lt {n : ℕ} {j l : Fin (n+3)} (hjl : j < l) (p s : Fin (n+2))
    (hps : (cofaceEmb p).trans (cofaceEmb j) = (cofaceEmb s).trans (cofaceEmb l)) :
    p.val+1 = l.val ∧ s.val = j.val := by
  have hn : ∀ t, j.succAbove (p.succAbove t) = l.succAbove (s.succAbove t) :=
    fun t => DFunLike.congr_fun hps t
  have hp : j.succAbove p = l := by
    obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (x:=l) (y:=j) (ne_of_gt hjl)
    by_cases hxp : x = p
    · rw [← hxp,hx]
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hxp
    have h1 := hn t
    rw [ht,hx] at h1
    exact (Fin.succAbove_ne l _ h1.symm).elim
  have hs : l.succAbove s = j := by
    obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (x:=j) (y:=l) (ne_of_lt hjl)
    by_cases hxs : x = s
    · rw [← hxs,hx]
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hxs
    have h1 := hn t
    rw [ht,hx] at h1
    exact (Fin.succAbove_ne j _ h1).elim
  have h4 : j.val < l.val := hjl
  constructor
  · have h1 : ¬p.castSucc < j := by
      intro hc
      rw [Fin.succAbove_of_castSucc_lt _ _ hc] at hp
      have h2 := congrArg Fin.val hp
      have h3 : p.val < j.val := hc
      rw [Fin.val_castSucc] at h2
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h1)] at hp
    exact congrArg Fin.val hp
  · have h1 : s.castSucc < l := by
      by_contra hc
      rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc)] at hs
      have h2 := congrArg Fin.val hs
      have h3 : l.val ≤ s.val := not_lt.mp hc
      rw [Fin.val_succ] at h2
      omega
    rw [Fin.succAbove_of_castSucc_lt _ _ h1] at hs
    exact congrArg Fin.val hs

variable {X}

def Reduced (K : PointedKan X) (r : ℕ) : Prop :=
  ∀ n < r, ∀ x : X.obj (op ⦋n⦌ₛ), x = K.pt n

def hornSystem (K : PointedKan X) (r : ℕ) (hred : Reduced K r) :
    HornSystem r (X.obj (op ⦋r⦌ₛ)) where
  base := K.pt r
  Fills t := ∃ W : X.obj (op ⦋r+1⦌ₛ), ∀ i, sface X (cofaceEmb i) W = t i
  fills_base := ⟨K.pt _,fun _ => K.sface_pt _ _ _⟩
  exists_fills j t := by
    obtain ⟨x,hx⟩ := K.kan r j t (fun a b _ _ m f g hfg => by
      by_cases hab : a = b
      · subst hab
        rw [emb_trans_cancel _ _ _ hfg]
      · have hm : m < r := succAbove_le_of_coface_eq f g hab hfg
        exact (hred m hm _).trans (hred m hm _).symm)
    refine ⟨sface X (cofaceEmb j) x,x,fun i => ?_⟩
    by_cases h : i = j
    · rw [h,Function.update_self]
    · rw [Function.update_of_ne h,hx i h]
  fills_row f k₀ hk₀ h := by
    have hW : ∀ k : Fin (r+3), k.val ≠ k₀ → ∃ W : X.obj (op ⦋r+1⦌ₛ),
        ∀ i, sface X (cofaceEmb i) W = hornRow r f k.val i :=
      fun k hk => h k.val (by omega) hk
    let y : Fin (r+3) → X.obj (op ⦋r+1⦌ₛ) := fun k =>
      if hk : k.val ≠ k₀ then (hW k hk).choose else K.pt (r+1)
    have hy : ∀ k : Fin (r+3), k.val ≠ k₀ → ∀ i, sface X (cofaceEmb i) (y k) = hornRow r f k.val i := by
      intro k hk i
      have e : y k = (hW k hk).choose := dite_eq_left hk
      rw [e]
      exact (hW k hk).choose_spec i
    let q : Fin (r+3) := ⟨k₀,by omega⟩
    have hne : ∀ k : Fin (r+3), k ≠ q → k.val ≠ k₀ := fun k hk h => hk (Fin.ext h)
    have key : ∀ j l : Fin (r+3), j.val ≠ k₀ → l.val ≠ k₀ → j < l →
        ∀ (p s : Fin (r+2)), (cofaceEmb p).trans (cofaceEmb j) = (cofaceEmb s).trans (cofaceEmb l) →
          sface X (cofaceEmb p) (y j) = sface X (cofaceEmb s) (y l) := by
      intro j l hj hl hjl p s hps
      obtain ⟨hpv,hsv⟩ := coface_eq_of_lt hjl p s hps
      have h4 : j.val < l.val := hjl
      rw [hy j hj,hy l hl]
      unfold hornRow
      rw [ite_eq_right (by omega : ¬p.val < j.val),ite_eq_left (by omega : s.val < l.val),hpv,hsv]
    obtain ⟨V,hV⟩ := K.kan (r+1) q y (fun j l hj hl m a b hab => by
      by_cases hjl : j = l
      · subst hjl
        rw [emb_trans_cancel _ _ _ hab]
      have hm : m+1 ≤ r+1 := succAbove_le_of_coface_eq a b hjl hab
      by_cases hmr : m < r
      · exact (hred m hmr _).trans (hred m hmr _).symm
      obtain rfl : m = r := by omega
      obtain ⟨p,rfl⟩ := exists_eq_coface a
      obtain ⟨s,rfl⟩ := exists_eq_coface b
      rcases lt_or_gt_of_ne hjl with hlt | hlt
      · exact key j l (hne j hj) (hne l hl) hlt p s hab
      · exact (key l j (hne l hl) (hne j hj) hlt s p hab.symm).symm)
    refine ⟨sface X (cofaceEmb q) V,fun i => ?_⟩
    rw [sface_sface]
    by_cases hi : i.val < k₀
    · have hk : k₀-1 < r+2 := by omega
      let b : Fin (r+2) := ⟨k₀-1,hk⟩
      have hib : i ≤ b := Fin.le_def.mpr (by simp only [b]; omega)
      have hbq : b.succ = q := Fin.ext (by simp only [b,q,Fin.val_succ]; omega)
      have hiq : i.castSucc ≠ q := fun h => by
        have := congrArg Fin.val h
        simp only [q,Fin.val_castSucc] at this
        omega
      rw [← hbq,coface_comm i b hib,← sface_sface,hV _ (hbq ▸ hiq),
        hy _ (by rw [Fin.val_castSucc]; omega)]
      unfold hornRow
      rw [ite_eq_right (by simp only [b,Fin.val_castSucc]; omega),ite_eq_left hi]
      simp only [b,Fin.val_castSucc]
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k₀)]
    · have hk : k₀ < r+2 := by omega
      let a : Fin (r+2) := ⟨k₀,hk⟩
      have hai : a ≤ i := Fin.le_def.mpr (by simp only [a]; omega)
      have haq : a.castSucc = q := Fin.ext rfl
      have hiq : i.succ ≠ q := fun h => by
        have := congrArg Fin.val h
        simp only [q,Fin.val_succ] at this
        omega
      rw [← haq,← coface_comm a i hai,← sface_sface,hV _ (haq ▸ hiq),
        hy _ (by rw [Fin.val_succ]; omega)]
      unfold hornRow
      rw [ite_eq_left (by simp only [a,Fin.val_succ]; omega),ite_eq_right hi]
      simp only [a,Fin.val_succ]

def IsCocycleOn {P : Type} [PartialOrder P] {G : Type u} [AddCommGroup G] {r : ℕ}
    (φ : (Fin (r+1) ↪o P) → G) : Prop :=
  ∀ c : Fin (r+2) ↪o P, ∑ i : Fin (r+2), (-1:ℤ)^i.val • φ ((cofaceEmb i).trans c) = 0

def cocycleFunctor (G : Type u) [AddCommGroup G] (r : ℕ) : SemiSimplexCategoryᵒᵖ ⥤ Type u where
  obj n := {v : (Fin (r+1) ↪o Fin (n.unop.len+1)) → G // IsCocycleOn v}
  map f := TypeCat.ofHom fun v => ⟨fun e => v.val (e.trans (SemiSimplexCategory.homEquiv f.unop)),
    fun c => v.property (c.trans (SemiSimplexCategory.homEquiv f.unop))⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ (fun v => Subtype.ext (funext fun e => ?_))
    change v.val (e.trans (SemiSimplexCategory.homEquiv (𝟙 n.unop))) = v.val e
    rw [SemiSimplexCategory.homEquiv_id]
    rfl
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ (fun v => Subtype.ext (funext fun e => ?_))
    change v.val (e.trans (SemiSimplexCategory.homEquiv (g.unop ≫ f.unop))) =
      v.val ((e.trans (SemiSimplexCategory.homEquiv g.unop)).trans
        (SemiSimplexCategory.homEquiv f.unop))
    rw [SemiSimplexCategory.homEquiv_comp]
    rfl

theorem sface_cocycle {G : Type u} [AddCommGroup G] {r n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1))
    (v : (cocycleFunctor G r).obj (op ⦋n⦌ₛ)) (e : Fin (r+1) ↪o Fin (m+1)) :
    (sface (cocycleFunctor G r) f v).val e = v.val (e.trans f) := by
  change v.val (e.trans (SemiSimplexCategory.homEquiv (SemiSimplexCategory.homEquiv.symm f))) = _
  rw [Equiv.apply_symm_apply]

def StableExactness : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (r n : ℕ), 2 ≤ r → r ≤ n → n+1 < 2*r →
    ∀ z : (cocycleFunctor G r).obj (op ⦋n+1⦌ₛ) →₀ ℚ, chainBd (cocycleFunctor G r) n z = 0 →
      ∃ w, chainBd (cocycleFunctor G r) (n+1) w = z

section Group

variable (K : PointedKan X) (r : ℕ) (hred : Reduced K r) (hr : 2 ≤ r)

abbrev HomGroup : Type u := (hornSystem K r hred).HGroup hr

instance : AddCommGroup (HomGroup K r hred hr) := (hornSystem K r hred).hGroupInstance hr

def homClass (x : X.obj (op ⦋r⦌ₛ)) : HomGroup K r hred hr := (hornSystem K r hred).cl hr x

theorem homClass_surjective : Function.Surjective (homClass K r hred hr) :=
  (hornSystem K r hred).cl_surjective hr

theorem homClass_pt : homClass K r hred hr (K.pt r) = 0 := (hornSystem K r hred).cl_base hr

theorem homClass_boundary (W : X.obj (op ⦋r+1⦌ₛ)) :
    ∑ i : Fin (r+2), (-1:ℤ)^i.val • homClass K r hred hr (sface X (cofaceEmb i) W) = 0 :=
  ((hornSystem K r hred).fills_iff hr (fun i => sface X (cofaceEmb i) W)).mp ⟨W,fun _ => rfl⟩

theorem homClass_fill (t : Fin (r+2) → X.obj (op ⦋r⦌ₛ))
    (ht : ∑ i : Fin (r+2), (-1:ℤ)^i.val • homClass K r hred hr (t i) = 0) :
    ∃ W : X.obj (op ⦋r+1⦌ₛ), ∀ i, sface X (cofaceEmb i) W = t i :=
  ((hornSystem K r hred).fills_iff hr t).mpr ht

def emZero (n : ℕ) : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋n⦌ₛ) :=
  ⟨fun _ => 0,fun _ => Finset.sum_eq_zero (fun _ _ => smul_zero _)⟩

theorem sface_emZero {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) :
    sface (cocycleFunctor (HomGroup K r hred hr) r) f (emZero K r hred hr n) = emZero K r hred hr m := by
  refine Subtype.ext (funext fun e => ?_)
  rw [sface_cocycle]
  rfl

def classMap (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋n⦌ₛ) :=
  ⟨fun e => homClass K r hred hr (sface X e x),fun c => by
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
      (homClass_boundary K r hred hr (sface X c x))
    exact congrArg (fun y => (-1:ℤ)^i.val • homClass K r hred hr y) (sface_sface X _ _ x).symm⟩

theorem classMap_sface {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (x : X.obj (op ⦋n⦌ₛ)) :
    classMap K r hred hr m (sface X f x) =
      sface (cocycleFunctor (HomGroup K r hred hr) r) f (classMap K r hred hr n x) := by
  refine Subtype.ext (funext fun e => ?_)
  rw [sface_cocycle]
  exact congrArg (homClass K r hred hr) (sface_sface X e f x)

def InBase (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) : Prop :=
  ∀ e : Fin (r+1) ↪o Fin (n+1), sface X e x = K.pt r

theorem inBase_pt (n : ℕ) : InBase K r n (K.pt n) := fun _ => K.sface_pt _ _ _

theorem inBase_sface {n m : ℕ} (f : Fin (m+1) ↪o Fin (n+1)) (x : X.obj (op ⦋n⦌ₛ))
    (h : InBase K r n x) : InBase K r m (sface X f x) := fun e => by
  rw [sface_sface]
  exact h _

theorem classMap_inBase (n : ℕ) (x : X.obj (op ⦋n⦌ₛ)) (h : InBase K r n x) :
    classMap K r hred hr n x = emZero K r hred hr n := by
  refine Subtype.ext (funext fun e => ?_)
  change homClass K r hred hr (sface X e x) = 0
  rw [h e,homClass_pt]

def CocycleGood {P : Type} [PartialOrder P] (φ : (Fin (r+1) ↪o P) → HomGroup K r hred hr)
    (n : ℕ) (c : Fin (n+1) ↪o P) (x : X.obj (op ⦋n⦌ₛ)) : Prop :=
  ∀ e : Fin (r+1) ↪o Fin (n+1), homClass K r hred hr (sface X e x) = φ (e.trans c)

theorem cocycleFilling {P : Type} [PartialOrder P]
    (φ : (Fin (r+1) ↪o P) → HomGroup K r hred hr) (hφ : IsCocycleOn φ) :
    FaceFilling X (P:=P) (CocycleGood K r hred hr φ) where
  restrict n m c f x h e := by
    rw [sface_sface]
    exact h (e.trans f)
  fill n τ i y hy hgood := by
    have kan := K.kan n i y hy
    by_cases h1 : n+1 < r
    · refine ⟨K.pt (n+1),fun e => ?_,fun j _ => ?_⟩
      · have h := Fintype.card_le_of_injective e e.injective
        simp only [Fintype.card_fin] at h
        omega
      · rw [K.sface_pt,hred n (by omega) (y j)]
    by_cases h2 : n+1 = r
    · subst h2
      obtain ⟨x,hx⟩ := homClass_surjective K (n+1) hred hr (φ τ)
      refine ⟨x,fun e => ?_,fun j _ => ?_⟩
      · rw [emb_self e,sface_refl,hx]
        rfl
      · exact (hred n (by omega) _).trans (hred n (by omega) _).symm
    obtain ⟨x,hx⟩ := kan
    refine ⟨x,?_,hx⟩
    have face : ∀ j, j ≠ i → ∀ e' : Fin (r+1) ↪o Fin (n+1),
        homClass K r hred hr (sface X (e'.trans (cofaceEmb j)) x) =
          φ ((e'.trans (cofaceEmb j)).trans τ) := by
      intro j hj e'
      rw [← sface_sface,hx j hj]
      exact hgood j hj e'
    by_cases h3 : n = r
    · subst h3
      intro e
      obtain ⟨j,rfl⟩ := exists_eq_coface e
      by_cases hj : j = i
      swap
      · exact face j hj (RelEmbedding.refl _)
      rw [hj]
      have hb := homClass_boundary K n hred hr x
      have hc := hφ τ
      have h := congrArg₂ (· - ·) hb hc
      rw [sub_zero,← Finset.sum_sub_distrib,Finset.sum_eq_single i] at h
      · have h' := congrArg (fun z => (-1:ℤ)^i.val • z) h
        simp only [← smul_sub,smul_smul,← mul_pow,neg_one_mul,neg_neg,one_pow,one_smul,
          smul_zero] at h'
        exact sub_eq_zero.mp h'
      · intro k _ hk
        rw [sub_eq_zero]
        exact congrArg (fun z => (-1:ℤ)^k.val • z) (face k hk (RelEmbedding.refl _))
      · exact fun h => (h (Finset.mem_univ _)).elim
    intro e
    obtain ⟨j,hj,hej⟩ := exists_missed_ne e (by omega : r < n) i
    obtain ⟨e',rfl⟩ := exists_coface_factor e j hej
    exact face j hj e'

include hred in
theorem baseFilling {P : Type} [PartialOrder P] :
    FaceFilling X (P:=P) (fun n _ x => InBase K r n x) where
  restrict n m c f x h := inBase_sface K r f x h
  fill n τ i y hy hgood := by
    have kan := K.kan n i y hy
    by_cases h1 : n ≤ r
    · refine ⟨K.pt (n+1),inBase_pt K r _,fun j hj => ?_⟩
      rw [K.sface_pt]
      by_cases h2 : n < r
      · exact (hred n h2 _).symm
      obtain rfl : n = r := by omega
      have h := hgood j hj (RelEmbedding.refl _)
      rw [sface_refl] at h
      exact h.symm
    obtain ⟨x,hx⟩ := kan
    refine ⟨x,fun e => ?_,hx⟩
    obtain ⟨j,hj,hej⟩ := exists_missed_ne e (by omega : r < n) i
    obtain ⟨e',rfl⟩ := exists_coface_factor e j hej
    rw [← sface_sface,hx j hj]
    exact hgood j hj e'

end Group

def colEmb (s t : ℕ) : Fin (t+1) ↪o PrismPoset s t :=
  OrderEmbedding.ofMapLEIff (fun a => (0,a)) (fun _ _ => by
    rw [Prod.mk_le_mk]
    exact and_iff_right le_rfl)

def rowEmb (s t : ℕ) : Fin (s+1) ↪o PrismPoset s t :=
  OrderEmbedding.ofMapLEIff (fun a => (a,0)) (fun _ _ => by
    rw [Prod.mk_le_mk]
    exact and_iff_left le_rfl)

theorem shuffleChain_row (n : ℕ) : shuffleChain n n 0 = Finsupp.single (rowEmb n 0) 1 := by
  induction n with
  | zero =>
    refine congrArg (fun c => Finsupp.single c (1:ℚ)) (DFunLike.ext _ _ fun a => ?_)
    exact Prod.ext (Subsingleton.elim (α:=Fin 1) _ _) (Subsingleton.elim (α:=Fin 1) _ _)
  | succ n ih =>
    have h0 : ⊥ < (rowEmb n 0 |>.trans (leftFace (0 : Fin (n+2)))) 0 := by
      refine bot_lt_iff_ne_bot.mpr (fun h => ?_)
      have h1 := congrArg Prod.fst h
      change (0 : Fin (n+2)).succAbove 0 = 0 at h1
      exact Fin.succAbove_ne 0 0 h1
    have e : consCell ((rowEmb n 0).trans (leftFace (0 : Fin (n+2)))) h0 = rowEmb (n+1) 0 := by
      refine DFunLike.ext _ _ fun a => ?_
      induction a using Fin.cases with
      | zero => rfl
      | succ a =>
        rw [consCell_succ]
        rfl
    have hp : ∀ i : Fin (n+2), cellPush (leftFace i) n (shuffleChain n n 0) =
        Finsupp.single ((rowEmb n 0).trans (leftFace i)) 1 := by
      intro i
      rw [ih]
      exact Finsupp.mapDomain_single
    rw [shuffleChain,rightSum,smul_zero,add_zero,leftSum,map_sum,Fin.sum_univ_succ,
      Finset.sum_eq_zero,add_zero,map_smul,hp,cellCone_single,dite_eq_left h0,e,Fin.val_zero,pow_zero,
      one_smul]
    intro i _
    rw [map_smul,hp,cellCone_single,dite_eq_right,smul_zero]
    intro h
    refine h.ne (Eq.symm ?_)
    exact Prod.ext (Fin.succ_succAbove_zero i) rfl

theorem shuffleChain_col (n : ℕ) : shuffleChain n 0 n = Finsupp.single (colEmb 0 n) 1 := by
  induction n with
  | zero =>
    refine congrArg (fun c => Finsupp.single c (1:ℚ)) (DFunLike.ext _ _ fun a => ?_)
    exact Prod.ext (Subsingleton.elim (α:=Fin 1) _ _) (Subsingleton.elim (α:=Fin 1) _ _)
  | succ n ih =>
    have h0 : ⊥ < (colEmb 0 n |>.trans (rightFace (0 : Fin (n+2)))) 0 := by
      refine bot_lt_iff_ne_bot.mpr (fun h => ?_)
      have h1 := congrArg Prod.snd h
      change (0 : Fin (n+2)).succAbove 0 = 0 at h1
      exact Fin.succAbove_ne 0 0 h1
    have e : consCell ((colEmb 0 n).trans (rightFace (0 : Fin (n+2)))) h0 = colEmb 0 (n+1) := by
      refine DFunLike.ext _ _ fun a => ?_
      induction a using Fin.cases with
      | zero => rfl
      | succ a =>
        rw [consCell_succ]
        rfl
    have hp : ∀ j : Fin (n+2), cellPush (rightFace j) n (shuffleChain n 0 n) =
        Finsupp.single ((colEmb 0 n).trans (rightFace j)) 1 := by
      intro j
      rw [ih]
      exact Finsupp.mapDomain_single
    rw [shuffleChain]
    change cellCone n (0 + (-1:ℚ)^0 • rightSum (fun t' => shuffleChain n 0 t') (n+1)) = _
    rw [pow_zero,one_smul]
    refine (congrArg (cellCone n)
      (zero_add (rightSum (fun t' => shuffleChain n 0 t') (n+1)))).trans ?_
    rw [rightSum,map_sum,Fin.sum_univ_succ,
      Finset.sum_eq_zero,add_zero,map_smul,hp,cellCone_single,dite_eq_left h0,e,Fin.val_zero,pow_zero,
      one_smul]
    intro j _
    rw [map_smul,hp,cellCone_single,dite_eq_right,smul_zero]
    intro h
    refine h.ne (Eq.symm ?_)
    exact Prod.ext rfl (Fin.succ_succAbove_zero j)

theorem shuffleMap_row (n : ℕ) (v : CellSystem X (PrismPoset n 0)) :
    shuffleMap n n 0 (Finsupp.single v 1) = Finsupp.single (v.val n (rowEmb n 0)) 1 := by
  rw [shuffleMap_single,shuffleChain_row]
  exact Finsupp.mapDomain_single

theorem shuffleMap_col (n : ℕ) (v : CellSystem X (PrismPoset 0 n)) :
    shuffleMap n 0 n (Finsupp.single v 1) = Finsupp.single (v.val n (colEmb 0 n)) 1 := by
  rw [shuffleMap_single,shuffleChain_col]
  exact Finsupp.mapDomain_single

theorem compat_zero {s : ℕ} (g : Fin 2 → CellSystem X (PrismPoset s 0)) (j l : Fin 2) (hjl : j ≠ l)
    (n : ℕ) (c c' : Fin (n+1) ↪o PrismPoset s 0) (h : c.trans (rightFace j) = c'.trans (rightFace l)) :
    (g j).val n c = (g l).val n c' := by
  have h1 := congrArg Prod.snd (DFunLike.congr_fun h 0)
  change j.succAbove (c 0).2 = l.succAbove (c' 0).2 at h1
  rw [Subsingleton.elim (α:=Fin 1) (c 0).2 0,Subsingleton.elim (α:=Fin 1) (c' 0).2 0] at h1
  clear h
  refine (hjl ?_).elim
  revert h1
  revert j l
  decide

theorem compat_succ {s t : ℕ} (g : Fin (t+3) → CellSystem X (PrismPoset s (t+1)))
    (hg : ∀ (j l : Fin (t+3)) (k k' : Fin (t+2)),
      (cofaceEmb k).trans (cofaceEmb j) = (cofaceEmb k').trans (cofaceEmb l) →
        (g j).pull (rightFace k) = (g l).pull (rightFace k'))
    (j l : Fin (t+3)) (hjl : j ≠ l) (n : ℕ) (c c' : Fin (n+1) ↪o PrismPoset s (t+1))
    (h : c.trans (rightFace j) = c'.trans (rightFace l)) : (g j).val n c = (g l).val n c' := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (x:=l) (y:=j) hjl.symm
  have hid : ∀ a : Fin (t+1), l.succAbove ((k.predAbove j).succAbove a) =
      j.succAbove (k.succAbove a) := by
    intro a
    rw [← hk]
    exact Fin.succAbove_succAbove_succAbove_predAbove j k a
  have hcof : (cofaceEmb k).trans (cofaceEmb j) =
      (cofaceEmb (k.predAbove j)).trans (cofaceEmb l) :=
    DFunLike.ext _ _ fun a => (hid a).symm
  have hsnd : ∀ a, j.succAbove (c a).2 = l.succAbove (c' a).2 :=
    fun a => congrArg Prod.snd (DFunLike.congr_fun h a)
  obtain ⟨d,hd⟩ := exists_emb_factor (rightFace k) c (fun a => by
    have hne : (c a).2 ≠ k := by
      intro e
      have h1 := hsnd a
      rw [e,hk] at h1
      exact Fin.succAbove_ne l _ h1.symm
    obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hne
    exact ⟨((c a).1,b),Prod.ext rfl hb⟩)
  have hd' : c' = d.trans (rightFace (k.predAbove j)) := by
    refine emb_trans_cancel (rightFace l) _ _ ?_
    rw [← h,← hd]
    refine DFunLike.ext _ _ fun a => ?_
    exact Prod.ext rfl (hid (d a).2).symm
  rw [← hd,hd']
  exact congrArg (fun v : CellSystem X (PrismPoset s t) => v.val n d) (hg j l k _ hcof)

theorem prism_fill (K : PointedKan X) {s t : ℕ}
    {Good : ∀ n : ℕ, (Fin (n+1) ↪o PrismPoset s (t+1)) → X.obj (op ⦋n⦌ₛ) → Prop}
    (F : FaceFilling X Good) (g : Fin (t+2) → CellSystem X (PrismPoset s t))
    (hg : ∀ j l, j ≠ l → ∀ (n : ℕ) (c c' : Fin (n+1) ↪o PrismPoset s t),
      c.trans (rightFace j) = c'.trans (rightFace l) → (g j).val n c = (g l).val n c')
    (z : X.obj (op ⦋t+1⦌ₛ)) (hz : ∀ j, (g j).val t (colEmb s t) = sface X (cofaceEmb j) z)
    (hgg : ∀ j (n : ℕ) (c : Fin (n+1) ↪o PrismPoset s t),
      Good n (c.trans (rightFace j)) ((g j).val n c))
    (hzg : Good (t+1) (colEmb s (t+1)) z) :
    ∃ U : CellSystem X (PrismPoset s (t+1)), (∀ n c, Good n c (U.val n c)) ∧
      (∀ j, U.pull (rightFace j) = g j) ∧ U.val (t+1) (colEmb s (t+1)) = z := by
  have sndEmb : ∀ (n : ℕ) (c : Fin (n+1) ↪o PrismPoset s (t+1)), (∀ a, (c a).1 = 0) →
      ∃ f : Fin (n+1) ↪o Fin (t+2), f.trans (colEmb s (t+1)) = c := fun n c h =>
    exists_emb_factor (colEmb s (t+1)) c (fun a => ⟨(c a).2,Prod.ext (h a).symm rfl⟩)
  let u : ∀ n : ℕ, (Fin (n+1) ↪o PrismPoset s (t+1)) → X.obj (op ⦋n⦌ₛ) := fun n c =>
    if h : ∀ a, (c a).1 = 0 then sface X (sndEmb n c h).choose z
    else if h' : ∃ j, ∃ c' : Fin (n+1) ↪o PrismPoset s t, c'.trans (rightFace j) = c then
      (g h'.choose).val n h'.choose_spec.choose
    else K.pt n
  have uA : ∀ (n : ℕ) (f : Fin (n+1) ↪o Fin (t+2)),
      u n (f.trans (colEmb s (t+1))) = sface X f z := by
    intro n f
    have h : ∀ a, ((f.trans (colEmb s (t+1))) a).1 = 0 := fun _ => rfl
    have e : (sndEmb n _ h).choose = f :=
      emb_trans_cancel (colEmb s (t+1)) _ _ (sndEmb n _ h).choose_spec
    exact (dite_eq_left h).trans (congrArg (fun f => sface X f z) e)
  have uB : ∀ (n : ℕ) (j : Fin (t+2)) (c' : Fin (n+1) ↪o PrismPoset s t),
      u n (c'.trans (rightFace j)) = (g j).val n c' := by
    intro n j c'
    by_cases h : ∀ a, ((c'.trans (rightFace j)) a).1 = 0
    · obtain ⟨f,hf⟩ := exists_emb_factor (colEmb s t) c'
        (fun a => ⟨(c' a).2,Prod.ext (h a).symm rfl⟩)
      have e1 : c'.trans (rightFace j) = (f.trans (cofaceEmb j)).trans (colEmb s (t+1)) := by
        rw [← hf]
        rfl
      have e2 : (g j).val n c' = sface X f ((g j).val t (colEmb s t)) := by
        rw [← hf]
        exact (g j).property t n (colEmb s t) f trivial
      rw [e1,uA,e2,hz j,sface_sface]
    have h' : ∃ j', ∃ c'' : Fin (n+1) ↪o PrismPoset s t,
        c''.trans (rightFace j') = c'.trans (rightFace j) := ⟨j,c',rfl⟩
    refine (dite_eq_right h).trans ((dite_eq_left h').trans ?_)
    have hspec := h'.choose_spec.choose_spec
    by_cases hj : h'.choose = j
    · have e : h'.choose_spec.choose = c' := by
        refine emb_trans_cancel (rightFace j) _ _ ?_
        exact (congrArg (fun k => h'.choose_spec.choose.trans (rightFace k)) hj.symm).trans hspec
      rw [e,hj]
    · exact hg _ _ hj n _ _ hspec
  have split : ∀ (n : ℕ) (c : Fin (n+1) ↪o PrismPoset s (t+1)), PrismBase s (t+1) (chainImage c) →
      (∃ f : Fin (n+1) ↪o Fin (t+2), c = f.trans (colEmb s (t+1))) ∨
        ∃ j, ∃ c' : Fin (n+1) ↪o PrismPoset s t, c = c'.trans (rightFace j) := by
    intro n c hc
    rcases hc with h | h
    · obtain ⟨f,hf⟩ := sndEmb n c (fun a => h _ ((mem_chainImage c _).mpr ⟨a,rfl⟩))
      exact Or.inl ⟨f,hf.symm⟩
    obtain ⟨j,hj⟩ : ∃ j, j ∉ (chainImage c).image Prod.snd := by
      by_contra hcon
      push Not at hcon
      exact h (Finset.eq_univ_of_forall hcon)
    obtain ⟨c',hc'⟩ := exists_emb_factor (rightFace j) c (fun a => by
      have hne : (c a).2 ≠ j := fun e =>
        hj (Finset.mem_image.mpr ⟨c a,(mem_chainImage c _).mpr ⟨a,rfl⟩,e⟩)
      obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hne
      exact ⟨((c a).1,b),Prod.ext rfl hb⟩)
    exact Or.inr ⟨j,c',hc'.symm⟩
  have hu : IsNatural X (PrismBase s (t+1)) u := by
    intro n m c f hc
    rcases split n c hc with ⟨d,rfl⟩ | ⟨j,c',rfl⟩
    · have e : f.trans (d.trans (colEmb s (t+1))) = (f.trans d).trans (colEmb s (t+1)) := rfl
      rw [e,uA,uA,sface_sface]
    · have e : f.trans (c'.trans (rightFace j)) = (f.trans c').trans (rightFace j) := rfl
      rw [e,uB,uB]
      exact (g j).property n m c' f trivial
  have hugood : ∀ n c, PrismBase s (t+1) (chainImage c) → Good n c (u n c) := by
    intro n c hc
    rcases split n c hc with ⟨d,rfl⟩ | ⟨j,c',rfl⟩
    · rw [uA]
      exact F.restrict _ _ _ d _ hzg
    · rw [uB]
      exact hgg j n c'
  obtain ⟨v,hv,hvg,hvu⟩ := (prismMatching s (t+1)).extend F K.pt u hu hugood
  refine ⟨⟨v,hv⟩,hvg,fun j => Subtype.ext (funext fun n => funext fun c => ?_),?_⟩
  · have hb : PrismBase s (t+1) (chainImage (c.trans (rightFace j))) := by
      refine Or.inr (fun h => ?_)
      have hj : j ∈ (chainImage (c.trans (rightFace j))).image Prod.snd := h ▸ Finset.mem_univ j
      obtain ⟨p,hp,hpj⟩ := Finset.mem_image.mp hj
      obtain ⟨a,rfl⟩ := (mem_chainImage _ _).mp hp
      exact Fin.succAbove_ne j _ hpj
    exact (hvu n _ hb).trans (uB n j c)
  · have hb : PrismBase s (t+1) (chainImage (colEmb s (t+1))) := by
      refine Or.inl (fun p hp => ?_)
      obtain ⟨a,rfl⟩ := (mem_chainImage _ _).mp hp
      rfl
    have h := uA (t+1) (RelEmbedding.refl _)
    rw [sface_refl] at h
    exact (hvu _ _ hb).trans h

theorem prism_lift (K : PointedKan X) {s : ℕ}
    {Good : ∀ n : ℕ, (Fin (n+1) ↪o PrismPoset s 0) → X.obj (op ⦋n⦌ₛ) → Prop}
    (F : FaceFilling X Good)
    (hpt : ∀ (n : ℕ) (c : Fin (n+1) ↪o PrismPoset s 0), (∀ a, (c a).1 = 0) → Good n c (K.pt n)) :
    ∃ U : CellSystem X (PrismPoset s 0), ∀ n c, Good n c (U.val n c) := by
  obtain ⟨v,hv,hvg,_⟩ := (prismMatching s 0).extend F K.pt (fun n _ => K.pt n)
    (fun n m _ f _ => (K.sface_pt n m f).symm) (fun n c hc => by
      refine hpt n c (fun a => ?_)
      rcases hc with h | h
      · exact h _ ((mem_chainImage c _).mpr ⟨a,rfl⟩)
      refine (h (Finset.eq_univ_of_forall (fun y => ?_))).elim
      exact Finset.mem_image.mpr ⟨c a,(mem_chainImage c _).mpr ⟨a,rfl⟩,
        Subsingleton.elim (α:=Fin 1) _ _⟩)
  exact ⟨⟨v,hv⟩,hvg⟩

theorem prismLeft_prismLeft (s t : ℕ) (z : PrismChain X (s+2) t) :
    prismLeftBd s t (prismLeftBd (s+1) t z) = 0 := by
  have h : (prismLeftBd (X:=X) s t).comp (prismLeftBd (s+1) t) = 0 := by
    refine Finsupp.lhom_ext' (fun v => LinearMap.ext_ring ?_)
    change prismLeftBd s t (prismLeftBd (s+1) t (Finsupp.single v 1)) = 0
    have e : ∀ (s : ℕ) (w : CellSystem X (PrismPoset (s+1) t)), prismLeftBd s t (Finsupp.single w 1) =
        ∑ i : Fin (s+2), (-1:ℚ)^i.val • Finsupp.single (w.pull (leftFace i)) (1:ℚ) := by
      intro s w
      rw [prismLeftBd,LinearMap.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [LinearMap.smul_apply,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rw [e,map_sum]
    have h := double_coface_sum s (M:=PrismChain X s t)
      (fun c => Finsupp.single (v.pull (prodEmb c (RelEmbedding.refl _))) 1)
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) h
    rw [map_smul,e,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [smul_smul]
    rfl
  exact LinearMap.congr_fun h z

theorem prismLeft_prismRight (s t : ℕ) (z : PrismChain X (s+1) (t+1)) :
    prismRightBd s t (prismLeftBd s (t+1) z) = prismLeftBd s t (prismRightBd (s+1) t z) := by
  unfold prismLeftBd prismRightBd
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [smul_comm]
  refine congrArg (fun y => (-1:ℚ)^i.val • (-1:ℚ)^j.val • y) ?_
  simp only [Finsupp.lmapDomain_apply,← Finsupp.mapDomain_comp]
  rfl

theorem shuffleMap_boundary_right (n t : ℕ) (h : t+1 = n+1) (z : PrismChain X 0 (t+1)) :
    chainBd X n (shuffleMap (n+1) 0 (t+1) z) = shuffleMap n 0 t (prismRightBd 0 t z) := by
  have e : (chainBd X n).comp (shuffleMap (n+1) 0 (t+1)) =
      (shuffleMap n 0 t).comp (prismRightBd 0 t) := by
    refine Finsupp.lhom_ext' (fun v => LinearMap.ext_ring ?_)
    change chainBd X n (shuffleMap (n+1) 0 (t+1) (Finsupp.single v 1)) =
      shuffleMap n 0 t (prismRightBd 0 t (Finsupp.single v 1))
    rw [shuffleMap_bd_single,shuffle_boundary n _ _ (by omega),pow_zero,one_smul]
    exact (congrArg (Finsupp.lmapDomain ℚ ℚ (v.val n))
      (zero_add (rightSum (fun t' => shuffleChain n 0 t') (t+1)))).trans (shuffleMap_right n 0 t v)
  exact LinearMap.congr_fun e z

theorem supported_lmapDomain {α β : Type*} (f : α → β) (s : Set α) (t : Set β)
    (h : ∀ a ∈ s, f a ∈ t) (z : α →₀ ℚ) (hz : z ∈ Finsupp.supported ℚ ℚ s) :
    Finsupp.lmapDomain ℚ ℚ f z ∈ Finsupp.supported ℚ ℚ t := by
  rw [Finsupp.mem_supported] at hz ⊢
  intro b hb
  rw [Finsupp.lmapDomain_apply] at hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  exact h a (hz ha)

theorem supported_linear {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : (α →₀ ℚ) →ₗ[ℚ] M) (s : Set α) (S : Submodule ℚ M)
    (h : ∀ a ∈ s, f (Finsupp.single a 1) ∈ S) (z : α →₀ ℚ) (hz : z ∈ Finsupp.supported ℚ ℚ s) :
    f z ∈ S := by
  rw [Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact h a ha
  | zero => rw [map_zero]; exact S.zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul a _ _ hx => rw [map_smul]; exact S.smul_mem a hx

theorem shuffleMap_supported (n s t : ℕ) (S : Set (CellSystem X (PrismPoset s t)))
    (T : Set (X.obj (op ⦋n⦌ₛ))) (h : ∀ v ∈ S, ∀ c, v.val n c ∈ T) (z : PrismChain X s t)
    (hz : z ∈ Finsupp.supported ℚ ℚ S) : shuffleMap n s t z ∈ Finsupp.supported ℚ ℚ T := by
  refine supported_linear (shuffleMap n s t) S _ (fun v hv => ?_) z hz
  rw [shuffleMap_single]
  exact supported_lmapDomain _ Set.univ T (fun c _ => h v hv c) _
    (by rw [Finsupp.supported_univ]; exact Submodule.mem_top)

section Zigzag

variable (K : PointedKan X) (r : ℕ) (hred : Reduced K r) (hr : 2 ≤ r)

def cocyclePull {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (c : Fin (r+1) ↪o PrismPoset s t) : HomGroup K r hred hr :=
  if h : StrictMono (fun a => (c a).1) then v.val (OrderEmbedding.ofStrictMono _ h) else 0

theorem cocyclePull_cocycle {s t : ℕ}
    (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ)) :
    IsCocycleOn (cocyclePull K r hred hr (t:=t) v) := by
  intro c
  by_cases h : StrictMono (fun a => (c a).1)
  · refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_))
      (v.property (OrderEmbedding.ofStrictMono _ h))
    have h' : StrictMono (fun a => (((cofaceEmb i).trans c) a).1) :=
      h.comp (cofaceEmb i).strictMono
    exact congrArg (fun y => (-1:ℤ)^i.val • y) (dite_eq_left h')
  obtain ⟨a,ha⟩ : ∃ a : Fin (r+1), (c a.castSucc).1 = (c a.succ).1 := by
    by_contra hcon
    push Not at hcon
    refine h (Fin.strictMono_iff_lt_succ.mpr (fun a => ?_))
    exact lt_of_le_of_ne (c.monotone Fin.castSucc_lt_succ.le).1 (hcon a)
  have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
  have hz : ∀ i, i ≠ a.castSucc ∧ i ≠ a.succ →
      (-1:ℤ)^i.val • cocyclePull K r hred hr v ((cofaceEmb i).trans c) = 0 := by
    intro i hi
    have h' : ¬StrictMono (fun b => (((cofaceEmb i).trans c) b).1) := by
      intro hm
      obtain ⟨x,hx⟩ := Fin.exists_succAbove_eq (x:=a.castSucc) (y:=i) hi.1.symm
      obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq (x:=a.succ) (y:=i) hi.2.symm
      have hxy : x < y := by
        apply (cofaceEmb i).lt_iff_lt.mp
        change i.succAbove x < i.succAbove y
        rw [hx,hy]
        exact Fin.castSucc_lt_succ
      have h1 := hm hxy
      change (c (i.succAbove x)).1 < (c (i.succAbove y)).1 at h1
      rw [hx,hy,ha] at h1
      exact lt_irrefl _ h1
    rw [cocyclePull,dite_eq_right h',smul_zero]
  have hfun : (fun b => (((cofaceEmb a.castSucc).trans c) b).1) =
      (fun b => (((cofaceEmb a.succ).trans c) b).1) := by
    funext b
    change (c (a.castSucc.succAbove b)).1 = (c (a.succ.succAbove b)).1
    rcases lt_trichotomy b a with hb | hb | hb
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hb),
        Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hb)
          Fin.castSucc_lt_succ)]
    · rw [hb,Fin.succAbove_of_le_castSucc _ _ le_rfl,
        Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      exact ha.symm
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_lt_castSucc_iff.mpr hb).le,
        Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.mpr hb)]
  have heq : cocyclePull K r hred hr v ((cofaceEmb a.castSucc).trans c) =
      cocyclePull K r hred hr v ((cofaceEmb a.succ).trans c) := by
    have key : ∀ (e f : Fin (r+1) ↪o PrismPoset s t),
        (fun b => (e b).1) = (fun b => (f b).1) →
          cocyclePull K r hred hr v e = cocyclePull K r hred hr v f := by
      intro e f hef
      unfold cocyclePull
      by_cases he : StrictMono (fun b => (e b).1)
      · have hf : StrictMono (fun b => (f b).1) := hef ▸ he
        rw [dite_eq_left he,dite_eq_left hf]
        exact congrArg v.val (DFunLike.ext _ _ fun b => congrFun hef b)
      · have hf : ¬StrictMono (fun b => (f b).1) := hef ▸ he
        rw [dite_eq_right he,dite_eq_right hf]
    exact key _ _ hfun
  rw [Fintype.sum_eq_add a.castSucc a.succ hne hz,heq,Fin.val_castSucc,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,add_neg_cancel]

def Over {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s t)) : Prop :=
  ∀ c : Fin (r+1) ↪o PrismPoset s t, homClass K r hred hr (w.val r c) = cocyclePull K r hred hr v c

def BasicSet (s t : ℕ) : Set (CellSystem X (PrismPoset s t)) :=
  {w | ∃ v, Over K r hred hr v w}

def BaseSet (s t : ℕ) : Set (CellSystem X (PrismPoset s t)) :=
  {w | ∀ n c, InBase K r n (w.val n c)}

theorem over_iff_good {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s t)) :
    Over K r hred hr v w ↔
      ∀ n c, CocycleGood K r hred hr (cocyclePull K r hred hr v) n c (w.val n c) := by
  constructor
  · intro h n c e
    have hn : w.val r (e.trans c) = sface X e (w.val n c) := w.property n r c e trivial
    rw [← hn]
    exact h _
  · intro h c
    have h' := h r c (RelEmbedding.refl _)
    rw [sface_refl] at h'
    exact h'

theorem over_value {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s t)) (h : Over K r hred hr v w) (e : Fin (r+1) ↪o Fin (s+1)) :
    v.val e = homClass K r hred hr (w.val r (e.trans (rowEmb s t))) := by
  have hm : StrictMono (fun a => ((e.trans (rowEmb s t)) a).1) := e.strictMono
  rw [h,cocyclePull,dite_eq_left hm]
  exact congrArg v.val (DFunLike.ext _ _ fun _ => rfl)

theorem over_unique {s t : ℕ} (v v' : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s t)) (h : Over K r hred hr v w) (h' : Over K r hred hr v' w) :
    v = v' := by
  refine Subtype.ext (funext fun e => ?_)
  rw [over_value K r hred hr v w h,over_value K r hred hr v' w h']

theorem over_base_zero {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s t)) (h : Over K r hred hr v w) (hb : w ∈ BaseSet K r s t) :
    v = emZero K r hred hr s := by
  refine Subtype.ext (funext fun e => ?_)
  rw [over_value K r hred hr v w h]
  have h1 := hb r (e.trans (rowEmb s t)) (RelEmbedding.refl _)
  rw [sface_refl] at h1
  rw [h1,homClass_pt]
  rfl

theorem cocyclePull_zero {s t : ℕ} (c : Fin (r+1) ↪o PrismPoset s t) :
    cocyclePull K r hred hr (emZero K r hred hr s) c = 0 := by
  unfold cocyclePull
  split
  · rfl
  · rfl

theorem cocyclePull_bottom {s t : ℕ}
    (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ)) (c : Fin (r+1) ↪o PrismPoset s t)
    (hc : ∀ a, (c a).1 = 0) : cocyclePull K r hred hr v c = 0 := by
  rw [cocyclePull,dite_eq_right]
  intro h
  have h1 := h (show (0 : Fin (r+1)) < 1 by
    rw [Fin.lt_def,Fin.val_zero,Fin.val_one']
    rw [Nat.mod_eq_of_lt (by omega)]
    omega)
  change (c 0).1 < (c 1).1 at h1
  rw [hc,hc] at h1
  exact lt_irrefl _ h1

theorem base_basic (s t : ℕ) : BaseSet K r s t ⊆ BasicSet K r hred hr s t := by
  intro w hw
  refine ⟨emZero K r hred hr s,fun c => ?_⟩
  have h1 := hw r c (RelEmbedding.refl _)
  rw [sface_refl] at h1
  rw [h1,homClass_pt,cocyclePull_zero]

def ptSystem {P : Type} [PartialOrder P] : CellSystem X P :=
  ⟨fun n _ => K.pt n,fun n m _ f _ => (K.sface_pt n m f).symm⟩

theorem ptSystem_base (s t : ℕ) : ptSystem K ∈ BaseSet K r s t := fun _ _ => inBase_pt K r _

theorem over_rightFace {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s (t+1))) (h : Over K r hred hr v w) (j : Fin (t+2)) :
    Over K r hred hr v (w.pull (rightFace j)) :=
  fun c => h (c.trans (rightFace j))

theorem base_pull {s t s' t' : ℕ} (g : PrismPoset s' t' ↪o PrismPoset s t)
    (w : CellSystem X (PrismPoset s t)) (h : w ∈ BaseSet K r s t) : w.pull g ∈ BaseSet K r s' t' :=
  fun n c => h n (c.trans g)

theorem over_leftFace {s t : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s+1⦌ₛ))
    (w : CellSystem X (PrismPoset (s+1) t)) (h : Over K r hred hr v w) (i : Fin (s+2)) :
    Over K r hred hr (sface (cocycleFunctor (HomGroup K r hred hr) r) (cofaceEmb i) v)
      (w.pull (leftFace i)) := by
  intro c
  refine (h (c.trans (leftFace i))).trans ?_
  unfold cocyclePull
  by_cases hm : StrictMono (fun a => (c a).1)
  · have hm' : StrictMono (fun a => ((c.trans (leftFace i)) a).1) :=
      (cofaceEmb i).strictMono.comp hm
    rw [dite_eq_left hm,dite_eq_left hm',sface_cocycle]
    exact congrArg v.val (DFunLike.ext _ _ fun _ => rfl)
  · have hm' : ¬StrictMono (fun a => ((c.trans (leftFace i)) a).1) := by
      intro h'
      refine hm (fun a b hab => ?_)
      exact (cofaceEmb i).lt_iff_lt.mp (h' hab)
    rw [dite_eq_right hm,dite_eq_right hm']

theorem cone_fill {s t : ℕ} (ht : t ≤ r)
    (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (g : Fin (t+2) → CellSystem X (PrismPoset s t)) (hv : ∀ j, Over K r hred hr v (g j))
    (hg : ∀ j l, j ≠ l → ∀ (n : ℕ) (c c' : Fin (n+1) ↪o PrismPoset s t),
      c.trans (rightFace j) = c'.trans (rightFace l) → (g j).val n c = (g l).val n c')
    (hb : Prop) (hbg : hb → ∀ j, g j ∈ BaseSet K r s t) :
    ∃ U : CellSystem X (PrismPoset s (t+1)), Over K r hred hr v U ∧
      (hb → U ∈ BaseSet K r s (t+1)) ∧ ∀ j, U.pull (rightFace j) = g j := by
  have hface : ∀ j l, j ≠ l → ∀ (m : ℕ) (f f' : Fin (m+1) ↪o Fin (t+1)),
      f.trans (cofaceEmb j) = f'.trans (cofaceEmb l) →
        sface X f ((g j).val t (colEmb s t)) = sface X f' ((g l).val t (colEmb s t)) := by
    intro j l hjl m f f' hf
    have e1 : (g j).val m (f.trans (colEmb s t)) = sface X f ((g j).val t (colEmb s t)) :=
      (g j).property t m (colEmb s t) f trivial
    have e2 : (g l).val m (f'.trans (colEmb s t)) = sface X f' ((g l).val t (colEmb s t)) :=
      (g l).property t m (colEmb s t) f' trivial
    rw [← e1,← e2]
    refine hg j l hjl m _ _ (DFunLike.ext _ _ fun a => ?_)
    exact Prod.ext rfl (DFunLike.congr_fun hf a)
  have hclass : ∀ j (e : Fin (r+1) ↪o Fin (t+1)),
      homClass K r hred hr (sface X e ((g j).val t (colEmb s t))) = 0 := by
    intro j e
    have e1 : (g j).val r (e.trans (colEmb s t)) = sface X e ((g j).val t (colEmb s t)) :=
      (g j).property t r (colEmb s t) e trivial
    rw [← e1,hv j]
    exact cocyclePull_bottom K r hred hr v _ (fun _ => rfl)
  obtain ⟨z,hz,hzc,hzb⟩ : ∃ z : X.obj (op ⦋t+1⦌ₛ),
      (∀ j, (g j).val t (colEmb s t) = sface X (cofaceEmb j) z) ∧
      (∀ e : Fin (r+1) ↪o Fin (t+2), homClass K r hred hr (sface X e z) = 0) ∧
      (hb → InBase K r (t+1) z) := by
    by_cases hpt : ∀ j, (g j).val t (colEmb s t) = K.pt t
    · refine ⟨K.pt (t+1),fun j => ?_,fun e => ?_,fun _ => inBase_pt K r _⟩
      · rw [hpt,K.sface_pt]
      · rw [K.sface_pt,homClass_pt]
    have htr : t = r := by
      by_contra h
      exact hpt (fun j => hred t (by omega) _)
    subst htr
    obtain ⟨z,hz⟩ := homClass_fill K t hred hr (fun j => (g j).val t (colEmb s t)) (by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have h := hclass j (RelEmbedding.refl _)
      rw [sface_refl] at h
      rw [h,smul_zero])
    refine ⟨z,fun j => (hz j).symm,fun e => ?_,fun h => (hpt (fun j => ?_)).elim⟩
    · obtain ⟨j,rfl⟩ := exists_eq_coface e
      rw [hz j]
      have h := hclass j (RelEmbedding.refl _)
      rwa [sface_refl] at h
    · have h1 := hbg h j t (colEmb s t) (RelEmbedding.refl _)
      rwa [sface_refl] at h1
  have hzero : ∀ e : Fin (r+1) ↪o Fin (t+2),
      cocyclePull K r hred hr v (e.trans (colEmb s (t+1))) = 0 :=
    fun e => cocyclePull_bottom K r hred hr v _ (fun _ => rfl)
  by_cases h : hb
  · obtain ⟨U,hU,hUg,_⟩ := prism_fill K (baseFilling K r hred) g hg z hz
      (fun j n c => hbg h j n c) (hzb h)
    refine ⟨U,fun c => ?_,fun _ => hU,hUg⟩
    have h1 := hU r c (RelEmbedding.refl _)
    rw [sface_refl] at h1
    have hv0 : v = emZero K r hred hr s :=
      over_base_zero K r hred hr v (g 0) (hv 0) (hbg h 0)
    rw [h1,homClass_pt,hv0,cocyclePull_zero]
  · obtain ⟨U,hU,hUg,_⟩ := prism_fill K
      (cocycleFilling K r hred hr (cocyclePull K r hred hr (t:=t+1) v)
        (cocyclePull_cocycle K r hred hr v)) g hg z hz
      (fun j n c e => (over_iff_good K r hred hr v (g j)).mp (hv j) n c e)
      (fun e => (hzc e).trans (hzero e).symm)
    exact ⟨U,(over_iff_good K r hred hr v U).mpr hU,fun hb' => (h hb').elim,hUg⟩

def classLift (s : ℕ) (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ)) :
    X.obj (op ⦋s⦌ₛ) :=
  if v = emZero K r hred hr s then K.pt s
  else if h : ∃ x, classMap K r hred hr s x = v then h.choose else K.pt s

theorem classMap_lift (s : ℕ) (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ)) :
    classMap K r hred hr s (classLift K r hred hr s v) = v := by
  unfold classLift
  by_cases h0 : v = emZero K r hred hr s
  · rw [ite_eq_left h0,h0]
    exact classMap_inBase K r hred hr s _ (inBase_pt K r s)
  have h : ∃ x, classMap K r hred hr s x = v := by
    obtain ⟨U,hU⟩ := prism_lift K
      (cocycleFilling K r hred hr (cocyclePull K r hred hr (t:=0) v)
        (cocyclePull_cocycle K r hred hr v))
      (fun n c hc e => by
        rw [K.sface_pt,homClass_pt]
        exact (cocyclePull_bottom K r hred hr v _ (fun a => hc (e a))).symm)
    have hO : Over K r hred hr v U := (over_iff_good K r hred hr v U).mpr hU
    refine ⟨U.val s (rowEmb s 0),Subtype.ext (funext fun e => ?_)⟩
    change homClass K r hred hr (sface X e (U.val s (rowEmb s 0))) = v.val e
    have e1 : U.val r (e.trans (rowEmb s 0)) = sface X e (U.val s (rowEmb s 0)) :=
      U.property s r (rowEmb s 0) e trivial
    rw [← e1]
    exact (over_value K r hred hr v U hO e).symm
  rw [ite_eq_right h0,dite_eq_left h]
  exact h.choose_spec

def fstEmb {s n : ℕ} (c : Fin (n+1) ↪o PrismPoset s 0) : Fin (n+1) ↪o Fin (s+1) :=
  OrderEmbedding.ofStrictMono (fun a => (c a).1) (fun a b h => by
    rcases Prod.lt_iff.mp (c.strictMono h) with ⟨h1,_⟩ | ⟨_,h2⟩
    · exact h1
    · rw [Subsingleton.elim (α:=Fin 1) (c a).2 (c b).2] at h2
      exact (lt_irrefl _ h2).elim)

def rowSystem {s : ℕ} (x : X.obj (op ⦋s⦌ₛ)) : CellSystem X (PrismPoset s 0) :=
  ⟨fun _ c => sface X (fstEmb c) x,fun _ _ c f _ => (sface_sface X f (fstEmb c) x).symm⟩

theorem rowSystem_top {s : ℕ} (x : X.obj (op ⦋s⦌ₛ)) : (rowSystem x).val s (rowEmb s 0) = x := by
  change sface X (fstEmb (rowEmb s 0)) x = x
  have e : fstEmb (rowEmb s 0) = RelEmbedding.refl _ := DFunLike.ext _ _ fun _ => rfl
  rw [e,sface_refl]

theorem rowSystem_pull {s : ℕ} (x : X.obj (op ⦋s+1⦌ₛ)) (i : Fin (s+2)) :
    (rowSystem x).pull (leftFace i) = rowSystem (sface X (cofaceEmb i) x) := by
  refine Subtype.ext (funext fun n => funext fun c => ?_)
  change sface X (fstEmb (c.trans (leftFace i))) x =
    sface X (fstEmb c) (sface X (cofaceEmb i) x)
  rw [sface_sface]
  exact congrArg (fun f => sface X f x) (DFunLike.ext _ _ fun _ => rfl)

theorem rowSystem_over {s : ℕ} (x : X.obj (op ⦋s⦌ₛ)) :
    Over K r hred hr (classMap K r hred hr s x) (rowSystem x) := by
  intro c
  have hm : StrictMono (fun a => (c a).1) := (fstEmb c).strictMono
  rw [cocyclePull,dite_eq_left hm]
  rfl

theorem rowSystem_base {s : ℕ} (x : X.obj (op ⦋s⦌ₛ)) (h : InBase K r s x) :
    rowSystem x ∈ BaseSet K r s 0 :=
  fun _ c => inBase_sface K r (fstEmb c) x h

def rowEnd (s : ℕ) (w : CellSystem X (PrismPoset s 0)) : CellSystem X (PrismPoset s 0) :=
  if h : ∃ v, Over K r hred hr v w then rowSystem (classLift K r hred hr s h.choose)
  else ptSystem K

theorem rowEnd_eq {s : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s 0)) (h : Over K r hred hr v w) :
    rowEnd K r hred hr s w = rowSystem (classLift K r hred hr s v) := by
  have h' : ∃ v, Over K r hred hr v w := ⟨v,h⟩
  rw [rowEnd,dite_eq_left h',over_unique K r hred hr _ v w h'.choose_spec h]

theorem rowEnd_over {s : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s 0)) (h : Over K r hred hr v w) :
    Over K r hred hr v (rowEnd K r hred hr s w) := by
  rw [rowEnd_eq K r hred hr v w h]
  have h1 := rowSystem_over K r hred hr (classLift K r hred hr s v)
  rwa [classMap_lift] at h1

theorem rowEnd_base {s : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s 0)) (h : Over K r hred hr v w) (hb : w ∈ BaseSet K r s 0) :
    rowEnd K r hred hr s w ∈ BaseSet K r s 0 := by
  rw [rowEnd_eq K r hred hr v w h]
  refine rowSystem_base K r _ ?_
  rw [classLift,ite_eq_left (over_base_zero K r hred hr v w h hb)]
  exact inBase_pt K r s

def coneZero (s : ℕ) (w : CellSystem X (PrismPoset s 0)) : CellSystem X (PrismPoset s 1) :=
  if h : ∃ U : CellSystem X (PrismPoset s 1), (∀ v, Over K r hred hr v w → Over K r hred hr v U) ∧
      (w ∈ BaseSet K r s 0 → U ∈ BaseSet K r s 1) ∧ U.pull (rightFace 0) = w ∧
      U.pull (rightFace 1) = rowEnd K r hred hr s w then h.choose
  else ptSystem K

def coneStep (s t : ℕ) (h : CellSystem X (PrismPoset s t) → CellSystem X (PrismPoset s (t+1)))
    (w : CellSystem X (PrismPoset s (t+1))) : CellSystem X (PrismPoset s (t+2)) :=
  if H : ∃ U : CellSystem X (PrismPoset s (t+2)),
      (∀ v, Over K r hred hr v w → Over K r hred hr v U) ∧
      (w ∈ BaseSet K r s (t+1) → U ∈ BaseSet K r s (t+2)) ∧ U.pull (rightFace 0) = w ∧
      ∀ j : Fin (t+2), U.pull (rightFace j.succ) = h (w.pull (rightFace j)) then H.choose
  else ptSystem K

def coneSystem (s t : ℕ) : CellSystem X (PrismPoset s t) → CellSystem X (PrismPoset s (t+1)) :=
  match t with
  | 0 => coneZero K r hred hr s
  | t+1 => coneStep K r hred hr s t (coneSystem s t)

theorem coneZero_spec {s : ℕ} (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
    (w : CellSystem X (PrismPoset s 0)) (hw : Over K r hred hr v w) :
    (∀ v, Over K r hred hr v w → Over K r hred hr v (coneZero K r hred hr s w)) ∧
      (w ∈ BaseSet K r s 0 → coneZero K r hred hr s w ∈ BaseSet K r s 1) ∧
      (coneZero K r hred hr s w).pull (rightFace 0) = w ∧
      (coneZero K r hred hr s w).pull (rightFace 1) = rowEnd K r hred hr s w := by
  have h : ∃ U : CellSystem X (PrismPoset s 1), (∀ v, Over K r hred hr v w → Over K r hred hr v U) ∧
      (w ∈ BaseSet K r s 0 → U ∈ BaseSet K r s 1) ∧ U.pull (rightFace 0) = w ∧
      U.pull (rightFace 1) = rowEnd K r hred hr s w := by
    let g : Fin 2 → CellSystem X (PrismPoset s 0) := ![w,rowEnd K r hred hr s w]
    have hg : ∀ j, Over K r hred hr v (g j) := by
      intro j
      match j with
      | 0 => exact hw
      | 1 => exact rowEnd_over K r hred hr v w hw
    obtain ⟨U,hU,hUb,hUg⟩ := cone_fill K r hred hr (Nat.zero_le r) v g hg (compat_zero g)
      (w ∈ BaseSet K r s 0) (fun hb j => by
        match j with
        | 0 => exact hb
        | 1 => exact rowEnd_base K r hred hr v w hw hb)
    refine ⟨U,fun v' hv' => ?_,hUb,hUg 0,hUg 1⟩
    rw [over_unique K r hred hr v' v w hv' hw]
    exact hU
  rw [coneZero,dite_eq_left h]
  exact h.choose_spec

def ConeFace (s t : ℕ) (w : CellSystem X (PrismPoset s t))
    (U : CellSystem X (PrismPoset s (t+1))) : Prop :=
  match t, w, U with
  | 0, w, U => U.pull (rightFace 1) = rowEnd K r hred hr s w
  | t+1, w, U => ∀ j : Fin (t+2), U.pull (rightFace j.succ) =
      coneSystem K r hred hr s t (w.pull (rightFace j))

theorem coneSystem_spec (s t : ℕ) : t ≤ r →
    ∀ (v : (cocycleFunctor (HomGroup K r hred hr) r).obj (op ⦋s⦌ₛ))
      (w : CellSystem X (PrismPoset s t)), Over K r hred hr v w →
    (∀ v, Over K r hred hr v w → Over K r hred hr v (coneSystem K r hred hr s t w)) ∧
      (w ∈ BaseSet K r s t → coneSystem K r hred hr s t w ∈ BaseSet K r s (t+1)) ∧
      (coneSystem K r hred hr s t w).pull (rightFace 0) = w ∧
      ConeFace K r hred hr s t w (coneSystem K r hred hr s t w) := by
  induction t with
  | zero =>
    intro _ v w hw
    exact coneZero_spec K r hred hr v w hw
  | succ t ih =>
    intro ht v w hw
    have htr : t ≤ r := by omega
    have faces : ∀ g : Fin (t+3) → CellSystem X (PrismPoset s (t+1)), g 0 = w →
        (∀ a : Fin (t+2), g a.succ = coneSystem K r hred hr s t (w.pull (rightFace a))) →
        ∀ (j l : Fin (t+3)) (k k' : Fin (t+2)),
          (cofaceEmb k).trans (cofaceEmb j) = (cofaceEmb k').trans (cofaceEmb l) →
            (g j).pull (rightFace k) = (g l).pull (rightFace k') := by
      intro g hg0 hgs
      have spec : ∀ a : Fin (t+2), (coneSystem K r hred hr s t (w.pull (rightFace a))).pull
            (rightFace 0) = w.pull (rightFace a) ∧
          ConeFace K r hred hr s t (w.pull (rightFace a))
            (coneSystem K r hred hr s t (w.pull (rightFace a))) := by
        intro a
        have h1 := over_rightFace K r hred hr v w hw a
        exact (ih htr v _ h1).2.2
      have key : ∀ (j l : Fin (t+3)) (k k' : Fin (t+2)), j < l →
          (cofaceEmb k).trans (cofaceEmb j) = (cofaceEmb k').trans (cofaceEmb l) →
            (g j).pull (rightFace k) = (g l).pull (rightFace k') := by
        intro j l k k' hjl hkk
        obtain ⟨hk,hk'⟩ := coface_eq_of_lt hjl k k' hkk
        induction l using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hjl).elim
        | succ b =>
          have ekb : k = b := Fin.ext (by rw [Fin.val_succ] at hk; omega)
          subst b
          induction j using Fin.cases with
          | zero =>
            obtain rfl : k' = 0 := Fin.ext hk'
            rw [hg0,hgs]
            exact (spec k).1.symm
          | succ a =>
            have hab : a < k := Fin.succ_lt_succ_iff.mp hjl
            have hab' : a.val < k.val := hab
            rw [hgs,hgs]
            cases t with
            | zero =>
              have ha : a = 0 := Fin.ext (by
                have h1 := k.isLt
                rw [Fin.val_zero]
                omega)
              have hk1 : k = 1 := Fin.ext (by
                have h1 := k.isLt
                rw [Fin.val_one]
                omega)
              have hk2 : k' = 1 := Fin.ext (by
                rw [hk',ha,Fin.val_succ,Fin.val_zero,Fin.val_one])
              have h0 : (coneSystem K r hred hr s 0 (w.pull (rightFace a))).pull (rightFace 1) =
                  rowEnd K r hred hr s (w.pull (rightFace a)) := (spec a).2
              have h1 : (coneSystem K r hred hr s 0 (w.pull (rightFace k))).pull (rightFace 1) =
                  rowEnd K r hred hr s (w.pull (rightFace k)) := (spec k).2
              have e0 : rowEnd K r hred hr s (w.pull (rightFace a)) =
                  rowEnd K r hred hr s (w.pull (rightFace k)) := by
                rw [rowEnd_eq K r hred hr v _ (over_rightFace K r hred hr v w hw a),
                  rowEnd_eq K r hred hr v _ (over_rightFace K r hred hr v w hw k)]
              have e := h0.trans (e0.trans h1.symm)
              subst k'
              subst k
              exact e
            | succ t =>
              have hat : a.val < t+2 := by
                have h1 := k.isLt
                omega
              let a' : Fin (t+2) := ⟨a.val,hat⟩
              obtain ⟨c,hc⟩ : ∃ c : Fin (t+2), k = c.succ := by
                refine ⟨k.pred (fun h => ?_),(Fin.succ_pred _ _).symm⟩
                rw [h,Fin.val_zero] at hab'
                omega
              have hk2 : k' = a'.succ := Fin.ext (by rw [hk',Fin.val_succ,Fin.val_succ])
              have hac : a' ≤ c := by
                have h1 := congrArg Fin.val hc
                rw [Fin.val_succ] at h1
                exact Fin.le_def.mpr (by simp only [a']; omega)
              have h0 := (spec a).2 c
              have h1 := (spec k).2 a'
              have e1 : (coneSystem K r hred hr s (t+1) (w.pull (rightFace a))).pull (rightFace k) =
                  coneSystem K r hred hr s t ((w.pull (rightFace a)).pull (rightFace c)) :=
                (congrArg (fun i => (coneSystem K r hred hr s (t+1) (w.pull (rightFace a))).pull
                  (rightFace i)) hc).trans h0
              rw [hk2,h1,e1]
              refine congrArg (coneSystem K r hred hr s t) ?_
              refine Subtype.ext (funext fun n => funext fun x => ?_)
              refine congrArg (w.val n) (DFunLike.ext _ _ fun i => Prod.ext rfl ?_)
              have h2 := DFunLike.congr_fun (coface_comm a' c hac) (x i).2
              change c.succ.succAbove (a'.succAbove (x i).2) =
                a'.castSucc.succAbove (c.succAbove (x i).2) at h2
              have e2 : a'.castSucc = a := Fin.ext rfl
              rw [e2,← hc] at h2
              exact h2.symm
      intro j l k k' hkk
      rcases lt_trichotomy j l with h | h | h
      · exact key j l k k' h hkk
      · subst h
        have h1 := emb_trans_cancel _ _ _ hkk
        have h2 : k = k' := Fin.succAbove_left_injective (funext fun a => DFunLike.congr_fun h1 a)
        rw [h2]
      · exact (key l j k' k h hkk.symm).symm
    have h : ∃ U : CellSystem X (PrismPoset s (t+2)),
        (∀ v, Over K r hred hr v w → Over K r hred hr v U) ∧
        (w ∈ BaseSet K r s (t+1) → U ∈ BaseSet K r s (t+2)) ∧ U.pull (rightFace 0) = w ∧
        ∀ j : Fin (t+2), U.pull (rightFace j.succ) =
          coneSystem K r hred hr s t (w.pull (rightFace j)) := by
      let g : Fin (t+3) → CellSystem X (PrismPoset s (t+1)) :=
        Fin.cons w (fun j => coneSystem K r hred hr s t (w.pull (rightFace j)))
      have hg0 : g 0 = w := rfl
      have hgs : ∀ a : Fin (t+2), g a.succ = coneSystem K r hred hr s t (w.pull (rightFace a)) :=
        fun a => by simp only [g,Fin.cons_succ]
      have hg : ∀ j, Over K r hred hr v (g j) := by
        intro j
        induction j using Fin.cases with
        | zero => exact hw
        | succ a =>
          rw [hgs]
          have h1 := over_rightFace K r hred hr v w hw a
          exact (ih htr v _ h1).1 v h1
      obtain ⟨U,hU,hUb,hUg⟩ := cone_fill K r hred hr ht v g hg
        (compat_succ g (faces g hg0 hgs))
        (w ∈ BaseSet K r s (t+1)) (fun hb j => by
          induction j using Fin.cases with
          | zero => exact hb
          | succ a =>
            rw [hgs]
            exact (ih htr v _ (over_rightFace K r hred hr v w hw a)).2.1
              (base_pull K r _ w hb))
      refine ⟨U,fun v' hv' => ?_,hUb,hUg 0,fun a => (hUg a.succ).trans (hgs a)⟩
      rw [over_unique K r hred hr v' v w hv' hw]
      exact hU
    have e : coneSystem K r hred hr s (t+1) w = h.choose := dite_eq_left h
    rw [e]
    exact h.choose_spec

end Zigzag

end Novikov
