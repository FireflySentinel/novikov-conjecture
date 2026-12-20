module

public import Novikov.RationalBarColimits
public import Novikov.BanachStableFibre

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex Opposite AlgebraicTopology
open scoped Simplicial

namespace Novikov

abbrev RationalChain := ChainComplex (ModuleCat.{1} ℚ) ℤ

abbrev RationalBicomplex :=
  HomologicalComplex₂ (ModuleCat.{1} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ)

theorem nextRationalDegree (n : ℤ) : (ComplexShape.down ℤ).Rel (n+1) n := rfl

theorem cofiberDegreeExists (n : ℤ) : ∃ m, (ComplexShape.down ℤ).Rel m n :=
  ⟨n+1,nextRationalDegree n⟩

abbrev rationalCofiberFunctor : Arrow RationalChain ⥤ RationalChain where
  obj X := homotopyCofiber X.hom
  map {X Y} f := homotopyCofiber.mapArrowHom X.hom Y.hom cofiberDegreeExists f
  map_id X := homotopyCofiber.mapArrowHom_id X.hom cofiberDegreeExists
  map_comp f g := homotopyCofiber.mapArrowHom_comp _ _ _ cofiberDegreeExists f g

@[reassoc (attr := simp)]
theorem rationalCofiberFunctor_map_inl {X Y : Arrow RationalChain} (f : X ⟶ Y) (n m : ℤ)
    (h : (ComplexShape.down ℤ).Rel n m) :
    homotopyCofiber.inlX X.hom m n h ≫ (rationalCofiberFunctor.map f).f n =
      f.left.f m ≫ homotopyCofiber.inlX Y.hom m n h := by
  change _ ≫ (homotopyCofiber.mapArrowHom X.hom Y.hom cofiberDegreeExists f).f n = _
  unfold homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inlX_desc_f]
  simp [Homotopy.trans,Homotopy.compLeft,Homotopy.ofEq,homotopyCofiber.inrCompHomotopy_hom _ _ _ _ h]

@[reassoc (attr := simp)]
theorem rationalCofiberFunctor_map_inrX {X Y : Arrow RationalChain} (f : X ⟶ Y) (n : ℤ) :
    homotopyCofiber.inrX X.hom n ≫ (rationalCofiberFunctor.map f).f n =
      f.right.f n ≫ homotopyCofiber.inrX Y.hom n := by
  change _ ≫ (homotopyCofiber.mapArrowHom X.hom Y.hom cofiberDegreeExists f).f n = _
  unfold homotopyCofiber.mapArrowHom
  rw [homotopyCofiber.inrX_desc_f]
  rfl

@[reassoc]
theorem rationalCofiberFunctor_map_inr {X Y : Arrow RationalChain} (f : X ⟶ Y) :
    homotopyCofiber.inr X.hom ≫ rationalCofiberFunctor.map f =
      f.right ≫ homotopyCofiber.inr Y.hom :=
  HomologicalComplex.hom_ext _ _ (rationalCofiberFunctor_map_inrX f)

instance : rationalCofiberFunctor.Additive where
  map_add {X Y} f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply homotopyCofiber.ext_from_X X.hom (n-1) n (Banach.previousChainDegree n)
    · rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, rationalCofiberFunctor_map_inl,
        rationalCofiberFunctor_map_inl, rationalCofiberFunctor_map_inl]
      exact Preadditive.add_comp _ _ _ (f.left.f (n-1)) (g.left.f (n-1))
        (homotopyCofiber.inlX Y.hom (n-1) n (Banach.previousChainDegree n))
    · rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, rationalCofiberFunctor_map_inrX,
        rationalCofiberFunctor_map_inrX, rationalCofiberFunctor_map_inrX]
      exact Preadditive.add_comp _ _ _ (f.right.f n) (g.right.f n) (homotopyCofiber.inrX Y.hom n)

abbrev rationalBicomplexArrow {K L : RationalBicomplex} (φ : K ⟶ L) :
    ChainComplex (Arrow RationalChain) ℕ where
  X p := Arrow.mk (φ.f p)
  d p q := Arrow.homMk' (K.d p q) (L.d p q) (φ.comm p q).symm
  shape p q h := by
    apply Arrow.hom_ext
    · exact K.shape p q h
    · exact L.shape p q h
  d_comp_d' p q r _ _ := by
    apply Arrow.hom_ext
    · exact K.d_comp_d p q r
    · exact L.d_comp_d p q r

abbrev rationalVerticalCofiber {K L : RationalBicomplex} (φ : K ⟶ L) : RationalBicomplex :=
  (rationalCofiberFunctor.mapHomologicalComplex (ComplexShape.down ℕ)).obj (rationalBicomplexArrow φ)

def rationalVerticalCofiberInr {K L : RationalBicomplex} (φ : K ⟶ L) :
    L ⟶ rationalVerticalCofiber φ where
  f p := homotopyCofiber.inr (φ.f p)
  comm' _ _ _ := rationalCofiberFunctor_map_inr _

abbrev rationalPointwiseArrow {C : Type} [Category.{0} C] {F E : C ⥤ RationalChain} (φ : F ⟶ E) :
    C ⥤ Arrow RationalChain where
  obj c := Arrow.mk (φ.app c)
  map f := Arrow.homMk' (F.map f) (E.map f) (φ.naturality f)
  map_id c := by ext <;> simp
  map_comp f g := by ext <;> simp

abbrev rationalPointwiseCofiber {C : Type} [Category.{0} C] {F E : C ⥤ RationalChain} (φ : F ⟶ E) :
    C ⥤ RationalChain :=
  rationalPointwiseArrow φ ⋙ rationalCofiberFunctor

def rationalPointwiseCofiberInr {C : Type} [Category.{0} C] {F E : C ⥤ RationalChain} (φ : F ⟶ E) :
    E ⟶ rationalPointwiseCofiber φ where
  app c := homotopyCofiber.inr (φ.app c)
  naturality _ _ f := (rationalCofiberFunctor_map_inr ((rationalPointwiseArrow φ).map f)).symm

def rationalPointwiseCofiberDesc {C : Type} [Category.{0} C] {F E D : C ⥤ RationalChain}
    (φ : F ⟶ E) (ψ : E ⟶ D) (h : φ ≫ ψ=0) : rationalPointwiseCofiber φ ⟶ D where
  app c := Banach.extensionChainCofiberMap (φ.app c) (ψ.app c) (congrArg (fun e => e.app c) h)
  naturality c d f := (Banach.extensionChainCofiberMap_natural
    (φ.app c) (ψ.app c) (congrArg (fun e => e.app c) h)
    (φ.app d) (ψ.app d) (congrArg (fun e => e.app d) h)
    (F.map f) (E.map f) (D.map f) (φ.naturality f) (ψ.naturality f).symm).symm

@[reassoc]
theorem rationalPointwiseCofiberDesc_inr {C : Type} [Category.{0} C] {F E D : C ⥤ RationalChain}
    (φ : F ⟶ E) (ψ : E ⟶ D) (h : φ ≫ ψ=0) :
    rationalPointwiseCofiberInr φ ≫ rationalPointwiseCofiberDesc φ ψ h = ψ := by
  apply NatTrans.ext
  funext c
  exact Banach.extensionChainCofiberMap_inr _ _ _

section Total

variable {K L : RationalBicomplex} (φ : K ⟶ L)

abbrev rationalTotal (T : RationalBicomplex) := T.total (ComplexShape.down ℤ)

abbrev rationalTotalMap := HomologicalComplex₂.total.map φ (ComplexShape.down ℤ)

abbrev totalι (T : RationalBicomplex) (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n) :=
  T.ιTotal (ComplexShape.down ℤ) p q n h

abbrev cofiberSign (p : ℕ) : ℤˣ := (-1)^p

private theorem cofiberSign_succ (p : ℕ) : cofiberSign (p+1) = -cofiberSign p := by
  simp [cofiberSign,pow_succ]

private theorem cofiberSign_mul_self (p : ℕ) : cofiberSign p * cofiberSign p = 1 := by
  rw [cofiberSign,← mul_pow]
  simp

def totalCofiberInlColumn (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n-1) :
    (K.X p).X q ⟶ (rationalTotal (rationalVerticalCofiber φ)).X n :=
  cofiberSign p • (homotopyCofiber.inlX (φ.f p) q (q+1) (nextRationalDegree q) ≫
    totalι (rationalVerticalCofiber φ) p (q+1) n (by omega))

def totalCofiberInrColumn (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n) :
    (L.X p).X q ⟶ (rationalTotal (rationalVerticalCofiber φ)).X n :=
  homotopyCofiber.inrX (φ.f p) q ≫ totalι (rationalVerticalCofiber φ) p q n h

def totalCofiberDegreeHom (n : ℤ) :
    (homotopyCofiber (rationalTotalMap φ)).X n ⟶ (rationalTotal (rationalVerticalCofiber φ)).X n :=
  homotopyCofiber.fstX (rationalTotalMap φ) n (n-1) (Banach.previousChainDegree n) ≫
    K.totalDesc (c₁₂:=ComplexShape.down ℤ) (i₁₂:=n-1)
      (fun p q h => totalCofiberInlColumn φ p q n h) +
  homotopyCofiber.sndX (rationalTotalMap φ) n ≫
    L.totalDesc (c₁₂:=ComplexShape.down ℤ) (i₁₂:=n)
      (fun p q h => totalCofiberInrColumn φ p q n h)

@[reassoc (attr := simp)]
private theorem totalCofiberDegreeHom_inl (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n-1) :
    totalι K p q (n-1) h ≫
      homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n) ≫
      totalCofiberDegreeHom φ n = totalCofiberInlColumn φ p q n h := by
  simp [totalCofiberDegreeHom,Preadditive.comp_add]

@[reassoc]
private theorem totalCofiberDegreeHom_inl_to (p : ℕ) (q k n : ℤ)
    (h : (p:ℤ)+q=n-1) (hk : (ComplexShape.down ℤ).Rel k q) :
    totalι K p q (n-1) h ≫
      homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n) ≫
      totalCofiberDegreeHom φ n =
    cofiberSign p • (homotopyCofiber.inlX (φ.f p) q k hk ≫
      totalι (rationalVerticalCofiber φ) p k n (by change q+1=k at hk; omega)) := by
  have e : k=q+1 := hk.symm
  subst k
  exact totalCofiberDegreeHom_inl φ p q n h

@[reassoc (attr := simp)]
private theorem totalCofiberDegreeHom_inr (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n) :
    totalι L p q n h ≫ homotopyCofiber.inrX (rationalTotalMap φ) n ≫
      totalCofiberDegreeHom φ n = totalCofiberInrColumn φ p q n h := by
  simp [totalCofiberDegreeHom,Preadditive.comp_add]

def totalCofiberDegreeInv (n : ℤ) :
    (rationalTotal (rationalVerticalCofiber φ)).X n ⟶ (homotopyCofiber (rationalTotalMap φ)).X n :=
  (rationalVerticalCofiber φ).totalDesc (c₁₂:=ComplexShape.down ℤ) (i₁₂:=n) fun p q h =>
    homotopyCofiber.fstX (φ.f p) q (q-1) (Banach.previousChainDegree q) ≫
      (cofiberSign p • (totalι K p (q-1) (n-1) (by change (p:ℤ)+q=n at h; omega) ≫
        homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n))) +
    homotopyCofiber.sndX (φ.f p) q ≫
      totalι L p q n h ≫ homotopyCofiber.inrX (rationalTotalMap φ) n

@[reassoc (attr := simp)]
private theorem totalCofiberDegreeInv_inl_prev (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n) :
    homotopyCofiber.inlX (φ.f p) (q-1) q (Banach.previousChainDegree q) ≫
      totalι (rationalVerticalCofiber φ) p q n h ≫ totalCofiberDegreeInv φ n =
      cofiberSign p • (totalι K p (q-1) (n-1) (by omega) ≫
        homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n)) := by
  unfold totalCofiberDegreeInv
  erw [HomologicalComplex₂.ι_totalDesc]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, homotopyCofiber.inlX_fstX_assoc,
    homotopyCofiber.inlX_sndX_assoc, zero_comp, add_zero]

@[reassoc]
private theorem totalCofiberDegreeInv_inl_from (p : ℕ) (q k n : ℤ)
    (h : (p:ℤ)+k=n) (hk : (ComplexShape.down ℤ).Rel k q) :
    homotopyCofiber.inlX (φ.f p) q k hk ≫
      totalι (rationalVerticalCofiber φ) p k n h ≫ totalCofiberDegreeInv φ n =
      cofiberSign p • (totalι K p q (n-1) (by change q+1=k at hk; omega) ≫
        homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n)) := by
  have e : q=k-1 := by change q+1=k at hk; omega
  subst q
  exact totalCofiberDegreeInv_inl_prev φ p k n h

@[reassoc (attr := simp)]
private theorem totalCofiberDegreeInv_inl (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n-1) :
    homotopyCofiber.inlX (φ.f p) q (q+1) (nextRationalDegree q) ≫
      totalι (rationalVerticalCofiber φ) p (q+1) n (by omega) ≫ totalCofiberDegreeInv φ n =
      cofiberSign p • (totalι K p q (n-1) h ≫
        homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n)) := by
  have hq : (p:ℤ)+(q+1)=n := by omega
  exact totalCofiberDegreeInv_inl_from φ p q (q+1) n hq (nextRationalDegree q)

@[reassoc (attr := simp)]
private theorem totalCofiberDegreeInv_inr (p : ℕ) (q n : ℤ) (h : (p:ℤ)+q=n) :
    homotopyCofiber.inrX (φ.f p) q ≫ totalι (rationalVerticalCofiber φ) p q n h ≫
      totalCofiberDegreeInv φ n =
        totalι L p q n h ≫ homotopyCofiber.inrX (rationalTotalMap φ) n := by
  unfold totalCofiberDegreeInv
  erw [HomologicalComplex₂.ι_totalDesc]
  simp only [Preadditive.comp_add, Linear.comp_units_smul,
    homotopyCofiber.inrX_fstX_assoc, zero_comp, smul_zero, zero_add, homotopyCofiber.inrX_sndX_assoc]

def totalCofiberDegreeIso (n : ℤ) :
    (homotopyCofiber (rationalTotalMap φ)).X n ≅ (rationalTotal (rationalVerticalCofiber φ)).X n where
  hom := totalCofiberDegreeHom φ n
  inv := totalCofiberDegreeInv φ n
  hom_inv_id := by
    apply homotopyCofiber.ext_from_X (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n)
    · apply HomologicalComplex₂.total.hom_ext
      intro p q h
      change totalι K p q (n-1) h ≫
          homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n _ ≫
          totalCofiberDegreeHom φ n ≫ totalCofiberDegreeInv φ n = _
      rw [totalCofiberDegreeHom_inl_assoc φ p q n h, totalCofiberInlColumn, Linear.units_smul_comp,
        Category.assoc, totalCofiberDegreeInv_inl φ p q n h, smul_smul, cofiberSign_mul_self, one_smul]
      exact (congrArg (fun k => totalι K p q (n-1) h ≫ k)
        (Category.comp_id (homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n
          (Banach.previousChainDegree n)))).symm
    · apply HomologicalComplex₂.total.hom_ext
      intro p q h
      change totalι L p q n h ≫ homotopyCofiber.inrX (rationalTotalMap φ) n ≫
          totalCofiberDegreeHom φ n ≫ totalCofiberDegreeInv φ n = _
      rw [totalCofiberDegreeHom_inr_assoc φ p q n h, totalCofiberInrColumn, Category.assoc,
        totalCofiberDegreeInv_inr φ p q n h]
      exact (congrArg (fun k => totalι L p q n h ≫ k)
        (Category.comp_id (homotopyCofiber.inrX (rationalTotalMap φ) n))).symm
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    apply homotopyCofiber.ext_from_X (φ.f p) (q-1) q (Banach.previousChainDegree q)
    · have hn : (p:ℤ)+(q-1)=n-1 := by change (p:ℤ)+q=n at h; omega
      rw [totalCofiberDegreeInv_inl_prev_assoc φ p q n h, Linear.units_smul_comp, Category.assoc,
        totalCofiberDegreeHom_inl_to φ p (q-1) q n hn (Banach.previousChainDegree q),
        smul_smul, cofiberSign_mul_self, one_smul]
      exact (congrArg (fun k => homotopyCofiber.inlX (φ.f p) (q-1) q
        (Banach.previousChainDegree q) ≫ k) (Category.comp_id (totalι (rationalVerticalCofiber φ) p q n h))).symm
    · rw [totalCofiberDegreeInv_inr_assoc φ p q n h, totalCofiberDegreeHom_inr φ p q n h,
        totalCofiberInrColumn]
      exact (congrArg (fun k => homotopyCofiber.inrX (φ.f p) q ≫ k)
        (Category.comp_id (totalι (rationalVerticalCofiber φ) p q n h))).symm

@[reassoc]
private theorem totalι_d_zero (T : RationalBicomplex) (q n : ℤ) (h : (0:ℤ)+q=n) :
    totalι T 0 q n h ≫ (rationalTotal T).d n (n-1) =
      (T.X 0).d q (q-1) ≫ totalι T 0 (q-1) (n-1) (by omega) := by
  rw [HomologicalComplex₂.total_d,Preadditive.comp_add,HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,T.d₁_eq_zero (ComplexShape.down ℤ) 0 q (n-1) (by decide)]
  rw [T.d₂_eq (ComplexShape.down ℤ) 0 (Banach.previousChainDegree q) (n-1) (by
    change (0:ℤ)+(q-1)=n-1
    omega)]
  simp only [zero_add]
  change (1 : ℤˣ) • _ = _
  rw [one_smul]

@[reassoc]
private theorem totalι_d_succ (T : RationalBicomplex) (p : ℕ) (q n : ℤ) (h : ((p+1:ℕ):ℤ)+q=n) :
    totalι T (p+1) q n h ≫ (rationalTotal T).d n (n-1) =
      (T.d (p+1) p).f q ≫ totalι T p q (n-1) (by omega) +
      cofiberSign (p+1) • ((T.X (p+1)).d q (q-1) ≫ totalι T (p+1) (q-1) (n-1) (by omega)) := by
  rw [HomologicalComplex₂.total_d,Preadditive.comp_add,HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,T.d₁_eq (ComplexShape.down ℤ) (show (ComplexShape.down ℕ).Rel (p+1) p from rfl)
      q (n-1) (by change (p:ℤ)+q=n-1; omega),
    T.d₂_eq (ComplexShape.down ℤ) (p+1) (Banach.previousChainDegree q) (n-1) (by
      change ((p+1:ℕ):ℤ)+(q-1)=n-1
      omega)]
  change (1 : ℤˣ) • _ + cofiberSign (p+1) • _ = _
  rw [one_smul]

@[reassoc]
private theorem totalι_d_zero_to (T : RationalBicomplex) (q r n m : ℤ) (h : (0:ℤ)+q=n)
    (hq : (ComplexShape.down ℤ).Rel q r) (hn : (ComplexShape.down ℤ).Rel n m) :
    totalι T 0 q n h ≫ (rationalTotal T).d n m =
      (T.X 0).d q r ≫ totalι T 0 r m (by change r+1=q at hq; change m+1=n at hn; omega) := by
  have eq : r=q-1 := by change r+1=q at hq; omega
  have en : m=n-1 := by change m+1=n at hn; omega
  subst r
  subst m
  exact totalι_d_zero T q n h

@[reassoc]
private theorem totalι_d_succ_to (T : RationalBicomplex) (p : ℕ) (q r n m : ℤ)
    (h : ((p+1:ℕ):ℤ)+q=n)
    (hq : (ComplexShape.down ℤ).Rel q r) (hn : (ComplexShape.down ℤ).Rel n m) :
    totalι T (p+1) q n h ≫ (rationalTotal T).d n m =
      (T.d (p+1) p).f q ≫ totalι T p q m (by change m+1=n at hn; omega) +
      cofiberSign (p+1) • ((T.X (p+1)).d q r ≫ totalι T (p+1) r m (by
        change r+1=q at hq
        change m+1=n at hn
        omega)) := by
  have eq : r=q-1 := by change r+1=q at hq; omega
  have en : m=n-1 := by change m+1=n at hn; omega
  subst r
  subst m
  exact totalι_d_succ T p q n h

private theorem totalCofiberDegreeHom_on_inr (n : ℤ) :
    homotopyCofiber.inrX (rationalTotalMap φ) n ≫ totalCofiberDegreeHom φ n =
      (HomologicalComplex₂.total.map (rationalVerticalCofiberInr φ) (ComplexShape.down ℤ)).f n := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  rw [HomologicalComplex₂.ιTotal_map]
  exact totalCofiberDegreeHom_inr φ p q n h

private theorem totalCofiberDegreeHom_comm_inr (n m : ℤ) :
    homotopyCofiber.inrX (rationalTotalMap φ) n ≫ totalCofiberDegreeHom φ n ≫
        (rationalTotal (rationalVerticalCofiber φ)).d n m =
      homotopyCofiber.inrX (rationalTotalMap φ) n ≫
        (homotopyCofiber (rationalTotalMap φ)).d n m ≫ totalCofiberDegreeHom φ m := by
  rw [← Category.assoc, totalCofiberDegreeHom_on_inr,homotopyCofiber_d,
    homotopyCofiber.inrX_d_assoc,totalCofiberDegreeHom_on_inr]
  exact (HomologicalComplex₂.total.map (rationalVerticalCofiberInr φ) (ComplexShape.down ℤ)).comm n m

private theorem totalCofiberDegreeHom_comm_inl (n : ℤ) :
    homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n) ≫
      totalCofiberDegreeHom φ n ≫ (rationalTotal (rationalVerticalCofiber φ)).d n (n-1) =
    homotopyCofiber.inlX (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n) ≫
      (homotopyCofiber (rationalTotalMap φ)).d n (n-1) ≫ totalCofiberDegreeHom φ (n-1) := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q h
  simp only [totalCofiberDegreeHom_inl_assoc, homotopyCofiber_d,
    homotopyCofiber.inlX_d_assoc _ _ _ _ (Banach.previousChainDegree n)
      (Banach.previousChainDegree (n-1))]
  cases p with
  | zero =>
    have he : (0:ℤ)+(q+1)=n := by change (0:ℤ)+q=n-1 at h; omega
    have hk : (0:ℤ)+(q-1)=n-1-1 := by change (0:ℤ)+q=n-1 at h; omega
    simp only [totalCofiberInlColumn, cofiberSign, pow_zero, one_smul, Category.assoc]
    erw [totalι_d_zero_to (rationalVerticalCofiber φ) (q+1) q n (n-1) he
      (nextRationalDegree q) (Banach.previousChainDegree n)]
    change homotopyCofiber.inlX (φ.f 0) q (q+1) _ ≫
      (homotopyCofiber (φ.f 0)).d (q+1) q ≫ totalι (rationalVerticalCofiber φ) 0 q (n-1) h = _
    rw [homotopyCofiber_d, homotopyCofiber.inlX_d_assoc _ _ _ _
      (nextRationalDegree q) (Banach.previousChainDegree q), Preadditive.add_comp]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      Preadditive.comp_neg, Preadditive.neg_comp, HomologicalComplex₂.ιTotal_map_assoc]
    erw [totalι_d_zero_to_assoc K q (q-1) (n-1) (n-1-1) h
      (Banach.previousChainDegree q) (Banach.previousChainDegree (n-1))]
    simp only [totalCofiberDegreeHom_inl_to φ 0 (q-1) q (n-1) hk (Banach.previousChainDegree q),
      totalCofiberDegreeHom_inr,
      totalCofiberInrColumn, cofiberSign, pow_zero, one_smul]
  | succ p =>
    have h' : ((p+1:ℕ):ℤ)+q=n-1 := h
    have he : ((p+1:ℕ):ℤ)+(q+1)=n := by omega
    have hh : (p:ℤ)+q=n-1-1 := by omega
    have hv : ((p+1:ℕ):ℤ)+(q-1)=n-1-1 := by omega
    simp only [totalCofiberInlColumn, Category.assoc, Linear.units_smul_comp]
    erw [totalι_d_succ_to (rationalVerticalCofiber φ) p (q+1) q n (n-1) he
      (nextRationalDegree q) (Banach.previousChainDegree n)]
    simp only [Preadditive.comp_add, Linear.comp_units_smul]
    let w : Arrow.mk (φ.f (p+1)) ⟶ Arrow.mk (φ.f p) :=
      Arrow.homMk' (K.d (p+1) p) (L.d (p+1) p) (φ.comm (p+1) p).symm
    have hd : (rationalVerticalCofiber φ).d (p+1) p = rationalCofiberFunctor.map
        w := rfl
    have hw := rationalCofiberFunctor_map_inl_assoc
      (X:=Arrow.mk (φ.f (p+1))) (Y:=Arrow.mk (φ.f p)) w (q+1) q (nextRationalDegree q)
      (totalι (rationalVerticalCofiber φ) p (q+1) (n-1) (by omega))
    erw [hd, hw]
    erw [homotopyCofiber_d,
      homotopyCofiber.inlX_d_assoc _ _ _ _ (nextRationalDegree q) (Banach.previousChainDegree q)]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      Preadditive.comp_neg, Preadditive.neg_comp, HomologicalComplex₂.ιTotal_map_assoc]
    erw [totalι_d_succ_to_assoc K p q (q-1) (n-1) (n-1-1) h'
      (Banach.previousChainDegree q) (Banach.previousChainDegree (n-1))]
    simp only [Category.assoc, Preadditive.add_comp, Linear.units_smul_comp,
      totalCofiberDegreeHom_inl_to φ p q (q+1) (n-1) hh (nextRationalDegree q),
      totalCofiberDegreeHom_inl_to φ (p+1) (q-1) q (n-1) hv (Banach.previousChainDegree q),
      totalCofiberDegreeHom_inr, totalCofiberInrColumn, w, Arrow.homMk'_left, Linear.comp_units_smul,
      smul_add, smul_smul, cofiberSign_mul_self, one_smul]
    rw [cofiberSign_succ]
    simp only [neg_add_rev, Units.neg_smul]
    let X := (K.X (p+1)).X q
    let Y := (rationalTotal (rationalVerticalCofiber φ)).X (n-1)
    let a : X ⟶ Y := -(cofiberSign p • ((K.d (p+1) p).f q ≫
      homotopyCofiber.inlX (φ.f p) q (q+1) (nextRationalDegree q) ≫
        totalι (rationalVerticalCofiber φ) p (q+1) (n-1) (by omega)))
    let b : X ⟶ Y := -(K.X (p+1)).d q (q-1) ≫
      homotopyCofiber.inlX (φ.f (p+1)) (q-1) q (Banach.previousChainDegree q) ≫
        totalι (rationalVerticalCofiber φ) (p+1) q (n-1) h'
    let c : X ⟶ Y := (φ.f (p+1)).f q ≫
      homotopyCofiber.inrX (φ.f (p+1)) q ≫ totalι (rationalVerticalCofiber φ) (p+1) q (n-1) h'
    change a + (b + c) = (b + a) + c
    exact (add_assoc a b c).symm.trans (congrArg (fun t => t+c) (add_comm a b))

def rationalTotalCofiberIso : homotopyCofiber (rationalTotalMap φ) ≅ rationalTotal (rationalVerticalCofiber φ) :=
  HomologicalComplex.Hom.isoOfComponents (totalCofiberDegreeIso φ) fun n m rel => by
    have hm : m=n-1 := by change m+1=n at rel; omega
    subst m
    apply homotopyCofiber.ext_from_X (rationalTotalMap φ) (n-1) n (Banach.previousChainDegree n)
    · simpa only [totalCofiberDegreeIso,Category.assoc] using totalCofiberDegreeHom_comm_inl φ n
    · simpa only [totalCofiberDegreeIso,Category.assoc] using totalCofiberDegreeHom_comm_inr φ n (n-1)

@[reassoc]
theorem rationalTotalCofiberIso_inr :
    homotopyCofiber.inr (rationalTotalMap φ) ≫ (rationalTotalCofiberIso φ).hom =
      HomologicalComplex₂.total.map (rationalVerticalCofiberInr φ) (ComplexShape.down ℤ) :=
  HomologicalComplex.hom_ext _ _ (totalCofiberDegreeHom_on_inr φ)

end Total

section Coproduct

variable {I : Type} (X Y : I → RationalChain) (a : ∀ i, X i ⟶ Y i)

def rationalCoproductChainMap : (∐ X) ⟶ (∐ Y) :=
  Sigma.desc fun i => a i ≫ Sigma.ι Y i

def rationalCoproductChainMapSquare (i : I) :
    Arrow.mk (a i) ⟶ Arrow.mk (rationalCoproductChainMap X Y a) :=
  Arrow.homMk' (Sigma.ι X i) (Sigma.ι Y i) (Sigma.ι_comp_desc _ _)

@[reassoc (attr := simp)]
private theorem rationalCoproductChainMapSquare_inl (n : ℤ) (i : I) :
    homotopyCofiber.inlX (a i) (n-1) n (Banach.previousChainDegree n) ≫
      (rationalCofiberFunctor.map (rationalCoproductChainMapSquare X Y a i)).f n =
    (Sigma.ι X i).f (n-1) ≫
      homotopyCofiber.inlX (rationalCoproductChainMap X Y a) (n-1) n (Banach.previousChainDegree n) :=
  rationalCofiberFunctor_map_inl (X:=Arrow.mk (a i)) (Y:=Arrow.mk (rationalCoproductChainMap X Y a))
    (rationalCoproductChainMapSquare X Y a i) n (n-1) (Banach.previousChainDegree n)

@[reassoc (attr := simp)]
private theorem rationalCoproductChainMapSquare_inr (n : ℤ) (i : I) :
    homotopyCofiber.inrX (a i) n ≫
      (rationalCofiberFunctor.map (rationalCoproductChainMapSquare X Y a i)).f n =
    (Sigma.ι Y i).f n ≫ homotopyCofiber.inrX (rationalCoproductChainMap X Y a) n :=
  rationalCofiberFunctor_map_inrX (X:=Arrow.mk (a i)) (Y:=Arrow.mk (rationalCoproductChainMap X Y a))
    (rationalCoproductChainMapSquare X Y a i) n

def rationalCofiberCoproductHom :
    (∐ fun i => homotopyCofiber (a i)) ⟶ homotopyCofiber (rationalCoproductChainMap X Y a) :=
  Sigma.desc fun i => rationalCofiberFunctor.map (rationalCoproductChainMapSquare X Y a i)

@[reassoc (attr := simp)]
private theorem rationalCofiberCoproductHom_ι (i : I) :
    Sigma.ι (fun i => homotopyCofiber (a i)) i ≫ rationalCofiberCoproductHom X Y a =
      rationalCofiberFunctor.map (rationalCoproductChainMapSquare X Y a i) :=
  Sigma.ι_comp_desc _ _

@[reassoc (attr := simp)]
private theorem rationalCofiberCoproductHom_ι_f (n : ℤ) (i : I) :
    (Sigma.ι (fun i => homotopyCofiber (a i)) i).f n ≫ (rationalCofiberCoproductHom X Y a).f n =
      (rationalCofiberFunctor.map (rationalCoproductChainMapSquare X Y a i)).f n :=
  congrArg (fun k => k.f n) (rationalCofiberCoproductHom_ι X Y a i)

def rationalCoproductComponentCocone (Z : I → RationalChain) (n : ℤ)
    {P : ModuleCat.{1} ℚ} (b : ∀ i, (Z i).X n ⟶ P) :
    Cocone (Discrete.functor Z ⋙ eval (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n) where
  pt := P
  ι := {
    app := fun i => b i.as
    naturality i j f := by
      have e : i = j := Discrete.ext (Discrete.eq_of_hom f)
      subst j
      have he : f = 𝟙 i := Subsingleton.elim _ _
      rw [he]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm }

def rationalCoproductComponentDesc (Z : I → RationalChain) (n : ℤ)
    {P : ModuleCat.{1} ℚ} (b : ∀ i, (Z i).X n ⟶ P) : (∐ Z).X n ⟶ P :=
  (isColimitOfPreserves (eval (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n)
    (colimit.isColimit (Discrete.functor Z))).desc (rationalCoproductComponentCocone Z n b)

@[reassoc (attr := simp)]
private theorem rationalCoproductComponentDesc_inclusion (Z : I → RationalChain) (n : ℤ)
    {P : ModuleCat.{1} ℚ} (b : ∀ i, (Z i).X n ⟶ P) (i : I) :
    (Sigma.ι Z i).f n ≫ rationalCoproductComponentDesc Z n b = b i := by
  exact (isColimitOfPreserves (eval (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) n)
    (colimit.isColimit (Discrete.functor Z))).fac (rationalCoproductComponentCocone Z n b) ⟨i⟩

private theorem rationalCoproductComponent_ext (Z : I → RationalChain) (n : ℤ)
    {P : ModuleCat.{1} ℚ} {a b : (∐ Z).X n ⟶ P}
    (h : ∀ i, (Sigma.ι Z i).f n ≫ a = (Sigma.ι Z i).f n ≫ b) : a=b :=
  (isColimitOfPreserves (eval _ _ n) (colimit.isColimit (Discrete.functor Z))).hom_ext
    (fun i => h i.as)

def rationalCofiberCoproductInvComponent (n : ℤ) :
    (homotopyCofiber (rationalCoproductChainMap X Y a)).X n ⟶ (∐ fun i => homotopyCofiber (a i)).X n :=
  homotopyCofiber.fstX (rationalCoproductChainMap X Y a) n (n-1) (Banach.previousChainDegree n) ≫
    rationalCoproductComponentDesc X (n-1) (fun i =>
      homotopyCofiber.inlX (a i) (n-1) n (Banach.previousChainDegree n) ≫
        (Sigma.ι (fun j => homotopyCofiber (a j)) i).f n) +
  homotopyCofiber.sndX (rationalCoproductChainMap X Y a) n ≫ rationalCoproductComponentDesc Y n (fun i =>
    homotopyCofiber.inrX (a i) n ≫ (Sigma.ι (fun j => homotopyCofiber (a j)) i).f n)

def rationalCofiberCoproductDegreeIso (n : ℤ) :
    (∐ fun i => homotopyCofiber (a i)).X n ≅ (homotopyCofiber (rationalCoproductChainMap X Y a)).X n where
  hom := (rationalCofiberCoproductHom X Y a).f n
  inv := rationalCofiberCoproductInvComponent X Y a n
  hom_inv_id := by
    apply rationalCoproductComponent_ext
    intro i
    rw [rationalCofiberCoproductHom_ι_f_assoc,Category.comp_id]
    apply homotopyCofiber.ext_from_X (a i) (n-1) n (Banach.previousChainDegree n)
    · rw [← Category.assoc, rationalCoproductChainMapSquare_inl X Y a n i]
      simp [rationalCofiberCoproductInvComponent, Preadditive.comp_add, Category.assoc]
    · rw [← Category.assoc, rationalCoproductChainMapSquare_inr X Y a n i]
      simp [rationalCofiberCoproductInvComponent, Preadditive.comp_add, Category.assoc]
  inv_hom_id := by
    apply homotopyCofiber.ext_from_X (rationalCoproductChainMap X Y a) (n-1) n
      (Banach.previousChainDegree n)
    · simp [rationalCofiberCoproductInvComponent, Preadditive.comp_add]
      apply rationalCoproductComponent_ext
      intro i
      simp only [rationalCoproductComponentDesc_inclusion_assoc, Category.assoc, rationalCofiberCoproductHom_ι_f]
      exact rationalCoproductChainMapSquare_inl X Y a n i
    · simp [rationalCofiberCoproductInvComponent, Preadditive.comp_add]
      apply rationalCoproductComponent_ext
      intro i
      simp only [rationalCoproductComponentDesc_inclusion_assoc, Category.assoc, rationalCofiberCoproductHom_ι_f]
      exact rationalCoproductChainMapSquare_inr X Y a n i

def rationalCofiberCoproductIso :
    (∐ fun i => homotopyCofiber (a i)) ≅ homotopyCofiber (rationalCoproductChainMap X Y a) :=
  HomologicalComplex.Hom.isoOfComponents (rationalCofiberCoproductDegreeIso X Y a)
    (fun n m _ => (rationalCofiberCoproductHom X Y a).comm n m)

@[reassoc]
private theorem rationalCofiberCoproductIso_inv_inl (q n : ℤ) (h : (ComplexShape.down ℤ).Rel n q) (i : I) :
    (Sigma.ι X i).f q ≫ homotopyCofiber.inlX (rationalCoproductChainMap X Y a) q n h ≫
      (rationalCofiberCoproductIso X Y a).inv.f n =
      homotopyCofiber.inlX (a i) q n h ≫ (Sigma.ι (fun j => homotopyCofiber (a j)) i).f n := by
  obtain rfl : q=n-1 := by change q+1=n at h; omega
  change _ ≫ _ ≫ rationalCofiberCoproductInvComponent X Y a n = _
  simp [rationalCofiberCoproductInvComponent,Preadditive.comp_add]

end Coproduct

section Bar

variable {C : Type} [Category.{0} C] {F E : C ⥤ RationalChain} (φ : F ⟶ E)

def rationalBarArrowSimplicial : SimplicialObject (Arrow RationalChain) where
  obj Δ := Arrow.mk (rationalSpectrumBarTransformLevel F E (𝟭 C) φ Δ)
  map f := Arrow.homMk' (rationalSpectrumBarSimplicialMap F f) (rationalSpectrumBarSimplicialMap E f)
    ((rationalSpectrumBarTransform F E (𝟭 C) φ).naturality f)
  map_id Δ := Arrow.hom_ext _ _ ((rationalSpectrumBarSimplicial F).map_id Δ)
    ((rationalSpectrumBarSimplicial E).map_id Δ)
  map_comp f g := Arrow.hom_ext _ _ ((rationalSpectrumBarSimplicial F).map_comp f g)
    ((rationalSpectrumBarSimplicial E).map_comp f g)

def rationalBarCofiberLevelIso (Δ : SimplexCategoryᵒᵖ) :
    rationalSpectrumBarLevel (rationalPointwiseCofiber φ) Δ ≅
      rationalCofiberFunctor.obj ((rationalBarArrowSimplicial φ).obj Δ) :=
  rationalCofiberCoproductIso (fun x : SpectrumBarIndex (C:=C) Δ => F.obj (x.obj 0))
    (fun x : SpectrumBarIndex (C:=C) Δ => E.obj (x.obj 0))
    (fun x : SpectrumBarIndex (C:=C) Δ => φ.app (x.obj 0))

def rationalBarCofiberSimplicialIso :
    rationalSpectrumBarSimplicial (rationalPointwiseCofiber φ) ≅ rationalBarArrowSimplicial φ ⋙ rationalCofiberFunctor :=
  NatIso.ofComponents (rationalBarCofiberLevelIso φ) fun {Δ Γ} f => by
    apply Sigma.hom_ext
    intro x
    change Sigma.ι _ x ≫ rationalSpectrumBarSimplicialMap (rationalPointwiseCofiber φ) f ≫
          (rationalBarCofiberLevelIso φ Γ).hom =
        Sigma.ι _ x ≫ (rationalBarCofiberLevelIso φ Δ).hom ≫
          rationalCofiberFunctor.map ((rationalBarArrowSimplicial φ).map f)
    simp only [rationalSpectrumBarSimplicialMap_ι_assoc]
    let y : SpectrumBarIndex (C:=C) Γ :=
      x.whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    let m : x.obj 0 ⟶ y.obj 0 := x.map (spectrumBarFirstArrow f)
    let A (Λ : SimplexCategoryᵒᵖ) := fun z : SpectrumBarIndex (C:=C) Λ => F.obj (z.obj 0)
    let B (Λ : SimplexCategoryᵒᵖ) := fun z : SpectrumBarIndex (C:=C) Λ => E.obj (z.obj 0)
    let η (Λ : SimplexCategoryᵒᵖ) := fun z : SpectrumBarIndex (C:=C) Λ => φ.app (z.obj 0)
    change rationalCofiberFunctor.map ((rationalPointwiseArrow φ).map m) ≫
          Sigma.ι (fun z => homotopyCofiber (η Γ z)) y ≫ rationalCofiberCoproductHom (A Γ) (B Γ) (η Γ) =
        Sigma.ι (fun z => homotopyCofiber (η Δ z)) x ≫ rationalCofiberCoproductHom (A Δ) (B Δ) (η Δ) ≫
          rationalCofiberFunctor.map ((rationalBarArrowSimplicial φ).map f)
    erw [rationalCofiberCoproductHom_ι (A Γ) (B Γ) (η Γ) y,
      rationalCofiberCoproductHom_ι_assoc (A Δ) (B Δ) (η Δ) x]
    let u := (rationalPointwiseArrow φ).map m
    let a := rationalCoproductChainMapSquare (A Γ) (B Γ) (η Γ) y
    let b := rationalCoproductChainMapSquare (A Δ) (B Δ) (η Δ) x
    let v := (rationalBarArrowSimplicial φ).map f
    have h : u ≫ a = b ≫ v := by
      apply Arrow.hom_ext
      · exact (rationalSpectrumBarSimplicialMap_ι F f x).symm
      · exact (rationalSpectrumBarSimplicialMap_ι E f x).symm
    exact (rationalCofiberFunctor.map_comp u a).symm.trans
      ((rationalCofiberFunctor.congr_map h).trans (rationalCofiberFunctor.map_comp b v))

def rationalBarArrowComplexIso :
    (alternatingFaceMapComplex _).obj (rationalBarArrowSimplicial φ) ≅
      rationalBicomplexArrow (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) fun p q h => by
    have hp : p=q+1 := h.symm
    subst p
    refine (Category.id_comp _).trans ((show _ = _ from ?_).trans (Category.comp_id _).symm)
    symm
    apply Arrow.hom_ext
    · let P := Arrow.leftFunc (C:=RationalChain)
      change P.map (((alternatingFaceMapComplex _).obj (rationalBarArrowSimplicial φ)).d (q+1) q) =
        (rationalSpectrumBarBicomplex F).d (q+1) q
      rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d]
      unfold AlternatingFaceMapComplex.objD
      erw [CategoryTheory.Functor.map_sum]
      apply Finset.sum_congr rfl
      intro i _
      erw [CategoryTheory.Functor.map_zsmul]
      rfl
    · let P := Arrow.rightFunc (C:=RationalChain)
      change P.map (((alternatingFaceMapComplex _).obj (rationalBarArrowSimplicial φ)).d (q+1) q) =
        (rationalSpectrumBarBicomplex E).d (q+1) q
      rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d]
      unfold AlternatingFaceMapComplex.objD
      erw [CategoryTheory.Functor.map_sum]
      apply Finset.sum_congr rfl
      intro i _
      erw [CategoryTheory.Functor.map_zsmul]
      rfl

def rationalBarCofiberBicomplexIso :
    rationalSpectrumBarBicomplex (rationalPointwiseCofiber φ) ≅
      rationalVerticalCofiber (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ) :=
  (alternatingFaceMapComplex _).mapIso (rationalBarCofiberSimplicialIso φ) ≪≫
  ((alternatingFaceMapComplexCompMapHomologicalComplexIso rationalCofiberFunctor).app
    (rationalBarArrowSimplicial φ)).symm ≪≫
  (rationalCofiberFunctor.mapHomologicalComplex _).mapIso (rationalBarArrowComplexIso φ)

private theorem rationalBarCofiberBicomplexIso_inv_f (p : ℕ) :
    (rationalBarCofiberBicomplexIso φ).inv.f p = (rationalBarCofiberLevelIso φ (op ⦋p⦌)).inv := by
  change rationalCofiberFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ (rationalBarCofiberLevelIso φ (op ⦋p⦌)).inv = _
  rw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp]

private theorem rationalBarCofiberBicomplexIso_hom_f (p : ℕ) :
    (rationalBarCofiberBicomplexIso φ).hom.f p = (rationalBarCofiberLevelIso φ (op ⦋p⦌)).hom := by
  change (rationalBarCofiberLevelIso φ (op ⦋p⦌)).hom ≫ 𝟙 _ ≫ rationalCofiberFunctor.map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  simp only [Category.comp_id]

def rationalSpectrumBarCofiberIso :
    homotopyCofiber (rationalSpectrumBarNatMap φ) ≅ rationalSpectrumBarTotal (rationalPointwiseCofiber φ) :=
  rationalTotalCofiberIso (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ) ≪≫
    (HomologicalComplex₂.totalFunctor _ _ _ _).mapIso (rationalBarCofiberBicomplexIso φ).symm

@[reassoc]
private theorem rationalBarCofiberBicomplexIso_inr :
    rationalSpectrumBarBicomplexMap E (rationalPointwiseCofiber φ) (𝟭 C) (rationalPointwiseCofiberInr φ) ≫
      (rationalBarCofiberBicomplexIso φ).hom =
    rationalVerticalCofiberInr (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ) := by
  apply HomologicalComplex.hom_ext
  intro p
  rw [HomologicalComplex.comp_f, rationalBarCofiberBicomplexIso_hom_f]
  change rationalSpectrumBarTransformLevel E (rationalPointwiseCofiber φ) (𝟭 C)
      (rationalPointwiseCofiberInr φ) (op ⦋p⦌) ≫ (rationalBarCofiberLevelIso φ (op ⦋p⦌)).hom =
    homotopyCofiber.inr (rationalSpectrumBarTransformLevel F E (𝟭 C) φ (op ⦋p⦌))
  apply Sigma.hom_ext
  intro x
  rw [rationalSpectrumBarTransformLevel_ι_assoc]
  let A := fun z : SpectrumBarIndex (C:=C) (op ⦋p⦌) => F.obj (z.obj 0)
  let B := fun z : SpectrumBarIndex (C:=C) (op ⦋p⦌) => E.obj (z.obj 0)
  let η := fun z : SpectrumBarIndex (C:=C) (op ⦋p⦌) => φ.app (z.obj 0)
  change homotopyCofiber.inr (φ.app (x.obj 0)) ≫
      Sigma.ι (fun z => homotopyCofiber (η z)) x ≫ rationalCofiberCoproductHom A B η =
    Sigma.ι B x ≫ homotopyCofiber.inr (rationalCoproductChainMap A B η)
  erw [rationalCofiberCoproductHom_ι A B η x]
  exact rationalCofiberFunctor_map_inr (X:=Arrow.mk (η x)) (Y:=Arrow.mk (rationalCoproductChainMap A B η))
    (rationalCoproductChainMapSquare A B η x)

@[reassoc]
theorem rationalSpectrumBarCofiberIso_inr :
    homotopyCofiber.inr (rationalSpectrumBarNatMap φ) ≫ (rationalSpectrumBarCofiberIso φ).hom =
      rationalSpectrumBarNatMap (rationalPointwiseCofiberInr φ) := by
  let T := HomologicalComplex₂.totalFunctor (ModuleCat.{1} ℚ)
    (ComplexShape.down ℕ) (ComplexShape.down ℤ) (ComplexShape.down ℤ)
  let e := T.mapIso (rationalBarCofiberBicomplexIso φ)
  have h := congrArg T.map (rationalBarCofiberBicomplexIso_inr φ)
  rw [T.map_comp] at h
  change homotopyCofiber.inr (rationalSpectrumBarNatMap φ) ≫
      (rationalTotalCofiberIso (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ)).hom ≫ e.inv = _
  erw [rationalTotalCofiberIso_inr_assoc]
  exact (Iso.comp_inv_eq e).mpr h.symm

variable {D : C ⥤ RationalChain} (ψ : E ⟶ D) (h : φ ≫ ψ=0)

def rationalSpectrumBarCofiberComparison :
    homotopyCofiber (rationalSpectrumBarNatMap φ) ⟶ rationalSpectrumBarTotal D :=
  (rationalSpectrumBarCofiberIso φ).hom ≫ rationalSpectrumBarNatMap (rationalPointwiseCofiberDesc φ ψ h)

@[reassoc]
private theorem rationalBarCofiberComparison_vertical_inl (p : ℕ) (q n : ℤ)
    (hn : (ComplexShape.down ℤ).Rel n q) :
    homotopyCofiber.inlX ((rationalSpectrumBarBicomplexMap F E (𝟭 C) φ).f p) q n hn ≫
      ((rationalBarCofiberBicomplexIso φ).inv.f p).f n ≫
        ((rationalSpectrumBarBicomplexMap (rationalPointwiseCofiber φ) D (𝟭 C)
          (rationalPointwiseCofiberDesc φ ψ h)).f p).f n = 0 := by
  apply rationalCoproductComponent_ext
  intro x
  erw [comp_zero,rationalBarCofiberBicomplexIso_inv_f]
  let A := fun z : SpectrumBarIndex (C:=C) (op ⦋p⦌) => F.obj (z.obj 0)
  let B := fun z : SpectrumBarIndex (C:=C) (op ⦋p⦌) => E.obj (z.obj 0)
  let η := fun z : SpectrumBarIndex (C:=C) (op ⦋p⦌) => φ.app (z.obj 0)
  change (Sigma.ι A x).f q ≫ homotopyCofiber.inlX (rationalCoproductChainMap A B η) q n hn ≫
      (rationalCofiberCoproductIso A B η).inv.f n ≫
      (rationalSpectrumBarTransformLevel (rationalPointwiseCofiber φ) D (𝟭 C)
        (rationalPointwiseCofiberDesc φ ψ h) (op ⦋p⦌)).f n = 0
  erw [rationalCofiberCoproductIso_inv_inl_assoc A B η q n hn x]
  have hx := congrArg (fun e => e.f n)
    (rationalSpectrumBarTransformLevel_ι (rationalPointwiseCofiber φ) D (𝟭 C)
      (rationalPointwiseCofiberDesc φ ψ h) (op ⦋p⦌) x)
  rw [HomologicalComplex.comp_f,HomologicalComplex.comp_f] at hx
  erw [hx,← Category.assoc]
  rw [show (rationalPointwiseCofiberDesc φ ψ h).app (x.obj 0) = Banach.extensionChainCofiberMap
    (φ.app (x.obj 0)) (ψ.app (x.obj 0)) _ from rfl]
  rw [Banach.extensionChainCofiberMap_inlX,zero_comp]

private theorem totalMap_comp_precomp_zero {K L M : RationalBicomplex} (f : K ⟶ L) (g : L ⟶ M)
    (p : ℕ) (q n : ℤ) (hn : (p:ℤ)+q=n) {X : ModuleCat.{1} ℚ} (u : X ⟶ (K.X p).X q)
    (hu : u ≫ (f.f p).f q ≫ (g.f p).f q = 0) :
    u ≫ totalι K p q n hn ≫ (rationalTotalMap f).f n ≫ (rationalTotalMap g).f n = 0 := by
  rw [HomologicalComplex₂.ιTotal_map_assoc, HomologicalComplex₂.ιTotal_map]
  exact (Category.assoc u ((f.f p).f q) _).symm.trans
    ((Category.assoc (u ≫ (f.f p).f q) ((g.f p).f q) _).symm.trans
      ((congrArg (fun k => k ≫ totalι M p q n hn)
        ((Category.assoc u ((f.f p).f q) ((g.f p).f q)).trans hu)).trans zero_comp))

private theorem rationalSpectrumBarCofiberComparison_inl (n : ℤ) :
    homotopyCofiber.inlX (rationalSpectrumBarNatMap φ) (n-1) n (Banach.previousChainDegree n) ≫
      (rationalSpectrumBarCofiberComparison φ ψ h).f n = 0 := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hq
  erw [comp_zero]
  change totalι (rationalSpectrumBarBicomplex F) p q (n-1) hq ≫
      homotopyCofiber.inlX (rationalSpectrumBarNatMap φ) (n-1) n (Banach.previousChainDegree n) ≫
      totalCofiberDegreeHom (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ) n ≫
      (HomologicalComplex₂.total.map (rationalBarCofiberBicomplexIso φ).inv (ComplexShape.down ℤ)).f n ≫
      (rationalSpectrumBarNatMap (rationalPointwiseCofiberDesc φ ψ h)).f n = 0
  erw [totalCofiberDegreeHom_inl_assoc (rationalSpectrumBarBicomplexMap F E (𝟭 C) φ) p q n hq]
  simp only [totalCofiberInlColumn, Linear.units_smul_comp, Category.assoc]
  let t := rationalSpectrumBarBicomplexMap F E (𝟭 C) φ
  let u := homotopyCofiber.inlX (t.f p) q (q+1) (nextRationalDegree q)
  let k := (rationalBarCofiberBicomplexIso φ).inv
  let l := rationalSpectrumBarBicomplexMap (rationalPointwiseCofiber φ) D (𝟭 C)
    (rationalPointwiseCofiberDesc φ ψ h)
  have hn : (p:ℤ)+(q+1)=n := by change (p:ℤ)+q=n-1 at hq; omega
  have hz := totalMap_comp_precomp_zero k l p (q+1) n hn u
    (rationalBarCofiberComparison_vertical_inl φ ψ h p q (q+1) (nextRationalDegree q))
  have hz' : cofiberSign p •
      (0 : ((rationalSpectrumBarBicomplex F).X p).X q ⟶
        ((rationalSpectrumBarBicomplex D).total (ComplexShape.down ℤ)).X n) = 0 :=
    smul_zero (cofiberSign p)
  exact (congrArg (fun x => cofiberSign p • x) hz).trans hz'

@[reassoc]
theorem rationalSpectrumBarCofiberComparison_inr :
    homotopyCofiber.inr (rationalSpectrumBarNatMap φ) ≫ rationalSpectrumBarCofiberComparison φ ψ h =
      rationalSpectrumBarNatMap ψ := by
  rw [rationalSpectrumBarCofiberComparison,rationalSpectrumBarCofiberIso_inr_assoc,
    rationalSpectrumBarNatMap_comp,rationalPointwiseCofiberDesc_inr]

include h in
theorem rationalSpectrumBarNatMap_comp_zero : rationalSpectrumBarNatMap φ ≫ rationalSpectrumBarNatMap ψ=0 := by
  rw [rationalSpectrumBarNatMap_comp,h,rationalSpectrumBarNatMap_zero]

theorem rationalSpectrumBarCofiberComparison_eq_extension :
    rationalSpectrumBarCofiberComparison φ ψ h = Banach.extensionChainCofiberMap
      (rationalSpectrumBarNatMap φ) (rationalSpectrumBarNatMap ψ) (rationalSpectrumBarNatMap_comp_zero φ ψ h) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply homotopyCofiber.ext_from_X (rationalSpectrumBarNatMap φ) (n-1) n (Banach.previousChainDegree n)
  · rw [rationalSpectrumBarCofiberComparison_inl,Banach.extensionChainCofiberMap_inlX]
  · change (homotopyCofiber.inr (rationalSpectrumBarNatMap φ) ≫
        rationalSpectrumBarCofiberComparison φ ψ h).f n =
      (homotopyCofiber.inr (rationalSpectrumBarNatMap φ) ≫ Banach.extensionChainCofiberMap
        (rationalSpectrumBarNatMap φ) (rationalSpectrumBarNatMap ψ) _).f n
    rw [rationalSpectrumBarCofiberComparison_inr,Banach.extensionChainCofiberMap_inr]

theorem rationalSpectrumBarCofiberComparison_quasiIso
    (hq : ∀ c, QuasiIso ((rationalPointwiseCofiberDesc φ ψ h).app c)) :
    QuasiIso (rationalSpectrumBarCofiberComparison φ ψ h) := by
  unfold rationalSpectrumBarCofiberComparison
  exact quasiIso_comp _ _ (hφ:=quasiIso_of_isIso (rationalSpectrumBarCofiberIso φ).hom)
    (hφ':=rationalSpectrumBarNatMap_quasiIso _ hq)

include h in
theorem rationalSpectrumBar_splitExact
    (s : D ⟶ E) (hs : s ≫ ψ=𝟙 D)
    (hi : ∀ c j, Function.Injective (homologyMap (φ.app c) j))
    (he : ∀ c j, Function.Exact (homologyMap (φ.app c) j) (homologyMap (ψ.app c) j)) (j : ℤ) :
    Function.Injective (homologyMap (rationalSpectrumBarNatMap φ) j) ∧
      Function.Exact (homologyMap (rationalSpectrumBarNatMap φ) j) (homologyMap (rationalSpectrumBarNatMap ψ) j) := by
  have hq (c : C) : QuasiIso ((rationalPointwiseCofiberDesc φ ψ h).app c) := by
    apply Banach.extensionChainCofiberMap_quasiIso_of_homology_shortExact
    · exact hi c
    · exact he c
    · intro n y
      refine ⟨homologyMap (s.app c) n y,?_⟩
      change (homologyMap (s.app c) n ≫ homologyMap (ψ.app c) n) y=y
      rw [← homologyMap_comp,show s.app c ≫ ψ.app c=𝟙 _ from congrArg (fun f => f.app c) hs,
        homologyMap_id]
      rfl
  let i := rationalSpectrumBarNatMap φ
  let q := rationalSpectrumBarNatMap ψ
  let e := rationalSpectrumBarCofiberComparison φ ψ h
  have hQ := rationalSpectrumBarCofiberComparison_quasiIso φ ψ h hq
  have heIso (n : ℤ) : IsIso (homologyMap e n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hQ.quasiIsoAt n)
  have hInj (n : ℤ) : Function.Injective (homologyMap e n) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp (heIso n)).injective
  have hqInr (n : ℤ) :
      homologyMap (homotopyCofiber.inr i) n ≫ homologyMap e n = homologyMap q n := by
    rw [← homologyMap_comp, rationalSpectrumBarCofiberComparison_inr]
  have hs' : rationalSpectrumBarNatMap s ≫ q=𝟙 _ := by
    rw [rationalSpectrumBarNatMap_comp,hs,rationalSpectrumBarNatMap_id]
  constructor
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, n-1=j := ⟨j+1, by omega⟩
    let b := homologyMap (homotopyCofiber.inr i) n
    have hb : Function.Surjective b := by
      intro x
      refine ⟨homologyMap (rationalSpectrumBarNatMap s) n (homologyMap e n x),?_⟩
      apply hInj n
      change (homologyMap (rationalSpectrumBarNatMap s) n ≫ b ≫ homologyMap e n)
        (homologyMap e n x) = _
      rw [hqInr, ← homologyMap_comp, hs', homologyMap_id]
      rfl
    have hi' : Function.Injective (homologyMap i (n-1)) := by
      apply (injective_iff_map_eq_zero (homologyMap i (n-1)).hom).mpr
      intro x hx
      obtain ⟨y,hy⟩ := (Banach.cofiberHomology_exact_at_shifted_source i n x).mp hx
      obtain ⟨z,rfl⟩ := hb y
      exact hy.symm.trans ((Banach.cofiberHomology_exact_at_cofiber_boundary i n (b z)).mpr ⟨z,rfl⟩)
    exact hn ▸ hi'
  · intro x
    have hx : homologyMap e j (homologyMap (homotopyCofiber.inr i) j x) = homologyMap q j x :=
      ConcreteCategory.congr_hom (hqInr j) x
    have ht : homologyMap q j x = 0 ↔ homologyMap (homotopyCofiber.inr i) j x = 0 := by
      rw [← hx]
      exact ⟨fun hh => hInj j (hh.trans (Banach.mapHomologyAdd e j).map_zero.symm),
        fun hh => (congrArg (Banach.mapHomologyAdd e j) hh).trans (Banach.mapHomologyAdd e j).map_zero⟩
    exact ht.trans (Banach.cofiberHomology_exact_at_middle i j x)

end Bar

end Novikov
