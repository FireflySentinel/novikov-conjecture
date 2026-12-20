module

public import Novikov.SurgeryDualSplit
public import Novikov.SurgeryQuotient

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex.homotopyCofiber

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject (Karoubi C)]
    [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

def projectiveSurgeryRelativeToQuotient (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    projectiveDualChain d 1 (projectiveSurgeryPairChain d X ht hb (p.chainMap d)) ⟶
      HomologicalComplex.homotopyCofiber (chainTopProjection X t hb) :=
  relativeStructureChainMap d (projectiveSurgeryRelativeStructure d X ht hb p hs) ≫
    projectiveSurgeryBoundaryCofiberProjection d X ht hb p

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryBoundaryPairing_right {X : ProjectiveChain (C := C)} {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (q : GradingIndex 0) :
    projectiveAdjoint d ((projectiveSurgeryBoundaryMap d X ht hb p).f q.val.1) ≫
      projectiveSurgeryBoundaryPairing d X ht hb p q ≫ (binaryChainFst X _).f q.val.2 =
        projectiveAdjoint d (inrX (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d)
          q.val.1) ≫ p.leading q := by
  let Y := projectiveSurgeryChain d X ht hb (p.chainMap d)
  let f := projectiveSurgeryBoundaryMap d X ht hb p
  let l := binaryChainInl X Y
  let r := binaryChainInr X Y
  let π := binaryChainFst X Y
  let a := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d
  have h₁ := congrArg (fun m => HomologicalComplex.Hom.f m q.val.1)
    (binaryChainInl_desc (inr a) (projectiveSurgeryPairMap d X ht hb (p.chainMap d)))
  have h₂ : l.f q.val.2 ≫ π.f q.val.2 = 𝟙 _ := biprod.inl_fst
  have h₃ : r.f q.val.2 ≫ π.f q.val.2 = 0 := biprod.inr_fst
  change projectiveAdjoint d (f.f q.val.1) ≫
    ((projectiveAdjoint d (l.f q.val.1) ≫ p.leading q ≫ l.f q.val.2) -
      (projectiveAdjoint d (r.f q.val.1) ≫ projectiveSurgeryPairing d X ht hb p q ≫ r.f q.val.2)) ≫ π.f q.val.2 =
    projectiveAdjoint d (inrX a q.val.1) ≫ p.leading q
  simp only [comp_sub,sub_comp,Category.assoc]
  rw [h₂,h₃]
  simp only [comp_zero,Category.comp_id,sub_zero]
  rw [← Category.assoc (projectiveAdjoint d (f.f q.val.1)),← projectiveAdjoint_comp]
  exact congrArg (fun m => projectiveAdjoint d m ≫ p.leading q) h₁

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryRelativeToQuotient_right (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    projectiveSurgeryRelativeToQuotient d X ht hb p hs ≫ coneShiftProjection (chainTopProjection X t hb) =
      projectiveDualChainMap d 1
        (inr (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d)) ≫
          (dualOneShiftIso d X).hom ≫ degreeShiftUpMap (p.chainMap d) := by
  let a := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d
  let f := projectiveSurgeryBoundaryMap d X ht hb p
  let g := chainTopProjection X t hb
  let s := projectiveSurgeryRelativeStructure d X ht hb p hs
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  change (s.relativeComponent d i ≫ (projectiveSurgeryBoundaryCofiberProjection d X ht hb p).f i) ≫ fstX g i j hij =
    projectiveAdjoint d (inrX a (1-i)) ≫ (dualOneShiftComponent d X i).hom ≫ (p.chainMap d).f j
  unfold projectiveSurgeryBoundaryCofiberProjection
  rw [chainConeMap_diagonal (binaryChainFst X _) (projectiveSurgeryPairProjection d X ht hb (p.chainMap d))
    (projectiveSurgeryBoundary_quotient d X ht hb p) i j hij]
  change (s.relativeComponent d i ≫ coneDiagonalComponent f g i j hij ((binaryChainFst X _).f j)
    ((projectiveSurgeryPairProjection d X ht hb (p.chainMap d)).f i)) ≫ fstX g i j hij = _
  simp only [Category.assoc,coneDiagonalComponent,add_comp,inrX_fstX,inlX_fstX,Category.comp_id,comp_zero,add_zero]
  rw [← Category.assoc (s.relativeComponent d i),relativeComponent_fst_rel d s i j hij, zsmul_comp]
  have hq : 1-i+j=0 := by dsimp [j]; omega
  change orientationSign (1-i+1) •
    ((projectiveAdjoint d (f.f (1-i)) ≫ projectiveSurgeryBoundaryPairing d X ht hb p ⟨(1-i,j),hq⟩) ≫
      (binaryChainFst X _).f j) = _
  rw [Category.assoc,projectiveSurgeryBoundaryPairing_right d ht hb p ⟨(1-i,j),hq⟩]
  change orientationSign (1-i+1) •
      (projectiveAdjoint d (inrX a (1-i)) ≫ p.leading ⟨(1-i,j),hq⟩) =
    projectiveAdjoint d (inrX a (1-i)) ≫
      ((orientationSign (1-i+1) • 𝟙 _) ≫ eqToHom (congrArg (fun k => projectiveDualObj d (X.X k))
        (show 1-i=0-j by dsimp [j]; omega))) ≫ p.leading ⟨(0-j,j),by dsimp; omega⟩
  simp only [Category.assoc,zsmul_comp,comp_zsmul]
  have hh : ∀ (k k' : ℤ) (hk : k+j=0) (hk' : k'+j=0) (hk₀ : k=k'),
      p.leading ⟨(k,j),hk⟩ =
        eqToHom (congrArg (fun n => projectiveDualObj d (X.X n)) hk₀) ≫ p.leading ⟨(k',j),hk'⟩ := by
    intro k k' hk hk' hk₀
    subst k'
    simp
  rw [← hh (1-i) (0-j) hq _ (by dsimp [j]; omega)]
  exact congrArg (fun m => orientationSign (1-i+1) • (projectiveAdjoint d (inrX a (1-i)) ≫ m))
    (Category.id_comp (p.leading ⟨(1-i,j),hq⟩)).symm

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryRelativeLeftMap (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    projectiveDualChain d 1 (degreeShiftUp (projectiveDualChain d 0 (chainConcentrated (X.X t) t))) ⟶
      chainConcentrated (X.X t) t where
  f i :=
    let a := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d
    ((projectiveDualChainMap d 1 (coneShiftProjection a)).f i ≫
      (projectiveSurgeryRelativeToQuotient d X ht hb p hs).f i) ≫ sndX (chainTopProjection X t hb) i
  comm' i j _ := by
    have hz : ∀ i j, (degreeShiftUp (projectiveDualChain d 0 (chainConcentrated (X.X t) t))).d i j = 0 := by
      intro i j
      change -(projectiveDualChain d 0 (chainConcentrated (X.X t) t)).d (i-1) (j-1) = 0
      rw [dualAllDifferentialsZero d (fun _ _ => rfl),neg_zero]
    rw [dualAllDifferentialsZero d hz]
    exact comp_zero.trans zero_comp.symm

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryRelativeToQuotient_left (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    projectiveDualChainMap d 1 (coneShiftProjection
      (projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d)) ≫
      projectiveSurgeryRelativeToQuotient d X ht hb p hs =
      projectiveSurgeryRelativeLeftMap d X ht hb p hs ≫ inr (chainTopProjection X t hb) := by
  let g := chainTopProjection X t hb
  let a := projectiveDualChainMap d 0 g ≫ p.chainMap d
  let E := HomologicalComplex.homotopyCofiber a
  let c := projectiveDualChainMap d 1 (coneShiftProjection a)
  let q := projectiveSurgeryRelativeToQuotient d X ht hb p hs
  let e := projectiveSurgeryRelativeLeftMap d X ht hb p hs
  let σ := coneShiftProjection g
  have hright : c ≫ q ≫ σ = 0 := by
    have he : inr a ≫ coneShiftProjection a = 0 := by
      exact HomologicalComplex.Hom.ext (funext (fun i => inrX_fstX a i (i-1) _))
    have hd := projectiveDualChainMap_comp d 1 (inr a) (coneShiftProjection a)
    rw [he] at hd
    have hz : projectiveDualChainMap d 1 (0 : X ⟶ degreeShiftUp (projectiveDualChain d 0
        (chainConcentrated (X.X t) t))) = 0 := by
      apply HomologicalComplex.Hom.ext
      funext i
      exact projectiveAdjoint_zero d _ _
    change c ≫ (q ≫ σ)=0
    rw [show q ≫ σ = projectiveDualChainMap d 1 (inr a) ≫
          (dualOneShiftIso d X).hom ≫ degreeShiftUpMap (p.chainMap d) from
        projectiveSurgeryRelativeToQuotient_right d X ht hb p hs,
      ← Category.assoc c,← hd,hz,zero_comp]
  apply HomologicalComplex.Hom.ext
  funext i
  let j := i-1
  have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
  change c.f i ≫ q.f i = e.f i ≫ inrX g i
  apply ext_to_X g i j hij
  · have hh := congrArg (fun m => HomologicalComplex.Hom.f m i) hright
    change c.f i ≫ q.f i ≫ fstX g i j hij = 0 at hh
    rw [Category.assoc,Category.assoc,inrX_fstX,comp_zero,hh]
  · change e.f i = (e.f i ≫ inrX g i) ≫ sndX g i
    calc
      _ = e.f i ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = e.f i ≫ (inrX g i ≫ sndX g i) := congrArg (fun m => e.f i ≫ m) (inrX_sndX g i).symm
      _ = _ := (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryRelativeLeftMap_component (X : ProjectiveChain (C := C)) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) (i : ℤ) :
    let a := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d
    (projectiveSurgeryRelativeLeftMap d X ht hb p hs).f i =
      projectiveAdjoint d (fstX a (1-i) ((1-i)-1) (by change (1-i)-1+1=1-i; omega)) ≫
        projectiveSurgeryCorrection d X ht hb p ⟨(1-i,i),by dsimp; omega⟩ ≫
          (projectiveSurgeryPairProjection d X ht hb (p.chainMap d)).f i := by
  let a := projectiveDualChainMap d 0 (chainTopProjection X t hb) ≫ p.chainMap d
  let f := projectiveSurgeryBoundaryMap d X ht hb p
  let g := chainTopProjection X t hb
  let s := projectiveSurgeryRelativeStructure d X ht hb p hs
  let c := projectiveDualChainMap d 1 (coneShiftProjection a)
  let pE := projectiveSurgeryPairProjection d X ht hb (p.chainMap d)
  let j' := i-1
  have hij' : (ComplexShape.down ℤ).Rel i j' := by change i-1+1=i; omega
  change (c.f i ≫ (s.relativeComponent d i ≫ (projectiveSurgeryBoundaryCofiberProjection d X ht hb p).f i)) ≫
    sndX g i = c.f i ≫ s.leading ⟨(1-i,i),by dsimp; omega⟩ ≫ pE.f i
  unfold projectiveSurgeryBoundaryCofiberProjection
  rw [chainConeMap_diagonal (binaryChainFst X _) pE
    (projectiveSurgeryBoundary_quotient d X ht hb p) i j' hij']
  change (c.f i ≫ (s.relativeComponent d i ≫
    coneDiagonalComponent f g i j' hij' ((binaryChainFst X _).f j') (pE.f i))) ≫ sndX g i = _
  simp only [Category.assoc,coneDiagonalComponent,add_comp,inrX_sndX,inlX_sndX,comp_zero,zero_add,Category.comp_id]
  rw [← Category.assoc (s.relativeComponent d i),relativeComponent_snd d s i]

omit [HasZeroObject (Karoubi C)] [HasFiniteBiproducts C] in
theorem pairingTranspose_projectiveAdjoint {P Q : Karoubi C} (g : P ⟶ Q) :
    pairingTranspose d (projectiveAdjoint d g) = eqToHom (projectiveDualObj_dual d P) ≫ g := by
  apply Karoubi.hom_ext
  rw [Karoubi.comp_f,Karoubi.eqToHom_f]
  change d.adj _ _ (d.adj _ _ g.f) = (d.adj _ _ (d.adj _ _ P.p) ≫ 𝟙 _) ≫ g.f
  rw [d.adj_adj,d.adj_adj,Category.comp_id]
  exact (Karoubi.p_comp g).symm

set_option backward.isDefEq.respectTransparency false in
omit [HasZeroObject (Karoubi C)] in
theorem surgeryConeSeed_transpose_projection {X Z : ProjectiveChain (C := C)} (f : X ⟶ Z)
    (p : SymmetricStructure d X 0) (j : ℤ) (g : Z.X (0-j) ⟶ X.X (0-j))
    (hg : g ≫ f.f (0-j) = 𝟙 (Z.X (0-j)))
    (π : HomologicalComplex.homotopyCofiber (projectiveDualChainMap d 0 f ≫ p.chainMap d) ⟶ Z)
    (hπ : inrX (projectiveDualChainMap d 0 f ≫ p.chainMap d) (0-j) ≫ π.f (0-j) = f.f (0-j)) :
    let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
    projectiveAdjoint d (fstX a (j+1) j rfl) ≫
      pairingTranspose d (surgeryConeSeed d f p j g) ≫ π.f (0-j) =
      orientationSign (0-j) • eqToHom (projectiveDualObj_dual d (Z.X (0-j))) := by
  let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
  let l := inlX a j (j+1) rfl
  let r := fstX a (j+1) j rfl
  let u := g ≫ inrX a (0-j)
  have hl : l≫r=𝟙 _ := inlX_fstX a j (j+1) _
  change projectiveAdjoint d r ≫
    pairingTranspose d (orientationSign (0-j) •
      (projectiveAdjoint d (inrX a (0-j)) ≫ projectiveAdjoint d g ≫ l)) ≫ π.f (0-j) = _
  rw [← Category.assoc (projectiveAdjoint d (inrX a (0-j))),← projectiveAdjoint_comp,
    pairingTranspose_zsmul,pairingTranspose_comp,pairingTranspose_projectiveAdjoint]
  change projectiveAdjoint d r ≫
    (orientationSign (0-j) • (projectiveAdjoint d l ≫ eqToHom (projectiveDualObj_dual d _) ≫ u)) ≫ _ = _
  rw [zsmul_comp,comp_zsmul]
  have hr : projectiveAdjoint d r ≫ projectiveAdjoint d l = 𝟙 _ :=
    (projectiveAdjoint_comp d l r).symm.trans ((congrArg (projectiveAdjoint d) hl).trans (projectiveAdjoint_id d _))
  let eq := eqToHom (projectiveDualObj_dual d (Z.X (0-j)))
  change orientationSign (0-j) •
    (projectiveAdjoint d r ≫ (projectiveAdjoint d l ≫ eq ≫ u) ≫ π.f (0-j)) =
      orientationSign (0-j) • eq
  have hu : u≫π.f (0-j)=𝟙 _ := by
    change (g≫inrX a (0-j))≫π.f (0-j)=_
    rw [Category.assoc,hπ,hg]
  have hh : (projectiveAdjoint d r ≫ (projectiveAdjoint d l ≫ eq ≫ u) ≫ π.f (0-j)) = eq := by
    calc
      _ = (projectiveAdjoint d r ≫ projectiveAdjoint d l) ≫ eq ≫ (u≫π.f (0-j)) := by
        simp only [Category.assoc]
      _ = _ := by rw [hr,hu,Category.comp_id,Category.id_comp]
  exact congrArg (orientationSign (0-j) • ·) hh

omit [HasZeroObject (Karoubi C)] in
theorem adjointConeFst_transport {X Y : ProjectiveChain (C := C)} (f : X ⟶ Y)
    {i i' j j' : ℤ} (h : (ComplexShape.down ℤ).Rel i j) (h' : (ComplexShape.down ℤ).Rel i' j')
    (hi : i=i') (hj : j=j') :
    projectiveAdjoint d (fstX f i j h) ≫
      eqToHom (congrArg (fun k => projectiveDualObj d ((HomologicalComplex.homotopyCofiber f).X k)) hi) =
      eqToHom (congrArg (fun k => projectiveDualObj d (X.X k)) hj) ≫
        projectiveAdjoint d (fstX f i' j' h') := by
  cases hi
  cases hj
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem projectiveSurgeryRelativeLeftMap_top (X : ProjectiveChain (C := C)) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) (i : ℤ) (hi : i=0-(-t)) :
    IsIso ((projectiveSurgeryRelativeLeftMap d X ht hb p hs).f i) := by
  subst i
  let Z := chainConcentrated (X.X t) t
  let f := chainTopProjection X t hb
  let a := projectiveDualChainMap d 0 f ≫ p.chainMap d
  let k := 0-(-t)
  let j := -t
  let g := chainTopSection X (show k=t by dsimp [k]; omega)
  let π := projectiveSurgeryPairProjection d X ht hb (p.chainMap d)
  have hg : g ≫ f.f k = 𝟙 _ := chainTopSection_projection X hb _
  have h : (ComplexShape.down ℤ).Rel (1-k) ((1-k)-1) := by change (1-k)-1+1=1-k; omega
  rw [projectiveSurgeryRelativeLeftMap_component d X ht hb p hs k]
  unfold projectiveSurgeryCorrection
  let hu : k+(j+1)=1 := by dsimp [k,j]; omega
  let hv : (1-k)+k=1 := by omega
  let he : (1-k)=j+1 := by dsimp [k,j]; omega
  let hj : (1-k)-1=j := by dsimp [k,j]; omega
  have hne : j+1≠k := by dsimp [j,k]; omega
  let u := surgeryConeSeed d f p j g
  change IsIso (projectiveAdjoint d (fstX a (1-k) ((1-k)-1) h) ≫
    symmetrizePairing d (sparsePairing d _ hu u) ⟨(1-k,k),hv⟩ ≫ π.f k)
  rw [symmetrizeSparsePairing_at_swap_transport d _ hu hv hne he]
  let u' := orientationSign ((j+1)*k) • pairingTranspose d u
  let l := projectiveAdjoint d (fstX a (1-k) ((1-k)-1) h)
  let r := projectiveAdjoint d (fstX a (j+1) j rfl)
  let q := eqToHom (congrArg (fun i => projectiveDualObj d ((HomologicalComplex.homotopyCofiber a).X i)) he)
  let e : projectiveDualObj d ((projectiveDualChain d 0 Z).X ((1-k)-1)) ⟶
      projectiveDualObj d ((projectiveDualChain d 0 Z).X j) :=
    eqToHom (congrArg (fun i => projectiveDualObj d ((projectiveDualChain d 0 Z).X i)) hj)
  have ha : l≫q=e≫r := adjointConeFst_transport d a h rfl he hj
  change IsIso (l≫(q≫u')≫π.f k)
  have hh : l≫(q≫u')≫π.f k = e≫(r≫u'≫π.f k) := by
    calc
      _ = (l≫q)≫(u'≫π.f k) := by simp only [Category.assoc]
      _ = (e≫r)≫(u'≫π.f k) := congrArg (fun m => m≫(u'≫π.f k)) ha
      _ = _ := Category.assoc _ _ _
  rw [hh]
  have ht' : orientationSign ((j+1)*k) = 1 := by
    apply (show ∀ i : ℤ, Even i → orientationSign i = 1 from fun i hi => ite_eq_left hi)
    have hh : j+1=1-k := he.symm
    rw [hh]
    obtain ⟨m,hm⟩ := Int.even_mul_succ_self (-k)
    refine ⟨-m,?_⟩
    nlinarith
  dsimp only [u']
  rw [ht',one_smul]
  have hπ : inrX a k ≫ π.f k = f.f k := projectiveSurgeryPairProjection_inr d X ht hb (p.chainMap d) k
  have hh := surgeryConeSeed_transpose_projection d f p j g hg π hπ
  let E := eqToIso (congrArg (fun n => projectiveDualObj d ((projectiveDualChain d 0 Z).X n)) hj)
  let E' := eqToIso (projectiveDualObj_dual d (Z.X k))
  have hu : r ≫ pairingTranspose d u ≫ π.f k = orientationSign (0-j) • E'.hom := hh
  rw [hu]
  have hsg : orientationSign (0-j) • E'.hom =
      (signedIdentityIso _ (0-j)).hom ≫ E'.hom := by
    change _ = (orientationSign (0-j) • 𝟙 _) ≫ E'.hom
    rw [zsmul_comp,Category.id_comp]
  rw [hsg]
  change IsIso (E.hom ≫ (signedIdentityIso _ (0-j)).hom ≫ E'.hom)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryRelativeLeftIso (X : ProjectiveChain (C := C)) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricStructure d X 0)
    (hs : gradedTranspose d X 0 p.leading=p.leading) :
    projectiveDualChain d 1 (degreeShiftUp (projectiveDualChain d 0 (chainConcentrated (X.X t) t))) ≅
      chainConcentrated (X.X t) t := by
  let e := projectiveSurgeryRelativeLeftMap d X ht hb p hs
  letI hi (i : ℤ) : IsIso (e.f i) := by
    by_cases h : i = 0-(-t)
    · exact projectiveSurgeryRelativeLeftMap_top d X ht hb p hs i h
    · have h' : i ≠ t := by omega
      have ht₁ : 0-((1-i)-1) ≠ t := by omega
      have hx : IsZero ((projectiveDualChain d 1
          (degreeShiftUp (projectiveDualChain d 0 (chainConcentrated (X.X t) t)))).X i) :=
        projectiveDualObj_isZero d (projectiveDualObj_isZero d (chainConcentrated_isZero (X.X t) ht₁))
      exact hx.isIso (chainConcentrated_isZero (X.X t) h') _
  letI := HomologicalComplex.Hom.isIso_of_components e
  exact asIso e

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryRelativeToQuotientEquiv (X : ProjectiveChain (C := C)) {t : ℤ} (ht : 0 < t)
    (hb : ∀ i, t < i → IsZero (X.X i)) (p : SymmetricPoincareComplex d 0)
    (hX : p.chain = X) (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading) :
    HomotopyEquiv
      (projectiveDualChain d 1 (projectiveSurgeryPairChain d p.chain ht
        (by rw [hX]; exact hb) (p.structureData.chainMap d)))
      (HomologicalComplex.homotopyCofiber (chainTopProjection p.chain t (by rw [hX]; exact hb))) := by
  subst X
  let e : HomotopyEquiv (projectiveDualChain d 0 p.chain) p.chain := ⟨p.structureData.chainMap d,
    p.homotopyInverse,p.formInv,p.invForm⟩
  let e₃ := (HomotopyEquiv.ofIso (dualOneShiftIso d p.chain)).trans (degreeShiftUpHomotopyEquiv e)
  let a := projectiveDualChainMap d 0 (chainTopProjection p.chain t hb) ≫ p.structureData.chainMap d
  let s := dualDegreewiseSplit d (coneShiftSplitting a) 1
  let s' := coneShiftSplitting (chainTopProjection p.chain t hb)
  exact splitMiddleHomotopyEquiv s s'
    (HomotopyEquiv.ofIso (projectiveSurgeryRelativeLeftIso d p.chain ht hb p.structureData hs))
    (projectiveSurgeryRelativeToQuotient d p.chain ht hb p.structureData hs) e₃
    (projectiveSurgeryRelativeToQuotient_left d p.chain ht hb p.structureData hs).symm
    (projectiveSurgeryRelativeToQuotient_right d p.chain ht hb p.structureData hs)

set_option backward.isDefEq.respectTransparency false in
def projectiveSurgeryRelativeEquiv (p : SymmetricPoincareComplex d 0) {t : ℤ}
    (ht : 0 < t) (hb : ∀ i, t < i → IsZero (p.chain.X i))
    (hs : gradedTranspose d p.chain 0 p.structureData.leading=p.structureData.leading) :
    HomotopyEquiv (projectiveDualChain d 1 (projectiveSurgeryPairChain d p.chain ht hb (p.structureData.chainMap d)))
      (HomologicalComplex.homotopyCofiber (projectiveSurgeryBoundaryMap d p.chain ht hb p.structureData)) := by
  let F := relativeStructureChainMap d (projectiveSurgeryRelativeStructure d p.chain ht hb p.structureData hs)
  let G := projectiveSurgeryBoundaryCofiberProjectionEquiv d p.chain ht hb p.structureData
  let M := projectiveSurgeryRelativeToQuotientEquiv d p.chain ht hb p rfl hs
  let e := M.trans G.symm
  have hh : Homotopy e.hom F := by
    change Homotopy ((F≫G.hom)≫G.inv) F
    exact (Homotopy.ofEq (Category.assoc _ _ _)).trans (G.homotopyHomInvId.compLeftId F)
  exact {
    hom := F
    inv := e.inv
    homotopyHomInvId := (hh.symm.compRight e.inv).trans e.homotopyHomInvId
    homotopyInvHomId := (hh.symm.compLeft e.inv).trans e.homotopyInvHomId }

end Novikov.AdditiveAdjoint
