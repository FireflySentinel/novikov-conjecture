module

public import Novikov.ProductSignatureClass
public import Novikov.ComplexRingLPeriodicity
public import Novikov.ProjectiveLPeriodicityNaturality
public import Novikov.ComplexSymmetricSignature
public import Novikov.SymmetricSignatureChoice
public import Novikov.RelativeAssemblyCharacter

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Novikov.AdditiveAdjoint
open scoped Simplicial Classical

namespace Novikov

section Shifts

variable {C : Type*} [Category C] [Preadditive C] (d : AdditiveAdjoint C)

theorem evenShiftChain_add (X : ProjectiveChain (C:=C)) (a b c : ℤ) (h : c=a+b) :
    evenShiftChain (evenShiftChain X a) b=evenShiftChain X c := by
  have ha (i : ℤ) : i-b-a=i-c := by omega
  have hX : (evenShiftChain (evenShiftChain X a) b).X=(evenShiftChain X c).X :=
    funext fun i => congrArg X.X (ha i)
  apply HomologicalComplex.ext hX
  intro i j _
  exact eqToHom_index_d (ha i) (ha j)

theorem evenShiftPoincare_add {n m r : ℤ} (p : SymmetricPoincareComplex d n) (a b c : ℤ)
    (ha : Even a) (hb : Even b) (hc : Even c) (h : c=a+b) (hm : m=n+2*a) (hr : r=m+2*b) (hr' : r=n+2*c) :
    (evenShiftPoincareTo d (evenShiftPoincareTo d p a ha hm) b hb hr).equivalent d
      (evenShiftPoincareTo d p c hc hr') := by
  let he := evenShiftChain_add p.chain a b c h
  refine ⟨HomotopyEquiv.ofIso (eqToIso he),?_⟩
  change structureHomotopic d (pushSymmetricStructure d (eqToHom he)
    (evenShiftStructureTo d (evenShiftStructureTo d p.structureData a ha hm) b hb hr))
    (evenShiftStructureTo d p.structureData c hc hr')
  have e : pushSymmetricStructure d (eqToHom he)
      (evenShiftStructureTo d (evenShiftStructureTo d p.structureData a ha hm) b hb hr) =
      evenShiftStructureTo d p.structureData c hc hr' := by
    apply symmetricStructure_ext'
    · funext t
      change projectiveAdjoint d ((eqToHom he).f t.val.1) ≫
        p.structureData.leading ⟨(t.val.1-b-a,t.val.2-b-a),by have ht:=t.property; dsimp at ht ⊢; omega⟩ ≫
        (eqToHom he).f t.val.2 = p.structureData.leading ⟨(t.val.1-c,t.val.2-c),by
          have ht:=t.property; dsimp at ht ⊢; omega⟩
      rw [HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
      exact pairing_transport_indices d p.structureData.leading (by omega) (by omega)
        (by have ht:=t.property; omega)
    · funext s t
      change projectiveAdjoint d ((eqToHom he).f t.val.1) ≫
        p.structureData.higher s ⟨(t.val.1-b-a,t.val.2-b-a),by have ht:=t.property; dsimp at ht ⊢; omega⟩ ≫
        (eqToHom he).f t.val.2 = p.structureData.higher s ⟨(t.val.1-c,t.val.2-c),by
          have ht:=t.property; dsimp at ht ⊢; omega⟩
      rw [HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
      exact pairing_transport_indices d (p.structureData.higher s) (by omega) (by omega)
        (by have ht:=t.property; omega)
  rw [e]
  exact structureHomotopic_refl d _

theorem evenShiftLMapTo_add [HasFiniteBiproducts C] (n m r a b c : ℤ) (ha : Even a) (hb : Even b) (hc : Even c)
    (h : c=a+b) (hm : m=n+2*a) (hr : r=m+2*b) (hr' : r=n+2*c) (x : ProjectiveSymmetricL d n) :
    evenShiftLMapTo d m r b hb hr (evenShiftLMapTo d n m a ha hm x) = evenShiftLMapTo d n r c hc hr' x := by
  have e : (evenShiftLMapTo d m r b hb hr).comp (evenShiftLMapTo d n m a ha hm) =
      evenShiftLMapTo d n r c hc hr' := by
    apply symmetricLClass_hom_ext d
    intro p
    rw [AddMonoidHom.comp_apply,evenShiftLMapTo_class,evenShiftLMapTo_class,evenShiftLMapTo_class]
    exact symmetricLClass_equivalent d _ _ (evenShiftPoincare_add d p a b c ha hb hc h hm hr hr')
  exact DFunLike.congr_fun e x

theorem evenShiftLMapTo_zero [HasFiniteBiproducts C] (n : ℤ) (h : n=n+2*0) (x : ProjectiveSymmetricL d n) :
    evenShiftLMapTo d n n 0 Even.zero h x = x := by
  have e₁ := DFunLike.congr_fun (evenShiftLMapTo_inverse d n n 0 Even.zero h) x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.id_apply] at e₁
  have e₂ := evenShiftLMapTo_add d n n n 0 (-0) 0 Even.zero Even.zero.neg Even.zero (by omega) h (by omega) h x
  exact e₂.symm.trans e₁

variable [HasFiniteBiproducts C] (J : ProjectiveImaginary d)

omit [HasFiniteBiproducts C] in
theorem oddShiftPairing_twice_scalar (j : ℤ) {P Q : Karoubi C} (f : P ⟶ Q) :
    orientationSign (j-1) • J.mulI _ _ (orientationSign (j-1-1) • J.mulI _ _ f) = f := by
  rw [map_zsmul,J.square,smul_smul,show j-1-1=(j-1)+(-1) by omega,orientationSign_add,
    orientationSign_odd (-1) (by decide),←mul_assoc,orientationSign_sq,one_mul,neg_one_zsmul,neg_neg]

theorem periodicityTwo_periodicityTwo {n r : ℤ} (hr : r=n+2*2) (h : r=n+2+2) (x : ProjectiveSymmetricL d n) :
    h ▸ (projectiveLPeriodicityTwo d J (n+2) (projectiveLPeriodicityTwo d J n x)) =
      evenShiftLMapTo d n r 2 even_two hr x := by
  subst h
  have e : (projectiveLPeriodicityTwo d J (n+2)).toAddMonoidHom.comp
      (projectiveLPeriodicityTwo d J n).toAddMonoidHom = evenShiftLMapTo d n (n+2+2) 2 even_two hr := by
    apply symmetricLClass_hom_ext d
    intro p
    rw [AddMonoidHom.comp_apply,evenShiftLMapTo_class]
    change oddShiftLMapTo d J (n+2) (n+2+2) 1 (by decide) (by omega)
      (oddShiftLMapTo d J n (n+2) 1 (by decide) (by omega) (symmetricLClass d p)) = _
    rw [oddShiftLMapTo_class,oddShiftLMapTo_class]
    refine symmetricLClass_equivalent d _ _ ?_
    let he := evenShiftChain_add p.chain 1 1 2 rfl
    refine ⟨HomotopyEquiv.ofIso (eqToIso he),?_⟩
    change structureHomotopic d (pushSymmetricStructure d (eqToHom he)
      (oddShiftStructureTo d J (oddShiftStructureTo d J p.structureData 1 (by decide)
        (show n+2=n+2*1 by omega)) 1 (by decide) (show n+2+2=n+2+2*1 by omega)))
      (evenShiftStructureTo d p.structureData 2 even_two hr)
    have e : pushSymmetricStructure d (eqToHom he)
        (oddShiftStructureTo d J (oddShiftStructureTo d J p.structureData 1 (by decide)
          (show n+2=n+2*1 by omega)) 1 (by decide) (show n+2+2=n+2+2*1 by omega)) =
        evenShiftStructureTo d p.structureData 2 even_two hr := by
      apply symmetricStructure_ext'
      · funext t
        let φ := p.structureData.leading ⟨(t.val.1-1-1,t.val.2-1-1),by
          have ht:=t.property; dsimp at ht ⊢; omega⟩
        change projectiveAdjoint d ((eqToHom he).f t.val.1) ≫
          (orientationSign (t.val.2-1) • J.mulI _ _ (orientationSign (t.val.2-1-1) • J.mulI _ _ φ)) ≫
          (eqToHom he).f t.val.2 = p.structureData.leading ⟨(t.val.1-2,t.val.2-2),by
            have ht:=t.property; dsimp at ht ⊢; omega⟩
        rw [oddShiftPairing_twice_scalar d J,HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
        exact pairing_transport_indices d p.structureData.leading (by omega) (by omega)
          (by have ht:=t.property; omega)
      · funext s t
        let φ := p.structureData.higher s ⟨(t.val.1-1-1,t.val.2-1-1),by
          have ht:=t.property; dsimp at ht ⊢; omega⟩
        change projectiveAdjoint d ((eqToHom he).f t.val.1) ≫
          (orientationSign (t.val.2-1) • J.mulI _ _ (orientationSign (t.val.2-1-1) • J.mulI _ _ φ)) ≫
          (eqToHom he).f t.val.2 = p.structureData.higher s ⟨(t.val.1-2,t.val.2-2),by
            have ht:=t.property; dsimp at ht ⊢; omega⟩
        rw [oddShiftPairing_twice_scalar d J,HomologicalComplex.eqToHom_f,HomologicalComplex.eqToHom_f]
        exact pairing_transport_indices d (p.structureData.higher s) (by omega) (by omega)
          (by have ht:=t.property; omega)
    rw [e]
    exact structureHomotopic_refl d _
  exact DFunLike.congr_fun e x

theorem linearPeriodicityTransport_evenShift (n a b k : ℤ) (hk : Even k) (ha : a=n+2*k) (hb : b=n+2*k)
    (h : a=b) (x : ProjectiveSymmetricL d n) :
    linearPeriodicityTransport (fun j => ProjectiveSymmetricL d j) h (evenShiftLMapTo d n a k hk ha x) =
      evenShiftLMapTo d n b k hk hb x := by
  subst h
  rfl

theorem linearPeriodicityIterateNat_even
    (T : ∀ j : ℤ, ProjectiveSymmetricL d j ≃ₗ[ℤ] ProjectiveSymmetricL d (j+2))
    (hP : ∀ j x, T j x=projectiveLPeriodicityTwo d J j x) (n : ℤ) (m : ℕ) (x : ProjectiveSymmetricL d n) :
    linearPeriodicityIterateNat (fun j => ProjectiveSymmetricL d j) T n (2*m) x =
      evenShiftLMapTo d n (n+2*((2*m : ℕ):ℤ)) ((2*m : ℕ):ℤ)
        (by exact_mod_cast even_two_mul m) rfl x := by
  let W := fun j => ProjectiveSymmetricL d j
  have hT (a b : ℤ) (h : a=b) (h' : a+2=b+2) (y : W a) :
      T b (linearPeriodicityTransport W h y) = linearPeriodicityTransport W h' (T a y) := by
    subst h
    rfl
  have htr (a b c : ℤ) (h : a=b) (h' : b=c) (y : W a) :
      linearPeriodicityTransport W h' (linearPeriodicityTransport W h y) =
        linearPeriodicityTransport W (h.trans h') y := by
    subst h h'
    rfl
  induction m with
  | zero =>
    change linearPeriodicityTransport W _ x = _
    have h0 : n=n+2*0 := by omega
    conv_lhs => rw [←evenShiftLMapTo_zero d n h0 x]
    exact linearPeriodicityTransport_evenShift d n _ _ 0 Even.zero h0 _ _ x
  | succ m ih =>
    let y := linearPeriodicityIterateNat W T n (2*m) x
    let a : ℤ := n+2*((2*m : ℕ):ℤ)
    change linearPeriodicityTransport W _ (T (n+2*((2*m+1 : ℕ):ℤ))
      (linearPeriodicityTransport W _ (T a y))) = _
    have h₁ : a+2=n+2*((2*m+1 : ℕ):ℤ) := by dsimp [a]; ring
    rw [hT (a+2) (n+2*((2*m+1 : ℕ):ℤ)) h₁ (by omega),htr]
    have h₂ : a+2+2=a+2*2 := by ring
    have h₃ : a+2*2=n+2*((2*(m+1) : ℕ):ℤ) := by dsimp [a]; ring
    have e : T (a+2) (T a y) = linearPeriodicityTransport W h₂.symm
        (evenShiftLMapTo d a (a+2*2) 2 even_two rfl y) := by
      rw [hP,hP]
      have q := periodicityTwo_periodicityTwo d J (n:=a) (r:=a+2*2) rfl h₂.symm.symm.symm y
      have hc (b c : ℤ) (h : b=c) (z : W c) : linearPeriodicityTransport W h (h ▸ z : W b) = z := by
        subst h
        rfl
      rw [←q]
      exact (hc (a+2*2) (a+2+2) h₂.symm _).symm
    rw [e,htr]
    have hy : y = evenShiftLMapTo d n a ((2*m : ℕ):ℤ) (by exact_mod_cast even_two_mul m) rfl x := ih
    have h₄ : a+2*2=n+2*(((2*m : ℕ):ℤ)+2) := by dsimp [a]; ring
    rw [hy,evenShiftLMapTo_add d n a (a+2*2) ((2*m : ℕ):ℤ) 2 (((2*m : ℕ):ℤ)+2)
      (by exact_mod_cast even_two_mul m) even_two ((show Even ((2*m : ℕ):ℤ) by exact_mod_cast even_two_mul m).add even_two)
      rfl rfl rfl h₄]
    have h₅ : ((2*m : ℕ):ℤ)+2=((2*(m+1) : ℕ):ℤ) := by push_cast; ring
    have hk (k k' : ℤ) (hk : Even k) (hk' : Even k') (hkk : k=k') (s : ℤ) (hs : s=n+2*k) (hs' : s=n+2*k') :
        evenShiftLMapTo d n s k hk hs x = evenShiftLMapTo d n s k' hk' hs' x := by
      subst hkk
      rfl
    rw [hk _ _ _ (by exact_mod_cast even_two_mul (m+1)) h₅ _ h₄ (by rw [←h₅]; exact h₄)]
    exact linearPeriodicityTransport_evenShift d n _ _ _ _ _ _ _ x

theorem linearPeriodicityIterate_even
    (T : ∀ j : ℤ, ProjectiveSymmetricL d j ≃ₗ[ℤ] ProjectiveSymmetricL d (j+2))
    (hP : ∀ j x, T j x=projectiveLPeriodicityTwo d J j x) (n : ℤ) (m : ℕ) (k : ℤ) (hk : k=((2*m : ℕ):ℤ))
    (s : ℤ) (hs : s=n+2*((2*m : ℕ):ℤ)) (hs' : n+2*k=s) (x : ProjectiveSymmetricL d n) :
    linearPeriodicityTransport (fun j => ProjectiveSymmetricL d j) hs'
        (linearPeriodicityIterate (fun j => ProjectiveSymmetricL d j) T n k x) =
      evenShiftLMapTo d n s ((2*m : ℕ):ℤ) (by exact_mod_cast even_two_mul m) hs x := by
  subst hk hs
  have h0 : (0:ℤ)≤((2*m : ℕ):ℤ) := Int.natCast_nonneg _
  unfold linearPeriodicityIterate
  rw [dite_eq_left h0]
  change linearPeriodicityTransport (fun j => ProjectiveSymmetricL d j) hs'
    (linearPeriodicityTransport (fun j => ProjectiveSymmetricL d j) rfl
      (linearPeriodicityIterateNat (fun j => ProjectiveSymmetricL d j) T n (2*m) x)) = _
  rw [linearPeriodicityIterateNat_even d J T hP n m x,linearPeriodicityTransport_evenShift,
    linearPeriodicityTransport_evenShift]
  all_goals rfl

end Shifts

section Complexify

local instance productSignatureSingleObjLinear (T : Type) [Ring T] [Algebra ℂ T] :
    CategoryTheory.Linear ℂ (SingleObj T) where
  homModule _ _ := inferInstanceAs (Module ℂ T)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : T) (f : T)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : T) (f : T)

variable (T : Type) [Ring T] [Algebra ℂ T] [StarRing T] [StarModule ℂ T]

abbrev complexMatrixAdjoint := (singleObjAdjointData T).matrixAdjointData

def scalarChainMap (X : ProjectiveChain (C:=Mat_ (SingleObj T))) (c : ℂ) : X ⟶ X where
  f i := ⟨c • (X.X i).p,by
    rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,(X.X i).idem,(X.X i).idem]⟩
  comm' i j _ := by
    apply Karoubi.hom_ext
    change (c • (X.X i).p) ≫ (X.d i j).f = (X.d i j).f ≫ (c • (X.X j).p)
    rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,Karoubi.p_comp,Karoubi.comp_p]

omit [StarRing T] [StarModule ℂ T] in
theorem scalarChainMap_comp (X : ProjectiveChain (C:=Mat_ (SingleObj T))) (a b : ℂ) (h : a*b=1) :
    scalarChainMap T X a ≫ scalarChainMap T X b = 𝟙 X := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply Karoubi.hom_ext
  change (a • (X.X i).p) ≫ (b • (X.X i).p) = (X.X i).p
  rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,(X.X i).idem,smul_smul,h,one_smul]

def scalarChainIso (X : ProjectiveChain (C:=Mat_ (SingleObj T))) (c : ℂ) (hc : c≠0) : X ≅ X where
  hom := scalarChainMap T X c
  inv := scalarChainMap T X c⁻¹
  hom_inv_id := scalarChainMap_comp T X c c⁻¹ (mul_inv_cancel₀ hc)
  inv_hom_id := scalarChainMap_comp T X c⁻¹ c (inv_mul_cancel₀ hc)

theorem scalarChainMap_pairing (X : ProjectiveChain (C:=Mat_ (SingleObj T))) (c : ℂ) (hc : star c=c)
    (i j : ℤ) (g : projectiveDualObj (complexMatrixAdjoint T) (X.X i) ⟶ X.X j) :
    (projectiveAdjoint (complexMatrixAdjoint T) ((scalarChainMap T X c).f i) ≫ g ≫ (scalarChainMap T X c).f j).f =
      (c*c) • g.f := by
  have ha : (projectiveAdjoint (complexMatrixAdjoint T) ((scalarChainMap T X c).f i)).f =
      c • (projectiveDualObj (complexMatrixAdjoint T) (X.X i)).p := by
    change (complexMatrixAdjoint T).adj _ _ (c • (X.X i).p) = c • (complexMatrixAdjoint T).adj _ _ (X.X i).p
    apply Mat_.hom_ext
    intro a b
    change star (c • ((X.X i).p b a : T)) = c • star ((X.X i).p b a : T)
    rw [star_smul,hc]
  change (projectiveAdjoint (complexMatrixAdjoint T) ((scalarChainMap T X c).f i)).f ≫ g.f ≫
    (c • (X.X j).p) = (c*c) • g.f
  rw [ha,CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,CategoryTheory.Linear.comp_smul,
    smul_smul,Karoubi.comp_p,Karoubi.p_comp]

end Complexify

section Product

attribute [local instance] productSignatureSingleObjLinear

variable {G : Type} [Group G]

theorem mat_map_rat_smul {X Y : CoverMatrixCategory G} (a : ℚ) (g : X ⟶ Y) :
    (ringFunctor (rationalGroupRingComplexification G)).mapMat_.map (a • g) =
      (a:ℂ) • (ringFunctor (rationalGroupRingComplexification G)).mapMat_.map g := by
  apply Mat_.hom_ext
  intro i j
  let b : X.ι → Y.ι → coverGroupRing G := g
  change rationalGroupRingComplexification G (a • b i j) =
    (a:ℂ) • rationalGroupRingComplexification G (b i j)
  have h := map_ratCast_smul (rationalGroupRingComplexification G).toAddMonoidHom ℚ ℂ a (b i j)
  rw [Rat.cast_id] at h
  exact h

theorem complexified_scaled_class {n : ℤ} (p q : SymmetricPoincareComplex (coverAdjoint G) n)
    (T : ProjectiveChain (C:=CoverMatrixCategory G)) (hp : p.chain=T) (hq : q.chain=T) (a : ℚ) (ha : 0<a)
    (hl : ∀ t : GradingIndex n, (hq ▸ q.structureData).leading t = a • (hp ▸ p.structureData).leading t)
    (hh : ∀ s (t : GradingIndex (n+(s+1:ℕ))),
      (hq ▸ q.structureData).higher s t = a • (hp ▸ p.structureData).higher s t) :
    projectiveRingLMap (rationalGroupRingComplexification G) rationalGroupRingComplexification_star n
        (symmetricLClass (coverAdjoint G) p) =
      projectiveRingLMap (rationalGroupRingComplexification G) rationalGroupRingComplexification_star n
        (symmetricLClass (coverAdjoint G) q) := by
  obtain ⟨X,bp,sp,gp,fp,ip⟩ := p
  obtain ⟨Y,bq,sq,gq,fq,iq⟩ := q
  dsimp only at hp hq
  subst hp hq
  dsimp only at hl hh
  let F := ringFunctor (rationalGroupRingComplexification G)
  let c : ℂ := (Real.sqrt (a:ℝ):ℂ)
  have hc : c≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by exact_mod_cast ha))
  have hcc : c*c=(a:ℂ) := by
    dsimp [c]
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by exact_mod_cast ha.le),Complex.ofReal_ratCast]
  have hstar : star c=c := Complex.conj_ofReal _
  have hF : ∀ {X Y : SingleObj (coverGroupRing G)} (f : X ⟶ Y),
      F.map ((singleObjAdjointData (coverGroupRing G)).adj X Y f) =
        (singleObjAdjointData (MonoidAlgebra ℂ G)).adj (F.obj X) (F.obj Y) (F.map f) :=
    fun f => rationalGroupRingComplexification_star f
  rw [projectiveRingLMap]
  erw [projectiveSymmetricLMap_class,projectiveSymmetricLMap_class]
  refine symmetricLClass_equivalent _ _ _
    ⟨HomotopyEquiv.ofIso (scalarChainIso (MonoidAlgebra ℂ G) _ c hc),?_⟩
  refine Eq.subst (motive := fun s => structureHomotopic _ s _) ?_ (structureHomotopic_refl _ _)
  symm
  refine symmetricStructure_eq (funext fun t => ?_) (funext fun s => funext fun t => ?_)
  all_goals apply Karoubi.hom_ext
  · refine (scalarChainMap_pairing (MonoidAlgebra ℂ G) _ c hstar _ _ _).trans ?_
    erw [mapProjectivePairing_f F _ _ hF,mapProjectivePairing_f F _ _ hF]
    rw [hcc,hl t]
    exact (mat_map_rat_smul a _).symm
  · refine (scalarChainMap_pairing (MonoidAlgebra ℂ G) _ c hstar _ _ _).trans ?_
    erw [mapProjectivePairing_f F _ _ hF,mapProjectivePairing_f F _ _ hF]
    rw [hcc,hh s t]
    exact (mat_map_rat_smul a _).symm

theorem formPairing_scale {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    (d : AdditiveAdjoint C) {X T : ProjectiveChain (C:=C)} {ι : Type} [Fintype ι] (F : FormFrame X T ι)
    (N : ℤ) (B : ι → ι → ℚ) (a : ℚ) (r r' : ℤ) (h : r'=r+N) (p : GradedPairing d X r) (q : GradingIndex r') :
    formPairing d F N (fun i j => a*B i j) r r' h p q = a • formPairing d F N B r r' h p q := by
  rw [formPairing_apply,formPairing_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold formTerm
  split
  next =>
    rw [smul_smul]
    congr 1
    unfold formCoefficient
    rw [mul_assoc]
  next => rw [smul_zero]

variable {l : ℕ} (N : ClosedOrientedManifold.{0} (4*l))

def signatureBlockForm {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] {X T : ProjectiveChain (C:=C)}
    (F : FormFrame X T (SignatureIndex N)) (hF : ∀ i, F.degree i=(signatureDegree N i:ℤ)) :
    ∀ b : SignatureBlock N, MonomialForm ℚ (blockFrame F b) ((4*l : ℕ):ℤ) := fun b =>
  match b with
  | .inl x =>
    { partner := fun t : Bool => !t
      involutive := Bool.not_not
      degree_add := fun t => by
        cases t
        · have h := (signatureMonomialForm N F hF).degree_add ⟨.inl x,false⟩
          exact h
        · exact (signatureMonomialForm N F hF).degree_add ⟨.inl x,true⟩
      weight := fun t => signatureWeight N ⟨.inl x,t⟩
      weight_ne := fun t => signatureWeight_ne N ⟨.inl x,t⟩
      weight_symm := fun t => by
        cases t
        · exact (signatureMonomialForm N F hF).weight_symm ⟨.inl x,false⟩
        · exact (signatureMonomialForm N F hF).weight_symm ⟨.inl x,true⟩ }
  | .inr k =>
    { partner := fun t : Unit => t
      involutive := fun _ => rfl
      degree_add := fun t => (signatureMonomialForm N F hF).degree_add ⟨.inr k,t⟩
      weight := fun t => signatureWeight N ⟨.inr k,t⟩
      weight_ne := fun t => signatureWeight_ne N ⟨.inr k,t⟩
      weight_symm := fun t => (signatureMonomialForm N F hF).weight_symm ⟨.inr k,t⟩ }

theorem signatureBlockForm_eq {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] {X T : ProjectiveChain (C:=C)}
    (F : FormFrame X T (SignatureIndex N)) (hF : ∀ i, F.degree i=(signatureDegree N i:ℤ)) :
    blockForm F (signatureBlockForm N F hF) = signatureMonomialForm N F hF := by
  have h₁ : (blockForm F (signatureBlockForm N F hF)).partner = signaturePartner N := by
    funext ⟨b,t⟩
    cases b with
    | inl x =>
      cases t <;> rfl
    | inr k => rfl
  have h₂ : (blockForm F (signatureBlockForm N F hF)).weight = signatureWeight N := by
    funext ⟨b,t⟩
    cases b <;> rfl
  have ext (A B : MonomialForm ℚ F ((4*l : ℕ):ℤ)) (a : A.partner=B.partner) (b : A.weight=B.weight) : A=B := by
    cases A
    cases B
    cases a
    cases b
    rfl
  exact ext _ _ h₁ h₂

theorem projectiveRingLMap_evenShiftLMapTo (n m k : ℤ) (hk : Even k) (hm : m=n+2*k)
    (x : ProjectiveSymmetricL (coverAdjoint G) n) :
    projectiveRingLMap (rationalGroupRingComplexification G) rationalGroupRingComplexification_star m
        (evenShiftLMapTo (coverAdjoint G) n m k hk hm x) =
      evenShiftLMapTo (complexMatrixAdjoint (MonoidAlgebra ℂ G)) n m k hk hm
        (projectiveRingLMap (rationalGroupRingComplexification G) rationalGroupRingComplexification_star n x) := by
  subst hm
  exact DFunLike.congr_fun (evenShiftLMap_natural (ringFunctor (rationalGroupRingComplexification G))
    (singleObjAdjointData (coverGroupRing G)) (singleObjAdjointData (MonoidAlgebra ℂ G))
    (fun g => rationalGroupRingComplexification_star g) n k hk) x

theorem complexSymmetricSignature_product {dM : ℕ} (M : ClosedOrientedManifold.{0} dM)
    (P : ClosedOrientedManifold.{0} (dM+4*l)) (e : P.space ≃ₜ topologicalProduct M.space N.space)
    (hfund : rationalHomologyMap (TopCat.ofHom (e : C(P.space,topologicalProduct M.space N.space))) (dM+4*l)
      P.rationalFundamentalClass=productRationalFundamentalClass M N)
    (f : M.space ⟶ classifyingSpace G) :
    complexSymmetricSignature P (TopCat.ofHom (e : C(P.space,topologicalProduct M.space N.space)) ≫
        topologicalProductFst M.space N.space ≫ f) =
      ordinarySignature N • linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G))
        (show (dM:ℤ)+2*(2*(l:ℤ))=((dM+4*l : ℕ):ℤ) by push_cast; ring)
        (linearPeriodicityIterate (RingProjectiveL (MonoidAlgebra ℂ G))
          (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv) (dM:ℤ) (2*(l:ℤ))
          (complexSymmetricSignature M f)) := by
  let e' : P.space ≅ topologicalProduct M.space N.space := TopCat.isoOfHomeo e
  let Q := (matrixCoverModel_exists M f).some
  let F := productSignatureFrame N M f Q
  let B := signatureBlockForm N F (fun _ => rfl)
  let p := actualCoverSymmetricPoincare (M:=M) Q
  have hn : ((dM+4*l : ℕ):ℤ)=(dM:ℤ)+((4*l : ℕ):ℤ) := by push_cast; rfl
  have hs : ((dM+4*l : ℕ):ℤ)=(dM:ℤ)+2*((2*l : ℕ):ℤ) := by push_cast; ring
  have hk : Even ((2*l : ℕ):ℤ) := by exact_mod_cast even_two_mul l
  let d := coverAdjoint G
  let htr := pairingTranspose_rat_smul d
  let φ := projectiveRingLMap (rationalGroupRingComplexification G) rationalGroupRingComplexification_star
    ((dM+4*l : ℕ):ℤ)
  let Y := evenShiftLMapTo (complexMatrixAdjoint (MonoidAlgebra ℂ G)) (dM:ℤ) ((dM+4*l : ℕ):ℤ) ((2*l : ℕ):ℤ)
    hk hs (complexSymmetricSignature M f)
  have hY : linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G))
        (show (dM:ℤ)+2*(2*(l:ℤ))=((dM+4*l : ℕ):ℤ) by push_cast; ring)
        (linearPeriodicityIterate (RingProjectiveL (MonoidAlgebra ℂ G))
          (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv) (dM:ℤ) (2*(l:ℤ))
          (complexSymmetricSignature M f)) = Y :=
    linearPeriodicityIterate_even (complexMatrixAdjoint (MonoidAlgebra ℂ G))
      (complexRingProjectiveImaginary (MonoidAlgebra ℂ G))
      (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv) (fun _ _ => rfl) (dM:ℤ) l
      (2*(l:ℤ)) (by push_cast; rfl) _ hs _ (complexSymmetricSignature M f)
  have h₁ : actualSymmetricSignature P (TopCat.ofHom (e : C(P.space,topologicalProduct M.space N.space)) ≫
        topologicalProductFst M.space N.space ≫ f) =
      symmetricLClass d (monomialPoincare d htr hn p F (blockForm F B)) := by
    refine (actualSymmetricSignatureOfModel_eq (M:=P) _ (productSignatureModel N M f Q P e')).trans ?_
    refine (productSignatureModel_class N M f Q P e' hfund).trans ?_
    exact (congrArg (fun A => symmetricLClass d (monomialPoincare d htr hn p F A))
      (signatureBlockForm_eq N F (fun _ => rfl))).symm
  have hpair (x : Σ m : Fin (2*l), Fin (bettiRank N m.val)) :
      symmetricLClass d (monomialPoincare d htr hn p (blockFrame F (.inl x)) (B (.inl x)))=0 :=
    monomialPoincare_pair d htr hn p (blockFrame F (.inl x)) (B (.inl x)) (fun _ => rfl) rfl
  have hmid (k : Fin (bettiRank N (2*l))) :
      φ (symmetricLClass d (monomialPoincare d htr hn p (blockFrame F (.inr k)) (B (.inr k)))) =
        realSignInteger (middleForm N (middleBasis N k) (middleBasis N k) : ℝ) • Y := by
    let w : ℚ := middleForm N (middleBasis N k) (middleBasis N k)
    let ε : ℤ := realSignInteger (w:ℝ)
    have hw : w≠0 := signatureWeight_ne N ⟨.inr k,()⟩
    have hε : (ε=1 ∨ ε = -1) ∧ w=abs w*(ε:ℚ) := by
      rcases lt_or_gt_of_ne hw with h|h
      · have he : ε = -1 := by
          have h' : (w:ℝ)<0 := by exact_mod_cast h
          simp only [ε,realSignInteger,not_lt.mpr h'.le,h',ite_false,ite_true]
        refine ⟨Or.inr he,?_⟩
        rw [he,abs_of_neg h]
        push_cast
        ring
      · have he : ε=1 := by
          have h' : (0:ℝ)<w := by exact_mod_cast h
          simp only [ε,realSignInteger,h',ite_true]
        refine ⟨Or.inl he,?_⟩
        rw [he,abs_of_pos h,Int.cast_one,mul_one]
    have hsign : (orientationSign ((blockFrame F (.inr k)).degree () * (blockFrame F (.inr k)).degree ()) : ℚ)=1 := by
      have h : w=(orientationSign ((blockFrame F (.inr k)).degree () * (blockFrame F (.inr k)).degree ()) : ℚ)*w :=
        (B (.inr k)).weight_symm ()
      exact mul_right_cancel₀ hw (h.symm.trans (one_mul w).symm)
    let B₁ : MonomialForm ℚ (blockFrame F (.inr k)) ((4*l : ℕ):ℤ) :=
      { partner := (B (.inr k)).partner
        involutive := (B (.inr k)).involutive
        degree_add := (B (.inr k)).degree_add
        weight := fun _ => (ε:ℚ)
        weight_ne := fun _ => by
          rcases hε.1 with h|h <;> rw [h] <;> norm_num
        weight_symm := fun _ => by
          change (ε:ℚ)=(orientationSign ((blockFrame F (.inr k)).degree () *
            (blockFrame F (.inr k)).degree ()) : ℚ) * (ε:ℚ)
          rw [hsign,one_mul] }
    have hform : pairedForm (B (.inr k)).partner (B (.inr k)).weight =
        fun i j => abs w * pairedForm B₁.partner B₁.weight i j := by
      funext i j
      change (if j=(B (.inr k)).partner i then w else 0) =
        abs w * (if j=(B (.inr k)).partner i then (ε:ℚ) else 0)
      rw [mul_ite,mul_zero,←hε.2]
    have hscale : φ (symmetricLClass d (monomialPoincare d htr hn p (blockFrame F (.inr k)) B₁)) =
        φ (symmetricLClass d (monomialPoincare d htr hn p (blockFrame F (.inr k)) (B (.inr k)))) := by
      refine complexified_scaled_class _ _ _ rfl rfl (abs w) (abs_pos.mpr hw) (fun t => ?_) (fun s t => ?_)
      · change formPairing d (blockFrame F (.inr k)) ((4*l : ℕ):ℤ)
          (pairedForm (B (.inr k)).partner (B (.inr k)).weight) _ _ hn p.structureData.leading t = _
        rw [hform]
        exact formPairing_scale d _ _ _ _ _ _ _ _ _
      · change formPairing d (blockFrame F (.inr k)) ((4*l : ℕ):ℤ)
          (pairedForm (B (.inr k)).partner (B (.inr k)).weight) _ _ _ (p.structureData.higher s) t = _
        rw [hform]
        exact formPairing_scale d _ _ _ _ _ _ _ _ _
    refine hscale.symm.trans ((congrArg φ (monomialPoincare_single d htr hn p (blockFrame F (.inr k)) B₁
      ((2*l : ℕ):ℤ) hk rfl ε hε.1 rfl)).trans ?_)
    refine (map_zsmul φ ε _).trans (congrArg (ε • ·) ?_)
    refine (congrArg φ (evenShiftLMapTo_class d p ((2*l : ℕ):ℤ) hk hs).symm).trans ?_
    exact projectiveRingLMap_evenShiftLMapTo _ _ _ hk hs _
  have h₂ : φ (symmetricLClass d (monomialPoincare d htr hn p F (blockForm F B))) = ordinarySignature N • Y := by
    refine (congrArg φ (monomialPoincare_blocks d htr hn p F B)).trans ?_
    refine (map_sum φ _ _).trans ?_
    rw [Fintype.sum_sum_type]
    refine (congrArg₂ (·+·) (Finset.sum_eq_zero (fun x _ => (congrArg φ (hpair x)).trans (map_zero φ)))
      (Finset.sum_congr rfl (fun k _ => hmid k))).trans ?_
    rw [zero_add,←Finset.sum_smul,sum_sign_signatureWeight]
  rw [hY]
  exact (congrArg φ h₁).trans h₂

end Product

end Novikov
