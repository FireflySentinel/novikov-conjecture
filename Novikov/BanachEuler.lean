module

public import Novikov.BanachGrothendieck
public import Novikov.SurgeryCone
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex Novikov.AdditiveAdjoint
open scoped BigOperators

namespace Novikov.Banach

variable {C : Type*} [Category C] [Preadditive C]

theorem kZeroClass_isZero {P : C} (h : IsZero P) : kZeroClass P=0 := by
  have hP := (IsZero.iff_id_eq_zero P).mp h
  have hs : SplitSum P P P := ⟨0,0,0,0,by rw [zero_comp,hP],by rw [zero_comp,hP],
    zero_comp,zero_comp,by simp only [zero_comp,add_zero,hP]⟩
  have he : kZeroClass P+0=kZeroClass P+kZeroClass P := by rw [add_zero,← kZeroClass_sum hs]
  exact (add_left_cancel he).symm

def projectiveEulerSummand (X : ProjectiveChain (C:=C)) (i : ℤ) : SplitKZero (Karoubi C) :=
  orientationSign i • kZeroClass (X.X i)

def projectiveEulerClass (X : ProjectiveChain (C:=C)) : SplitKZero (Karoubi C) :=
  ∑ᶠ i : ℤ, projectiveEulerSummand X i

theorem projectiveEulerSummand_finite {X : ProjectiveChain (C:=C)} (h : boundedProjectiveChain X) :
    (Function.support (projectiveEulerSummand X)).Finite := by
  obtain ⟨a,b,h⟩ := h
  refine (Set.finite_Icc a b).subset (fun i hi => ?_)
  by_contra hn
  apply hi
  rw [projectiveEulerSummand,kZeroClass_isZero (h i (by
    change ¬ (a ≤ i ∧ i ≤ b) at hn
    omega)),smul_zero]

theorem orientationSign_sub (n i : ℤ) : orientationSign (n-i)=orientationSign n*orientationSign i := by
  rw [sub_eq_add_neg,orientationSign_add]
  simp only [orientationSign,even_neg]

theorem projectiveEulerClass_dual (d : AdditiveAdjoint C) (n : ℤ)
    {X : ProjectiveChain (C:=C)} (hX : boundedProjectiveChain X) :
    projectiveEulerClass (d.projectiveDualChain n X)=orientationSign n • splitKZeroDual d (projectiveEulerClass X) := by
  let e : ℤ ≃ ℤ := Function.Involutive.toPerm (fun i => n-i) (by intro i; change n-(n-i)=i; omega)
  have hfin : (Function.support fun i => splitKZeroDual d (projectiveEulerSummand X i)).Finite :=
    (projectiveEulerSummand_finite hX).subset (fun i hi h => hi ((congrArg (splitKZeroDual d) h).trans (map_zero _)))
  unfold projectiveEulerClass
  rw [← finsum_comp_equiv e,(splitKZeroDual d).map_finsum (projectiveEulerSummand_finite hX),
    smul_finsum' _ hfin]
  apply congrArg finsum
  funext i
  change orientationSign (n-i) • kZeroClass (d.projectiveDualObj (X.X (n-(n-i)))) =
    orientationSign n • splitKZeroDual d (orientationSign i • kZeroClass (X.X i))
  rw [show n-(n-i)=i by omega,orientationSign_sub,map_zsmul,splitKZeroDual_class,mul_smul]

theorem projectiveEulerClass_iso {X Y : ProjectiveChain (C:=C)} (e : X ≅ Y) :
    projectiveEulerClass X=projectiveEulerClass Y := by
  apply congrArg finsum
  funext i
  exact congrArg (orientationSign i • ·) (kZeroClass_iso ((HomologicalComplex.eval _ _ i).mapIso e))

theorem contraction_components {X : ProjectiveChain (C:=C)} (s : Homotopy (𝟙 X) 0) (i : ℤ) :
    X.d i (i-1) ≫ s.hom (i-1) i+s.hom i (i+1) ≫ X.d (i+1) i=𝟙 (X.X i) := by
  have h := s.comm i
  rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel i (i-1) by change i-1+1=i; omega),
    prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+1) i by rfl),id_f,zero_f,add_zero] at h
  exact h.symm

theorem contraction_dhd {X : ProjectiveChain (C:=C)} (s : Homotopy (𝟙 X) 0) (i : ℤ) :
    X.d (i+1) i ≫ s.hom i (i+1) ≫ X.d (i+1) i=X.d (i+1) i := by
  have h := congrArg (X.d (i+1) i ≫ ·) (contraction_components s i)
  simpa only [comp_add,d_comp_d_assoc,zero_comp,zero_add,Category.comp_id] using h

theorem exists_contraction_chain_summands {X : ProjectiveChain (C:=C)} (s : Homotopy (𝟙 X) 0) :
    ∃ (Z : ℤ → Karoubi C) (S : ∀ i, SplitSum (Z i) (Z (i-1)) (X.X i)),
      (∀ i, IsZero (X.X i) → IsZero (Z i)) ∧
      ∀ i, X.d i (i-1)=(S i).q ≫ (S (i-1)).i := by
  let b (i : ℤ) := s.hom i (i+1) ≫ X.d (i+1) i
  have hb (i : ℤ) : b i ≫ b i=b i := by
    dsimp [b]
    rw [Category.assoc,contraction_dhd s i]
  choose Z inc proj hip hpi using fun i => IsIdempotentComplete.idempotents_split (X.X i) (b i) (hb i)
  have hsplit (i : ℤ) : ∃ S : SplitSum (Z i) (Z (i-1)) (X.X i), S.i=inc i ∧ S.q=X.d i (i-1) ≫ proj (i-1) := by
    let d := X.d i (i-1)
    let t := s.hom (i-1) i
    have hbprev : b (i-1)=t ≫ d := by
      dsimp [b,t,d]
      rw [show i-1+1=i by omega]
    have hin (j : ℤ) : inc j ≫ b j=inc j := by rw [← hpi j,← Category.assoc,hip,Category.id_comp]
    have hpr (j : ℤ) : b j ≫ proj j=proj j := by rw [← hpi j,Category.assoc,hip,Category.comp_id]
    have hdb : d ≫ b (i-1)=d := by
      have h := congrArg (d ≫ ·) (contraction_components s (i-1))
      rw [Category.comp_id,comp_add,d_comp_d_assoc,zero_comp,zero_add] at h
      exact h
    have hbd : b i ≫ d=0 := by
      exact (Category.assoc _ _ _).trans (by rw [d_comp_d,comp_zero])
    have htot : d ≫ t+b i=𝟙 (X.X i) := contraction_components s i
    have hab : (d ≫ t) ≫ b i=0 := by
      have h := congrArg (· ≫ b i) htot
      rw [add_comp,hb,Category.id_comp] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    refine ⟨⟨inc i,inc (i-1) ≫ t,proj i,d ≫ proj (i-1),hip i,?_,?_,?_,?_⟩,rfl,rfl⟩
    · rw [Category.assoc,← Category.assoc t d,← hbprev,hpr,hip]
    · rw [← Category.assoc,← hin i,Category.assoc (inc i) (b i) d,hbd,comp_zero,zero_comp]
    · have ht : (inc (i-1) ≫ t) ≫ (d ≫ t)=inc (i-1) ≫ t := by
        rw [Category.assoc,← Category.assoc t d,← hbprev,← Category.assoc,hin]
      rw [← hpr i,← Category.assoc,← ht,Category.assoc (inc (i-1) ≫ t),hab,comp_zero,zero_comp]
    · rw [hpi,Category.assoc d,← Category.assoc (proj (i-1)),hpi,← Category.assoc d,hdb]
      rw [add_comm]
      exact htot
  choose S hSi hSq using hsplit
  refine ⟨Z,S,fun i h => (IsZero.iff_id_eq_zero _).mpr ?_,fun i => ?_⟩
  · rw [← hip i,h.eq_of_tgt (inc i) 0,zero_comp]
  · rw [hSq,hSi,Category.assoc,hpi]
    have h := congrArg (X.d i (i-1) ≫ ·) (contraction_components s (i-1))
    rw [Category.comp_id,comp_add,d_comp_d_assoc,zero_comp,zero_add] at h
    exact h.symm

theorem exists_contraction_summands {X : ProjectiveChain (C:=C)} (s : Homotopy (𝟙 X) 0) :
    ∃ Z : ℤ → Karoubi C, (∀ i, IsZero (X.X i) → IsZero (Z i)) ∧
      ∀ i, Nonempty (SplitSum (Z i) (Z (i-1)) (X.X i)) := by
  obtain ⟨Z,S,hZ,_⟩ := exists_contraction_chain_summands s
  exact ⟨Z,hZ,fun i => ⟨S i⟩⟩

theorem projectiveEulerClass_contractible {X : ProjectiveChain (C:=C)}
    (hX : boundedProjectiveChain X) (s : Homotopy (𝟙 X) 0) : projectiveEulerClass X=0 := by
  obtain ⟨Z,hzero,hs⟩ := exists_contraction_summands s
  let f (i : ℤ) := orientationSign i • kZeroClass (Z i)
  have hf : (Function.support f).Finite := by
    obtain ⟨a,b,hab⟩ := hX
    refine (Set.finite_Icc a b).subset (fun i hi => ?_)
    by_contra hn
    apply hi
    change f i=0
    dsimp only [f]
    rw [kZeroClass_isZero (hzero i (hab i (by
      change ¬ (a ≤ i ∧ i ≤ b) at hn
      omega))),smul_zero]
  let e : ℤ ≃ ℤ := Equiv.subRight 1
  have hshift : (Function.support fun i => f (e i)).Finite := hf.preimage e.injective.injOn
  have hsign (i : ℤ) : orientationSign i = -orientationSign (i-1) := by
    simpa only [sub_add_cancel] using orientationSign_succ (i-1)
  have hsum : projectiveEulerSummand X=fun i => f i-f (e i) := by
    funext i
    obtain ⟨h⟩ := hs i
    change orientationSign i • kZeroClass (X.X i)=f i-f (i-1)
    dsimp only [f]
    have hneg : orientationSign i • kZeroClass (Z (i-1))=- (orientationSign (i-1) • kZeroClass (Z (i-1))) := by
      rw [← neg_smul,← hsign i]
    rw [kZeroClass_sum h,smul_add,hneg]
    exact (sub_eq_add_neg _ _).symm
  rw [projectiveEulerClass,hsum,finsum_sub_distrib hf hshift,finsum_comp_equiv e,sub_self]

section Cofiber

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts C]

def homotopyCofiberSplitSum {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y) (i : ℤ) :
    SplitSum (X.X (i-1)) (Y.X i) ((homotopyCofiber f).X i) := by
  let E := homotopyCofiber.XIsoBiprod f i (i-1) (by change i-1+1=i; omega)
  refine ⟨biprod.inl ≫ E.inv,biprod.inr ≫ E.inv,E.hom ≫ biprod.fst,E.hom ≫ biprod.snd,?_,?_,?_,?_,?_⟩
  · simp
  · simp
  · simp
  · simp
  · simp only [Category.assoc,← comp_add]
    rw [← Category.assoc biprod.fst biprod.inl E.inv,← Category.assoc biprod.snd biprod.inr E.inv,
      ← add_comp,biprod.total,Category.id_comp,Iso.hom_inv_id]

theorem homotopyCofiber_bounded {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y)
    (hX : boundedProjectiveChain X) (hY : boundedProjectiveChain Y) :
    boundedProjectiveChain (homotopyCofiber f) := by
  obtain ⟨a,b,h⟩ := hX
  obtain ⟨a',b',h'⟩ := hY
  refine ⟨min (a+1) a',max (b+1) b',fun i hi => ?_⟩
  let E := homotopyCofiber.XIsoBiprod f i (i-1) (by change i-1+1=i; omega)
  exact ((biprod_isZero_iff _ _).mpr ⟨h _ (by omega),h' _ (by omega)⟩).of_iso E

theorem projectiveEulerClass_cofiber {X Y : ProjectiveChain (C:=C)} (f : X ⟶ Y)
    (hX : boundedProjectiveChain X) (hY : boundedProjectiveChain Y) :
    projectiveEulerClass (homotopyCofiber f)=projectiveEulerClass Y-projectiveEulerClass X := by
  let e : ℤ ≃ ℤ := Equiv.subRight 1
  have hshift : (Function.support fun i => projectiveEulerSummand X (e i)).Finite :=
    (projectiveEulerSummand_finite hX).preimage e.injective.injOn
  have hsign (i : ℤ) : orientationSign i = -orientationSign (i-1) := by
    simpa only [sub_add_cancel] using orientationSign_succ (i-1)
  have hs : projectiveEulerSummand (homotopyCofiber f)=
      fun i => projectiveEulerSummand Y i-projectiveEulerSummand X (e i) := by
    funext i
    change orientationSign i • kZeroClass ((homotopyCofiber f).X i)=
      orientationSign i • kZeroClass (Y.X i)-orientationSign (i-1) • kZeroClass (X.X (i-1))
    have hneg : orientationSign i • kZeroClass (X.X (i-1))=
        - (orientationSign (i-1) • kZeroClass (X.X (i-1))) := by rw [← neg_smul,← hsign i]
    rw [kZeroClass_sum (homotopyCofiberSplitSum f i),add_comm (kZeroClass (X.X (i-1))),smul_add,hneg]
    exact (sub_eq_add_neg _ _).symm
  rw [projectiveEulerClass,hs,finsum_sub_distrib (projectiveEulerSummand_finite hY) hshift,
    finsum_comp_equiv e]
  rfl

theorem projectiveEulerClass_homotopyEquiv {X Y : ProjectiveChain (C:=C)}
    (hX : boundedProjectiveChain X) (hY : boundedProjectiveChain Y) (e : HomotopyEquiv X Y) :
    projectiveEulerClass X=projectiveEulerClass Y := by
  obtain ⟨s⟩ := (chainCone_contractible_iff e.hom).mpr e.homotopyEquivalences_hom
  have h := projectiveEulerClass_contractible (homotopyCofiber_bounded e.hom hX hY) s
  rw [projectiveEulerClass_cofiber e.hom hX hY,sub_eq_zero] at h
  exact h.symm

omit [HasFiniteBiproducts C] in
theorem projectiveEulerClass_split {X Y Z : ProjectiveChain (C:=C)}
    (hX : boundedProjectiveChain X) (hY : boundedProjectiveChain Y)
    (h : ∀ i, Nonempty (SplitSum (X.X i) (Y.X i) (Z.X i))) :
    projectiveEulerClass Z=projectiveEulerClass X+projectiveEulerClass Y := by
  have hs : projectiveEulerSummand Z=fun i => projectiveEulerSummand X i+projectiveEulerSummand Y i := by
    funext i
    obtain ⟨s⟩ := h i
    simp only [projectiveEulerSummand,kZeroClass_sum s,smul_add]
  rw [projectiveEulerClass,hs,finsum_add_distrib (projectiveEulerSummand_finite hX)
    (projectiveEulerSummand_finite hY)]
  rfl

omit [HasFiniteBiproducts C] in
theorem boundedProjectiveChain_dual (d : AdditiveAdjoint C) (n : ℤ)
    {X : ProjectiveChain (C:=C)} (hX : boundedProjectiveChain X) :
    boundedProjectiveChain (d.projectiveDualChain n X) := by
  obtain ⟨a,b,h⟩ := hX
  refine ⟨n-b,n-a,fun i hi => ?_⟩
  change IsZero (d.projectiveDualObj (X.X (n-i)))
  rw [IsZero.iff_id_eq_zero,← d.projectiveAdjoint_id,
    (IsZero.iff_id_eq_zero _).mp (h (n-i) (by omega)),d.projectiveAdjoint_zero]

theorem projectiveEulerClass_poincare (d : AdditiveAdjoint C) {n : ℤ} (p : d.SymmetricPoincareComplex n) :
    orientationSign n • splitKZeroDual d (projectiveEulerClass p.chain)=projectiveEulerClass p.chain := by
  let e : HomotopyEquiv (d.projectiveDualChain n p.chain) p.chain :=
    ⟨p.structureData.chainMap d,p.homotopyInverse,p.formInv,p.invForm⟩
  rw [← projectiveEulerClass_dual d n p.bounded]
  exact projectiveEulerClass_homotopyEquiv (boundedProjectiveChain_dual d n p.bounded) p.bounded e

theorem projectiveEulerClass_poincareBoundary (d : AdditiveAdjoint C) {n : ℤ}
    (p : d.SymmetricPoincarePair n) :
    projectiveEulerClass (p.boundary d).chain=projectiveEulerClass p.chain+
      orientationSign (n-1) • splitKZeroDual d (projectiveEulerClass p.chain) := by
  let e : HomotopyEquiv (d.projectiveDualChain n p.chain) (homotopyCofiber p.inclusion) :=
    ⟨p.relativeForm,p.relativeInverse,p.relativeFormInv,p.relativeInvForm⟩
  have h := projectiveEulerClass_homotopyEquiv (boundedProjectiveChain_dual d n p.bounded)
    (homotopyCofiber_bounded p.inclusion p.boundaryBounded p.bounded) e
  rw [projectiveEulerClass_dual d n p.bounded,projectiveEulerClass_cofiber p.inclusion p.boundaryBounded p.bounded] at h
  have hs : orientationSign n = -orientationSign (n-1) := by
    simpa only [sub_add_cancel] using orientationSign_succ (n-1)
  rw [hs,neg_smul] at h
  change projectiveEulerClass p.boundaryChain=_
  have he := sub_eq_iff_eq_add.mp h.symm
  have h' := congrArg (fun a => orientationSign (n-1) • splitKZeroDual d (projectiveEulerClass p.chain)+a) he
  rw [← add_assoc,add_neg_cancel,zero_add] at h'
  rw [← h',add_comm]

end Cofiber

end Novikov.Banach
