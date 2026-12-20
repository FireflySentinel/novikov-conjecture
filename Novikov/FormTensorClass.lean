module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Novikov.FormTensorPoincare
public import Novikov.SymmetricLagrangianPair
public import Novikov.ProjectiveFiniteOrthogonalSum
public import Novikov.ProjectiveGeneralCylinder

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open scoped Classical

namespace Novikov.AdditiveAdjoint

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] (d : AdditiveAdjoint C)

theorem projectiveChain_finiteBiproducts : HasFiniteBiproducts (ProjectiveChain (C:=C)) := by
  have : HasFiniteProducts (ProjectiveChain (C:=C)) := ⟨fun _ => inferInstance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

attribute [local instance] projectiveChain_finiteBiproducts

def FormFrame.ofBiproduct (X : ProjectiveChain (C:=C)) {ι : Type} [Fintype ι] (degree : ι → ℤ) :
    FormFrame X (⨁ fun i => evenShiftChain X (degree i)) ι where
  degree := degree
  inclusion := biproduct.ι fun i => evenShiftChain X (degree i)
  projection := biproduct.π fun i => evenShiftChain X (degree i)
  inclusion_projection _ := biproduct.ι_π_self _ _
  orthogonal _ _ h := biproduct.ι_π_ne _ h
  total := biproduct.total

variable {X T : ProjectiveChain (C:=C)} {𝕜 : Type*} [Field 𝕜] [CategoryTheory.Linear 𝕜 (Karoubi C)] {N n m : ℤ}

omit [HasFiniteBiproducts C] in
theorem formPairing_monomial {ι : Type} [Fintype ι] (F : FormFrame X T ι) (B : MonomialForm 𝕜 F N)
    (s s' : ℤ) (h : s'=s+N) (p : GradedPairing d X s) (q : GradingIndex s') :
    formPairing d F N (pairedForm B.partner B.weight) s s' h p q =
      ∑ i, formTerm d F N (pairedForm B.partner B.weight) s s' h p q i (B.partner i) := by
  rw [formPairing_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hz (j : ι) (hj : j≠B.partner i) :
      formTerm d F N (pairedForm B.partner B.weight) s s' h p q i j = 0 := by
    unfold formTerm
    split
    · have hc : formCoefficient F (pairedForm B.partner B.weight) i j q.val.2 = 0 := by
        unfold formCoefficient pairedForm
        rw [ite_eq_right hj,zero_mul]
      rw [hc,zero_smul]
    · rfl
  exact Finset.sum_eq_single (B.partner i) (fun j _ hj => hz j hj) (fun hn => absurd (Finset.mem_univ _) hn)

section Blocks

variable {β : Type} [Fintype β] {τ : β → Type} [∀ b, Fintype (τ b)] (F : FormFrame X T (Σ b, τ b))

abbrev blockFrame (b : β) :
    FormFrame X (⨁ fun t : τ b => evenShiftChain X (F.degree ⟨b,t⟩)) (τ b) :=
  FormFrame.ofBiproduct X (fun t => F.degree ⟨b,t⟩)

def blockInclusion (b : β) : (⨁ fun t : τ b => evenShiftChain X (F.degree ⟨b,t⟩)) ⟶ T :=
  biproduct.desc fun t => F.inclusion ⟨b,t⟩

def blockProjection (b : β) : T ⟶ ⨁ fun t : τ b => evenShiftChain X (F.degree ⟨b,t⟩) :=
  biproduct.lift fun t => F.projection ⟨b,t⟩

theorem blockInclusion_projection (b : β) : blockInclusion F b ≫ blockProjection F b = 𝟙 _ := by
  apply biproduct.hom_ext'
  intro t
  apply biproduct.hom_ext
  intro t'
  simp only [blockInclusion,blockProjection,Category.assoc,biproduct.ι_desc_assoc,biproduct.lift_π,
    Category.comp_id]
  by_cases h : t=t'
  · subst h
    rw [F.inclusion_projection,biproduct.ι_π_self]
  · rw [F.orthogonal _ _ (fun e => h (eq_of_heq (Sigma.mk.inj e).2)),biproduct.ι_π_ne _ h]

theorem blockInclusion_projection_ne {b c : β} (hbc : b≠c) : blockInclusion F b ≫ blockProjection F c = 0 := by
  apply biproduct.hom_ext'
  intro t
  apply biproduct.hom_ext
  intro t'
  simp only [blockInclusion,blockProjection,Category.assoc,biproduct.ι_desc_assoc,biproduct.lift_π,
    comp_zero,zero_comp]
  exact F.orthogonal _ _ (fun e => hbc (Sigma.mk.inj e).1)

theorem sum_blockProjection_inclusion : ∑ b, blockProjection F b ≫ blockInclusion F b = 𝟙 T := by
  refine Eq.trans ?_ F.total
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun b _ => biproduct.lift_desc)

variable (B : ∀ b, MonomialForm 𝕜 (blockFrame F b) N)

def blockForm : MonomialForm 𝕜 F N where
  partner x := ⟨x.1,(B x.1).partner x.2⟩
  involutive x := by
    obtain ⟨b,t⟩ := x
    exact congrArg (Sigma.mk b) ((B b).involutive t)
  degree_add x := (B x.1).degree_add x.2
  weight x := (B x.1).weight x.2
  weight_ne x := (B x.1).weight_ne x.2
  weight_symm x := (B x.1).weight_symm x.2

theorem formPairing_blocks (s s' : ℤ) (h : s'=s+N) (p : GradedPairing d X s) :
    formPairing d F N (pairedForm (blockForm F B).partner (blockForm F B).weight) s s' h p =
      ∑ b, pushPairing d (blockInclusion F b) s'
        (formPairing d (blockFrame F b) N (pairedForm (B b).partner (B b).weight) s s' h p) := by
  funext q
  rw [formPairing_monomial d F (blockForm F B),Finset.sum_apply,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  change _ = projectiveAdjoint d ((blockInclusion F b).f q.val.1) ≫
    formPairing d (blockFrame F b) N (pairedForm (B b).partner (B b).weight) s s' h p q ≫
      (blockInclusion F b).f q.val.2
  rw [formPairing_monomial d (blockFrame F b) (B b),sum_comp,comp_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hi (u : τ b) (k : ℤ) : (blockFrame F b).incl u k ≫ (blockInclusion F b).f k = F.incl ⟨b,u⟩ k :=
    congrArg (fun g => g.f k) (biproduct.ι_desc (fun t => F.inclusion ⟨b,t⟩) u)
  unfold formTerm
  rw [dite_eq_left ((blockForm F B).degree_add ⟨b,t⟩),dite_eq_left ((B b).degree_add t)]
  have hc : formCoefficient F (pairedForm (blockForm F B).partner (blockForm F B).weight)
        ⟨b,t⟩ ((blockForm F B).partner ⟨b,t⟩) q.val.2 =
      formCoefficient (blockFrame F b) (pairedForm (B b).partner (B b).weight) t ((B b).partner t) q.val.2 := by
    unfold formCoefficient pairedForm
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rfl
  rw [hc,CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul]
  congr 1
  simp only [Category.assoc]
  rw [hi,←Category.assoc (projectiveAdjoint d ((blockInclusion F b).f q.val.1)),←projectiveAdjoint_comp,hi]
  rfl

variable (htr : ∀ (P Q : Karoubi C) (c : 𝕜) (f : projectiveDualObj d P ⟶ Q),
  pairingTranspose d (c • f) = c • pairingTranspose d f)

theorem monomialPoincare_blocks (h : m=n+N) (p : SymmetricPoincareComplex d n)
    (F : FormFrame p.chain T (Σ b, τ b)) (B : ∀ b, MonomialForm 𝕜 (blockFrame F b) N) :
    symmetricLClass d (monomialPoincare d htr h p F (blockForm F B)) =
      ∑ b, symmetricLClass d (monomialPoincare d htr h p (blockFrame F b) (B b)) := by
  obtain ⟨Q,f,g,hfg,hgf,hq,hQ⟩ := finiteOrthogonalSum_exists d
    (fun b => monomialPoincare d htr h p (blockFrame F b) (B b)) T (blockInclusion F) (blockProjection F)
    (blockInclusion_projection F) (fun _ _ hbc => blockInclusion_projection_ne F hbc) Finset.univ
  rw [←hQ]
  symm
  have hs : quasiSymmetricPush d f m (quasiOfSymmetric d Q.structureData) =
      quasiOfSymmetric d (monomialStructure d F htr (blockForm F B) h p.structureData) := by
    rw [hq]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact (formPairing_blocks d F B n m h p.structureData.leading).symm
    · funext s
      rw [Prod.snd_sum,Finset.sum_apply]
      exact (formPairing_blocks d F B (n+(s+1:ℕ)) (m+(s+1:ℕ)) (by omega) (p.structureData.higher s)).symm
  apply symmetricLClass_equivalent
  refine ⟨HomotopyEquiv.ofIso ⟨f,g,hfg,hgf.trans (sum_blockProjection_inclusion F)⟩,?_⟩
  have he : pushSymmetricStructure d f Q.structureData =
      monomialStructure d F htr (blockForm F B) h p.structureData := quasiOfSymmetric_injective d hs
  change structureHomotopic d (pushSymmetricStructure d f Q.structureData) _
  rw [he]
  exact structureHomotopic_refl d _

end Blocks

variable (htr : ∀ (P Q : Karoubi C) (c : 𝕜) (f : projectiveDualObj d P ⟶ Q),
  pairingTranspose d (c • f) = c • pairingTranspose d f)

theorem monomialPoincare_single (h : m=n+N) (p : SymmetricPoincareComplex d n)
    (F : FormFrame p.chain T Unit) (B : MonomialForm 𝕜 F N) (k : ℤ) (hk : Even k) (hF : F.degree ()=k)
    (ε : ℤ) (hε : ε=1 ∨ ε = -1) (hw : B.weight ()=ε) :
    symmetricLClass d (monomialPoincare d htr h p F B) =
      ε • symmetricLClass d (evenShiftPoincareTo d p k hk (n':=m) (by
        have h₁ := B.degree_add ()
        have h₂ : B.partner ()=() := rfl
        rw [h₂] at h₁
        omega)) := by
  subst hF
  have hN : F.degree ()+F.degree ()=N := by
    have h₁ := B.degree_add ()
    have h₂ : B.partner ()=() := rfl
    rwa [h₂] at h₁
  have hm : m=n+2*F.degree () := by omega
  have hpair (s s' : ℤ) (hs : s'=s+N) (hs' : s'=s+2*F.degree ()) (φ : GradedPairing d p.chain s) :
      formPairing d F N (pairedForm B.partner B.weight) s s' hs φ =
        ε • pushPairing d (F.inclusion ()) s' (shiftedPairingTo d p.chain s s' (F.degree ()) hs' φ) := by
    funext q
    rw [formPairing_monomial d F B,Fintype.sum_unique]
    change formTerm d F N (pairedForm B.partner B.weight) s s' hs φ q () () =
      ε • (projectiveAdjoint d (F.incl () q.val.1) ≫
        φ ⟨(q.val.1-F.degree (),q.val.2-F.degree ()),by have hq := q.property; dsimp; omega⟩ ≫
          F.incl () q.val.2)
    unfold formTerm
    rw [dite_eq_left hN]
    have hc : formCoefficient F (pairedForm B.partner B.weight) () () q.val.2 = (ε:𝕜) := by
      unfold formCoefficient pairedForm
      have h₂ : B.partner ()=() := rfl
      rw [ite_eq_left h₂.symm,hw,orientationSign_even _ (hk.mul_right _),Int.cast_one,mul_one]
    rw [hc,Int.cast_smul_eq_zsmul]
  have hs : quasiOfSymmetric d (monomialStructure d F htr B h p.structureData) =
      ε • quasiSymmetricPush d (F.inclusion ()) m
        (quasiOfSymmetric d (evenShiftStructureTo d p.structureData (F.degree ()) hk hm)) := by
    apply Prod.ext
    · exact hpair n m h hm p.structureData.leading
    · funext s
      exact hpair (n+(s+1:ℕ)) (m+(s+1:ℕ)) (by omega) (by omega) (p.structureData.higher s)
  have ht : F.projection () ≫ F.inclusion () = 𝟙 T :=
    (Fintype.sum_unique (fun i => F.projection i ≫ F.inclusion i)).symm.trans F.total
  let e : HomotopyEquiv (evenShiftChain p.chain (F.degree ())) T :=
    HomotopyEquiv.ofIso ⟨F.inclusion (),F.projection (),F.inclusion_projection (),ht⟩
  let E := evenShiftPoincareTo d p (F.degree ()) hk hm
  rcases hε with rfl | rfl
  · rw [one_smul]
    symm
    apply symmetricLClass_equivalent
    refine ⟨e,?_⟩
    have he : pushSymmetricStructure d (F.inclusion ()) E.structureData =
        monomialStructure d F htr B h p.structureData :=
      quasiOfSymmetric_injective d (hs.trans (one_zsmul _)).symm
    change structureHomotopic d (pushSymmetricStructure d (F.inclusion ()) E.structureData) _
    rw [he]
    exact structureHomotopic_refl d _
  · rw [neg_one_zsmul,←negativeSymmetricComplex_class]
    symm
    apply symmetricLClass_equivalent
    refine ⟨e,?_⟩
    have he : pushSymmetricStructure d (F.inclusion ()) (negativeSymmetricComplex d E).structureData =
        monomialStructure d F htr B h p.structureData := by
      apply quasiOfSymmetric_injective d
      refine Eq.trans ?_ (hs.trans (neg_one_zsmul _)).symm
      change quasiSymmetricPush d (F.inclusion ()) m
        (quasiOfSymmetric d (negativeSymmetricStructure d E.structureData)) =
          -quasiSymmetricPush d (F.inclusion ()) m (quasiOfSymmetric d E.structureData)
      rw [←map_neg]
      rfl
    change structureHomotopic d
      (pushSymmetricStructure d (F.inclusion ()) (negativeSymmetricComplex d E).structureData) _
    rw [he]
    exact structureHomotopic_refl d _

def shiftedDualIso (X : ProjectiveChain (C:=C)) (n m a b : ℤ) (h : m=n+(a+b)) :
    projectiveDualChain d (m+1) (evenShiftChain X a) ≅
      degreeShiftUp (evenShiftChain (projectiveDualChain d n X) b) := by
  have hi (i : ℤ) : m+1-i-a = n-(i-1-b) := by omega
  let c (i : ℤ) : ℤ := orientationSign (m+1-i+1)*orientationSign (a*(i-1-b))
  have hc (i : ℤ) : c i*c i = 1 := by
    change (orientationSign _*orientationSign _)*(orientationSign _*orientationSign _) = 1
    rw [mul_mul_mul_comm,orientationSign_mul_self,orientationSign_mul_self,one_mul]
  have ho (i : ℤ) : projectiveDualObj d (X.X (m+1-i-a)) = projectiveDualObj d (X.X (n-(i-1-b))) :=
    congrArg (fun t => projectiveDualObj d (X.X t)) (hi i)
  refine HomologicalComplex.Hom.isoOfComponents (fun i => {
    hom := c i • eqToHom (ho i)
    inv := c i • eqToHom (ho i).symm
    hom_inv_id := by
      have e : (c i • eqToHom (ho i)) ≫ (c i • eqToHom (ho i).symm) = 𝟙 _ := by
        rw [zsmul_comp,comp_zsmul,smul_smul,hc,one_smul,eqToHom_trans,eqToHom_refl]
      exact e
    inv_hom_id := by
      have e : (c i • eqToHom (ho i).symm) ≫ (c i • eqToHom (ho i)) = 𝟙 _ := by
        rw [zsmul_comp,comp_zsmul,smul_smul,hc,one_smul,eqToHom_trans,eqToHom_refl]
      exact e }) (fun i j hij => ?_)
  change j+1=i at hij
  subst hij
  change (c (j+1) • eqToHom (ho (j+1))) ≫
      (-(orientationSign (n-(j+1-1-b)+1) • projectiveAdjoint d (X.d (n-(j-1-b)) (n-(j+1-1-b))))) =
    (orientationSign (m+1-(j+1)+1) • projectiveAdjoint d (X.d (m+1-j-a) (m+1-(j+1)-a))) ≫
      (c j • eqToHom (ho j))
  rw [comp_neg,zsmul_comp,comp_zsmul,zsmul_comp,comp_zsmul,smul_smul,smul_smul,
    eqToHom_adjoint_d d X (hi (j+1)) (hi j),←neg_smul]
  congr 1
  have hneg (x : ℤ) : -orientationSign x = orientationSign (x+1) := by
    unfold orientationSign
    by_cases hx : Even x <;> simp [hx]
  change -((orientationSign (m+1-(j+1)+1)*orientationSign (a*(j+1-1-b)))*
      orientationSign (n-(j+1-1-b)+1)) =
    orientationSign (m+1-(j+1)+1)*(orientationSign (m+1-j+1)*orientationSign (a*(j-1-b)))
  rw [←orientationSign_add,←orientationSign_add,hneg,←orientationSign_add,←orientationSign_add]
  congr 1
  subst h
  ring

theorem monomialPoincare_pair (h : m=n+N) (p : SymmetricPoincareComplex d n)
    (F : FormFrame p.chain T Bool) (B : MonomialForm 𝕜 F N) (hσ : ∀ i, B.partner i = !i)
    (hw : B.weight false=1) :
    symmetricLClass d (monomialPoincare d htr h p F B) = 0 := by
  let a := F.degree false
  let b := F.degree true
  have hab : a+b=N := by
    have h₁ := B.degree_add false
    rwa [hσ] at h₁
  have htot : F.projection true ≫ F.inclusion true + F.projection false ≫ F.inclusion false = 𝟙 T :=
    (Fintype.sum_bool (fun i => F.projection i ≫ F.inclusion i)).symm.trans F.total
  let S : DegreewiseSplit (F.inclusion true) (F.projection false) := {
    retract i := (F.projection true).f i
    sectionHom i := (F.inclusion false).f i
    inclusion_retract i := congrArg (fun g => g.f i) (F.inclusion_projection true)
    section_projection i := congrArg (fun g => g.f i) (F.inclusion_projection false)
    inclusion_projection i := congrArg (fun g => g.f i) (F.orthogonal true false (by decide))
    section_retract i := congrArg (fun g => g.f i) (F.orthogonal false true (by decide))
    split_identity i := congrArg (fun g => g.f i) htot }
  have hzero (i j : Bool) (hij : i≠j) (k l : ℤ) (e : k=l) :
      F.incl i k ≫ (F.projection j).f k = 0 :=
    congrArg (fun g => g.f k) (F.orthogonal i j hij)
  have hone (i : Bool) (k : ℤ) : F.incl i k ≫ (F.projection i).f k = 𝟙 _ :=
    congrArg (fun g => g.f k) (F.inclusion_projection i)
  have hterm (s s' : ℤ) (hs : s'=s+N) (φ : GradedPairing d p.chain s) (q : GradingIndex s') (x y j : Bool)
      (hxy : x=false ∧ y=j → False) :
      projectiveAdjoint d ((F.projection false).f q.val.1) ≫
        formTerm d F N (pairedForm B.partner B.weight) s s' hs φ q x y ≫ (F.projection j).f q.val.2 = 0 := by
    unfold formTerm
    split
    · rw [CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul]
      refine (congrArg (formCoefficient F (pairedForm B.partner B.weight) x y q.val.2 • ·) ?_).trans
        (smul_zero _)
      simp only [Category.assoc]
      by_cases hx : x=false
      · have hy : y≠j := fun e => hxy ⟨hx,e⟩
        rw [hzero y j hy q.val.2 q.val.2 rfl,comp_zero,comp_zero,comp_zero]
      · have hz {U V W : Karoubi C} (g : U ⟶ V) (hg : g=0) (r : projectiveDualObj d U ⟶ W) :
            projectiveAdjoint d g ≫ r = 0 := by
          subst hg
          rw [show projectiveAdjoint d (0 : U ⟶ V) = 0 from map_zero (projectiveAdjointHom d _ _),zero_comp]
        rw [←Category.assoc (projectiveAdjoint d ((F.projection false).f q.val.1)),←projectiveAdjoint_comp]
        exact hz _ (hzero x false hx q.val.1 q.val.1 rfl) _
    · rw [zero_comp,comp_zero]
  have hpush (s s' : ℤ) (hs : s'=s+N) (φ : GradedPairing d p.chain s) :
      pushPairing d (F.projection false) s'
        (formPairing d F N (pairedForm B.partner B.weight) s s' hs φ) = 0 := by
    funext q
    change projectiveAdjoint d ((F.projection false).f q.val.1) ≫
      formPairing d F N (pairedForm B.partner B.weight) s s' hs φ q ≫ (F.projection false).f q.val.2 = 0
    rw [formPairing_monomial d F B,sum_comp,comp_sum]
    apply Finset.sum_eq_zero
    intro x _
    apply hterm
    rintro ⟨rfl,e⟩
    rw [hσ] at e
    exact Bool.noConfusion e
  let E : HomotopyEquiv (projectiveDualChain d n p.chain) p.chain := {
    hom := p.structureData.chainMap d
    inv := p.homotopyInverse
    homotopyHomInvId := p.formInv
    homotopyInvHomId := p.invForm }
  let E' : HomotopyEquiv (evenShiftChain (projectiveDualChain d n p.chain) b) (evenShiftChain p.chain b) := {
    hom := evenShiftMap E.hom b
    inv := evenShiftMap E.inv b
    homotopyHomInvId := evenShiftHomotopy E.homotopyHomInvId b
    homotopyInvHomId := evenShiftHomotopy E.homotopyInvHomId b }
  let t := (HomotopyEquiv.ofIso (shiftedDualIso d p.chain n m a b (by omega))).trans
    (degreeShiftUpHomotopyEquiv E')
  refine symmetricLClass_lagrangian d (monomialPoincare d htr h p F B) (n:=m+1) (by omega)
    (q:=F.projection false) (g:=F.inclusion true) S
    (evenShiftChain_bounded p.bounded a) (hpush n m h p.structureData.leading)
    (fun s => hpush (n+(s+1:ℕ)) (m+(s+1:ℕ)) (by omega) (p.structureData.higher s)) t ?_
  intro i k hk
  obtain ⟨kv,hkv⟩ := k
  dsimp at hk
  subst hk
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change ((orientationSign (m+1-i+1)*orientationSign (a*(i-1-b))) • eqToHom (congrArg
        (fun z => projectiveDualObj d (p.chain.X z)) (show m+1-i-a=n-(i-1-b) by omega))) ≫
      p.structureData.leading ⟨(n-(i-1-b),i-1-b),by dsimp; omega⟩ =
    orientationSign (m+1-i+1) • (projectiveAdjoint d ((F.projection false).f (m+1-i)) ≫
      formPairing d F N (pairedForm B.partner B.weight) n m h p.structureData.leading
        ⟨(m+1-i,i-1),hkv⟩ ≫ (F.projection true).f (i-1))
  have hmain : projectiveAdjoint d ((F.projection false).f (m+1-i)) ≫
      formPairing d F N (pairedForm B.partner B.weight) n m h p.structureData.leading
        ⟨(m+1-i,i-1),hkv⟩ ≫ (F.projection true).f (i-1) =
      orientationSign (a*(i-1-b)) • p.structureData.leading
        ⟨(m+1-i-a,i-1-b),by dsimp; omega⟩ := by
    rw [formPairing_monomial d F B,Fintype.sum_bool,add_comp,comp_add]
    rw [hterm n m h p.structureData.leading ⟨(m+1-i,i-1),hkv⟩ true (B.partner true) true
      (fun e => Bool.noConfusion e.1),zero_add,hσ]
    unfold formTerm
    have hd : F.degree false+F.degree (!false)=N := hab
    rw [dite_eq_left hd]
    have hcoef : formCoefficient F (pairedForm B.partner B.weight) false (!false) (i-1) =
        (orientationSign (a*(i-1-b)) : 𝕜) := by
      unfold formCoefficient pairedForm
      rw [ite_eq_left (hσ false).symm,hw,one_mul]
      rfl
    change projectiveAdjoint d ((F.projection false).f (m+1-i)) ≫
      (formCoefficient F (pairedForm B.partner B.weight) false (!false) (i-1) •
        (projectiveAdjoint d (F.incl false (m+1-i)) ≫
          p.structureData.leading ⟨(m+1-i-a,i-1-b),by dsimp; omega⟩ ≫ F.incl true (i-1))) ≫
        (F.projection true).f (i-1) = _
    rw [hcoef,CategoryTheory.Linear.smul_comp,CategoryTheory.Linear.comp_smul,Int.cast_smul_eq_zsmul]
    simp only [Category.assoc]
    erw [hone true,Category.comp_id,
      ←Category.assoc (projectiveAdjoint d ((F.projection false).f (m+1-i))),←projectiveAdjoint_comp,
      hone false,projectiveAdjoint_id,Category.id_comp]
    rfl
  rw [hmain]
  refine (zsmul_comp _ _ _).trans ((mul_smul _ _ _).trans ?_)
  exact congrArg (fun w => orientationSign (m+1-i+1) • orientationSign (a*(i-1-b)) • w)
    (pairing_eqToHom d p.structureData.leading (show m+1-i-a=n-(i-1-b) by omega) (by omega)).symm

end Novikov.AdditiveAdjoint
