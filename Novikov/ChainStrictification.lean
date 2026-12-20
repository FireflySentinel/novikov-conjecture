module

public import Novikov.MatrixCoverDualComplex
public import Novikov.ReverseChainLift
public import Novikov.GroupRingFiniteDomination
public import Novikov.SurgerySplitConeMaps
public import Novikov.SurgeryConeChange
public import Novikov.MapExtend
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex

namespace Novikov

universe u v

section IdentityCone

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasBinaryBiproducts V] (K L : ChainComplex V ℕ)

def identityConeHomotopyComponent (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    (homotopyCofiber (𝟙 K)).X i ⟶ (homotopyCofiber (𝟙 K)).X j :=
  homotopyCofiber.sndX (𝟙 K) i ≫ homotopyCofiber.inlX (𝟙 K) i j hij

theorem identityCone_nullHomotopicMap :
    Homotopy.nullHomotopicMap' (identityConeHomotopyComponent K) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext q
  cases q with
  | zero =>
    have h10 : (ComplexShape.down ℕ).Rel 1 0 := by simp
    have h0 : ∀ l : ℕ, ¬(ComplexShape.down ℕ).Rel 0 l := by
      intro l h
      change l+1=0 at h
      omega
    rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left h10 h0]
    change (homotopyCofiber.sndX (𝟙 K) 0 ≫ homotopyCofiber.inlX (𝟙 K) 0 1 h10) ≫
      homotopyCofiber.d (𝟙 K) 1 0 = 𝟙 _
    have hn : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := h0 _
    apply homotopyCofiber.ext_from_X' (𝟙 K) 0 hn
    rw [Category.assoc,homotopyCofiber.inrX_sndX_assoc,homotopyCofiber.inlX_d' (𝟙 K) 1 0 h10 hn,
      HomologicalComplex.id_f,Category.id_comp]
    exact (Category.comp_id _).symm
  | succ q =>
    have h1 : (ComplexShape.down ℕ).Rel (q+1) q := by simp
    have h2 : (ComplexShape.down ℕ).Rel (q+2) (q+1) := by simp
    rw [Homotopy.nullHomotopicMap'_f h2 h1]
    change homotopyCofiber.d (𝟙 K) (q+1) q ≫
          (homotopyCofiber.sndX (𝟙 K) q ≫ homotopyCofiber.inlX (𝟙 K) q (q+1) h1) +
        (homotopyCofiber.sndX (𝟙 K) (q+1) ≫ homotopyCofiber.inlX (𝟙 K) (q+1) (q+2) h2) ≫
          homotopyCofiber.d (𝟙 K) (q+2) (q+1) = 𝟙 _
    rw [← Category.assoc (homotopyCofiber.d (𝟙 K) (q+1) q),homotopyCofiber.d_sndX (𝟙 K) (q+1) q h1]
    apply homotopyCofiber.ext_from_X (𝟙 K) q (q+1) h1
    · simp only [HomologicalComplex.id_f,comp_add,add_comp,Category.assoc,
        Category.comp_id,homotopyCofiber.inlX_fstX_assoc,homotopyCofiber.inlX_sndX_assoc,zero_comp,
        add_zero]
    · simp only [HomologicalComplex.id_f,comp_add,add_comp,Category.assoc,
        Category.comp_id,homotopyCofiber.inrX_fstX_assoc,homotopyCofiber.inrX_sndX_assoc,zero_comp,
        zero_add]
      rw [homotopyCofiber.inlX_d (𝟙 K) (q+2) (q+1) q h2 h1,HomologicalComplex.id_f,Category.id_comp]
      simp only [add_neg_cancel_left]

def identityConeNullHomotopy : Homotopy (𝟙 (homotopyCofiber (𝟙 K))) 0 :=
  (Homotopy.ofEq (identityCone_nullHomotopicMap K).symm).trans (Homotopy.nullHomotopy' _)

def addIdentityConeEquiv : HomotopyEquiv L (L ⊞ homotopyCofiber (𝟙 K)) where
  hom := biprod.inl
  inv := biprod.fst
  homotopyHomInvId := Homotopy.ofEq biprod.inl_fst
  homotopyInvHomId := by
    have h : Homotopy (biprod.snd ≫ biprod.inr :
        L ⊞ homotopyCofiber (𝟙 K) ⟶ L ⊞ homotopyCofiber (𝟙 K)) 0 :=
      (Homotopy.ofEq (by rw [Category.id_comp])).trans
        ((((identityConeNullHomotopy K).compRight biprod.inr).compLeft biprod.snd).trans
          (Homotopy.ofEq (by rw [zero_comp,comp_zero])))
    exact (Homotopy.ofEq (add_zero _).symm).trans
      (((Homotopy.refl _).add h.symm).trans (Homotopy.ofEq biprod.total))

end IdentityCone

section Strict

variable {V : Type u} [Category.{v} V] [Preadditive V]

theorem exists_strict_homotopic {A B T : ChainComplex V ℕ} (i : A ⟶ B) (r : ∀ q, B.X q ⟶ A.X q)
    (hr : ∀ q, i.f q ≫ r q = 𝟙 _) (u : B ⟶ T) (v : A ⟶ T) (H : Homotopy (i ≫ u) v) :
    ∃ u' : B ⟶ T, i ≫ u' = v ∧ Nonempty (Homotopy u' u) := by
  let h : ∀ p q, (ComplexShape.down ℕ).Rel q p → (B.X p ⟶ T.X q) := fun p q _ => r p ≫ H.hom p q
  let N := Homotopy.nullHomotopicMap' h
  refine ⟨u-N,?_,⟨?_⟩⟩
  · have e : i ≫ N = i ≫ u - v := by
      have e1 : (fun p q (hpq : (ComplexShape.down ℕ).Rel q p) => i.f p ≫ h p q hpq) =
          fun p q _ => H.hom p q := by
        funext p q hpq
        change i.f p ≫ r p ≫ H.hom p q = H.hom p q
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun k => k ≫ H.hom p q) (hr p)).trans (Category.id_comp _))
      have e2 : Homotopy.nullHomotopicMap' (fun p q (_ : (ComplexShape.down ℕ).Rel q p) => H.hom p q) =
          Homotopy.nullHomotopicMap H.hom := by
        unfold Homotopy.nullHomotopicMap'
        congr 1
        funext p q
        split_ifs with hpq
        · rfl
        · exact (H.zero p q hpq).symm
      rw [Homotopy.comp_nullHomotopicMap',e1,e2]
      apply HomologicalComplex.Hom.ext
      funext n
      have hn := H.comm n
      change dNext n H.hom + prevD n H.hom = (i ≫ u).f n - v.f n
      rw [hn]
      abel
    rw [comp_sub,e]
    abel
  · exact (Homotopy.equivSubZero.symm
      ((Homotopy.ofEq (sub_sub_cancel u N)).trans (Homotopy.nullHomotopy' h))).symm

def degreewiseSplitChangeLeft {X X' E Y : ChainComplex V ℤ} {f : X ⟶ E} {g : E ⟶ Y}
    (s : DegreewiseSplit f g) (e : X' ≅ X) : DegreewiseSplit (e.hom ≫ f) g where
  retract i := s.retract i ≫ e.inv.f i
  sectionHom i := s.sectionHom i
  inclusion_retract i := by
    have h : e.hom.f i ≫ e.inv.f i = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f,e.hom_inv_id,HomologicalComplex.id_f]
    change (e.hom.f i ≫ f.f i) ≫ s.retract i ≫ e.inv.f i = 𝟙 _
    rw [Category.assoc,← Category.assoc (f.f i),s.inclusion_retract,Category.id_comp,h]
  section_projection i := s.section_projection i
  inclusion_projection i := by
    change (e.hom.f i ≫ f.f i) ≫ g.f i = 0
    rw [Category.assoc,s.inclusion_projection,comp_zero]
  section_retract i := by
    rw [← Category.assoc,s.section_retract,zero_comp]
  split_identity i := by
    have h : e.inv.f i ≫ e.hom.f i = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f,e.inv_hom_id,HomologicalComplex.id_f]
    change (s.retract i ≫ e.inv.f i) ≫ e.hom.f i ≫ f.f i + g.f i ≫ s.sectionHom i = 𝟙 _
    rw [Category.assoc,← Category.assoc (e.inv.f i),h,Category.id_comp,s.split_identity]

end Strict

section ExtendSplit

variable {V : Type u} [Category.{v} V] [Abelian V]

theorem extendDegreewiseSplit_exists {A B : ChainComplex V ℕ} (f : A ⟶ B) (r : ∀ q, B.X q ⟶ A.X q)
    (hr : ∀ q, f.f q ≫ r q = 𝟙 _) :
    Nonempty (DegreewiseSplit (extendMap f naturalChainEmbedding)
      (extendMap (cokernel.π f) naturalChainEmbedding)) := by
  let j := naturalChainEmbedding
  let π := cokernel.π f
  let f' := extendMap f j
  let π' := extendMap π j
  have split (p : ℤ) : ∃ a : _ ⟶ _, ∃ s : _ ⟶ _,
      f'.f p ≫ a = 𝟙 _ ∧ s ≫ π'.f p = 𝟙 _ ∧ f'.f p ≫ π'.f p = 0 ∧
      s ≫ a = 0 ∧ a ≫ f'.f p + π'.f p ≫ s = 𝟙 _ := by
    by_cases hp : 0 ≤ p
    · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hp
      have hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) (HomologicalComplex.eval V (.down ℕ) q)
      have hz : f.f q ≫ (𝟙 (B.X q) - r q ≫ f.f q) = 0 := by
        rw [comp_sub,← Category.assoc,hr,Category.comp_id,Category.id_comp,sub_self]
      obtain ⟨σ,hσ⟩ := CokernelCofork.IsColimit.desc' hc (𝟙 (B.X q) - r q ≫ f.f q) hz
      have hs : π.f q ≫ σ = 𝟙 (B.X q) - r q ≫ f.f q := hσ
      have h0 : f.f q ≫ π.f q = 0 := by
        rw [← HomologicalComplex.comp_f,cokernel.condition,HomologicalComplex.zero_f]
      have : Epi (π.f q) := inferInstanceAs (Epi ((cokernel.π f).f q))
      have hsπ : σ ≫ π.f q = 𝟙 _ := by
        apply (cancel_epi (π.f q)).mp
        rw [← Category.assoc,hs,sub_comp,Category.id_comp,Category.assoc,h0,comp_zero,sub_zero]
        exact (Category.comp_id _).symm
      have hsr : σ ≫ r q = 0 := by
        apply (cancel_epi (π.f q)).mp
        rw [← Category.assoc,hs,sub_comp,Category.id_comp,Category.assoc,hr,Category.comp_id,sub_self,
          comp_zero]
      let eA := A.extendXIso j (naturalChainEmbedding_apply q)
      let eB := B.extendXIso j (naturalChainEmbedding_apply q)
      let eQ := (cokernel f).extendXIso j (naturalChainEmbedding_apply q)
      have hi : f'.f q = eA.hom ≫ f.f q ≫ eB.inv := extendMap_f _ _ (naturalChainEmbedding_apply q)
      have hπ : π'.f q = eB.hom ≫ π.f q ≫ eQ.inv := extendMap_f _ _ (naturalChainEmbedding_apply q)
      refine ⟨eB.hom ≫ r q ≫ eA.inv,eQ.hom ≫ σ ≫ eB.inv,?_⟩
      rw [hi,hπ]
      refine ⟨?_,?_,?_,?_,?_⟩
      · simp only [Category.assoc,Iso.inv_hom_id_assoc]
        rw [reassoc_of% (hr q),Iso.hom_inv_id]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc]
        rw [reassoc_of% hsπ,Iso.hom_inv_id]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc]
        rw [reassoc_of% h0,zero_comp,comp_zero]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc]
        rw [reassoc_of% hsr,zero_comp,comp_zero]
      · simp only [Category.assoc,Iso.inv_hom_id_assoc]
        rw [← comp_add,← Category.assoc (r q),← Category.assoc (π.f q),← add_comp,hs,add_sub_cancel,
          Category.id_comp,Iso.hom_inv_id]
    · have h (q : ℕ) : j.f q ≠ p := by rw [naturalChainEmbedding_apply]; omega
      refine ⟨0,0,?_,?_,?_,?_,?_⟩
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
      · rw [zero_comp]
      · exact (isZero_extend_X _ j p h).eq_of_src _ _
  choose a s e₁ e₂ e₃ e₄ e₅ using split
  exact ⟨⟨a,s,e₁,e₂,e₃,e₄,e₅⟩⟩

end ExtendSplit

section Reverse

variable {V : Type u} [Category.{v} V] [Preadditive V]

def restrictionHomotopy {X Y : ChainComplex V ℤ} {f g : X ⟶ Y} (h : Homotopy f g) (N : ℤ) :
    Homotopy (restrictionMap f (reverseChainEmbedding N)) (restrictionMap g (reverseChainEmbedding N)) where
  hom i j := h.hom (N-i) (N-j)
  zero i j hij := h.zero _ _ (by
    intro hh
    apply hij
    change N-i+1=N-j at hh
    change j+1=i
    omega)
  comm i := by
    have h1 : (ComplexShape.up ℤ).Rel i (i+1) := rfl
    have h2 : (ComplexShape.up ℤ).Rel (i-1) i := by simp
    have h3 : (ComplexShape.down ℤ).Rel (N-i) (N-(i+1)) := by
      change N-(i+1)+1=N-i
      ring
    have h4 : (ComplexShape.down ℤ).Rel (N-(i-1)) (N-i) := by
      change N-i+1=N-(i-1)
      ring
    have hc := h.comm (N-i)
    rw [dNext_eq _ h3,prevD_eq _ h4] at hc
    let k : ∀ a b, (X.restriction (reverseChainEmbedding N)).X a ⟶
        (Y.restriction (reverseChainEmbedding N)).X b := fun a b => h.hom (N-a) (N-b)
    have e1 : dNext i k = X.d (N-i) (N-(i+1)) ≫ h.hom (N-(i+1)) (N-i) := dNext_eq k h1
    have e2 : prevD i k = h.hom (N-i) (N-(i-1)) ≫ Y.d (N-(i-1)) (N-i) := prevD_eq k h2
    change f.f (N-i) = dNext i k + prevD i k + (restrictionMap g (reverseChainEmbedding N)).f i
    rw [e1,e2]
    exact hc

def reverseExtendComponent [HasZeroObject V] (Z : ChainComplex V ℕ) (N p : ℤ) :
    (Z.extend naturalChainEmbedding).X (N-p) ≅ (Z.extend (ComplexShape.embeddingUpIntLE N)).X p := by
  classical
  exact if h : ∃ q : ℕ, (ComplexShape.embeddingUpIntLE N).f q=p then
    Z.extendXIso naturalChainEmbedding (i:=h.choose) (i':=N-p) (by
      have hc := h.choose_spec
      change N-(h.choose:ℤ)=p at hc
      change (h.choose:ℤ)=N-p
      omega) ≪≫ (Z.extendXIso (ComplexShape.embeddingUpIntLE N) h.choose_spec).symm
  else
    (Z.isZero_extend_X naturalChainEmbedding (N-p) (fun q hq => h ⟨q,by
      change (q:ℤ)=N-p at hq
      change N-(q:ℤ)=p
      omega⟩)).iso
    (Z.isZero_extend_X (ComplexShape.embeddingUpIntLE N) p (fun q hq => h ⟨q,hq⟩))

theorem reverseExtendComponent_eq [HasZeroObject V] (Z : ChainComplex V ℕ) (N p : ℤ) (q : ℕ)
    (hq : (ComplexShape.embeddingUpIntLE N).f q=p) (hq' : naturalChainEmbedding.f q=N-p) :
    reverseExtendComponent Z N p =
      Z.extendXIso naturalChainEmbedding hq' ≪≫ (Z.extendXIso (ComplexShape.embeddingUpIntLE N) hq).symm := by
  classical
  have h : ∃ q : ℕ, (ComplexShape.embeddingUpIntLE N).f q=p := ⟨q,hq⟩
  have he : h.choose=q := (ComplexShape.embeddingUpIntLE N).injective_f (h.choose_spec.trans hq.symm)
  have aux (r : ℕ) (h1 : (ComplexShape.embeddingUpIntLE N).f r=p) (h2 : naturalChainEmbedding.f r=N-p)
      (hr : r=q) : Z.extendXIso naturalChainEmbedding h2 ≪≫
        (Z.extendXIso (ComplexShape.embeddingUpIntLE N) h1).symm =
      Z.extendXIso naturalChainEmbedding hq' ≪≫
        (Z.extendXIso (ComplexShape.embeddingUpIntLE N) hq).symm := by
    subst r
    rfl
  unfold reverseExtendComponent
  rw [dite_eq_left h]
  exact aux h.choose h.choose_spec _ he

def reverseExtendIso [HasZeroObject V] (Z : ChainComplex V ℕ) (N : ℤ) :
    (Z.extend naturalChainEmbedding).restriction (reverseChainEmbedding N) ≅
      Z.extend (ComplexShape.embeddingUpIntLE N) :=
  HomologicalComplex.Hom.isoOfComponents (reverseExtendComponent Z N) (by
    intro i j hij
    change i+1=j at hij
    by_cases hj : ∃ q : ℕ, (ComplexShape.embeddingUpIntLE N).f q=j
    · obtain ⟨q,hq⟩ := hj
      have hq0 : N-(q:ℤ)=j := hq
      have hi : (ComplexShape.embeddingUpIntLE N).f (q+1)=i := by
        change N-((q+1:ℕ):ℤ)=i
        push_cast
        omega
      have hi' : naturalChainEmbedding.f (q+1)=N-i := by
        change ((q+1:ℕ):ℤ)=N-i
        push_cast
        omega
      have hj' : naturalChainEmbedding.f q=N-j := by
        change (q:ℤ)=N-j
        omega
      rw [reverseExtendComponent_eq Z N i (q+1) hi hi',reverseExtendComponent_eq Z N j q hq hj']
      change _ ≫ (Z.extend (ComplexShape.embeddingUpIntLE N)).d i j =
        (Z.extend naturalChainEmbedding).d (N-i) (N-j) ≫ _
      rw [HomologicalComplex.extend_d_eq _ _ hi hq,HomologicalComplex.extend_d_eq _ _ hi' hj']
      simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc]
    · exact (Z.isZero_extend_X (ComplexShape.embeddingUpIntLE N) j (fun q hq => hj ⟨q,hq⟩)).eq_of_tgt _ _)

end Reverse

section QuasiIso

variable {D : Type u} [Category.{v} D] [Abelian D]

theorem quasiIso_of_homotopyEq {K L : CochainComplex D ℤ} {f g : K ⟶ L} (h : Homotopy f g)
    (hg : QuasiIso g) : QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap,h.homologyMap_eq i,← quasiIsoAt_iff_isIso_homologyMap]
  infer_instance

theorem quasiIso_restriction_of_homotopyEquivalence {A B : ChainComplex D ℤ} (f : A ⟶ B)
    (hf : HomologicalComplex.homotopyEquivalences _ _ f) (N : ℤ) :
    QuasiIso (restrictionMap f (reverseChainEmbedding N)) := by
  obtain ⟨e,rfl⟩ := hf
  exact _root_.homotopyEquivalences_le_quasiIso D (ComplexShape.up ℤ) _
    ⟨{ hom := restrictionMap e.hom (reverseChainEmbedding N)
       inv := restrictionMap e.inv (reverseChainEmbedding N)
       homotopyHomInvId := restrictionHomotopy e.homotopyHomInvId N
       homotopyInvHomId := restrictionHomotopy e.homotopyInvHomId N },rfl⟩

theorem homotopyEquivalences_of_quasiIso_reverse {A B : ChainComplex D ℤ} (f : A ⟶ B) (N : ℤ)
    (hA : ∀ i, Projective (A.X i)) (hB : ∀ i, Projective (B.X i))
    (hA0 : ∀ i, i<0 → IsZero (A.X i)) (hB0 : ∀ i, i<0 → IsZero (B.X i))
    (hf : QuasiIso (restrictionMap f (reverseChainEmbedding N))) :
    HomologicalComplex.homotopyEquivalences _ _ f := by
  let e := reverseChainEmbedding N
  let RA : CochainComplex D ℤ := A.restriction e
  let RB : CochainComplex D ℤ := B.restriction e
  let Rf : RA ⟶ RB := restrictionMap f e
  have pA (p : ℤ) : Projective (RA.X p) := hA (N-p)
  have pB (p : ℤ) : Projective (RB.X p) := hB (N-p)
  have bA : RA.IsStrictlyLE N := (CochainComplex.isStrictlyLE_iff RA N).mpr
    (fun p hp => hA0 (N-p) (by omega))
  have bB : RB.IsStrictlyLE N := (CochainComplex.isStrictlyLE_iff RB N).mpr
    (fun p hp => hB0 (N-p) (by omega))
  have kA : RA.IsKProjective := CochainComplex.isKProjective_of_projective RA N
  have kB : RB.IsKProjective := CochainComplex.isKProjective_of_projective RB N
  have hRf : QuasiIso Rf := hf
  obtain ⟨g,⟨hg⟩⟩ := quasiIso_has_homotopy_section Rf hRf
  have hgq : QuasiIso g := by
    have hid : QuasiIso (g ≫ Rf) := by
      rw [quasiIso_iff]
      intro i
      rw [quasiIsoAt_iff_isIso_homologyMap,hg.homologyMap_eq i,homologyMap_id]
      infer_instance
    exact quasiIso_of_comp_right g Rf
  obtain ⟨k,⟨hk⟩⟩ := quasiIso_has_homotopy_section g hgq
  have h1 : Homotopy Rf k :=
    (Homotopy.ofEq (Category.id_comp Rf).symm).trans
      ((hk.symm.compRight Rf).trans
        ((Homotopy.ofEq (Category.assoc _ _ _)).trans
          ((hg.compLeft k).trans (Homotopy.ofEq (Category.comp_id k)))))
  have hfg : Homotopy (Rf ≫ g) (𝟙 RA) := (h1.compRight g).trans hk
  let v := reverseSectionLift N g
  have hv : restrictionMap v e = g := by
    have h2 := reverseExtensionIso_natural N v
    rw [reverseSectionLift_map] at h2
    rw [Iso.hom_inv_id_assoc] at h2
    exact (cancel_mono (reverseExtensionIso N A).hom).mp h2.symm
  have r1 : Homotopy (v ≫ f) (𝟙 B) := reverseSectionLift_homotopy N f g hg
  have r2 : Homotopy (f ≫ v) (𝟙 A) := by
    apply reverseHomotopyLift N
    change Homotopy (Rf ≫ restrictionMap v e) (𝟙 RA)
    rw [hv]
    exact hfg
  exact ⟨⟨f,v,r2,r1⟩,rfl⟩

end QuasiIso

section Reflect

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]

theorem homotopyEquivalences_of_map {X Y : ChainComplex C ℤ} (f : X ⟶ Y)
    (h : HomologicalComplex.homotopyEquivalences _ _ ((F.mapHomologicalComplex (.down ℤ)).map f)) :
    HomologicalComplex.homotopyEquivalences _ _ f := by
  obtain ⟨e,he⟩ := h
  let E := F.mapHomologicalComplex (.down ℤ)
  refine ⟨⟨f,E.preimage e.inv,?_,?_⟩,rfl⟩
  · apply F.preimageHomotopy
    change Homotopy (E.map (f ≫ E.preimage e.inv)) (E.map (𝟙 X))
    rw [E.map_comp,E.map_id,E.map_preimage,← he]
    exact e.homotopyHomInvId
  · apply F.preimageHomotopy
    change Homotopy (E.map (E.preimage e.inv ≫ f)) (E.map (𝟙 Y))
    rw [E.map_comp,E.map_id,E.map_preimage,← he]
    exact e.homotopyInvHomId

end Reflect

section Projective

variable {G : Type} [Group G]

theorem matrixCoverRepFunctor_projective (P : Karoubi (CoverMatrixCategory G)) :
    Projective ((matrixCoverRepFunctor (G:=G)).obj P) := by
  have hfree : Projective ((matrixLeftModuleFunctor (MonoidAlgebra ℚ G)).obj P.X) := by
    change Projective (ModuleCat.of (MonoidAlgebra ℚ G) (P.X.ι → MonoidAlgebra ℚ G))
    exact ModuleCat.projective_of_free (Pi.basisFun _ _)
  have h : Projective ((matrixProjectiveModuleFunctor (MonoidAlgebra ℚ G)).obj P) := by
    refine ⟨fun f e _ => ?_⟩
    refine ⟨matrixProjectiveInclusion (MonoidAlgebra ℚ G) P ≫
      Projective.factorThru (matrixProjectiveProjection (MonoidAlgebra ℚ G) P ≫ f) e,?_⟩
    exact (Category.assoc _ _ _).trans ((congrArg (matrixProjectiveInclusion (MonoidAlgebra ℚ G) P ≫ ·)
      (Projective.factorThru_comp _ e)).trans (moduleKaroubiInclusion_projection_assoc _ P f))
  exact ((Rep.equivalenceModuleMonoidAlgebra (k:=ℚ) (G:=G)).symm.map_projective_iff _).mpr h

end Projective

end Novikov
