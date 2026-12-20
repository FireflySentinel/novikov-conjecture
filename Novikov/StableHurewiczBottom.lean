module

public import Novikov.ProjectiveFiniteOrthogonalSum
public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.ProjectiveAdHornFilling
public import Novikov.StageSkeletonHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open Opposite HomologicalComplex
open scoped Classical Simplicial TensorProduct

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
    [HasFiniteBiproducts C]

theorem symmetricLClass_heq_of_heq {n m : ℤ} (h : n = m) (P : SymmetricPoincareComplex d n)
    (Q : SymmetricPoincareComplex d m) (hc : P.chain = Q.chain)
    (hq : HEq (quasiOfSymmetric d P.structureData) (quasiOfSymmetric d Q.structureData)) :
    HEq (symmetricLClass d P) (symmetricLClass d Q) := by
  subst m
  apply heq_of_eq
  apply symmetricLClass_equivalent
  obtain ⟨X, hX, p, a, b, c⟩ := P
  obtain ⟨Y, hY, q, a', b', c'⟩ := Q
  change X = Y at hc
  subst Y
  have he : p = q := quasiOfSymmetric_injective d (eq_of_heq hq)
  refine ⟨HomotopyEquiv.refl X, ?_⟩
  change structureHomotopic d (pushSymmetricStructure d (𝟙 X) p) q
  rw [pushSymmetricStructure_id_of_quasi, he]
  exact structureHomotopic_refl d _

omit [HasFiniteBiproducts C] in
theorem quasiSymmetricPush_eqToHom_comp {X Y Z : ProjectiveChain (C:=C)} (h : X = Y) (f : Y ⟶ Z) (m : ℤ)
    (a : QuasiSymmetricStructure d X m) (b : QuasiSymmetricStructure d Y m) (hab : HEq a b) :
    quasiSymmetricPush d (eqToHom h ≫ f) m a = quasiSymmetricPush d f m b := by
  subst h
  cases hab
  rw [eqToHom_refl, Category.id_comp]

theorem castAlternatingSum_eq_zero {a b : ℤ} (h : a = b) {N : ℕ}
    (x : Fin N → ProjectiveSymmetricL d a)
    (hx : ∑ i : Fin N, (-1:ℤ)^i.val • cast (congrArg (ProjectiveSymmetricL d) h) (x i) = 0) :
    ∑ i : Fin N, (-1:ℤ)^i.val • x i = 0 := by
  subst b
  exact hx

variable [HasZeroObject (Karoubi C)]

theorem projectiveAdFacetClass_sum {k : ℤ} {n : ℕ} (A : ProjectiveAd d k ⦋n+1⦌ₛ)
    (hA : ∀ E : CategoryTheory.Over ⦋n+1⦌ₛ, E.left.len < n → IsZero (A.val.chain.obj E)) :
    ∑ i : Fin (n+2), (-1:ℤ)^i.val • symmetricLClass d (projectiveAdClosedComplex d
      (projectiveAdRestriction d (semiSimplexFace i) A)
      (fun E => hA ((Over.map (semiSimplexFace i)).obj E.obj) E.property)) = 0 := by
  have hTop : projectiveAdTopPoincare d A.val := by
    have h := A.property.2.2 ⦋n+1⦌ₛ (𝟙 _)
    rwa [ProjectiveAdData.restrict_id] at h
  obtain ⟨c, hc, hcB, _hs, p, hBoundary, _hTopPair, hND⟩ := hTop
  let T := relativePoincarePairOfNondegenerate d p hcB (A.property.1 (projectiveAdTop ⦋n+1⦌ₛ)) hND
  have h0 : 0 < (⦋n+1⦌ₛ).len := Nat.succ_pos n
  let F (i : Fin (n+2)) : (properSimplexFaces ⦋n+1⦌ₛ).FullSubcategory :=
    projectiveAdFacet ⦋n+1⦌ₛ h0 i
  let B (i : Fin (n+2)) := projectiveAdRestriction d (semiSimplexFace i) A
  let Q (i : Fin (n+2)) := projectiveAdClosedComplex d (B i)
    (fun E => hA ((Over.map (semiSimplexFace i)).obj E.obj) E.property)
  have hmap (i : Fin (n+2)) :
      (Over.map (semiSimplexFace i)).obj (projectiveAdTop ⦋n⦌ₛ) = (F i).obj := by
    change Over.mk (𝟙 ⦋n⦌ₛ ≫ semiSimplexFace i) = Over.mk (semiSimplexFace i)
    rw [Category.id_comp]
  have hchain (i : Fin (n+2)) : (Q i).chain = A.val.chain.obj (F i).obj :=
    (projectiveAdClosedComplex_chain d (B i) _).trans (congrArg A.val.chain.obj (hmap i))
  have hpair (i : Fin (n+2)) :
      HEq (quasiOfSymmetric d (Q i).structureData) (A.val.pairing (F i).obj) :=
    (projectiveAdClosedComplex_pairing d (B i) _).trans
      ((projectiveAdData_restrict_pairing_heq d A.val (semiSimplexFace i)
        (projectiveAdTop ⦋n⦌ₛ)).trans (dependentValue_heq A.val.pairing (hmap i)))
  have hdeg : (n:ℤ)-k = (((⦋n+1⦌ₛ).len:ℤ)-k)-1 := by
    change (n:ℤ)-k = (((n+1:ℕ):ℤ)-k)-1
    omega
  have hfacet (i j : Fin (n+2)) (g : (F i).obj ⟶ (F j).obj) : i = j := by
    have hsub : Set.range (SemiSimplexCategory.homEquiv (F i).obj.hom) ⊆
        Set.range (SemiSimplexCategory.homEquiv (F j).obj.hom) := by
      rintro t ⟨a, ha⟩
      refine ⟨SemiSimplexCategory.homEquiv g.left a, ?_⟩
      have hw := congrArg SemiSimplexCategory.homEquiv (Over.w g)
      rw [SemiSimplexCategory.homEquiv_comp] at hw
      exact (congrArg (fun f => f a) hw).trans ha
    rw [projectiveAdFacet_range, projectiveAdFacet_range] at hsub
    by_contra hij
    exact hsub (show j ∈ ({i}ᶜ : Set (Fin (n+2))) from Ne.symm hij) rfl
  have hinj (i j : Fin (n+2)) (h : F i = F j) : i = j := hfacet i j (eqToHom (congrArg _ h))
  have hsurj (E : (properSimplexFaces ⦋n+1⦌ₛ).FullSubcategory) (hE : E.obj.left.len = n) :
      ∃ i, E = F i := by
    let a := SemiSimplexCategory.homEquiv E.obj.hom
    have hcard : (Set.range a).ncard = n+1 := by
      rw [Set.ncard_range_of_injective a.injective, Nat.card_eq_fintype_card, Fintype.card_fin, hE]
    have h : ∃ i : Fin (n+2), i ∉ Set.range a := by
      by_contra! h
      have hr : Set.range a = Set.univ := Set.eq_univ_of_forall h
      rw [hr, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      change n+2 = n+1 at hcard
      omega
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ObjectProperty.FullSubcategory.ext (semiSimplexOver_eq_of_range_eq ?_)⟩
    rw [projectiveAdFacet_range]
    apply Set.eq_of_subset_of_ncard_le
    · intro t ht h
      exact hi (h ▸ ht)
    · have hc' : ({i}ᶜ : Set (Fin (n+2))).ncard = n+1 := by simp [Set.ncard_compl]
      exact le_of_eq (hc'.trans hcard.symm)
    · exact Set.toFinite _
  have hzero (E : (properSimplexFaces ⦋n+1⦌ₛ).FullSubcategory) (hE : ∀ i, E ≠ F i) :
      IsZero ((projectiveAdBoundaryDiagram d A.val).obj E) := by
    apply hA E.obj
    have h₁ : E.obj.left.len < n+1 := E.property
    have h₂ : E.obj.left.len ≠ n := fun h => by
      obtain ⟨i, hi⟩ := hsurj E h
      exact hE i hi
    omega
  let ρ (i : Fin (n+2)) : Cocone (projectiveAdBoundaryDiagram d A.val) :=
    { pt := (projectiveAdBoundaryDiagram d A.val).obj (F i)
      ι := {
        app E := if h : E = F i then
          eqToHom (congrArg (projectiveAdBoundaryDiagram d A.val).obj h) else 0
        naturality E E' g := by
          change (projectiveAdBoundaryDiagram d A.val).map g ≫ _ = _ ≫ 𝟙 _
          rw [Category.comp_id]
          by_cases hE : E = F i
          · subst E
            have h₁ : E'.obj.left.len < n+1 := E'.property
            have h₂ : n ≤ E'.obj.left.len := semiSimplex_len_le g.hom.left
            obtain ⟨j, hj⟩ := hsurj E' (by omega)
            subst E'
            have hij := hfacet i j g.hom
            subst j
            have hg : g = 𝟙 (F i) := by
              apply ObjectProperty.hom_ext
              exact Subsingleton.elim _ _
            rw [hg, CategoryTheory.Functor.map_id, Category.id_comp]
          · rw [dite_eq_right hE]
            by_cases hE' : E' = F i
            · apply IsZero.eq_of_src
              apply hzero E
              intro j hj
              subst E
              subst E'
              have hij := hfacet j i g.hom
              subst j
              exact hE rfl
            · rw [dite_eq_right hE', comp_zero] } }
  have hρ (i : Fin (n+2)) : (ρ i).ι.app (F i) = 𝟙 _ := by
    change dite _ _ _ = _
    rw [dite_eq_left rfl]
    rfl
  have hρ' (i j : Fin (n+2)) (h : i ≠ j) : (ρ j).ι.app (F i) = 0 :=
    dite_eq_right (fun he => h (hinj i j he))
  have htotal : ∑ i : Fin (n+2), hc.desc (ρ i) ≫ c.ι.app (F i) = 𝟙 c.pt := by
    apply hc.hom_ext
    intro E
    rw [comp_sum, Category.comp_id]
    simp only [← Category.assoc, hc.fac]
    by_cases h : ∃ j, E = F j
    · obtain ⟨j, rfl⟩ := h
      rw [Finset.sum_eq_single j]
      · rw [hρ, Category.id_comp]
      · intro i _ hij
        rw [hρ' j i (Ne.symm hij), zero_comp]
      · exact fun h => (h (Finset.mem_univ _)).elim
    · exact (hzero E (fun i hi => h ⟨i, hi⟩)).eq_of_src _ _
  let P (i : Fin (n+2)) : SymmetricPoincareComplex d ((((⦋n+1⦌ₛ).len:ℤ)-k)-1) :=
    cast (congrArg (SymmetricPoincareComplex d) hdeg) (Q i)
  have hPchain (i : Fin (n+2)) : (P i).chain = A.val.chain.obj (F i).obj :=
    (castPoincareComplex_chain d hdeg (Q i)).trans (hchain i)
  have hsigned (i : Fin (n+2)) :
      ∃ (R : SymmetricPoincareComplex d ((((⦋n+1⦌ₛ).len:ℤ)-k)-1)) (_ : R.chain = (P i).chain),
        HEq (quasiOfSymmetric d R.structureData)
          ((-1:ℤ)^i.val • quasiOfSymmetric d (P i).structureData) ∧
        symmetricLClass d R = (-1:ℤ)^i.val • symmetricLClass d (P i) := by
    rcases neg_one_pow_eq_or ℤ i.val with h | h
    · rw [h, one_smul, one_smul]
      exact ⟨P i, rfl, HEq.rfl, rfl⟩
    · rw [h, neg_one_zsmul, neg_one_zsmul]
      exact ⟨negativeSymmetricComplex d (P i), rfl, heq_of_eq (quasiOfSymmetric_negative d _),
        negativeSymmetricComplex_class d _⟩
  choose R hR hq hcl using hsigned
  let e (i : Fin (n+2)) : (R i).chain ⟶ c.pt :=
    eqToHom (hR i) ≫ eqToHom (hPchain i) ≫ c.ι.app (F i)
  let r (i : Fin (n+2)) : c.pt ⟶ (R i).chain :=
    hc.desc (ρ i) ≫ eqToHom (hPchain i).symm ≫ eqToHom (hR i).symm
  have hsplit (i : Fin (n+2)) : e i ≫ r i = 𝟙 _ := by
    simp only [e, r, Category.assoc]
    rw [← Category.assoc (c.ι.app (F i)), hc.fac, hρ]
    erw [Category.id_comp]
    simp
  have hcross (i j : Fin (n+2)) (h : i ≠ j) : e i ≫ r j = 0 := by
    simp only [e, r, Category.assoc]
    rw [← Category.assoc (c.ι.app (F i)), hc.fac, hρ' i j h, zero_comp, comp_zero, comp_zero]
  obtain ⟨S, f, g, hfg, hgf, hSq, hS⟩ := finiteOrthogonalSum_exists d R c.pt e r hsplit hcross
    Finset.univ
  have hgf' : g ≫ f = 𝟙 c.pt := by
    rw [hgf, ← htotal]
    apply Finset.sum_congr rfl
    intro i _
    simp [e, r]
  have hterm (i : Fin (n+2)) :
      quasiSymmetricPush d (e i) _ (quasiOfSymmetric d (R i).structureData) =
        orientationSign (i.val:ℤ) • projectiveAdBoundaryFacetTerm d A.val c h0 i := by
    have hsign : orientationSign (i.val:ℤ) = (-1:ℤ)^i.val := by
      simp [orientationSign, neg_one_pow_eq_ite, Int.even_coe_nat]
    have hd : ((F i).obj.left.len:ℤ)-k = (((⦋n+1⦌ₛ).len:ℤ)-k)-1 := hdeg
    have hterm : projectiveAdBoundaryFacetTerm d A.val c h0 i =
        quasiSymmetricPush d (c.ι.app (F i)) _
          (cast (congrArg (QuasiSymmetricStructure d _) hd) (A.val.pairing (F i).obj)) :=
      (quasiSymmetricPush_cast d (c.ι.app (F i)) hd (A.val.pairing (F i).obj)).symm
    have hP : HEq (quasiOfSymmetric d (P i).structureData)
        (cast (congrArg (QuasiSymmetricStructure d _) hd) (A.val.pairing (F i).obj)) :=
      (castPoincareComplex_pairing d hdeg (Q i)).trans ((hpair i).trans (cast_heq _ _).symm)
    calc
      _ = quasiSymmetricPush d (eqToHom (hPchain i) ≫ c.ι.app (F i)) _
          ((-1:ℤ)^i.val • quasiOfSymmetric d (P i).structureData) :=
        quasiSymmetricPush_eqToHom_comp d (hR i) _ _ _ _ (hq i)
      _ = (-1:ℤ)^i.val • quasiSymmetricPush d (eqToHom (hPchain i) ≫ c.ι.app (F i)) _
          (quasiOfSymmetric d (P i).structureData) := map_zsmul _ _ _
      _ = _ := by
        rw [hsign, hterm]
        exact congrArg _ (quasiSymmetricPush_eqToHom_comp d (hPchain i) _ _ _ _ hP)
  have hboundary : quasiSymmetricPush d f _ (quasiOfSymmetric d S.structureData) =
      projectiveAdBoundaryPairing d A.val c := by
    rw [hSq]
    unfold projectiveAdBoundaryPairing
    rw [dite_eq_left h0]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hequiv : symmetricLClass d S = symmetricLClass d (T.boundary d) := by
    apply symmetricLClass_equivalent
    refine ⟨⟨f, g, Homotopy.ofEq hfg, Homotopy.ofEq hgf'⟩, ?_⟩
    have he : pushSymmetricStructure d f S.structureData = p.boundaryStructure := by
      apply quasiOfSymmetric_injective d
      exact hboundary.trans hBoundary.symm
    change structureHomotopic d (pushSymmetricStructure d f S.structureData) p.boundaryStructure
    rw [he]
    exact structureHomotopic_refl d _
  rw [symmetricLClass_boundary_zero d T, hS] at hequiv
  simp only [hcl] at hequiv
  apply castAlternatingSum_eq_zero d hdeg
  refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hequiv
  exact congrArg (fun t => (-1:ℤ)^i.val • t) (castProjectiveSymmetricL_class d hdeg (Q i))

end Novikov.AdditiveAdjoint

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)

theorem stageVanishing_isZero {k : ℤ} {n m : ℕ} (A : stageAd d k m) (hA : adVanishingBelow d n A)
    (E : CategoryTheory.Over ⦋m⦌ₛ) (hE : E.left.len < n) : IsZero (A.val.chain.obj E) := by
  have h := congrArg (fun B => B.val.chain.obj (projectiveAdTop E.left)) (hA E.left E.hom hE)
  change A.val.chain.obj (Over.mk (𝟙 E.left ≫ E.hom)) = canonicalZeroProjectiveChain C at h
  rw [Category.id_comp] at h
  change A.val.chain.obj E = canonicalZeroProjectiveChain C at h
  rw [h]
  exact canonicalZeroProjectiveChain_isZero C

theorem adVanishingBelow_restrict {k : ℤ} {r : ℕ} {S T : SemiSimplexCategory}
    (A : d.matrixAdjointData.ProjectiveAd k S) (hA : adVanishingBelow d r A) (f : T ⟶ S) :
    adVanishingBelow d r (projectiveAdRestriction d.matrixAdjointData f A) := by
  intro U g hU
  rw [projectiveAdRestriction_comp]
  exact hA U (g ≫ f) hU

def stageBottomClass (k : ℤ) (n : ℕ) (A : stageAd d k n) :
    d.matrixAdjointData.ProjectiveSymmetricL ((n:ℤ)-k) :=
  if h : adVanishingBelow d n A then
    symmetricLClass d.matrixAdjointData (projectiveAdClosedComplex d.matrixAdjointData A
      (fun E => stageVanishing_isZero d A h E.obj E.property))
  else 0

theorem stageBottomClass_of_vanishing {k : ℤ} {n : ℕ} (A : stageAd d k n)
    (h : adVanishingBelow d n A) : stageBottomClass d k n A =
      symmetricLClass d.matrixAdjointData (projectiveAdClosedComplex d.matrixAdjointData A
        (fun E => stageVanishing_isZero d A h E.obj E.property)) :=
  dite_eq_left h

theorem stageBottomClass_zero (k : ℤ) (n : ℕ) : stageBottomClass d k n (stageZero d k n) = 0 := by
  have h : adVanishingBelow d n (stageZero d k n) := fun T f _ =>
    Subtype.ext (zeroProjectiveAdDataAt_restrict d.matrixAdjointData
      (canonicalZeroProjectiveChain C) k f)
  rw [stageBottomClass_of_vanishing d _ h]
  apply symmetricLClass_of_isZeroChain
  rw [projectiveAdClosedComplex_chain]
  exact canonicalZeroProjectiveChain_isZero C

def stageBottomMap (k : ℤ) (n : ℕ) :
    (stageAd d k n →₀ ℚ) →ₗ[ℚ] ℚ ⊗[ℤ] d.matrixAdjointData.ProjectiveSymmetricL ((n:ℤ)-k) :=
  Finsupp.linearCombination ℚ (fun A => (1:ℚ) ⊗ₜ[ℤ] stageBottomClass d k n A)

theorem stageBottomMap_atom (k : ℤ) (n : ℕ) (A : stageAd d k n) :
    stageBottomMap d k n (stageAtom d k n A) = (1:ℚ) ⊗ₜ[ℤ] stageBottomClass d k n A := by
  rw [stageAtom, map_sub, stageBottomMap, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single, one_smul, one_smul, stageBottomClass_zero,
    TensorProduct.tmul_zero, sub_zero]

theorem stageBottomMap_boundary (k : ℤ) (n : ℕ) (y : stageAd d k (n+1) →₀ ℚ)
    (hy : y ∈ stageSkeletonChains d k (n+1) n) :
    stageBottomMap d k n (stageBoundary d k n y) = 0 := by
  unfold stageSkeletonChains at hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hfaces (i : Fin (n+2)) : adVanishingBelow d n
        (projectiveAdRestriction d.matrixAdjointData (semiSimplexFace i) A) :=
      adVanishingBelow_restrict d A hA _
    have hsum := projectiveAdFacetClass_sum d.matrixAdjointData A
      (fun E hE => stageVanishing_isZero d A hA E hE)
    rw [stageBoundary_atom, map_sum]
    calc
      _ = ∑ i : Fin (n+2), (1:ℚ) ⊗ₜ[ℤ] ((-1:ℤ)^i.val • stageBottomClass d k n
          (projectiveAdRestriction d.matrixAdjointData (semiSimplexFace i) A)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_zsmul, stageBottomMap_atom, TensorProduct.tmul_smul]
      _ = 0 := by
        rw [← TensorProduct.tmul_sum]
        refine (congrArg (fun z => (1:ℚ) ⊗ₜ[ℤ] z) ?_).trans (TensorProduct.tmul_zero _ _)
        refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hsum
        rw [stageBottomClass_of_vanishing d _ (hfaces i)]
  | zero => rw [map_zero, map_zero]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul a _ _ hx => rw [map_smul, map_smul, hx, smul_zero]

theorem stageBottomClass_eq_zero_of_boundary (k : ℤ) (hK : StageKan d k) (n r : ℕ)
    (hr : n+3 < 2*r) (B : stageAd d k n) (hB : adVanishingBelow d n B)
    (y : stageAd d k (n+1) →₀ ℚ) (hy : y ∈ stageSkeletonChains d k (n+1) r)
    (hdy : stageBoundary d k n y = stageAtom d k n B) :
    (1:ℚ) ⊗ₜ[ℤ] stageBottomClass d k n B = 0 := by
  have hmem : stageBoundary d k n y ∈ stageSkeletonChains d k n n :=
    hdy ▸ Submodule.subset_span ⟨B, hB, rfl⟩
  obtain ⟨y', hy', he⟩ := stageSkeleton_boundary_reduce d k hK n r hr y hy hmem
  rw [← stageBottomMap_atom, ← hdy, ← he]
  exact stageBottomMap_boundary d k n y' hy'

end Novikov
