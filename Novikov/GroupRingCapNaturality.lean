module

public import Novikov.RepGroupDual

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite Representation HomologicalComplex
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T S' T' : SSet.{u}}
    {A : SimplicialGroupAction G S} {A' : SimplicialGroupAction G S'}
    (a : S ⟶ S') (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌),
      a.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
        @SMul.smul G _ (A'.action n).toSMul g (a.app _ x))

local notation "F" => equivariantSimplicialMap A A' a ha

include ha in
lemma groupRingChainAction_map (q : ℕ) (r : MonoidAlgebra ℚ G) (z : freeSimplicialChain S q) :
    freeSimplicialMap a q (groupRingChainAction A q r z) =
      groupRingChainAction A' q r (freeSimplicialMap a q z) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single g r =>
    simp only [groupRingChainAction,Representation.asAlgebraHom_single,LinearMap.smul_apply,map_smul]
    exact congrArg (r • ·) (Rep.hom_comm_apply ((F).f q) g z)

lemma groupRingCochainValue_pullback (p : ℕ) (φ : groupRingCochain A' p) (x : S _⦋p⦌) :
    groupRingCochainValue A p (((F).f p) ≫ φ) x = groupRingCochainValue A' p φ (a.app _ x) := by
  unfold groupRingCochainValue
  change φ.hom (freeSimplicialMap a p (Finsupp.single x 1)) = _
  rw [freeSimplicialMap_single]

theorem groupRingCapPair_natural (p q : ℕ) (φ : groupRingCochain A' p) (z : S _⦋p⦌ × S _⦋q⦌) :
    freeSimplicialMap a q (groupRingCapPair A p q (((F).f p) ≫ φ) z) =
      groupRingCapPair A' p q φ (Prod.map (a.app _) (a.app _) z) := by
  unfold groupRingCapPair
  rw [groupRingCochainValue_pullback,groupRingChainAction_map a ha,freeSimplicialMap_single]
  rfl

theorem groupRingOrbitCap_natural (p q : ℕ) (φ : groupRingCochain A' p) (z : diagonalOrbitChains A p q) :
    freeSimplicialMap a q (groupRingOrbitCap A p q (((F).f p) ≫ φ) z) =
      groupRingOrbitCap A' p q φ (diagonalOrbitMap a ha p q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ x =>
      rw [groupRingOrbitCap_single,map_smul,diagonalOrbitMap_single,groupRingOrbitCap_single,groupRingCapPair_natural]

variable {b : S ⟶ T} {b' : S' ⟶ T'} (P : FreeSimplicialOrbit A b) (P' : FreeSimplicialOrbit A' b')
    (c : T ⟶ T') (h : a ≫ b' = b ≫ c)

include h in
theorem groupRingCap_natural (p q n : ℕ) (hn : p+q=n) (φ : groupRingCochain A' p)
    (z : freeSimplicialChain T n) :
    freeSimplicialMap a q (groupRingCap P p q n hn (((F).f p) ≫ φ) z) =
      groupRingCap P' p q n hn φ (freeSimplicialMap c n z) := by
  change freeSimplicialMap a q (groupRingOrbitCap A p q (((F).f p) ≫ φ) (orbitAlexanderWhitneyComponent P p q n hn z)) = _
  rw [groupRingOrbitCap_natural]
  have he := LinearMap.congr_fun (orbitAlexanderWhitney_natural a ha P P' c h p q n hn) z
  change diagonalOrbitMap a ha p q (orbitAlexanderWhitneyComponent P p q n hn z) = orbitAlexanderWhitneyComponent P' p q n hn (freeSimplicialMap c n z) at he
  rw [he]
  rfl

include h in
theorem groupRingCapMap_natural (p q n : ℕ) (hn : p+q=n) (z : freeSimplicialChain T n) :
    repGroupDualMap ((F).f p) ≫ groupRingCapMap P p q n hn z ≫ (F).f q =
      groupRingCapMap P' p q n hn (freeSimplicialMap c n z) := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  change freeSimplicialMap a q (groupRingCap P p q n hn (((F).f p) ≫ φ) z) = groupRingCap P' p q n hn φ (freeSimplicialMap c n z)
  exact groupRingCap_natural a ha P P' c h p q n hn φ z

def signedGroupRingDualMap :
    signedGroupRingDualComplex A' ⟶ signedGroupRingDualComplex A :=
  (repSignedDual_equivariantSingularIso A').inv ≫ repSignedDualMap F ≫ (repSignedDual_equivariantSingularIso A).hom

lemma signedGroupRingDualMap_f (p : ℕ) : (signedGroupRingDualMap a ha).f p = repGroupDualMap ((F).f p) := by
  change 𝟙 _ ≫ repGroupDualMap ((F).f p) ≫ 𝟙 _ = _
  simp

include h in
set_option backward.isDefEq.respectTransparency false in
theorem groupRingCapComplexMap_natural (n : ℕ) (z : freeSimplicialChain T n)
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0)
    (hz' : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T' k (h ▸ freeSimplicialMap c n z)=0) :
    HomologicalComplex.extendMap (signedGroupRingDualMap a ha) (ComplexShape.embeddingUpIntGE 0) ≫ groupRingCapComplexMap P n z hz ≫
      HomologicalComplex.extendMap (F) (ComplexShape.embeddingUpIntLE n) =
      groupRingCapComplexMap P' n (freeSimplicialMap c n z) hz' := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : (0:ℤ) ≤ i
  · by_cases hn : i ≤ (n:ℤ)
    · obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨q,hq⟩ := Int.eq_ofNat_of_zero_le (show 0≤(n:ℤ)-(p:ℤ) by omega)
      have hpq : p+q=n := by omega
      have hp : (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) := by simp [ComplexShape.embeddingUpIntGE]
      have hq' : (ComplexShape.embeddingUpIntLE n).f q=(p:ℤ) := by
        change (n:ℤ)-(q:ℤ)=p
        omega
      simp only [HomologicalComplex.comp_f,groupRingCapComplexMap]
      rw [HomologicalComplex.extendMap_f _ _ hp,HomologicalComplex.extendMap_f _ _ hq',
        groupRingCapComponent_nat P p q n hpq,groupRingCapComponent_nat P' p q n hpq,
        signedGroupRingDualMap_f]
      let I := (signedGroupRingDualComplex A').extendXIso (ComplexShape.embeddingUpIntGE 0) hp
      let J := (signedGroupRingDualComplex A).extendXIso (ComplexShape.embeddingUpIntGE 0) hp
      let K := (equivariantSimplicialComplex A).extendXIso (ComplexShape.embeddingUpIntLE n) hq'
      let L := (equivariantSimplicialComplex A').extendXIso (ComplexShape.embeddingUpIntLE n) hq'
      let Fp := repGroupDualMap ((F).f p)
      let Fq := (F).f q
      let C := groupRingCapMap P p q n hpq z
      let C' := groupRingCapMap P' p q n hpq (freeSimplicialMap c n z)
      change (I.hom ≫ Fp ≫ J.inv) ≫ (J.hom ≫ C ≫ K.inv) ≫ (K.hom ≫ Fq ≫ L.inv) = I.hom ≫ C' ≫ L.inv
      simp only [Category.assoc,Iso.inv_hom_id_assoc]
      have he : Fp ≫ C ≫ Fq = C' := groupRingCapMap_natural a ha P P' c h p q n hpq z
      rw [←Category.assoc C Fq,←Category.assoc Fp,he]
    · have hz0 : IsZero ((groupRingCapTarget A' n).X i) :=
        (equivariantSimplicialComplex A').isZero_extend_X (ComplexShape.embeddingUpIntLE n) i (fun q hq => by change (n:ℤ)-q=i at hq; omega)
      exact hz0.eq_of_tgt _ _
  · have hz0 : IsZero ((groupRingCapSource A').X i) :=
      (signedGroupRingDualComplex A').isZero_extend_X (ComplexShape.embeddingUpIntGE 0) i (fun p hp => by change (0:ℤ)+p=i at hp; omega)
    exact hz0.eq_of_src _ _

end Novikov
