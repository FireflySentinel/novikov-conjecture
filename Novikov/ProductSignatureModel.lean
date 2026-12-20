module

public import Novikov.ProductCoverDiagonal
public import Novikov.ProductCoverChains
public import Novikov.ActualSymmetricSignature
public import Novikov.FormTensorPoincare
public import Novikov.FundamentalCycle
public import Novikov.EuclideanLocalHomology
public import Novikov.SingularCrossProductAlgebra
public import Novikov.ProductFundamentalPairing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex Opposite
open scoped Simplicial Classical

namespace Novikov

open Novikov.AdditiveAdjoint

section Cover

variable {G : Type} [Group G] {Y Z : TopCat.{0}} (h : Y ≅ Z) (f : Z ⟶ classifyingSpace G)

theorem classifyingCoverIso_mem (z : ClassifyingCover f) :
    classifyingModelMap (h.hom ≫ f) (h.inv z.val.1)=universalProjectionMap G z.val.2 := by
  have e : classifyingModelMap (h.hom ≫ f) (h.inv z.val.1) =
      classifyingModelMap f (h.hom (h.inv z.val.1)) := rfl
  rw [e,Iso.inv_hom_id_apply]
  exact z.property

def classifyingCoverIsoInv : classifyingCoverTop f ⟶ classifyingCoverTop (h.hom ≫ f) :=
  TopCat.ofHom (X:=ClassifyingCover f) (Y:=ClassifyingCover (h.hom ≫ f))
    ⟨fun z => ⟨(h.inv z.val.1,z.val.2),classifyingCoverIso_mem h f z⟩,
    ((h.inv.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

def classifyingCoverIso : classifyingCoverTop (h.hom ≫ f) ≅ classifyingCoverTop f where
  hom := classifyingCoverMap f h.hom
  inv := classifyingCoverIsoInv h f
  hom_inv_id := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (Prod.ext (h.hom_inv_id_apply z.val.1) rfl)
  inv_hom_id := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (Prod.ext (h.inv_hom_id_apply z.val.1) rfl)

theorem classifyingCoverMap_singular_equivariant (n : ℕ) (a : G)
    (s : classifyingCoverSingular (h.hom ≫ f) _⦋n⦌) :
    (TopCat.toSSet.map (classifyingCoverMap f h.hom)).app (op ⦋n⦌)
        (@SMul.smul G _ ((classifyingCoverSingularAction (h.hom ≫ f)).action n).toSMul a s) =
      @SMul.smul G _ ((classifyingCoverSingularAction f).action n).toSMul a
        ((TopCat.toSSet.map (classifyingCoverMap f h.hom)).app (op ⦋n⦌) s) :=
  congrArg (fun φ => (TopCat.toSSet.map φ).app (op ⦋n⦌) s) (classifyingCoverMap_translate f h.hom a)

def productSingularIso {X W : TopCat.{0}} (e : Y ≅ topologicalProduct X W) (g : X ⟶ classifyingSpace G) :
    classifyingCoverSingular (e.hom ≫ topologicalProductFst X W ≫ g) ≅
      simplicialProduct (classifyingCoverSingular g) (TopCat.toSSet.obj W) :=
  TopCat.toSSet.mapIso (classifyingCoverIso e (topologicalProductFst X W ≫ g)) ≪≫ productCoverSingularIso g

theorem productSingularIso_equivariant {X W : TopCat.{0}} (e : Y ≅ topologicalProduct X W)
    (g : X ⟶ classifyingSpace G) (n : ℕ) (a : G)
    (s : classifyingCoverSingular (e.hom ≫ topologicalProductFst X W ≫ g) _⦋n⦌) :
    (productSingularIso e g).hom.app _
        (@SMul.smul G _ ((classifyingCoverSingularAction (e.hom ≫ topologicalProductFst X W ≫ g)).action n).toSMul
          a s) =
      @SMul.smul G _ ((productFirstAction (classifyingCoverSingularAction g) (TopCat.toSSet.obj W)).action n).toSMul
        a ((productSingularIso e g).hom.app _ s) := by
  simp only [productSingularIso,Iso.trans_hom,NatTrans.comp_app,CategoryTheory.comp_apply,Functor.mapIso_hom]
  exact (congrArg ((productCoverSingularIso g).hom.app (op ⦋n⦌))
    (classifyingCoverMap_singular_equivariant e (topologicalProductFst X W ≫ g) n a s)).trans
    (productCoverSingularIso_hom_equivariant g n a _)

end Cover

section Frame

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject (Karoubi C)]
  [HasFiniteProducts (Karoubi C)] (K : ChainComplex (Karoubi C) ℕ) (e : ℕ)

def shiftExtendComponent (m : ℤ) :
    (evenShiftChain (K.extend naturalChainEmbedding) (e:ℤ)).X m ≅
      ((shiftNat K e).extend naturalChainEmbedding).X m :=
  if h : ∃ n : ℕ, naturalChainEmbedding.f n=m then
    eqToIso (by
      change (K.extend naturalChainEmbedding).X (m-e)=(K.extend naturalChainEmbedding).X ((h.choose:ℤ)-e)
      rw [show (h.choose:ℤ)=m from h.choose_spec]) ≪≫
      ((shiftNat K e).extendXIso naturalChainEmbedding h.choose_spec).symm
  else
    IsZero.iso (by
      apply K.isZero_extend_X
      intro j hj
      change (j:ℤ)=m-e at hj
      refine h ⟨j+e,?_⟩
      change ((j+e : ℕ):ℤ)=m
      omega) ((shiftNat K e).isZero_extend_X naturalChainEmbedding m (fun j hj => h ⟨j,hj⟩))

omit [HasFiniteProducts (Karoubi C)] in
theorem shiftExtendComponent_nat (n : ℕ) (m : ℤ) (h : naturalChainEmbedding.f n=m)
    (h' : (evenShiftChain (K.extend naturalChainEmbedding) (e:ℤ)).X m=(shiftNat K e).X n) :
    (shiftExtendComponent K e m).hom =
      eqToHom h' ≫ ((shiftNat K e).extendXIso naturalChainEmbedding h).inv := by
  have he : ∃ n : ℕ, naturalChainEmbedding.f n=m := ⟨n,h⟩
  have hn : he.choose=n := by
    have a : (he.choose:ℤ)=m := he.choose_spec
    have b : (n:ℤ)=m := h
    omega
  unfold shiftExtendComponent
  rw [dite_eq_left he]
  have key : ∀ (k : ℕ) (hk : k=n) (a : naturalChainEmbedding.f k=m)
      (b : (evenShiftChain (K.extend naturalChainEmbedding) (e:ℤ)).X m=(shiftNat K e).X k),
      eqToHom b ≫ ((shiftNat K e).extendXIso naturalChainEmbedding a).inv =
        eqToHom h' ≫ ((shiftNat K e).extendXIso naturalChainEmbedding h).inv := by
    intro k hk a b
    subst hk
    rfl
  refine Eq.trans rfl (key he.choose hn he.choose_spec ?_)
  change (K.extend naturalChainEmbedding).X (m-e)=(K.extend naturalChainEmbedding).X ((he.choose:ℤ)-e)
  rw [show (he.choose:ℤ)=m from he.choose_spec]

def shiftExtendIso : evenShiftChain (K.extend naturalChainEmbedding) (e:ℤ) ≅
    (shiftNat K e).extend naturalChainEmbedding :=
  HomologicalComplex.Hom.isoOfComponents (shiftExtendComponent K e) (fun i j hij => by
    change j+1=i at hij
    by_cases hj : ∃ n : ℕ, naturalChainEmbedding.f n=j
    swap
    · exact ((shiftNat K e).isZero_extend_X naturalChainEmbedding j (fun n hn => hj ⟨n,hn⟩)).eq_of_tgt _ _
    obtain ⟨n,hn⟩ := hj
    have hn' : (n:ℤ)=j := hn
    have hi : ((n+1 : ℕ):ℤ)=i := by omega
    subst hn' hi
    have a : (evenShiftChain (K.extend naturalChainEmbedding) (e:ℤ)).X ((n+1 : ℕ):ℤ)=(shiftNat K e).X (n+1) := rfl
    have b : (evenShiftChain (K.extend naturalChainEmbedding) (e:ℤ)).X (n:ℤ)=(shiftNat K e).X n := rfl
    rw [shiftExtendComponent_nat K e (n+1) _ (naturalChainEmbedding_apply (n+1)) a,
      shiftExtendComponent_nat K e n _ (naturalChainEmbedding_apply n) b,
      HomologicalComplex.extend_d_eq (shiftNat K e) naturalChainEmbedding
        (naturalChainEmbedding_apply (n+1)) (naturalChainEmbedding_apply n)]
    change (𝟙 ((shiftNat K e).X (n+1)) ≫ _) ≫ _=(shiftNat K e).d (n+1) n ≫ 𝟙 ((shiftNat K e).X n) ≫ _
    rw [Category.id_comp,Category.id_comp,Iso.inv_hom_id_assoc])

variable {ι : Type} [Fintype ι] (degree : ι → ℕ)

local instance productFrameBiproducts : HasFiniteBiproducts (ChainComplex (Karoubi C) ℕ) := by
  have : HasFiniteProducts (ChainComplex (Karoubi C) ℕ) := ⟨fun _ => inferInstance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

omit [HasFiniteProducts (Karoubi C)] [Fintype ι] in
theorem extendMap_sum {L M : ChainComplex (Karoubi C) ℕ} (s : Finset ι) (φ : ι → (L ⟶ M)) :
    extendMap (∑ i ∈ s, φ i) naturalChainEmbedding = ∑ i ∈ s, extendMap (φ i) naturalChainEmbedding := by
  let E : (L ⟶ M) →+ (L.extend naturalChainEmbedding ⟶ M.extend naturalChainEmbedding) :=
    AddMonoidHom.mk' (fun a => extendMap a naturalChainEmbedding) (fun a b => by
      apply HomologicalComplex.hom_ext
      intro m
      change (extendMap (a+b) naturalChainEmbedding).f m =
        (extendMap a naturalChainEmbedding).f m+(extendMap b naturalChainEmbedding).f m
      by_cases hm : ∃ n : ℕ, naturalChainEmbedding.f n=m
      · obtain ⟨n,hn⟩ := hm
        rw [HomologicalComplex.extendMap_f (a+b) naturalChainEmbedding hn,
          HomologicalComplex.extendMap_f a naturalChainEmbedding hn,
          HomologicalComplex.extendMap_f b naturalChainEmbedding hn,HomologicalComplex.add_f_apply,
          Preadditive.add_comp,Preadditive.comp_add]
      · exact (L.isZero_extend_X naturalChainEmbedding m (fun n hn => hm ⟨n,hn⟩)).eq_of_src _ _)
  exact map_sum E φ s

def productFrame : FormFrame (K.extend naturalChainEmbedding)
    ((⨁ fun i => shiftNat K (degree i)).extend naturalChainEmbedding) ι where
  degree i := (degree i:ℤ)
  inclusion i := (shiftExtendIso K (degree i)).hom ≫
    extendMap (biproduct.ι (fun i => shiftNat K (degree i)) i) naturalChainEmbedding
  projection i := extendMap (biproduct.π (fun i => shiftNat K (degree i)) i) naturalChainEmbedding ≫
    (shiftExtendIso K (degree i)).inv
  inclusion_projection i := by
    rw [Category.assoc,←Category.assoc (extendMap _ _),←HomologicalComplex.extendMap_comp,biproduct.ι_π_self,
      HomologicalComplex.extendMap_id,Category.id_comp,Iso.hom_inv_id]
  orthogonal i j hij := by
    rw [Category.assoc,←Category.assoc (extendMap _ _),←HomologicalComplex.extendMap_comp,
      biproduct.ι_π_ne _ hij]
    have h0 : extendMap (0 : shiftNat K (degree i) ⟶ shiftNat K (degree j)) naturalChainEmbedding=0 := by
      have h := extendMap_sum (C:=C) (ι:=ι) (L:=shiftNat K (degree i)) (M:=shiftNat K (degree j)) ∅ (fun _ => 0)
      simpa only [Finset.sum_empty] using h
    rw [h0,zero_comp,comp_zero]
  total := by
    have h (i : ι) : (extendMap (biproduct.π (fun i => shiftNat K (degree i)) i) naturalChainEmbedding ≫
          (shiftExtendIso K (degree i)).inv) ≫ (shiftExtendIso K (degree i)).hom ≫
          extendMap (biproduct.ι (fun i => shiftNat K (degree i)) i) naturalChainEmbedding =
        extendMap (biproduct.π (fun i => shiftNat K (degree i)) i ≫
          biproduct.ι (fun i => shiftNat K (degree i)) i) naturalChainEmbedding := by
      rw [Category.assoc,Iso.inv_hom_id_assoc,HomologicalComplex.extendMap_comp]
    rw [Finset.sum_congr rfl (fun i _ => h i),←extendMap_sum,biproduct.total,HomologicalComplex.extendMap_id]

theorem productFrame_incl (i : ι) (q : ℕ)
    (h : (K.extend naturalChainEmbedding).X ((q:ℤ)-(degree i:ℤ))=(shiftNat K (degree i)).X q) :
    (productFrame K degree).incl i (q:ℤ) =
      eqToHom h ≫ (biproduct.ι (fun i => shiftNat K (degree i)) i).f q ≫
        ((⨁ fun i => shiftNat K (degree i)).extendXIso naturalChainEmbedding
          (naturalChainEmbedding_apply q)).inv := by
  change (shiftExtendComponent K (degree i) q).hom ≫
    (extendMap (biproduct.ι (fun i => shiftNat K (degree i)) i) naturalChainEmbedding).f q=_
  rw [shiftExtendComponent_nat K (degree i) q q (naturalChainEmbedding_apply q) h,
    HomologicalComplex.extendMap_f _ naturalChainEmbedding (naturalChainEmbedding_apply q),
    Category.assoc,Iso.inv_hom_id_assoc]
  rfl

end Frame

section Model

variable {G : Type} [Group G] {Y X W : TopCat.{0}} (e : Y ≅ topologicalProduct X W)
  (g : X ⟶ classifyingSpace G) {dM dN : ℕ} (Q : CoverChainModel g dM) {ι : Type} [Fintype ι]
  (B : ChainHomologyBasis (TopCat.toSSet.obj W) ι) (hB : ∀ i, B.degree i≤dN)

local instance productModelBiproducts :
    HasFiniteBiproducts (ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ) := by
  have : HasFiniteProducts (ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ) := ⟨fun _ => inferInstance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

def productCoverModelEquivalence :
    HomotopyEquiv (matrixCoverRepChain (productCoverComplex (TopCat.toSSet.obj W) B Q.K))
      (equivariantSimplicialComplex (classifyingCoverSingularAction (e.hom ≫ topologicalProductFst X W ≫ g))) :=
  ((productCoverEquivalence (classifyingCoverSingularAction g)
      (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
      (TopCat.toSSet.obj W) B Q.K Q.equivalence).trans
    (equivariantEilenbergZilber (classifyingCoverSingularAction g)
      (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
      (TopCat.toSSet.obj W)).symm).trans
    (HomotopyEquiv.ofIso (equivariantSimplicialComplexIso
      (classifyingCoverSingularAction (e.hom ≫ topologicalProductFst X W ≫ g))
      (productFirstAction (classifyingCoverSingularAction g) (TopCat.toSSet.obj W))
      (productSingularIso e g) (productSingularIso_equivariant e g)).symm)

include hB in
theorem productCoverComplex_bounded (q : ℕ) (hq : dM+dN<q) :
    IsZero ((productCoverComplex (TopCat.toSSet.obj W) B Q.K).X q) := by
  have hz (i : ι) : IsZero ((shiftNat Q.K (B.degree i)).X q) := by
    have h : ((q-B.degree i : ℕ):ℤ)=(q:ℤ)-B.degree i := by have := hB i; omega
    refine IsZero.of_iso (Q.bounded (q-B.degree i) (by have := hB i; omega)) ?_
    exact Q.K.extendXIso naturalChainEmbedding (show naturalChainEmbedding.f (q-B.degree i)=_ from h)
  rw [IsZero.iff_id_eq_zero]
  have ht := congrArg (fun φ : productCoverComplex (TopCat.toSSet.obj W) B Q.K ⟶
      productCoverComplex (TopCat.toSSet.obj W) B Q.K => φ.f q)
    (biproduct.total (f:=fun i => shiftNat Q.K (B.degree i)))
  change _=𝟙 _ at ht
  rw [←ht,chain_sum_f]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [HomologicalComplex.comp_f,(hz i).eq_of_src ((biproduct.ι (fun i => shiftNat Q.K (B.degree i)) i).f q) 0,
    comp_zero]
  rfl

def productCoverModel : CoverChainModel (e.hom ≫ topologicalProductFst X W ≫ g) (dM+dN) where
  K := productCoverComplex (TopCat.toSSet.obj W) B Q.K
  bounded := productCoverComplex_bounded g Q B hB
  equivalence := productCoverModelEquivalence e g Q B

theorem productCoverModel_vertexValue (q : ℕ)
    (x : classifyingCoverSingular (e.hom ≫ topologicalProductFst X W ≫ g) _⦋q⦌) :
    ((productCoverModel e g Q B hB).equivalence.inv.f q).hom (Finsupp.single x 1) =
      ((productCoverBackward (classifyingCoverSingularAction g)
        (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
        (TopCat.toSSet.obj W) B Q.K Q.equivalence).f q).hom
        (tensorAlexanderWhitney (classifyingCoverSingular g) (TopCat.toSSet.obj W) q
          (Finsupp.single ((productSingularIso e g).hom.app _ x) 1)) := by
  change ((productCoverBackward _ _ _ _ _ _ _).f q).hom (tensorAlexanderWhitney _ _ q
    (Finsupp.mapDomain _ (Finsupp.single x 1)))=_
  rw [Finsupp.mapDomain_single]

omit [Fintype ι] in
theorem extendXIso_inv_eqToHom (K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ) (p : ℕ) (j j' : ℤ)
    (h : naturalChainEmbedding.f p=j) (h' : naturalChainEmbedding.f p=j')
    (a : (K.extend naturalChainEmbedding).X j=(K.extend naturalChainEmbedding).X j') :
    (K.extendXIso naturalChainEmbedding h).inv ≫ eqToHom a=(K.extendXIso naturalChainEmbedding h').inv := by
  have e : j=j' := h.symm.trans h'
  subst e
  rw [eqToHom_refl,Category.comp_id]

theorem coverShiftIncl_backward {S : SSet.{0}} (A : SimplicialGroupAction G S)
    (K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ)
    (E' : equivariantSimplicialComplex A ⟶ matrixCoverRepChain K) (d p q : ℕ) (h : naturalChainEmbedding.f p=(q:ℤ)-d) :
    coverShiftIncl A p ((q:ℤ)-d) ≫ (shiftNatMap E' d).f q ≫
        (mapShiftNatIso (matrixCoverRepFunctor (G:=G)) K d).inv.f q =
      E'.f p ≫ (matrixCoverRepFunctor (G:=G)).map (K.extendXIso naturalChainEmbedding h).inv := by
  change coverShiftIncl A p ((q:ℤ)-d) ≫ (extendMap E' naturalChainEmbedding).f ((q:ℤ)-d) ≫
    (mapExtendComponent (matrixCoverRepFunctor (G:=G)) naturalChainEmbedding K ((q:ℤ)-d)).inv=_
  rw [coverShiftIncl,dite_eq_left h,HomologicalComplex.extendMap_f E' naturalChainEmbedding h,
    mapExtendComponent_mem (matrixCoverRepFunctor (G:=G)) naturalChainEmbedding K h]
  simp only [Iso.trans_inv,Iso.symm_inv,Functor.mapIso_inv,Category.assoc,Iso.inv_hom_id_assoc]

theorem simplicialIso_app_surjective {S T : SSet.{0}} (i : S ≅ T) (m : SimplexCategoryᵒᵖ) (w : T.obj m) :
    ∃ x, i.hom.app m x=w :=
  ⟨i.inv.app m w,ConcreteCategory.congr_hom (i.inv_hom_id_app m) w⟩

theorem rep_map_chain {V : Type*} [Category V] {H : Type} [Group H] (F : V ⥤ Rep.{0} ℚ H) {A₀ A₁ A₂ A₃ A₄ A₅ : V}
    (a : A₀ ⟶ A₁) (u : A₁ ⟶ A₂) (v : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) (c : A₄ ⟶ A₅) (y : F.obj A₀) :
    (F.map c).hom ((F.map b).hom ((F.map (a ≫ u ≫ v)).hom y)) = (F.map (u ≫ v ≫ b ≫ c)).hom ((F.map a).hom y) := by
  simp only [CategoryTheory.Functor.map_comp]
  rfl

theorem productCoverModel_vertex (q : ℕ)
    (x : classifyingCoverSingular (e.hom ≫ topologicalProductFst X W ≫ g) _⦋q⦌) :
    coverVertex (productCoverModel e g Q B hB) q x =
      productVertex (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree) q
        ((productSingularIso e g).hom.app (op ⦋q⦌) x) := by
  apply coverMatrixUnitHom_ext
  rw [coverVertex_eval,coverVertexValue,productCoverModel_vertexValue]
  have key (f : ι → (coverMatrixUnit G ⟶ (matrixCoverModelExtended (productCoverModel e g Q B hB)).X q)) :
      ((matrixCoverRepFunctor (G:=G)).map (∑ i, f i)).hom (coverMatrixUnitGenerator (G:=G)) =
        ∑ i, ((matrixCoverRepFunctor (G:=G)).map (f i)).hom (coverMatrixUnitGenerator (G:=G)) := by
    rw [CategoryTheory.Functor.map_sum,Rep.sum_hom,Representation.IntertwiningMap.sum_apply]
  refine Eq.trans ?_ (key _).symm
  let w := (productSingularIso e g).hom.app (op ⦋q⦌) x
  let z := tensorAlexanderWhitney (classifyingCoverSingular g) (TopCat.toSSet.obj W) q (Finsupp.single w 1)
  let F := matrixCoverRepFunctor (G:=G)
  unfold productCoverBackward
  rw [chain_sum_f,Rep.sum_hom]
  erw [Representation.IntertwiningMap.sum_apply]
  refine Eq.trans (map_sum (coverExtendedRepDegreeIso (productCoverModel e g Q B hB) q).inv.hom _ Finset.univ) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  change (F.map ((productCoverComplex (TopCat.toSSet.obj W) B Q.K).extendXIso naturalChainEmbedding
        (naturalChainEmbedding_apply q)).inv).hom
      ((F.map ((biproduct.ι (fun i => shiftNat Q.K (B.degree i)) i).f q)).hom
        (((mapShiftNatIso F Q.K (B.degree i)).inv.f q).hom
          (((shiftNatMap Q.equivalence.inv (B.degree i)).f q).hom
            (((productSplitProjectionMap (classifyingCoverSingularAction g)
              (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
              (TopCat.toSSet.obj W) B i q)).hom z)))) = _
  by_cases hi : B.degree i ≤ q
  swap
  · rw [dite_eq_right hi]
    have h0 : ((productSplitProjectionMap (classifyingCoverSingularAction g)
        (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
        (TopCat.toSSet.obj W) B i q)).hom z=0 := by
      unfold productSplitProjectionMap
      rw [dite_eq_right hi]
      rfl
    have h1 : ((matrixCoverRepFunctor (G:=G)).map
        (0 : coverMatrixUnit G ⟶ (matrixCoverModelExtended (productCoverModel e g Q B hB)).X q)).hom
          (coverMatrixUnitGenerator (G:=G))=0 := by
      have h3 : (matrixCoverRepFunctor (G:=G)).map
          (0 : coverMatrixUnit G ⟶ (matrixCoverModelExtended (productCoverModel e g Q B hB)).X q)=0 :=
        CategoryTheory.Functor.map_zero _ _ _
      rw [h3]
      rfl
    refine Eq.trans ?_ h1.symm
    rw [h0]
    erw [map_zero,map_zero,map_zero,map_zero]
    rfl
  let p := q-B.degree i
  have hp : p+B.degree i=q := by omega
  have hj : naturalChainEmbedding.f p=(q:ℤ)-B.degree i := by
    rw [naturalChainEmbedding_apply]
    omega
  let x' := simplexRestriction (classifyingCoverSingular g) 0 p q (by omega) w.1
  let c := B.coord i (B.degree i)
    (Finsupp.single (simplexRestriction (TopCat.toSSet.obj W) p (B.degree i) q hp.le w.2) 1)
  have hz : tensorContract (classifyingCoverSingular g) (TopCat.toSSet.obj W) p (B.degree i)
      (B.coord i (B.degree i)) (z p (B.degree i) ⟨hp⟩) = c • Finsupp.single x' 1 := by
    change tensorContract _ _ p (B.degree i) (B.coord i (B.degree i))
      (Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single w 1)))=_
    rw [Finsupp.mapDomain_single,Finsupp.mapDomain_single,tensorContract_single]
    rfl
  have hP : ((productSplitProjectionMap (classifyingCoverSingularAction g)
        (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
        (TopCat.toSSet.obj W) B i q)).hom z =
      (coverShiftIncl (classifyingCoverSingularAction g) p ((q:ℤ)-B.degree i)).hom (c • Finsupp.single x' 1) := by
    refine (congrArg (fun φ => φ.hom z) (productSplitProjectionMap_eq (classifyingCoverSingularAction g)
      (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a))) (fun _ _ _ => rfl)
      (TopCat.toSSet.obj W) B i p q hp)).trans ?_
    exact congrArg (coverShiftIncl (classifyingCoverSingularAction g) p ((q:ℤ)-B.degree i)).hom hz
  have hS := congrArg (fun φ => φ.hom (c • Finsupp.single x' 1))
    (coverShiftIncl_backward (classifyingCoverSingularAction g) Q.K Q.equivalence.inv (B.degree i) p q hj)
  change ((mapShiftNatIso F Q.K (B.degree i)).inv.f q).hom (((shiftNatMap Q.equivalence.inv (B.degree i)).f q).hom
      ((coverShiftIncl (classifyingCoverSingularAction g) p ((q:ℤ)-B.degree i)).hom (c • Finsupp.single x' 1))) =
    (F.map (Q.K.extendXIso naturalChainEmbedding hj).inv).hom
      ((Q.equivalence.inv.f p).hom (c • Finsupp.single x' 1)) at hS
  rw [hP,hS]
  erw [map_smul,map_smul,map_smul,map_smul]
  rw [dite_eq_left hi]
  refine Eq.trans ?_ (congrArg (fun φ => (Rep.Hom.hom φ) (coverMatrixUnitGenerator (G:=G)))
    (map_rat_smul ((matrixCoverRepFunctor (G:=G)).mapAddHom) c _)).symm
  change _ = c • (F.map (vertexAt (coverAdjoint G) (matrixCoverEquivariantPath Q) p ((q:ℤ)-(B.degree i:ℤ)) x' ≫
    (productFrame Q.K B.degree).incl i (q:ℤ))).hom (coverMatrixUnitGenerator (G:=G))
  refine congrArg (c • ·) ?_
  have hX : (matrixCoverModelExtended Q).X (p:ℤ)=(matrixCoverModelExtended Q).X ((q:ℤ)-(B.degree i:ℤ)) := by
    have e : (p:ℤ)=(q:ℤ)-(B.degree i:ℤ) := by omega
    rw [e]
  have hI : (matrixCoverModelExtended Q).X ((q:ℤ)-(B.degree i:ℤ))=(shiftNat Q.K (B.degree i)).X q := rfl
  have hv : vertexAt (coverAdjoint G) (matrixCoverEquivariantPath Q) p ((q:ℤ)-(B.degree i:ℤ)) x' =
      coverVertex Q p x' ≫ eqToHom hX := dite_eq_left (by omega)
  rw [hv,productFrame_incl Q.K B.degree i q hI]
  refine Eq.trans ?_ ((congrArg (fun φ => (Rep.Hom.hom (F.map φ)) (coverMatrixUnitGenerator (G:=G)))
    (Category.assoc (coverVertex Q p x') (eqToHom hX) (eqToHom hI ≫
      (biproduct.ι (fun i => shiftNat Q.K (B.degree i)) i).f q ≫
      ((productCoverComplex (TopCat.toSSet.obj W) B Q.K).extendXIso naturalChainEmbedding
        (naturalChainEmbedding_apply q)).inv))).trans
    (congrArg (fun φ => (Rep.Hom.hom φ) (coverMatrixUnitGenerator (G:=G))) (F.map_comp _ _))).symm
  change _ = (F.map (eqToHom hX ≫ eqToHom hI ≫ (biproduct.ι (fun i => shiftNat Q.K (B.degree i)) i).f q ≫
      ((productCoverComplex (TopCat.toSSet.obj W) B Q.K).extendXIso naturalChainEmbedding
        (naturalChainEmbedding_apply q)).inv)).hom
    ((F.map (coverVertex Q p x')).hom (coverMatrixUnitGenerator (G:=G)))
  rw [coverVertex_eval,coverVertexValue]
  have key : (Q.K.extendXIso naturalChainEmbedding hj).inv =
      (Q.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply p)).inv ≫ eqToHom hX ≫ eqToHom hI := by
    have k1 := extendXIso_inv_eqToHom Q.K p (p:ℤ) ((q:ℤ)-(B.degree i:ℤ)) (naturalChainEmbedding_apply p) hj hX
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom hI) k1).symm
    exact (Category.comp_id _).symm
  rw [key]
  exact rep_map_chain F _ (eqToHom hX) (eqToHom hI) _ _ _

include hB in
theorem productCoverModel_vertex_equivariant (n : ℕ) (a : G)
    (w : (simplicialProduct (classifyingCoverSingular g) (TopCat.toSSet.obj W)) _⦋n⦌)
    (e : Y ≅ topologicalProduct X W) :
    productVertex (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree) n
        (@SMul.smul G _ ((productFirstAction (classifyingCoverSingularAction g)
          (TopCat.toSSet.obj W)).action n).toSMul a w) =
      coverMatrixUnitAction a ≫
        productVertex (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree) n w := by
  obtain ⟨x,rfl⟩ := simplicialIso_app_surjective (productSingularIso e g) (op ⦋n⦌) w
  rw [←productSingularIso_equivariant,←productCoverModel_vertex e g Q B hB,
    ←productCoverModel_vertex e g Q B hB]
  exact coverVertex_equivariant _ _ _ _

include hB in
theorem productCoverModel_vertex_boundary (e : Y ≅ topologicalProduct X W) (n : ℕ)
    (w : (simplicialProduct (classifyingCoverSingular g) (TopCat.toSSet.obj W)) _⦋n+1⦌) :
    productVertex (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree) (n+1) w ≫
        ((productCoverComplex (TopCat.toSSet.obj W) B Q.K).extend naturalChainEmbedding).d (n+1 : ℕ) n =
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val •
        productVertex (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree) n
          ((simplicialProduct (classifyingCoverSingular g) (TopCat.toSSet.obj W)).δ i w) := by
  obtain ⟨x,rfl⟩ := simplicialIso_app_surjective (productSingularIso e g) (op ⦋n+1⦌) w
  rw [←productCoverModel_vertex e g Q B hB]
  refine (coverVertex_boundary (productCoverModel e g Q B hB) n x).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [productCoverModel_vertex e g Q B hB,SSet.δ_naturality_apply]
  rfl

include hB in
theorem productCoverModel_vertex_degreeZero (e : Y ≅ topologicalProduct X W)
    (w : (simplicialProduct (classifyingCoverSingular g) (TopCat.toSSet.obj W)) _⦋0⦌) :
    productVertex (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree) 0 w ≫
      ((productCoverComplex (TopCat.toSSet.obj W) B Q.K).extend naturalChainEmbedding).d 0 (-1)=0 := by
  obtain ⟨x,rfl⟩ := simplicialIso_app_surjective (productSingularIso e g) (op ⦋0⦌) w
  rw [←productCoverModel_vertex e g Q B hB]
  exact (matrixCoverEquivariantPath (productCoverModel e g Q B hB)).degreeZero x

include hB in
def productCoverPath (e : Y ≅ topologicalProduct X W) :
    EquivariantProjectiveChainMap (productFirstAction (classifyingCoverSingularAction g) (TopCat.toSSet.obj W))
      (coverAdjoint G) (matrixCoverModelExtended (productCoverModel e g Q B hB)) :=
  productPath (coverAdjoint G) (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree)
    (fun n a w => productCoverModel_vertex_equivariant g Q B hB n a w e)
    (productCoverModel_vertex_boundary g Q B hB e)
    (productCoverModel_vertex_degreeZero g Q B hB e)

def productBaseMap : TopCat.toSSet.obj Y ⟶ simplicialProduct (TopCat.toSSet.obj X) (TopCat.toSSet.obj W) :=
  TopCat.toSSet.map e.hom ≫ (singularProductIso X W).hom

theorem productCoverModel_diagonal (q : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj Y) q) :
    projectiveDiagonal (classifyingCoverSingularAction (e.hom ≫ topologicalProductFst X W ≫ g)) (coverAdjoint G)
        (matrixCoverEquivariantPath (productCoverModel e g Q B hB))
        (classifyingCoverSingularFreeOrbit (e.hom ≫ topologicalProductFst X W ≫ g)) q c =
      projectiveDiagonal (productFirstAction (classifyingCoverSingularAction g) (TopCat.toSSet.obj W))
        (coverAdjoint G) (productCoverPath g Q B hB e)
        (productFirstOrbit (classifyingCoverSingularFreeOrbit g) (TopCat.toSSet.obj W)) q
        (freeSimplicialMap (productBaseMap e) q c) := by
  have hpath : matrixCoverEquivariantPath (productCoverModel e g Q B hB) =
      EquivariantProjectiveChainMap.pull _ (coverAdjoint G) (productCoverPath g Q B hB e)
        (productSingularIso e g).hom (productSingularIso_equivariant e g) := by
    unfold matrixCoverEquivariantPath EquivariantProjectiveChainMap.pull productCoverPath productPath
    congr 1
    funext n x
    exact productCoverModel_vertex e g Q B hB n x
  rw [hpath]
  exact projectiveDiagonal_pull _ (coverAdjoint G) (productCoverPath g Q B hB e)
    (productFirstOrbit (classifyingCoverSingularFreeOrbit g) (TopCat.toSSet.obj W))
    (productSingularIso e g).hom (productSingularIso_equivariant e g)
    (classifyingCoverSingularFreeOrbit (e.hom ≫ topologicalProductFst X W ≫ g)) (productBaseMap e) rfl q c

end Model

section Fundamental

variable {dM dN : ℕ} (M : ClosedOrientedManifold.{0} dM) (N : ClosedOrientedManifold.{0} dN)

theorem tensorPureCycle_boundary_cast {S T : SSet.{0}} (p r q : ℕ) (hq : p+r=q) (a : simplicialCycles S p)
    (b : simplicialCycles T r) (j : ℕ) (h : q=j+1) :
    tensorTotalBoundary S T j (h ▸ tensorTotalInsert S T p r q hq (tensorPureChain S T p r a.1 b.1))=0 := by
  subst h
  exact tensorPureCycle_boundary a.1 b.1 a.2 b.2 j hq

theorem freeSingularHomologyIso_fundamental {n : ℕ} (K : ClosedOrientedManifold.{0} n) :
    (freeSingularHomologyIso K.space n).hom (chainClass _ n K.fundamentalFreeCycleData) =
      K.rationalFundamentalClass := by
  rw [K.fundamentalFreeCycle_class]
  exact ConcreteCategory.congr_hom (((homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
    (simpChainFreeComplexIso (TopCat.toSSet.obj K.space))).hom_inv_id) _

theorem productFundamentalCycle_homologous (P : ClosedOrientedManifold.{0} (dM+dN))
    (e : P.space ≅ topologicalProduct M.space N.space)
    (hfund : rationalHomologyMap e.hom (dM+dN) P.rationalFundamentalClass=productRationalFundamentalClass M N) :
    ∃ w : freeSimplicialChain (simplicialProduct (TopCat.toSSet.obj M.space) (TopCat.toSSet.obj N.space))
        (dM+dN+1),
      freeSimplicialBoundary _ (dM+dN) w =
        freeSimplicialMap (productBaseMap e) (dM+dN) P.fundamentalFreeCycle -
          simplicialCrossProduct (TopCat.toSSet.obj M.space) (TopCat.toSSet.obj N.space) (dM+dN)
            (tensorTotalInsert _ _ dM dN (dM+dN) rfl
              (tensorPureChain _ _ dM dN M.fundamentalFreeCycle N.fundamentalFreeCycle)) := by
  let a : simplicialCycles (TopCat.toSSet.obj M.space) dM := M.fundamentalFreeCycleData
  let b : simplicialCycles (TopCat.toSSet.obj N.space) dN := N.fundamentalFreeCycleData
  let z : simplicialCycles (TopCat.toSSet.obj P.space) (dM+dN) := P.fundamentalFreeCycleData
  have h1 : homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map e.hom)) (dM+dN) (chainClass _ _ z) =
      homologyMap (freeSingularProductIso M.space N.space).inv (dM+dN)
        (simplicialPureCrossClass (dM+dN) dM dN rfl a b) := by
    apply (freeSingularHomologyIso (topologicalProduct M.space N.space) (dM+dN)).toLinearEquiv.injective
    change (freeSingularHomologyIso (topologicalProduct M.space N.space) (dM+dN)).hom _ =
      (freeSingularHomologyIso (topologicalProduct M.space N.space) (dM+dN)).hom _
    have hn := ConcreteCategory.congr_hom (freeSingularHomologyIso_natural e.hom (dM+dN))
      (chainClass _ _ z)
    refine hn.trans ?_
    change rationalHomologyMap e.hom (dM+dN) ((freeSingularHomologyIso P.space (dM+dN)).hom
      (chainClass _ _ z))=_
    rw [freeSingularHomologyIso_fundamental P,hfund]
    have hc := rationalHomologyCrossProduct_pure M.space N.space dM dN a b
    rw [freeSingularHomologyIso_fundamental M,freeSingularHomologyIso_fundamental N] at hc
    exact hc
  have h2 : homologyMap (freeSimplicialComplexMap (productBaseMap e)) (dM+dN) (chainClass _ _ z) =
      simplicialPureCrossClass (dM+dN) dM dN rfl a b := by
    have hm : freeSimplicialComplexMap (productBaseMap e) =
        freeSimplicialComplexMap (TopCat.toSSet.map e.hom) ≫ (freeSingularProductIso M.space N.space).hom := by
      apply HomologicalComplex.Hom.ext
      funext n
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext'
      intro x
      apply LinearMap.ext_ring
      change freeSimplicialMap (productBaseMap e) n (Finsupp.single x 1) =
        freeSimplicialMap (singularProductIso M.space N.space).hom n
          (freeSimplicialMap (TopCat.toSSet.map e.hom) n (Finsupp.single x 1))
      rw [freeSimplicialMap_single,freeSimplicialMap_single,freeSimplicialMap_single]
      rfl
    rw [hm,homologyMap_comp]
    refine (congrArg (homologyMap (freeSingularProductIso M.space N.space).hom (dM+dN)) h1).trans ?_
    exact ConcreteCategory.congr_hom (((homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (dM+dN)).mapIso
      (freeSingularProductIso M.space N.space)).inv_hom_id) _
  rw [chainClass_natural] at h2
  obtain ⟨w,hw⟩ := (chainClass_eq_iff_boundary _ _ _ _).mp h2
  refine ⟨w,?_⟩
  simp only [freeSimplicialComplex,ChainComplex.of_d,ModuleCat.hom_ofHom] at hw
  exact hw

variable {G : Type} [Group G] (g : M.space ⟶ classifyingSpace G) (Q : MatrixCoverModel M g)
  {ι : Type} [Fintype ι] (B : ChainHomologyBasis (TopCat.toSSet.obj N.space) ι) (hB : ∀ i, B.degree i≤dN)

theorem productCoverModel_fundamentalDiagonal (P : ClosedOrientedManifold.{0} (dM+dN))
    (e : P.space ≅ topologicalProduct M.space N.space)
    (hfund : rationalHomologyMap e.hom (dM+dN) P.rationalFundamentalClass=productRationalFundamentalClass M N) :
    ∃ H : GradedPairing (coverAdjoint G) (matrixCoverModelExtended (productCoverModel e g Q B hB))
        ((dM+dN+1 : ℕ):ℤ), ∀ t : GradingIndex ((dM+dN : ℕ):ℤ),
      coverMatrixDiagonal (M:=P) (productCoverModel e g Q B hB) t =
        (show GradedPairing (coverAdjoint G) (matrixCoverModelExtended (productCoverModel e g Q B hB))
            ((dM+dN : ℕ):ℤ) from formPairing (coverAdjoint G) (productFrame Q.K B.degree) (dN:ℤ)
            (fun i j => cupChainEval (TopCat.toSSet.obj N.space) (B.degree i) (B.degree j) (B.coord i (B.degree i))
              (B.coord j (B.degree j)) dN N.fundamentalFreeCycle)
            (dM:ℤ) ((dM+dN : ℕ):ℤ) (by omega) (coverMatrixDiagonal (M:=M) Q)) t +
          pairingBoundary (coverAdjoint G) (matrixCoverModelExtended (productCoverModel e g Q B hB))
            ((dM+dN+1 : ℕ):ℤ) H ⟨t.val,by have _ht := t.property; omega⟩ := by
  obtain ⟨w,hw⟩ := productFundamentalCycle_homologous M N P e hfund
  let L := productCoverPath g Q B hB e
  let O := productFirstOrbit (classifyingCoverSingularFreeOrbit g) (TopCat.toSSet.obj N.space)
  let c := simplicialCrossProduct (TopCat.toSSet.obj M.space) (TopCat.toSSet.obj N.space) (dM+dN)
    (tensorTotalInsert _ _ dM dN (dM+dN) rfl
      (tensorPureChain _ _ dM dN M.fundamentalFreeCycle N.fundamentalFreeCycle))
  obtain ⟨H,hH⟩ := productPath_diagonal_cycle (classifyingCoverSingularFreeOrbit g) (coverAdjoint G)
    (matrixCoverEquivariantPath Q) B (productFrame Q.K B.degree)
    (fun n a u => productCoverModel_vertex_equivariant g Q B hB n a u e)
    (productCoverModel_vertex_boundary g Q B hB e) (productCoverModel_vertex_degreeZero g Q B hB e)
    (fun _ => rfl) (fun a => TopCat.toSSet.map (TopCat.ofHom (classifyingCoverTranslate g a)))
    (fun _ _ _ => rfl) dN (dM+dN) dM rfl M.fundamentalFreeCycle N.fundamentalFreeCycle
    (tensorPureCycle_boundary_cast dM dN (dM+dN) rfl M.fundamentalFreeCycleData N.fundamentalFreeCycleData)
  refine ⟨(show GradedPairing (coverAdjoint G) (matrixCoverModelExtended (productCoverModel e g Q B hB))
    ((dM+dN+1 : ℕ):ℤ) from H) + (show GradedPairing (coverAdjoint G)
      (matrixCoverModelExtended (productCoverModel e g Q B hB)) ((dM+dN+1 : ℕ):ℤ) from
        projectiveDiagonal _ (coverAdjoint G) L O (dM+dN+1) w),fun t => ?_⟩
  have h1 : coverMatrixDiagonal (M:=P) (productCoverModel e g Q B hB) t =
      projectiveDiagonal _ (coverAdjoint G) L O (dM+dN)
        (freeSimplicialMap (productBaseMap e) (dM+dN) P.fundamentalFreeCycle) t :=
    congrFun (productCoverModel_diagonal e g Q B hB (dM+dN) P.fundamentalFreeCycle) t
  have h2 : projectiveDiagonal _ (coverAdjoint G) L O (dM+dN)
        (freeSimplicialMap (productBaseMap e) (dM+dN) P.fundamentalFreeCycle) t =
      projectiveDiagonal _ (coverAdjoint G) L O (dM+dN) c t +
        projectiveDiagonal _ (coverAdjoint G) L O (dM+dN) (freeSimplicialBoundary _ (dM+dN) w) t := by
    rw [hw]
    have a := congrFun ((projectiveDiagonalAddHom _ (coverAdjoint G) L O (dM+dN)).map_add c
      (freeSimplicialMap (productBaseMap e) (dM+dN) P.fundamentalFreeCycle-c)) t
    rw [add_sub_cancel] at a
    exact a
  have h3 := projectiveDiagonal_boundary _ (coverAdjoint G) L O (dM+dN) w t
  rw [h1,h2,←h3,map_add,Pi.add_apply,←add_assoc]
  exact congrArg₂ (·+·) (hH t) rfl

end Fundamental

end Novikov
