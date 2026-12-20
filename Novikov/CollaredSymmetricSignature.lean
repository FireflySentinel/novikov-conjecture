module

public import Novikov.ChainStrictification
public import Novikov.SymmetricSignatureAssemblyPreimage
public import Novikov.SurgeryRelative
public import Novikov.ComplexSymmetricSignature
public import Novikov.FinitePairSupport
public import Novikov.StableHurewiczBottom
public import Novikov.ProjectiveAdEdgeComparison
public import Novikov.ProjectiveAWExchange
public import Novikov.OrbitAlexanderWhitneyHomotopy
public import Novikov.MatrixCoverCapFormula
public import Novikov.MatrixCoverDualComplex
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Representation HomologicalComplex Opposite Novikov.AdditiveAdjoint
open scoped Classical Simplicial

namespace Novikov

universe u v w

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  CategoryTheory.Abelian.hasFiniteBiproducts

section SimplicialComposition

variable {G : Type u} [Group G] {S T U : SSet.{u}} {A : SimplicialGroupAction G S}
    {B : SimplicialGroupAction G T} {C : SimplicialGroupAction G U}

theorem freeSimplicialMap_of_comp (f : S ⟶ T) (f' : T ⟶ U) (f'' : S ⟶ U) (h : f ≫ f' = f'')
    (n : ℕ) (c : freeSimplicialChain S n) :
    freeSimplicialMap f' n (freeSimplicialMap f n c) = freeSimplicialMap f'' n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x r =>
    rw [freeSimplicialMap_single,freeSimplicialMap_single,freeSimplicialMap_single,← h]
    all_goals rfl

theorem equivariantSimplicialMap_of_comp (f : S ⟶ T) (hf) (f' : T ⟶ U) (hf') (f'' : S ⟶ U) (hf'')
    (h : f ≫ f' = f'') :
    equivariantSimplicialMap A B f hf ≫ equivariantSimplicialMap B C f' hf' =
      equivariantSimplicialMap A C f'' hf'' := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  exact freeSimplicialMap_of_comp f f' f'' h n c

theorem equivariantSimplicialMap_of_eq_id (f : S ⟶ S) (hf) (h : f = 𝟙 S) :
    equivariantSimplicialMap A A f hf = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  change freeSimplicialMap f n c = c
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single x r =>
    rw [freeSimplicialMap_single,h]
    all_goals rfl

end SimplicialComposition

section CoverHomeomorphism

variable {G : Type} [Group G] {X Y : TopCat.{0}} (h : Y ≅ X) (g : X ⟶ classifyingSpace G)

def classifyingCoverHomeoInv : classifyingCoverTop g ⟶ classifyingCoverTop (h.hom ≫ g) :=
  TopCat.ofHom ⟨fun z => ⟨(h.inv z.val.1,z.val.2),
      (congrArg (classifyingModelMap g) (ConcreteCategory.congr_hom h.inv_hom_id z.val.1)).trans
        z.property⟩,
    ((h.inv.hom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem classifyingCoverHomeoInv_map :
    classifyingCoverHomeoInv h g ≫ classifyingCoverMap g h.hom = 𝟙 _ := by
  ext z
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h.inv_hom_id z.val.1) rfl)

theorem classifyingCoverMap_homeoInv :
    classifyingCoverMap g h.hom ≫ classifyingCoverHomeoInv h g = 𝟙 _ := by
  ext z
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h.hom_inv_id z.val.1) rfl)

theorem classifyingCoverHomeoInv_equivariant (p : ℕ) (a : G) (x : classifyingCoverSingular g _⦋p⦌) :
    (TopCat.toSSet.map (classifyingCoverHomeoInv h g)).app _
        (@SMul.smul G _ ((classifyingCoverSingularAction g).action p).toSMul a x) =
      @SMul.smul G _ ((classifyingCoverSingularAction (h.hom ≫ g)).action p).toSMul a
        ((TopCat.toSSet.map (classifyingCoverHomeoInv h g)).app _ x) := by
  have he : TopCat.ofHom (classifyingCoverTranslate g a) ≫ classifyingCoverHomeoInv h g =
      classifyingCoverHomeoInv h g ≫ TopCat.ofHom (classifyingCoverTranslate (h.hom ≫ g) a) := rfl
  have he' := congrArg TopCat.toSSet.map he
  simp only [Functor.map_comp] at he'
  exact ConcreteCategory.congr_hom (NatTrans.congr_app he' (op ⦋p⦌)) x

def classifyingCoverHomeoChainIso :
    equivariantSimplicialComplex (classifyingCoverSingularAction g) ≅
      equivariantSimplicialComplex (classifyingCoverSingularAction (h.hom ≫ g)) where
  hom := equivariantSimplicialMap (classifyingCoverSingularAction g)
    (classifyingCoverSingularAction (h.hom ≫ g)) (TopCat.toSSet.map (classifyingCoverHomeoInv h g))
    (classifyingCoverHomeoInv_equivariant h g)
  inv := equivariantSimplicialMap (classifyingCoverSingularAction (h.hom ≫ g))
    (classifyingCoverSingularAction g) (TopCat.toSSet.map (classifyingCoverMap g h.hom))
    (classifyingCoverMap_simplicialEquivariant g h.hom)
  hom_inv_id := by
    have he : TopCat.toSSet.map (classifyingCoverHomeoInv h g) ≫
        TopCat.toSSet.map (classifyingCoverMap g h.hom) = 𝟙 _ := by
      rw [← Functor.map_comp,classifyingCoverHomeoInv_map,CategoryTheory.Functor.map_id]
    rw [equivariantSimplicialMap_of_comp (C:=classifyingCoverSingularAction g) _ _ _ _ (𝟙 _)
      (fun _ _ _ => rfl) he]
    exact equivariantSimplicialMap_of_eq_id _ _ rfl
  inv_hom_id := by
    have he : TopCat.toSSet.map (classifyingCoverMap g h.hom) ≫
        TopCat.toSSet.map (classifyingCoverHomeoInv h g) = 𝟙 _ := by
      rw [← Functor.map_comp,classifyingCoverMap_homeoInv,CategoryTheory.Functor.map_id]
    rw [equivariantSimplicialMap_of_comp (C:=classifyingCoverSingularAction (h.hom ≫ g)) _ _ _ _ (𝟙 _)
      (fun _ _ _ => rfl) he]
    exact equivariantSimplicialMap_of_eq_id _ _ rfl

end CoverHomeomorphism

section PathMaps

variable {C : Type w} [Category.{v} C] [Preadditive C] [CategoryTheory.Linear ℚ C]
    {G : Type u} [Group G] {S : SSet.{u}} (A : SimplicialGroupAction G S) (d : AdditiveAdjoint C)
    {X : ProjectiveChain (C:=C)}

theorem equivariantProjectiveChainMap_ext (L₁ L₂ : EquivariantProjectiveChainMap A d X)
    (hu : L₁.unit = L₂.unit) (hp : HEq L₁.unitPairing L₂.unitPairing)
    (ha : HEq L₁.action L₂.action) (hv : HEq L₁.vertex L₂.vertex) : L₁ = L₂ := by
  cases L₁
  cases L₂
  dsimp at hu hp ha hv
  subst hu
  cases hp
  cases ha
  cases hv
  rfl

theorem orbitFamilyPairing_map {Y : ProjectiveChain (C:=C)} {S' : SSet.{u}}
    {A' : SimplicialGroupAction G S'} (L : EquivariantProjectiveChainMap A d Y)
    (L' : EquivariantProjectiveChainMap A' d X) (g : X ⟶ Y) (a : S' ⟶ S)
    (ha : ∀ n t x, a.app _ (@SMul.smul G _ (A'.action n).toSMul t x) =
      @SMul.smul G _ (A.action n).toSMul t (a.app _ x))
    (hg : L'.push A' d g = L.pull A d a ha) (r : ℕ) (x : pairOrbitTotal A' r)
    (t : GradingIndex (r:ℤ)) :
    orbitFamilyPairing A d L r (pairOrbitTotalMap a ha r x) t =
      projectiveAdjoint d (g.f t.val.1) ≫ orbitFamilyPairing A' d L' r x t ≫ g.f t.val.2 := by
  obtain ⟨⟨i,j⟩,ht⟩ := t
  change i+j=(r:ℤ) at ht
  change orbitFamilyPairingComponent A d L r (pairOrbitTotalMap a ha r x) ⟨(i,j),ht⟩ =
    projectiveAdjoint d (g.f i) ≫ orbitFamilyPairingComponent A' d L' r x ⟨(i,j),ht⟩ ≫ g.f j
  by_cases hi : i<0
  · rw [orbitFamilyPairingComponent_neg_left A d L _ _ _ hi,
      orbitFamilyPairingComponent_neg_left A' d L' _ _ _ hi,zero_comp,comp_zero]
  by_cases hj : j<0
  · rw [orbitFamilyPairingComponent_neg_right A d L _ _ _ hj,
      orbitFamilyPairingComponent_neg_right A' d L' _ _ _ hj,zero_comp,comp_zero]
  obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hj)
  rw [orbitFamilyPairingComponent_nat A d L p q r (by omega),
    orbitFamilyPairingComponent_nat A' d L' p q r (by omega)]
  change diagonalOrbitToPairing A d L p q (diagonalOrbitMap a ha p q (x p q ⟨by omega⟩)) = _
  rw [← diagonalOrbitToPairing_pull A d L a ha,← hg,diagonalOrbitToPairing_push]

theorem map_exchange_comp {E : Type w} [Category.{v} E] [Preadditive E]
    {E' : Type*} [Category E'] [Preadditive E'] (R : E ⥤ E') [R.Additive] {Z V : E} {T : E'}
    (a b c e k : Z ⟶ V) (m : ℤ) (t : R.obj V ⟶ T) (h : a + (b + m • c) = e - k)
    (hk : R.map k ≫ t = 0) :
    R.map a ≫ t + (R.map b ≫ t + m • (R.map c ≫ t)) = R.map e ≫ t := by
  have h1 := congrArg (fun q => R.map q ≫ t) h
  simp only [Functor.map_add,Functor.map_sub,Functor.map_zsmul,add_comp,sub_comp,
    Preadditive.zsmul_comp,hk,sub_zero] at h1
  exact h1

end PathMaps

section Cap

variable {G : Type} [Group G] {X : TopCat.{0}} {f : X ⟶ classifyingSpace G} {m : ℕ}
    (Q : CoverChainModel f m)

theorem coverChainModel_cap (p q n : ℕ) (h : p+q=n)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    (matrixCoverRepFunctor (G:=G)).map
        (diagonalOrbitToPairing (classifyingCoverSingularAction f) (coverAdjoint G)
          (matrixCoverEquivariantPath Q) p q
          (orbitAlexanderWhitneyComponent (classifyingCoverSingularFreeOrbit f) p q n h c)) ≫
        (coverExtendedRepDegreeIso Q q).hom =
      (coverMatrixDualRepIso ((matrixCoverModelExtended Q).X p)).hom ≫
        repGroupDualMap (coverExtendedRepDegreeIso Q p).inv ≫
        repGroupDualMap (Q.equivalence.inv.f p) ≫
        groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n h c ≫ Q.equivalence.inv.f q := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact coverOrbitPairing_cap_formula Q p q
    (orbitAlexanderWhitneyComponent (classifyingCoverSingularFreeOrbit f) p q n h c) x

theorem coverChainModel_diagonal_transport (N p q n : ℕ) (hn : p+q=n)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) (hc : n=N)
    (a b : ℤ) (hab : a+b=N) (ha : a=p) (hb : naturalChainEmbedding.f q=b) :
    (matrixCoverRepFunctor (G:=G)).map
        (projectiveDiagonal (classifyingCoverSingularAction f) (coverAdjoint G)
          (matrixCoverEquivariantPath Q) (classifyingCoverSingularFreeOrbit f) n c
          ⟨(a,b),by change a+b=(n:ℤ); omega⟩) ≫
        (matrixCoverRepFunctor (G:=G)).map (Q.K.extendXIso naturalChainEmbedding hb).hom =
      eqToHom (congrArg (fun i => (matrixCoverRepFunctor (G:=G)).obj
          (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended Q).X i))) ha) ≫
        (coverMatrixDualRepIso ((matrixCoverModelExtended Q).X p)).hom ≫
        repGroupDualMap (coverExtendedRepDegreeIso Q p).inv ≫
        repGroupDualMap (Q.equivalence.inv.f p) ≫
        groupRingCapMap (classifyingCoverSingularFreeOrbit f) p q n hn c ≫ Q.equivalence.inv.f q := by
  subst hb a
  rw [eqToHom_refl,Category.id_comp]
  exact (congrArg (fun k => (matrixCoverRepFunctor (G:=G)).map k ≫ (coverExtendedRepDegreeIso Q q).hom)
    (projectiveDiagonalComponent_nat (classifyingCoverSingularAction f) (coverAdjoint G)
      (matrixCoverEquivariantPath Q) (classifyingCoverSingularFreeOrbit f) p q n hn c)).trans
    (coverChainModel_cap Q p q n hn c)

end Cap

theorem composite_middle_cancel {E : Type w} [Category.{v} E] {X Y Z P T : E}
    (a : X ⟶ Y) (b : Y ⟶ Z) (e : P ≅ Z) (r : Z ⟶ T) :
    a ≫ (b ≫ e.inv) ≫ e.hom ≫ r = a ≫ b ≫ r := by
  rw [Category.assoc,e.inv_hom_id_assoc]

theorem composite_tail_zero {E : Type w} [Category.{v} E] [Preadditive E] {X Y Z T U : E}
    (a : X ⟶ Y) (b : Y ⟶ Z) (i : Z ⟶ T) (q : T ⟶ U) (h : i ≫ q = 0) : (a ≫ b ≫ i) ≫ q = 0 := by
  rw [Category.assoc,Category.assoc,h,comp_zero,comp_zero]

theorem composite_through_cancel {E : Type w} [Category.{v} E]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ Y P P' Z : E} (α : X₀ ⟶ X₁) (β : X₁ ⟶ X₂) (γ : X₂ ⟶ X₃)
    (δ : X₃ ⟶ X₄) (c c₀ : X₄ ⟶ X₅) (φq : X₅ ⟶ X₆) (πq : X₆ ⟶ X₇) (πC : X₅ ⟶ Y) (φb : Y ⟶ X₇)
    (z : X₇ ⟶ Z) (iso : X₀ ⟶ X₃) (e : P ≅ X₄) (g : P' ≅ Y) (hD : iso = α ≫ β ≫ γ)
    (hπ : φq ≫ πq = πC ≫ φb) (hcap : c ≫ πC = c₀ ≫ πC) :
    α ≫ β ≫ γ ≫ δ ≫ (c ≫ φq) ≫ πq ≫ z =
      iso ≫ (δ ≫ e.inv) ≫ e.hom ≫ (c₀ ≫ πC ≫ g.inv) ≫ g.hom ≫ φb ≫ z := by
  subst hD
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [reassoc_of% hπ,reassoc_of% hcap]

section LeadingTerm

theorem relativeStructure_homotopyEquiv_of_leading {G : Type} [Group G]
    {X Y : ProjectiveChain (C:=CoverMatrixCategory G)} (d : AdditiveAdjoint (CoverMatrixCategory G))
    {g : X ⟶ Y} {N : ℤ} (s : d.RelativeSymmetricStructure g N)
    (hX : ∀ i, i < 0 → IsZero (X.X i)) (hY : ∀ i, i < 0 → IsZero (Y.X i))
    (hYN : ∀ i, N < i → IsZero (Y.X i))
    {E : ChainComplex (Rep ℚ G) ℤ}
    {τ : ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).obj Y ⟶ E}
    (splitF : DegreewiseSplit
      (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).map g) τ)
    (hV : ∀ V : ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).obj
          (d.projectiveDualChain N Y) ⟶ E,
      (∀ i, V.f i = (matrixCoverRepFunctor (G:=G)).map
          (s.leading ⟨(N-i,i),by dsimp; omega⟩) ≫ τ.f i) →
        QuasiIso (restrictionMap V (reverseChainEmbedding N))) :
    HomologicalComplex.homotopyEquivalences _ _ (d.relativeStructureChainMap s) := by
  let R := matrixCoverRepFunctor (G:=G)
  let FZ := R.mapHomologicalComplex (.down ℤ)
  apply homotopyEquivalences_of_map R
  let f' := FZ.map (relativeStructureChainMap d s)
  let coneIso := HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso g R
  let τ' := coneIso.hom ≫ coneSplitMonoQuotientMap splitF
  have hτ' : HomologicalComplex.homotopyEquivalences _ _ τ' := by
    obtain ⟨e,he⟩ := coneSplitMonoQuotientMap_equiv splitF
    refine ⟨(HomotopyEquiv.ofIso coneIso).trans e,?_⟩
    change coneIso.hom ≫ e.hom = τ'
    rw [he]
  have hproj (P₀ : Karoubi (CoverMatrixCategory G)) : Projective (R.obj P₀) :=
    matrixCoverRepFunctor_projective P₀
  have hcone (i : ℤ) (hi : i<0) : IsZero ((homotopyCofiber g).X i) := by
    have hr' : (ComplexShape.down ℤ).Rel i (i-1) := by
      change i-1+1=i
      omega
    apply (IsZero.iff_id_eq_zero _).mpr
    apply homotopyCofiber.ext_from_X g (i-1) i hr'
    · exact (hX (i-1) (by omega)).eq_of_src _ _
    · exact (hY i hi).eq_of_src _ _
  have hdual (i : ℤ) (hi : i<0) : IsZero ((projectiveDualChain d N Y).X i) := by
    have h0 := hYN (N-i) (by omega)
    change IsZero (projectiveDualObj d (Y.X (N-i)))
    rw [IsZero.iff_id_eq_zero] at h0 ⊢
    rw [← projectiveAdjoint_id,h0,projectiveAdjoint_zero]
  apply homotopyEquivalences_of_quasiIso_reverse f' N (fun i => hproj _) (fun i => hproj _)
    (fun i hi => R.map_isZero (hdual i hi)) (fun i hi => R.map_isZero (hcone i hi))
  have hτ'q := quasiIso_restriction_of_homotopyEquivalence τ' hτ' N
  let V := f' ≫ τ'
  suffices hV' : QuasiIso (restrictionMap V (reverseChainEmbedding N)) by
    have : QuasiIso (restrictionMap f' (reverseChainEmbedding N) ≫
        restrictionMap τ' (reverseChainEmbedding N)) := hV'
    exact quasiIso_of_comp_right _ (restrictionMap τ' (reverseChainEmbedding N))
  refine hV V ?_
  intro i
  have hr' : (ComplexShape.down ℤ).Rel i (i-1) := by
    change i-1+1=i
    omega
  have hinl : R.map (homotopyCofiber.inlX g (i-1) i hr') ≫ coneIso.hom.f i =
      homotopyCofiber.inlX (FZ.map g) (i-1) i hr' := by
    change _ ≫ (homotopyCofiber.mapHomologicalComplexObjXIso g R i).hom = _
    rw [← homotopyCofiber.inlX_mapHomologicalComplexObjXIso_inv_assoc,Iso.inv_hom_id]
    exact Category.comp_id _
  have hinr : R.map (homotopyCofiber.inrX g i) ≫ coneIso.hom.f i =
      homotopyCofiber.inrX (FZ.map g) i :=
    homotopyCofiber.map_inrX_mapHomologicalComplexObjXIso_hom g R i
  have key : ∀ (Z : Karoubi (CoverMatrixCategory G)) (a : Z ⟶ X.X (i-1)) (b : Z ⟶ Y.X i),
      R.map (a ≫ homotopyCofiber.inlX g (i-1) i hr' + b ≫ homotopyCofiber.inrX g i) ≫
        coneIso.hom.f i ≫ (coneSplitMonoQuotientMap splitF).f i = R.map b ≫ τ.f i := by
    intro Z a b
    rw [R.map_add,add_comp,R.map_comp,R.map_comp]
    simp only [Category.assoc]
    rw [← Category.assoc (R.map (homotopyCofiber.inlX g (i-1) i _)),hinl,
      ← Category.assoc (R.map (homotopyCofiber.inrX g i)),hinr,
      coneSplitMonoQuotientMap_inl,coneSplitMonoQuotientMap_inr,comp_zero,zero_add]
  exact key _ _ _

end LeadingTerm

section Collared

open OAI.Topology.SingularHomology ManifoldCollar

local instance (priority := high) {G : Type} [Group G] {K L : ChainComplex (Rep.{0} ℚ G) ℕ}
    (f : K ⟶ L) : HasCokernel f :=
  (Abelian.has_cokernels (C:=ChainComplex (Rep.{0} ℚ G) ℕ)).has_colimit f

variable {G : Type} [Group G] {W : TopCat.{0}} [T2Space W] [CompactSpace W] [SecondCountableTopology W]
    {A : Set W} (K : ManifoldCollar W A) {n : ℕ}
    [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))]
    (D : CollaredFundamentalCycle (W:=W) (A:=A) n) (F : W ⟶ classifyingSpace G)
    (M : ClosedOrientedManifold n) (h : M.space ≅ TopCat.of A)

abbrev collaredBoundaryInclusionChain :=
  equivariantSimplicialMap
    (classifyingCoverSingularAction ((h.hom ≫ singularSubspaceIncl A) ≫ F))
    (classifyingCoverSingularAction F)
    (TopCat.toSSet.map (classifyingCoverMap F (h.hom ≫ singularSubspaceIncl A)))
    (classifyingCoverMap_simplicialEquivariant F (h.hom ≫ singularSubspaceIncl A))

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Fin n → ℝ) A]
  [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] in
theorem collaredBoundaryInclusionChain_factor :
    (classifyingCoverHomeoChainIso h (singularSubspaceIncl A ≫ F)).inv ≫
      coverCollaredBoundaryChainMap (A:=A) F = collaredBoundaryInclusionChain F M h := by
  exact equivariantSimplicialMap_of_comp _
    (classifyingCoverMap_simplicialEquivariant (singularSubspaceIncl A ≫ F) h.hom) _ _ _ _
    (TopCat.toSSet.map_comp _ _).symm

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Fin n → ℝ) A]
  [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] in
theorem collaredBoundaryInclusionChain_factor' :
    (classifyingCoverHomeoChainIso h (singularSubspaceIncl A ≫ F)).hom ≫
      collaredBoundaryInclusionChain F M h = coverCollaredBoundaryChainMap (A:=A) F := by
  rw [← collaredBoundaryInclusionChain_factor F M h,Iso.hom_inv_id_assoc]

include K D in
theorem exists_collaredCoverModel
    (P : MatrixCoverModel M ((h.hom ≫ singularSubspaceIncl A) ≫ F)) :
    ∃ (Q : CoverChainModel F (n+1)) (g : P.K ⟶ Q.K)
      (r : ∀ q, (matrixCoverRepChain Q.K).X q ⟶ (matrixCoverRepChain P.K).X q),
      (∀ q, (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g).f q ≫ r q = 𝟙 _) ∧
      collaredBoundaryInclusionChain F M h ≫ Q.equivalence.inv =
        P.equivalence.inv ≫ ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g := by
  obtain ⟨DW,⟨eW⟩,hp,hb,hf⟩ := K.coverFiniteProjectiveModel_of_collared D F
  obtain ⟨Q₀⟩ := coverChainModel_of_moduleModel F (n+1) DW eW hp hb hf
  let FC := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)
  let L := Q₀.K
  let C₀ := homotopyCofiber (𝟙 P.K)
  let Lc := L ⊞ C₀
  have hC₀ (q : ℕ) (hq : n+1<q) : IsZero (C₀.X q) := by
    obtain ⟨p,rfl⟩ : ∃ p, q=p+1 := ⟨q-1,by omega⟩
    have hr : (ComplexShape.down ℕ).Rel (p+1) p := by simp
    apply (IsZero.iff_id_eq_zero _).mpr
    apply homotopyCofiber.ext_from_X (𝟙 P.K) p (p+1) hr
    · exact (P.bounded p (by omega)).eq_of_src _ _
    · exact (P.bounded (p+1) (by omega)).eq_of_src _ _
  have hLc (q : ℕ) (hq : n+1<q) : IsZero (Lc.X q) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    have ht := congrArg (fun k : Lc ⟶ Lc => k.f q) (biprod.total (X:=L) (Y:=C₀))
    change (biprod.fst : Lc ⟶ L).f q ≫ (biprod.inl : L ⟶ Lc).f q +
      (biprod.snd : Lc ⟶ C₀).f q ≫ (biprod.inr : C₀ ⟶ Lc).f q = 𝟙 _ at ht
    rw [← ht,(Q₀.bounded q hq).eq_of_tgt ((biprod.fst : Lc ⟶ L).f q) 0,
      (hC₀ q hq).eq_of_tgt ((biprod.snd : Lc ⟶ C₀).f q) 0,zero_comp,zero_comp,add_zero]
  let E₀ := Q₀.equivalence.symm
  let E₁ := E₀.trans ((matrixCoverRepFunctor (G:=G)).mapHomotopyEquiv (addIdentityConeEquiv P.K L))
  let j := collaredBoundaryInclusionChain F M h
  let g₀ : P.K ⟶ L := FC.preimage (P.equivalence.hom ≫ j ≫ E₀.hom)
  let g : P.K ⟶ Lc := biprod.lift g₀ (homotopyCofiber.inr (𝟙 P.K))
  let r (q : ℕ) : (matrixCoverRepChain Lc).X q ⟶ (matrixCoverRepChain P.K).X q :=
    (matrixCoverRepFunctor (G:=G)).map
      ((biprod.snd : Lc ⟶ C₀).f q ≫ homotopyCofiber.sndX (𝟙 P.K) q)
  have hr (q : ℕ) : (FC.map g).f q ≫ r q = 𝟙 _ := by
    have hg : g.f q ≫ (biprod.snd : Lc ⟶ C₀).f q = (homotopyCofiber.inr (𝟙 P.K)).f q :=
      congrArg (fun k : P.K ⟶ C₀ => k.f q) (biprod.lift_snd g₀ (homotopyCofiber.inr (𝟙 P.K)))
    have he : g.f q ≫ (biprod.snd : Lc ⟶ C₀).f q ≫ homotopyCofiber.sndX (𝟙 P.K) q = 𝟙 _ := by
      rw [← Category.assoc,hg]
      exact homotopyCofiber.inrX_sndX (𝟙 P.K) q
    change (matrixCoverRepFunctor (G:=G)).map (g.f q) ≫ (matrixCoverRepFunctor (G:=G)).map
      ((biprod.snd : Lc ⟶ C₀).f q ≫ homotopyCofiber.sndX (𝟙 P.K) q) = 𝟙 _
    rw [← Functor.map_comp,he]
    exact CategoryTheory.Functor.map_id _ _
  obtain ⟨ρ,hρ⟩ : ∃ ρ : ∀ q, (equivariantSimplicialComplex (classifyingCoverSingularAction F)).X q ⟶
      (equivariantSimplicialComplex
        (classifyingCoverSingularAction ((h.hom ≫ singularSubspaceIncl A) ≫ F))).X q,
      ∀ q, j.f q ≫ ρ q = 𝟙 _ := by
    let Θ := classifyingCoverHomeoChainIso h (singularSubspaceIncl A ≫ F)
    refine ⟨fun q => (coverCollaredBoundarySplitMono (A:=A) F q).retraction ≫ Θ.hom.f q,fun q => ?_⟩
    have hj : j.f q = Θ.inv.f q ≫ (coverCollaredBoundaryChainMap (A:=A) F).f q :=
      (congrArg (fun k => k.f q) (collaredBoundaryInclusionChain_factor F M h)).symm
    have hΘ : Θ.inv.f q ≫ Θ.hom.f q = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f,Θ.inv_hom_id,HomologicalComplex.id_f]
    exact (congrArg (· ≫ ((coverCollaredBoundarySplitMono (A:=A) F q).retraction ≫ Θ.hom.f q)) hj).trans
      ((Category.assoc _ _ _).trans ((congrArg (Θ.inv.f q ≫ ·)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Θ.hom.f q) (coverCollaredBoundarySplitMono (A:=A) F q).id).trans
            (Category.id_comp _)))).trans hΘ))
  have H : Homotopy (j ≫ E₁.hom) (P.equivalence.inv ≫ FC.map g) := by
    have hg : FC.map g = FC.map g₀ ≫ FC.map (biprod.inl : L ⟶ Lc) +
        FC.map (homotopyCofiber.inr (𝟙 P.K)) ≫ FC.map (biprod.inr : C₀ ⟶ Lc) := by
      rw [← FC.map_comp,← FC.map_comp,← FC.map_add]
      exact congrArg FC.map biprod.lift_eq
    have hg₀ : FC.map g₀ = P.equivalence.hom ≫ j ≫ E₀.hom := FC.map_preimage _
    have h0 : Homotopy (homotopyCofiber.inr (𝟙 P.K)) 0 :=
      (Homotopy.ofEq (Category.comp_id _).symm).trans
        (((identityConeNullHomotopy P.K).compLeft (homotopyCofiber.inr (𝟙 P.K))).trans
          (Homotopy.ofEq comp_zero))
    have h1 : Homotopy (FC.map (homotopyCofiber.inr (𝟙 P.K)) ≫ FC.map (biprod.inr : C₀ ⟶ Lc)) 0 :=
      (((matrixCoverRepFunctor (G:=G)).mapHomotopy h0).trans
        (Homotopy.ofEq (FC.map_zero _ _))).compRight (FC.map (biprod.inr : C₀ ⟶ Lc)) |>.trans
          (Homotopy.ofEq zero_comp)
    have h2 : Homotopy (P.equivalence.inv ≫ FC.map g) (P.equivalence.inv ≫
        ((P.equivalence.hom ≫ j ≫ E₀.hom) ≫ FC.map (biprod.inl : L ⟶ Lc))) := by
      refine Homotopy.compLeft ?_ P.equivalence.inv
      refine (Homotopy.ofEq hg).trans ?_
      refine ((Homotopy.ofEq (congrArg (fun k => k ≫ FC.map (biprod.inl : L ⟶ Lc)) hg₀)).add h1).trans ?_
      exact Homotopy.ofEq (add_zero _)
    have h3 : Homotopy (P.equivalence.inv ≫
        ((P.equivalence.hom ≫ j ≫ E₀.hom) ≫ FC.map (biprod.inl : L ⟶ Lc))) (j ≫ E₁.hom) := by
      refine (Homotopy.ofEq (show _ = (P.equivalence.inv ≫ P.equivalence.hom) ≫ (j ≫ E₁.hom) from ?_)).trans
        ((P.equivalence.homotopyInvHomId.compRight (j ≫ E₁.hom)).trans
          (Homotopy.ofEq (Category.id_comp _)))
      change P.equivalence.inv ≫ ((P.equivalence.hom ≫ j ≫ E₀.hom) ≫ FC.map (biprod.inl : L ⟶ Lc)) =
        (P.equivalence.inv ≫ P.equivalence.hom) ≫ (j ≫ E₀.hom ≫ FC.map (biprod.inl : L ⟶ Lc))
      simp only [Category.assoc]
    exact (h2.trans h3).symm
  obtain ⟨φ,hφ,⟨Hφ⟩⟩ := exists_strict_homotopic j ρ hρ E₁.hom (P.equivalence.inv ≫ FC.map g) H
  let E₂ : HomotopyEquiv (equivariantSimplicialComplex (classifyingCoverSingularAction F))
      (matrixCoverRepChain Lc) :=
    { hom := φ
      inv := E₁.inv
      homotopyHomInvId := (Hφ.compRight E₁.inv).trans E₁.homotopyHomInvId
      homotopyInvHomId := (Hφ.compLeft E₁.inv).trans E₁.homotopyInvHomId }
  exact ⟨⟨Lc,hLc,E₂.symm⟩,g,r,hr,hφ⟩

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Fin n → ℝ) A]
  [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] in
theorem collaredCokernel_quasiIso
    (P : MatrixCoverModel M ((h.hom ≫ singularSubspaceIncl A) ≫ F)) (Q : CoverChainModel F (n+1))
    (g₀ : P.K ⟶ Q.K)
    (r : ∀ q, (matrixCoverRepChain Q.K).X q ⟶ (matrixCoverRepChain P.K).X q)
    (hr : ∀ q, (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀).f q ≫ r q = 𝟙 _)
    (hstrict : collaredBoundaryInclusionChain F M h ≫ Q.equivalence.inv =
      P.equivalence.inv ≫ ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀) :
    ∃ φbar : cokernel (coverCollaredBoundaryChainMap (A:=A) F) ⟶
        cokernel (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀),
      cokernel.π (coverCollaredBoundaryChainMap (A:=A) F) ≫ φbar =
        Q.equivalence.inv ≫
          cokernel.π (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀) ∧
      QuasiIso φbar := by
  let FC := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)
  let G₀ : matrixCoverRepChain P.K ⟶ matrixCoverRepChain Q.K := FC.map g₀
  let π := cokernel.π G₀
  let φ := Q.equivalence.inv
  let πC := cokernel.π (coverCollaredBoundaryChainMap (A:=A) F)
  let Θ := classifyingCoverHomeoChainIso h (singularSubspaceIncl A ≫ F)
  have hGπ : G₀ ≫ π = 0 := cokernel.condition G₀
  have hz0 : coverCollaredBoundaryChainMap (A:=A) F ≫ φ ≫ π = 0 :=
    (congrArg (· ≫ φ ≫ π) (collaredBoundaryInclusionChain_factor' F M h).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (Θ.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ π) hstrict).trans ((Category.assoc _ _ _).trans
          ((congrArg (P.equivalence.inv ≫ ·) hGπ).trans comp_zero))))).trans comp_zero))
  let φbar := cokernel.desc (coverCollaredBoundaryChainMap (A:=A) F) (φ ≫ π) hz0
  have hπφ : πC ≫ φbar = φ ≫ π := cokernel.π_desc _ _ _
  have hφq : QuasiIso φ :=
    _root_.homotopyEquivalences_le_quasiIso _ _ _ ⟨Q.equivalence.symm,rfl⟩
  have hφbar : QuasiIso φbar := by
    let S₁ := ShortComplex.mk (coverCollaredBoundaryChainMap (A:=A) F) πC (cokernel.condition _)
    let S₂ := ShortComplex.mk G₀ π (cokernel.condition G₀)
    have m1 : Mono (coverCollaredBoundaryChainMap (A:=A) F) := by
      have (q : ℕ) : Mono ((coverCollaredBoundaryChainMap (A:=A) F).f q) := by
        have : IsSplitMono ((coverCollaredBoundaryChainMap (A:=A) F).f q) :=
          ⟨⟨coverCollaredBoundarySplitMono (A:=A) F q⟩⟩
        infer_instance
      exact HomologicalComplex.mono_of_mono_f _ this
    have m2 : Mono G₀ := by
      have (q : ℕ) : Mono (G₀.f q) := by
        have : IsSplitMono (G₀.f q) := ⟨⟨⟨r q,hr q⟩⟩⟩
        infer_instance
      exact HomologicalComplex.mono_of_mono_f _ this
    have hS₁ : S₁.ShortExact :=
      { exact := ShortComplex.exact_cokernel _
        mono_f := m1
        epi_g := inferInstanceAs (Epi (cokernel.π (coverCollaredBoundaryChainMap (A:=A) F))) }
    have hS₂ : S₂.ShortExact :=
      { exact := ShortComplex.exact_cokernel _
        mono_f := m2
        epi_g := inferInstanceAs (Epi (cokernel.π G₀)) }
    let τ₁ := Θ.hom ≫ P.equivalence.inv
    have c12 : τ₁ ≫ G₀ = coverCollaredBoundaryChainMap (A:=A) F ≫ φ :=
        (Category.assoc _ _ _).trans ((congrArg (Θ.hom ≫ ·) hstrict.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ φ) (collaredBoundaryInclusionChain_factor' F M h))))
    let ψ : S₁ ⟶ S₂ := ShortComplex.homMk τ₁ φ φbar c12 hπφ.symm
    have h1 : QuasiIso ψ.τ₁ := by
      have hP : QuasiIso P.equivalence.inv :=
        _root_.homotopyEquivalences_le_quasiIso _ _ _ ⟨P.equivalence.symm,rfl⟩
      change QuasiIso (Θ.hom ≫ P.equivalence.inv)
      infer_instance
    exact HomologicalComplex.HomologySequence.quasiIso_τ₃ ψ hS₁ hS₂ h1 hφq
  exact ⟨φbar,hπφ,hφbar⟩

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Fin n → ℝ) A]
  [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] in
theorem collaredRelativeCap_square
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1))
    (P : MatrixCoverModel M ((h.hom ≫ singularSubspaceIncl A) ≫ F)) (Q : CoverChainModel F (n+1))
    (g₀ : P.K ⟶ Q.K)
    (c : freeSimplicialChain (TopCat.toSSet.obj W) (n+1))
    (hcw : c = oaiIntegralChainToRationalFree W (n+1) D.chain +
      freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w)
    (ρ : ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).obj
        ((coverAdjoint G).projectiveDualChain ((n+1:ℕ):ℤ) (matrixCoverModelExtended Q)) ⟶
      (cokernel (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀)).extend
        naturalChainEmbedding)
    (hρ : ∀ i, ρ.f i = (matrixCoverRepFunctor (G:=G)).map
          (projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G)
            (matrixCoverEquivariantPath Q) (classifyingCoverSingularFreeOrbit F) (n+1) c
            ⟨(((n+1:ℕ):ℤ)-i,i),by change (((n+1:ℕ):ℤ)-i)+i=((n+1:ℕ):ℤ); omega⟩) ≫
        (mapExtendIso (matrixCoverRepFunctor (G:=G)) naturalChainEmbedding Q.K).hom.f i ≫
        (extendMap (cokernel.π (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀))
          naturalChainEmbedding).f i)
    (φbar : cokernel (coverCollaredBoundaryChainMap (A:=A) F) ⟶
      cokernel (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀))
    (hπφ : cokernel.π (coverCollaredBoundaryChainMap (A:=A) F) ≫ φbar =
      Q.equivalence.inv ≫
        cokernel.π (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀)) :
    restrictionMap ρ (reverseChainEmbedding ((n+1:ℕ):ℤ)) ≫
        (reverseExtendIso (cokernel (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀))
          ((n+1:ℕ):ℤ)).hom =
      (coverRealizedDualIso Q).hom ≫
        extendMap (repSignedDualMap Q.equivalence.inv ≫
          (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)).hom)
          (ComplexShape.embeddingUpIntGE 0) ≫
        coverCollaredRelativeCapMap D F ≫ extendMap φbar (ComplexShape.embeddingUpIntLE ((n+1:ℕ):ℤ)) := by
  let j := h.hom ≫ singularSubspaceIncl A
  let d := coverAdjoint G
  let N : ℤ := ((n+1:ℕ):ℤ)
  let X := matrixCoverModelExtended P
  let Y := matrixCoverModelExtended Q
  let LW := matrixCoverEquivariantPath Q
  let TW := classifyingCoverSingularFreeOrbit F
  let R := matrixCoverRepFunctor (G:=G)
  let FZ := R.mapHomologicalComplex (.down ℤ)
  let FC := R.mapHomologicalComplex (.down ℕ)
  let G₀ : matrixCoverRepChain P.K ⟶ matrixCoverRepChain Q.K := FC.map g₀
  let π := cokernel.π G₀
  let isoY : FZ.obj Y ≅ (matrixCoverRepChain Q.K).extend naturalChainEmbedding :=
    mapExtendIso R naturalChainEmbedding Q.K
  let τ := isoY.hom ≫ extendMap π naturalChainEmbedding
  let c₀ := oaiIntegralChainToRationalFree W (n+1) D.chain
  let Δ := projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1) c
  replace hρ : ∀ i, ρ.f i = R.map (Δ ⟨(N-i,i),by change (N-i)+i=((n+1:ℕ):ℤ); omega⟩) ≫ τ.f i := hρ
  let φ := Q.equivalence.inv
  let πC := cokernel.π (coverCollaredBoundaryChainMap (A:=A) F)
  let σ : coverModelRepDual Q ⟶ groupRingCapSource (classifyingCoverSingularAction F) :=
    extendMap (repSignedDualMap φ ≫
      (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)).hom)
      (ComplexShape.embeddingUpIntGE 0)
  let rc := coverCollaredRelativeCapMap D F
  let u := σ ≫ rc ≫ extendMap φbar (ComplexShape.embeddingUpIntLE N)
  let isoA := coverRealizedDualIso Q
  let isoB := reverseExtendIso (cokernel G₀) N
  have hsquare : restrictionMap ρ (reverseChainEmbedding N) ≫ isoB.hom = isoA.hom ≫ u := by
    apply HomologicalComplex.Hom.ext
    funext p
    by_cases hp0 : p<0
    · exact (coverRealizedDual_zero Q p hp0).eq_of_src _ _
    by_cases hpN : N<p
    · exact ((cokernel G₀).isZero_extend_X (ComplexShape.embeddingUpIntLE N) p (fun q hq => by
        change N-(q:ℤ)=p at hq
        omega)).eq_of_tgt _ _
    obtain ⟨p,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hp0)
    obtain ⟨q,hq⟩ : ∃ q : ℕ, p+q=n+1 := ⟨n+1-p,by
      change ¬((n+1:ℕ):ℤ)<(p:ℤ) at hpN
      omega⟩
    have eLE : (ComplexShape.embeddingUpIntLE N).f q=(p:ℤ) := by
      change N-(q:ℤ)=p
      omega
    have eN : naturalChainEmbedding.f q=N-p := by
      change (q:ℤ)=N-p
      omega
    have eGE : (ComplexShape.embeddingUpIntGE 0).f p=(p:ℤ) := by simp [ComplexShape.embeddingUpIntGE]
    change ρ.f (N-p) ≫ (reverseExtendComponent (cokernel G₀) N p).hom =
      (coverMatrixDualComponent Q p).hom ≫ σ.f p ≫ rc.f p ≫
        (extendMap φbar (ComplexShape.embeddingUpIntLE N)).f p
    rw [hρ (N-p),reverseExtendComponent_eq (cokernel G₀) N p q eLE eN,coverMatrixDualComponent_nat]
    have hτ : τ.f (N-p) = R.map (Q.K.extendXIso naturalChainEmbedding eN).hom ≫ π.f q ≫
        ((cokernel G₀).extendXIso naturalChainEmbedding eN).inv := by
      have h2 : isoY.hom.f (N-p) = R.map (Q.K.extendXIso naturalChainEmbedding eN).hom ≫
          ((matrixCoverRepChain Q.K).extendXIso naturalChainEmbedding eN).inv :=
        mapExtendIso_hom_f R naturalChainEmbedding Q.K eN
      change isoY.hom.f (N-p) ≫ (extendMap π naturalChainEmbedding).f (N-p) = _
      rw [h2,extendMap_f π _ eN]
      exact (Category.assoc _ _ _).trans (congrArg
        (R.map (Q.K.extendXIso naturalChainEmbedding eN).hom ≫ ·) (Iso.inv_hom_id_assoc _ _))
    have hσf : σ.f p = ((repSignedDual (matrixCoverRepChain Q.K)).extendXIso
          (ComplexShape.embeddingUpIntGE 0) eGE).hom ≫ repGroupDualMap (φ.f p) ≫
        ((signedGroupRingDualComplex (classifyingCoverSingularAction F)).extendXIso
          (ComplexShape.embeddingUpIntGE 0) eGE).inv := by
      have h2 : (repSignedDualMap φ ≫
          (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)).hom).f p =
          repGroupDualMap (φ.f p) := by
        rw [HomologicalComplex.comp_f,repSignedDualMap_f]
        exact Category.comp_id _
      change (extendMap (repSignedDualMap φ ≫
        (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)).hom)
        (ComplexShape.embeddingUpIntGE 0)).f p = _
      rw [HomologicalComplex.extendMap_f _ _ eGE,h2]
      all_goals rfl
    have hrcf : rc.f p = ((signedGroupRingDualComplex (classifyingCoverSingularAction F)).extendXIso
          (ComplexShape.embeddingUpIntGE 0) eGE).hom ≫
        groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq c₀ ≫ πC.f q ≫
        ((cokernel (coverCollaredBoundaryChainMap (A:=A) F)).extendXIso
          (ComplexShape.embeddingUpIntLE N) eLE).inv := by
      change groupRingCapComponent (classifyingCoverSingularFreeOrbit F) (n+1) c₀ p ≫
        (extendMap πC (ComplexShape.embeddingUpIntLE N)).f p = _
      rw [groupRingCapComponent_nat (classifyingCoverSingularFreeOrbit F) p q (n+1) hq,
        HomologicalComplex.extendMap_f πC _ eLE]
      exact composite_middle_cancel (E:=Rep ℚ G)
        ((signedGroupRingDualComplex (classifyingCoverSingularAction F)).extendXIso
          (ComplexShape.embeddingUpIntGE 0) eGE).hom
        (groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq c₀)
        ((equivariantSimplicialComplex (classifyingCoverSingularAction F)).extendXIso
          (ComplexShape.embeddingUpIntLE N) eLE)
        (πC.f q ≫ ((cokernel (coverCollaredBoundaryChainMap (A:=A) F)).extendXIso
          (ComplexShape.embeddingUpIntLE N) eLE).inv)
    have hφf : (extendMap φbar (ComplexShape.embeddingUpIntLE N)).f p =
        ((cokernel (coverCollaredBoundaryChainMap (A:=A) F)).extendXIso
          (ComplexShape.embeddingUpIntLE N) eLE).hom ≫ φbar.f q ≫
        ((cokernel G₀).extendXIso (ComplexShape.embeddingUpIntLE N) eLE).inv :=
      HomologicalComplex.extendMap_f φbar _ eLE
    have hcap : groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq c ≫ πC.f q =
        groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq c₀ ≫ πC.f q := by
      have h2 := groupRingCapMap_natural
        (TopCat.toSSet.map (classifyingCoverMap F (singularSubspaceIncl A)))
        (classifyingCoverMap_simplicialEquivariant F (singularSubspaceIncl A))
        (classifyingCoverSingularFreeOrbit (singularSubspaceIncl A ≫ F))
        (classifyingCoverSingularFreeOrbit F) (TopCat.toSSet.map (singularSubspaceIncl A))
        (classifyingCoverMap_simplicialSquare F (singularSubspaceIncl A)) p q (n+1) hq w
      have h3 : groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq (c-c₀) =
          groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq c -
            groupRingCapMap (classifyingCoverSingularFreeOrbit F) p q (n+1) hq c₀ :=
        groupRingCapMap_sub _ p q (n+1) hq c c₀
      have h4 : c-c₀ = freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w :=
        by rw [hcw,add_sub_cancel_left]
      have h5 : (coverCollaredBoundaryChainMap (A:=A) F).f q ≫ πC.f q = 0 :=
        congrArg (fun k => k.f q) (cokernel.condition (coverCollaredBoundaryChainMap (A:=A) F))
      rw [h4,← h2] at h3
      have h6 := congrArg (fun k => k ≫ πC.f q) h3
      exact sub_eq_zero.mp ((Preadditive.sub_comp _ _ _).symm.trans
        (h6.symm.trans (composite_tail_zero _ _ _ _ h5)))
    rw [hτ,hσf,hrcf,hφf]
    have htr := coverChainModel_diagonal_transport Q (n+1) p q (n+1) hq c rfl
      (N-((N:ℤ)-p)) (N-p) (by change (N-(N-p))+(N-p)=N; ring) (by ring) eN
    have hπf : φ.f q ≫ π.f q = πC.f q ≫ φbar.f q :=
      (congrArg (fun k => k.f q) hπφ).symm
    change (R.map (Δ ⟨(N-(N-p),N-p),_⟩) ≫ R.map (Q.K.extendXIso naturalChainEmbedding eN).hom ≫
        π.f q ≫ ((cokernel G₀).extendXIso naturalChainEmbedding eN).inv) ≫
        (((cokernel G₀).extendXIso naturalChainEmbedding eN).hom ≫
          ((cokernel G₀).extendXIso (ComplexShape.embeddingUpIntLE N) eLE).inv) = _
    change R.map (Δ ⟨(N-(N-p),N-p),_⟩) ≫ R.map (Q.K.extendXIso naturalChainEmbedding eN).hom =
      _ at htr
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Iso.trans_hom,Iso.symm_hom]
    rw [← Category.assoc (R.map (Δ ⟨(N-(N-p),N-p),_⟩)),htr]
    simp only [Category.assoc]
    have hD : (coverMatrixDualIsoAt Q p).hom =
        eqToHom (congrArg (fun i => (matrixCoverRepFunctor (G:=G)).obj
          (projectiveDualObj (coverAdjoint G) ((matrixCoverModelExtended Q).X i)))
          (show N-(N-(p:ℤ))=p by ring)) ≫
        (coverMatrixDualRepIso ((matrixCoverModelExtended Q).X p)).hom ≫
        repGroupDualMap (coverExtendedRepDegreeIso Q p).inv := rfl
    exact composite_through_cancel _ _ _ _ _ _ _ _ _ _ _ _ _ _ hD hπf hcap
  exact hsquare

include K in
theorem collaredRelativeCap_quasiIso
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1))
    (P : MatrixCoverModel M ((h.hom ≫ singularSubspaceIncl A) ≫ F)) (Q : CoverChainModel F (n+1))
    (g₀ : P.K ⟶ Q.K)
    (r : ∀ q, (matrixCoverRepChain Q.K).X q ⟶ (matrixCoverRepChain P.K).X q)
    (hr : ∀ q, (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀).f q ≫ r q = 𝟙 _)
    (hstrict : collaredBoundaryInclusionChain F M h ≫ Q.equivalence.inv =
      P.equivalence.inv ≫ ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀)
    (c : freeSimplicialChain (TopCat.toSSet.obj W) (n+1))
    (hcw : c = oaiIntegralChainToRationalFree W (n+1) D.chain +
      freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w)
    (ρ : ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ)).obj
        ((coverAdjoint G).projectiveDualChain ((n+1:ℕ):ℤ) (matrixCoverModelExtended Q)) ⟶
      (cokernel (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀)).extend
        naturalChainEmbedding)
    (hρ : ∀ i, ρ.f i = (matrixCoverRepFunctor (G:=G)).map
          (projectiveDiagonal (classifyingCoverSingularAction F) (coverAdjoint G)
            (matrixCoverEquivariantPath Q) (classifyingCoverSingularFreeOrbit F) (n+1) c
            ⟨(((n+1:ℕ):ℤ)-i,i),by change (((n+1:ℕ):ℤ)-i)+i=((n+1:ℕ):ℤ); omega⟩) ≫
        (mapExtendIso (matrixCoverRepFunctor (G:=G)) naturalChainEmbedding Q.K).hom.f i ≫
        (extendMap (cokernel.π (((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map g₀))
          naturalChainEmbedding).f i) :
    QuasiIso (restrictionMap ρ (reverseChainEmbedding ((n+1:ℕ):ℤ))) := by
  let j := h.hom ≫ singularSubspaceIncl A
  let d := coverAdjoint G
  let N : ℤ := ((n+1:ℕ):ℤ)
  let X := matrixCoverModelExtended P
  let Y := matrixCoverModelExtended Q
  let LW := matrixCoverEquivariantPath Q
  let TW := classifyingCoverSingularFreeOrbit F
  let R := matrixCoverRepFunctor (G:=G)
  let FZ := R.mapHomologicalComplex (.down ℤ)
  let FC := R.mapHomologicalComplex (.down ℕ)
  let G₀ : matrixCoverRepChain P.K ⟶ matrixCoverRepChain Q.K := FC.map g₀
  let π := cokernel.π G₀
  let isoY : FZ.obj Y ≅ (matrixCoverRepChain Q.K).extend naturalChainEmbedding :=
    mapExtendIso R naturalChainEmbedding Q.K
  let τ := isoY.hom ≫ extendMap π naturalChainEmbedding
  let c₀ := oaiIntegralChainToRationalFree W (n+1) D.chain
  let Δ := projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1) c
  obtain ⟨φbar,hπφ,hφbar⟩ := collaredCokernel_quasiIso F M h P Q g₀ r hr hstrict
  let φ := Q.equivalence.inv
  have hφq : QuasiIso φ :=
    _root_.homotopyEquivalences_le_quasiIso _ _ _ ⟨Q.equivalence.symm,rfl⟩
  let σ : coverModelRepDual Q ⟶ groupRingCapSource (classifyingCoverSingularAction F) :=
    extendMap (repSignedDualMap φ ≫
      (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)).hom)
      (ComplexShape.embeddingUpIntGE 0)
  have hσ : QuasiIso σ := by
    let E := (repSignedDualHomotopyEquiv Q.equivalence.symm).trans
      (HomotopyEquiv.ofIso (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)))
    have hE : QuasiIso (repSignedDualMap φ ≫
        (repSignedDual_equivariantSingularIso (classifyingCoverSingularAction F)).hom) :=
      _root_.homotopyEquivalences_le_quasiIso _ _ _ ⟨E,rfl⟩
    exact (quasiIso_extendMap_iff _ _).mpr hE
  let rc := coverCollaredRelativeCapMap D F
  have hrc : QuasiIso rc := by
    obtain ⟨E,hE⟩ := K.coverCollaredRelativeCapMap_homotopyEquiv D F
    exact _root_.homotopyEquivalences_le_quasiIso _ _ _ ⟨E,hE⟩
  let u := σ ≫ rc ≫ extendMap φbar (ComplexShape.embeddingUpIntLE N)
  have huq : QuasiIso u := by
    have h3 : QuasiIso (extendMap φbar (ComplexShape.embeddingUpIntLE N)) :=
      (quasiIso_extendMap_iff _ _).mpr hφbar
    dsimp only [u]
    infer_instance
  let isoA := coverRealizedDualIso Q
  let isoB := reverseExtendIso (cokernel G₀) N
  have hsquare : restrictionMap ρ (reverseChainEmbedding N) ≫ isoB.hom = isoA.hom ≫ u :=
    collaredRelativeCap_square D F M h w P Q g₀ c hcw ρ hρ φbar hπφ
  have e : restrictionMap ρ (reverseChainEmbedding N) = isoA.hom ≫ u ≫ isoB.inv :=
    ((Category.comp_id _).symm.trans (congrArg (restrictionMap ρ (reverseChainEmbedding N) ≫ ·)
      isoB.hom_inv_id.symm)).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ isoB.inv) hsquare).trans (Category.assoc _ _ _)))
  rw [e]
  infer_instance

include K D in
theorem exists_collaredRelativePoincareStructure
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1))
    (hw : freeSimplicialMap (TopCat.toSSet.map h.hom) n M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) n D.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) n w)
    (P : MatrixCoverModel M ((h.hom ≫ singularSubspaceIncl A) ≫ F)) :
    ∃ (Q : CoverChainModel F (n+1)) (g₀ : P.K ⟶ Q.K)
      (hg : (matrixCoverEquivariantPath P).push
          (classifyingCoverSingularAction ((h.hom ≫ singularSubspaceIncl A) ≫ F)) (coverAdjoint G)
          (extendMap g₀ naturalChainEmbedding : matrixCoverModelExtended P ⟶ matrixCoverModelExtended Q) =
        (matrixCoverEquivariantPath Q).pull (classifyingCoverSingularAction F) (coverAdjoint G)
          (TopCat.toSSet.map (classifyingCoverMap F (h.hom ≫ singularSubspaceIncl A)))
          (classifyingCoverMap_simplicialEquivariant F (h.hom ≫ singularSubspaceIncl A)))
      (hz : ∀ k, ∀ e : n=k+1,
        freeSimplicialBoundary (TopCat.toSSet.obj M.space) k (e ▸ M.fundamentalFreeCycle) = 0)
      (hc : freeSimplicialBoundary (TopCat.toSSet.obj W) n (oaiIntegralChainToRationalFree W (n+1) D.chain +
          freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w) =
        freeSimplicialMap (TopCat.toSSet.map (h.hom ≫ singularSubspaceIncl A)) n M.fundamentalFreeCycle),
      relativeSymmetricNondegenerate (coverAdjoint G)
        (relativeSymmetricStructureOfCoverCycle (coverAdjoint G) coverUniqueHalf
          (classifyingCoverSingularFreeOrbit F)
          (classifyingCoverSingularFreeOrbit ((h.hom ≫ singularSubspaceIncl A) ≫ F))
          (matrixCoverEquivariantPath Q) (matrixCoverEquivariantPath P)
          (extendMap g₀ naturalChainEmbedding : matrixCoverModelExtended P ⟶ matrixCoverModelExtended Q)
          (TopCat.toSSet.map (classifyingCoverMap F (h.hom ≫ singularSubspaceIncl A)))
          (TopCat.toSSet.map (h.hom ≫ singularSubspaceIncl A))
          (classifyingCoverMap_simplicialEquivariant F (h.hom ≫ singularSubspaceIncl A))
          (classifyingCoverMap_simplicialSquare F (h.hom ≫ singularSubspaceIncl A))
          hg n (oaiIntegralChainToRationalFree W (n+1) D.chain +
            freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w)
          M.fundamentalFreeCycle hz hc) ∧
      ∀ i, IsSplitMono ((extendMap g₀ naturalChainEmbedding :
        matrixCoverModelExtended P ⟶ matrixCoverModelExtended Q).f i) := by
  obtain ⟨Q,g₀,r,hr,hstrict⟩ := exists_collaredCoverModel K D F M h P
  let j := h.hom ≫ singularSubspaceIncl A
  let d := coverAdjoint G
  let N : ℤ := ((n+1:ℕ):ℤ)
  have hN : N=(n:ℤ)+1 := Nat.cast_succ n
  let X := matrixCoverModelExtended P
  let Y := matrixCoverModelExtended Q
  let g : X ⟶ Y := extendMap g₀ naturalChainEmbedding
  let LM := matrixCoverEquivariantPath P
  let LW := matrixCoverEquivariantPath Q
  let TW := classifyingCoverSingularFreeOrbit F
  let TM := classifyingCoverSingularFreeOrbit (j ≫ F)
  let a := TopCat.toSSet.map (classifyingCoverMap F j)
  let b := TopCat.toSSet.map j
  let ha := classifyingCoverMap_simplicialEquivariant F j
  have hsq : a ≫ classifyingCoverSingularProjection F = classifyingCoverSingularProjection (j ≫ F) ≫ b :=
    classifyingCoverMap_simplicialSquare F j
  let FC := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)
  let G₀ : matrixCoverRepChain P.K ⟶ matrixCoverRepChain Q.K := FC.map g₀
  have hdeg (q : ℕ) : (coverExtendedRepDegreeIso P q).inv ≫
        (matrixCoverRepFunctor (G:=G)).map (g.f q) =
      G₀.f q ≫ (coverExtendedRepDegreeIso Q q).inv := by
    change (matrixCoverRepFunctor (G:=G)).map
          (P.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply q)).inv ≫
        (matrixCoverRepFunctor (G:=G)).map ((extendMap g₀ naturalChainEmbedding).f q) =
      (matrixCoverRepFunctor (G:=G)).map (g₀.f q) ≫
        (matrixCoverRepFunctor (G:=G)).map
          (Q.K.extendXIso naturalChainEmbedding (naturalChainEmbedding_apply q)).inv
    rw [extendMap_f _ _ (naturalChainEmbedding_apply q),← Functor.map_comp,← Functor.map_comp,
      Iso.inv_hom_id_assoc]
  have hg : LM.push (classifyingCoverSingularAction (j ≫ F)) d g =
      LW.pull (classifyingCoverSingularAction F) d a ha := by
    refine equivariantProjectiveChainMap_ext _ _ _ _ ?_ ?_ ?_ ?_
    · rfl
    · exact HEq.rfl
    · exact HEq.rfl
    apply heq_of_eq
    funext q x
    change coverVertex P q x ≫ g.f q = coverVertex Q q (a.app _ x)
    apply coverMatrixUnitHom_ext
    rw [Functor.map_comp]
    change ((matrixCoverRepFunctor (G:=G)).map (g.f q)).hom
        (((matrixCoverRepFunctor (G:=G)).map (coverVertex P q x)).hom (coverMatrixUnitGenerator (G:=G))) =
      ((matrixCoverRepFunctor (G:=G)).map (coverVertex Q q (a.app _ x))).hom
        (coverMatrixUnitGenerator (G:=G))
    rw [coverVertex_eval,coverVertex_eval]
    have h1 := ConcreteCategory.congr_hom (hdeg q) ((P.equivalence.inv.f q).hom (Finsupp.single x 1))
    have h2 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom hstrict q) (Finsupp.single x 1)
    change (Q.equivalence.inv.f q).hom (freeSimplicialMap a q (Finsupp.single x 1)) =
      (G₀.f q).hom ((P.equivalence.inv.f q).hom (Finsupp.single x 1)) at h2
    rw [freeSimplicialMap_single] at h2
    change ((matrixCoverRepFunctor (G:=G)).map (g.f q)).hom
        ((coverExtendedRepDegreeIso P q).inv.hom ((P.equivalence.inv.f q).hom (Finsupp.single x 1))) =
      (coverExtendedRepDegreeIso Q q).inv.hom
        ((G₀.f q).hom ((P.equivalence.inv.f q).hom (Finsupp.single x 1))) at h1
    exact h1.trans (congrArg (coverExtendedRepDegreeIso Q q).inv.hom h2.symm)
  let z := M.fundamentalFreeCycle
  have hz : ∀ k, ∀ e : n=k+1,
      freeSimplicialBoundary (TopCat.toSSet.obj M.space) k (e ▸ z) = 0 := by
    intro k e
    subst n
    exact M.fundamentalFreeCycle_cycle k rfl
  let c₀ := oaiIntegralChainToRationalFree W (n+1) D.chain
  let c := c₀ + freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w
  have hc : freeSimplicialBoundary (TopCat.toSSet.obj W) n c = freeSimplicialMap b n z := by
    have hcomp := freeSimplicialMap_of_comp (TopCat.toSSet.map h.hom)
      (TopCat.toSSet.map (singularSubspaceIncl A)) b (TopCat.toSSet.map_comp _ _).symm n z
    rw [← hcomp,hw,map_add (freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) n)]
    change freeSimplicialBoundary (TopCat.toSSet.obj W) n
      (c₀ + freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (n+1) w) = _
    rw [map_add,collaredRationalCycle_boundary D,freeSimplicialMap_boundary]
  let s : RelativeSymmetricStructure d g N :=
    relativeSymmetricStructureOfCoverCycle d coverUniqueHalf TW TM LW LM g a b ha hsq hg n c z hz hc
  have hbdry : ∀ (m : ℤ) (hm : m=(n:ℤ))
      (hcyc : pairingBoundary d X m (fun t => coverMatrixDiagonal P ⟨t.val,t.property.trans hm⟩) = 0),
      ∃ e : HomotopyEquiv (projectiveDualChain d m X) X,
        e.hom = (symmetricStructureOfDiagonal d coverUniqueHalf _ hcyc).chainMap d := by
    intro m hm hcyc
    subst hm
    exact ⟨⟨(actualCoverSymmetricStructure P).chainMap d,actualCoverCapInverse P,
      (actualCoverSymmetricPoincare P).formInv,(actualCoverSymmetricPoincare P).invForm⟩,rfl⟩
  have hYzero (i : ℤ) (hi : N < i) : IsZero (Y.X i) := matrixCoverModelExtended_bounded Q i (Or.inr hi)
  have hrel : HomologicalComplex.homotopyEquivalences _ _ (relativeStructureChainMap d s) := by
    let R := matrixCoverRepFunctor (G:=G)
    let FZ := R.mapHomologicalComplex (.down ℤ)
    let π := cokernel.π G₀
    obtain ⟨split⟩ := extendDegreewiseSplit_exists G₀ r hr
    let isoX : FZ.obj X ≅ (matrixCoverRepChain P.K).extend naturalChainEmbedding :=
      mapExtendIso R naturalChainEmbedding P.K
    let isoY : FZ.obj Y ≅ (matrixCoverRepChain Q.K).extend naturalChainEmbedding :=
      mapExtendIso R naturalChainEmbedding Q.K
    have hnat : isoX.hom ≫ extendMap G₀ naturalChainEmbedding = FZ.map g ≫ isoY.hom := by
      apply HomologicalComplex.Hom.ext
      funext i
      by_cases hi : ∃ q : ℕ, naturalChainEmbedding.f q=i
      · obtain ⟨q,hq⟩ := hi
        have h1 : isoX.hom.f i = R.map (P.K.extendXIso naturalChainEmbedding hq).hom ≫
            ((matrixCoverRepChain P.K).extendXIso naturalChainEmbedding hq).inv :=
          mapExtendIso_hom_f R naturalChainEmbedding P.K hq
        have h2 : isoY.hom.f i = R.map (Q.K.extendXIso naturalChainEmbedding hq).hom ≫
            ((matrixCoverRepChain Q.K).extendXIso naturalChainEmbedding hq).inv :=
          mapExtendIso_hom_f R naturalChainEmbedding Q.K hq
        change isoX.hom.f i ≫ (extendMap G₀ naturalChainEmbedding).f i =
          R.map ((extendMap g₀ naturalChainEmbedding).f i) ≫ isoY.hom.f i
        rw [h1,h2,extendMap_f G₀ _ hq,extendMap_f g₀ _ hq]
        change _ = R.map ((P.K.extendXIso naturalChainEmbedding hq).hom ≫ g₀.f q ≫
          (Q.K.extendXIso naturalChainEmbedding hq).inv) ≫ _
        simp only [Category.assoc,R.map_comp]
        rw [← Category.assoc (R.map (Q.K.extendXIso naturalChainEmbedding hq).inv),← R.map_comp,
          Iso.inv_hom_id,R.map_id,Category.id_comp]
        exact (Category.assoc _ _ _).trans (congrArg
          (R.map (P.K.extendXIso naturalChainEmbedding hq).hom ≫ ·) (Iso.inv_hom_id_assoc _ _))
      · exact (R.map_isZero (P.K.isZero_extend_X naturalChainEmbedding i
          (fun q hq => hi ⟨q,hq⟩))).eq_of_src _ _
    let τ := isoY.hom ≫ extendMap π naturalChainEmbedding
    have hleft : isoX.hom ≫ extendMap G₀ naturalChainEmbedding ≫ isoY.inv = FZ.map g := by
      rw [← Category.assoc,hnat,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    obtain ⟨splitF⟩ : Nonempty (DegreewiseSplit (FZ.map g) τ) := by
      have s2 := degreewiseSplitChangeLeft (split.changeMiddle isoY.symm) isoX
      change DegreewiseSplit (isoX.hom ≫ extendMap G₀ naturalChainEmbedding ≫ isoY.inv) τ at s2
      rw [hleft] at s2
      exact ⟨s2⟩
    refine relativeStructure_homotopyEquiv_of_leading d s
      (fun i hi => matrixCoverModelExtended_bounded P i (Or.inl hi))
      (fun i hi => matrixCoverModelExtended_bounded Q i (Or.inl hi)) hYzero splitF ?_
    intro V hVf
    let Δ := projectiveDiagonal (classifyingCoverSingularAction F) d LW TW (n+1) c
    let η := orbitFamilyPairing (classifyingCoverSingularAction F) d LW (n+1+1)
      (orbitAWExchangeHomotopy TW (n+1) c)
    let θ := orbitFamilyPairing (classifyingCoverSingularAction (j ≫ F)) d LM (n+1)
      (orbitAWExchangeHomotopy TM n z)
    let η' := halfPairing d coverUniqueHalf Y ((n+1+1:ℕ):ℤ) η
    let θ' := halfPairing d coverUniqueHalf X ((n+1:ℕ):ℤ) θ
    have hexchange (t : GradingIndex ((n+1:ℕ):ℤ)) :
        pairingBoundary d Y ((n+1+1:ℕ):ℤ) η ⟨t.val,by have := t.property; omega⟩ +
          projectiveAdjoint d (g.f t.val.1) ≫ θ t ≫ g.f t.val.2 =
        Δ t - gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t := by
      have h0 := orbitAWExchangeHomotopy_boundary TW (classifyingCoverSingularAction_full F) n c
      have hnat := orbitAWExchangeHomotopy_natural TM TW (classifyingCoverSingularAction_full (j ≫ F))
        (classifyingCoverSingularAction_full F) a ha b hsq n z
      rw [hc,← hnat] at h0
      have h1 := congrArg (orbitFamilyPairing (classifyingCoverSingularAction F) d LW (n+1)) h0
      rw [map_add,map_sub,
        orbitFamilyPairing_swap (classifyingCoverSingularAction F) d LW
          (coverMatrixUnitPairing_transpose G)] at h1
      have h2 := congrFun h1 t
      change orbitFamilyPairing (classifyingCoverSingularAction F) d LW (n+1)
            (pairOrbitTotalBoundary (classifyingCoverSingularAction F) (n+1)
              (orbitAWExchangeHomotopy TW (n+1) c)) t +
          orbitFamilyPairing (classifyingCoverSingularAction F) d LW (n+1)
            (pairOrbitTotalMap a ha (n+1) (orbitAWExchangeHomotopy TM n z)) t =
        Δ t - gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t at h2
      rw [← orbitFamilyPairing_boundary (classifyingCoverSingularAction F) d LW (n+1),
        orbitFamilyPairing_map (classifyingCoverSingularAction F) d LW LM g a ha hg] at h2
      exact h2
    have hpair (t : GradingIndex ((n+1:ℕ):ℤ)) :
        pairingBoundary d Y ((n+1+1:ℕ):ℤ) η' ⟨t.val,by have := t.property; omega⟩ =
          Δ t - s.leading t - projectiveAdjoint d (g.f t.val.1) ≫ θ' t ≫ g.f t.val.2 := by
      let t' : GradingIndex (((n+1+1:ℕ):ℤ)-1) := ⟨t.val,by have := t.property; omega⟩
      let U := coverUniqueHalf (projectiveDualObj d (Y.X t.val.1)) (Y.X t.val.2)
      let e := pairingBoundary d Y ((n+1+1:ℕ):ℤ) η t'
      have h1 : pairingBoundary d Y ((n+1+1:ℕ):ℤ) η' t' = halfAddEquiv U e := by
        change pairingBoundary d Y ((n+1+1:ℕ):ℤ)
          (halfPairing d coverUniqueHalf Y ((n+1+1:ℕ):ℤ) η) t' = _
        rw [pairingBoundary_half,halfPairing_apply]
      have h2 : s.leading t = halfAddEquiv U (Δ t + gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t) := by
        exact halfPairing_apply d coverUniqueHalf Y ((n+1:ℕ):ℤ)
          (Δ+gradedTranspose d Y ((n+1:ℕ):ℤ) Δ) t
      have h3 : θ' t + θ' t = θ t := by
        exact congrFun (halfPairing_double d coverUniqueHalf X ((n+1:ℕ):ℤ) θ) t
      change pairingBoundary d Y ((n+1+1:ℕ):ℤ) η' t' = _
      rw [h1,h2]
      apply U.injective
      change halfAddEquiv U e + halfAddEquiv U e =
        (Δ t - halfAddEquiv U (Δ t + gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t) -
          projectiveAdjoint d (g.f t.val.1) ≫ θ' t ≫ g.f t.val.2) +
        (Δ t - halfAddEquiv U (Δ t + gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t) -
          projectiveAdjoint d (g.f t.val.1) ≫ θ' t ≫ g.f t.val.2)
      have h4 := halfAddEquiv_double U (Δ t + gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t)
      have h5 : projectiveAdjoint d (g.f t.val.1) ≫ θ' t ≫ g.f t.val.2 +
          projectiveAdjoint d (g.f t.val.1) ≫ θ' t ≫ g.f t.val.2 =
          projectiveAdjoint d (g.f t.val.1) ≫ θ t ≫ g.f t.val.2 := by
        rw [← comp_add,← add_comp,h3]
      rw [halfAddEquiv_double]
      have h6 : e = Δ t - gradedTranspose d Y ((n+1:ℕ):ℤ) Δ t -
          projectiveAdjoint d (g.f t.val.1) ≫ θ t ≫ g.f t.val.2 :=
        eq_sub_of_add_eq (hexchange t)
      rw [h6,← h5]
      conv_rhs => rw [sub_add_sub_comm,sub_add_sub_comm,h4]
      abel
    have hgτ : FZ.map g ≫ τ = 0 := splitF.chain_comp_zero
    have hind (i : ℤ) : (N-i)+(i+1)=((n+1+1:ℕ):ℤ) := by omega
    let H₀ : ∀ i k, (ComplexShape.down ℤ).Rel k i →
        ((FZ.obj (projectiveDualChain d N Y)).X i ⟶
          ((cokernel G₀).extend naturalChainEmbedding).X k) :=
      fun i k hik => orientationSign (N-i) •
        (R.map (η' ⟨(N-i,k),by
          have e : i+1=k := hik
          change (N-i)+k=((n+1+1:ℕ):ℤ)
          omega⟩) ≫ τ.f k)
    let ρ := V + Homotopy.nullHomotopicMap' H₀
    have Hρ : Homotopy V ρ :=
      (Homotopy.ofEq (add_zero V).symm).trans
        ((Homotopy.refl V).add (Homotopy.nullHomotopy' H₀).symm)
    have hρ (i : ℤ) : ρ.f i = R.map (Δ ⟨(N-i,i),by change (N-i)+i=((n+1:ℕ):ℤ); omega⟩) ≫ τ.f i := by
      have r1 : (ComplexShape.down ℤ).Rel (i+1) i := rfl
      have r2 : (ComplexShape.down ℤ).Rel i (i-1) := by
        change i-1+1=i
        omega
      let t : GradingIndex ((n+1:ℕ):ℤ) := ⟨(N-i,i),by change (N-i)+i=((n+1:ℕ):ℤ); omega⟩
      change V.f i + (Homotopy.nullHomotopicMap' H₀).f i = R.map (Δ t) ≫ τ.f i
      rw [Homotopy.nullHomotopicMap'_f r1 r2,hVf i]
      let u₁ : projectiveDualObj d (Y.X (N-i)) ⟶ Y.X i :=
        projectiveAdjoint d (Y.d (N-i+1) (N-i)) ≫
          η' ⟨(N-i+1,i),by change (N-i+1)+i=((n+1+1:ℕ):ℤ); omega⟩
      let u₂ : projectiveDualObj d (Y.X (N-i)) ⟶ Y.X i :=
        η' ⟨(N-i,i+1),hind i⟩ ≫ Y.d (i+1) i
      have hA : (FZ.obj (projectiveDualChain d N Y)).d i (i-1) ≫ H₀ (i-1) i r2 =
          R.map u₁ ≫ τ.f i := by
        have htr : ∀ (m : ℤ) (hm : m=N-i+1) (hmi : m+i=((n+1+1:ℕ):ℤ)),
            projectiveAdjoint d (Y.d m (N-i)) ≫ η' ⟨(m,i),hmi⟩ = u₁ := by
          intro m hm hmi
          subst hm
          rfl
        have hsign : orientationSign (N-i+1) * orientationSign (N-(i-1)) = 1 := by
          rw [show N-(i-1)=N-i+1 by ring]
          unfold orientationSign
          split <;> norm_num
        have h0 := htr (N-(i-1)) (by ring) (by omega)
        change R.map (orientationSign (N-i+1) • projectiveAdjoint d (Y.d (N-(i-1)) (N-i))) ≫
          (orientationSign (N-(i-1)) • (R.map (η' ⟨(N-(i-1),i),_⟩) ≫ τ.f i)) = R.map u₁ ≫ τ.f i
        rw [R.map_zsmul,zsmul_comp,comp_zsmul,smul_smul,hsign,one_smul,← Category.assoc,
          ← R.map_comp,h0]
      have hB : H₀ i (i+1) r1 ≫
            ((cokernel G₀).extend naturalChainEmbedding).d (i+1) i =
          orientationSign (N-i) • (R.map u₂ ≫ τ.f i) := by
        have hτd : τ.f (i+1) ≫ ((cokernel G₀).extend naturalChainEmbedding).d (i+1) i =
            R.map (Y.d (i+1) i) ≫ τ.f i := τ.comm (i+1) i
        change (orientationSign (N-i) • (R.map (η' ⟨(N-i,i+1),_⟩) ≫ τ.f (i+1))) ≫
          ((cokernel G₀).extend naturalChainEmbedding).d (i+1) i = _
        refine (Preadditive.zsmul_comp _ _ _).trans
          (congrArg (orientationSign (N-i) • ·) ?_)
        exact (Category.assoc _ _ _).trans ((congrArg (R.map _ ≫ ·) hτd).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ.f i) (R.map_comp _ _).symm)))
      rw [hA,hB]
      have hsum : s.leading t + (u₁ + orientationSign (N-i) • u₂) =
          Δ t - projectiveAdjoint d (g.f (N-i)) ≫ θ' t ≫ g.f i := by
        have h0 : u₁ + orientationSign (N-i) • u₂ =
            Δ t - s.leading t - projectiveAdjoint d (g.f (N-i)) ≫ θ' t ≫ g.f i := hpair t
        rw [h0]
        abel
      have hkill : R.map (projectiveAdjoint d (g.f (N-i)) ≫ θ' t ≫ g.f i) ≫ τ.f i = 0 := by
        have h0 : R.map (g.f i) ≫ τ.f i = 0 := congrArg (fun k => k.f i) hgτ
        exact (congrArg (· ≫ τ.f i)
            ((congrArg R.map (Category.assoc _ _ _).symm).trans (R.map_comp _ _))).trans
          ((Category.assoc _ _ _).trans ((congrArg (R.map _ ≫ ·) h0).trans comp_zero))
      exact map_exchange_comp R _ _ _ _ _ _ _ hsum hkill
    refine quasiIso_of_homotopyEq (restrictionHomotopy Hρ N) ?_
    exact collaredRelativeCap_quasiIso K D F M h w P Q g₀ r hr hstrict c rfl ρ hρ
  obtain ⟨E,hE⟩ := hrel
  have hm : N-1=(n:ℤ) := by
    change ((n+1:ℕ):ℤ)-1=n
    omega
  have hsplit : ∀ i, IsSplitMono (g.f i) := by
    intro i
    by_cases hi : ∃ q : ℕ, naturalChainEmbedding.f q=i
    · obtain ⟨q,hq⟩ := hi
      have h0 : IsSplitMono (g₀.f q) := by
        refine IsSplitMono.mk' ⟨(matrixCoverRepFunctor (G:=G)).preimage (r q),?_⟩
        apply (matrixCoverRepFunctor (G:=G)).map_injective
        refine ((matrixCoverRepFunctor (G:=G)).map_comp _ _).trans ?_
        rw [Functor.map_preimage]
        exact (hr q).trans ((matrixCoverRepFunctor (G:=G)).map_id _).symm
      change IsSplitMono ((extendMap g₀ naturalChainEmbedding).f i)
      rw [extendMap_f g₀ _ hq]
      infer_instance
    · have h0 : IsZero (X.X i) := P.K.isZero_extend_X naturalChainEmbedding i
        (fun q hq => hi ⟨q,hq⟩)
      exact IsSplitMono.mk' ⟨0,h0.eq_of_src _ _⟩
  refine ⟨Q,g₀,hg,hz,hc,⟨hbdry (N-1) hm (relativeBoundaryDiagonal_cycle d TM LM n z hz),
    ⟨E,fun i => ?_⟩⟩,hsplit⟩
  rw [hE]
  rfl

include K D in
theorem symmetricLClass_actualCoverSymmetricPoincare_eq_zero
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1))
    (hw : freeSimplicialMap (TopCat.toSSet.map h.hom) n M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) n D.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) n w)
    (P : MatrixCoverModel M ((h.hom ≫ singularSubspaceIncl A) ≫ F)) :
    symmetricLClass (coverAdjoint G) (actualCoverSymmetricPoincare P) = 0 := by
  obtain ⟨Q,g₀,hg,hz,hc,hnd,-⟩ := exists_collaredRelativePoincareStructure K D F M h w hw P
  let d := coverAdjoint G
  let X := matrixCoverModelExtended P
  let N : ℤ := ((n+1:ℕ):ℤ)
  let TM := classifyingCoverSingularFreeOrbit ((h.hom ≫ singularSubspaceIncl A) ≫ F)
  let LM := matrixCoverEquivariantPath P
  let z := M.fundamentalFreeCycle
  have hXb : boundedProjectiveChain X := ⟨0,n,matrixCoverModelExtended_bounded P⟩
  have hYb : boundedProjectiveChain (matrixCoverModelExtended Q) :=
    ⟨0,((n+1:ℕ):ℤ),matrixCoverModelExtended_bounded Q⟩
  have hm : N-1=(n:ℤ) := by
    change ((n+1:ℕ):ℤ)-1=n
    omega
  have hquasi : ∀ (m : ℤ) (hm : m=(n:ℤ))
      (hcyc : pairingBoundary d X m (fun t => coverMatrixDiagonal P ⟨t.val,t.property.trans hm⟩) = 0),
      HEq (quasiOfSymmetric d (symmetricStructureOfDiagonal d coverUniqueHalf _ hcyc))
        (quasiOfSymmetric d (actualCoverSymmetricStructure P)) := by
    intro m hm hcyc
    subst hm
    exact HEq.rfl
  let T := relativePoincarePairOfNondegenerate d _ hXb hYb hnd
  have h0 := symmetricLClass_boundary d T
  have hh : HEq (symmetricLClass d (T.boundary d)) (symmetricLClass d (actualCoverSymmetricPoincare P)) :=
    symmetricLClass_heq_of_heq d hm _ _ rfl
      (hquasi (N-1) hm (relativeBoundaryDiagonal_cycle d TM LM n z hz))
  have hzero : ∀ (m k : ℤ) (_ : m=k) (x : ProjectiveSymmetricL d m) (y : ProjectiveSymmetricL d k),
      HEq x y → x=0 → y=0 := by
    intro m k e x y hxy hx
    subst e
    exact (eq_of_heq hxy).symm.trans hx
  exact hzero _ _ hm _ _ hh h0

include K D in
theorem complexSymmetricSignature_eq_zero_of_collared
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1))
    (hw : freeSimplicialMap (TopCat.toSSet.map h.hom) n M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) n D.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) n w) :
    complexSymmetricSignature M ((h.hom ≫ singularSubspaceIncl A) ≫ F) = 0 := by
  have h0 : actualSymmetricSignature M ((h.hom ≫ singularSubspaceIncl A) ≫ F) = 0 :=
    symmetricLClass_actualCoverSymmetricPoincare_eq_zero K D F M h w hw _
  rw [complexSymmetricSignature,h0]
  exact map_zero _

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Fin n → ℝ) A]
  [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] in
theorem collaredEdge_rational_cycle (D : CollaredFundamentalCycle (W:=W) (A:=A) n) :
    (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))) n).g.hom
      (oaiIntegralChainToRationalFree (TopCat.of A) n D.edge) = 0 := by
  change (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).d n (n-1)
    (oaiIntegralChainToRationalFree (TopCat.of A) n D.edge) = 0
  cases n with
  | zero =>
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    rfl
  | succ k =>
    rw [show k+1-1=k from rfl,freeSimplicialComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) k
      (oaiIntegralChainToRationalFree (TopCat.of A) (k+1) D.edge) = 0
    have h : Chains.boundary ℤ k D.edge = 0 := by
      apply Chains.injective_push ℤ (f:=Chains.inclusion A) Subtype.val_injective k
      rw [map_zero,Chains.push_boundary,← D.edge_eq]
      exact (singularComplex ℤ W).d_sq k D.chain
    rw [oaiIntegralChainToRationalFree_boundary,h,map_zero]

omit [T2Space W] [CompactSpace W] [SecondCountableTopology W] [ChartedSpace (Fin n → ℝ) A]
  [ChartedSpace (Fin (n+1) → ℝ) (↥(Aᶜ))] in
theorem exists_collaredEdgeChain (D : CollaredFundamentalCycle (W:=W) (A:=A) n)
    (hedge : HomologicalComplex.homologyMap
        (simpChainFreeComplexIso (TopCat.toSSet.obj (TopCat.of A))).inv n
        (chainClass _ n ⟨oaiIntegralChainToRationalFree (TopCat.of A) n D.edge,
          collaredEdge_rational_cycle D⟩) = rationalHomologyMap h.hom n M.rationalFundamentalClass) :
    ∃ w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (n+1),
      freeSimplicialMap (TopCat.toSSet.map h.hom) n M.fundamentalFreeCycle =
        oaiIntegralChainToRationalFree (TopCat.of A) n D.edge +
          freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) n w := by
  let S := TopCat.toSSet.obj (TopCat.of A)
  let f := TopCat.toSSet.map h.hom
  let z := M.fundamentalFreeCycleData
  let y := shortComplexCycleMap ((HomologicalComplex.shortComplexFunctor' _ _ (n+1) n (n-1)).map
    (freeSimplicialComplexMap f)) z
  have hnat : (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom ≫ freeSimplicialComplexMap f =
      SSet.chainComplexMap f rationalCoefficient.{0} ≫ (simpChainFreeComplexIso S).hom :=
    (simpChainFreeComplexIso_natural f).symm
  let c : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex S) n).g.hom :=
    ⟨oaiIntegralChainToRationalFree (TopCat.of A) n D.edge,collaredEdge_rational_cycle D⟩
  have hy : chainClass _ n y = chainClass _ n c := by
    have h₁ := chainClass_natural (freeSimplicialComplexMap f) n z
    have h₂ := ((ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ n)
        M.rationalFundamentalClass).symm.trans
      (ConcreteCategory.congr_hom (congrArg (fun φ => HomologicalComplex.homologyMap φ n) hnat)
        M.rationalFundamentalClass)).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp _ _ n) M.rationalFundamentalClass)
    have h₃ := congrArg (HomologicalComplex.homologyMap (simpChainFreeComplexIso S).hom n) hedge
    have h₄ : HomologicalComplex.homologyMap (simpChainFreeComplexIso S).hom n
        (HomologicalComplex.homologyMap (simpChainFreeComplexIso S).inv n (chainClass _ n c)) =
          chainClass _ n c := by
      have he : HomologicalComplex.homologyMap (simpChainFreeComplexIso S).inv n ≫
          HomologicalComplex.homologyMap (simpChainFreeComplexIso S).hom n = 𝟙 _ := by
        rw [← HomologicalComplex.homologyMap_comp,Iso.inv_hom_id,HomologicalComplex.homologyMap_id]
      exact ConcreteCategory.congr_hom he (chainClass _ n c)
    rw [← h₁,M.fundamentalFreeCycle_class]
    exact h₂.trans (h₃.symm.trans h₄)
  obtain ⟨w,hw⟩ := (chainClass_eq_iff_boundary _ n y c).mp hy
  have hw'' : freeSimplicialBoundary S n w = freeSimplicialMap f n M.fundamentalFreeCycle -
      oaiIntegralChainToRationalFree (TopCat.of A) n D.edge := by
    rw [freeSimplicialComplex_d] at hw
    exact hw
  exact ⟨w,by rw [hw'',add_sub_cancel]⟩

end Collared

end Novikov
