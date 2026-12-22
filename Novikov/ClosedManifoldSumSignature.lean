module

public import Novikov.ClosedManifoldSum
public import Novikov.SymmetricSignatureChoice
public import Novikov.SymmetricSignatureNaturality
public import Novikov.ComplexSymmetricSignature

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits Representation
  HomologicalComplex Novikov.AdditiveAdjoint Opposite
open scoped Classical Simplicial

namespace Novikov

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Chains

variable {G : Type} [Group G] {S T U : SSet.{0}} (A : SimplicialGroupAction G S)
  (B : SimplicialGroupAction G T) (C : SimplicialGroupAction G U) (a : S ⟶ U) (b : T ⟶ U)
  (ha : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌), a.app _ (@SMul.smul G _ (A.action n).toSMul g x) =
    @SMul.smul G _ (C.action n).toSMul g (a.app _ x))
  (hb : ∀ (n : ℕ) (g : G) (x : T _⦋n⦌), b.app _ (@SMul.smul G _ (B.action n).toSMul g x) =
    @SMul.smul G _ (C.action n).toSMul g (b.app _ x))

def equivariantSummandProjection (n : ℕ) (hi : Function.Injective (a.app (op ⦋n⦌))) :
    equivariantChainDegree C n ⟶ equivariantChainDegree A n :=
  Rep.ofHom ⟨Finsupp.lcomapDomain (a.app (op ⦋n⦌)) hi, by
    intro g
    apply LinearMap.ext
    intro v
    refine Finsupp.ext fun x => ?_
    change (equivariantChainRep C n g v) (a.app _ x) =
      (equivariantChainRep A n g (Finsupp.comapDomain (a.app (op ⦋n⦌)) v hi.injOn)) x
    have hC : (equivariantChainRep C n g v) (a.app _ x) =
        v (@SMul.smul G _ (C.action n).toSMul g⁻¹ (a.app _ x)) := by
      let := C.action n
      change (Finsupp.mapDomain (fun y => g • y) v) (a.app _ x) = v (g⁻¹ • a.app _ x)
      conv_lhs => rw [← smul_inv_smul g (a.app _ x)]
      exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _
    have hA : (equivariantChainRep A n g (Finsupp.comapDomain (a.app (op ⦋n⦌)) v hi.injOn)) x =
        v (a.app _ (@SMul.smul G _ (A.action n).toSMul g⁻¹ x)) := by
      let := A.action n
      change (Finsupp.mapDomain (fun y => g • y) _) x = v (a.app _ (g⁻¹ • x))
      conv_lhs => rw [← smul_inv_smul g x]
      exact (Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _).trans
        (Finsupp.comapDomain_apply _ _ _ _)
    rw [hC, hA, ha]⟩

include hb in
theorem isIso_biprodDesc_equivariantSimplicialMap
    (h : ∀ n : ℕ, Function.Bijective (Sum.elim (a.app (op ⦋n⦌)) (b.app (op ⦋n⦌)))) :
    IsIso (biprod.desc (equivariantSimplicialMap A C a ha) (equivariantSimplicialMap B C b hb)) := by
  let α := equivariantSimplicialMap A C a ha
  let β := equivariantSimplicialMap B C b hb
  have hn (n : ℕ) : IsIso ((biprod.desc α β).f n) := by
    have hai : Function.Injective (a.app (op ⦋n⦌)) := fun x y e =>
      Sum.inl_injective ((h n).1 (a₁ := .inl x) (a₂ := .inl y) e)
    have hbi : Function.Injective (b.app (op ⦋n⦌)) := fun x y e =>
      Sum.inr_injective ((h n).1 (a₁ := .inr x) (a₂ := .inr y) e)
    have hab (x y) : a.app (op ⦋n⦌) x ≠ b.app (op ⦋n⦌) y := fun e =>
      Sum.inl_ne_inr ((h n).1 (a₁ := .inl x) (a₂ := .inr y) e)
    let p := equivariantSummandProjection A C a ha n hai
    let q := equivariantSummandProjection B C b hb n hbi
    have h₁ : α.f n ≫ p = 𝟙 _ := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun v => Finsupp.ext fun x => ?_))
      exact Finsupp.mapDomain_apply_of_injective hai v x
    have h₂ : α.f n ≫ q = 0 := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun v => Finsupp.ext fun y => ?_))
      exact Finsupp.mapDomain_of_notMem_range v (b.app (op ⦋n⦌) y) (fun ⟨x, e⟩ => hab x y e)
    have h₃ : β.f n ≫ p = 0 := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun v => Finsupp.ext fun x => ?_))
      exact Finsupp.mapDomain_of_notMem_range v (a.app (op ⦋n⦌) x) (fun ⟨y, e⟩ => hab x y e.symm)
    have h₄ : β.f n ≫ q = 𝟙 _ := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun v => Finsupp.ext fun y => ?_))
      exact Finsupp.mapDomain_apply_of_injective hbi v y
    have h₅ : p ≫ α.f n + q ≫ β.f n = 𝟙 _ := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun v => Finsupp.ext fun z => ?_))
      change (Finsupp.mapDomain (a.app (op ⦋n⦌)) (Finsupp.comapDomain (a.app (op ⦋n⦌)) v hai.injOn)) z +
        (Finsupp.mapDomain (b.app (op ⦋n⦌)) (Finsupp.comapDomain (b.app (op ⦋n⦌)) v hbi.injOn)) z = v z
      obtain ⟨x | y, rfl⟩ := (h n).2 z
      · simp only [Sum.elim_inl]
        rw [Finsupp.mapDomain_apply_of_injective hai, Finsupp.comapDomain_apply,
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨y, e⟩ => hab x y e.symm), add_zero]
      · simp only [Sum.elim_inr]
        rw [Finsupp.mapDomain_apply_of_injective hbi, Finsupp.comapDomain_apply,
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨x, e⟩ => hab x y e), zero_add]
    let e := biprodXIso (equivariantSimplicialComplex A) (equivariantSimplicialComplex B) n
    have he : (biprod.desc α β).f n = e.hom ≫ biprod.desc (α.f n) (β.f n) := by
      rw [← Iso.inv_comp_eq]
      apply biprod.hom_ext'
      · rw [biprod.inl_desc, ← Category.assoc, inl_biprodXIso_inv, ← HomologicalComplex.comp_f,
          biprod.inl_desc]
      · rw [biprod.inr_desc, ← Category.assoc, inr_biprodXIso_inv, ← HomologicalComplex.comp_f,
          biprod.inr_desc]
    have hd : IsIso (biprod.desc (α.f n) (β.f n)) := by
      refine ⟨biprod.lift p q, ?_, ?_⟩
      · apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, Category.comp_id]
          apply biprod.hom_ext
          · exact (Category.assoc _ _ _).trans ((congrArg (α.f n ≫ ·) (biprod.lift_fst p q)).trans
              (h₁.trans biprod.inl_fst.symm))
          · exact (Category.assoc _ _ _).trans ((congrArg (α.f n ≫ ·) (biprod.lift_snd p q)).trans
              (h₂.trans biprod.inl_snd.symm))
        · rw [biprod.inr_desc_assoc, Category.comp_id]
          apply biprod.hom_ext
          · exact (Category.assoc _ _ _).trans ((congrArg (β.f n ≫ ·) (biprod.lift_fst p q)).trans
              (h₃.trans biprod.inr_fst.symm))
          · exact (Category.assoc _ _ _).trans ((congrArg (β.f n ≫ ·) (biprod.lift_snd p q)).trans
              (h₄.trans biprod.inr_snd.symm))
      · exact biprod.lift_desc.trans h₅
    rw [he]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

end Chains

def biprodHomotopyEquiv {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {ι : Type*} {c : ComplexShape ι} {X X' Y Y' : HomologicalComplex V c}
    (e : HomotopyEquiv X X') (e' : HomotopyEquiv Y Y') : HomotopyEquiv (X ⊞ Y) (X' ⊞ Y') where
  hom := biprod.map e.hom e'.hom
  inv := biprod.map e.inv e'.inv
  homotopyHomInvId :=
    (Homotopy.ofEq (show biprod.map e.hom e'.hom ≫ biprod.map e.inv e'.inv =
        biprod.fst ≫ (e.hom ≫ e.inv) ≫ biprod.inl +
          biprod.snd ≫ (e'.hom ≫ e'.inv) ≫ biprod.inr by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp)).trans
    ((((e.homotopyHomInvId.compRight biprod.inl).compLeft biprod.fst).add
      ((e'.homotopyHomInvId.compRight biprod.inr).compLeft biprod.snd)).trans
      (Homotopy.ofEq (by rw [Category.id_comp, Category.id_comp, biprod.total])))
  homotopyInvHomId :=
    (Homotopy.ofEq (show biprod.map e.inv e'.inv ≫ biprod.map e.hom e'.hom =
        biprod.fst ≫ (e.inv ≫ e.hom) ≫ biprod.inl +
          biprod.snd ≫ (e'.inv ≫ e'.hom) ≫ biprod.inr by
      apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp)).trans
    ((((e.homotopyInvHomId.compRight biprod.inl).compLeft biprod.fst).add
      ((e'.homotopyInvHomId.compRight biprod.inr).compLeft biprod.snd)).trans
      (Homotopy.ofEq (by rw [Category.id_comp, Category.id_comp, biprod.total])))

theorem groupRingCapComplexMap_add {G : Type} [Group G] {S T : SSet.{0}}
    {A : SimplicialGroupAction G S} {b : S ⟶ T} (P : FreeSimplicialOrbit A b) (n : ℕ)
    (z z' w : freeSimplicialChain T n) (e : w = z + z')
    (hz : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z)=0)
    (hz' : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ z')=0)
    (hw : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary T k (h ▸ w)=0) :
    groupRingCapComplexMap P n w hw =
      groupRingCapComplexMap P n z hz + groupRingCapComplexMap P n z' hz' := by
  subst e
  apply HomologicalComplex.Hom.ext
  funext i
  change groupRingCapComponent P n (z+z') i =
    groupRingCapComponent P n z i + groupRingCapComponent P n z' i
  unfold groupRingCapComponent
  split_ifs with h
  · dsimp only
    have hm (p q : ℕ) (hn : p+q=n) : groupRingCapMap P p q n hn (z+z') =
        groupRingCapMap P p q n hn z + groupRingCapMap P p q n hn z' := by
      refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun φ => ?_))
      change groupRingOrbitCap A p q φ (orbitAlexanderWhitneyComponent P p q n hn (z+z')) =
        groupRingOrbitCap A p q φ (orbitAlexanderWhitneyComponent P p q n hn z) +
          groupRingOrbitCap A p q φ (orbitAlexanderWhitneyComponent P p q n hn z')
      rw [map_add, map_add]
    refine (congrArg (fun k => _ ≫ k ≫ _) (hm _ _ _)).trans ?_
    exact (congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
      (Preadditive.comp_add _ _ _ _ _ _)
  · rw [add_zero]

section Cover

variable {G : Type} [Group G] {n : ℕ} (M N : ClosedOrientedManifold.{0} n)
  (g : sumSpace M N ⟶ classifyingSpace G)

theorem classifyingCoverSum_bijective (q : ℕ) :
    Function.Bijective (Sum.elim
      ((TopCat.toSSet.map (classifyingCoverMap g (sumLeft M N))).app (op ⦋q⦌))
      ((TopCat.toSSet.map (classifyingCoverMap g (sumRight M N))).app (op ⦋q⦌))) := by
  let E₁ := TopCat.toSSetObjEquiv (classifyingCoverTop (sumLeft M N ≫ g)) (op ⦋q⦌)
  let E₂ := TopCat.toSSetObjEquiv (classifyingCoverTop (sumRight M N ≫ g)) (op ⦋q⦌)
  let E := TopCat.toSSetObjEquiv (classifyingCoverTop g) (op ⦋q⦌)
  have h₁ (s) : E ((TopCat.toSSet.map (classifyingCoverMap g (sumLeft M N))).app (op ⦋q⦌) s) =
      (classifyingCoverMap g (sumLeft M N)).hom.comp (E₁ s) := rfl
  have h₂ (s) : E ((TopCat.toSSet.map (classifyingCoverMap g (sumRight M N))).app (op ⦋q⦌) s) =
      (classifyingCoverMap g (sumRight M N)).hom.comp (E₂ s) := rfl
  have pt : Nonempty (SimplexWeight ⦋q⦌) := ⟨Convexity.StdSimplex.single 0⟩
  obtain ⟨z₀⟩ := pt
  constructor
  · rintro (s | s) (t | t) e <;> have e' := congrArg E e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e'
    · rw [h₁, h₁] at e'
      refine congrArg Sum.inl (E₁.injective (ContinuousMap.ext fun z => Subtype.ext ?_))
      have h := congrArg Subtype.val (ContinuousMap.congr_fun e' z)
      exact Prod.ext (Sum.inl_injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    · rw [h₁, h₂] at e'
      exact (Sum.inl_ne_inr (congrArg (fun y => y.val.1) (ContinuousMap.congr_fun e' z₀))).elim
    · rw [h₂, h₁] at e'
      exact (Sum.inr_ne_inl (congrArg (fun y => y.val.1) (ContinuousMap.congr_fun e' z₀))).elim
    · rw [h₂, h₂] at e'
      refine congrArg Sum.inr (E₂.injective (ContinuousMap.ext fun z => Subtype.ext ?_))
      have h := congrArg Subtype.val (ContinuousMap.congr_fun e' z)
      exact Prod.ext (Sum.inr_injective (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  · intro s
    let σ := E s
    let c : C(SimplexWeight ⦋q⦌, M.space ⊕ N.space) :=
      ⟨fun z => (σ z).val.1, continuous_fst.comp (continuous_subtype_val.comp σ.continuous)⟩
    have : PreconnectedSpace (SimplexWeight ⦋q⦌) := inferInstance
    have hcl : IsClopen (c ⁻¹' Set.range Sum.inl) :=
      ⟨isClosed_range_inl.preimage c.continuous, isOpen_range_inl.preimage c.continuous⟩
    rcases isClopen_iff.mp hcl with h | h
    · have hr (z) : ∃ y, Sum.inr y = c z := by
        rcases e : c z with x | y
        · exact (Set.eq_empty_iff_forall_notMem.mp h z ⟨x, e.symm⟩).elim
        · exact ⟨y, rfl⟩
      choose y hy using hr
      have hyc : Continuous y := Topology.IsEmbedding.inr.continuous_iff.mpr
        (c.continuous.congr fun z => (hy z).symm)
      have hmem (z : SimplexWeight ⦋q⦌) :
          classifyingModelMap (sumRight M N ≫ g) (y z) = universalProjectionMap G (σ z).val.2 := by
        have hz := (σ z).property
        rw [show (σ z).val.1 = Sum.inr (y z) from (hy z).symm] at hz
        exact hz
      have hsnd : Continuous fun z : SimplexWeight ⦋q⦌ => (σ z).val.2 :=
        continuous_snd.comp (continuous_subtype_val.comp σ.continuous)
      let τ : C(SimplexWeight ⦋q⦌, classifyingCoverTop (sumRight M N ≫ g)) :=
        ⟨fun z => (⟨(y z, (σ z).val.2), hmem z⟩ : ClassifyingCover (sumRight M N ≫ g)),
          Continuous.subtype_mk (hyc.prodMk hsnd) hmem⟩
      refine ⟨.inr (E₂.symm τ), E.injective ?_⟩
      rw [Sum.elim_inr, h₂, E₂.apply_symm_apply]
      exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hy z) rfl)
    · have hr (z) : ∃ x, Sum.inl x = c z := (show z ∈ c ⁻¹' Set.range Sum.inl by rw [h]; trivial)
      choose x hx using hr
      have hxc : Continuous x := Topology.IsEmbedding.inl.continuous_iff.mpr
        (c.continuous.congr fun z => (hx z).symm)
      have hmem (z : SimplexWeight ⦋q⦌) :
          classifyingModelMap (sumLeft M N ≫ g) (x z) = universalProjectionMap G (σ z).val.2 := by
        have hz := (σ z).property
        rw [show (σ z).val.1 = Sum.inl (x z) from (hx z).symm] at hz
        exact hz
      have hsnd : Continuous fun z : SimplexWeight ⦋q⦌ => (σ z).val.2 :=
        continuous_snd.comp (continuous_subtype_val.comp σ.continuous)
      let τ : C(SimplexWeight ⦋q⦌, classifyingCoverTop (sumLeft M N ≫ g)) :=
        ⟨fun z => (⟨(x z, (σ z).val.2), hmem z⟩ : ClassifyingCover (sumLeft M N ≫ g)),
          Continuous.subtype_mk (hxc.prodMk hsnd) hmem⟩
      refine ⟨.inl (E₁.symm τ), E.injective ?_⟩
      rw [Sum.elim_inl, h₁, E₁.apply_symm_apply]
      exact ContinuousMap.ext fun z => Subtype.ext (Prod.ext (hx z) rfl)

abbrev sumCoverLeft : equivariantSimplicialComplex (classifyingCoverSingularAction (sumLeft M N ≫ g)) ⟶
    equivariantSimplicialComplex (classifyingCoverSingularAction g) :=
  equivariantSimplicialMap _ _ (TopCat.toSSet.map (classifyingCoverMap g (sumLeft M N)))
    (classifyingCoverMap_simplicialEquivariant g (sumLeft M N))

abbrev sumCoverRight : equivariantSimplicialComplex (classifyingCoverSingularAction (sumRight M N ≫ g)) ⟶
    equivariantSimplicialComplex (classifyingCoverSingularAction g) :=
  equivariantSimplicialMap _ _ (TopCat.toSSet.map (classifyingCoverMap g (sumRight M N)))
    (classifyingCoverMap_simplicialEquivariant g (sumRight M N))

theorem isIso_sumCover : IsIso (biprod.desc (sumCoverLeft M N g) (sumCoverRight M N g)) :=
  isIso_biprodDesc_equivariantSimplicialMap _ _ _ _ _ _ _
    (classifyingCoverSum_bijective M N g)

variable (A : MatrixCoverModel M (sumLeft M N ≫ g)) (B : MatrixCoverModel N (sumRight M N ≫ g))

abbrev repChainFunctor (G : Type) [Group G] :=
  (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)

def repChainBiprodIso : (repChainFunctor G).obj (A.K ⊞ B.K) ≅
    (repChainFunctor G).obj A.K ⊞ (repChainFunctor G).obj B.K where
  hom := biprod.lift ((repChainFunctor G).map biprod.fst) ((repChainFunctor G).map biprod.snd)
  inv := biprod.desc ((repChainFunctor G).map biprod.inl) ((repChainFunctor G).map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_add,
      biprod.total, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [biprod.inl_desc_assoc, biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst,
        biprod.lift_snd, ← CategoryTheory.Functor.map_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst,
        biprod.inr_snd, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero, Category.comp_id]

def sumCoverModel : MatrixCoverModel (sumClosedManifold M N) g where
  K := A.K ⊞ B.K
  bounded q hq := by
    refine IsZero.of_iso ?_ (biprodXIso A.K B.K q)
    exact (biprod_isZero_iff _ _).mpr ⟨A.bounded q hq, B.bounded q hq⟩
  equivalence :=
    (HomotopyEquiv.ofIso (repChainBiprodIso M N g A B)).trans
      ((biprodHomotopyEquiv A.equivalence B.equivalence).trans
        (HomotopyEquiv.ofIso (@asIso _ _ _ _ (biprod.desc (sumCoverLeft M N g) (sumCoverRight M N g))
          (isIso_sumCover M N g))))

theorem sumCoverLeft_inv :
    sumCoverLeft M N g ≫ (sumCoverModel M N g A B).equivalence.inv =
      A.equivalence.inv ≫ (repChainFunctor G).map biprod.inl := by
  have := isIso_sumCover M N g
  have h : sumCoverLeft M N g ≫ inv (biprod.desc (sumCoverLeft M N g) (sumCoverRight M N g)) =
      biprod.inl := by
    rw [IsIso.comp_inv_eq, biprod.inl_desc]
  change sumCoverLeft M N g ≫ (inv (biprod.desc (sumCoverLeft M N g) (sumCoverRight M N g)) ≫
    biprod.map A.equivalence.inv B.equivalence.inv) ≫ (repChainBiprodIso M N g A B).inv = _
  rw [Category.assoc, ← Category.assoc (sumCoverLeft M N g), h, biprod.inl_map_assoc,
    repChainBiprodIso]
  exact congrArg (A.equivalence.inv ≫ ·) (biprod.inl_desc _ _)

theorem sumCoverRight_inv :
    sumCoverRight M N g ≫ (sumCoverModel M N g A B).equivalence.inv =
      B.equivalence.inv ≫ (repChainFunctor G).map biprod.inr := by
  have := isIso_sumCover M N g
  have h : sumCoverRight M N g ≫ inv (biprod.desc (sumCoverLeft M N g) (sumCoverRight M N g)) =
      biprod.inr := by
    rw [IsIso.comp_inv_eq, biprod.inr_desc]
  change sumCoverRight M N g ≫ (inv (biprod.desc (sumCoverLeft M N g) (sumCoverRight M N g)) ≫
    biprod.map A.equivalence.inv B.equivalence.inv) ≫ (repChainBiprodIso M N g A B).inv = _
  rw [Category.assoc, ← Category.assoc (sumCoverRight M N g), h, biprod.inr_map_assoc,
    repChainBiprodIso]
  exact congrArg (B.equivalence.inv ≫ ·) (biprod.inr_desc _ _)

theorem sumFundamentalCap_homotopy :
    Nonempty (Homotopy (coverFundamentalCapMap (sumClosedManifold M N) g)
      (extendMap (signedGroupRingDualMap (TopCat.toSSet.map (classifyingCoverMap g (sumLeft M N)))
            (classifyingCoverMap_simplicialEquivariant g (sumLeft M N)))
          (ComplexShape.embeddingUpIntGE 0) ≫
          coverFundamentalCapMap M (sumLeft M N ≫ g) ≫
          extendMap (sumCoverLeft M N g) (ComplexShape.embeddingUpIntLE n) +
        extendMap (signedGroupRingDualMap (TopCat.toSSet.map (classifyingCoverMap g (sumRight M N)))
            (classifyingCoverMap_simplicialEquivariant g (sumRight M N)))
          (ComplexShape.embeddingUpIntGE 0) ≫
          coverFundamentalCapMap N (sumRight M N ≫ g) ≫
          extendMap (sumCoverRight M N g) (ComplexShape.embeddingUpIntLE n))) := by
  let T := classifyingCoverSingularFreeOrbit g
  let P := sumClosedManifold M N
  let zM := freeSimplicialMap (TopCat.toSSet.map (sumLeft M N)) n M.fundamentalFreeCycle
  let zN := freeSimplicialMap (TopCat.toSSet.map (sumRight M N)) n N.fundamentalFreeCycle
  have hcyc {Z : ClosedOrientedManifold.{0} n} (c : Z.space ⟶ sumSpace M N) (k : ℕ) (h : n=k+1) :
      freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k (cast (congrArg
        (freeSimplicialChain (TopCat.toSSet.obj (sumSpace M N))) h)
        (freeSimplicialMap (TopCat.toSSet.map c) n Z.fundamentalFreeCycle)) = 0 := by
    subst h
    change freeSimplicialBoundary _ k
      (freeSimplicialMap (TopCat.toSSet.map c) (k+1) Z.fundamentalFreeCycle) = 0
    rw [freeSimplicialMap_boundary]
    have hh : freeSimplicialBoundary (TopCat.toSSet.obj Z.space) k Z.fundamentalFreeCycle = 0 :=
      Z.fundamentalFreeCycle_cycle k rfl
    rw [hh, map_zero]
  have hzM : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k (h ▸ zM) = 0 :=
    fun k h => by subst h; exact hcyc (sumLeft M N) k rfl
  have hzN : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k (h ▸ zN) = 0 :=
    fun k h => by subst h; exact hcyc (sumRight M N) k rfl
  have hzP : ∀ k, ∀ h : n=k+1,
      freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k (h ▸ P.fundamentalFreeCycle) = 0 :=
    fun k h => by subst h; exact P.fundamentalFreeCycle_cycle k rfl
  have hsum : ∀ k, ∀ h : n=k+1,
      freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k (h ▸ (zM+zN)) = 0 := by
    intro k h
    subst h
    change freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k (zM+zN) = 0
    rw [map_add]
    exact (congrArg₂ (· + ·) (hzM k rfl) (hzN k rfl)).trans (add_zero 0)
  let C := freeSimplicialComplex (TopCat.toSSet.obj (sumSpace M N))
  let push {Z : ClosedOrientedManifold.{0} n} (c : Z.space ⟶ sumSpace M N) :
      LinearMap.ker (chainDegreeShortComplex C n).g.hom :=
    shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map
      (freeSimplicialComplexMap (TopCat.toSSet.map c))) Z.fundamentalFreeCycleData
  have hpush {Z : ClosedOrientedManifold.{0} n} (c : Z.space ⟶ sumSpace M N) :
      chainClass C n (push c) = homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj (sumSpace M N))).hom n
        (rationalHomologyMap c n Z.rationalFundamentalClass) := by
    have h₁ := chainClass_natural (freeSimplicialComplexMap (TopCat.toSSet.map c)) n
      Z.fundamentalFreeCycleData
    rw [Z.fundamentalFreeCycle_class] at h₁
    have hnat : (simpChainFreeComplexIso (TopCat.toSSet.obj Z.space)).hom ≫
          freeSimplicialComplexMap (TopCat.toSSet.map c) =
        SSet.chainComplexMap (TopCat.toSSet.map c) rationalCoefficient.{0} ≫
          (simpChainFreeComplexIso (TopCat.toSSet.obj (sumSpace M N))).hom :=
      (simpChainFreeComplexIso_natural _).symm
    have h₂ := ((ConcreteCategory.congr_hom (homologyMap_comp _ _ n)
        Z.rationalFundamentalClass).symm.trans
      (ConcreteCategory.congr_hom (congrArg (fun φ => homologyMap φ n) hnat)
        Z.rationalFundamentalClass)).trans
      (ConcreteCategory.congr_hom (homologyMap_comp _ _ n) Z.rationalFundamentalClass)
    exact h₁.symm.trans h₂
  have hclass : chainClass C n P.fundamentalFreeCycleData =
      chainClass C n (push (sumLeft M N) + push (sumRight M N)) := by
    rw [map_add, hpush, hpush]
    refine (P.fundamentalFreeCycle_class).trans ?_
    refine Eq.trans ?_ (map_add (homologyMap (simpChainFreeComplexIso
      (TopCat.toSSet.obj (sumSpace M N))).hom n).hom _ _)
    exact congrArg _ (sum_rationalFundamentalClass M N)
  obtain ⟨w, hw⟩ := (chainClass_eq_iff_boundary C n _ _).mp hclass
  rw [freeSimplicialComplex_d] at hw
  have h₁ : Homotopy (coverFundamentalCapMap P g)
      (groupRingCapComplexMap T n (zM+zN) hsum) :=
    groupRingCapComplexMap_homotopy T n P.fundamentalFreeCycle (zM+zN) hzP hsum w hw
  have hnat {Z : ClosedOrientedManifold.{0} n} (c : Z.space ⟶ sumSpace M N)
      (hc : ∀ k, ∀ h : n=k+1, freeSimplicialBoundary (TopCat.toSSet.obj (sumSpace M N)) k
        (h ▸ freeSimplicialMap (TopCat.toSSet.map c) n Z.fundamentalFreeCycle) = 0) :=
    groupRingCapComplexMap_natural (TopCat.toSSet.map (classifyingCoverMap g c))
      (classifyingCoverMap_simplicialEquivariant g c)
      (classifyingCoverSingularFreeOrbit (c ≫ g)) T (TopCat.toSSet.map c)
      (classifyingCoverMap_simplicialSquare g c) n Z.fundamentalFreeCycle
      (fun k h => by subst n; exact Z.fundamentalFreeCycle_cycle k rfl) hc
  refine ⟨h₁.trans (Homotopy.ofEq ?_)⟩
  rw [groupRingCapComplexMap_add T n zM zN (zM+zN) rfl hzM hzN hsum,
    ← hnat (sumLeft M N) hzM, ← hnat (sumRight M N) hzN]
  rfl

theorem sumModelSingularDual
    {Z : ClosedOrientedManifold.{0} n} (c : Z.space ⟶ sumSpace M N)
    (C : MatrixCoverModel Z (c ≫ g)) (κ : C.K ⟶ (sumCoverModel M N g A B).K)
    (h : equivariantSimplicialMap _ _ (TopCat.toSSet.map (classifyingCoverMap g c))
          (classifyingCoverMap_simplicialEquivariant g c) ≫
          (sumCoverModel M N g A B).equivalence.inv =
        C.equivalence.inv ≫ (repChainFunctor G).map κ) :
    coverModelToSingularDual (sumCoverModel M N g A B) ≫
        extendMap (signedGroupRingDualMap (TopCat.toSSet.map (classifyingCoverMap g c))
          (classifyingCoverMap_simplicialEquivariant g c)) (ComplexShape.embeddingUpIntGE 0) =
      extendMap (repSignedDualMap ((repChainFunctor G).map κ)) (ComplexShape.embeddingUpIntGE 0) ≫
        coverModelToSingularDual C := by
  unfold coverModelToSingularDual
  refine (HomologicalComplex.extendMap_comp _ _ _).symm.trans
    ((congrArg (fun φ => extendMap φ (ComplexShape.embeddingUpIntGE 0)) ?_).trans
      (HomologicalComplex.extendMap_comp _ _ _))
  have e : repSignedDualMap (sumCoverModel M N g A B).equivalence.inv ≫
      repSignedDualMap (equivariantSimplicialMap (classifyingCoverSingularAction (c ≫ g))
        (classifyingCoverSingularAction g) (TopCat.toSSet.map (classifyingCoverMap g c))
        (classifyingCoverMap_simplicialEquivariant g c)) =
      repSignedDualMap ((repChainFunctor G).map κ) ≫ repSignedDualMap C.equivalence.inv :=
    (repSignedDualMap_comp _ _).symm.trans ((congrArg repSignedDualMap h).trans
      (repSignedDualMap_comp _ _))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))))

theorem sumModelSingularTarget {Z : ClosedOrientedManifold.{0} n} (c : Z.space ⟶ sumSpace M N)
    (C : MatrixCoverModel Z (c ≫ g)) (κ : C.K ⟶ (sumCoverModel M N g A B).K)
    (h : equivariantSimplicialMap _ _ (TopCat.toSSet.map (classifyingCoverMap g c))
          (classifyingCoverMap_simplicialEquivariant g c) ≫
          (sumCoverModel M N g A B).equivalence.inv =
        C.equivalence.inv ≫ (repChainFunctor G).map κ) :
    extendMap (equivariantSimplicialMap _ _ (TopCat.toSSet.map (classifyingCoverMap g c))
          (classifyingCoverMap_simplicialEquivariant g c)) (ComplexShape.embeddingUpIntLE n) ≫
        coverSingularToModelTarget (sumCoverModel M N g A B) =
      coverSingularToModelTarget C ≫
        extendMap ((repChainFunctor G).map κ) (ComplexShape.embeddingUpIntLE n) := by
  unfold coverSingularToModelTarget
  exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
    ((congrArg (fun φ => extendMap φ (ComplexShape.embeddingUpIntLE n)) h).trans
      (HomologicalComplex.extendMap_comp _ _ _))

theorem compSquares {V : Type*} [Category V] {a b b' c d e f e' : V} {s : a ⟶ b} {x : b ⟶ c}
    {k : c ⟶ d} {y : d ⟶ e} {t : e ⟶ f} {D : a ⟶ b'} {s' : b' ⟶ c} {t' : d ⟶ e'} {T : e' ⟶ f}
    (h₁ : s ≫ x = D ≫ s') (h₂ : y ≫ t = t' ≫ T) :
    (s ≫ x ≫ k ≫ y) ≫ t = D ≫ ((s' ≫ k) ≫ t') ≫ T := by
  simp only [Category.assoc]
  rw [h₂, ← Category.assoc s, h₁, Category.assoc]

theorem sumModelCap_homotopy :
    Nonempty (Homotopy (coverMatrixCapMap (sumCoverModel M N g A B))
      (extendMap (repSignedDualMap ((repChainFunctor G).map (biprod.inl : A.K ⟶ A.K ⊞ B.K)))
          (ComplexShape.embeddingUpIntGE 0) ≫ coverMatrixCapMap A ≫
          extendMap ((repChainFunctor G).map (biprod.inl : A.K ⟶ A.K ⊞ B.K))
            (ComplexShape.embeddingUpIntLE n) +
        extendMap (repSignedDualMap ((repChainFunctor G).map (biprod.inr : B.K ⟶ A.K ⊞ B.K)))
          (ComplexShape.embeddingUpIntGE 0) ≫ coverMatrixCapMap B ≫
          extendMap ((repChainFunctor G).map (biprod.inr : B.K ⟶ A.K ⊞ B.K))
            (ComplexShape.embeddingUpIntLE n))) := by
  obtain ⟨h⟩ := sumFundamentalCap_homotopy M N g
  refine ⟨?_⟩
  rw [coverMatrixCapMap_comparison (sumCoverModel M N g A B), coverMatrixCapMap_comparison A,
    coverMatrixCapMap_comparison B]
  have hh := (h.compLeft (coverModelToSingularDual (sumCoverModel M N g A B))).compRight
    (coverSingularToModelTarget (sumCoverModel M N g A B))
  refine (Homotopy.ofEq (by rfl)).trans (hh.trans (Homotopy.ofEq ?_))
  have dA := sumModelSingularDual M N g A B (sumLeft M N) A biprod.inl
    (sumCoverLeft_inv M N g A B)
  have dB := sumModelSingularDual M N g A B (sumRight M N) B biprod.inr
    (sumCoverRight_inv M N g A B)
  have tA := sumModelSingularTarget M N g A B (sumLeft M N) A biprod.inl (sumCoverLeft_inv M N g A B)
  have tB := sumModelSingularTarget M N g A B (sumRight M N) B biprod.inr (sumCoverRight_inv M N g A B)
  refine (congrArg (· ≫ _) (Preadditive.comp_add _ _ _ _ _ _)).trans
    ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ HAdd.hAdd ?_ ?_))
  · exact compSquares dA tA
  · exact compSquares dB tB

set_option backward.isDefEq.respectTransparency false in
theorem actualSymmetricSignatureOfModel_sumCoverModel :
    actualSymmetricSignatureOfModel (sumCoverModel M N g A B) =
      actualSymmetricSignatureOfModel A + actualSymmetricSignatureOfModel B := by
  let d := coverAdjoint G
  let Q := sumCoverModel M N g A B
  let X := matrixCoverModelExtended Q
  let ι : A.K ⟶ Q.K := biprod.inl
  let κ : B.K ⟶ Q.K := biprod.inr
  let u : matrixCoverModelExtended A ⟶ X := extendMap ι naturalChainEmbedding
  let v : matrixCoverModelExtended B ⟶ X := extendMap κ naturalChainEmbedding
  let a := pushPairing d u n (coverMatrixDiagonal A) + pushPairing d v n (coverMatrixDiagonal B)
  let b := coverMatrixDiagonal Q
  have ha : pairingBoundary d X n a = 0 := by
    change pairingBoundary d X n (pushPairing d u n (coverMatrixDiagonal A) +
      pushPairing d v n (coverMatrixDiagonal B)) = 0
    rw [map_add, pushPairing_boundary, pushPairing_boundary, coverMatrixDiagonal_cycle,
      coverMatrixDiagonal_cycle, map_zero, map_zero, add_zero]
  have hb : pairingBoundary d X n b = 0 := coverMatrixDiagonal_cycle Q
  have hc : pairingChainMap d X n a ha =
      (projectiveDualChainMap d n u ≫ coverMatrixRawCap A ≫ u) +
        (projectiveDualChainMap d n v ≫ coverMatrixRawCap B ≫ v) :=
    HomologicalComplex.Hom.ext (funext fun _ => rfl)
  obtain ⟨h⟩ := sumModelCap_homotopy M N g A B
  have hraw : Homotopy (coverMatrixRawCap Q)
      ((projectiveDualChainMap d n u ≫ coverMatrixRawCap A ≫ u) +
        (projectiveDualChainMap d n v ≫ coverMatrixRawCap B ≫ v)) := by
    let F := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℤ) ⋙
      (reverseChainEmbedding (n:ℤ)).restrictionFunctor (Rep ℚ G)
    have part (C : ClosedOrientedManifold.{0} n) (c : C.space ⟶ classifyingSpace G)
        (R : MatrixCoverModel C c) (κ : R.K ⟶ Q.K) :
        F.map (projectiveDualChainMap d n (extendMap κ naturalChainEmbedding) ≫
            coverMatrixRawCap R ≫ extendMap κ naturalChainEmbedding) =
          (coverRealizedDualIso Q).hom ≫
            (extendMap (repSignedDualMap ((repChainFunctor G).map κ))
                (ComplexShape.embeddingUpIntGE 0) ≫ coverMatrixCapMap R ≫
              extendMap ((repChainFunctor G).map κ) (ComplexShape.embeddingUpIntLE n)) ≫
            (coverRealizedTargetIso Q).inv := by
      have e₁ := coverRealizedDualIso_map R Q κ
      have e₂ := coverRealizedTargetIso_map R Q κ
      rw [F.map_comp, F.map_comp]
      rw [← e₁, ← e₂, coverMatrixCapMap]
      change _ = (coverRealizedDualIso Q).hom ≫
        (((coverRealizedDualIso Q).inv ≫
            F.map (projectiveDualChainMap d n (extendMap κ naturalChainEmbedding)) ≫
            (coverRealizedDualIso R).hom) ≫
          ((coverRealizedDualIso R).inv ≫ F.map (coverMatrixRawCap R) ≫
            (coverRealizedTargetIso R).hom) ≫
          ((coverRealizedTargetIso R).inv ≫ F.map (extendMap κ naturalChainEmbedding) ≫
            (coverRealizedTargetIso Q).hom)) ≫ (coverRealizedTargetIso Q).inv
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have hh := (h.compLeft (coverRealizedDualIso Q).hom).compRight (coverRealizedTargetIso Q).inv
    have e₀ : (coverRealizedDualIso Q).hom ≫ coverMatrixCapMap Q ≫ (coverRealizedTargetIso Q).inv =
        F.map (coverMatrixRawCap Q) := by
      rw [coverMatrixCapMap]
      change (coverRealizedDualIso Q).hom ≫ ((coverRealizedDualIso Q).inv ≫
        F.map (coverMatrixRawCap Q) ≫ (coverRealizedTargetIso Q).hom) ≫
          (coverRealizedTargetIso Q).inv = _
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    have hF : Homotopy (F.map (coverMatrixRawCap Q))
        (F.map ((projectiveDualChainMap d n u ≫ coverMatrixRawCap A ≫ u) +
          (projectiveDualChainMap d n v ≫ coverMatrixRawCap B ≫ v))) := by
      refine (Homotopy.ofEq ((Category.assoc _ _ _).trans e₀).symm).trans (hh.trans (Homotopy.ofEq ?_))
      rw [F.map_add, part M _ A ι, part N _ B κ, Preadditive.comp_add, Preadditive.add_comp]
      simp only [Category.assoc]
      rfl
    exact mapReverseHomotopyLift (matrixCoverRepFunctor (G:=G)) (n:ℤ) hF
  have hh : Homotopy (pairingChainMap d X n b hb) (pairingChainMap d X n a ha) :=
    hraw.trans (Homotopy.ofEq hc.symm)
  have hstruct : structureHomotopic d
      (addSymmetricStructures d (pushSymmetricStructure d u (actualCoverSymmetricStructure A))
        (pushSymmetricStructure d v (actualCoverSymmetricStructure B)))
      (actualCoverSymmetricStructure Q) := by
    have he : addSymmetricStructures d (pushSymmetricStructure d u (actualCoverSymmetricStructure A))
        (pushSymmetricStructure d v (actualCoverSymmetricStructure B)) =
        symmetricStructureOfDiagonal d coverUniqueHalf a ha := by
      have ext (p q : SymmetricStructure d X n) (h₁ : p.leading=q.leading) (h₂ : p.higher=q.higher) :
          p = q := by
        cases p
        cases q
        cases h₁
        cases h₂
        rfl
      change addSymmetricStructures d (pushSymmetricStructure d u
          (symmetricStructureOfDiagonal d coverUniqueHalf (coverMatrixDiagonal A)
            (coverMatrixDiagonal_cycle A)))
        (pushSymmetricStructure d v (symmetricStructureOfDiagonal d coverUniqueHalf
          (coverMatrixDiagonal B) (coverMatrixDiagonal_cycle B))) = _
      rw [symmetricStructureOfDiagonal_push, symmetricStructureOfDiagonal_push]
      refine ext _ _ ?_ ?_
      · exact (map_add (averageGradedPairing d coverUniqueHalf X n) _ _).symm
      · funext s
        exact add_zero _
    rw [he]
    exact symmetricStructureOfDiagonal_homotopic d coverUniqueHalf ha hb
      (pairingFromChainHomotopy d X n hh) (pairingFromChainHomotopy_boundary d X n a b ha hb hh)
  refine symmetricLClass_sum d (actualCoverSymmetricPoincare A) (actualCoverSymmetricPoincare B)
    (actualCoverSymmetricPoincare Q) ⟨u, v, extendMap biprod.fst naturalChainEmbedding,
      extendMap biprod.snd naturalChainEmbedding, ?_, ?_, ?_, ?_, ?_, hstruct⟩
  · exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (fun φ => extendMap φ naturalChainEmbedding) biprod.inl_fst).trans
        (HomologicalComplex.extendMap_id _ _))
  · exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (fun φ => extendMap φ naturalChainEmbedding) biprod.inr_snd).trans
        (HomologicalComplex.extendMap_id _ _))
  · exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (fun φ => extendMap φ naturalChainEmbedding) biprod.inl_snd).trans
        (HomologicalComplex.extendMap_zero _ _ _))
  · exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (fun φ => extendMap φ naturalChainEmbedding) biprod.inr_fst).trans
        (HomologicalComplex.extendMap_zero _ _ _))
  · exact (congrArg₂ (· + ·) (HomologicalComplex.extendMap_comp _ _ _).symm
      (HomologicalComplex.extendMap_comp _ _ _).symm).trans
      ((HomologicalComplex.extendMap_add _ _ _).symm.trans
        ((congrArg (fun φ => extendMap φ naturalChainEmbedding) biprod.total).trans
          (HomologicalComplex.extendMap_id _ _)))

end Cover

theorem complexSymmetricSignature_sumClosedManifold {G : Type} [Group G] {n : ℕ}
    (M N : ClosedOrientedManifold.{0} n) (g : sumSpace M N ⟶ classifyingSpace G) :
    complexSymmetricSignature (sumClosedManifold M N) g =
      complexSymmetricSignature M (sumLeft M N ≫ g) +
        complexSymmetricSignature N (sumRight M N ≫ g) := by
  obtain ⟨A⟩ := matrixCoverModel_exists M (sumLeft M N ≫ g)
  obtain ⟨B⟩ := matrixCoverModel_exists N (sumRight M N ≫ g)
  have h : actualSymmetricSignature (sumClosedManifold M N) g =
      actualSymmetricSignature M (sumLeft M N ≫ g) +
        actualSymmetricSignature N (sumRight M N ≫ g) := by
    unfold actualSymmetricSignature
    rw [actualSymmetricSignatureOfModel_eq (matrixCoverModel_exists (sumClosedManifold M N) g).some
        (sumCoverModel M N g A B),
      actualSymmetricSignatureOfModel_eq (matrixCoverModel_exists M (sumLeft M N ≫ g)).some A,
      actualSymmetricSignatureOfModel_eq (matrixCoverModel_exists N (sumRight M N ≫ g)).some B]
    exact actualSymmetricSignatureOfModel_sumCoverModel M N g A B
  unfold complexSymmetricSignature
  rw [h]
  exact map_add _ _ _

def sigmaFinSuccMap {k n : ℕ} (X : Fin (k+1) → ClosedOrientedManifold.{0} n)
    (y : (X 0).space ⊕ (Σ i : Fin k, (X i.succ).space)) : Σ i, (X i).space :=
  Sum.elim (fun x => (⟨0, x⟩ : Σ i, (X i).space)) (fun z => ⟨z.1.succ, z.2⟩) y

theorem sigmaFinSuccMap_bijective {k n : ℕ} (X : Fin (k+1) → ClosedOrientedManifold.{0} n) :
    Function.Bijective (sigmaFinSuccMap X) := by
  constructor
  · rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj h).2)
    · exact (Fin.succ_ne_zero j (Sigma.mk.inj h).1.symm).elim
    · exact (Fin.succ_ne_zero i (Sigma.mk.inj h).1).elim
    · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
      obtain rfl := Fin.succ_injective _ h₁
      obtain rfl := eq_of_heq h₂
      rfl
  · rintro ⟨i, x⟩
    induction i using Fin.cases with
    | zero => exact ⟨.inl x, rfl⟩
    | succ i => exact ⟨.inr ⟨i, x⟩, rfl⟩

theorem exists_disjointUnion_fin {G : Type} [Group G] {n k : ℕ}
    (X : Fin (k+1) → ClosedOrientedManifold.{0} n) (f : ∀ i, (X i).space ⟶ classifyingSpace G) :
    ∃ (P : ClosedOrientedManifold.{0} n) (h : (Σ i, (X i).space) ≃ₜ P.space)
      (g : P.space ⟶ classifyingSpace G),
      (∀ i x, g (h ⟨i, x⟩) = f i x) ∧
      P.rationalFundamentalClass = ∑ i, rationalHomologyMap
        (TopCat.ofHom ⟨fun x => h ⟨i, x⟩, h.continuous.comp continuous_sigmaMk⟩ :
          (X i).space ⟶ P.space) n (X i).rationalFundamentalClass ∧
      complexSymmetricSignature P g = ∑ i, complexSymmetricSignature (X i) (f i) := by
  induction k with
  | zero =>
    have := (X 0).compact
    have := (X 0).hausdorff
    have : ∀ i, CompactSpace (X i).space := fun i => (X i).compact
    have hm : Function.Bijective (Sigma.mk (β := fun i => (X i).space) 0) :=
      ⟨sigma_mk_injective, fun ⟨i, x⟩ => by
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact ⟨x, rfl⟩⟩
    have : ∀ i, T2Space (X i).space := fun i => (X i).hausdorff
    let h₀ : (X 0).space ≃ₜ Σ i, (X i).space :=
      continuous_sigmaMk.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hm)
    refine ⟨X 0, h₀.symm, f 0, ?_, ?_, ?_⟩
    · intro i x
      obtain rfl : i = 0 := Fin.fin_one_eq_zero i
      exact congrArg (f 0) (h₀.symm_apply_apply x)
    · rw [Fin.sum_univ_one]
      have e : (TopCat.ofHom ⟨fun x => h₀.symm ⟨0, x⟩, h₀.symm.continuous.comp continuous_sigmaMk⟩ :
          (X 0).space ⟶ (X 0).space) = 𝟙 _ := by
        ext x
        exact h₀.symm_apply_apply x
      rw [e, rationalHomologyMap_id]
      rfl
    · rw [Fin.sum_univ_one]
  | succ k ih =>
    obtain ⟨P, h, g, hg, hfund, hsig⟩ := ih (fun i => X i.succ) (fun i => f i.succ)
    have : ∀ i, CompactSpace (X i).space := fun i => (X i).compact
    have : ∀ i, T2Space (X i).space := fun i => (X i).hausdorff
    have := P.compact
    have := P.hausdorff
    let Q := sumClosedManifold (X 0) P
    let gQ : sumSpace (X 0) P ⟶ classifyingSpace G :=
      TopCat.ofHom ⟨Sum.elim (f 0) g, (f 0).hom.continuous.sumElim g.hom.continuous⟩
    let e : (X 0).space ⊕ P.space ≃ₜ Σ i, (X i).space :=
      ((Homeomorph.refl (X 0).space).sumCongr h.symm).trans
        (Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (sigmaFinSuccMap X) (sigmaFinSuccMap_bijective X))
          (by
            have hc : Continuous (sigmaFinSuccMap X) := by
              refine Continuous.sumElim (continuous_sigmaMk (σ := fun i => (X i).space)) ?_
              exact continuous_sigma fun i => continuous_sigmaMk (σ := fun i => (X i).space)
            exact hc))
    have e₁ (x : (X 0).space) : e (.inl x) = ⟨0, x⟩ := rfl
    have e₂ (i : Fin (k+1)) (x : (X i.succ).space) : e (.inr (h ⟨i, x⟩)) = ⟨i.succ, x⟩ := by
      change sigmaFinSuccMap X (.inr (h.symm (h ⟨i, x⟩))) = _
      rw [h.symm_apply_apply]
      rfl
    refine ⟨Q, e.symm, gQ, ?_, ?_, ?_⟩
    · intro i x
      induction i using Fin.cases with
      | zero =>
        have h0 : e.symm ⟨0, x⟩ = .inl x := (congrArg e.symm (e₁ x)).symm.trans (e.symm_apply_apply _)
        exact congrArg gQ h0
      | succ i =>
        have h0 : e.symm ⟨i.succ, x⟩ = .inr (h ⟨i, x⟩) :=
          (congrArg e.symm (e₂ i x)).symm.trans (e.symm_apply_apply _)
        exact (congrArg gQ h0).trans (hg i x)
    · have h₁ : (TopCat.ofHom ⟨fun x => e.symm ⟨0, x⟩, e.symm.continuous.comp continuous_sigmaMk⟩ :
          (X 0).space ⟶ Q.space) = sumLeft (X 0) P := by
        ext x
        exact (congrArg e.symm (e₁ x)).symm.trans (e.symm_apply_apply _)
      have h₂ (i : Fin (k+1)) :
          (TopCat.ofHom ⟨fun x => e.symm ⟨i.succ, x⟩, e.symm.continuous.comp continuous_sigmaMk⟩ :
            (X i.succ).space ⟶ Q.space) =
          (TopCat.ofHom ⟨fun x => h ⟨i, x⟩, h.continuous.comp continuous_sigmaMk⟩ :
            (X i.succ).space ⟶ P.space) ≫ sumRight (X 0) P := by
        ext x
        exact (congrArg e.symm (e₂ i x)).symm.trans (e.symm_apply_apply _)
      refine (sum_rationalFundamentalClass (X 0) P).trans
        (Eq.trans ?_ (Fin.sum_univ_succ (M := rationalHomology Q.space n) _).symm)
      refine congrArg₂ (· + ·) (congrArg (fun φ => rationalHomologyMap φ n
        (X 0).rationalFundamentalClass) h₁.symm) ?_
      rw [hfund, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (congrArg (fun φ => rationalHomologyMap φ n
        (X i.succ).rationalFundamentalClass) (h₂ i).symm)
      exact (LinearMap.congr_fun (rationalHomologyMap_comp _ _ n) _).symm
    · rw [Fin.sum_univ_succ, ← hsig]
      exact complexSymmetricSignature_sumClosedManifold (X 0) P gQ

theorem exists_disjointUnion {G : Type} [Group G] {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (X : ι → ClosedOrientedManifold.{0} n) (f : ∀ i, (X i).space ⟶ classifyingSpace G) :
    ∃ (P : ClosedOrientedManifold.{0} n) (h : (Σ i, (X i).space) ≃ₜ P.space)
      (g : P.space ⟶ classifyingSpace G),
      (∀ i x, g (h ⟨i, x⟩) = f i x) ∧
      P.rationalFundamentalClass = ∑ i, rationalHomologyMap
        (TopCat.ofHom ⟨fun x => h ⟨i, x⟩, h.continuous.comp continuous_sigmaMk⟩ :
          (X i).space ⟶ P.space) n (X i).rationalFundamentalClass ∧
      complexSymmetricSignature P g = ∑ i, complexSymmetricSignature (X i) (f i) := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k+1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  let e : Fin (k+1) ≃ ι := (Fintype.equivFinOfCardEq hk).symm
  obtain ⟨P, h, g, hg, hfund, hsig⟩ := exists_disjointUnion_fin (fun j => X (e j)) (fun j => f (e j))
  have (i : ι) : CompactSpace (X i).space := (X i).compact
  have (i : ι) : T2Space (X i).space := (X i).hausdorff
  have (j : Fin (k+1)) : CompactSpace (X (e j)).space := (X (e j)).compact
  let q : (Σ j, (X (e j)).space) → Σ i, (X i).space := fun y => ⟨e y.1, y.2⟩
  have hq : Function.Bijective q := by
    constructor
    · rintro ⟨a, x⟩ ⟨b, y⟩ hab
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj hab
      obtain rfl := e.injective h₁
      obtain rfl := eq_of_heq h₂
      rfl
    · rintro ⟨i, x⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      exact ⟨⟨j, x⟩, rfl⟩
  have hc : Continuous q := continuous_sigma fun j =>
    continuous_sigmaMk (σ := fun i => (X i).space) (i := e j)
  let φ : (Σ j, (X (e j)).space) ≃ₜ Σ i, (X i).space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hq) hc
  have hφ (j : Fin (k+1)) (x : (X (e j)).space) : φ.symm ⟨e j, x⟩ = ⟨j, x⟩ :=
    φ.symm_apply_apply ⟨j, x⟩
  refine ⟨P, φ.symm.trans h, g, ?_, ?_, ?_⟩
  · intro i x
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (congrArg (fun y => g (h y)) (hφ j x)).trans (hg j x)
  · rw [hfund]
    refine Fintype.sum_equiv e _ _ fun j => ?_
    refine congrArg (fun m => rationalHomologyMap m n (X (e j)).rationalFundamentalClass) ?_
    ext x
    exact (congrArg h (hφ j x)).symm
  · rw [hsig]
    exact Fintype.sum_equiv e _ _ fun _ => rfl

end Novikov
