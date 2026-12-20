module

public import Novikov.BarColumnCriterion
public import Novikov.FreeModuleBarAugmentation
public import Novikov.GoodSimplex
public import Novikov.TransverseAdBorel
public import Novikov.TrivialOrbitClassifying

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite OAI.Analysis
  OAI.Topology.SingularHomology
open scoped Simplicial unitInterval

namespace Novikov

open RationalStableSemiSimplicialData

def singularDeltaSet (X : Type) [TopologicalSpace X] : SemiSimplexCategoryᵒᵖ ⥤ Type 1 where
  obj S := ULift.{1} C(Simplex S.unop.len, X)
  map G := TypeCat.ofHom fun s => ⟨s.down.comp (simplexFace (TransverseAdSimplex.lengthHom G.unop))⟩
  map_id S := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ULift.down_injective
    refine ContinuousMap.ext fun x => ?_
    change s.down (simplexFace (TransverseAdSimplex.lengthHom (𝟙 S.unop)) x) = s.down x
    rw [TransverseAdSimplex.lengthHom_id, simplexFace_id]
  map_comp G H := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ULift.down_injective
    refine ContinuousMap.ext fun x => ?_
    change s.down (simplexFace (TransverseAdSimplex.lengthHom (H.unop ≫ G.unop)) x) =
      s.down (simplexFace (TransverseAdSimplex.lengthHom G.unop) (simplexFace (TransverseAdSimplex.lengthHom H.unop) x))
    rw [TransverseAdSimplex.lengthHom_comp, simplexFace_comp]

def singularDeltaMap {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (f : C(X, X')) :
    singularDeltaSet X ⟶ singularDeltaSet X' where
  app _ := TypeCat.ofHom fun s => ⟨f.comp s.down⟩
  naturality _ _ _ := rfl

theorem singularDeltaMap_id (X : Type) [TopologicalSpace X] :
    singularDeltaMap (ContinuousMap.id X) = 𝟙 _ := rfl

theorem singularDeltaMap_comp {X X' X'' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace X''] (f : C(X, X')) (g : C(X', X'')) :
    singularDeltaMap (g.comp f) = singularDeltaMap f ≫ singularDeltaMap g := rfl
def transverseAdSimplexMap (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    TransverseAdSimplex.level q k Y ⟶ singularDeltaSet (ThomSpace q k Y) where
  app _ := TypeCat.ofHom fun X => ⟨X.simplex⟩
  naturality _ _ _ := rfl

section Family

variable {C : Type} [Category.{0} C] (K : C ⥤ (SemiSimplexCategoryᵒᵖ ⥤ Type 1)) (k : ℤ)

def shiftedSetFamily : C ⥤ ChainComplex (ModuleCat.{1} ℚ) ℤ where
  obj x := shiftedSetChains k (K.obj x)
  map f := shiftedSetChainMap (K.map f) k
  map_id x := by rw [K.map_id, shiftedSetChainMap_id]
  map_comp f g := by rw [K.map_comp, shiftedSetChainMap_comp]

variable {L : SemiSimplexCategoryᵒᵖ ⥤ Type 1} (c : K ⟶ (Functor.const C).obj L)

def shiftedSetCocone : shiftedSetFamily K k ⟶ (Functor.const C).obj (shiftedSetChains k L) where
  app x := shiftedSetChainMap (c.app x) k
  naturality x y f := by
    change shiftedSetChainMap (K.map f) k ≫ shiftedSetChainMap (c.app y) k =
      shiftedSetChainMap (c.app x) k ≫ 𝟙 _
    rw [← shiftedSetChainMap_comp, Category.comp_id, c.naturality]
    exact congrArg (fun t => shiftedSetChainMap t k) (Category.comp_id _)

theorem shiftedSetChainMap_single {M N : SemiSimplexCategoryᵒᵖ ⥤ Type 1} (φ : M ⟶ N) (n : ℕ)
    (j : ℤ) (h : (stableLevelEmbedding k).f n = j) (a : M.obj (op ⦋n⦌ₛ)) :
    (shiftedSetChainMap φ k).f j
        (((semiSimplicialModuleChains (M ⋙ stableRationalFree.{1})).extendXIso
          (stableLevelEmbedding k) h).inv (Finsupp.single a (1:ℚ))) =
      ((semiSimplicialModuleChains (N ⋙ stableRationalFree.{1})).extendXIso
        (stableLevelEmbedding k) h).inv (Finsupp.single (φ.app (op ⦋n⦌ₛ) a) (1:ℚ)) := by
  have e := ConcreteCategory.congr_hom (show
      ((semiSimplicialModuleChains (M ⋙ stableRationalFree.{1})).extendXIso
          (stableLevelEmbedding k) h).inv ≫
        (extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight φ stableRationalFree.{1}))
          (stableLevelEmbedding k)).f j =
      (semiSimplicialModuleChainMap (Functor.whiskerRight φ stableRationalFree.{1})).f n ≫
        ((semiSimplicialModuleChains (N ⋙ stableRationalFree.{1})).extendXIso
          (stableLevelEmbedding k) h).inv by
    rw [extendMap_f _ _ h]
    exact Iso.inv_hom_id_assoc _ _) (Finsupp.single a (1:ℚ))
  refine e.trans ((ConcreteCategory.comp_apply _ _ _).trans (congrArg (ConcreteCategory.hom
    ((semiSimplicialModuleChains (N ⋙ stableRationalFree.{1})).extendXIso
      (stableLevelEmbedding k) h).inv) ?_))
  exact Finsupp.mapDomain_single

theorem shiftedSetBarAugmentation_quasiIso (T : C) (s : ∀ S, L.obj S → (K.obj T).obj S)
    (hs : ∀ S b, (c.app T).app S (s S b) = b)
    (hb : ∀ S x, Function.Bijective
      (fun p : L.obj S × (T ⟶ x) => (K.map p.2).app S (s S p.1))) :
    QuasiIso (rationalSpectrumBarAugmentation (shiftedSetFamily K k) (shiftedSetCocone K k c)) := by
  refine rationalSpectrumBarAugmentation_quasiIso_of_columns.{0, 1} (shiftedSetFamily K k)
    (shiftedSetCocone K k c) (fun j => ?_) (-k) (fun x j hj => ?_)
  swap
  · exact ModuleCat.subsingleton_of_isZero (isZero_extend_X _ (stableLevelEmbedding k) j
      (fun n hn => by
        change (n:ℤ) - k = j at hn
        omega))
  by_cases hj : ∃ n : ℕ, (stableLevelEmbedding k).f n = j
  swap
  · have hz (M : SemiSimplexCategoryᵒᵖ ⥤ Type 1) :
        Subsingleton ((shiftedSetChains k M).X j) :=
      ModuleCat.subsingleton_of_isZero (isZero_extend_X _ (stableLevelEmbedding k) j
        (fun n hn => hj ⟨n, hn⟩))
    have (x : C) : Subsingleton
        ((spectrumBarEvaluatedDiagram.{0, 1} (shiftedSetFamily K k) j).obj x) := hz (K.obj x)
    have : Subsingleton ((shiftedSetChains k L).X j) := hz L
    exact (show FreeModuleBarBasis
        (spectrumBarEvaluatedDiagram.{0, 1} (shiftedSetFamily K k) j)
        (spectrumBarEvaluatedCocone (shiftedSetFamily K k) (shiftedSetCocone K k c) j)
        T PEmpty.{2} from
      { generator := fun b => b.elim
        bijective := fun x => ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
        target := ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, this.elim _ _⟩⟩
      }).augmentation_quasiIso
  obtain ⟨n, hn⟩ := hj
  let e (M : SemiSimplexCategoryᵒᵖ ⥤ Type 1) :=
    ((semiSimplicialModuleChains (M ⋙ stableRationalFree.{1})).extendXIso
      (stableLevelEmbedding k) hn).symm.toLinearEquiv
  let gen : L.obj (op ⦋n⦌ₛ) → (shiftedSetChains k (K.obj T)).X j :=
    fun b => e (K.obj T) (Finsupp.single (s _ b) (1:ℚ))
  have hgen (x : C) (p : L.obj (op ⦋n⦌ₛ) × (T ⟶ x)) :
      (shiftedSetChainMap (K.map p.2) k).f j (gen p.1) =
        e (K.obj x) (Finsupp.single ((K.map p.2).app (op ⦋n⦌ₛ) (s _ p.1)) (1:ℚ)) :=
    shiftedSetChainMap_single k (K.map p.2) n j hn (s _ p.1)
  have htar (b : L.obj (op ⦋n⦌ₛ)) :
      (shiftedSetChainMap (c.app T) k).f j (gen b) = e L (Finsupp.single b (1:ℚ)) :=
    (shiftedSetChainMap_single k (c.app T) n j hn (s _ b)).trans
      (congrArg (fun a => e L (Finsupp.single a (1:ℚ))) (hs _ b))
  refine (show FreeModuleBarBasis
      (spectrumBarEvaluatedDiagram.{0, 1} (shiftedSetFamily K k) j)
      (spectrumBarEvaluatedCocone (shiftedSetFamily K k) (shiftedSetCocone K k c) j)
      T (L.obj (op ⦋n⦌ₛ)) from
    { generator := gen
      bijective := fun x => ?_
      target := ?_ }).augmentation_quasiIso
  · have h : Finsupp.linearCombination ℚ (fun p : L.obj (op ⦋n⦌ₛ) × (T ⟶ x) =>
          (shiftedSetChainMap (K.map p.2) k).f j (gen p.1)) =
        ((Finsupp.domLCongr (Equiv.ofBijective _ (hb (op ⦋n⦌ₛ) x))).trans
          (e (K.obj x))).toLinearMap := by
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
      change Finsupp.linearCombination ℚ _ (Finsupp.single p (1:ℚ)) =
        e (K.obj x) (Finsupp.domLCongr (Equiv.ofBijective _ (hb (op ⦋n⦌ₛ) x))
          (Finsupp.single p (1:ℚ)))
      rw [Finsupp.linearCombination_single, one_smul, Finsupp.domLCongr_single]
      exact hgen x p
    change Function.Bijective (Finsupp.linearCombination ℚ
      (fun p : L.obj (op ⦋n⦌ₛ) × (T ⟶ x) =>
        (shiftedSetChainMap (K.map p.2) k).f j (gen p.1)))
    rw [h]
    exact LinearEquiv.bijective _
  · have h : Finsupp.linearCombination ℚ (fun b : L.obj (op ⦋n⦌ₛ) =>
          (shiftedSetChainMap (c.app T) k).f j (gen b)) = (e L).toLinearMap := by
      refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
      change Finsupp.linearCombination ℚ _ (Finsupp.single b (1:ℚ)) = e L (Finsupp.single b (1:ℚ))
      rw [Finsupp.linearCombination_single, one_smul]
      exact htar b
    change Function.Bijective (Finsupp.linearCombination ℚ
      (fun b : L.obj (op ⦋n⦌ₛ) => (shiftedSetChainMap (c.app T) k).f j (gen b)))
    rw [h]
    exact LinearEquiv.bijective _

end Family

section Borel

variable (G : Type) [Group G] (Z : Type) [TopologicalSpace Z]

instance simplex_simplyConnectedSpace (n : ℕ) : SimplyConnectedSpace (Simplex n) :=
  have : ContractibleSpace (Simplex n) :=
    (FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨_, (FunctionSimplex.stdSimplex.vertex (0 : Fin (n+1))).2⟩
  SimplyConnectedSpace.ofContractible _

instance simplex_locallyPathConnectedSpace (n : ℕ) : LocallyPathConnectedSpace (Simplex n) :=
  (FunctionSimplex.convex_stdSimplex ℝ (Fin (n+1))).locallyPathConnectedSpace

def borelDeltaFamily :
    (Orbit.TrivialOrbits G).FullSubcategory ⥤ (SemiSimplexCategoryᵒᵖ ⥤ Type 1) where
  obj x := singularDeltaSet (Z × borelOrbitSpace G (G ⧸ x.obj.subgroup))
  map m := singularDeltaMap ((ContinuousMap.id Z).prodMap (borelOrbitMap G _ m.hom))
  map_id x := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (𝟙 x : x ⟶ x).hom = ContinuousMap.id _ :=
      borelOrbitMap_id G _
    rw [h]
    rfl
  map_comp {x y z} m m' := by
    have h : borelOrbitMap G (G ⧸ x.obj.subgroup) (m ≫ m').hom =
        (borelOrbitMap G _ m'.hom).comp (borelOrbitMap G _ m.hom) :=
      borelOrbitMap_comp G m.hom m'.hom
    rw [h]
    rfl

def borelDeltaCocone :
    borelDeltaFamily G Z ⟶
      (Functor.const _).obj (singularDeltaSet (Z × classifyingSpace G)) where
  app x := singularDeltaMap
    ((ContinuousMap.id Z).prodMap (borelOrbitToClassifying G (G ⧸ x.obj.subgroup)))
  naturality x y m := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    change singularDeltaMap ((ContinuousMap.id Z).prodMap (borelOrbitMap G _ m.hom)) ≫
      singularDeltaMap ((ContinuousMap.id Z).prodMap (borelOrbitToClassifying G _)) = _
    rw [← singularDeltaMap_comp]
    refine congrArg singularDeltaMap (ContinuousMap.ext fun w => Prod.ext rfl ?_)
    exact DFunLike.congr_fun (borelOrbitToClassifying_map G m.hom) w.2

theorem exists_borelSimplex_lift {S : Type} [MulAction G S] (n : ℕ)
    (τ : C(Simplex n, borelOrbitSpace G S)) (ξ : C(Simplex n, UniversalGroupSpace G))
    (hξ : ∀ t, universalGroupProjection G (ξ t) = borelOrbitProjection G S (τ t)) :
    ∃ s : S, ∀ t, τ t = borelOrbitMk G S s (ξ t) := by
  let v : Simplex n := FunctionSimplex.stdSimplex.vertex 0
  obtain ⟨s, hs⟩ : ∃ s : S, borelOrbitMk G S s (ξ v) = τ v := by
    obtain ⟨s, hs⟩ := exists_borelOrbitLabel G S (τ v)
    obtain ⟨g, hg⟩ := (universalGroupProjection_isQuotientCoveringMap G).apply_eq_iff_mem_orbit.mp
      ((universalGroupProjection_borelBaseLift G (borelOrbitProjection G S (τ v))).trans
        (hξ v).symm)
    change g • ξ v = borelBaseLift G (borelOrbitProjection G S (τ v)) at hg
    refine ⟨g⁻¹ • s, ?_⟩
    rw [← borelOrbitMk_smul G S g, smul_inv_smul, hg, hs]
  refine ⟨s, fun t => ?_⟩
  let q := borelQuotient_isQuotientCoveringMap G S
  obtain ⟨Δ, ⟨hΔ0, hΔ⟩, -⟩ := q.isCoveringMap.existsUnique_continuousMap_lifts τ v
    (show borelCopy S × UniversalGroupSpace G from (s, ξ v)) hs
  have hfst : ∀ u, (Δ u).1 = s := fun u =>
    (PreconnectedSpace.constant (inferInstanceAs (PreconnectedSpace (Simplex n)))
      (continuous_fst.comp Δ.continuous) (x := u) (y := v)).trans (congrArg Prod.fst hΔ0)
  have hsnd : ContinuousMap.mk (fun u => (Δ u).2) (continuous_snd.comp Δ.continuous) = ξ := by
    have huniq := (universalGroupProjection_isCoveringMap G).existsUnique_continuousMap_lifts
      ((borelOrbitProjection G S).comp τ) v (ξ v) (hξ v)
    refine huniq.unique ⟨congrArg Prod.snd hΔ0, funext fun u => ?_⟩ ⟨rfl, funext hξ⟩
    exact congrArg (borelOrbitProjection G S) (congrFun hΔ u)
  refine (congrFun hΔ t).symm.trans ?_
  change Quotient.mk _ (Δ t) = Quotient.mk _ (s, ξ t)
  exact congrArg _ (Prod.ext (hfst t) (DFunLike.congr_fun hsnd t))

theorem exists_borelBase_lift (n : ℕ) (ξ : C(Simplex n, classifyingSpace G)) :
    ∃ l : C(Simplex n, UniversalGroupSpace G),
      ∀ t, universalGroupProjection G (l t) = (realizationModelIso (groupNerve G)).hom.hom (ξ t) := by
  let v : Simplex n := FunctionSimplex.stdSimplex.vertex 0
  obtain ⟨l, ⟨-, hl⟩, -⟩ :=
    (universalGroupProjection_isCoveringMap G).existsUnique_continuousMap_lifts
      ((realizationModelIso (groupNerve G)).hom.hom.comp ξ) v
      (borelBaseLift G _) (universalGroupProjection_borelBaseLift G _)
  exact ⟨l, congrFun hl⟩

theorem borelBarAugmentation_quasiIso (k : ℤ) :
    QuasiIso (rationalSpectrumBarAugmentation (shiftedSetFamily (borelDeltaFamily G Z) k)
      (shiftedSetCocone (borelDeltaFamily G Z) k (borelDeltaCocone G Z))) := by
  let T : (Orbit.TrivialOrbits G).FullSubcategory := trivialOrbitObject G
  let s₀ : G ⧸ T.obj.subgroup := ((1:G) : G ⧸ T.obj.subgroup)
  let l (n : ℕ) (ξ : C(Simplex n, classifyingSpace G)) := (exists_borelBase_lift G n ξ).choose
  have hl (n : ℕ) (ξ : C(Simplex n, classifyingSpace G)) :=
    (exists_borelBase_lift G n ξ).choose_spec
  let lift (n : ℕ) (ξ : C(Simplex n, Z × classifyingSpace G)) :
      C(Simplex n, Z × borelOrbitSpace G (G ⧸ T.obj.subgroup)) :=
    (ContinuousMap.fst.comp ξ).prodMk
      ⟨fun t => borelOrbitMk G (G ⧸ T.obj.subgroup) s₀ (l n (ContinuousMap.snd.comp ξ) t),
        continuous_quotient_mk'.comp
          (continuous_const.prodMk (l n (ContinuousMap.snd.comp ξ)).continuous)⟩
  have hlift (n : ℕ) (ξ : C(Simplex n, Z × classifyingSpace G)) :
      ((ContinuousMap.id Z).prodMap (borelOrbitToClassifying G (G ⧸ T.obj.subgroup))).comp
        (lift n ξ) = ξ := by
    refine ContinuousMap.ext fun t => Prod.ext rfl ?_
    change (realizationModelIso (groupNerve G)).inv.hom
      (universalGroupProjection G (l n (ContinuousMap.snd.comp ξ) t)) = (ξ t).2
    rw [hl]
    exact ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).hom_inv_id (ξ t).2
  refine shiftedSetBarAugmentation_quasiIso (borelDeltaFamily G Z) k (borelDeltaCocone G Z) T
    (fun S b => ⟨lift S.unop.len b.down⟩)
    (fun S b => ULift.down_injective (hlift S.unop.len b.down)) (fun S x => ⟨?_, ?_⟩)
  · rintro ⟨b, f⟩ ⟨b', f'⟩ h
    have hc (b : (singularDeltaSet (Z × classifyingSpace G)).obj S) (f : T ⟶ x) :
        ((borelDeltaCocone G Z).app x).app S (((borelDeltaFamily G Z).map f).app S
          ⟨lift S.unop.len b.down⟩) = b := by
      refine Eq.trans ?_ (ULift.down_injective (hlift S.unop.len b.down) :
        ((borelDeltaCocone G Z).app T).app S ⟨lift S.unop.len b.down⟩ = b)
      have hn := congrArg (fun a => a.app S ⟨lift S.unop.len b.down⟩)
        ((borelDeltaCocone G Z).naturality f)
      exact hn
    have hbb : b = b' := (hc b f).symm.trans ((congrArg _ h).trans (hc b' f'))
    subst hbb
    let v : Simplex S.unop.len := FunctionSimplex.stdSimplex.vertex 0
    have h₁ := congrArg (fun a : (singularDeltaSet
      (Z × borelOrbitSpace G (G ⧸ x.obj.subgroup))).obj S => (a.down v).2) h
    let mh (m : T ⟶ x) : (G ⧸ T.obj.subgroup) →[G] (G ⧸ x.obj.subgroup) := m.hom
    change borelOrbitMk G _ (mh f s₀) _ = borelOrbitMk G _ (mh f' s₀) _ at h₁
    have h₂ : mh f s₀ = mh f' s₀ := borelOrbitMk_left_injective G _ h₁
    have h₃ : f = f' := by
      refine ObjectProperty.hom_ext _ (MulActionHom.ext fun y => ?_)
      induction y using QuotientGroup.induction_on with
      | _ g =>
        have e : (g : G ⧸ T.obj.subgroup) = g • s₀ := by
          change (g : G ⧸ T.obj.subgroup) = ((g * 1 : G) : G ⧸ T.obj.subgroup)
          rw [mul_one]
        change mh f g = mh f' g
        refine (congrArg (mh f) e).trans (Eq.trans ?_ (congrArg (mh f') e).symm)
        exact (map_smul (mh f) g s₀).trans
          ((congrArg (g • ·) h₂).trans (map_smul (mh f') g s₀).symm)
    rw [h₃]
  · intro a
    let b : C(Simplex S.unop.len, Z × classifyingSpace G) :=
      ((ContinuousMap.id Z).prodMap (borelOrbitToClassifying G _)).comp a.down
    obtain ⟨s, hs⟩ := exists_borelSimplex_lift G S.unop.len (ContinuousMap.snd.comp a.down)
      (l _ (ContinuousMap.snd.comp b)) (fun t => by
        rw [hl]
        exact ConcreteCategory.congr_hom (realizationModelIso (groupNerve G)).inv_hom_id
          (borelOrbitProjection G _ (a.down t).2))
    have hstab (g : G) (hg : g ∈ T.obj.subgroup) : g = 1 := by
      have e : T.obj.subgroup = ⊥ := T.property
      rw [e] at hg
      exact hg
    let φ : (G ⧸ T.obj.subgroup) →[G] (G ⧸ x.obj.subgroup) :=
      { toFun := Quotient.lift (fun g : G => g • s) (fun g g' h => by
          have h₁ := hstab _ (QuotientGroup.leftRel_apply.mp h)
          rw [inv_mul_eq_one.mp h₁])
        map_smul' := fun g y => by
          induction y using QuotientGroup.induction_on with
          | _ g' => exact mul_smul g g' s }
    refine ⟨(⟨b⟩, ObjectProperty.homMk φ), ULift.down_injective ?_⟩
    refine ContinuousMap.ext fun t => ?_
    refine Prod.ext rfl ?_
    change borelOrbitMk G _ (φ s₀) (l _ (ContinuousMap.snd.comp b) t) = (a.down t).2
    have h₁ : φ s₀ = s := one_smul G s
    rw [h₁]
    exact (hs t).symm

end Borel

end Novikov
