module

public import Novikov.TopologicalPontryagin
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.Basic

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Set Topology

namespace Novikov

def realSimplexWeightHomeomorph (n : SimplexCategory) :
    SimplexWeight n ≃ₜ Set.range (fun t : SimplexWeight n => (t.weights : Fin (n.len+1)→ℝ)) :=
  (Homeomorph.Set.univ _).symm.trans
    (((StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len+1))).homeomorphImage Set.univ).trans
      (Homeomorph.setCongr Set.image_univ))

theorem realSimplexWeightRange_convex (n : SimplexCategory) :
    Convex ℝ (Set.range (fun t : SimplexWeight n => (t.weights : Fin (n.len+1)→ℝ))) := by
  rw [StdSimplex.range_toFun_comp_weights]
  intro x hx y hy a b ha hb hab
  simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq] at hx hy ⊢
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · change (∑ i : Fin (n.len+1), (a*x i+b*y i))=1
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hx.2,hy.2,mul_one,mul_one,hab]

theorem simplexWeight_contractible (n : SimplexCategory) : ContractibleSpace (SimplexWeight n) := by
  let : ContractibleSpace (Set.range (fun t : SimplexWeight n => (t.weights : Fin (n.len+1)→ℝ))) :=
    (realSimplexWeightRange_convex n).contractibleSpace ⟨_,mem_range_self (StdSimplex.single 0)⟩
  exact (realSimplexWeightHomeomorph n).contractibleSpace

theorem simplexWeight_simplyConnected (n : SimplexCategory) : SimplyConnectedSpace (SimplexWeight n) := by
  let := simplexWeight_contractible n
  exact (ContractibleSpace.hequiv_unit (SimplexWeight n)).some.simplyConnectedSpace

theorem simplexWeight_locallyPathConnected (n : SimplexCategory) : LocallyPathConnectedSpace (SimplexWeight n) := by
  let := (realSimplexWeightRange_convex n).locallyPathConnectedSpace
  exact (realSimplexWeightHomeomorph n).symm.locallyPathConnectedSpace

abbrev RealCircle := AddCircle (1:ℝ)

def realCircleQuotient : C(ℝ,RealCircle) := ⟨fun x => x,AddCircle.continuous_mk' 1⟩

theorem realCircleQuotient_surjective : Function.Surjective realCircleQuotient :=
  fun x => QuotientAddGroup.mk_surjective x

theorem realCircleLift_exists (n : SimplexCategory) (f : C(SimplexWeight n,RealCircle)) :
    ∃ F : C(SimplexWeight n,ℝ), realCircleQuotient.comp F=f := by
  let := simplexWeight_simplyConnected n
  let := simplexWeight_locallyPathConnected n
  obtain ⟨z,hz⟩ := realCircleQuotient_surjective (f (StdSimplex.single 0))
  obtain ⟨F,hF,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts f (StdSimplex.single 0) z hz
  exact ⟨F,ContinuousMap.ext fun x => congrFun hF.2 x⟩

def realCircleLift (n : SimplexCategory) (f : C(SimplexWeight n,RealCircle)) : C(SimplexWeight n,ℝ) :=
  (realCircleLift_exists n f).choose

theorem realCircleLift_spec (n : SimplexCategory) (f : C(SimplexWeight n,RealCircle)) :
    realCircleQuotient.comp (realCircleLift n f)=f := (realCircleLift_exists n f).choose_spec

theorem realCircleQuotient_eq_iff (x y : ℝ) :
    realCircleQuotient x=realCircleQuotient y ↔ ∃ k : ℤ, x-y=k := by
  change (x : RealCircle)=(y : RealCircle) ↔ _
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp_rw [zsmul_eq_mul,mul_one]
  exact exists_congr fun _ => eq_comm

theorem realCircleLift_difference_constant (n : SimplexCategory) (a b : C(SimplexWeight n,ℝ))
    (h : realCircleQuotient.comp a=realCircleQuotient.comp b) :
    ∃ k : ℤ, ∀ x, a x-b x=k := by
  let := simplexWeight_simplyConnected n
  let := simplexWeight_locallyPathConnected n
  let p : SimplexWeight n := StdSimplex.single 0
  obtain ⟨k,hk⟩ := (realCircleQuotient_eq_iff (a p) (b p)).mp (ContinuousMap.congr_fun h p)
  let b' : C(SimplexWeight n,ℝ) := b+ContinuousMap.const (SimplexWeight n) (k:ℝ)
  have hb' : realCircleQuotient.comp b'=realCircleQuotient.comp a := by
    apply ContinuousMap.ext
    intro x
    change realCircleQuotient (b x+(k:ℝ))=realCircleQuotient (a x)
    exact ((realCircleQuotient_eq_iff _ _).mpr ⟨k,by ring⟩).trans (ContinuousMap.congr_fun h x).symm
  have hp : b' p=a p := by
    change b p+(k:ℝ)=a p
    linarith
  have hcov := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    (realCircleQuotient.comp a) p (a p) rfl
  have hab : a=b' := hcov.unique ⟨rfl,rfl⟩ ⟨hp,congrArg (fun q : C(SimplexWeight n,RealCircle) => (q : SimplexWeight n → RealCircle)) hb'⟩
  exact ⟨k,fun x => by have he := ContinuousMap.congr_fun hab x; change a x=b x+(k:ℝ) at he; linarith⟩

section AdditiveClassifyingSpace

variable (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

structure AdditiveBarSimplex (n : SimplexCategory) where
  vertices : Fin (n.len+1) → C(SimplexWeight n,A)
  zero_vertex : vertices 0=0

namespace AdditiveBarSimplex

variable {A} {n m k : SimplexCategory}

def restrict (f : m ⟶ n) (p : AdditiveBarSimplex A n) : AdditiveBarSimplex A m where
  vertices i := (p.vertices (f i)).comp (simplexWeightsMap f) -
    (p.vertices (f 0)).comp (simplexWeightsMap f)
  zero_vertex := sub_self _

omit [IsTopologicalAddGroup A] in
theorem extensionality (p q : AdditiveBarSimplex A n) (h : p.vertices=q.vertices) : p=q := by
  cases p
  cases q
  cases h
  rfl

theorem restrict_id (p : AdditiveBarSimplex A n) : restrict (𝟙 n) p=p := by
  apply extensionality
  funext i
  change (p.vertices i).comp (simplexWeightsMap (𝟙 n))-(p.vertices 0).comp (simplexWeightsMap (𝟙 n))=p.vertices i
  rw [simplexWeightsMap_id,ContinuousMap.comp_id,ContinuousMap.comp_id,p.zero_vertex,sub_zero]

theorem restrict_comp (f : k ⟶ m) (g : m ⟶ n) (p : AdditiveBarSimplex A n) :
    restrict (f≫g) p=restrict f (restrict g p) := by
  apply extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  change p.vertices (g (f i)) (simplexWeightsMap (f≫g) x)-
      p.vertices (g (f 0)) (simplexWeightsMap (f≫g) x)=
    (p.vertices (g (f i)) (simplexWeightsMap g (simplexWeightsMap f x))-
      p.vertices (g 0) (simplexWeightsMap g (simplexWeightsMap f x)))-
    (p.vertices (g (f 0)) (simplexWeightsMap g (simplexWeightsMap f x))-
      p.vertices (g 0) (simplexWeightsMap g (simplexWeightsMap f x)))
  rw [simplexWeightsMap_comp]
  abel

end AdditiveBarSimplex

def additiveBarSimplicialSet : SSet.{0} where
  obj n := AdditiveBarSimplex A n.unop
  map f := TypeCat.ofHom (AdditiveBarSimplex.restrict f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ AdditiveBarSimplex.restrict_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (AdditiveBarSimplex.restrict_comp g.unop f.unop)

end AdditiveClassifyingSpace

namespace AdditiveBarSimplex

def circleQuotient {n : SimplexCategory} (p : AdditiveBarSimplex ℝ n) : AdditiveBarSimplex RealCircle n where
  vertices i := realCircleQuotient.comp (p.vertices i)
  zero_vertex := by
    rw [p.zero_vertex]
    rfl

def circleLift {n : SimplexCategory} (p : AdditiveBarSimplex RealCircle n) : AdditiveBarSimplex ℝ n where
  vertices i := realCircleLift n (p.vertices i)-realCircleLift n (p.vertices 0)
  zero_vertex := sub_self _

theorem circleQuotient_circleLift {n : SimplexCategory} (p : AdditiveBarSimplex RealCircle n) :
    (circleLift p).circleQuotient=p := by
  apply extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  change ((realCircleLift n (p.vertices i) x-realCircleLift n (p.vertices 0) x : ℝ):RealCircle)=p.vertices i x
  rw [AddCircle.coe_sub]
  have hi : ((realCircleLift n (p.vertices i) x:ℝ):RealCircle)=p.vertices i x :=
    ContinuousMap.congr_fun (realCircleLift_spec n (p.vertices i)) x
  have hz : ((realCircleLift n (p.vertices 0) x:ℝ):RealCircle)=p.vertices 0 x :=
    ContinuousMap.congr_fun (realCircleLift_spec n (p.vertices 0)) x
  rw [hi,hz,p.zero_vertex]
  exact sub_zero _

theorem circleQuotient_restrict {n m : SimplexCategory} (f : m ⟶ n) (p : AdditiveBarSimplex ℝ n) :
    (restrict f p).circleQuotient=restrict f p.circleQuotient := by
  apply extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  exact (AddCircle.coe_sub (p:=1) _ _)

theorem circleQuotient_difference {n : SimplexCategory} (p q : AdditiveBarSimplex ℝ n)
    (h : p.circleQuotient=q.circleQuotient) :
    ∃ k : Fin (n.len+1) → ℤ, ∀ i x, p.vertices i x-q.vertices i x=k i := by
  have he (i : Fin (n.len+1)) : realCircleQuotient.comp (p.vertices i)=
      realCircleQuotient.comp (q.vertices i) :=
    congrArg (fun z : AdditiveBarSimplex RealCircle n => z.vertices i) h
  choose k hk using fun i => realCircleLift_difference_constant n (p.vertices i) (q.vertices i) (he i)
  exact ⟨k,hk⟩

end AdditiveBarSimplex

def additiveBarCircleQuotient : additiveBarSimplicialSet ℝ ⟶ additiveBarSimplicialSet RealCircle where
  app _ := TypeCat.ofHom AdditiveBarSimplex.circleQuotient
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (AdditiveBarSimplex.circleQuotient_restrict f.unop)

theorem additiveBarCircleQuotient_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (additiveBarCircleQuotient.app n) := fun p =>
  ⟨AdditiveBarSimplex.circleLift p,AdditiveBarSimplex.circleQuotient_circleLift p⟩

section BarComparison

variable (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

def additiveSingularMonoid : SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj n := MonCat.of (Multiplicative C(SimplexWeight n.unop,A))
  map f := MonCat.ofHom
    { toFun := fun a => Multiplicative.ofAdd (a.toAdd.comp (simplexWeightsMap f.unop))
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_id n := by
    apply MonCat.ext
    intro a
    change Multiplicative.ofAdd (a.toAdd.comp (simplexWeightsMap (𝟙 n.unop)))=a
    rw [simplexWeightsMap_id]
    rfl
  map_comp f g := by
    apply MonCat.ext
    intro a
    change Multiplicative.ofAdd (a.toAdd.comp (simplexWeightsMap (g.unop≫f.unop)))=
      Multiplicative.ofAdd ((a.toAdd.comp (simplexWeightsMap f.unop)).comp (simplexWeightsMap g.unop))
    rw [simplexWeightsMap_comp]
    rfl

namespace AdditiveBarSimplex

variable {A} {n : SimplexCategory}

def arrows (p : AdditiveBarSimplex A n) :
    ComposableArrows (SingleObj (Multiplicative C(SimplexWeight n,A))) n.len where
  obj _ := ()
  map {i j} _ := Multiplicative.ofAdd (p.vertices j-p.vertices i)
  map_id i := by
    change Multiplicative.ofAdd (p.vertices i-p.vertices i)=Multiplicative.ofAdd 0
    rw [sub_self]
  map_comp {i j k} _ _ := by
    change Multiplicative.ofAdd (p.vertices k-p.vertices i)=
      Multiplicative.ofAdd ((p.vertices k-p.vertices j)+(p.vertices j-p.vertices i))
    congr 1
    abel

def ofArrows (q : ComposableArrows (SingleObj (Multiplicative C(SimplexWeight n,A))) n.len) :
    AdditiveBarSimplex A n where
  vertices i := (q.map (homOfLE (Fin.zero_le i))).toAdd
  zero_vertex := by
    rw [show homOfLE (Fin.zero_le (0:Fin (n.len+1)))=𝟙 _ from Subsingleton.elim _ _,q.map_id]
    rfl

theorem ofArrows_arrows (p : AdditiveBarSimplex A n) : ofArrows p.arrows=p := by
  apply extensionality
  funext i
  change p.vertices i-p.vertices 0=p.vertices i
  rw [p.zero_vertex,sub_zero]

theorem arrows_ofArrows (q : ComposableArrows (SingleObj (Multiplicative C(SimplexWeight n,A))) n.len) :
    (ofArrows q).arrows=q := by
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  have h := q.map_comp (homOfLE (Fin.zero_le (⟨i,by omega⟩ : Fin (n.len+1))))
    (homOfLE (show (⟨i,by omega⟩ : Fin (n.len+1))≤⟨i+1,by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change Multiplicative.ofAdd ((q.map (homOfLE (Fin.zero_le (⟨i+1,by omega⟩ : Fin (n.len+1))))).toAdd-
    (q.map (homOfLE (Fin.zero_le (⟨i,by omega⟩ : Fin (n.len+1))))).toAdd)=_
  change (q.map (homOfLE (Fin.zero_le (⟨i+1,by omega⟩ : Fin (n.len+1))))).toAdd-
    (q.map (homOfLE (Fin.zero_le (⟨i,by omega⟩ : Fin (n.len+1))))).toAdd=_
  have hAdd := congrArg (fun z : Multiplicative C(SimplexWeight n,A) => z.toAdd) h
  change (q.map (homOfLE (Fin.zero_le (⟨i+1,by omega⟩ : Fin (n.len+1))))).toAdd =
    (q.map (homOfLE (show (⟨i,by omega⟩ : Fin (n.len+1))≤⟨i+1,by omega⟩ from Fin.mk_le_mk.mpr (by omega)))).toAdd +
      (q.map (homOfLE (Fin.zero_le (⟨i,by omega⟩ : Fin (n.len+1))))).toAdd at hAdd
  rw [hAdd]
  apply add_sub_cancel_right

end AdditiveBarSimplex

def additiveBarComparison : additiveBarSimplicialSet A ⟶
    simplicialMonoidClassifyingSpace (additiveSingularMonoid A) where
  app _ := TypeCat.ofHom AdditiveBarSimplex.arrows
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro p
    change AdditiveBarSimplex A n.unop at p
    let F := (AdditiveBarSimplex.restrict f.unop p).arrows
    let k : SingleObj (Multiplicative C(SimplexWeight n.unop,A)) ⥤
        SingleObj (Multiplicative C(SimplexWeight m.unop,A)) :=
      SingleObj.mapHom _ _ ((additiveSingularMonoid A).map f).hom
    let G := ((k.mapComposableArrows n.unop.len).obj p.arrows).whiskerLeft
      (SimplexCategory.toCat.map f.unop).toFunctor
    change F=G
    refine ComposableArrows.ext (F:=F) (G:=G) (fun _ => rfl) ?_
    intro i hi
    change i<m.unop.len at hi
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    apply ContinuousMap.ext
    intro z
    change (p.vertices (f.unop ⟨i+1,by omega⟩) (simplexWeightsMap f.unop z)-
        p.vertices (f.unop 0) (simplexWeightsMap f.unop z))-
      (p.vertices (f.unop ⟨i,by omega⟩) (simplexWeightsMap f.unop z)-
        p.vertices (f.unop 0) (simplexWeightsMap f.unop z)) =
      p.vertices (f.unop ⟨i+1,by omega⟩) (simplexWeightsMap f.unop z)-
        p.vertices (f.unop ⟨i,by omega⟩) (simplexWeightsMap f.unop z)
    abel

instance additiveBarComparison_isIso : IsIso (additiveBarComparison A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (AdditiveBarSimplex.arrows (A:=A) (n:=n.unop))
  exact ⟨Function.LeftInverse.injective AdditiveBarSimplex.ofArrows_arrows,
    Function.RightInverse.surjective AdditiveBarSimplex.arrows_ofArrows⟩

end BarComparison

section ChernCocycle

open scoped Simplicial BigOperators

def simplicialRealCoboundary {S : SSet.{0}} {n : ℕ} (c : S _⦋n⦌ → ℝ) :
    S _⦋n+1⦌ → ℝ := fun x => ∑ i : Fin (n+2),(-1:ℝ)^i.val*c (S.δ i x)

def realBarEdgeValue (p : (additiveBarSimplicialSet ℝ) _⦋1⦌) : ℝ :=
  p.vertices 1 (StdSimplex.single 0)

theorem realBarEdgeValue_difference (p q : (additiveBarSimplicialSet ℝ) _⦋1⦌)
    (h : p.circleQuotient=q.circleQuotient) : ∃ k : ℤ, realBarEdgeValue p-realBarEdgeValue q=k := by
  obtain ⟨k,hk⟩ := AdditiveBarSimplex.circleQuotient_difference p q h
  exact ⟨k 1,hk 1 (StdSimplex.single 0)⟩

theorem realBarEdgeDifference_face (p q : (additiveBarSimplicialSet ℝ) _⦋2⦌)
    (k : Fin 3 → ℤ) (hk : ∀ i x, p.vertices i x-q.vertices i x=k i) (i : Fin 3) :
    realBarEdgeValue ((additiveBarSimplicialSet ℝ).δ i p)-
      realBarEdgeValue ((additiveBarSimplicialSet ℝ).δ i q) =
      (k ((SimplexCategory.δ i) (1:Fin 2)):ℝ)-(k ((SimplexCategory.δ i) (0:Fin 2)):ℝ) := by
  let z := simplexWeightsMap (SimplexCategory.δ i) (StdSimplex.single 0)
  change (p.vertices ((SimplexCategory.δ i) 1) z-p.vertices ((SimplexCategory.δ i) 0) z)-
    (q.vertices ((SimplexCategory.δ i) 1) z-q.vertices ((SimplexCategory.δ i) 0) z)=_
  rw [← hk ((SimplexCategory.δ i) 1) z,← hk ((SimplexCategory.δ i) 0) z]
  abel

theorem realBarEdgeCoboundary_lift_independent (p q : (additiveBarSimplicialSet ℝ) _⦋2⦌)
    (h : p.circleQuotient=q.circleQuotient) :
    simplicialRealCoboundary realBarEdgeValue p=simplicialRealCoboundary realBarEdgeValue q := by
  obtain ⟨k,hk⟩ := AdditiveBarSimplex.circleQuotient_difference p q h
  apply sub_eq_zero.mp
  unfold simplicialRealCoboundary
  rw [← Finset.sum_sub_distrib]
  simp only [←mul_sub,realBarEdgeDifference_face p q k hk]
  rw [Fin.sum_univ_three]
  change (-1:ℝ)^0 * ((k 2:ℝ)-(k 1:ℝ))+
    (-1:ℝ)^1 * ((k 2:ℝ)-(k 0:ℝ))+
    (-1:ℝ)^2 * ((k 1:ℝ)-(k 0:ℝ))=0
  ring

def circleBarEdgeChoice (s : (additiveBarSimplicialSet RealCircle) _⦋1⦌) : ℝ :=
  realBarEdgeValue (AdditiveBarSimplex.circleLift s)

theorem circleChernFace_liftEq (p : (additiveBarSimplicialSet RealCircle) _⦋2⦌) (i : Fin 3) :
    ((additiveBarSimplicialSet ℝ).δ i (AdditiveBarSimplex.circleLift p)).circleQuotient =
      (AdditiveBarSimplex.circleLift ((additiveBarSimplicialSet RealCircle).δ i p)).circleQuotient := by
  exact (AdditiveBarSimplex.circleQuotient_restrict (SimplexCategory.δ i) (AdditiveBarSimplex.circleLift p)).trans
    ((congrArg (AdditiveBarSimplex.restrict (SimplexCategory.δ i))
      (AdditiveBarSimplex.circleQuotient_circleLift p)).trans
      (AdditiveBarSimplex.circleQuotient_circleLift ((additiveBarSimplicialSet RealCircle).δ i p)).symm)

def circleChernFaceInteger (p : (additiveBarSimplicialSet RealCircle) _⦋2⦌) (i : Fin 3) : ℤ :=
  (realBarEdgeValue_difference ((additiveBarSimplicialSet ℝ).δ i (AdditiveBarSimplex.circleLift p))
    (AdditiveBarSimplex.circleLift ((additiveBarSimplicialSet RealCircle).δ i p)) (circleChernFace_liftEq p i)).choose

theorem circleChernFaceInteger_spec (p : (additiveBarSimplicialSet RealCircle) _⦋2⦌) (i : Fin 3) :
    (circleChernFaceInteger p i : ℝ) =
      realBarEdgeValue ((additiveBarSimplicialSet ℝ).δ i (AdditiveBarSimplex.circleLift p))-
        circleBarEdgeChoice ((additiveBarSimplicialSet RealCircle).δ i p) :=
  (Exists.choose_spec (realBarEdgeValue_difference _ _ (circleChernFace_liftEq p i))).symm

def firstChernCochain : simplicialCochains (additiveBarSimplicialSet RealCircle) 2 :=
  fun p => ∑ i : Fin 3,(-1:ℚ)^i.val*(circleChernFaceInteger p i:ℚ)

theorem firstChernCochain_realFormula (p : (additiveBarSimplicialSet RealCircle) _⦋2⦌) :
    (firstChernCochain p:ℝ)=
      simplicialRealCoboundary realBarEdgeValue (AdditiveBarSimplex.circleLift p)-
      simplicialRealCoboundary circleBarEdgeChoice p := by
  unfold firstChernCochain simplicialRealCoboundary
  push_cast
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [circleChernFaceInteger_spec]
  ring

theorem firstChernCochain_anyLift (p : (additiveBarSimplicialSet RealCircle) _⦋2⦌)
    (q : (additiveBarSimplicialSet ℝ) _⦋2⦌) (h : q.circleQuotient=p) :
    (firstChernCochain p:ℝ)=simplicialRealCoboundary realBarEdgeValue q-
      simplicialRealCoboundary circleBarEdgeChoice p := by
  rw [firstChernCochain_realFormula,realBarEdgeCoboundary_lift_independent (AdditiveBarSimplex.circleLift p) q
    ((AdditiveBarSimplex.circleQuotient_circleLift p).trans h.symm)]

theorem simplicialRealCoboundary_degreeOne_sq {S : SSet.{0}} (c : S _⦋1⦌ → ℝ) (x : S _⦋3⦌) :
    simplicialRealCoboundary (simplicialRealCoboundary c) x=0 := by
  change ∑ i : Fin 4,(-1:ℝ)^i.val * (∑ j : Fin 3,(-1:ℝ)^j.val*c (S.δ j (S.δ i x)))=0
  simp only [Fin.sum_univ_four,Fin.sum_univ_three]
  have h01 := SSet.δ_comp_δ_apply (S:=S) (i:=0) (j:=0) (by decide) x
  have h02 := SSet.δ_comp_δ_apply (S:=S) (i:=0) (j:=1) (by decide) x
  have h03 := SSet.δ_comp_δ_apply (S:=S) (i:=0) (j:=2) (by decide) x
  have h12 := SSet.δ_comp_δ_apply (S:=S) (i:=1) (j:=1) (by decide) x
  have h13 := SSet.δ_comp_δ_apply (S:=S) (i:=1) (j:=2) (by decide) x
  have h23 := SSet.δ_comp_δ_apply (S:=S) (i:=2) (j:=2) (by decide) x
  change S.δ 0 (S.δ 1 x)=S.δ 0 (S.δ 0 x) at h01
  change S.δ 0 (S.δ 2 x)=S.δ 1 (S.δ 0 x) at h02
  change S.δ 0 (S.δ 3 x)=S.δ 2 (S.δ 0 x) at h03
  change S.δ 1 (S.δ 2 x)=S.δ 1 (S.δ 1 x) at h12
  change S.δ 1 (S.δ 3 x)=S.δ 2 (S.δ 1 x) at h13
  change S.δ 2 (S.δ 3 x)=S.δ 2 (S.δ 2 x) at h23
  rw [h01,h02,h03,h12,h13,h23]
  norm_num
  ring

theorem firstChernCochain_cocycle : simplicialCoboundary firstChernCochain=0 := by
  funext p
  apply Rat.cast_injective (α:=ℝ)
  simp only [Pi.zero_apply,Rat.cast_zero]
  unfold simplicialCoboundary
  push_cast
  let q := AdditiveBarSimplex.circleLift p
  have h (i : Fin 4) : ((additiveBarSimplicialSet ℝ).δ i q).circleQuotient =
      (additiveBarSimplicialSet RealCircle).δ i p := by
    change (AdditiveBarSimplex.restrict (SimplexCategory.δ i) q).circleQuotient=
      AdditiveBarSimplex.restrict (SimplexCategory.δ i) p
    rw [AdditiveBarSimplex.circleQuotient_restrict]
    exact congrArg (AdditiveBarSimplex.restrict (SimplexCategory.δ i))
      (AdditiveBarSimplex.circleQuotient_circleLift p)
  simp_rw [fun i : Fin 4 => firstChernCochain_anyLift _ _ (h i),mul_sub,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr ((simplicialRealCoboundary_degreeOne_sq realBarEdgeValue q).trans
    (simplicialRealCoboundary_degreeOne_sq circleBarEdgeChoice p).symm)

def windingRealPath : C(SimplexWeight ⦋1⦌,ℝ) :=
  ⟨fun t => t.weights 1,StdSimplex.continuous_weights_apply ℝ 1⟩

def realBarTriangleP : AdditiveBarSimplex ℝ ⦋2⦌ where
  vertices i := if i=0 then 0 else windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 0))
  zero_vertex := by simp

def realBarTriangleQ : AdditiveBarSimplex ℝ ⦋2⦌ where
  vertices i := if i=2 then windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 1)) else 0
  zero_vertex := by norm_num

theorem windingRealPath_single (i : Fin 2) : windingRealPath (StdSimplex.single i)=(i.val:ℝ) := by
  fin_cases i <;> simp [windingRealPath,StdSimplex.weights_single]

theorem windingRealPath_comp_const (i : Fin 2) :
    windingRealPath.comp (simplexWeightsMap (SimplexCategory.const ⦋1⦌ ⦋1⦌ i))=ContinuousMap.const _ (i.val:ℝ) := by
  apply ContinuousMap.ext
  intro x
  change windingRealPath (StdSimplex.map (fun _ : Fin 2 => i) x)=i.val
  rw [StdSimplex.map_const,windingRealPath_single]

theorem windingRealPath_σ0_face0 :
    (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 0))).comp
      (simplexWeightsMap (SimplexCategory.δ 0))=windingRealPath := by
  rw [ContinuousMap.comp_assoc,←simplexWeightsMap_comp]
  have h : SimplexCategory.δ (0:Fin 3) ≫ SimplexCategory.σ (0:Fin 2)=𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_self (i:=0)
  rw [h,simplexWeightsMap_id,ContinuousMap.comp_id]

theorem windingRealPath_σ0_face1 :
    (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 0))).comp
      (simplexWeightsMap (SimplexCategory.δ 1))=windingRealPath := by
  rw [ContinuousMap.comp_assoc,←simplexWeightsMap_comp]
  have h : SimplexCategory.δ (1:Fin 3) ≫ SimplexCategory.σ (0:Fin 2)=𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_succ (i:=0)
  rw [h,simplexWeightsMap_id,ContinuousMap.comp_id]

theorem windingRealPath_σ0_face2 :
    (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 0))).comp
      (simplexWeightsMap (SimplexCategory.δ 2))=0 := by
  rw [ContinuousMap.comp_assoc,←simplexWeightsMap_comp]
  have h : SimplexCategory.δ (2:Fin 3) ≫ SimplexCategory.σ (0:Fin 2)=SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
    ext i
    fin_cases i <;> rfl
  rw [h,windingRealPath_comp_const]
  norm_num

theorem windingRealPath_σ1_face0 :
    (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 1))).comp
      (simplexWeightsMap (SimplexCategory.δ 0))=ContinuousMap.const _ 1 := by
  rw [ContinuousMap.comp_assoc,←simplexWeightsMap_comp]
  have h : SimplexCategory.δ (0:Fin 3) ≫ SimplexCategory.σ (1:Fin 2)=SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h,windingRealPath_comp_const]
  norm_num

theorem windingRealPath_σ1_face1 :
    (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 1))).comp
      (simplexWeightsMap (SimplexCategory.δ 1))=windingRealPath := by
  rw [ContinuousMap.comp_assoc,←simplexWeightsMap_comp]
  have h : SimplexCategory.δ (1:Fin 3) ≫ SimplexCategory.σ (1:Fin 2)=𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_self (i:=1)
  rw [h,simplexWeightsMap_id,ContinuousMap.comp_id]

theorem windingRealPath_σ1_face2 :
    (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 1))).comp
      (simplexWeightsMap (SimplexCategory.δ 2))=windingRealPath := by
  rw [ContinuousMap.comp_assoc,←simplexWeightsMap_comp]
  have h : SimplexCategory.δ (2:Fin 3) ≫ SimplexCategory.σ (1:Fin 2)=𝟙 ⦋1⦌ :=
    SimplexCategory.δ_comp_σ_succ (i:=1)
  rw [h,simplexWeightsMap_id,ContinuousMap.comp_id]

def realBarEdge (a : C(SimplexWeight ⦋1⦌,ℝ)) : AdditiveBarSimplex ℝ ⦋1⦌ where
  vertices i := if i=0 then 0 else a
  zero_vertex := by simp

theorem realBarTriangleP_faces : ∀ i : Fin 3,
    AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleP =
      realBarEdge (if i=1 then windingRealPath else 0) := by
  intro i
  apply AdditiveBarSimplex.extensionality
  funext j
  fin_cases j
  · exact (AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleP).zero_vertex.trans (realBarEdge _).zero_vertex.symm
  · fin_cases i
    · change _-_ = 0
      exact sub_self _
    · change (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 0))).comp
        (simplexWeightsMap (SimplexCategory.δ 1)) - 0 = windingRealPath
      rw [windingRealPath_σ0_face1,sub_zero]
    · change (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 0))).comp
        (simplexWeightsMap (SimplexCategory.δ 2)) - 0 = 0
      rw [windingRealPath_σ0_face2,sub_zero]

theorem realBarTriangleQ_faces : ∀ i : Fin 3,
    AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleQ =
      realBarEdge (if i=0 then ContinuousMap.const _ 1 else if i=1 then windingRealPath else 0) := by
  intro i
  apply AdditiveBarSimplex.extensionality
  funext j
  fin_cases j
  · exact (AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleQ).zero_vertex.trans (realBarEdge _).zero_vertex.symm
  · fin_cases i
    · change (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 1))).comp
        (simplexWeightsMap (SimplexCategory.δ 0)) - 0 = ContinuousMap.const _ 1
      rw [windingRealPath_σ1_face0,sub_zero]
    · change (windingRealPath.comp (simplexWeightsMap (SimplexCategory.σ 1))).comp
        (simplexWeightsMap (SimplexCategory.δ 1)) - 0 = windingRealPath
      rw [windingRealPath_σ1_face1,sub_zero]
    · change (0:C(SimplexWeight ⦋1⦌,ℝ))-0=0
      exact sub_zero _

theorem circleBarTriangle_faces (i : Fin 3) :
    (additiveBarSimplicialSet RealCircle).δ i realBarTriangleP.circleQuotient =
      (additiveBarSimplicialSet RealCircle).δ i realBarTriangleQ.circleQuotient := by
  change AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleP.circleQuotient =
    AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleQ.circleQuotient
  rw [←AdditiveBarSimplex.circleQuotient_restrict,←AdditiveBarSimplex.circleQuotient_restrict,
    realBarTriangleP_faces,realBarTriangleQ_faces]
  fin_cases i
  · apply AdditiveBarSimplex.extensionality
    funext j
    apply ContinuousMap.ext
    intro z
    fin_cases j
    · rfl
    · change (0:RealCircle)=(1:ℝ)
      exact (AddCircle.coe_period (1:ℝ)).symm
  · rfl
  · rfl

theorem realBarTriangleP_coboundary : simplicialRealCoboundary realBarEdgeValue realBarTriangleP=0 := by
  change ∑ i : Fin 3,(-1:ℝ)^i.val * realBarEdgeValue (AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleP)=0
  simp_rw [realBarTriangleP_faces]
  rw [Fin.sum_univ_three]
  change (-1:ℝ)^0*0+(-1:ℝ)^1*windingRealPath (StdSimplex.single 0)+(-1:ℝ)^2*0=0
  rw [windingRealPath_single]
  norm_num

theorem realBarTriangleQ_coboundary : simplicialRealCoboundary realBarEdgeValue realBarTriangleQ=1 := by
  change ∑ i : Fin 3,(-1:ℝ)^i.val * realBarEdgeValue (AdditiveBarSimplex.restrict (SimplexCategory.δ i) realBarTriangleQ)=1
  simp_rw [realBarTriangleQ_faces]
  rw [Fin.sum_univ_three]
  change (-1:ℝ)^0*1+(-1:ℝ)^1*windingRealPath (StdSimplex.single 0)+(-1:ℝ)^2*0=1
  rw [windingRealPath_single]
  norm_num

theorem firstChernCochain_pair : firstChernCochain realBarTriangleQ.circleQuotient-
    firstChernCochain realBarTriangleP.circleQuotient=1 := by
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  rw [firstChernCochain_anyLift _ realBarTriangleQ rfl,firstChernCochain_anyLift _ realBarTriangleP rfl,
    realBarTriangleP_coboundary,realBarTriangleQ_coboundary]
  have h : simplicialRealCoboundary circleBarEdgeChoice realBarTriangleP.circleQuotient =
      simplicialRealCoboundary circleBarEdgeChoice realBarTriangleQ.circleQuotient := by
    unfold simplicialRealCoboundary
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => (-1:ℝ)^i.val * circleBarEdgeChoice z) (circleBarTriangle_faces i)
  rw [h]
  ring

theorem firstChernCochain_not_coboundary (c : simplicialCochains (additiveBarSimplicialSet RealCircle) 1) :
    simplicialCoboundary c≠firstChernCochain := by
  intro h
  have he : simplicialCoboundary c realBarTriangleP.circleQuotient =
      simplicialCoboundary c realBarTriangleQ.circleQuotient := by
    unfold simplicialCoboundary
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z => (-1:ℚ)^i.val * c z) (circleBarTriangle_faces i)
  rw [h] at he
  have hp := firstChernCochain_pair
  rw [he,sub_self] at hp
  exact zero_ne_one hp

open HomologicalComplex

abbrev circleClassifyingChains := (additiveBarSimplicialSet RealCircle).chainComplex rationalCoefficient

abbrev circleClassifyingShortComplex := circleClassifyingChains.sc' 3 2 1

def circleClassifyingHomologyIso : circleClassifyingChains.homology 2 ≅ circleClassifyingShortComplex.homology :=
  ShortComplex.homologyMapIso (circleClassifyingChains.isoSc' 3 2 1 (by simp) (by simp))

def firstChernCocycle : LinearMap.ker circleClassifyingShortComplex.f.hom.dualMap :=
  ⟨simplicialCochainOfValues _ 2 firstChernCochain,by
    apply LinearMap.mem_ker.mpr
    change (circleClassifyingChains.d 3 2).hom.dualMap (simplicialCochainOfValues _ 2 firstChernCochain) = (0 : Module.Dual ℚ (circleClassifyingChains.X 3))
    apply simplicialCochainValues_injective (additiveBarSimplicialSet RealCircle) 3
    change simplicialCochainValues _ 3 ((circleClassifyingChains.d 3 2).hom.dualMap _) =
      simplicialCochainValues _ 3 0
    rw [simplicialCochainValues_coboundary,simplicialCochainValues_ofValues,firstChernCochain_cocycle]
    rfl⟩

def firstChernSimplicialClass : Module.Dual ℚ (circleClassifyingChains.homology 2) :=
  circleClassifyingHomologyIso.toLinearEquiv.dualMap
    (dualHomologyEquiv circleClassifyingShortComplex
      (shortComplexHomologyClass (dualShortComplex circleClassifyingShortComplex) firstChernCocycle))

theorem firstChernSimplicialClass_ne_zero : firstChernSimplicialClass ≠ 0 := by
  intro h
  let e := circleClassifyingHomologyIso.toLinearEquiv.dualMap
  have h' : dualHomologyEquiv circleClassifyingShortComplex
      (shortComplexHomologyClass (dualShortComplex circleClassifyingShortComplex) firstChernCocycle)=0 :=
    e.injective (h.trans (map_zero e).symm)
  have hz : shortComplexHomologyClass (dualShortComplex circleClassifyingShortComplex) firstChernCocycle=0 :=
    (dualHomologyEquiv circleClassifyingShortComplex).injective
      (h'.trans (map_zero (dualHomologyEquiv circleClassifyingShortComplex)).symm)
  obtain ⟨φ,hφ⟩ := (shortComplexHomologyClass_zero_iff_boundary _ _).mp hz
  let ψ : Module.Dual ℚ (circleClassifyingChains.X 1) := by
    change (dualShortComplex circleClassifyingShortComplex).X₁
    exact φ
  have he : (circleClassifyingChains.d 2 1).hom.dualMap ψ = firstChernCocycle.val := hφ
  have hco := congrArg (simplicialCochainValues (additiveBarSimplicialSet RealCircle) 2) he
  rw [simplicialCochainValues_coboundary] at hco
  change simplicialCoboundary (simplicialCochainValues _ 1 ψ) =
    simplicialCochainValues _ 2 (simplicialCochainOfValues _ 2 firstChernCochain) at hco
  rw [simplicialCochainValues_ofValues] at hco
  exact firstChernCochain_not_coboundary _ hco

end ChernCocycle

section UnitaryLine

open HomologicalComplex

def realCircleHomeomorph : RealCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def realCircleContinuousFamilyEquiv (X : Type) [TopologicalSpace X] :
    Multiplicative C(X,RealCircle) ≃* C(X,Circle) where
  toFun a := (⟨realCircleHomeomorph,realCircleHomeomorph.continuous⟩ : C(RealCircle,Circle)).comp a.toAdd
  invFun a := Multiplicative.ofAdd ((⟨realCircleHomeomorph.symm,realCircleHomeomorph.symm.continuous⟩ : C(Circle,RealCircle)).comp a)
  left_inv a := by
    change ((⟨realCircleHomeomorph.symm,realCircleHomeomorph.symm.continuous⟩ : C(Circle,RealCircle)).comp
      ((⟨realCircleHomeomorph,realCircleHomeomorph.continuous⟩ : C(RealCircle,Circle)).comp a.toAdd))=a.toAdd
    apply ContinuousMap.ext
    intro x
    exact realCircleHomeomorph.symm_apply_apply (a.toAdd x)
  right_inv a := by
    apply ContinuousMap.ext
    intro x
    exact realCircleHomeomorph.apply_symm_apply (a x)
  map_mul' a b := by
    apply ContinuousMap.ext
    intro x
    change realCircleHomeomorph (a.toAdd x+b.toAdd x)=realCircleHomeomorph (a.toAdd x)*realCircleHomeomorph (b.toAdd x)
    simp only [realCircleHomeomorph,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]

def additiveSingularCircleComparison : additiveSingularMonoid RealCircle ≅ singularTopologicalMonoid Circle :=
  NatIso.ofComponents (fun n => (realCircleContinuousFamilyEquiv (SimplexWeight n.unop)).toMonCatIso) fun f => by
    apply MonCat.ext
    intro a
    apply ContinuousMap.ext
    intro x
    rfl

abbrev unitaryLineClassifyingSimplicialSet : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularTopologicalMonoid Circle)

def circleBarComparison : additiveBarSimplicialSet RealCircle ≅ unitaryLineClassifyingSimplicialSet :=
  (asIso (additiveBarComparison RealCircle)).trans
    { hom := simplicialMonoidClassifyingSpace_map additiveSingularCircleComparison.hom
      inv := simplicialMonoidClassifyingSpace_map additiveSingularCircleComparison.inv
      hom_inv_id := by
        rw [←simplicialMonoidClassifyingSpace_map_comp,additiveSingularCircleComparison.hom_inv_id]
        simp only [simplicialMonoidClassifyingSpace_map]
        rfl
      inv_hom_id := by
        rw [←simplicialMonoidClassifyingSpace_map_comp,additiveSingularCircleComparison.inv_hom_id]
        simp only [simplicialMonoidClassifyingSpace_map]
        rfl }

def unitaryLineHomologyIso : circleClassifyingChains.homology 2 ≅
    (unitaryLineClassifyingSimplicialSet.chainComplex rationalCoefficient).homology 2 :=
  (homologyFunctor _ (ComplexShape.down ℕ) 2).mapIso
    (((SSet.chainComplexFunctor _).obj rationalCoefficient).mapIso circleBarComparison)

def universalFirstChernClass : Module.Dual ℚ
    ((unitaryLineClassifyingSimplicialSet.chainComplex rationalCoefficient).homology 2) :=
  unitaryLineHomologyIso.toLinearEquiv.symm.dualMap firstChernSimplicialClass

theorem universalFirstChernClass_ne_zero : universalFirstChernClass ≠ 0 := by
  intro h
  apply firstChernSimplicialClass_ne_zero
  exact unitaryLineHomologyIso.toLinearEquiv.symm.dualMap.injective
    (h.trans (map_zero unitaryLineHomologyIso.toLinearEquiv.symm.dualMap).symm)

end UnitaryLine

section UnitaryGroups

open HomologicalComplex

def singularTopologicalMonoid_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [Monoid A] [Monoid B] [ContinuousMul A] [ContinuousMul B] (f : A →* B) (hf : Continuous f) :
    singularTopologicalMonoid A ⟶ singularTopologicalMonoid B where
  app n := MonCat.ofHom
    { toFun := fun p => (⟨f,hf⟩ : C(A,B)).comp p
      map_one' := ContinuousMap.ext fun _ => map_one f
      map_mul' p q := ContinuousMap.ext fun x => map_mul f (p x) (q x) }
  naturality _ _ _ := by
    apply MonCat.ext
    intro p
    apply ContinuousMap.ext
    intro x
    rfl

theorem singularTopologicalMonoid_map_comp {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [Monoid A] [Monoid B] [Monoid C]
    [ContinuousMul A] [ContinuousMul B] [ContinuousMul C]
    (f : A →* B) (hf : Continuous f) (g : B →* C) (hg : Continuous g) :
    singularTopologicalMonoid_map (g.comp f) (hg.comp hf)=
      singularTopologicalMonoid_map f hf ≫ singularTopologicalMonoid_map g hg := by
  apply NatTrans.ext
  funext n
  apply MonCat.ext
  intro p
  apply ContinuousMap.ext
  intro x
  rfl

theorem singularTopologicalMonoid_map_id (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A] :
    singularTopologicalMonoid_map (MonoidHom.id A) continuous_id=𝟙 (singularTopologicalMonoid A) := by
  apply NatTrans.ext
  funext n
  apply MonCat.ext
  intro p
  apply ContinuousMap.ext
  intro x
  rfl

def unitaryDeterminant (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →* Circle where
  toFun a := ⟨a.val.det,mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary a.property))⟩
  map_one' := Circle.ext Matrix.det_one
  map_mul' a b := Circle.ext (Matrix.det_mul a.val b.val)

theorem unitaryDeterminant_continuous (n : ℕ) : Continuous (unitaryDeterminant n) :=
  (continuous_subtype_val.matrix_det).subtype_mk _

def unitaryBundleClassifyingSimplicialSet (n : ℕ) : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularTopologicalMonoid (Matrix.unitaryGroup (Fin n) ℂ))

def unitaryDeterminantClassifying (n : ℕ) : unitaryBundleClassifyingSimplicialSet n ⟶ unitaryLineClassifyingSimplicialSet :=
  simplicialMonoidClassifyingSpace_map (singularTopologicalMonoid_map _ (unitaryDeterminant_continuous n))

def unitaryFirstChernClass (n : ℕ) : Module.Dual ℚ
    ((unitaryBundleClassifyingSimplicialSet n).chainComplex rationalCoefficient |>.homology 2) :=
  (homologyMap (SSet.chainComplexMap (unitaryDeterminantClassifying n) rationalCoefficient) 2).hom.dualMap universalFirstChernClass

def unitaryLineDiagonal (n : ℕ) (z : Circle) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.diagonal fun i => if i=0 then (z:ℂ) else 1

theorem circle_mem_unitary (z : Circle) : (z:ℂ)∈unitary ℂ := by
  have h : (star (z:ℂ))*(z:ℂ)=1 := by
    calc
      star (z:ℂ)*(z:ℂ) = ((z⁻¹:Circle):ℂ)*(z:ℂ) :=
        congrArg (fun a : ℂ => a*(z:ℂ)) (Circle.coe_inv_eq_conj z).symm
      _ = 1 := congrArg Circle.coeHom (inv_mul_cancel z)
  exact ⟨h,(mul_comm (z:ℂ) _).trans h⟩

theorem unitaryLineDiagonal_mem (n : ℕ) (z : Circle) : unitaryLineDiagonal n z∈Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  apply Matrix.diagonal_mem_unitary.mpr
  apply Pi.mem_unitary_iff.mpr
  intro i
  by_cases hi : i=0
  · rw [ite_eq_left hi]
    exact circle_mem_unitary z
  · rw [ite_eq_right hi]
    exact (unitary ℂ).one_mem

def unitaryLineInclusion (n : ℕ) : Circle →* Matrix.unitaryGroup (Fin (n+1)) ℂ where
  toFun z := ⟨unitaryLineDiagonal n z,unitaryLineDiagonal_mem n z⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (fun i : Fin (n+1) => if i=0 then (1:ℂ) else 1)=1
    simp [Matrix.diagonal_one]
  map_mul' z w := by
    apply Subtype.ext
    change unitaryLineDiagonal n (z*w)=unitaryLineDiagonal n z*unitaryLineDiagonal n w
    unfold unitaryLineDiagonal
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i=0
    · simp [hi]
    · simp [hi]

theorem unitaryLineInclusion_continuous (n : ℕ) : Continuous (unitaryLineInclusion n) := by
  apply Continuous.subtype_mk
  unfold unitaryLineDiagonal
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  change Continuous (fun z : ↥(Submonoid.unitSphere ℂ) => if i=0 then (z:ℂ) else 1)
  by_cases hi : i=0
  · simp only [ite_eq_left hi]
    exact continuous_subtype_val
  · simp only [ite_eq_right hi]
    exact continuous_const

theorem unitaryDeterminant_lineInclusion (n : ℕ) :
    (unitaryDeterminant (n+1)).comp (unitaryLineInclusion n)=MonoidHom.id Circle := by
  ext z
  change (unitaryLineDiagonal n z).det=(z:ℂ)
  rw [unitaryLineDiagonal,Matrix.det_diagonal,Finset.prod_ite_eq']
  simp

def unitaryLineInclusionClassifying (n : ℕ) : unitaryLineClassifyingSimplicialSet ⟶ unitaryBundleClassifyingSimplicialSet (n+1) :=
  simplicialMonoidClassifyingSpace_map (singularTopologicalMonoid_map _ (unitaryLineInclusion_continuous n))

theorem unitaryLineInclusionClassifying_det (n : ℕ) :
    unitaryLineInclusionClassifying n ≫ unitaryDeterminantClassifying (n+1)=𝟙 unitaryLineClassifyingSimplicialSet := by
  change simplicialMonoidClassifyingSpace_map (singularTopologicalMonoid_map (unitaryLineInclusion n) _) ≫
    simplicialMonoidClassifyingSpace_map (singularTopologicalMonoid_map (unitaryDeterminant (n+1)) _) = _
  rw [←simplicialMonoidClassifyingSpace_map_comp,←singularTopologicalMonoid_map_comp]
  have h := unitaryDeterminant_lineInclusion n
  have he : singularTopologicalMonoid_map ((unitaryDeterminant (n+1)).comp (unitaryLineInclusion n))
      ((unitaryDeterminant_continuous (n+1)).comp (unitaryLineInclusion_continuous n)) =
      singularTopologicalMonoid_map (MonoidHom.id Circle) continuous_id := by
    exact congrArg (fun f : {f : Circle →* Circle // Continuous f} => singularTopologicalMonoid_map f.val f.property)
      (show (⟨(unitaryDeterminant (n+1)).comp (unitaryLineInclusion n),
        (unitaryDeterminant_continuous (n+1)).comp (unitaryLineInclusion_continuous n)⟩ :
        {f : Circle →* Circle // Continuous f})=⟨MonoidHom.id Circle,continuous_id⟩ from Subtype.ext h)
  rw [he,singularTopologicalMonoid_map_id]
  rfl

theorem unitaryFirstChernClass_lineInclusion (n : ℕ) :
    (homologyMap (SSet.chainComplexMap (unitaryLineInclusionClassifying n) rationalCoefficient) 2).hom.dualMap
      (unitaryFirstChernClass (n+1))=universalFirstChernClass := by
  unfold unitaryFirstChernClass
  let F := (SSet.chainComplexFunctor _).obj rationalCoefficient
  have h : F.map (unitaryLineInclusionClassifying n) ≫ F.map (unitaryDeterminantClassifying (n+1)) =
      𝟙 (F.obj unitaryLineClassifyingSimplicialSet) :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (unitaryLineInclusionClassifying_det n)).trans (F.map_id _))
  let H := homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 2
  have hh : H.map (F.map (unitaryLineInclusionClassifying n)) ≫ H.map (F.map (unitaryDeterminantClassifying (n+1))) =
      𝟙 (H.obj (F.obj unitaryLineClassifyingSimplicialSet)) :=
    (H.map_comp _ _).symm.trans ((congrArg H.map h).trans (H.map_id _))
  apply LinearMap.ext
  intro z
  exact congrArg universalFirstChernClass (ConcreteCategory.congr_hom hh z)

theorem unitaryFirstChernClass_ne_zero (n : ℕ) : unitaryFirstChernClass (n+1)≠0 := by
  intro h
  apply universalFirstChernClass_ne_zero
  rw [←unitaryFirstChernClass_lineInclusion n,h,map_zero]

end UnitaryGroups

section ChernAdditivity

open scoped Simplicial

namespace AdditiveBarSimplex

variable {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

def add {n : SimplexCategory} (p q : AdditiveBarSimplex A n) : AdditiveBarSimplex A n where
  vertices i := p.vertices i+q.vertices i
  zero_vertex := by rw [p.zero_vertex,q.zero_vertex,zero_add]

theorem restrict_add {n m : SimplexCategory} (f : m ⟶ n) (p q : AdditiveBarSimplex A n) :
    restrict f (add p q)=add (restrict f p) (restrict f q) := by
  apply extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  change (p.vertices (f i) (simplexWeightsMap f x)+q.vertices (f i) (simplexWeightsMap f x))-
    (p.vertices (f 0) (simplexWeightsMap f x)+q.vertices (f 0) (simplexWeightsMap f x))=
    (p.vertices (f i) (simplexWeightsMap f x)-p.vertices (f 0) (simplexWeightsMap f x))+
    (q.vertices (f i) (simplexWeightsMap f x)-q.vertices (f 0) (simplexWeightsMap f x))
  abel

theorem circleQuotient_add {n : SimplexCategory} (p q : AdditiveBarSimplex ℝ n) :
    (add p q).circleQuotient=add p.circleQuotient q.circleQuotient := by
  apply extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  exact AddCircle.coe_add (p:=1) (p.vertices i x) (q.vertices i x)

end AdditiveBarSimplex

theorem realBarEdgeValue_add (p q : AdditiveBarSimplex ℝ ⦋1⦌) :
    realBarEdgeValue (AdditiveBarSimplex.add p q)=realBarEdgeValue p+realBarEdgeValue q := rfl

theorem realBarEdgeCoboundary_add (p q : AdditiveBarSimplex ℝ ⦋2⦌) :
    simplicialRealCoboundary realBarEdgeValue (AdditiveBarSimplex.add p q)=
    simplicialRealCoboundary realBarEdgeValue p+simplicialRealCoboundary realBarEdgeValue q := by
  change (∑ i : Fin 3,(-1:ℝ)^i.val*realBarEdgeValue (AdditiveBarSimplex.restrict (SimplexCategory.δ i) (AdditiveBarSimplex.add p q)))=_
  have h (i : Fin 3) : realBarEdgeValue (AdditiveBarSimplex.restrict (SimplexCategory.δ i) (AdditiveBarSimplex.add p q))=
      realBarEdgeValue (AdditiveBarSimplex.restrict (SimplexCategory.δ i) p)+
      realBarEdgeValue (AdditiveBarSimplex.restrict (SimplexCategory.δ i) q) :=
    (congrArg realBarEdgeValue (AdditiveBarSimplex.restrict_add (SimplexCategory.δ i) p q)).trans (realBarEdgeValue_add _ _)
  simp_rw [h,mul_add,Finset.sum_add_distrib]
  rfl

theorem circleBarEdgeChoice_difference_integer (p q : AdditiveBarSimplex RealCircle ⦋1⦌) :
    ∃ k : ℤ, circleBarEdgeChoice p+circleBarEdgeChoice q-circleBarEdgeChoice (AdditiveBarSimplex.add p q)=k := by
  have h : (AdditiveBarSimplex.add (AdditiveBarSimplex.circleLift p) (AdditiveBarSimplex.circleLift q)).circleQuotient =
      (AdditiveBarSimplex.circleLift (AdditiveBarSimplex.add p q)).circleQuotient := by
    rw [AdditiveBarSimplex.circleQuotient_add,AdditiveBarSimplex.circleQuotient_circleLift,AdditiveBarSimplex.circleQuotient_circleLift,AdditiveBarSimplex.circleQuotient_circleLift]
  obtain ⟨k,hk⟩ := realBarEdgeValue_difference _ _ h
  exact ⟨k,hk⟩

def circleBarEdgeChoice_addCorrection (p q : AdditiveBarSimplex RealCircle ⦋1⦌) : ℤ :=
  (circleBarEdgeChoice_difference_integer p q).choose

theorem circleBarEdgeChoice_addCorrection_eq (p q : AdditiveBarSimplex RealCircle ⦋1⦌) :
    (circleBarEdgeChoice_addCorrection p q:ℝ)=circleBarEdgeChoice p+circleBarEdgeChoice q-circleBarEdgeChoice (AdditiveBarSimplex.add p q) :=
  (circleBarEdgeChoice_difference_integer p q).choose_spec.symm

theorem firstChernCochain_add (p q : AdditiveBarSimplex RealCircle ⦋2⦌) :
    firstChernCochain (AdditiveBarSimplex.add p q)-firstChernCochain p-firstChernCochain q=
      ∑ i : Fin 3,(-1:ℚ)^i.val *
        (circleBarEdgeChoice_addCorrection ((additiveBarSimplicialSet RealCircle).δ i p)
          ((additiveBarSimplicialSet RealCircle).δ i q):ℚ) := by
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  have h : (AdditiveBarSimplex.add (AdditiveBarSimplex.circleLift p) (AdditiveBarSimplex.circleLift q)).circleQuotient =
      AdditiveBarSimplex.add p q := by
    rw [AdditiveBarSimplex.circleQuotient_add,AdditiveBarSimplex.circleQuotient_circleLift,AdditiveBarSimplex.circleQuotient_circleLift]
  rw [firstChernCochain_anyLift _ _ h,firstChernCochain_realFormula p,firstChernCochain_realFormula q,
    realBarEdgeCoboundary_add]
  unfold simplicialRealCoboundary
  have hc (i : Fin 3) : (circleBarEdgeChoice_addCorrection ((additiveBarSimplicialSet RealCircle).δ i p)
      ((additiveBarSimplicialSet RealCircle).δ i q):ℝ)=
      circleBarEdgeChoice ((additiveBarSimplicialSet RealCircle).δ i p)+circleBarEdgeChoice ((additiveBarSimplicialSet RealCircle).δ i q)-
      circleBarEdgeChoice (AdditiveBarSimplex.add ((additiveBarSimplicialSet RealCircle).δ i p)
        ((additiveBarSimplicialSet RealCircle).δ i q)) := circleBarEdgeChoice_addCorrection_eq _ _
  simp_rw [hc,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have he (i : Fin 3) : (additiveBarSimplicialSet RealCircle).δ i (AdditiveBarSimplex.add p q)=
      AdditiveBarSimplex.add ((additiveBarSimplicialSet RealCircle).δ i p) ((additiveBarSimplicialSet RealCircle).δ i q) :=
    AdditiveBarSimplex.restrict_add (SimplexCategory.δ i) p q
  simp_rw [he]
  ring

end ChernAdditivity

section TorusChernRoots

open HomologicalComplex
open scoped Simplicial

namespace AdditiveBarSimplex

variable {A B : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]

def map {n : SimplexCategory} (f : A →+ B) (hf : Continuous f) (p : AdditiveBarSimplex A n) : AdditiveBarSimplex B n where
  vertices i := (⟨f,hf⟩:C(A,B)).comp (p.vertices i)
  zero_vertex := by
    rw [p.zero_vertex]
    apply ContinuousMap.ext
    intro x
    exact map_zero f

theorem map_restrict {n m : SimplexCategory} (f : A →+ B) (hf : Continuous f) (g : m ⟶ n) (p : AdditiveBarSimplex A n) :
    map f hf (restrict g p)=restrict g (map f hf p) := by
  apply extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  exact map_sub f _ _

end AdditiveBarSimplex

def additiveBarMap {A B : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] (f : A →+ B) (hf : Continuous f) :
    additiveBarSimplicialSet A ⟶ additiveBarSimplicialSet B where
  app _ := TypeCat.ofHom (AdditiveBarSimplex.map f hf)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ (AdditiveBarSimplex.map_restrict f hf g.unop)

abbrev torusClassifyingSimplicialSet (n : ℕ) : SSet.{0} := additiveBarSimplicialSet (Fin n→RealCircle)

def torusBarProjection (n : ℕ) (i : Fin n) : torusClassifyingSimplicialSet n ⟶ additiveBarSimplicialSet RealCircle :=
  additiveBarMap (Pi.evalAddMonoidHom _ i) (continuous_apply i)

def torusChernRootCochain (n : ℕ) (i : Fin n) : simplicialCochains (torusClassifyingSimplicialSet n) 2 :=
  fun p => firstChernCochain ((torusBarProjection n i).app _ p)

theorem simplicialCochainPullback_coboundary {S T : SSet.{0}} (f : S ⟶ T) {k : ℕ}
    (c : simplicialCochains T k) :
    simplicialCoboundary (fun p : S _⦋k⦌ => c (f.app _ p))=
      (fun p : S _⦋k+1⦌ => simplicialCoboundary c (f.app _ p)) := by
  funext p
  unfold simplicialCoboundary
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x => (-1:ℚ)^i.val*c x) (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op) p)

theorem torusChernRootCochain_cocycle (n : ℕ) (i : Fin n) : simplicialCoboundary (torusChernRootCochain n i)=0 := by
  unfold torusChernRootCochain
  rw [simplicialCochainPullback_coboundary,firstChernCochain_cocycle]
  rfl

theorem simplicialCoboundary_cast_zero {S : SSet.{0}} {p q : ℕ} (h : p=q) (c : simplicialCochains S p)
    (hc : simplicialCoboundary c=0) : simplicialCoboundary (show simplicialCochains S q from h ▸ c)=0 := by
  subst q
  exact hc

def torusChernRootProduct (n : ℕ) (l : List (Fin n)) : simplicialCochains (torusClassifyingSimplicialSet n) (2*l.length) :=
  match l with
  | [] => fun _ => 1
  | i::l => (show 2+2*l.length=2*(i::l).length from by simp [List.length_cons,Nat.mul_succ,Nat.add_comm]) ▸
      simplicialCup (torusChernRootCochain n i) (torusChernRootProduct n l)

theorem torusChernRootProduct_cocycle (n : ℕ) (l : List (Fin n)) :
    simplicialCoboundary (torusChernRootProduct n l)=0 := by
  induction l with
  | nil =>
    funext p
    change (∑ i : Fin 2,(-1:ℚ)^i.val*1)=0
    norm_num [Fin.sum_univ_two]
  | cons i l ih =>
    rw [torusChernRootProduct]
    exact simplicialCoboundary_cast_zero _ _ (simplicialCup_cocycle _ _ (torusChernRootCochain_cocycle n i) ih)

def torusElementaryChernCochain (n k : ℕ) : simplicialCochains (torusClassifyingSimplicialSet n) (2*k) :=
  ∑ s : ((Finset.univ : Finset (Fin n)).powersetCard k),
    (show 2*s.val.sort.length=2*k from congrArg (2*·) ((Finset.length_sort _).trans (Finset.mem_powersetCard.mp s.property).2)) ▸
      torusChernRootProduct n s.val.sort

theorem simplicialCoboundary_sum {S : SSet.{0}} {k : ℕ} {ι : Type} (a : Finset ι) (c : ι → simplicialCochains S k) :
    simplicialCoboundary (∑ i∈a,c i)=∑ i∈a,simplicialCoboundary (c i) := by
  funext p
  unfold simplicialCoboundary
  simp only [Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

theorem torusElementaryChernCochain_cocycle (n k : ℕ) : simplicialCoboundary (torusElementaryChernCochain n k)=0 := by
  unfold torusElementaryChernCochain
  rw [simplicialCoboundary_sum]
  apply Finset.sum_eq_zero
  intro s _
  have h : 2*s.val.sort.length=2*k := congrArg (2*·) ((Finset.length_sort _).trans (Finset.mem_powersetCard.mp s.property).2)
  exact simplicialCoboundary_cast_zero h _ (torusChernRootProduct_cocycle n s.val.sort)

def simplicialCohomologyClassFromCochain (S : SSet.{0}) (k : ℕ) (c : simplicialCochains S k)
    (hc : simplicialCoboundary c=0) : Module.Dual ℚ ((S.chainComplex rationalCoefficient).homology k) := by
  let C := S.chainComplex rationalCoefficient
  let D := C.sc' (k+1) k (k-1)
  let e : C.homology k ≅ D.homology := ShortComplex.homologyMapIso (C.isoSc' (k+1) k (k-1) (by simp) (by cases k <;> simp))
  have hd : simplicialCochainOfValues S k c∈LinearMap.ker D.f.hom.dualMap := by
    apply LinearMap.mem_ker.mpr
    change (C.d (k+1) k).hom.dualMap (simplicialCochainOfValues S k c)=0
    apply simplicialCochainValues_injective S (k+1)
    rw [simplicialCochainValues_coboundary,simplicialCochainValues_ofValues,hc]
    rfl
  exact e.toLinearEquiv.dualMap (dualHomologyEquiv D (shortComplexHomologyClass (dualShortComplex D) ⟨_,hd⟩))

def torusElementaryChernClass (n k : ℕ) : Module.Dual ℚ
    (((torusClassifyingSimplicialSet n).chainComplex rationalCoefficient).homology (2*k)) :=
  simplicialCohomologyClassFromCochain _ _ (torusElementaryChernCochain n k) (torusElementaryChernCochain_cocycle n k)

end TorusChernRoots

section Complexification

open scoped Matrix

theorem orthogonalComplexification_mem (n : ℕ) (a : Matrix.orthogonalGroup (Fin n) ℝ) :
    a.val.map Complex.ofRealHom∈Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have h : star (a.val.map Complex.ofRealHom)=a.val.transpose.map Complex.ofRealHom := by
    ext i j
    simp
  rw [h,←Matrix.map_mul]
  rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp a.property]
  exact map_one Complex.ofRealHom.mapMatrix

def orthogonalComplexification (n : ℕ) : Matrix.orthogonalGroup (Fin n) ℝ →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun a := ⟨a.val.map Complex.ofRealHom,orthogonalComplexification_mem n a⟩
  map_one' := Subtype.ext (map_one Complex.ofRealHom.mapMatrix)
  map_mul' a b := Subtype.ext (map_mul Complex.ofRealHom.mapMatrix a.val b.val)

theorem orthogonalComplexification_continuous (n : ℕ) : Continuous (orthogonalComplexification n) :=
  ((continuous_subtype_val : Continuous (fun a : Matrix.orthogonalGroup (Fin n) ℝ => a.val)).matrix_map Complex.continuous_ofReal).subtype_mk _

def orthogonalComplexificationSingular (n : ℕ) : singularOrthogonalFiberHomeomorphisms n ⟶
    singularTopologicalMonoid (Matrix.unitaryGroup (Fin n) ℂ) :=
  (singularOrthogonalFiberHomeomorphisms_matrices n).hom ≫
    singularTopologicalMonoid_map _ (orthogonalComplexification_continuous n)

def orthogonalComplexificationClassifying (n : ℕ) : orthogonalBundleClassifyingSimplicialSet n ⟶
    unitaryBundleClassifyingSimplicialSet n :=
  simplicialMonoidClassifyingSpace_map (orthogonalComplexificationSingular n)

theorem orthogonalComplexification_det (n : ℕ) (a : Matrix.orthogonalGroup (Fin n) ℝ) :
    ((unitaryDeterminant n (orthogonalComplexification n a)):ℂ)=(a.val.det:ℂ) :=
  (RingHom.map_det Complex.ofRealHom a.val).symm

theorem orthogonalComplexification_det_sq (n : ℕ) (a : Matrix.orthogonalGroup (Fin n) ℝ) :
    unitaryDeterminant n (orthogonalComplexification n a)^2=1 := by
  apply Circle.ext
  rw [Circle.coe_pow,Circle.coe_one,orthogonalComplexification_det]
  have h : a.val.det*a.val.det=1 := by
    have he := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp a.property)
    rwa [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at he
  exact_mod_cast (pow_two _).trans h

def unitaryStabilizationMatrix (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks a 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))

theorem unitaryStabilizationMatrix_mul (n : ℕ) (a b : Matrix (Fin n) (Fin n) ℂ) :
    unitaryStabilizationMatrix n (a*b)=unitaryStabilizationMatrix n a*unitaryStabilizationMatrix n b := by
  unfold unitaryStabilizationMatrix
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp

theorem unitaryStabilizationMatrix_one (n : ℕ) : unitaryStabilizationMatrix n 1=1 := by
  unfold unitaryStabilizationMatrix
  rw [Matrix.fromBlocks_one,map_one]

theorem unitaryStabilizationMatrix_star (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ) :
    star (unitaryStabilizationMatrix n a)=unitaryStabilizationMatrix n (star a) := by
  unfold unitaryStabilizationMatrix
  have h : star (Matrix.fromBlocks a 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))=
      Matrix.fromBlocks (star a) 0 0 1 := by
    change (Matrix.fromBlocks a 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ=Matrix.fromBlocks aᴴ 0 0 1
    rw [Matrix.fromBlocks_conjTranspose]
    simp
  rw [←h]
  rfl

theorem unitaryStabilizationMatrix_mem (n : ℕ) (a : Matrix.unitaryGroup (Fin n) ℂ) :
    unitaryStabilizationMatrix n a.val∈Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [unitaryStabilizationMatrix_star,←unitaryStabilizationMatrix_mul,(Matrix.mem_unitaryGroup_iff.mp a.property),unitaryStabilizationMatrix_one]

def unitaryStabilization (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →* Matrix.unitaryGroup (Fin (n+1)) ℂ where
  toFun a := ⟨unitaryStabilizationMatrix n a.val,unitaryStabilizationMatrix_mem n a⟩
  map_one' := Subtype.ext (unitaryStabilizationMatrix_one n)
  map_mul' a b := Subtype.ext (unitaryStabilizationMatrix_mul n a.val b.val)

theorem unitaryStabilization_continuous (n : ℕ) : Continuous (unitaryStabilization n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun a : Matrix.unitaryGroup (Fin n) ℂ =>
    Matrix.fromBlocks a.val 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
  generalize finSumFinEquiv.symm i=ii
  generalize finSumFinEquiv.symm j=jj
  cases ii with
  | inl ii =>
    cases jj with
    | inl jj =>
      change Continuous (fun a : Matrix.unitaryGroup (Fin n) ℂ => a.val ii jj)
      exact (continuous_apply jj).comp ((continuous_apply ii).comp continuous_subtype_val)
    | inr _ => exact continuous_const
  | inr _ =>
    cases jj <;> exact continuous_const

theorem unitaryDeterminant_stabilization (n : ℕ) :
    (unitaryDeterminant (n+1)).comp (unitaryStabilization n)=unitaryDeterminant n := by
  ext a
  change (unitaryStabilizationMatrix n a.val).det=a.val.det
  unfold unitaryStabilizationMatrix
  rw [Matrix.det_reindexAlgEquiv,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

def unitaryBundleClassifying_stabilize (n : ℕ) : unitaryBundleClassifyingSimplicialSet n ⟶ unitaryBundleClassifyingSimplicialSet (n+1) :=
  simplicialMonoidClassifyingSpace_map (singularTopologicalMonoid_map _ (unitaryStabilization_continuous n))

theorem unitaryDeterminantSingular_stabilize (n : ℕ) :
    singularTopologicalMonoid_map (unitaryStabilization n) (unitaryStabilization_continuous n) ≫
      singularTopologicalMonoid_map (unitaryDeterminant (n+1)) (unitaryDeterminant_continuous (n+1))=
    singularTopologicalMonoid_map (unitaryDeterminant n) (unitaryDeterminant_continuous n) := by
  rw [←singularTopologicalMonoid_map_comp]
  have h : (⟨(unitaryDeterminant (n+1)).comp (unitaryStabilization n),
      (unitaryDeterminant_continuous (n+1)).comp (unitaryStabilization_continuous n)⟩ :
        {f : Matrix.unitaryGroup (Fin n) ℂ →* Circle // Continuous f})=
      ⟨unitaryDeterminant n,unitaryDeterminant_continuous n⟩ := Subtype.ext (unitaryDeterminant_stabilization n)
  exact congrArg (fun f : {f : Matrix.unitaryGroup (Fin n) ℂ →* Circle // Continuous f} => singularTopologicalMonoid_map f.val f.property) h

theorem unitaryDeterminantClassifying_stabilize (n : ℕ) :
    unitaryBundleClassifying_stabilize n ≫ unitaryDeterminantClassifying (n+1)=unitaryDeterminantClassifying n := by
  exact ((simplicialMonoidClassifyingSpace_map_comp _ _).symm).trans
    (congrArg simplicialMonoidClassifyingSpace_map (unitaryDeterminantSingular_stabilize n))

def stableUnitaryBundleClassifyingSimplicialSet : SSet.{0} := Limits.colimit (Functor.ofSequence unitaryBundleClassifying_stabilize)

def stableUnitaryDeterminantClassifying : stableUnitaryBundleClassifyingSimplicialSet ⟶ unitaryLineClassifyingSimplicialSet :=
  Limits.colimit.desc _ (Limits.Cocone.mk _ (NatTrans.ofSequence
    (F:=Functor.ofSequence unitaryBundleClassifying_stabilize)
    (G:=(Functor.const ℕ).obj unitaryLineClassifyingSimplicialSet) unitaryDeterminantClassifying fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ]
      change _ = unitaryDeterminantClassifying n ≫ 𝟙 _
      rw [Category.comp_id]
      exact unitaryDeterminantClassifying_stabilize n))

theorem stableUnitaryDeterminantClassifying_ι (n : ℕ) :
    Limits.colimit.ι (Functor.ofSequence unitaryBundleClassifying_stabilize) n ≫ stableUnitaryDeterminantClassifying=
      unitaryDeterminantClassifying n := by
  exact Limits.colimit.ι_desc _ _

def stableUnitaryFirstChernClass : Module.Dual ℚ
    ((stableUnitaryBundleClassifyingSimplicialSet.chainComplex rationalCoefficient).homology 2) :=
  (HomologicalComplex.homologyMap (SSet.chainComplexMap stableUnitaryDeterminantClassifying rationalCoefficient) 2).hom.dualMap universalFirstChernClass

namespace OrthogonalFiberHomeomorphism

variable {X : Type} [TopologicalSpace X]

theorem finInit_single_castSucc (n : ℕ) (j : Fin n) :
    Fin.init (Pi.single j.castSucc (1:ℝ) : Fin (n+1)→ℝ)=Pi.single j 1 := by
  funext i
  simp [Fin.init,Pi.single_apply]

theorem finInit_single_last (n : ℕ) : Fin.init (Pi.single (Fin.last n) (1:ℝ) : Fin (n+1)→ℝ)=0 := by
  funext i
  simp [Fin.init,Fin.castSucc_ne_last]

theorem fiberMatrix_stabilize_complex (n : ℕ) (e : OrthogonalFiberHomeomorphism X n) (x : X) :
    (fiberMatrix (stabilize n e) x).map Complex.ofRealHom=
      unitaryStabilizationMatrix n ((fiberMatrix e x).map Complex.ofRealHom) := by
  ext i j
  change Complex.ofRealHom (FiberHomeomorphism.fiberMap (FiberHomeomorphism.realStabilize n e.val) x (Pi.single j 1) i)=
    Matrix.fromBlocks ((fiberMatrix e x).map Complex.ofRealHom) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rw [FiberHomeomorphism.fiberMap_realStabilize]
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases with
    | last => simp [finSumFinEquiv_symm_last]
    | cast j => simp [finSumFinEquiv_symm_last,finSumFinEquiv_symm_apply_castSucc,Fin.castSucc_ne_last]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc,finInit_single_last,finSumFinEquiv_symm_last,finSumFinEquiv_symm_apply_castSucc]
      change ((fiberLinearEquiv e x) 0 i:ℂ)=0
      simp
    | cast j =>
      rw [Fin.snoc_castSucc,finInit_single_castSucc,finSumFinEquiv_symm_apply_castSucc,finSumFinEquiv_symm_apply_castSucc]
      rfl

end OrthogonalFiberHomeomorphism

theorem orthogonalComplexificationSingular_stabilize (n : ℕ) :
    singularOrthogonalFiberHomeomorphisms_stabilize n ≫ orthogonalComplexificationSingular (n+1)=
      orthogonalComplexificationSingular n ≫ singularTopologicalMonoid_map (unitaryStabilization n) (unitaryStabilization_continuous n) := by
  apply NatTrans.ext
  funext k
  apply MonCat.ext
  intro e
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact OrthogonalFiberHomeomorphism.fiberMatrix_stabilize_complex n e x

theorem orthogonalComplexificationClassifying_stabilize (n : ℕ) :
    orthogonalBundleClassifying_stabilize n ≫ orthogonalComplexificationClassifying (n+1)=
      orthogonalComplexificationClassifying n ≫ unitaryBundleClassifying_stabilize n :=
  (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans
    ((congrArg simplicialMonoidClassifyingSpace_map (orthogonalComplexificationSingular_stabilize n)).trans
      (simplicialMonoidClassifyingSpace_map_comp _ _))

def stableOrthogonalComplexificationClassifying : stableOrthogonalBundleClassifyingSimplicialSet ⟶ stableUnitaryBundleClassifyingSimplicialSet :=
  Limits.colimMap (NatTrans.ofSequence
    (F:=Functor.ofSequence orthogonalBundleClassifying_stabilize)
    (G:=Functor.ofSequence unitaryBundleClassifying_stabilize)
    orthogonalComplexificationClassifying fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
      exact orthogonalComplexificationClassifying_stabilize n)

end Complexification

end Novikov
