module

public import Novikov.ProperRealizationFixed
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.CompactOpen
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology unitInterval
open scoped Classical Simplicial

namespace Novikov

universe u

variable {V : Type u}

abbrev pointedConeIndex (n : SimplexCategory) : SimplexCategory := SimplexCategory.mk (n.len+1)

def pointedConeIndexMap {n m : SimplexCategory} (f : n ⟶ m) : pointedConeIndex n ⟶ pointedConeIndex m :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 (fun i => (f i).succ),by
    intro i j hij
    obtain rfl|⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ i
    · exact Fin.zero_le _
    · obtain rfl|⟨j,rfl⟩ := Fin.eq_zero_or_eq_succ j
      · change i.val+1 ≤ 0 at hij
        omega
      · exact Fin.succ_le_succ_iff.mpr (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp hij))⟩

def pointedConeSimplex (v : V) {n : SimplexCategory} (p : (codiscreteNerve V).obj (op n)) :
    (codiscreteNerve V).obj (op (pointedConeIndex n)) :=
  Codiscrete.functor (Fin.cases v (fun i => (p.obj i).as))

theorem pointedConeSimplex_map (v : V) {n m : SimplexCategory} (f : n ⟶ m)
    (p : (codiscreteNerve V).obj (op m)) : pointedConeSimplex v ((codiscreteNerve V).map f.op p) =
      (codiscreteNerve V).map (pointedConeIndexMap f).op (pointedConeSimplex v p) := by
  fapply CategoryTheory.Functor.ext
  · intro i
    obtain rfl|⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ i <;> rfl
  · intro i j f
    exact Subsingleton.elim _ _

def pointedConeWeights {n : SimplexCategory} (t : SimplexWeight n) (s : I) : SimplexWeight (pointedConeIndex n) :=
  convexCombPair (s : ℝ) (1-(s : ℝ)) s.property.1 (sub_nonneg.mpr s.property.2) (by ring)
    (StdSimplex.single 0) (StdSimplex.map Fin.succ t)

theorem pointedConeWeights_map {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) (s : I) :
    StdSimplex.map (pointedConeIndexMap f) (pointedConeWeights t s)=pointedConeWeights (StdSimplex.map f t) s := by
  unfold pointedConeWeights
  rw [(StdSimplex.isAffineMap_map ℝ (pointedConeIndexMap f)).map_convexCombPair,StdSimplex.map_single,
    StdSimplex.map_map,StdSimplex.map_map]
  rfl

theorem pointedConeWeights_zero {n : SimplexCategory} (t : SimplexWeight n) :
    pointedConeWeights t 0=StdSimplex.map (SimplexCategory.δ 0) t := by
  unfold pointedConeWeights
  change convexCombPair (0:ℝ) (1-0) _ _ _ (StdSimplex.single (0 : Fin (n.len+2))) (StdSimplex.map Fin.succ t) =
    StdSimplex.map Fin.succ t
  simpa only [sub_zero] using
    (convexCombPair_zero (R:=ℝ) (x:=StdSimplex.single (0 : Fin (n.len+2))) (y:=StdSimplex.map Fin.succ t))

theorem pointedConeWeights_one {n : SimplexCategory} (t : SimplexWeight n) :
    pointedConeWeights t 1=StdSimplex.single (R:=ℝ) (0 : Fin (n.len+2)) := by
  unfold pointedConeWeights
  change convexCombPair (1:ℝ) (1-1) _ _ _ (StdSimplex.single (0 : Fin (n.len+2))) (StdSimplex.map Fin.succ t) =
    StdSimplex.single 0
  simpa only [sub_self] using
    (convexCombPair_one (R:=ℝ) (x:=StdSimplex.single (0 : Fin (n.len+2))) (y:=StdSimplex.map Fin.succ t))

theorem pointedConeWeights_continuous (n : SimplexCategory) :
    Continuous (fun p : SimplexWeight n × I => pointedConeWeights p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun p : SimplexWeight n × I => (pointedConeWeights p.1 p.2).weights i)
  unfold pointedConeWeights
  simp only [StdSimplex.weights_convexCombPair,Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((continuous_subtype_val.comp continuous_snd).mul continuous_const).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((StdSimplex.continuous_weights_apply ℝ i).comp ((StdSimplex.continuous_map ℝ Fin.succ).comp continuous_fst)))

def pointedConeRaw (v : V) (r : RealizationRaw (codiscreteNerve V)) (s : I) : RealizationModel (codiscreteNerve V) :=
  realizationModelMk _ (pointedConeIndex r.1) (pointedConeSimplex v r.2.1) (pointedConeWeights r.2.2 s)

theorem pointedConeRaw_relation (v : V) {a b : RealizationRaw (codiscreteNerve V)}
    (h : RealizationRelation (codiscreteNerve V) a b) (s : I) : pointedConeRaw v a s=pointedConeRaw v b s := by
  cases h with
  | step f p t =>
    change realizationModelMk _ _ (pointedConeSimplex v ((codiscreteNerve V).map f.op p)) (pointedConeWeights t s) =
      realizationModelMk _ _ (pointedConeSimplex v p) (pointedConeWeights (StdSimplex.map f t) s)
    rw [pointedConeSimplex_map,← pointedConeWeights_map]
    exact Quot.sound (RealizationRelation.step (pointedConeIndexMap f) _ _)

def pointedConeModel (v : V) (s : I) (z : RealizationModel (codiscreteNerve V)) : RealizationModel (codiscreteNerve V) :=
  Quot.lift (fun r => pointedConeRaw v r s) (fun _ _ h => pointedConeRaw_relation v h s) z

theorem pointedConeRaw_continuous (v : V) :
    Continuous (fun p : RealizationRaw (codiscreteNerve V) × I => pointedConeRaw v p.1 p.2) := by
  have H : Continuous (fun p : Σ n : SimplexCategory, (Σ _ : (codiscreteNerve V).obj (op n), SimplexWeight n) × I =>
      pointedConeRaw v ⟨p.1,p.2.1⟩ p.2.2) := by
    rw [continuous_sigma_iff]
    intro n
    have h : Continuous (fun p : Σ x : (codiscreteNerve V).obj (op n), SimplexWeight n × I =>
        pointedConeRaw v ⟨n,p.1,p.2.1⟩ p.2.2) := by
      rw [continuous_sigma_iff]
      intro x
      exact (realizationModelSimplex _ (pointedConeIndex n) (pointedConeSimplex v x)).continuous.comp
        (pointedConeWeights_continuous n)
    exact h.comp (Homeomorph.sigmaProdDistrib (X:=fun _ : (codiscreteNerve V).obj (op n) => SimplexWeight n) (Y:=I)).continuous
  exact H.comp (Homeomorph.sigmaProdDistrib (X:=fun n : SimplexCategory => Σ _ : (codiscreteNerve V).obj (op n), SimplexWeight n) (Y:=I)).continuous

theorem pointedConeModel_continuous (v : V) :
    Continuous (fun p : I × RealizationModel (codiscreteNerve V) => pointedConeModel v p.1 p.2) := by
  apply (isQuotientMap_quot_mk (r := RealizationRelation (codiscreteNerve V))).continuous_lift_prod_right
  exact (pointedConeRaw_continuous v).comp continuous_swap

def codiscreteModelVertex (v : V) : RealizationModel (codiscreteNerve V) :=
  realizationModelMk _ ⦋0⦌ (Codiscrete.functor (fun _ => v)) (StdSimplex.single 0)

theorem pointedConeModel_zero (v : V) (z : RealizationModel (codiscreteNerve V)) : pointedConeModel v 0 z=z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  change realizationModelMk _ _ (pointedConeSimplex v x) (pointedConeWeights t 0)=realizationModelMk _ n x t
  rw [pointedConeWeights_zero]
  have h : (codiscreteNerve V).map (SimplexCategory.δ 0).op (pointedConeSimplex v x)=x := by
    fapply CategoryTheory.Functor.ext
    · intro i
      rfl
    · intro i j f
      exact Subsingleton.elim _ _
  rw [← h]
  exact (Quot.sound (RealizationRelation.step (SimplexCategory.δ 0) _ _)).symm

theorem pointedConeModel_one (v : V) (z : RealizationModel (codiscreteNerve V)) : pointedConeModel v 1 z=codiscreteModelVertex v := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  change realizationModelMk _ _ (pointedConeSimplex v x) (pointedConeWeights t 1)=codiscreteModelVertex v
  rw [pointedConeWeights_one]
  let f := SimplexCategory.const ⦋0⦌ (pointedConeIndex n) 0
  have h : (codiscreteNerve V).map f.op (pointedConeSimplex v x)=Codiscrete.functor (fun _ => v) := by
    fapply CategoryTheory.Functor.ext
    · intro i
      rfl
    · intro i j g
      exact Subsingleton.elim _ _
  have hW : StdSimplex.map f (StdSimplex.single 0)=StdSimplex.single (R:=ℝ) 0 := by rw [StdSimplex.map_single]; rfl
  rw [← hW]
  exact (Quot.sound (RealizationRelation.step f _ _)).symm.trans (by rw [h]; rfl)

theorem codiscreteModel_contractible (v : V) : ContractibleSpace (RealizationModel (codiscreteNerve V)) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨codiscreteModelVertex v,⟨{
    toFun p := pointedConeModel v p.1 p.2
    continuous_toFun := pointedConeModel_continuous v
    map_zero_left := pointedConeModel_zero v
    map_one_left := pointedConeModel_one v }⟩⟩

theorem codiscreteRealization_contractible (v : V) : ContractibleSpace (SSet.toTop.obj (codiscreteNerve V)) :=
  (TopCat.homeoOfIso (realizationModelIso (codiscreteNerve V))).contractibleSpace_iff.mpr (codiscreteModel_contractible v)

theorem properClassifyingFixedSpace_contractible {G : Type u} [Group G] (K : Subgroup G) [Finite K] :
    ContractibleSpace (properClassifyingFixedSpace K) :=
  (properClassifyingFixedHomeomorph K).contractibleSpace_iff.mp (codiscreteRealization_contractible (properFixedVertex K))

theorem properClassifyingFixedSpace_empty {G : Type u} [Group G] (K : Subgroup G) (h : ¬Finite K) :
    IsEmpty (properClassifyingFixedSpace K) := by
  let e := properClassifyingFixedHomeomorph K
  refine ⟨fun z => ?_⟩
  let q := realizationToModel (fixedProperNerve K) (e.symm z)
  obtain ⟨⟨n,x,t⟩,_⟩ := Quot.mk_surjective q
  exact (fixedProperNerve_isEmpty K h (op n)).false x

end Novikov
