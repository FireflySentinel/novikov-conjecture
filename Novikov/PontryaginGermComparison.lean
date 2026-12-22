module

public import NovikovDefinitions.TopologicalHirzebruchClass
public import Novikov.UniversalPrincipalBar

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter
open scoped Simplicial

namespace Novikov.PontryaginDef

variable {d : ℕ} {n m : SimplexCategory}

def GermRepresentative.existing (e : GermRepresentative d n) :
    FiberGermRepresentative (Weight n) (Fiber d) where
  coordinates := e.coordinates
  zero_mem := e.zero_mem
  zero_apply := e.zero_apply
  projection_eq := e.projection_eq

def GermRepresentative.ofExisting (e : FiberGermRepresentative (Weight n) (Fiber d)) :
    GermRepresentative d n where
  coordinates := e.coordinates
  zero_mem := e.zero_mem
  zero_apply := e.zero_apply
  projection_eq := e.projection_eq

def GermRepresentative.germ (e : GermRepresentative d n) : FiberGerm (Weight n) (Fiber d) :=
  FiberGerm.mk e.existing

theorem GermRepresentative.germ_eq_iff (e e' : GermRepresentative d n) :
    e.germ=e'.germ ↔ e.coordinates =ᶠ[germNeighborhood d n] e'.coordinates :=
  FiberGerm.mk_eq_iff e.existing e'.existing

def GermRepresentative.out (e : FiberGerm (Weight n) (Fiber d)) : GermRepresentative d n :=
  ofExisting e.out

theorem GermRepresentative.germ_out (e : FiberGerm (Weight n) (Fiber d)) :
    (out e).germ=e := Quotient.out_eq e

theorem isGermBarSimplex_iff (p : GermBarSimplex d n) :
    IsGermBarSimplex p ↔
      (∀ i, (p i i).germ=1) ∧
      ∀ i j k, (p i k).germ=(p j k).germ*(p i j).germ := by
  constructor
  · rintro ⟨hi,hc⟩
    refine ⟨fun i => ?_,fun i j k => ?_⟩
    · apply (FiberGerm.mk_eq_iff _ _).mpr
      exact hi i
    · apply (FiberGerm.mk_eq_iff _ _).mpr
      exact hc i j k
  · rintro ⟨hi,hc⟩
    refine ⟨fun i => ?_,fun i j k => ?_⟩
    · exact (FiberGerm.mk_eq_iff _ _).mp (hi i)
    · exact (FiberGerm.mk_eq_iff _ _).mp (hc i j k)

theorem germEquivalent_iff (p p' : GermBarSimplex d n) :
    GermEquivalent p p' ↔ ∀ i j, (p i j).germ=(p' i j).germ :=
  ⟨fun h i j => (GermRepresentative.germ_eq_iff _ _).mpr (h i j),
    fun h i j => (GermRepresentative.germ_eq_iff _ _).mp (h i j)⟩

abbrev ExistingBarSimplex (d : ℕ) (n : SimplexCategory) :=
  ComposableArrows (SingleObj (FiberGerm (Weight n) (Fiber d))) n.len

def GermBarSimplex.arrows (p : GermBarSimplex d n) : ExistingBarSimplex d n :=
  PrincipalBarSimplex.arrows (fun i => (p 0 i).germ)

def GermBarSimplex.ofArrows (a : ExistingBarSimplex d n) : GermBarSimplex d n :=
  fun i j => GermRepresentative.out (PrincipalBarSimplex.ofArrows a j *
    (PrincipalBarSimplex.ofArrows a i)⁻¹)

theorem GermBarSimplex.ofArrows_germ (a : ExistingBarSimplex d n) (i j : Fin (n.len+1)) :
    ((ofArrows a) i j).germ=
      PrincipalBarSimplex.ofArrows a j*(PrincipalBarSimplex.ofArrows a i)⁻¹ :=
  GermRepresentative.germ_out _

theorem GermBarSimplex.ofArrows_valid (a : ExistingBarSimplex d n) :
    IsGermBarSimplex (ofArrows a) := by
  rw [isGermBarSimplex_iff]
  constructor
  · intro i
    rw [ofArrows_germ,mul_inv_cancel]
  · intro i j k
    simp only [ofArrows_germ]
    group

theorem GermBarSimplex.germ_vertices {p : GermBarSimplex d n}
    (hp : IsGermBarSimplex p) (i j : Fin (n.len+1)) :
    (p 0 j).germ*(p 0 i).germ⁻¹=(p i j).germ := by
  have h := (isGermBarSimplex_iff p).mp hp
  rw [h.2 0 i j,mul_inv_cancel_right]

theorem GermBarSimplex.ofArrows_arrows {p : GermBarSimplex d n}
    (hp : IsGermBarSimplex p) : GermEquivalent (ofArrows (arrows p)) p := by
  rw [germEquivalent_iff]
  intro i j
  rw [ofArrows_germ]
  change ((p 0 j).germ*(p 0 0).germ⁻¹)*((p 0 i).germ*(p 0 0).germ⁻¹)⁻¹=_
  have h0 := ((isGermBarSimplex_iff p).mp hp).1 0
  rw [h0,inv_one,mul_one,mul_one]
  exact germ_vertices hp i j

theorem GermBarSimplex.arrows_ofArrows (a : ExistingBarSimplex d n) : arrows (ofArrows a)=a := by
  unfold arrows
  have h (i : Fin (n.len+1)) : ((ofArrows a) 0 i).germ=PrincipalBarSimplex.ofArrows a i := by
    rw [ofArrows_germ,PrincipalBarSimplex.ofArrows_zero,inv_one,mul_one]
  rw [show (fun i => ((ofArrows a) 0 i).germ)=PrincipalBarSimplex.ofArrows a from funext h]
  exact PrincipalBarSimplex.arrows_ofArrows a

def GermBarSimplex.restrict (f : m ⟶ n) (p : GermBarSimplex d n) : GermBarSimplex d m :=
  fun i j => GermRepresentative.ofExisting
    (FiberGermRepresentative.changeBase (weightMap f) (p (f i) (f j)).existing)

theorem GermBarSimplex.restrict_germ (f : m ⟶ n) (p : GermBarSimplex d n)
    (i j : Fin (m.len+1)) :
    ((restrict f p) i j).germ=FiberGerm.changeBase (weightMap f) (p (f i) (f j)).germ :=
  rfl

theorem GermBarSimplex.restrict_valid (f : m ⟶ n) {p : GermBarSimplex d n}
    (hp : IsGermBarSimplex p) : IsGermBarSimplex (restrict f p) := by
  rw [isGermBarSimplex_iff] at hp ⊢
  constructor
  · intro i
    rw [restrict_germ,hp.1,map_one]
  · intro i j k
    simp only [restrict_germ]
    rw [hp.2,map_mul]

theorem GermBarSimplex.restricts (f : m ⟶ n) (p : GermBarSimplex d n) :
    Restricts f p (restrict f p) :=
  fun _ _ => Eventually.of_forall fun _ => rfl

theorem GermBarSimplex.restricts_iff (f : m ⟶ n) (p : GermBarSimplex d n)
    (q : GermBarSimplex d m) : Restricts f p q ↔ GermEquivalent q (restrict f p) :=
  Iff.rfl

def GermBarSimplex.stabilize (p : GermBarSimplex d n) : GermBarSimplex (d+1) n :=
  fun i j => GermRepresentative.ofExisting
    (FiberGermRepresentative.realStabilize (p i j).existing)

theorem GermBarSimplex.stabilize_germ (p : GermBarSimplex d n) (i j : Fin (n.len+1)) :
    ((stabilize p) i j).germ=FiberGerm.realStabilize d (p i j).germ := rfl

theorem GermBarSimplex.stabilize_valid {p : GermBarSimplex d n}
    (hp : IsGermBarSimplex p) : IsGermBarSimplex (stabilize p) := by
  rw [isGermBarSimplex_iff] at hp ⊢
  constructor
  · intro i
    rw [stabilize_germ,hp.1,map_one]
  · intro i j k
    simp only [stabilize_germ]
    rw [hp.2,map_mul]

theorem GermBarSimplex.stabilizes (p : GermBarSimplex d n) :
    Stabilizes p (stabilize p) :=
  fun i j => Eventually.of_forall (FiberGermRepresentative.realStabilize_apply (p i j).existing)

theorem GermBarSimplex.stabilizes_iff (p : GermBarSimplex d n)
    (q : GermBarSimplex (d+1) n) : Stabilizes p q ↔ GermEquivalent q (stabilize p) := by
  constructor
  · intro h i j
    filter_upwards [h i j,stabilizes p i j] with z hz hz'
    exact hz.trans hz'.symm
  · intro h i j
    filter_upwards [h i j,stabilizes p i j] with z hz hz'
    exact hz.trans hz'

theorem GermBarSimplex.arrows_map {p : GermBarSimplex d n} (hp : IsGermBarSimplex p)
    {i j : Fin (n.len+1)} (f : i ⟶ j) :
    (arrows p).map f=(p i j).germ := germ_vertices hp i j

theorem GermBarSimplex.arrows_restrict (f : m ⟶ n) {p : GermBarSimplex d n}
    (hp : IsGermBarSimplex p) :
    arrows (restrict f p)=(germClassifyingSimplicialSet (Fiber d)).map f.op (arrows p) := by
  let A : ExistingBarSimplex d m := (germClassifyingSimplicialSet (Fiber d)).map f.op (arrows p)
  change arrows (restrict f p)=A
  refine ComposableArrows.ext (F:=arrows (restrict f p)) (G:=A) (fun _ => rfl) ?_
  intro i hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  let a : Fin (m.len+1) := ⟨i,by omega⟩
  let b : Fin (m.len+1) := ⟨i+1,by omega⟩
  let u : a ⟶ b := homOfLE (by change i ≤ i+1; omega)
  let v : f a ⟶ f b := homOfLE (f.toOrderHom.monotone (leOfHom u))
  change (arrows (restrict f p)).map u=
    FiberGerm.changeBase (weightMap f) ((arrows p).map v)
  rw [arrows_map (restrict_valid f hp),restrict_germ,arrows_map hp]

theorem GermBarSimplex.arrows_stabilize {p : GermBarSimplex d n} (hp : IsGermBarSimplex p) :
    arrows (stabilize p)=(germClassifying_stabilize d).app (op n) (arrows p) := by
  let A : ExistingBarSimplex (d+1) n := (germClassifying_stabilize d).app (op n) (arrows p)
  change arrows (stabilize p)=A
  refine ComposableArrows.ext (F:=arrows (stabilize p)) (G:=A) (fun _ => rfl) ?_
  intro i hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  let a : Fin (n.len+1) := ⟨i,by omega⟩
  let b : Fin (n.len+1) := ⟨i+1,by omega⟩
  let u : a ⟶ b := homOfLE (by change i ≤ i+1; omega)
  change (arrows (stabilize p)).map u=FiberGerm.realStabilize d ((arrows p).map u)
  rw [arrows_map (stabilize_valid hp),stabilize_germ,arrows_map hp]

def stableCochainStage {q : ℕ} (c : StableCochain q) (d : ℕ) :
    simplicialCochains (germClassifyingSimplicialSet (Fiber d)) q :=
  fun a => c d (GermBarSimplex.ofArrows a)

theorem stableCochainStage_arrows {q : ℕ} {c : StableCochain q}
    (hc : IsStableCocycle c) {d : ℕ} {p : GermBarSimplex d ⦋q⦌} (hp : IsGermBarSimplex p) :
    stableCochainStage c d (GermBarSimplex.arrows p)=c d p :=
  hc.1 d _ _ (GermBarSimplex.ofArrows_valid _) hp (GermBarSimplex.ofArrows_arrows hp)

theorem stableCochainStage_closed {q : ℕ} {c : StableCochain q}
    (hc : IsStableCocycle c) (d : ℕ) :
    simplicialCoboundary (stableCochainStage c d)=0 := by
  funext a
  let p : GermBarSimplex d ⦋q+1⦌ := GermBarSimplex.ofArrows a
  have hp : IsGermBarSimplex p := GermBarSimplex.ofArrows_valid a
  have ha : GermBarSimplex.arrows p=a := GermBarSimplex.arrows_ofArrows a
  let faces : Fin (q+2) → GermBarSimplex d ⦋q⦌ :=
    fun i => GermBarSimplex.restrict (SimplexCategory.δ i) p
  have hf (i : Fin (q+2)) : GermBarSimplex.arrows (faces i)=
      (germClassifyingSimplicialSet (Fiber d)).δ i a := by
    rw [GermBarSimplex.arrows_restrict _ hp,ha]
    rfl
  have he (i : Fin (q+2)) : stableCochainStage c d
      ((germClassifyingSimplicialSet (Fiber d)).δ i a)=c d (faces i) := by
    calc
      _ = stableCochainStage c d (GermBarSimplex.arrows (faces i)) :=
        congrArg (stableCochainStage c d) (hf i).symm
      _ = _ := stableCochainStage_arrows hc (GermBarSimplex.restrict_valid _ hp)
  change (∑ i : Fin (q+2),(-1:ℚ)^i.val * stableCochainStage c d
    ((germClassifyingSimplicialSet (Fiber d)).δ i a))=0
  simp_rw [he]
  exact hc.2.2 d p faces hp (fun i => GermBarSimplex.restrict_valid _ hp)
    (fun i => GermBarSimplex.restricts _ p)

theorem stableCochainStage_stabilize {q : ℕ} {c : StableCochain q}
    (hc : IsStableCocycle c) (d : ℕ) (a : (germClassifyingSimplicialSet (Fiber d)) _⦋q⦌) :
    stableCochainStage c (d+1) ((germClassifying_stabilize d).app _ a)=stableCochainStage c d a := by
  let p : GermBarSimplex d ⦋q⦌ := GermBarSimplex.ofArrows a
  have hp : IsGermBarSimplex p := GermBarSimplex.ofArrows_valid a
  have ha : GermBarSimplex.arrows p=a := GermBarSimplex.arrows_ofArrows a
  let f : (germClassifyingSimplicialSet (Fiber d)) _⦋q⦌ →
      (germClassifyingSimplicialSet (Fiber (d+1))) _⦋q⦌ :=
    (germClassifying_stabilize d).app (op ⦋q⦌)
  have hfa : GermBarSimplex.arrows (GermBarSimplex.stabilize p)=f a :=
    (GermBarSimplex.arrows_stabilize hp).trans (congrArg f ha)
  calc
    _ = stableCochainStage c (d+1) (GermBarSimplex.arrows (GermBarSimplex.stabilize p)) :=
      congrArg (stableCochainStage c (d+1)) hfa.symm
    _ = c (d+1) (GermBarSimplex.stabilize p) :=
      stableCochainStage_arrows hc (GermBarSimplex.stabilize_valid hp)
    _ = c d p := (hc.2.1 d p _ hp (GermBarSimplex.stabilize_valid hp) (GermBarSimplex.stabilizes p)).symm
    _ = stableCochainStage c d (GermBarSimplex.arrows p) := (stableCochainStage_arrows hc hp).symm
    _ = _ := congrArg (stableCochainStage c d) ha

abbrev stableGermDiagram := Functor.ofSequence germClassifying_stabilize

abbrev stableGermEvaluation (q : ℕ) : ℕ ⥤ Type :=
  stableGermDiagram ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋q⦌)

def stableCochainCocone {q : ℕ} (c : StableCochain q) (hc : IsStableCocycle c) :
    Cocone (stableGermEvaluation q) :=
  Cocone.mk ℚ (NatTrans.ofSequence
    (fun d => TypeCat.ofHom (stableCochainStage c d)) fun d => by
      apply ConcreteCategory.hom_ext
      intro a
      change stableCochainStage c (d+1)
        (((stableGermDiagram.map (homOfLE (Nat.le_add_right d 1))).app (op ⦋q⦌)) a)=_
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact stableCochainStage_stabilize hc d a)

def stableCochainDesc {q : ℕ} (c : StableCochain q) (hc : IsStableCocycle c) :
    simplicialCochains stableGermClassifyingSimplicialSet q :=
  fun a => colimit.desc (stableGermEvaluation q) (stableCochainCocone c hc)
    ((colimitObjIsoColimitCompEvaluation stableGermDiagram (op ⦋q⦌)).hom a)

theorem stableCochainDesc_stage {q : ℕ} (c : StableCochain q) (hc : IsStableCocycle c)
    (d : ℕ) (a : (germClassifyingSimplicialSet (Fiber d)) _⦋q⦌) :
    stableCochainDesc c hc ((germClassifying_toStable d).app _ a)=stableCochainStage c d a := by
  have h := ConcreteCategory.congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
    stableGermDiagram d (op ⦋q⦌)) a
  change (colimitObjIsoColimitCompEvaluation stableGermDiagram (op ⦋q⦌)).hom
    ((germClassifying_toStable d).app _ a)=colimit.ι (stableGermEvaluation q) d a at h
  unfold stableCochainDesc
  rw [h]
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (stableCochainCocone c hc) d) a

theorem stableGerm_stage_surjective (q : ℕ) (a : stableGermClassifyingSimplicialSet _⦋q⦌) :
    ∃ (d : ℕ) (b : (germClassifyingSimplicialSet (Fiber d)) _⦋q⦌),
      (germClassifying_toStable d).app _ b=a := by
  let E := (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋q⦌)
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E (colimit.isColimit stableGermDiagram)) a

theorem stableCochainDesc_closed {q : ℕ} (c : StableCochain q) (hc : IsStableCocycle c) :
    simplicialCoboundary (stableCochainDesc c hc)=0 := by
  funext a
  obtain ⟨d,b,rfl⟩ := stableGerm_stage_surjective (q+1) a
  change (∑ i : Fin (q+2),(-1:ℚ)^i.val * stableCochainDesc c hc
    (stableGermClassifyingSimplicialSet.δ i ((germClassifying_toStable d).app _ b)))=0
  have hfac (i : Fin (q+2)) :
      stableGermClassifyingSimplicialSet.δ i ((germClassifying_toStable d).app _ b)=
        (germClassifying_toStable d).app _ ((germClassifyingSimplicialSet (Fiber d)).δ i b) :=
    (ConcreteCategory.congr_hom ((germClassifying_toStable d).naturality (SimplexCategory.δ i).op) b).symm
  simp_rw [hfac,stableCochainDesc_stage]
  exact congrFun (stableCochainStage_closed hc d) b

def stableCochainOfGlobal {q : ℕ} (c : simplicialCochains stableGermClassifyingSimplicialSet q) :
    StableCochain q :=
  fun d p => c ((germClassifying_toStable d).app _ (GermBarSimplex.arrows p))

theorem GermBarSimplex.arrows_congr {p p' : GermBarSimplex d n}
    (h : GermEquivalent p p') : arrows p=arrows p' := by
  unfold arrows
  rw [show (fun i => (p 0 i).germ)=(fun i => (p' 0 i).germ) from
    funext fun i => (germEquivalent_iff p p').mp h 0 i]

theorem stableCochainOfGlobal_closed {q : ℕ} (c : simplicialCochains stableGermClassifyingSimplicialSet q)
    (hc : simplicialCoboundary c=0) : IsStableCocycle (stableCochainOfGlobal c) := by
  refine ⟨?_,?_,?_⟩
  · intro d p p' _ _ h
    unfold stableCochainOfGlobal
    rw [GermBarSimplex.arrows_congr h]
  · intro d p p' hp _ h
    unfold stableCochainOfGlobal
    have he : GermEquivalent p' (GermBarSimplex.stabilize p) :=
      (GermBarSimplex.stabilizes_iff p p').mp h
    rw [GermBarSimplex.arrows_congr he,GermBarSimplex.arrows_stabilize hp]
    have hs : germClassifying_stabilize d ≫ germClassifying_toStable (d+1)=germClassifying_toStable d := by
      have h := colimit.w stableGermDiagram (homOfLE (Nat.le_add_right d 1))
      rwa [Functor.ofSequence_map_homOfLE_succ] at h
    have heq := ConcreteCategory.congr_hom
      (NatTrans.congr_app hs (op ⦋q⦌)) (GermBarSimplex.arrows p)
    exact congrArg c heq.symm
  · intro d p faces hp _ hr
    have hm (i : Fin (q+2)) : GermBarSimplex.arrows (faces i)=
        (germClassifyingSimplicialSet (Fiber d)).δ i (GermBarSimplex.arrows p) := by
      rw [GermBarSimplex.arrows_congr ((GermBarSimplex.restricts_iff _ p _).mp (hr i)),
        GermBarSimplex.arrows_restrict _ hp]
      rfl
    have hf (i : Fin (q+2)) : stableCochainOfGlobal c d (faces i)=
        c (stableGermClassifyingSimplicialSet.δ i
          ((germClassifying_toStable d).app _ (GermBarSimplex.arrows p))) := by
      unfold stableCochainOfGlobal
      rw [hm]
      exact congrArg c (ConcreteCategory.congr_hom
        ((germClassifying_toStable d).naturality (SimplexCategory.δ i).op) _)
    simp_rw [hf]
    exact congrFun hc _

theorem stableCochainDesc_ofGlobal {q : ℕ} (c : simplicialCochains stableGermClassifyingSimplicialSet q)
    (hc : simplicialCoboundary c=0) :
    stableCochainDesc (stableCochainOfGlobal c) (stableCochainOfGlobal_closed c hc)=c := by
  funext a
  obtain ⟨d,b,rfl⟩ := stableGerm_stage_surjective q a
  rw [stableCochainDesc_stage]
  unfold stableCochainStage stableCochainOfGlobal
  exact congrArg (fun b' : ExistingBarSimplex d ⦋q⦌ =>
    c ((germClassifying_toStable d).app _ b')) (GermBarSimplex.arrows_ofArrows (n:=⦋q⦌) b)

end Novikov.PontryaginDef
