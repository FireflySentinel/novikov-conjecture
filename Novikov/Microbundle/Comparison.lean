module

public import Novikov.StableSmoothing.StableGroups
public import Novikov.Microbundle.Kister
public import Novikov.Microbundle.Germ
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

@[expose] public section

noncomputable section

open Set Function Filter Topology CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial MonoidalCategory

namespace Novikov

open Novikov.StableSmoothing Novikov.PontryaginDef

section SurjectiveBar

variable {G Q : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} (p : G ⟶ Q)

theorem app_map_apply {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (g : G.obj n) :
    (p.app m).hom ((G.map θ).hom g) = (Q.map θ).hom ((p.app n).hom g) :=
  ConcreteCategory.congr_hom (p.naturality θ) g

def kernelGroup : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (p.app n).hom.ker
  map {n m} θ := GrpCat.ofHom (((G.map θ).hom.comp (p.app n).hom.ker.subtype).codRestrict
    (p.app m).hom.ker fun x => by
      change (p.app m).hom ((G.map θ).hom x.1) = 1
      rw [app_map_apply, show (p.app n).hom x.1 = 1 from x.2, map_one])
  map_id n := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (G.map_id n) x.1))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x =>
    Subtype.ext (ConcreteCategory.congr_hom (G.map_comp f g) x.1))

def kernelInclusion : kernelGroup p ⟶ G where
  app n := GrpCat.ofHom (p.app n).hom.ker.subtype
  naturality _ _ _ := rfl

theorem subsingleton_homology_of_surjective {X Y : SSet.{0}} (f : X ⟶ Y) (j : ℕ)
    (hf : Surjective (freeHomologyMap f j)) [Subsingleton ((freeSimplicialComplex X).homology j)] :
    Subsingleton ((freeSimplicialComplex Y).homology j) :=
  hf.subsingleton

theorem rationallyAcyclic_of_surjective_map {X Y : SSet.{0}} (f : X ⟶ Y)
    (h0 : Surjective (f.app (op ⦋0⦌))) (hh : ∀ j, Surjective (freeHomologyMap f (j + 1)))
    (hX : RationallyAcyclic X) : RationallyAcyclic Y := by
  refine ⟨?_, fun a b => ?_, fun j => ?_⟩
  · obtain ⟨v⟩ := hX.1
    exact ⟨f.app _ v⟩
  · obtain ⟨a', ha⟩ := h0 a
    obtain ⟨b', hb⟩ := h0 b
    obtain ⟨c, hc⟩ := hX.2.1 a' b'
    let c' : freeSimplicialChain X 1 := c
    refine ⟨freeSimplicialMap f 1 c', ?_⟩
    have hc' : freeSimplicialBoundary X 0 c' = Finsupp.single a' 1 - Finsupp.single b' 1 := by
      rw [freeSimplicialComplex_d] at hc
      exact hc
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary Y 0 (freeSimplicialMap f 1 c') = _
    rw [freeSimplicialMap_boundary, hc']
    refine (map_sub (freeSimplicialMap f 0) _ _).trans ?_
    rw [freeSimplicialMap_single, freeSimplicialMap_single, ha, hb]
  · have := hX.2.2 j
    exact (hh j).subsingleton

def oneBar (H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) (n : SimplexCategoryᵒᵖ) : (groupBar H).obj n :=
  groupTuple fun _ => 1

theorem groupArrow_oneBar (H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) (n : SimplexCategoryᵒᵖ)
    (i j : Fin (n.unop.len + 1)) (h : i ≤ j) : groupArrow (oneBar H n) i j h = 1 := by
  rw [oneBar, groupArrow_tuple, one_mul, inv_one]

theorem map_oneBar (H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (groupBar H).map θ (oneBar H n) = oneBar H m := by
  refine groupBar_ext fun i j h => ?_
  rw [groupArrow_map, groupArrow_oneBar, groupArrow_oneBar, map_one]

theorem groupTwist_oneBar (H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) : groupTwist θ (oneBar H n) = 1 := by
  unfold groupTwist
  rw [groupArrow_oneBar, map_one]

theorem subsingleton_vertex_groupBar (H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}) :
    Subsingleton ((groupBar H) _⦋0⦌) := by
  refine ⟨fun x y => groupBar_ext fun i j h => ?_⟩
  have e : ∀ z : (groupBar H) _⦋0⦌, groupArrow z i j h = 1 := fun z => by
    have hij : i = j := by
      apply Fin.ext
      have h1 : i.val < 1 := i.isLt
      have h2 : j.val < 1 := j.isLt
      omega
    subst hij
    exact groupArrow_self z i
  rw [e x, e y]

theorem rationallyAcyclic_kernelBorel
    (hK : RationallyAcyclic (kernelGroup p ⋙ forget GrpCat)) :
    RationallyAcyclic (borelTotal (rightAction (kernelInclusion p))) := by
  set K := kernelGroup p with hKd
  have hBK (j : ℕ) : Subsingleton ((freeSimplicialComplex (groupBar K)).homology (j + 1)) := by
    have h := (rationallyAcyclic_of_contraction (contraction_borelTotal_leftAction K)).2.2 j
    exact subsingleton_homology_of_surjective (borelTotalProj (leftAction K)) (j + 1)
      (bijective_borelTotalProj (leftAction K) hK (j + 1)).2
  have hEG := rationallyAcyclic_of_contraction (contraction_borelTotal_leftAction G)
  have hv := subsingleton_vertex_groupBar K
  let s : borelTotal (leftAction G) ⟶ borelTotal (rightAction (kernelInclusion p)) :=
    { app := fun n => TypeCat.ofHom fun y => (oneBar K n, y)
      naturality := fun n m θ => by
        apply ConcreteCategory.hom_ext
        intro y
        change (oneBar K m, (borelTotal (leftAction G)).map θ y) =
          ((groupBar K).map θ (oneBar K n), rightAct (kernelInclusion p)
            (groupTwist θ (oneBar K n)) ((borelTotal (leftAction G)).map θ y))
        rw [map_oneBar, groupTwist_oneBar]
        refine Prod.ext rfl ?_
        exact ((rightAction (kernelInclusion p)).one_act m
          ((borelTotal (leftAction G)).map θ y)).symm }
  refine rationallyAcyclic_of_surjective_map s (fun a => ⟨a.2, Prod.ext (Subsingleton.elim _ _) rfl⟩)
    (fun j => ?_) hEG
  have := hBK j
  have : Subsingleton ((freeSimplicialComplex
      (borelTotal (rightAction (kernelInclusion p)))).homology (j + 1)) :=
    (bijective_borelTotalProj (rightAction (kernelInclusion p)) hEG (j + 1)).1.subsingleton
  exact fun y => ⟨0, Subsingleton.elim _ _⟩

def quotientAction : SimplicialAction G where
  space := Q ⋙ forget GrpCat
  act n g q := ((p.app n).hom g * (show Q.obj n from q) : Q.obj n)
  one_act n q := by
    change (p.app n).hom 1 * (show Q.obj n from q) = q
    rw [map_one, one_mul]
  mul_act n g h q := by
    change (p.app n).hom (g * h) * (show Q.obj n from q) =
      (p.app n).hom g * ((p.app n).hom h * (show Q.obj n from q))
    rw [map_mul, mul_assoc]
  map_act {n m} θ g q := by
    change (Q.map θ).hom ((p.app n).hom g * (show Q.obj n from q)) =
      (p.app m).hom ((G.map θ).hom g) * (Q.map θ).hom (show Q.obj n from q)
    rw [map_mul, app_map_apply]

theorem rationallyAcyclic_quotientBorel (hp : ∀ n, Surjective (p.app n).hom)
    (hK : RationallyAcyclic (kernelGroup p ⋙ forget GrpCat)) :
    RationallyAcyclic (borelTotal (quotientAction p)) := by
  have hinj : ∀ n, Function.Injective ((kernelInclusion p).app n).hom := fun n => Subtype.val_injective
  have h1 : RationallyAcyclic (borelTotal (cosetAction (kernelInclusion p))) := by
    refine rationallyAcyclic_of_surjective_map (cosetQuotient (kernelInclusion p)) ?_
      (fun j => (bijective_cosetQuotient (kernelInclusion p) hinj (j + 1)).2)
      (rationallyAcyclic_kernelBorel p hK)
    rintro ⟨y, c⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (cosetPoint (kernelInclusion p) c)
    refine ⟨(oneBar (kernelGroup p) _, totalPoint y g), Prod.ext rfl ?_⟩
    exact hg
  have hrange : ∀ n, ((kernelInclusion p).app n).hom.range = (p.app n).hom.ker := fun n =>
    Subgroup.range_subtype _
  have hwd : ∀ n (a b : G.obj n), QuotientGroup.leftRel ((kernelInclusion p).app n).hom.range a b →
      (p.app n).hom a = (p.app n).hom b := by
    intro n a b h
    have h' := QuotientGroup.leftRel_apply.mp h
    rw [hrange, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h'
    exact h'
  let q : ∀ n, G.obj n ⧸ ((kernelInclusion p).app n).hom.range → Q.obj n := fun n =>
    Quotient.lift (p.app n).hom (hwd n)
  have hq : ∀ n, Bijective (q n) := by
    intro n
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
      refine Quotient.sound (s := QuotientGroup.leftRel _) (QuotientGroup.leftRel_apply.mpr ?_)
      rw [hrange, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact h
    · obtain ⟨a, ha⟩ := hp n y
      exact ⟨Quotient.mk _ a, ha⟩
  let ψ : borelTotal (cosetAction (kernelInclusion p)) ⟶ borelTotal (quotientAction p) :=
    { app := fun n => TypeCat.ofHom fun z => (z.1, q n (cosetPoint (kernelInclusion p) z.2))
      naturality := fun n m θ => by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, c⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective (cosetPoint (kernelInclusion p) c)
        refine Prod.ext rfl ?_
        change (p.app m).hom (groupTwist θ x * (G.map θ).hom a) =
          (p.app m).hom (groupTwist θ x) * (Q.map θ).hom ((p.app n).hom a)
        rw [map_mul, app_map_apply p θ a] }
  refine rationallyAcyclic_of_bijective ψ (fun n => ?_) h1
  constructor
  · intro x y h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 ((hq n).1 h2)
  · rintro ⟨x, y⟩
    obtain ⟨c, hc⟩ := (hq n).2 y
    exact ⟨(x, cosetClass (kernelInclusion p) c), Prod.ext rfl hc⟩

def rightTranslationAction : SimplicialAction Q where
  space := borelTotal (quotientAction p)
  act n r z := (z.1, ((show Q.obj n from z.2) * r⁻¹ : Q.obj n))
  one_act n z := by
    refine Prod.ext rfl ?_
    change (show Q.obj n from z.2) * (1 : Q.obj n)⁻¹ = z.2
    rw [inv_one, mul_one]
  mul_act n a b z := by
    refine Prod.ext rfl ?_
    change (show Q.obj n from z.2) * (a * b)⁻¹ = (show Q.obj n from z.2) * b⁻¹ * a⁻¹
    rw [mul_inv_rev, mul_assoc]
  map_act {n m} θ r z := by
    refine Prod.ext rfl ?_
    change (p.app m).hom (groupTwist θ z.1) *
        (Q.map θ).hom ((show Q.obj n from z.2) * r⁻¹) =
      (p.app m).hom (groupTwist θ z.1) * (Q.map θ).hom (show Q.obj n from z.2) *
        ((Q.map θ).hom r)⁻¹
    rw [map_mul, map_inv, mul_assoc]

theorem bijective_groupBarMap_of_surjective (hp : ∀ n, Surjective (p.app n).hom)
    (hK : RationallyAcyclic (kernelGroup p ⋙ forget GrpCat)) (n : ℕ) :
    Bijective (freeHomologyMap (groupBarMap p) n) := by
  have hZ := rationallyAcyclic_quotientBorel p hp hK
  have hW := bijective_borelTotalProj (rightTranslationAction p) hZ n
  have hEQ := rationallyAcyclic_of_contraction (contraction_borelTotal_leftAction Q)
  have hV := bijective_borelTotalProj (rightAction p) hEQ n
  have htw : ∀ {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (t : (groupBar G).obj a),
      groupTwist θ ((groupBarMap p).app a t) = (p.app b).hom (groupTwist θ t) := by
    intro a b θ t
    unfold groupTwist
    rw [groupArrow_barMap, groupHom_naturality p]
  let χ : borelTotal (rightTranslationAction p) ⟶ borelTotal (rightAction p) :=
    { app := fun a => TypeCat.ofHom fun w =>
        (w.2.1, totalPoint w.1 ((show Q.obj a from w.2.2)⁻¹ : Q.obj a))
      naturality := fun a b θ => by
        apply ConcreteCategory.hom_ext
        rintro ⟨y, x, q⟩
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change ((p.app b).hom (groupTwist θ x) * (Q.map θ).hom (show Q.obj a from q) *
            (groupTwist θ y)⁻¹)⁻¹ =
          groupTwist θ y * (Q.map θ).hom ((show Q.obj a from q)⁻¹) *
            ((p.app b).hom (groupTwist θ x))⁻¹
        rw [mul_inv_rev, mul_inv_rev, inv_inv, map_inv, mul_assoc] }
  have hχ : ∀ a, Bijective (χ.app a) := by
    intro a
    constructor
    · rintro ⟨y, x, q⟩ ⟨y', x', q'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      have h5 : (show Q.obj a from q) = q' := inv_injective h4
      exact Prod.ext h3 (Prod.ext h1 h5)
    · rintro ⟨x, y, s⟩
      refine ⟨(y, x, ((show Q.obj a from s)⁻¹ : Q.obj a)), Prod.ext rfl (Prod.ext rfl ?_)⟩
      exact inv_inv (show Q.obj a from s)
  let σ : groupBar G ⟶ borelTotal (rightTranslationAction p) :=
    { app := fun a => TypeCat.ofHom fun t =>
        ((groupBarMap p).app a t, t, (1 : Q.obj a))
      naturality := fun a b θ => by
        apply ConcreteCategory.hom_ext
        intro t
        have h1 : (groupBarMap p).app b ((groupBar G).map θ t) =
            (groupBar Q).map θ ((groupBarMap p).app a t) :=
          ConcreteCategory.congr_hom ((groupBarMap p).naturality θ) t
        refine Prod.ext h1 (Prod.ext rfl ?_)
        change (1 : Q.obj b) = (p.app b).hom (groupTwist θ t) * (Q.map θ).hom 1 *
          (groupTwist θ ((groupBarMap p).app a t))⁻¹
        rw [htw, map_one, mul_one, mul_inv_cancel] }
  have hσ : Bijective (freeHomologyMap σ n) := by
    have h₁ : σ ≫ χ ≫ borelTotalProj (rightAction p) = 𝟙 (groupBar G) := rfl
    have hχh : Bijective (freeHomologyMap χ n) := by
      have : ∀ a, IsIso (χ.app a) := fun a => (isIso_iff_bijective _).mpr (hχ a)
      have : IsIso χ := NatIso.isIso_of_isIso_app χ
      refine bijective_iff_has_inverse.mpr ⟨freeHomologyMap (inv χ) n, fun x => ?_, fun x => ?_⟩
      · rw [← freeHomologyMap_comp_apply, IsIso.hom_inv_id, freeHomologyMap_id_apply]
      · rw [← freeHomologyMap_comp_apply, IsIso.inv_hom_id, freeHomologyMap_id_apply]
    have hcomp : (freeHomologyMap (borelTotalProj (rightAction p)) n ∘ freeHomologyMap χ n) ∘
        freeHomologyMap σ n = id := by
      funext x
      have h := freeHomologyMap_id_apply (groupBar G) n x
      rw [← h₁, freeHomologyMap_comp_apply, freeHomologyMap_comp_apply] at h
      exact h
    exact (Function.Bijective.of_comp_iff' (hV.comp hχh) _).mp (hcomp ▸ Function.bijective_id)
  have h₃ : groupBarMap p = σ ≫ borelTotalProj (rightTranslationAction p) := rfl
  have h : ⇑(freeHomologyMap (groupBarMap p) n) =
      freeHomologyMap (borelTotalProj (rightTranslationAction p)) n ∘ freeHomologyMap σ n := by
    funext x
    rw [h₃, freeHomologyMap_comp_apply]
    rfl
  rw [h]
  exact hW.comp hσ

theorem injective_groupBarMap (hp : ∀ n, Function.Injective (p.app n).hom) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((groupBarMap p).app n) := by
  intro x y h
  refine groupBar_ext fun i j hij => hp n ?_
  exact congrArg (fun z => groupArrow z i j hij) h

end SurjectiveBar

section Colimit

theorem injective_freeSimplicialMap {S T : SSet.{0}} (f : S ⟶ T)
    (hf : ∀ n, Function.Injective (f.app n)) (n : ℕ) : Function.Injective (freeSimplicialMap f n) := by
  intro a b h
  rw [freeSimplicialMap_eq_mapDomain, freeSimplicialMap_eq_mapDomain] at h
  exact Finsupp.mapDomain_injective (hf _) h

variable {X : ℕ → SSet.{0}} (s : ∀ d, X d ⟶ X (d + 1))

def colimitStage (d : ℕ) : X d ⟶ colimit (Functor.ofSequence s) :=
  colimit.ι (Functor.ofSequence s) d

def stageMap (d e : ℕ) (h : d ≤ e) : X d ⟶ X e :=
  (Functor.ofSequence s).map (homOfLE h)

theorem stageMap_ι (d e : ℕ) (h : d ≤ e) :
    stageMap s d e h ≫ colimitStage s e = colimitStage s d :=
  colimit.w (Functor.ofSequence s) (homOfLE h)

theorem injective_stageMap (hs : ∀ d n, Function.Injective ((s d).app n)) (d e : ℕ) (h : d ≤ e)
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((stageMap s d e h).app n) := by
  induction h with
  | refl =>
    have e0 : stageMap s d d le_rfl = 𝟙 _ := (Functor.ofSequence s).map_id d
    rw [e0]
    exact Function.injective_id
  | @step m hm ih =>
    have e1 : stageMap s d (m + 1) (Nat.le_succ_of_le hm) = stageMap s d m hm ≫ s m := by
      have h := (Functor.ofSequence s).map_comp (homOfLE hm) (homOfLE (Nat.le_succ m))
      rw [Functor.ofSequence_map_homOfLE_succ] at h
      exact h
    change Function.Injective ((stageMap s d (m + 1) (Nat.le_succ_of_le hm)).app n)
    rw [e1]
    exact (hs m n).comp ih

theorem injective_colimit_ι (hs : ∀ d n, Function.Injective ((s d).app n)) (d : ℕ)
    (n : SimplexCategoryᵒᵖ) : Function.Injective ((colimitStage s d).app n) := by
  intro a b h
  have hc := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj n)
    (colimit.isColimit (Functor.ofSequence s))
  obtain ⟨e, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc (i := d) a b).mp h
  exact injective_stageMap s hs d e f.le n hf

theorem exists_stage_chain (n : ℕ) (c : freeSimplicialChain (colimit (Functor.ofSequence s)) n) :
    ∃ d, ∀ e, d ≤ e → ∃ c' : freeSimplicialChain (X e) n,
      freeSimplicialMap (colimitStage s e) n c' = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, fun e _ => ⟨0, map_zero _⟩⟩
  | add a b ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨d', hd'⟩ := hb
    refine ⟨max d d', fun e he => ?_⟩
    obtain ⟨a', ha'⟩ := hd e ((le_max_left _ _).trans he)
    obtain ⟨b', hb'⟩ := hd' e ((le_max_right _ _).trans he)
    refine ⟨a' + b', (map_add (freeSimplicialMap _ n) a' b').trans ?_⟩
    rw [ha', hb']
  | single x r =>
    have hc := isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋n⦌))
      (colimit.isColimit (Functor.ofSequence s))
    obtain ⟨d, y, hy⟩ := Types.jointly_surjective_of_isColimit hc x
    refine ⟨d, fun e he => ⟨Finsupp.single ((stageMap s d e he).app _ y) r, ?_⟩⟩
    have h : (colimitStage s e).app _ ((stageMap s d e he).app _ y) = x := by
      rw [← hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (stageMap_ι s d e he) (op ⦋n⦌)) y
    rw [freeSimplicialMap_single, h]

theorem exists_stage_class (hs : ∀ d n, Function.Injective ((s d).app n)) (n : ℕ)
    (x : (freeSimplicialComplex (colimit (Functor.ofSequence s))).homology n) :
    ∃ d, ∀ e, d ≤ e → ∃ y : (freeSimplicialComplex (X e)).homology n,
      freeHomologyMap (colimitStage s e) n y = x := by
  obtain ⟨z, rfl⟩ := chainClass_surjective _ n x
  obtain ⟨d, hd⟩ := exists_stage_chain s n z.1
  refine ⟨d, fun e he => ?_⟩
  obtain ⟨c, hc⟩ := hd e he
  have hcy : (chainDegreeShortComplex (freeSimplicialComplex (X e)) n).g.hom c = 0 := by
    apply injective_freeSimplicialMap (colimitStage s e)
      (injective_colimit_ι s hs e) (n - 1)
    refine Eq.trans ?_ (map_zero (freeSimplicialMap (colimitStage s e) (n - 1))).symm
    have h := ConcreteCategory.congr_hom
      ((freeSimplicialComplexMap (colimitStage s e)).comm n (n - 1)) c
    change (freeSimplicialComplex _).d n (n - 1) (freeSimplicialMap _ n c) =
      freeSimplicialMap _ (n - 1) ((freeSimplicialComplex (X e)).d n (n - 1) c) at h
    change freeSimplicialMap _ (n - 1) ((freeSimplicialComplex (X e)).d n (n - 1) c) = 0
    rw [← h, hc]
    exact z.2
  refine ⟨chainClass _ n ⟨c, hcy⟩, ?_⟩
  rw [← simplicialCycleMap_class]
  congr 1
  exact Subtype.ext hc

theorem bijective_freeHomologyMap_colimit {Y : ℕ → SSet.{0}} (t : ∀ d, Y d ⟶ Y (d + 1))
    (hs : ∀ d n, Function.Injective ((s d).app n)) (ht : ∀ d n, Function.Injective ((t d).app n))
    (φ : ∀ d, X d ⟶ Y d) (Φ : colimit (Functor.ofSequence s) ⟶ colimit (Functor.ofSequence t))
    (hΦ : ∀ d, colimitStage s d ≫ Φ =
      φ d ≫ colimitStage t d)
    (n : ℕ) (hφ : ∀ d k, Bijective (freeHomologyMap (φ d) k)) :
    Bijective (freeHomologyMap Φ n) := by
  have hcomp (d : ℕ) (y : (freeSimplicialComplex (X d)).homology n) :
      freeHomologyMap Φ n (freeHomologyMap (colimitStage s d) n y) =
        freeHomologyMap (colimitStage t d) n (freeHomologyMap (φ d) n y) := by
    rw [← freeHomologyMap_comp_apply, hΦ, freeHomologyMap_comp_apply]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨d, hd⟩ := exists_stage_class s hs n x
    obtain ⟨y, hy⟩ := hd d le_rfl
    obtain ⟨z, hz⟩ := chainClass_surjective _ n (freeHomologyMap (φ d) n y)
    have h0 : freeHomologyMap (colimitStage t d) n (chainClass _ n z) = 0 := by
      rw [hz, ← hcomp, hy, hx]
    rw [← simplicialCycleMap_class, chainClass_zero_iff_boundary] at h0
    obtain ⟨b, hb⟩ := h0
    obtain ⟨e₀, he₀⟩ := exists_stage_chain t (n + 1) b
    set e := max d e₀ with he
    have hde : d ≤ e := le_max_left _ _
    obtain ⟨b', hb'⟩ := he₀ e (le_max_right _ _)
    have hsq : φ e = φ e := rfl
    have hsq' : stageMap s d e hde ≫ φ e = φ d ≫ stageMap t d e hde := by
      apply NatTrans.ext
      funext k
      apply ConcreteCategory.hom_ext
      intro w
      apply injective_colimit_ι t ht e k
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (hΦ e) k)
        ((stageMap s d e hde).app k w)
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (stageMap_ι s d e hde) k) w
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app (hΦ d) k) w
      have h4 := ConcreteCategory.congr_hom (NatTrans.congr_app (stageMap_ι t d e hde) k)
        ((φ d).app k w)
      change Φ.app k ((colimitStage s e).app k
        ((stageMap s d e hde).app k w)) = (colimitStage t e).app k
        ((φ e).app k ((stageMap s d e hde).app k w)) at h1
      change (colimitStage s e).app k ((stageMap s d e hde).app k w) =
        (colimitStage s d).app k w at h2
      change Φ.app k ((colimitStage s d).app k w) =
        (colimitStage t d).app k ((φ d).app k w) at h3
      change (colimitStage t e).app k
        ((stageMap t d e hde).app k ((φ d).app k w)) =
          (colimitStage t d).app k ((φ d).app k w) at h4
      change (colimitStage t e).app k
        ((φ e).app k ((stageMap s d e hde).app k w)) = (colimitStage t e).app k
          ((stageMap t d e hde).app k ((φ d).app k w))
      rw [← h1, h2, h3, h4]
    have hbd : freeHomologyMap (stageMap t d e hde) n (chainClass _ n z) = 0 := by
      rw [← simplicialCycleMap_class, chainClass_zero_iff_boundary]
      let z1 : freeSimplicialChain (Y d) n := z.1
      change ∃ c, _
      refine ⟨b', ?_⟩
      change _ = freeSimplicialMap (stageMap t d e hde) n z1
      apply injective_freeSimplicialMap (colimitStage t e)
        (injective_colimit_ι t ht e) n
      have h := ConcreteCategory.congr_hom
        ((freeSimplicialComplexMap (colimitStage t e)).comm (n + 1) n) b'
      change (freeSimplicialComplex _).d (n + 1) n (freeSimplicialMap _ (n + 1) b') =
        freeSimplicialMap _ n ((freeSimplicialComplex (Y e)).d (n + 1) n b') at h
      change freeSimplicialMap _ n ((freeSimplicialComplex (Y e)).d (n + 1) n b') =
        freeSimplicialMap _ n (freeSimplicialMap (stageMap t d e hde) n z1)
      rw [← h, hb']
      refine (show _ = freeSimplicialMap (colimitStage t d) n z1 from hb).trans ?_
      have h5 : freeSimplicialMap (stageMap t d e hde ≫ colimitStage t e) n
          z1 = freeSimplicialMap (colimitStage t e) n
            (freeSimplicialMap (stageMap t d e hde) n z1) := by
        rw [freeSimplicialMap_eq_mapDomain, freeSimplicialMap_eq_mapDomain,
          freeSimplicialMap_eq_mapDomain, ← Finsupp.mapDomain_comp]
        rfl
      rw [stageMap_ι] at h5
      exact h5
    have hpush : freeHomologyMap (φ e) n (freeHomologyMap (stageMap s d e hde) n y) = 0 := by
      rw [← freeHomologyMap_comp_apply, hsq', freeHomologyMap_comp_apply, ← hz, hbd]
    have h6 : freeHomologyMap (stageMap s d e hde) n y = 0 :=
      (hφ e n).1 (hpush.trans (map_zero _).symm)
    rw [← hy, ← stageMap_ι s d e hde, freeHomologyMap_comp_apply, h6, map_zero]
  · intro w
    obtain ⟨d, hd⟩ := exists_stage_class t ht n w
    obtain ⟨y, hy⟩ := hd d le_rfl
    obtain ⟨x, hx⟩ := (hφ d n).2 y
    exact ⟨freeHomologyMap (colimitStage s d) n x, by rw [hcomp, hx, hy]⟩

end Colimit

section Topological

variable (d : ℕ)

def topGroup : SimplexCategoryᵒᵖ ⥤ GrpCat.{0} where
  obj n := GrpCat.of (FiberHomeomorphism (SimplexWeight n.unop) (Fin d → ℝ))
  map f := GrpCat.ofHom (FiberHomeomorphism.changeBase (simplexWeightsMap f.unop))
  map_id n := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularFiberHomeomorphisms (Fin d → ℝ)).map_id n))
  map_comp f g := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularFiberHomeomorphisms (Fin d → ℝ)).map_comp f g))

def topToGerm : topGroup d ⟶ germGroup d where
  app n := GrpCat.ofHom (FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) (Fin d → ℝ))
  naturality _ _ f := GrpCat.hom_ext (congrArg MonCat.Hom.hom
    ((singularFiberHomeomorphisms_toGerms (Fin d → ℝ)).naturality f))

theorem injective_realStabilize {X : Type} [TopologicalSpace X] :
    Function.Injective (FiberHomeomorphism.realStabilize (X := X) d) := by
  intro e e' h
  refine Subtype.ext (Homeomorph.ext fun z => ?_)
  have h1 := congrArg (fun g => g.val (z.1, Fin.snoc (α := fun _ => ℝ) z.2 0)) h
  change FiberHomeomorphism.realFiberStabilization e (z.1, Fin.snoc (α := fun _ => ℝ) z.2 0) =
    FiberHomeomorphism.realFiberStabilization e' (z.1, Fin.snoc (α := fun _ => ℝ) z.2 0) at h1
  rw [FiberHomeomorphism.realFiberStabilization_apply,
    FiberHomeomorphism.realFiberStabilization_apply] at h1
  simp only [Fin.init_snoc, Fin.snoc_last, Prod.mk.injEq] at h1
  have h2 := congrArg (Fin.init (α := fun _ => ℝ)) h1.2
  rw [Fin.init_snoc, Fin.init_snoc] at h2
  refine Prod.ext ?_ h2
  rw [FiberHomeomorphism.fst_apply, FiberHomeomorphism.fst_apply]

theorem surjective_topToGerm (n : SimplexCategoryᵒᵖ) : Surjective ((topToGerm d).app n).hom := by
  intro q
  change FiberGerm (SimplexWeight n.unop) (Fin d → ℝ) at q
  induction q using Quotient.inductionOn with | _ e =>
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ
    (X := SimplexWeight n.unop)) (isCompact_singleton (x := (0 : Fin d → ℝ)))
    e.coordinates.open_source (fun z hz => by
      obtain ⟨x, y⟩ := z
      rw [mem_prod, mem_singleton_iff] at hz
      have hy : y = 0 := hz.2
      rw [hy]; exact e.zero_mem x)
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hv.mem_nhds (h0v (mem_singleton (0 : Fin d → ℝ))))
  have hsrc : ∀ x (y : Fin d → ℝ), ‖y‖ ≤ δ → (x, y) ∈ e.coordinates.source := fun x y hy =>
    huv ⟨hu (mem_univ x), hball (mem_closedBall_zero_iff.mpr hy)⟩
  let ρf : ℝ → ℝ := fun s => if s ≤ δ / 2 then s else δ - δ ^ 2 / (4 * max s (δ / 2))
  have hρ0 : ρf 0 = 0 := ite_eq_left (by positivity)
  have hmax : ∀ s : ℝ, 0 < 4 * max s (δ / 2) := fun s => by
    have : 0 < max s (δ / 2) := lt_max_of_lt_right (by positivity)
    positivity
  have hρhalf : δ - δ ^ 2 / (4 * (δ / 2)) = δ / 2 := by
    have := hδ.ne'
    field_simp
    ring
  have hρc : Continuous ρf := by
    refine Continuous.if_le continuous_id (continuous_const.sub (continuous_const.div
      (continuous_const.mul (continuous_id.max continuous_const)) fun s => (hmax s).ne'))
      continuous_id continuous_const fun s hs => ?_
    have h1 : s = δ / 2 := hs
    change s = δ - δ ^ 2 / (4 * max s (δ / 2))
    rw [h1, max_self, hρhalf]
  have hρbig : ∀ s, δ / 2 < s → ρf s = δ - δ ^ 2 / (4 * s) := fun s hs => by
    simp only [ρf, ite_eq_right (not_le.mpr hs), max_eq_left hs.le]
  have hfrac : ∀ s, δ / 2 < s → δ ^ 2 / (4 * s) < δ / 2 := fun s hs => by
    have hs0 : 0 < s := lt_trans (by positivity) hs
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hρlt : ∀ s, ρf s < δ := fun s => by
    by_cases hs : s ≤ δ / 2
    · simp only [ρf, ite_eq_left hs]; linarith
    rw [hρbig s (not_le.mp hs)]
    have hs0 : 0 < s := lt_trans (by positivity) (not_le.mp hs)
    have : 0 < δ ^ 2 / (4 * s) := by positivity
    linarith
  have hρmono : ∀ s s', 0 ≤ s → s < s' → ρf s < ρf s' := by
    intro s s' hs hss
    by_cases h' : s' ≤ δ / 2
    · simp only [ρf, ite_eq_left h', ite_eq_left (hss.le.trans h')]; exact hss
    have h'' := not_le.mp h'
    rw [hρbig s' h'']
    by_cases h : s ≤ δ / 2
    · have := hfrac s' h''
      simp only [ρf, ite_eq_left h]
      linarith
    have h1 := not_le.mp h
    have hs0 : 0 < s := lt_trans (by positivity) h1
    rw [hρbig s h1]
    have h2 : δ ^ 2 / (4 * s') < δ ^ 2 / (4 * s) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    linarith
  have hρnn : ∀ s, 0 ≤ s → 0 ≤ ρf s := fun s hs => by
    rcases hs.lt_or_eq with h | rfl
    · exact hρ0 ▸ (hρmono 0 s le_rfl h).le
    · exact hρ0.ge
  let ρ : (Fin d → ℝ) → (Fin d → ℝ) := Kister.radial ρf
  have hρs : Continuous ρ := Kister.continuous_radial (Q := Fin d → ℝ) (ρ := fun _ => ρf)
    (hρc.comp continuous_snd) (fun _ => hρ0) continuous_id
  have hρi : Function.Injective ρ := Kister.injective_radial hρ0 hρmono
  have hρb : ∀ y, ‖ρ y‖ ≤ δ := fun y => by
    rw [Kister.norm_radial hρ0 hρnn]; exact (hρlt _).le
  have hρz : ρ 0 = 0 := by simp [ρ, Kister.radial]
  have hρid : ∀ y : Fin d → ℝ, ‖y‖ ≤ δ / 2 → ρ y = y := fun y hy =>
    Kister.radial_of_eq (ite_eq_left hy)
  let gf : SimplexWeight n.unop × (Fin d → ℝ) → (Fin d → ℝ) :=
    fun w => (e.coordinates (w.1, ρ w.2)).2
  have hgc : Continuous gf := by
    refine continuous_snd.comp (e.coordinates.continuousOn.comp_continuous
      (continuous_fst.prodMk (hρs.comp continuous_snd)) fun w => ?_)
    exact hsrc _ _ (hρb _)
  have hgi : ∀ x, Function.Injective fun y => gf (x, y) := by
    intro x y y' h
    have h1 : e.coordinates (x, ρ y) = e.coordinates (x, ρ y') := by
      refine Prod.ext ?_ h
      rw [e.projection_eq _ (hsrc _ _ (hρb _)), e.projection_eq _ (hsrc _ _ (hρb _))]
    exact hρi (congrArg Prod.snd (e.coordinates.injOn (hsrc _ _ (hρb _)) (hsrc _ _ (hρb _)) h1))
  have hg0 : ∀ x, gf (x, 0) = 0 := fun x => by
    change (e.coordinates (x, ρ 0)).2 = 0
    rw [hρz, e.zero_apply]
  let G : C(SimplexWeight n.unop, C(Fin d → ℝ, Fin d → ℝ)) := ContinuousMap.curry ⟨gf, hgc⟩
  let g : SimplexWeight n.unop → Kister.Embeddings d := fun x => ⟨G x, hgi x, hg0 x⟩
  have hgs : Continuous g := G.continuous.subtype_mk _
  obtain ⟨Φ, hΦc, hΦb, hΦ0, hΦg⟩ := Kister.exists_extension d
  let H : SimplexWeight n.unop × (Fin d → ℝ) → SimplexWeight n.unop × (Fin d → ℝ) :=
    fun z => (z.1, Φ (g z.1, z.2))
  have hHc : Continuous H := continuous_fst.prodMk
    (hΦc.comp ((hgs.comp continuous_fst).prodMk continuous_snd))
  have hHb : Bijective H := by
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h1] at h2
      exact Prod.ext h1 ((hΦb (g a.1)).1 h2)
    · obtain ⟨y, hy⟩ := (hΦb (g b.1)).2 b.2
      exact ⟨(b.1, y), Prod.ext rfl hy⟩
  have hHo : IsOpenMap H := fun O hO =>
    TopologicalMicrobundle.isOpen_image_of_fiber_injective hO hHc.continuousOn (fun _ _ => rfl)
      hHb.1.injOn
  let h : (SimplexWeight n.unop × (Fin d → ℝ)) ≃ₜ (SimplexWeight n.unop × (Fin d → ℝ)) :=
    (Equiv.ofBijective H hHb).toHomeomorphOfContinuousOpen hHc hHo
  refine ⟨⟨h, fun _ => rfl, fun x => Prod.ext rfl (hΦ0 (g x))⟩, ?_⟩
  refine (FiberGerm.mk_eq_iff _ _).mpr ?_
  change H =ᶠ[𝓝ˢ (univ ×ˢ ({0} : Set (Fin d → ℝ)))] e.coordinates
  refine eventually_nhdsSet_iff_forall.mpr ?_
  rintro ⟨x₀, y₀⟩ ⟨-, hy₀⟩
  rw [mem_singleton_iff] at hy₀
  change y₀ = 0 at hy₀
  subst hy₀
  have h1 : ∀ᶠ w in 𝓝 (x₀, (0 : Fin d → ℝ)), Φ (g w.1, w.2) = (g w.1).1 w.2 := by
    have hc : ContinuousAt (fun w : SimplexWeight n.unop × (Fin d → ℝ) => (g w.1, w.2))
        (x₀, 0) := ((hgs.comp continuous_fst).prodMk continuous_snd).continuousAt
    exact hc.eventually (hΦg (g x₀))
  have h2 : ∀ᶠ w : SimplexWeight n.unop × (Fin d → ℝ) in 𝓝 (x₀, 0), ‖w.2‖ < δ / 2 := by
    refine continuous_snd.norm.continuousAt.eventually_lt_const ?_
    change ‖(0 : Fin d → ℝ)‖ < δ / 2
    rw [norm_zero]; positivity
  filter_upwards [h1, h2] with w hw1 hw2
  have hs : (w.1, w.2) ∈ e.coordinates.source := hsrc _ _ (by linarith)
  refine Prod.ext (e.projection_eq _ hs).symm ?_
  change Φ (g w.1, w.2) = (e.coordinates (w.1, w.2)).2
  rw [hw1]
  change (e.coordinates (w.1, ρ w.2)).2 = _
  rw [hρid _ hw2.le]

section Scale

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem exists_radius_of_germ_one (e : FiberHomeomorphism X (Fin d → ℝ))
    (he : FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x (y : Fin d → ℝ), ‖y‖ < δ → e.val (x, y) = (x, y) := by
  have h : ∀ᶠ z in 𝓝ˢ (univ ×ˢ ({0} : Set (Fin d → ℝ))), e.val z = z :=
    (FiberGerm.mk_eq_iff _ _).mp he
  obtain ⟨O, hO, hsub, heq⟩ : ∃ O : Set (X × (Fin d → ℝ)), IsOpen O ∧
      univ ×ˢ ({0} : Set (Fin d → ℝ)) ⊆ O ∧ ∀ z ∈ O, e.val z = z := by
    obtain ⟨O, hO, hsub, hOe⟩ := mem_nhdsSet_iff_exists.mp h
    exact ⟨O, hO, hsub, fun z hz => hOe hz⟩
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := X))
    (isCompact_singleton (x := (0 : Fin d → ℝ))) hO hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton _))
  exact ⟨δ, hδ, fun x y hy => heq _ (huv ⟨hu (mem_univ x), hball (mem_ball_zero_iff.mpr hy)⟩)⟩

def scaleFun (e : FiberHomeomorphism X (Fin d → ℝ)) (τ : C(X, ℝ)) (z : X × (Fin d → ℝ)) :
    X × (Fin d → ℝ) :=
  (z.1, if τ z.1 = 0 then z.2 else (τ z.1)⁻¹ • (e.val (z.1, τ z.1 • z.2)).2)

theorem continuous_scaleFun (e : FiberHomeomorphism X (Fin d → ℝ))
    (he : FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e = 1) (τ : C(X, ℝ)) :
    Continuous (scaleFun d e τ) := by
  obtain ⟨δ, hδ, hid⟩ := exists_radius_of_germ_one d e he
  refine continuous_fst.prodMk (continuous_iff_continuousAt.mpr fun z₀ => ?_)
  have hτ : Continuous fun z : X × (Fin d → ℝ) => τ z.1 := τ.continuous.comp continuous_fst
  by_cases h : τ z₀.1 = 0
  · have hn : ∀ᶠ z : X × (Fin d → ℝ) in 𝓝 z₀, ‖τ z.1 • z.2‖ < δ := by
      refine (hτ.smul continuous_snd).norm.continuousAt.eventually_lt_const ?_
      change ‖τ z₀.1 • z₀.2‖ < δ
      rw [h, zero_smul, norm_zero]; exact hδ
    refine continuous_snd.continuousAt.congr (Filter.Eventually.mono hn fun z hz => ?_)
    change z.2 = if τ z.1 = 0 then z.2 else (τ z.1)⁻¹ • (e.val (z.1, τ z.1 • z.2)).2
    split_ifs with h0
    · rfl
    rw [hid _ _ hz, inv_smul_smul₀ h0]
  · have hc : ContinuousAt (fun z : X × (Fin d → ℝ) =>
        (τ z.1)⁻¹ • (e.val (z.1, τ z.1 • z.2)).2) z₀ :=
      (hτ.continuousAt.inv₀ h).smul (continuous_snd.comp (e.val.continuous.comp
        (continuous_fst.prodMk (hτ.smul continuous_snd)))).continuousAt
    refine hc.congr (Filter.Eventually.mono (hτ.continuousAt.eventually_ne h) fun z hz => ?_)
    exact (ite_eq_right hz).symm

omit [CompactSpace X] in
theorem scaleFun_scaleFun (e e' : FiberHomeomorphism X (Fin d → ℝ)) (τ : C(X, ℝ))
    (h : ∀ z, e.val (e'.val z) = z) (z : X × (Fin d → ℝ)) :
    scaleFun d e τ (scaleFun d e' τ z) = z := by
  refine Prod.ext rfl ?_
  by_cases h0 : τ z.1 = 0
  · change (if τ z.1 = 0 then (scaleFun d e' τ z).2 else _) = z.2
    rw [ite_eq_left h0]
    exact ite_eq_left h0
  change (if τ z.1 = 0 then _ else (τ z.1)⁻¹ • (e.val (z.1, τ z.1 • (scaleFun d e' τ z).2)).2) =
    z.2
  rw [ite_eq_right h0]
  have e1 : (z.1, τ z.1 • (scaleFun d e' τ z).2) = e'.val (z.1, τ z.1 • z.2) := by
    refine Prod.ext (FiberHomeomorphism.fst_apply e' (z.1, τ z.1 • z.2)).symm ?_
    change τ z.1 • (if τ z.1 = 0 then z.2 else (τ z.1)⁻¹ • (e'.val (z.1, τ z.1 • z.2)).2) = _
    rw [ite_eq_right h0, smul_inv_smul₀ h0]
  rw [e1, h, inv_smul_smul₀ h0]

omit [CompactSpace X] in
theorem germ_inv_eq_one (e : FiberHomeomorphism X (Fin d → ℝ))
    (he : FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e = 1) :
    FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e⁻¹ = 1 := by
  rw [map_inv, he, inv_one]

def scaleHomeomorph (e : FiberHomeomorphism X (Fin d → ℝ))
    (he : FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e = 1) (τ : C(X, ℝ)) :
    FiberHomeomorphism X (Fin d → ℝ) :=
  ⟨{ toFun := scaleFun d e τ
     invFun := scaleFun d e⁻¹ τ
     left_inv := scaleFun_scaleFun d e⁻¹ e τ fun z => e.val.symm_apply_apply z
     right_inv := scaleFun_scaleFun d e e⁻¹ τ fun z => e.val.apply_symm_apply z
     continuous_toFun := continuous_scaleFun d e he τ
     continuous_invFun := continuous_scaleFun d e⁻¹ (germ_inv_eq_one d e he) τ },
    fun _ => rfl, fun x => by
      refine Prod.ext rfl ?_
      change (if τ x = 0 then (0 : Fin d → ℝ) else (τ x)⁻¹ • (e.val (x, τ x • 0)).2) = 0
      split_ifs
      · rfl
      rw [smul_zero, FiberHomeomorphism.zero_apply e]
      exact smul_zero _⟩

theorem germ_scaleHomeomorph (e : FiberHomeomorphism X (Fin d → ℝ))
    (he : FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) e = 1) (τ : C(X, ℝ))
    (hτ : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1) :
    FiberGerm.fromFiberHomeomorphism X (Fin d → ℝ) (scaleHomeomorph d e he τ) = 1 := by
  obtain ⟨δ, hδ, hid⟩ := exists_radius_of_germ_one d e he
  refine (FiberGerm.mk_eq_iff _ _).mpr ?_
  change scaleFun d e τ =ᶠ[𝓝ˢ (univ ×ˢ ({0} : Set (Fin d → ℝ)))] id
  have ho : IsOpen (Set.ofPred fun z : X × (Fin d → ℝ) => ‖z.2‖ < δ) :=
    isOpen_lt continuous_snd.norm continuous_const
  refine Filter.Eventually.mono (ho.mem_nhdsSet.mpr fun z hz => ?_) fun z hz => ?_
  · obtain ⟨-, h⟩ := hz
    rw [mem_singleton_iff] at h
    change ‖z.2‖ < δ
    rw [h, norm_zero]; exact hδ
  refine Prod.ext rfl ?_
  change (if τ z.1 = 0 then z.2 else (τ z.1)⁻¹ • (e.val (z.1, τ z.1 • z.2)).2) = z.2
  split_ifs with h0
  · rfl
  have h1 : ‖τ z.1 • z.2‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (hτ _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hτ _).2).trans_lt hz
  rw [hid _ _ h1, inv_smul_smul₀ h0]

end Scale

def vertexWeight {n : ℕ} (t : Fin (n + 1) → Fin 2) :
    C(SimplexWeight ⦋n⦌, ℝ) :=
  ⟨fun x => ∑ i, if t i = 1 then x.weights i else 0, by
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    exacts [Convexity.StdSimplex.continuous_weights_apply ℝ i, continuous_const]⟩

theorem vertexWeight_mem {n : ℕ} (t : Fin (n + 1) → Fin 2) (x : SimplexWeight ⦋n⦌) :
    0 ≤ vertexWeight t x ∧ vertexWeight t x ≤ 1 := by
  have h1 : ∑ i : Fin (n + 1), x.weights i = 1 := by
    have h := x.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  change 0 ≤ (∑ i, if t i = 1 then x.weights i else 0) ∧
    (∑ i, if t i = 1 then x.weights i else 0) ≤ 1
  refine ⟨Finset.sum_nonneg fun i _ => ?_, (Finset.sum_le_sum fun i _ => ?_).trans h1.le⟩
  · split_ifs
    exacts [x.weights_nonneg i, le_rfl]
  · split_ifs
    exacts [le_rfl, x.weights_nonneg i]

theorem vertexWeight_map {n m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (t : Fin (n + 1) → Fin 2)
    (y : SimplexWeight ⦋m⦌) :
    vertexWeight t (simplexWeightsMap a y) = vertexWeight (fun j => t (a.toOrderHom j)) y := by
  have key : ∀ (k : ℕ) (s : Fin (k + 1) → Fin 2) (x : SimplexWeight ⦋k⦌),
      vertexWeight s x = x.weights.sum fun i r => if s i = 1 then r else 0 := fun k s x =>
    (Finsupp.sum_fintype x.weights (fun i r => if s i = 1 then r else 0)
      fun i => ite_self 0).symm
  rw [key, key]
  change (Finsupp.mapDomain a.toOrderHom y.weights).sum _ = _
  refine Finsupp.sum_mapDomain_index (fun i => ite_self 0) fun i r r' => ?_
  split_ifs
  exacts [rfl, (add_zero 0).symm]

def scaleKernel (n : SimplexCategoryᵒᵖ) (h : (kernelGroup (topToGerm d)).obj n)
    (t : Fin (n.unop.len + 1) → Fin 2) : (kernelGroup (topToGerm d)).obj n :=
  ⟨scaleHomeomorph d (show FiberHomeomorphism (SimplexWeight n.unop) (Fin d → ℝ) from h.1) h.2
    (vertexWeight t), germ_scaleHomeomorph d _ h.2 _ (vertexWeight_mem t)⟩

theorem contraction_kernelGroup_topToGerm :
    SimplicialContraction (kernelGroup (topToGerm d) ⋙ forget GrpCat) := by
  let K := kernelGroup (topToGerm d)
  let v : (K ⋙ forget GrpCat) _⦋0⦌ := (1 : K.obj (op ⦋0⦌))
  have hv : ∀ n : SimplexCategoryᵒᵖ,
      (K ⋙ forget GrpCat).map (SimplexCategory.const n.unop ⦋0⦌ 0).op v = (1 : K.obj n) :=
    fun n => map_one (K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op).hom
  let H : (K ⋙ forget GrpCat) ⊗ Δ[1] ⟶ (K ⋙ forget GrpCat) :=
    { app := fun n => TypeCat.ofHom fun z =>
        scaleKernel d n z.1 (SSet.stdSimplex.asOrderHom z.2)
      naturality := fun n m a => by
        apply ConcreteCategory.hom_ext
        rintro ⟨h, t⟩
        refine Subtype.ext (Subtype.ext (Homeomorph.ext fun z => Prod.ext rfl ?_))
        have e := vertexWeight_map a.unop (SSet.stdSimplex.asOrderHom t) z.1
        change (if vertexWeight (fun j => SSet.stdSimplex.asOrderHom t (a.unop.toOrderHom j))
            z.1 = 0 then z.2 else _) =
          (if vertexWeight (SSet.stdSimplex.asOrderHom t) (simplexWeightsMap a.unop z.1) = 0
            then z.2 else _)
        rw [e]
        rfl }
  have h0 : ∀ (n : SimplexCategoryᵒᵖ) (h : K.obj n),
      scaleKernel d n h (fun _ => 0) = 1 := by
    intro n h
    refine Subtype.ext (Subtype.ext (Homeomorph.ext fun z => Prod.ext rfl ?_))
    have e : vertexWeight (n := n.unop.len) (fun _ => (0 : Fin 2)) z.1 = 0 := by
      change (∑ i : Fin (n.unop.len + 1), if (0 : Fin 2) = 1 then z.1.weights i else 0) = 0
      simp
    exact ite_eq_left e
  have h1 : ∀ (n : SimplexCategoryᵒᵖ) (h : K.obj n),
      scaleKernel d n h (fun _ => 1) = h := by
    intro n h
    refine Subtype.ext (Subtype.ext (Homeomorph.ext fun z => Prod.ext
      (FiberHomeomorphism.fst_apply _ z).symm ?_))
    have e : vertexWeight (n := n.unop.len) (fun _ => (1 : Fin 2)) z.1 = 1 := by
      have h := z.1.total
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact (Finset.sum_congr rfl fun i _ => ite_eq_left rfl).trans h
    change (if vertexWeight (fun _ => (1 : Fin 2)) z.1 = 0 then z.2 else
      (vertexWeight (fun _ => (1 : Fin 2)) z.1)⁻¹ • ((show FiberHomeomorphism
        (SimplexWeight n.unop) (Fin d → ℝ) from h.1).val (z.1, vertexWeight
          (fun _ => (1 : Fin 2)) z.1 • z.2)).2) = _
    rw [e, ite_eq_right one_ne_zero, inv_one, one_smul, one_smul]
  refine ⟨v, ⟨{ h := H, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (h0 n x).trans (hv n).symm
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact h1 n x
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

end Topological

end Novikov
