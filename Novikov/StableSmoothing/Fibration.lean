module

public import Novikov.BorelEuler
public import Novikov.CarriedChains
public import Novikov.OrthogonalUnitaryHomology

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.StableSmoothing

open Novikov.PontryaginDef

def RationallyAcyclic (F : SSet.{0}) : Prop :=
  Nonempty (F _⦋0⦌) ∧
  (∀ a b : F _⦋0⦌, ∃ c : (freeSimplicialComplex F).X 1, (freeSimplicialComplex F).d 1 0 c =
    (Finsupp.single a 1 - Finsupp.single b 1 : freeSimplicialChain F 0)) ∧
  ∀ j, Subsingleton ((freeSimplicialComplex F).homology (j+1))

theorem rationallyAcyclic_of_contraction {F : SSet.{0}} (h : SimplicialContraction F) :
    RationallyAcyclic F := by
  refine ⟨⟨h.choose⟩,h.vertices,fun j => ⟨fun x y => ?_⟩⟩
  have h0 (z : (freeSimplicialComplex F).homology (j+1)) : z = 0 := by
    obtain ⟨w,rfl⟩ := chainClass_surjective (freeSimplicialComplex F) (j+1) z
    exact (chainClass_zero_iff_boundary _ _ w).mpr
      (h.cycle j w.1 (LinearMap.mem_ker.mp w.2))
  rw [h0 x,h0 y]

theorem rationallyAcyclic_product (a : SimplexCategory) {F : SSet.{0}} (h : RationallyAcyclic F) :
    RationallyAcyclic (simplicialProduct (SSet.stdSimplex.{0}.obj a) F) := by
  obtain ⟨⟨v⟩,hv,hh⟩ := h
  refine ⟨⟨(SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋0⦌ a 0),v)⟩,fun u w => ?_,
    fun j => ?_⟩
  · let π := simplicialProductSnd (SSet.stdSimplex.{0}.obj a) F
    let P := simplicialProduct (SSet.stdSimplex.{0}.obj a) F
    let x : simplicialCycles P 0 :=
      ⟨(Finsupp.single u 1 : freeSimplicialChain P 0),freeSimplicial_vertex_cycle _ _⟩
    let y : simplicialCycles P 0 :=
      ⟨(Finsupp.single w 1 : freeSimplicialChain P 0),freeSimplicial_vertex_cycle _ _⟩
    have h : chainClass (freeSimplicialComplex P) 0 x = chainClass (freeSimplicialComplex P) 0 y := by
      apply (simplicialProductSnd_homology_bijective F a 0).1
      rw [←simplicialCycleMap_class,←simplicialCycleMap_class,chainClass_eq_iff_boundary]
      obtain ⟨c,hc⟩ := hv (π.app _ u) (π.app _ w)
      refine ⟨c,hc.trans ?_⟩
      change _ = freeSimplicialMap π 0 (Finsupp.single u 1) - freeSimplicialMap π 0 (Finsupp.single w 1)
      rw [freeSimplicialMap_single,freeSimplicialMap_single]
    exact (chainClass_eq_iff_boundary _ _ x y).mp h
  · have := hh j
    exact (simplicialProductSnd_homology_bijective F a (j+1)).1.subsingleton

theorem rationallyAcyclic_of_bijective {K L : SSet.{0}} (φ : K ⟶ L)
    (h : ∀ n, Function.Bijective (φ.app n)) (hK : RationallyAcyclic K) : RationallyAcyclic L := by
  have : ∀ n, IsIso (φ.app n) := fun n => (isIso_iff_bijective _).mpr (h n)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  obtain ⟨⟨v⟩,hv,hh⟩ := hK
  have hinv (n : SimplexCategoryᵒᵖ) (x : L.obj n) : φ.app n ((inv φ).app n x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) n) x
  refine ⟨⟨φ.app _ v⟩,fun a b => ?_,fun j => ?_⟩
  · obtain ⟨c,hc⟩ := hv ((inv φ).app _ a) ((inv φ).app _ b)
    let c' : freeSimplicialChain K 1 := c
    refine ⟨freeSimplicialMap φ 1 c',?_⟩
    have hc' : freeSimplicialBoundary K 0 c' =
        Finsupp.single ((inv φ).app _ a) 1 - Finsupp.single ((inv φ).app _ b) 1 := by
      rw [freeSimplicialComplex_d] at hc
      exact hc
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary L 0 (freeSimplicialMap φ 1 c') = _
    rw [freeSimplicialMap_boundary,hc',map_sub,freeSimplicialMap_single,freeSimplicialMap_single,
      hinv,hinv]
  · have := hh j
    have hs : Function.Surjective (freeHomologyMap φ (j+1)) := fun x => by
      refine ⟨freeHomologyMap (inv φ) (j+1) x,?_⟩
      rw [←freeHomologyMap_comp_apply,IsIso.inv_hom_id,freeHomologyMap_id_apply]
    exact hs.subsingleton

theorem bijective_freeHomologyMap_of_productFibers {E P : SSet.{0}} (f : E ⟶ P)
    (F : P.Elements → SSet.{0}) (hF : ∀ x, RationallyAcyclic (F x))
    (χ : ∀ x : P.Elements, simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) (F x) ⟶ fiberObject f x)
    (hχ : ∀ x n, Function.Bijective ((χ x).app n)) (n : ℕ) :
    Function.Bijective (freeHomologyMap f n) := by
  have h (x : P.Elements) : RationallyAcyclic (fiberObject f x) :=
    rationallyAcyclic_of_bijective (χ x) (hχ x) (rationallyAcyclic_product _ (hF x))
  let v (x : P.Elements) := Classical.choice (h x).1
  refine freeHomologyMap_bijective_of_acyclic_fibers f (n+1) n (Nat.lt_succ_self n) v
    (fun x => (h x).2.1) (fun x j _ z hz => ?_)
  have := (h x).2.2 j
  exact (chainClass_zero_iff_boundary (freeSimplicialComplex (fiberObject f x)) (j+1)
    ⟨z,LinearMap.mem_ker.mpr hz⟩).mp (Subsingleton.elim _ _)

variable (G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0})

abbrev groupBar : SSet.{0} := simplicialMonoidClassifyingSpace (G ⋙ forget₂ GrpCat MonCat)

variable {G}

def groupArrow {n : SimplexCategoryᵒᵖ} (x : (groupBar G).obj n) (i j : Fin (n.unop.len+1)) (h : i ≤ j) :
    G.obj n :=
  (show ComposableArrows (SingleObj (G.obj n)) n.unop.len from x).map (homOfLE h)

theorem groupArrow_self {n : SimplexCategoryᵒᵖ} (x : (groupBar G).obj n) (i : Fin (n.unop.len+1)) :
    groupArrow x i i le_rfl = 1 :=
  (show ComposableArrows (SingleObj (G.obj n)) n.unop.len from x).map_id i

theorem groupArrow_comp {n : SimplexCategoryᵒᵖ} (x : (groupBar G).obj n) (i j k : Fin (n.unop.len+1))
    (hij : i ≤ j) (hjk : j ≤ k) :
    groupArrow x i k (hij.trans hjk) = groupArrow x j k hjk * groupArrow x i j hij :=
  (show ComposableArrows (SingleObj (G.obj n)) n.unop.len from x).map_comp (homOfLE hij) (homOfLE hjk)

theorem groupBar_ext {n : SimplexCategoryᵒᵖ} {x y : (groupBar G).obj n}
    (h : ∀ i j hij, groupArrow x i j hij = groupArrow y i j hij) : x = y :=
  singleObj_functor_ext (G := G.obj n)
    (F := (show ComposableArrows (SingleObj (G.obj n)) n.unop.len from x))
    (F' := (show ComposableArrows (SingleObj (G.obj n)) n.unop.len from y))
    fun i j u => h i j u.le

theorem groupArrow_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (groupBar G).obj n)
    (i j : Fin (m.unop.len+1)) (h : i ≤ j) :
    groupArrow ((groupBar G).map θ x) i j h =
      (G.map θ).hom (groupArrow x (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)
        (θ.unop.toOrderHom.monotone h)) :=
  rfl

def groupTuple {n : SimplexCategoryᵒᵖ} (f : Fin (n.unop.len+1) → G.obj n) : (groupBar G).obj n :=
  show ComposableArrows (SingleObj (G.obj n)) n.unop.len from
    { obj := fun _ => SingleObj.star _
      map := fun {i j} _ => f j * (f i)⁻¹
      map_id := fun i => mul_inv_cancel (f i)
      map_comp := fun {i j k} _ _ => show f k * (f i)⁻¹ = (f k * (f j)⁻¹) * (f j * (f i)⁻¹) by group }

theorem groupArrow_tuple {n : SimplexCategoryᵒᵖ} (f : Fin (n.unop.len+1) → G.obj n)
    (i j : Fin (n.unop.len+1)) (h : i ≤ j) : groupArrow (groupTuple f) i j h = f j * (f i)⁻¹ :=
  rfl

def groupTwist {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (groupBar G).obj n) : G.obj m :=
  (G.map θ).hom (groupArrow x 0 (θ.unop.toOrderHom 0) (Fin.zero_le _))

theorem groupTwist_id {n : SimplexCategoryᵒᵖ} (x : (groupBar G).obj n) : groupTwist (𝟙 n) x = 1 := by
  change (G.map (𝟙 n)).hom (groupArrow x 0 0 le_rfl) = 1
  rw [groupArrow_self,map_one]

theorem groupTwist_comp {n m l : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (ψ : m ⟶ l) (x : (groupBar G).obj n) :
    groupTwist (θ ≫ ψ) x = groupTwist ψ ((groupBar G).map θ x) * (G.map ψ).hom (groupTwist θ x) := by
  have h : groupTwist ψ ((groupBar G).map θ x) =
      (G.map ψ).hom ((G.map θ).hom (groupArrow x (θ.unop.toOrderHom 0)
        (θ.unop.toOrderHom (ψ.unop.toOrderHom 0)) (θ.unop.toOrderHom.monotone (Fin.zero_le _)))) := by
    unfold groupTwist
    rw [groupArrow_map]
  rw [h]
  unfold groupTwist
  rw [G.map_comp,←map_mul,←map_mul,
    ←groupArrow_comp x 0 (θ.unop.toOrderHom 0) (θ.unop.toOrderHom (ψ.unop.toOrderHom 0))
      (Fin.zero_le _) (θ.unop.toOrderHom.monotone (Fin.zero_le _))]
  rfl

variable (G) in
structure SimplicialAction where
  space : SSet.{0}
  act : ∀ n, G.obj n → space.obj n → space.obj n
  one_act : ∀ n s, act n 1 s = s
  mul_act : ∀ n g h s, act n (g*h) s = act n g (act n h s)
  map_act : ∀ {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) g s,
    space.map θ (act n g s) = act m ((G.map θ).hom g) (space.map θ s)

theorem SimplicialAction.inv_act (A : SimplicialAction G) (n : SimplexCategoryᵒᵖ) (g : G.obj n)
    (s : A.space.obj n) : A.act n g⁻¹ (A.act n g s) = s := by
  rw [←A.mul_act,inv_mul_cancel,A.one_act]

theorem SimplicialAction.act_inv (A : SimplicialAction G) (n : SimplexCategoryᵒᵖ) (g : G.obj n)
    (s : A.space.obj n) : A.act n g (A.act n g⁻¹ s) = s := by
  rw [←A.mul_act,mul_inv_cancel,A.one_act]

def borelTotal (A : SimplicialAction G) : SSet.{0} where
  obj n := (groupBar G).obj n × A.space.obj n
  map {n m} θ := TypeCat.ofHom fun z =>
    ((groupBar G).map θ z.1,A.act m (groupTwist θ z.1) (A.space.map θ z.2))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Prod.ext (ConcreteCategory.congr_hom ((groupBar G).map_id n) z.1) ?_
    change A.act n (groupTwist (𝟙 n) z.1) (A.space.map (𝟙 n) z.2) = z.2
    rw [groupTwist_id,A.one_act]
    exact ConcreteCategory.congr_hom (A.space.map_id n) z.2
  map_comp {n m l} θ ψ := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Prod.ext (ConcreteCategory.congr_hom ((groupBar G).map_comp θ ψ) z.1) ?_
    change A.act l (groupTwist (θ ≫ ψ) z.1) (A.space.map (θ ≫ ψ) z.2) =
      A.act l (groupTwist ψ ((groupBar G).map θ z.1))
        (A.space.map ψ (A.act m (groupTwist θ z.1) (A.space.map θ z.2)))
    rw [A.map_act,groupTwist_comp,A.mul_act,A.space.map_comp]
    rfl

def borelTotalProj (A : SimplicialAction G) : borelTotal A ⟶ groupBar G where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

def borelTotalChart (A : SimplicialAction G) (x : (groupBar G).Elements) :
    simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) A.space ⟶ fiberObject (borelTotalProj A) x where
  app n := TypeCat.ofHom fun z =>
    ⟨(SSet.stdSimplex.objEquiv.{0} z.1,
      ((groupBar G).map (SSet.stdSimplex.objEquiv.{0} z.1).op x.val,
        A.act n (groupTwist (SSet.stdSimplex.objEquiv.{0} z.1).op x.val) z.2)),rfl⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro z
    let u : n.unop ⟶ x.obj.unop := SSet.stdSimplex.objEquiv.{0} z.1
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((groupBar G).map_comp u.op g) x.val
    · change A.act m (groupTwist (u.op ≫ g) x.val) (A.space.map g z.2) =
        A.act m (groupTwist g ((groupBar G).map u.op x.val))
          (A.space.map g (A.act n (groupTwist u.op x.val) z.2))
      rw [A.map_act,←A.mul_act,←groupTwist_comp]

theorem bijective_borelTotalChart (A : SimplicialAction G) (x : (groupBar G).Elements)
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((borelTotalChart A x).app n) := by
  constructor
  · intro y z h
    have h1 : SSet.stdSimplex.objEquiv.{0} y.1 = SSet.stdSimplex.objEquiv.{0} z.1 :=
      congrArg (fun w => w.val.1) h
    have hy : y.1 = z.1 := SSet.stdSimplex.objEquiv.{0}.injective h1
    have h2 : A.act n (groupTwist (SSet.stdSimplex.objEquiv.{0} y.1).op x.val) y.2 =
        A.act n (groupTwist (SSet.stdSimplex.objEquiv.{0} z.1).op x.val) z.2 :=
      congrArg (fun w => Prod.snd (α := (groupBar G).obj n) w.val.2) h
    rw [hy] at h2
    have h3 := congrArg (A.act n (groupTwist (SSet.stdSimplex.objEquiv.{0} z.1).op x.val)⁻¹) h2
    rw [A.inv_act,A.inv_act] at h3
    exact Prod.ext hy h3
  · rintro ⟨⟨u,y⟩,hw⟩
    let e : (groupBar G).obj n × A.space.obj n := y
    have he : e.1 = (groupBar G).map u.op x.val := hw
    refine ⟨(SSet.stdSimplex.objEquiv.{0}.symm u,A.act n (groupTwist u.op x.val)⁻¹ e.2),?_⟩
    apply Subtype.ext
    change (u,((groupBar G).map u.op x.val,
      A.act n (groupTwist u.op x.val) (A.act n (groupTwist u.op x.val)⁻¹ e.2))) = (u,e)
    rw [A.act_inv,←he]
    rfl

theorem bijective_borelTotalProj (A : SimplicialAction G) (hA : RationallyAcyclic A.space) (n : ℕ) :
    Function.Bijective (freeHomologyMap (borelTotalProj A) n) :=
  bijective_freeHomologyMap_of_productFibers (borelTotalProj A) (fun _ => A.space) (fun _ => hA)
    (borelTotalChart A) (bijective_borelTotalChart A) n

variable (G) in
def leftAction : SimplicialAction G where
  space := G ⋙ forget GrpCat
  act n g s := (g * (show G.obj n from s) : G.obj n)
  one_act n s := one_mul (show G.obj n from s)
  mul_act n g h s := mul_assoc g h (show G.obj n from s)
  map_act {n} _ θ g s := map_mul (G.map θ).hom g (show G.obj n from s)

def totalPoint {n : SimplexCategoryᵒᵖ} (y : (groupBar G).obj n) (g : G.obj n) :
    (borelTotal (leftAction G)).obj n :=
  (y,g)

def totalBar {n : SimplexCategoryᵒᵖ} (x : (borelTotal (leftAction G)).obj n) : (groupBar G).obj n :=
  x.1

def totalElement {n : SimplexCategoryᵒᵖ} (x : (borelTotal (leftAction G)).obj n) : G.obj n :=
  x.2

def totalVertices {n : SimplexCategoryᵒᵖ} (x : (borelTotal (leftAction G)).obj n)
    (i : Fin (n.unop.len+1)) : G.obj n :=
  groupArrow (totalBar x) 0 i (Fin.zero_le _) * totalElement x

def totalOfTuple {n : SimplexCategoryᵒᵖ} (f : Fin (n.unop.len+1) → G.obj n) :
    (borelTotal (leftAction G)).obj n :=
  totalPoint (groupTuple f) (f 0)

theorem totalVertices_ofTuple {n : SimplexCategoryᵒᵖ} (f : Fin (n.unop.len+1) → G.obj n) :
    totalVertices (totalOfTuple f) = f := by
  funext i
  change (f i * (f 0)⁻¹) * f 0 = f i
  rw [inv_mul_cancel_right]

theorem totalOfTuple_vertices {n : SimplexCategoryᵒᵖ} (x : (borelTotal (leftAction G)).obj n) :
    totalOfTuple (totalVertices x) = x := by
  change totalPoint (groupTuple (totalVertices x)) (totalVertices x 0) =
    totalPoint (totalBar x) (totalElement x)
  have h0 : totalVertices x 0 = totalElement x := by
    unfold totalVertices
    rw [groupArrow_self,one_mul]
  have hb : groupTuple (totalVertices x) = totalBar x := by
    refine groupBar_ext fun i j hij => ?_
    rw [groupArrow_tuple]
    unfold totalVertices
    rw [groupArrow_comp (totalBar x) 0 i j (Fin.zero_le _) hij]
    group
  rw [h0,hb]

theorem totalVertices_injective {n : SimplexCategoryᵒᵖ} {x y : (borelTotal (leftAction G)).obj n}
    (h : totalVertices x = totalVertices y) : x = y := by
  rw [←totalOfTuple_vertices x,←totalOfTuple_vertices y,h]

theorem totalVertices_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : (borelTotal (leftAction G)).obj n)
    (i : Fin (m.unop.len+1)) :
    totalVertices ((borelTotal (leftAction G)).map θ x) i =
      (G.map θ).hom (totalVertices x (θ.unop.toOrderHom i)) := by
  change (G.map θ).hom (groupArrow (totalBar x) (θ.unop.toOrderHom 0) (θ.unop.toOrderHom i)
      (θ.unop.toOrderHom.monotone (Fin.zero_le _))) *
    ((G.map θ).hom (groupArrow (totalBar x) 0 (θ.unop.toOrderHom 0) (Fin.zero_le _)) *
      (G.map θ).hom (totalElement x)) =
    (G.map θ).hom (groupArrow (totalBar x) 0 (θ.unop.toOrderHom i) (Fin.zero_le _) * totalElement x)
  rw [←mul_assoc,←map_mul,←map_mul,
    ←groupArrow_comp (totalBar x) 0 (θ.unop.toOrderHom 0) (θ.unop.toOrderHom i)
      (Fin.zero_le _) (θ.unop.toOrderHom.monotone (Fin.zero_le _))]

variable (G) in
theorem contraction_borelTotal_leftAction : SimplicialContraction (borelTotal (leftAction G)) := by
  let v : (borelTotal (leftAction G)) _⦋0⦌ := totalOfTuple (n := op ⦋0⦌) fun _ => 1
  refine ⟨v,⟨
    { h :=
        { app := fun Δ => TypeCat.ofHom fun z =>
            totalOfTuple (n := Δ) fun i =>
              if SSet.stdSimplex.asOrderHom z.2 i = 0 then 1 else totalVertices z.1 i
          naturality := fun n m θ => by
            apply ConcreteCategory.hom_ext
            intro z
            apply totalVertices_injective
            funext i
            change totalVertices (totalOfTuple (n := m) fun i =>
                if SSet.stdSimplex.asOrderHom z.2 (θ.unop.toOrderHom i) = 0 then 1
                else totalVertices ((borelTotal (leftAction G)).map θ z.1) i) i =
              totalVertices ((borelTotal (leftAction G)).map θ (totalOfTuple (n := n) fun i =>
                if SSet.stdSimplex.asOrderHom z.2 i = 0 then 1 else totalVertices z.1 i)) i
            rw [totalVertices_ofTuple,totalVertices_map,totalVertices_map,totalVertices_ofTuple]
            split
            · rw [map_one]
            · rfl }
      h₀ := by
        apply NatTrans.ext
        funext Δ
        apply ConcreteCategory.hom_ext
        intro z
        apply totalVertices_injective
        funext i
        change totalVertices (totalOfTuple (n := Δ) fun _ => 1) i =
          totalVertices ((borelTotal (leftAction G)).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op v) i
        rw [totalVertices_ofTuple,totalVertices_map]
        change (1 : G.obj Δ) = (G.map _).hom (totalVertices (totalOfTuple (n := op ⦋0⦌) fun _ => 1) _)
        rw [totalVertices_ofTuple,map_one]
      h₁ := by
        apply NatTrans.ext
        funext Δ
        apply ConcreteCategory.hom_ext
        intro z
        apply totalVertices_injective
        funext i
        change totalVertices (totalOfTuple (n := Δ) fun i => totalVertices z i) i = totalVertices z i
        rw [totalVertices_ofTuple]
      rel := by
        ext Δ p
        exact False.elim p.1.property }⟩⟩

variable {H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} (ι : H ⟶ G)

theorem groupHom_naturality {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (h : H.obj n) :
    (G.map θ).hom ((ι.app n).hom h) = (ι.app m).hom ((H.map θ).hom h) :=
  (ConcreteCategory.congr_hom (ι.naturality θ) h).symm

def groupBarMap : groupBar H ⟶ groupBar G :=
  simplicialMonoidClassifyingSpace_map (Functor.whiskerRight ι (forget₂ GrpCat MonCat))

theorem groupArrow_barMap {n : SimplexCategoryᵒᵖ} (x : (groupBar H).obj n) (i j : Fin (n.unop.len+1))
    (h : i ≤ j) : groupArrow ((groupBarMap ι).app n x) i j h = (ι.app n).hom (groupArrow x i j h) :=
  rfl

def rightAct {n : SimplexCategoryᵒᵖ} (h : H.obj n) (x : (borelTotal (leftAction G)).obj n) :
    (borelTotal (leftAction G)).obj n :=
  totalPoint (totalBar x) (totalElement x * ((ι.app n).hom h)⁻¹)

theorem rightAct_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (h : H.obj n)
    (x : (borelTotal (leftAction G)).obj n) :
    (borelTotal (leftAction G)).map θ (rightAct ι h x) =
      rightAct ι ((H.map θ).hom h) ((borelTotal (leftAction G)).map θ x) := by
  change totalPoint ((groupBar G).map θ (totalBar x))
      (groupTwist θ (totalBar x) * (G.map θ).hom (totalElement x * ((ι.app n).hom h)⁻¹)) =
    totalPoint ((groupBar G).map θ (totalBar x))
      ((groupTwist θ (totalBar x) * (G.map θ).hom (totalElement x)) *
        ((ι.app m).hom ((H.map θ).hom h))⁻¹)
  rw [map_mul,map_inv,groupHom_naturality ι θ h,mul_assoc]

def rightAction : SimplicialAction H where
  space := borelTotal (leftAction G)
  act _ h x := rightAct ι h x
  one_act n x := by
    change totalPoint (totalBar x) (totalElement x * ((ι.app n).hom 1)⁻¹) =
      totalPoint (totalBar x) (totalElement x)
    rw [map_one,inv_one,mul_one]
  mul_act n a b x := by
    change totalPoint (totalBar x) (totalElement x * ((ι.app n).hom (a * b))⁻¹) =
      totalPoint (totalBar x) ((totalElement x * ((ι.app n).hom b)⁻¹) * ((ι.app n).hom a)⁻¹)
    rw [map_mul,mul_inv_rev,mul_assoc]
  map_act θ h x := rightAct_map ι θ h x

theorem coset_map_rel {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a b : G.obj n)
    (h : QuotientGroup.leftRel (ι.app n).hom.range a b) :
    QuotientGroup.leftRel (ι.app m).hom.range ((G.map θ).hom a) ((G.map θ).hom b) := by
  rw [QuotientGroup.leftRel_apply] at h ⊢
  obtain ⟨k,hk⟩ := h
  refine ⟨(H.map θ).hom k,?_⟩
  rw [←groupHom_naturality,hk,map_mul,map_inv]

def cosetSpace : SSet.{0} where
  obj n := G.obj n ⧸ (ι.app n).hom.range
  map {n m} θ := TypeCat.ofHom (Quotient.map' (G.map θ).hom (coset_map_rel ι θ))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      change (QuotientGroup.mk ((G.map (𝟙 n)).hom a) : G.obj n ⧸ (ι.app n).hom.range) =
        QuotientGroup.mk a
      rw [G.map_id]
      rfl
  map_comp {n m l} θ ψ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      change (QuotientGroup.mk ((G.map (θ ≫ ψ)).hom a) : G.obj l ⧸ (ι.app l).hom.range) =
        QuotientGroup.mk ((G.map ψ).hom ((G.map θ).hom a))
      rw [G.map_comp]
      rfl

def cosetPoint {n : SimplexCategoryᵒᵖ} (x : (cosetSpace ι).obj n) : G.obj n ⧸ (ι.app n).hom.range :=
  x

def cosetClass {n : SimplexCategoryᵒᵖ} (x : G.obj n ⧸ (ι.app n).hom.range) : (cosetSpace ι).obj n :=
  x

theorem cosetSpace_map_mk {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (a : G.obj n) :
    (cosetSpace ι).map θ (cosetClass ι (QuotientGroup.mk a)) =
      cosetClass ι (QuotientGroup.mk ((G.map θ).hom a)) :=
  rfl

def cosetAction : SimplicialAction G where
  space := cosetSpace ι
  act _ g s := cosetClass ι (g • cosetPoint ι s)
  one_act n s := congrArg (cosetClass ι) (one_smul (G.obj n) (cosetPoint ι s))
  mul_act n g h s := congrArg (cosetClass ι) (mul_smul g h (cosetPoint ι s))
  map_act {n m} θ g s := by
    obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (cosetPoint ι s)
    have hs : s = cosetClass ι (QuotientGroup.mk a) := ha.symm
    subst hs
    change cosetClass ι (QuotientGroup.mk ((G.map θ).hom (g * a))) =
      cosetClass ι (QuotientGroup.mk ((G.map θ).hom g * (G.map θ).hom a))
    rw [map_mul]

def sourcePoint {n : SimplexCategoryᵒᵖ} (t : (groupBar H).obj n)
    (y : (borelTotal (leftAction G)).obj n) : (borelTotal (rightAction ι)).obj n :=
  (t,y)

def targetPoint {n : SimplexCategoryᵒᵖ} (y : (groupBar G).obj n) (c : G.obj n ⧸ (ι.app n).hom.range) :
    (borelTotal (cosetAction ι)).obj n :=
  (y,cosetClass ι c)

def sourceBar {n : SimplexCategoryᵒᵖ} (z : (borelTotal (rightAction ι)).obj n) : (groupBar H).obj n :=
  z.1

def sourceTotal {n : SimplexCategoryᵒᵖ} (z : (borelTotal (rightAction ι)).obj n) :
    (borelTotal (leftAction G)).obj n :=
  z.2

def targetBar {n : SimplexCategoryᵒᵖ} (z : (borelTotal (cosetAction ι)).obj n) : (groupBar G).obj n :=
  z.1

def targetCoset {n : SimplexCategoryᵒᵖ} (z : (borelTotal (cosetAction ι)).obj n) :
    G.obj n ⧸ (ι.app n).hom.range :=
  cosetPoint ι z.2

theorem sourcePoint_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (t : (groupBar H).obj n)
    (y : (groupBar G).obj n) (g : G.obj n) :
    (borelTotal (rightAction ι)).map θ (sourcePoint ι t (totalPoint y g)) =
      sourcePoint ι ((groupBar H).map θ t)
        (totalPoint ((groupBar G).map θ y)
          ((groupTwist θ y * (G.map θ).hom g) * ((ι.app m).hom (groupTwist θ t))⁻¹)) :=
  rfl

theorem targetPoint_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (y : (groupBar G).obj n) (a : G.obj n) :
    (borelTotal (cosetAction ι)).map θ (targetPoint ι y (QuotientGroup.mk a)) =
      targetPoint ι ((groupBar G).map θ y) (QuotientGroup.mk (groupTwist θ y * (G.map θ).hom a)) :=
  rfl

def cosetQuotient : borelTotal (rightAction ι) ⟶ borelTotal (cosetAction ι) where
  app n := TypeCat.ofHom fun z =>
    targetPoint ι (totalBar (sourceTotal ι z)) (QuotientGroup.mk (totalElement (sourceTotal ι z)))
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro z
    change targetPoint ι ((groupBar G).map θ (totalBar (sourceTotal ι z)))
        (QuotientGroup.mk ((groupTwist θ (totalBar (sourceTotal ι z)) *
          (G.map θ).hom (totalElement (sourceTotal ι z))) *
            ((ι.app m).hom (groupTwist θ (sourceBar ι z)))⁻¹)) =
      targetPoint ι ((groupBar G).map θ (totalBar (sourceTotal ι z)))
        (QuotientGroup.mk (groupTwist θ (totalBar (sourceTotal ι z)) *
          (G.map θ).hom (totalElement (sourceTotal ι z))))
    refine congrArg _ (QuotientGroup.eq.mpr ?_)
    exact ⟨groupTwist θ (sourceBar ι z),by group⟩

theorem bijective_cosetQuotient (hι : ∀ n, Function.Injective (ι.app n).hom) (n : ℕ) :
    Function.Bijective (freeHomologyMap (cosetQuotient ι) n) := by
  let g₀ (x : (borelTotal (cosetAction ι)).Elements) : G.obj x.obj := Quotient.out (targetCoset ι x.val)
  let σ (x : (borelTotal (cosetAction ι)).Elements) : (groupBar G).obj x.obj := targetBar ι x.val
  have hg₀ (x : (borelTotal (cosetAction ι)).Elements) :
      x.val = targetPoint ι (σ x) (QuotientGroup.mk (g₀ x)) := by
    change x.val = targetPoint ι (targetBar ι x.val)
      (QuotientGroup.mk (Quotient.out (targetCoset ι x.val)))
    have h : (QuotientGroup.mk (Quotient.out (targetCoset ι x.val)) :
        G.obj x.obj ⧸ (ι.app x.obj).hom.range) = targetCoset ι x.val :=
      Quotient.out_eq' _
    rw [h]
    rfl
  have hmap (x : (borelTotal (cosetAction ι)).Elements) (m : SimplexCategoryᵒᵖ) (θ : x.obj ⟶ m) :
      (borelTotal (cosetAction ι)).map θ x.val =
        targetPoint ι ((groupBar G).map θ (σ x))
          (QuotientGroup.mk (groupTwist θ (σ x) * (G.map θ).hom (g₀ x))) :=
    (congrArg ((borelTotal (cosetAction ι)).map θ) (hg₀ x)).trans (targetPoint_map ι θ _ _)
  let lift (x : (borelTotal (cosetAction ι)).Elements) (m : SimplexCategoryᵒᵖ) (θ : x.obj ⟶ m)
      (t : (groupBar H).obj m) (h : H.obj m) : (borelTotal (rightAction ι)).obj m :=
    sourcePoint ι t (totalPoint ((groupBar G).map θ (σ x))
      ((groupTwist θ (σ x) * (G.map θ).hom (g₀ x)) * ((ι.app m).hom h)⁻¹))
  have hlift (x : (borelTotal (cosetAction ι)).Elements) (m : SimplexCategoryᵒᵖ) (θ : x.obj ⟶ m)
      (t : (groupBar H).obj m) (h : H.obj m) :
      (cosetQuotient ι).app m (lift x m θ t h) = (borelTotal (cosetAction ι)).map θ x.val := by
    rw [hmap]
    change targetPoint ι ((groupBar G).map θ (σ x))
        (QuotientGroup.mk ((groupTwist θ (σ x) * (G.map θ).hom (g₀ x)) * ((ι.app m).hom h)⁻¹)) =
      targetPoint ι ((groupBar G).map θ (σ x))
        (QuotientGroup.mk (groupTwist θ (σ x) * (G.map θ).hom (g₀ x)))
    refine congrArg _ (QuotientGroup.eq.mpr ?_)
    exact ⟨h,by group⟩
  let χ (x : (borelTotal (cosetAction ι)).Elements) :
      simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) (borelTotal (leftAction H)) ⟶
        fiberObject (cosetQuotient ι) x :=
    { app := fun m => TypeCat.ofHom fun z =>
        ⟨(SSet.stdSimplex.objEquiv.{0} z.1,
          lift x m (SSet.stdSimplex.objEquiv.{0} z.1).op (totalBar z.2) (totalElement z.2)),
          hlift x m _ _ _⟩
      naturality := fun m l g => by
        apply ConcreteCategory.hom_ext
        intro z
        obtain ⟨z₁,y⟩ := z
        let u : m.unop ⟶ x.obj.unop := SSet.stdSimplex.objEquiv.{0} z₁
        let t : (groupBar H).obj m := totalBar y
        let h : H.obj m := totalElement y
        apply Subtype.ext
        refine Prod.ext rfl ?_
        change lift x l (u.op ≫ g) ((groupBar H).map g t) (groupTwist g t * (H.map g).hom h) =
          (borelTotal (rightAction ι)).map g (lift x m u.op t h)
        dsimp only [lift]
        rw [sourcePoint_map]
        have h1 : (groupBar G).map (u.op ≫ g) (σ x) =
            (groupBar G).map g ((groupBar G).map u.op (σ x)) :=
          ConcreteCategory.congr_hom ((groupBar G).map_comp u.op g) (σ x)
        have hc : (G.map (u.op ≫ g)).hom (g₀ x) = (G.map g).hom ((G.map u.op).hom (g₀ x)) := by
          rw [G.map_comp]
          rfl
        have h2 : (groupTwist (u.op ≫ g) (σ x) * (G.map (u.op ≫ g)).hom (g₀ x)) *
              ((ι.app l).hom (groupTwist g t * (H.map g).hom h))⁻¹ =
            (groupTwist g ((groupBar G).map u.op (σ x)) *
              (G.map g).hom ((groupTwist u.op (σ x) * (G.map u.op).hom (g₀ x)) *
                ((ι.app m).hom h)⁻¹)) * ((ι.app l).hom (groupTwist g t))⁻¹ := by
          rw [groupTwist_comp,hc,map_mul (G.map g).hom,map_mul (G.map g).hom,map_inv (G.map g).hom,
            groupHom_naturality ι g h,map_mul (ι.app l).hom,mul_inv_rev]
          group
        rw [h1,h2] }
  refine bijective_freeHomologyMap_of_productFibers (cosetQuotient ι)
    (fun _ => borelTotal (leftAction H))
    (fun _ => rationallyAcyclic_of_contraction (contraction_borelTotal_leftAction H)) χ
    (fun x m => ⟨?_,?_⟩) n
  · intro y z h
    obtain ⟨y₁,y₂⟩ := y
    obtain ⟨z₁,z₂⟩ := z
    have h1 : SSet.stdSimplex.objEquiv.{0} y₁ = SSet.stdSimplex.objEquiv.{0} z₁ :=
      congrArg (fun w => w.val.1) h
    have hy : y₁ = z₁ := SSet.stdSimplex.objEquiv.{0}.injective h1
    subst hy
    have h2 : lift x m (SSet.stdSimplex.objEquiv.{0} y₁).op (totalBar y₂) (totalElement y₂) =
        lift x m (SSet.stdSimplex.objEquiv.{0} y₁).op (totalBar z₂) (totalElement z₂) :=
      congrArg (fun w => w.val.2) h
    have h3 : totalBar y₂ = totalBar z₂ := congrArg (sourceBar ι) h2
    have h4 := congrArg (fun w => totalElement (sourceTotal ι w)) h2
    have h5 : totalElement y₂ = totalElement z₂ := hι m (inv_injective (mul_left_cancel h4))
    refine Prod.ext rfl ?_
    change totalPoint (totalBar y₂) (totalElement y₂) = totalPoint (totalBar z₂) (totalElement z₂)
    rw [h3,h5]
  · rintro ⟨⟨u,y⟩,hw⟩
    let t : (groupBar H).obj m := sourceBar ι y
    let s : (groupBar G).obj m := totalBar (sourceTotal ι y)
    let g : G.obj m := totalElement (sourceTotal ι y)
    have he : targetPoint ι s (QuotientGroup.mk g) =
        targetPoint ι ((groupBar G).map u.op (σ x))
          (QuotientGroup.mk (groupTwist u.op (σ x) * (G.map u.op).hom (g₀ x))) :=
      hw.trans (hmap x m u.op)
    have hs : s = (groupBar G).map u.op (σ x) := congrArg (targetBar ι) he
    have hq : g⁻¹ * (groupTwist u.op (σ x) * (G.map u.op).hom (g₀ x)) ∈ (ι.app m).hom.range :=
      QuotientGroup.eq.mp (congrArg (targetCoset ι) he)
    obtain ⟨h,hh⟩ := hq
    have hg : (groupTwist u.op (σ x) * (G.map u.op).hom (g₀ x)) * ((ι.app m).hom h)⁻¹ = g := by
      rw [hh]
      group
    refine ⟨(SSet.stdSimplex.objEquiv.{0}.symm u,totalPoint t h),?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change sourcePoint ι t (totalPoint ((groupBar G).map u.op (σ x))
        ((groupTwist u.op (σ x) * (G.map u.op).hom (g₀ x)) * ((ι.app m).hom h)⁻¹)) =
      sourcePoint ι t (totalPoint s g)
    rw [hg,hs]

def groupBarSection : groupBar H ⟶ borelTotal (rightAction ι) where
  app n := TypeCat.ofHom fun t => sourcePoint ι t (totalPoint ((groupBarMap ι).app n t) 1)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro t
    have hn : (groupBarMap ι).app m ((groupBar H).map θ t) =
        (groupBar G).map θ ((groupBarMap ι).app n t) :=
      ConcreteCategory.congr_hom ((groupBarMap ι).naturality θ) t
    change sourcePoint ι ((groupBar H).map θ t)
        (totalPoint ((groupBarMap ι).app m ((groupBar H).map θ t)) 1) =
      (borelTotal (rightAction ι)).map θ (sourcePoint ι t (totalPoint ((groupBarMap ι).app n t) 1))
    rw [sourcePoint_map,hn]
    have ht : groupTwist θ ((groupBarMap ι).app n t) = (ι.app m).hom (groupTwist θ t) := by
      unfold groupTwist
      rw [groupArrow_barMap,groupHom_naturality ι]
    rw [ht,map_one,mul_one,mul_inv_cancel]

theorem bijective_groupBarMap (hι : ∀ n, Function.Injective (ι.app n).hom)
    (hK : RationallyAcyclic (cosetSpace ι)) (n : ℕ) :
    Function.Bijective (freeHomologyMap (groupBarMap ι) n) := by
  have h₁ : groupBarSection ι ≫ borelTotalProj (rightAction ι) = 𝟙 (groupBar H) := rfl
  have h₂ := bijective_borelTotalProj (rightAction ι)
    (rationallyAcyclic_of_contraction (contraction_borelTotal_leftAction G)) n
  have hs : Function.Bijective (freeHomologyMap (groupBarSection ι) n) := by
    have hcomp : freeHomologyMap (borelTotalProj (rightAction ι)) n ∘
        freeHomologyMap (groupBarSection ι) n = id := by
      funext x
      change freeHomologyMap (borelTotalProj (rightAction ι)) n
        (freeHomologyMap (groupBarSection ι) n x) = x
      rw [←freeHomologyMap_comp_apply,h₁,freeHomologyMap_id_apply]
    exact (Function.Bijective.of_comp_iff' h₂ _).mp (hcomp ▸ Function.bijective_id)
  have h₃ : groupBarMap ι =
      groupBarSection ι ≫ cosetQuotient ι ≫ borelTotalProj (cosetAction ι) := rfl
  have h : ⇑(freeHomologyMap (groupBarMap ι) n) =
      freeHomologyMap (borelTotalProj (cosetAction ι)) n ∘ freeHomologyMap (cosetQuotient ι) n ∘
        freeHomologyMap (groupBarSection ι) n := by
    funext x
    rw [h₃,freeHomologyMap_comp_apply,freeHomologyMap_comp_apply]
    rfl
  rw [h]
  exact (bijective_borelTotalProj (cosetAction ι) hK n).comp
    ((bijective_cosetQuotient ι hι n).comp hs)

end Novikov.StableSmoothing
