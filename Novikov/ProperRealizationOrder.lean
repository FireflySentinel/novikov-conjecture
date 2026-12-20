module

public import Novikov.ProperClassifyingSpace
public import Novikov.RealizationSubcomplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Classical Simplicial

namespace Novikov

universe u

variable {V : Type u}

abbrev codiscreteNerve (V : Type u) := nerve (Codiscrete V)

def simplexVertices {n : SimplexCategory} (x : (codiscreteNerve V).obj (op n)) (t : SimplexWeight n) : Finset V :=
  t.weights.support.image (fun i => (x.obj i).as)

theorem simplexVertices_map {n m : SimplexCategory} (f : n ⟶ m)
    (x : (codiscreteNerve V).obj (op m)) (t : SimplexWeight n) :
    simplexVertices ((codiscreteNerve V).map f.op x) t=simplexVertices x (StdSimplex.map f t) := by
  unfold simplexVertices
  rw [simplexMap_support,Finset.image_image]
  rfl

def simplexVertexPrecedes {n : SimplexCategory} (x : (codiscreteNerve V).obj (op n)) (t : SimplexWeight n)
    (v w : V) : Prop := w ∈ simplexVertices x t ∧
  ∃ i ∈ t.weights.support, (x.obj i).as=v ∧ ∀ j ∈ t.weights.support, (x.obj j).as=w → i<j

theorem simplexVertexPrecedes_irr {n : SimplexCategory} (x : (codiscreteNerve V).obj (op n)) (t : SimplexWeight n) (v : V) :
    ¬simplexVertexPrecedes x t v v := by
  rintro ⟨_,i,hi,hv,h⟩
  exact (lt_irrefl i) (h i hi hv)

theorem simplexVertexPrecedes_trans {n : SimplexCategory} (x : (codiscreteNerve V).obj (op n)) (t : SimplexWeight n)
    {v w z : V} (h : simplexVertexPrecedes x t v w) (g : simplexVertexPrecedes x t w z) :
    simplexVertexPrecedes x t v z := by
  obtain ⟨_,i,hi,hv,hw⟩ := h
  obtain ⟨hz,j,hj,hj',hg⟩ := g
  exact ⟨hz,i,hi,hv,fun k hk hkv => (hw j hj hj').trans (hg k hk hkv)⟩

theorem simplexVertexPrecedes_map {n m : SimplexCategory} (f : n ⟶ m)
    (x : (codiscreteNerve V).obj (op m)) (t : SimplexWeight n) (v w : V) :
    simplexVertexPrecedes ((codiscreteNerve V).map f.op x) t v w ↔
      simplexVertexPrecedes x (StdSimplex.map f t) v w := by
  unfold simplexVertexPrecedes
  rw [simplexVertices_map,simplexMap_support]
  constructor
  · rintro ⟨hw,i,hi,hv,h⟩
    refine ⟨hw,f i,Finset.mem_image_of_mem _ hi,hv,?_⟩
    intro j hj hj'
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hik : i<k := h k hk hj'
    have hle := f.toOrderHom.monotone hik.le
    apply lt_of_le_of_ne hle
    intro he
    have hvw : v=w := hv.symm.trans ((congrArg (fun l => (x.obj l).as) he).trans hj')
    apply (lt_irrefl i)
    exact h i hi (hv.trans hvw)
  · rintro ⟨hw,i,hi,hv,h⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    refine ⟨hw,k,hk,hv,?_⟩
    intro j hj hj'
    have h' := h (f j) (Finset.mem_image_of_mem _ hj) hj'
    exact lt_of_not_ge (fun hn => (not_lt_of_ge (f.toOrderHom.monotone hn)) h')

theorem simplexVertexPrecedes_total {n : SimplexCategory} (x : (codiscreteNerve V).obj (op n)) (t : SimplexWeight n)
    {v w : V} (hv : v∈simplexVertices x t) (hw : w∈simplexVertices x t) (hne : v≠w) :
    simplexVertexPrecedes x t v w ∨ simplexVertexPrecedes x t w v := by
  let A := t.weights.support.filter (fun i => (x.obj i).as=v)
  let B := t.weights.support.filter (fun i => (x.obj i).as=w)
  have hA : A.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  have hB : B.Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hw
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  let i := A.min' hA
  let j := B.min' hB
  obtain ⟨hi,hiv⟩ := Finset.mem_filter.mp (Finset.min'_mem A hA)
  obtain ⟨hj,hjw⟩ := Finset.mem_filter.mp (Finset.min'_mem B hB)
  have hne' : i≠j := fun he => hne (hiv.symm.trans ((congrArg (fun l => (x.obj l).as) he).trans hjw))
  rcases lt_or_gt_of_ne hne' with hlt|hgt
  · exact Or.inl ⟨hw,i,hi,hiv,fun k hk hkv => hlt.trans_le (Finset.min'_le B k (Finset.mem_filter.mpr ⟨hk,hkv⟩))⟩
  · exact Or.inr ⟨hv,j,hj,hjw,fun k hk hkv => hgt.trans_le (Finset.min'_le A k (Finset.mem_filter.mpr ⟨hk,hkv⟩))⟩

def codiscreteModelVertices : RealizationModel (codiscreteNerve V) → Finset V :=
  Quot.lift (fun r => simplexVertices r.2.1 r.2.2) (by intro a b h; cases h; apply simplexVertices_map)

def codiscreteModelPrecedes (v w : V) : RealizationModel (codiscreteNerve V) → Prop :=
  Quot.lift (fun r => simplexVertexPrecedes r.2.1 r.2.2 v w) (by
    intro a b h
    cases h
    exact propext (simplexVertexPrecedes_map _ _ _ _ _))

theorem codiscreteModelPrecedes_irr (z : RealizationModel (codiscreteNerve V)) (v : V) :
    ¬codiscreteModelPrecedes v v z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  exact simplexVertexPrecedes_irr x t v

theorem codiscreteModelPrecedes_trans (z : RealizationModel (codiscreteNerve V)) (v w a : V)
    (h : codiscreteModelPrecedes v w z) (g : codiscreteModelPrecedes w a z) : codiscreteModelPrecedes v a z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  exact simplexVertexPrecedes_trans x t h g

theorem codiscreteModelPrecedes_total (z : RealizationModel (codiscreteNerve V)) {v w : V}
    (hv : v∈codiscreteModelVertices z) (hw : w∈codiscreteModelVertices z) (hne : v≠w) :
    codiscreteModelPrecedes v w z ∨ codiscreteModelPrecedes w v z := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  exact simplexVertexPrecedes_total x t hv hw hne

def codiscreteVertexRank (z : RealizationModel (codiscreteNerve V)) (v : V) : ℕ :=
  ((codiscreteModelVertices z).filter (fun w => codiscreteModelPrecedes w v z)).card

theorem codiscreteVertexRank_lt (z : RealizationModel (codiscreteNerve V)) {v w : V}
    (hv : v∈codiscreteModelVertices z) (h : codiscreteModelPrecedes v w z) :
    codiscreteVertexRank z v < codiscreteVertexRank z w := by
  let A := (codiscreteModelVertices z).filter (fun a => codiscreteModelPrecedes a v z)
  let B := (codiscreteModelVertices z).filter (fun a => codiscreteModelPrecedes a w z)
  have hAB : A ⊆ B := by
    intro a ha
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,codiscreteModelPrecedes_trans z a v w (Finset.mem_filter.mp ha).2 h⟩
  have hvB : v∈B := Finset.mem_filter.mpr ⟨hv,h⟩
  have hnA : v∉A := fun he => codiscreteModelPrecedes_irr z v (Finset.mem_filter.mp he).2
  have hne : A≠B := fun e => hnA (e.symm ▸ hvB)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAB,hne⟩)

end Novikov
