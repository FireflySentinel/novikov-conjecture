module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov.Serre.AcyclicModels

variable {R : Type} [CommRing R]

universe u

abbrev Complexes (R : Type) [CommRing R] := TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ

structure ModelBasis (K : Complexes.{u} R) (n : ℕ) where
  model : TopCat.{u}
  element : (K.obj model).X n
  coeff : ∀ X : TopCat.{u}, (K.obj X).X n →ₗ[R] ((model ⟶ X) →₀ R)
  natural : ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (x : (K.obj X).X n),
    coeff Y ((K.map f).f n x) = Finsupp.mapDomain (· ≫ f) (coeff X x)
  expand : ∀ (X : TopCat.{u}) (x : (K.obj X).X n),
    Finsupp.linearCombination R (fun a : model ⟶ X => (K.map a).f n element) (coeff X x) = x

variable {K L : Complexes.{u} R}

abbrev NaturalFamily (K L : Complexes.{u} R) (n m : ℕ) :=
  { τ : ∀ X : TopCat.{u}, (K.obj X).X n →ₗ[R] (L.obj X).X m //
    ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (x : (K.obj X).X n),
      τ Y ((K.map f).f n x) = (L.map f).f m (τ X x) }

theorem map_comp_apply (K : Complexes.{u} R) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : (K.obj X).X n) : (K.map (f ≫ g)).f n x = (K.map g).f n ((K.map f).f n x) := by
  rw [K.map_comp]
  rfl

theorem map_d_apply (K : Complexes.{u} R) {X Y : TopCat.{u}} (f : X ⟶ Y) (n m : ℕ)
    (x : (K.obj X).X n) :
    (K.obj Y).d n m ((K.map f).f n x) = (K.map f).f m ((K.obj X).d n m x) :=
  ConcreteCategory.congr_hom ((K.map f).comm n m) x

theorem d_d_apply (C : ChainComplex (ModuleCat.{u} R) ℕ) (i j k : ℕ) (x : C.X i) :
    C.d j k (C.d i j x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d i j k) x

variable {n m : ℕ} (M : ModelBasis K n)

def ModelBasis.extend (b : (L.obj M.model).X m) : NaturalFamily K L n m :=
  ⟨fun X => (Finsupp.linearCombination R fun a : M.model ⟶ X => (L.map a).f m b) ∘ₗ M.coeff X, by
    intro X Y f x
    change Finsupp.linearCombination R (fun a : M.model ⟶ Y => (L.map a).f m b)
        (M.coeff Y ((K.map f).f n x)) =
      ((L.map f).f m).hom (Finsupp.linearCombination R (fun a : M.model ⟶ X => (L.map a).f m b)
        (M.coeff X x))
    rw [M.natural, Finsupp.linearCombination_mapDomain, Finsupp.apply_linearCombination]
    congr 2
    funext a
    exact map_comp_apply L a f m b⟩

theorem ModelBasis.extend_apply (b : (L.obj M.model).X m) (X : TopCat.{u}) (x : (K.obj X).X n) :
    (M.extend b).1 X x =
      Finsupp.linearCombination R (fun a : M.model ⟶ X => (L.map a).f m b) (M.coeff X x) :=
  rfl

theorem ModelBasis.ext_apply {X : TopCat.{u}} {V : Type u} [AddCommGroup V] [Module R V]
    {f g : (K.obj X).X n →ₗ[R] V}
    (h : ∀ a : M.model ⟶ X, f ((K.map a).f n M.element) = g ((K.map a).f n M.element))
    (x : (K.obj X).X n) : f x = g x := by
  rw [← M.expand X x, Finsupp.apply_linearCombination, Finsupp.apply_linearCombination]
  congr 2
  funext a
  exact h a

def Acyclic (L : Complexes.{u} R) (X : TopCat.{u}) : Prop :=
  ∀ (n : ℕ) (z : (L.obj X).X (n + 1)), (L.obj X).d (n + 1) n z = 0 →
    ∃ b : (L.obj X).X (n + 2), (L.obj X).d (n + 2) (n + 1) b = z

structure Partial (K L : Complexes.{u} R) (n : ℕ) where
  low : NaturalFamily K L n n
  high : NaturalFamily K L (n + 1) (n + 1)
  comm : ∀ (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
    (L.obj X).d (n + 1) n (high.1 X x) = low.1 X ((K.obj X).d (n + 1) n x)

theorem ModelBasis.extend_comm {n m : ℕ} (M : ModelBasis K (n + 1))
    (low : NaturalFamily K L n m) (b : (L.obj M.model).X (m + 1))
    (hb : (L.obj M.model).d (m + 1) m b = low.1 M.model ((K.obj M.model).d (n + 1) n M.element))
    (X : TopCat.{u}) (x : (K.obj X).X (n + 1)) :
    (L.obj X).d (m + 1) m ((M.extend b).1 X x) = low.1 X ((K.obj X).d (n + 1) n x) := by
  refine M.ext_apply (f := ((L.obj X).d (m + 1) m).hom ∘ₗ (M.extend b).1 X)
    (g := low.1 X ∘ₗ ((K.obj X).d (n + 1) n).hom) (fun a => ?_) x
  change (L.obj X).d (m + 1) m ((M.extend b).1 X ((K.map a).f (n + 1) M.element)) =
    low.1 X ((K.obj X).d (n + 1) n ((K.map a).f (n + 1) M.element))
  rw [(M.extend b).2, map_d_apply, map_d_apply, low.2]
  refine congrArg _ ?_
  have key : (L.obj M.model).d (m + 1) m ((M.extend b).1 M.model M.element) =
      low.1 M.model ((K.obj M.model).d (n + 1) n M.element) := by
    have h : ∀ a : M.model ⟶ M.model,
        (L.obj M.model).d (m + 1) m ((L.map a).f (m + 1) b) =
          (low.1 M.model ∘ₗ ((K.obj M.model).d (n + 1) n).hom) ((K.map a).f (n + 1) M.element) := by
      intro a
      change _ = low.1 M.model ((K.obj M.model).d (n + 1) n ((K.map a).f (n + 1) M.element))
      rw [map_d_apply, map_d_apply, low.2, hb]
    rw [M.extend_apply, Finsupp.apply_linearCombination]
    conv_rhs => rw [show (K.obj M.model).d (n + 1) n M.element =
      ((K.obj M.model).d (n + 1) n).hom M.element from rfl, ← LinearMap.comp_apply,
      ← M.expand M.model M.element, Finsupp.apply_linearCombination]
    congr 2
    funext a
    exact h a
  exact key

variable (basis : ∀ n, ModelBasis K n) (acyclic : ∀ n, Acyclic L (basis n).model)

include basis acyclic

theorem Partial.exists_next {n : ℕ} (p : Partial K L n) :
    ∃ q : Partial K L (n + 1), q.low = p.high := by
  let M := basis (n + 2)
  have hz : (L.obj M.model).d (n + 1) n (p.high.1 M.model ((K.obj M.model).d (n + 2) (n + 1)
      M.element)) = 0 := by
    rw [p.comm, d_d_apply, map_zero]
  obtain ⟨b, hb⟩ := acyclic (n + 2) n _ hz
  exact ⟨⟨p.high, M.extend b, M.extend_comm p.high b hb⟩, rfl⟩

theorem exists_chainMap (τ₀ : NaturalFamily K L 0 0)
    (h₀ : ∃ b : (L.obj (basis 1).model).X 1,
      (L.obj (basis 1).model).d 1 0 b = τ₀.1 _ ((K.obj (basis 1).model).d 1 0 (basis 1).element)) :
    ∃ τ : K ⟶ L, ∀ X, ((τ.app X).f 0).hom = τ₀.1 X := by
  obtain ⟨b, hb⟩ := h₀
  let start : Partial K L 0 := ⟨τ₀, (basis 1).extend b, (basis 1).extend_comm τ₀ b hb⟩
  let step : (n : ℕ) → Partial K L n → Partial K L (n + 1) := fun n p =>
    (p.exists_next basis acyclic).choose
  let seq : (n : ℕ) → Partial K L n := fun n => Nat.rec start step n
  have hseq : ∀ n, (seq (n + 1)).low = (seq n).high := fun n =>
    ((seq n).exists_next basis acyclic).choose_spec
  have hcomm : ∀ (n : ℕ) (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
      (L.obj X).d (n + 1) n ((seq (n + 1)).low.1 X x) =
        (seq n).low.1 X ((K.obj X).d (n + 1) n x) := by
    intro n X x
    rw [hseq]
    exact (seq n).comm X x
  refine ⟨{ app := fun X =>
              { f := fun n => ModuleCat.ofHom ((seq n).low.1 X)
                comm' := fun i n (hij : n + 1 = i) => by
                  subst hij
                  exact ModuleCat.hom_ext (LinearMap.ext (hcomm n X)) }
            naturality := fun X Y f => ?_ }, fun X => rfl⟩
  · exact HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext ((seq n).low.2 f))

theorem exists_homotopy (a b : K ⟶ L)
    (h₀ : ∃ c : (L.obj (basis 0).model).X 1, (L.obj (basis 0).model).d 1 0 c =
      (a.app _).f 0 (basis 0).element - (b.app _).f 0 (basis 0).element) (X : TopCat.{u}) :
    Nonempty (Homotopy (a.app X) (b.app X)) := by
  let e : (n : ℕ) → NaturalFamily K L n n := fun n =>
    ⟨fun X => ((a.app X).f n).hom - ((b.app X).f n).hom, fun {X Y} f x => by
      change (a.app Y).f n ((K.map f).f n x) - (b.app Y).f n ((K.map f).f n x) =
        (L.map f).f n ((a.app X).f n x - (b.app X).f n x)
      rw [map_sub]
      congr 1
      · exact ConcreteCategory.congr_hom (congrArg (fun q => q.f n) (a.naturality f)) x
      · exact ConcreteCategory.congr_hom (congrArg (fun q => q.f n) (b.naturality f)) x⟩
  have ed : ∀ (n : ℕ) (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
      (L.obj X).d (n + 1) n ((e (n + 1)).1 X x) = (e n).1 X ((K.obj X).d (n + 1) n x) := by
    intro n X x
    change (L.obj X).d (n + 1) n ((a.app X).f (n + 1) x - (b.app X).f (n + 1) x) =
      (a.app X).f n ((K.obj X).d (n + 1) n x) - (b.app X).f n ((K.obj X).d (n + 1) n x)
    rw [map_sub]
    congr 1
    · exact ConcreteCategory.congr_hom ((a.app X).comm (n + 1) n) x
    · exact ConcreteCategory.congr_hom ((b.app X).comm (n + 1) n) x
  have h0 : ∃ h : NaturalFamily K L 0 1, ∀ (X : TopCat.{u}) (x : (K.obj X).X 0),
      (L.obj X).d 1 0 (h.1 X x) = (e 0).1 X x := by
    obtain ⟨c, hc⟩ := h₀
    refine ⟨(basis 0).extend c, fun X x => ?_⟩
    refine (basis 0).ext_apply (f := ((L.obj X).d 1 0).hom ∘ₗ ((basis 0).extend c).1 X)
      (g := (e 0).1 X) (fun u => ?_) x
    change (L.obj X).d 1 0 (((basis 0).extend c).1 X ((K.map u).f 0 (basis 0).element)) =
      (e 0).1 X ((K.map u).f 0 (basis 0).element)
    rw [((basis 0).extend c).2, map_d_apply, (e 0).2]
    refine congrArg _ ?_
    rw [(basis 0).extend_apply, Finsupp.apply_linearCombination]
    conv_rhs => rw [← (basis 0).expand _ (basis 0).element, Finsupp.apply_linearCombination]
    congr 2
    funext v
    change (L.obj _).d 1 0 ((L.map v).f 1 c) = (e 0).1 _ ((K.map v).f 0 (basis 0).element)
    rw [map_d_apply, (e 0).2, hc]
    rfl
  have next : ∀ (n : ℕ) (h : NaturalFamily K L n (n + 1)),
      (∀ (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
        (L.obj X).d (n + 1) n ((e (n + 1)).1 X x - h.1 X ((K.obj X).d (n + 1) n x)) = 0) →
      ∃ h' : NaturalFamily K L (n + 1) (n + 2), ∀ (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
        (L.obj X).d (n + 2) (n + 1) (h'.1 X x) =
          (e (n + 1)).1 X x - h.1 X ((K.obj X).d (n + 1) n x) := by
    intro n h hz
    let M := basis (n + 1)
    obtain ⟨c, hc⟩ := acyclic (n + 1) n _ (hz M.model M.element)
    let low : NaturalFamily K L n (n + 1) := h
    refine ⟨M.extend c, fun X x => ?_⟩
    let target : (K.obj X).X (n + 1) →ₗ[R] (L.obj X).X (n + 1) :=
      (e (n + 1)).1 X - h.1 X ∘ₗ ((K.obj X).d (n + 1) n).hom
    have tnat : ∀ {Y Z : TopCat.{u}} (f : Y ⟶ Z) (y : (K.obj Y).X (n + 1)),
        (e (n + 1)).1 Z ((K.map f).f (n + 1) y) -
            h.1 Z ((K.obj Z).d (n + 1) n ((K.map f).f (n + 1) y)) =
          (L.map f).f (n + 1) ((e (n + 1)).1 Y y - h.1 Y ((K.obj Y).d (n + 1) n y)) := by
      intro Y Z f y
      rw [map_sub, (e (n + 1)).2, map_d_apply, h.2]
    refine M.ext_apply (f := ((L.obj X).d (n + 2) (n + 1)).hom ∘ₗ (M.extend c).1 X)
      (g := target) (fun u => ?_) x
    change (L.obj X).d (n + 2) (n + 1) ((M.extend c).1 X ((K.map u).f (n + 1) M.element)) =
      (e (n + 1)).1 X ((K.map u).f (n + 1) M.element) -
        h.1 X ((K.obj X).d (n + 1) n ((K.map u).f (n + 1) M.element))
    rw [(M.extend c).2, map_d_apply, tnat]
    refine congrArg _ ?_
    rw [M.extend_apply, Finsupp.apply_linearCombination]
    have expand : (e (n + 1)).1 M.model M.element -
        h.1 M.model ((K.obj M.model).d (n + 1) n M.element) =
        ((e (n + 1)).1 M.model - h.1 M.model ∘ₗ ((K.obj M.model).d (n + 1) n).hom)
          M.element := rfl
    rw [expand]
    conv_rhs => rw [← M.expand M.model M.element, Finsupp.apply_linearCombination]
    congr 2
    funext v
    change (L.obj M.model).d (n + 2) (n + 1) ((L.map v).f (n + 2) c) =
      (e (n + 1)).1 M.model ((K.map v).f (n + 1) M.element) -
        h.1 M.model ((K.obj M.model).d (n + 1) n ((K.map v).f (n + 1) M.element))
    rw [map_d_apply, hc, tnat]
  let Good (n : ℕ) (h : NaturalFamily K L n (n + 1)) : Prop :=
    ∀ (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
      (L.obj X).d (n + 1) n ((e (n + 1)).1 X x - h.1 X ((K.obj X).d (n + 1) n x)) = 0
  have good0 : ∀ h : NaturalFamily K L 0 1,
      (∀ (X : TopCat.{u}) (x : (K.obj X).X 0), (L.obj X).d 1 0 (h.1 X x) = (e 0).1 X x) →
      Good 0 h := by
    intro h hh X x
    rw [map_sub, ed, hh, sub_self]
  have goodS : ∀ (n : ℕ) (h : NaturalFamily K L n (n + 1))
      (h' : NaturalFamily K L (n + 1) (n + 2)),
      (∀ (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
        (L.obj X).d (n + 2) (n + 1) (h'.1 X x) =
          (e (n + 1)).1 X x - h.1 X ((K.obj X).d (n + 1) n x)) →
      Good (n + 1) h' := by
    intro n h h' hh X x
    rw [map_sub, ed, hh, d_d_apply, map_zero, sub_zero, sub_self]
  obtain ⟨s0, hs0⟩ := h0
  let seq : (n : ℕ) → { h : NaturalFamily K L n (n + 1) // Good n h } := fun n =>
    Nat.rec ⟨s0, good0 s0 hs0⟩
      (fun n p => ⟨(next n p.1 p.2).choose,
        goodS n p.1 _ (next n p.1 p.2).choose_spec⟩) n
  have seq_succ : ∀ (n : ℕ) (X : TopCat.{u}) (x : (K.obj X).X (n + 1)),
      (L.obj X).d (n + 2) (n + 1) ((seq (n + 1)).1.1 X x) =
        (e (n + 1)).1 X x - (seq n).1.1 X ((K.obj X).d (n + 1) n x) := fun n =>
    (next n (seq n).1 (seq n).2).choose_spec
  let hom : (i j : ℕ) → (K.obj X).X i ⟶ (L.obj X).X j := fun i j =>
    if h : i + 1 = j then ModuleCat.ofHom ((seq i).1.1 X) ≫ eqToHom (by rw [h]) else 0
  have hom_succ : ∀ i, hom i (i + 1) = ModuleCat.ofHom ((seq i).1.1 X) := by
    intro i
    simp only [hom, dite_eq_left, eqToHom_refl, Category.comp_id]
  refine ⟨{ hom := hom, zero := fun i j hij => dite_eq_right hij, comm := fun i => ?_ }⟩
  cases i with
  | zero =>
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, hom_succ, zero_add]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (a.app X).f 0 x = (L.obj X).d 1 0 ((seq 0).1.1 X x) + (b.app X).f 0 x
    have : (L.obj X).d 1 0 ((seq 0).1.1 X x) = (a.app X).f 0 x - (b.app X).f 0 x := hs0 X x
    rw [this, sub_add_cancel]
  | succ n =>
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, hom_succ, hom_succ]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (a.app X).f (n + 1) x = (seq n).1.1 X ((K.obj X).d (n + 1) n x) +
      (L.obj X).d (n + 2) (n + 1) ((seq (n + 1)).1.1 X x) + (b.app X).f (n + 1) x
    rw [seq_succ]
    change _ = (seq n).1.1 X ((K.obj X).d (n + 1) n x) +
      ((a.app X).f (n + 1) x - (b.app X).f (n + 1) x -
        (seq n).1.1 X ((K.obj X).d (n + 1) n x)) + (b.app X).f (n + 1) x
    abel

end Novikov.Serre.AcyclicModels
