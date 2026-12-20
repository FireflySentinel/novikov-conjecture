module

public import Novikov.BorelOrbitTransport
public import Novikov.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical unitInterval

namespace Novikov

variable {G S T : Type} [Group G] [MulAction G S] [MulAction G T]
variable {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']

theorem algebraicArrow_congr {s t : AlgebraicTransport.Obj G S} {g g' : G} (h : g = g')
    (e : g • s.point = t.point) (e' : g' • s.point = t.point) (a : ℂ) :
    algebraicArrow g e a = algebraicArrow g' e' a := by
  subst h
  rfl

theorem algebraicTransport_eqToHom_val {s t : AlgebraicTransport.Obj G S} (h : s = t) :
    (eqToHom h).val = 1 := by
  subst h
  rfl

structure BorelLabelling (G S Y : Type) [Group G] [MulAction G S] [TopologicalSpace Y] where
  model : C(Y, RealizationModel (groupNerve G))
  label : Y → S
  label_path : ∀ {y z : Y} (γ : Path.Homotopic.Quotient y z),
    (borelDeck G (γ.map model))⁻¹ • label y = label z

namespace BorelLabelling

variable (L : BorelLabelling G S Y)

theorem deck_refl (y : Y) :
    borelDeck G ((Path.Homotopic.Quotient.refl y).map L.model) = 1 :=
  borelDeck_refl G (L.model y)

theorem deck_trans {x y z : Y} (γ : Path.Homotopic.Quotient x y)
    (δ : Path.Homotopic.Quotient y z) :
    borelDeck G ((γ.trans δ).map L.model) =
      borelDeck G (γ.map L.model) * borelDeck G (δ.map L.model) := by
  have h : (γ.trans δ).map L.model = (γ.map L.model).trans (δ.map L.model) := by
    induction γ using Quotient.ind with
    | _ γ =>
      induction δ using Quotient.ind with
      | _ δ => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans γ δ L.model.continuous)
  rw [h, borelDeck_trans]

theorem deck_symm {y z : Y} (γ : Path.Homotopic.Quotient y z) :
    borelDeck G (γ.symm.map L.model) = (borelDeck G (γ.map L.model))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← L.deck_trans, Path.Homotopic.Quotient.trans_symm, L.deck_refl]

def baseFunctor : FundamentalGroupoid Y ⥤ AlgebraicTransport.Obj G S where
  obj y := ⟨L.label y.as⟩
  map γ := algebraicArrow (borelDeck G (Path.Homotopic.Quotient.map γ L.model))⁻¹
    (L.label_path γ) 1
  map_id y := by
    refine Subtype.ext ?_
    change MonoidAlgebra.single
      (borelDeck G ((Path.Homotopic.Quotient.refl y.as).map L.model))⁻¹ (1 : ℂ) = 1
    rw [L.deck_refl, inv_one, ← MonoidAlgebra.one_def]
  map_comp {x y z} γ δ := by
    refine Subtype.ext ?_
    change MonoidAlgebra.single
        (borelDeck G ((Path.Homotopic.Quotient.trans γ δ).map L.model))⁻¹ (1 : ℂ) =
      MonoidAlgebra.single (borelDeck G (Path.Homotopic.Quotient.map δ L.model))⁻¹ (1 : ℂ) *
        MonoidAlgebra.single (borelDeck G (Path.Homotopic.Quotient.map γ L.model))⁻¹ (1 : ℂ)
    rw [MonoidAlgebra.single_mul_single, mul_one, ← mul_inv_rev, L.deck_trans]

def functor : PathLinear Y ⥤ AlgebraicTransport.Obj G S :=
  CategoryTheory.Free.lift ℂ L.baseFunctor

instance functor_additive : L.functor.Additive := by
  unfold functor
  infer_instance

theorem functor_single {x x' : FundamentalGroupoid Y} (a : x ⟶ x') (c : ℂ) :
    L.functor.map (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x')
        (Finsupp.single a c) =
      algebraicArrow (borelDeck G (Path.Homotopic.Quotient.map a L.model))⁻¹
        (L.label_path a) c := by
  refine (CategoryTheory.Free.lift_map_single ℂ _ a c).trans ?_
  refine Subtype.ext ?_
  change c • MonoidAlgebra.single (borelDeck G (Path.Homotopic.Quotient.map a L.model))⁻¹ (1 : ℂ) =
    MonoidAlgebra.single _ c
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem functor_adj {X Z : PathLinear Y} (f : X ⟶ Z) :
    L.functor.map ((pathLinearAdjoint Y).adj X Z f) =
      (algebraicAdjointData G S).adj _ _ (L.functor.map f) := by
  let x : FundamentalGroupoid Y := X
  let x' : FundamentalGroupoid Y := Z
  change (x ⟶ x') →₀ ℂ at f
  change L.functor.map (X := CategoryTheory.Free.of ℂ x') (Y := CategoryTheory.Free.of ℂ x)
      (pathAdjointHom x x' f) =
    (algebraicAdjointData G S).adj (L.baseFunctor.obj x) (L.baseFunctor.obj x')
      (L.functor.map (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x') f)
  induction f using Finsupp.induction_linear with
  | zero =>
    refine (congrArg _ (map_zero (pathAdjointHom x x'))).trans
      ((Functor.map_zero L.functor _ _).trans (Eq.symm ?_))
    refine (congrArg _ (Functor.map_zero L.functor _ _)).trans (map_zero _)
  | add a b ha hb =>
    refine (congrArg _ (map_add (pathAdjointHom x x') a b)).trans
      ((L.functor.map_add).trans (Eq.symm ?_))
    refine (congrArg _ (L.functor.map_add)).trans ((map_add _ _ _).trans ?_)
    exact congrArg₂ (· + ·) ha.symm hb.symm
  | single a c =>
    refine (congrArg _ (pathAdjointHom_single a c)).trans
      ((L.functor_single (Groupoid.inv a) (star c)).trans (Eq.symm ?_))
    refine (congrArg _ (L.functor_single a c)).trans ?_
    refine (algebraicArrow_adjoint _ _ c).trans (algebraicArrow_congr ?_ _ _ _)
    exact congrArg Inv.inv (L.deck_symm a).symm

def chainMap : canonicalProjectiveStableChains (pathLinearAdjoint Y) ⟶
    algebraicTransportProjectiveChains G S :=
  projectiveStableMap strictProjectiveAdTransport L.functor (pathLinearAdjoint Y)
    (algebraicAdjointData G S) (fun f => L.functor_adj f)

end BorelLabelling

theorem pathLinearMap_comp_functor (L : BorelLabelling G S Y) (L' : BorelLabelling G T Y')
    (φ : S →[G] T) (g : C(Y, Y')) (hm : L'.model.comp g = L.model)
    (hl : ∀ y, L'.label (g y) = φ (L.label y)) :
    L.functor ⋙ AlgebraicTransport.mapObjects φ = pathLinearMap g ⋙ L'.functor := by
  have hobj : ∀ X : PathLinear Y, (L.functor ⋙ AlgebraicTransport.mapObjects φ).obj X =
      (pathLinearMap g ⋙ L'.functor).obj X := by
    intro X
    exact congrArg AlgebraicTransport.Obj.mk (hl (show FundamentalGroupoid Y from X).as).symm
  have key : ∀ (x x' : FundamentalGroupoid Y) (f : (x ⟶ x') →₀ ℂ),
      (L.functor.map (X := CategoryTheory.Free.of ℂ x) (Y := CategoryTheory.Free.of ℂ x') f).val =
        (L'.functor.map ((pathLinearMap g).map (X := CategoryTheory.Free.of ℂ x)
          (Y := CategoryTheory.Free.of ℂ x') f)).val := by
    intro x x' f
    induction f using Finsupp.induction_linear with
    | zero =>
      exact (congrArg Subtype.val (Functor.map_zero L.functor _ _)).trans
        ((congrArg Subtype.val ((congrArg (L'.functor.map) (Functor.map_zero (pathLinearMap g) _ _)).trans
          (Functor.map_zero L'.functor _ _))).symm)
    | add a b ha hb =>
      refine (congrArg Subtype.val L.functor.map_add).trans (Eq.trans ?_ (congrArg Subtype.val
        ((congrArg (L'.functor.map) (pathLinearMap g).map_add).trans L'.functor.map_add)).symm)
      exact congrArg₂ (· + ·) ha hb
    | single a c =>
      have hd : ∀ p : C(Y, RealizationModel (groupNerve G)), L'.model.comp g = p →
          borelDeck G (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map a g) L'.model) =
            borelDeck G (Path.Homotopic.Quotient.map a p) := by
        intro p hp
        subst hp
        have e : Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map a g) L'.model =
            Path.Homotopic.Quotient.map a (L'.model.comp g) := by
          induction a using Quotient.ind with
          | _ a => rfl
        exact congrArg (borelDeck G) e
      refine (congrArg Subtype.val (L.functor_single a c)).trans (Eq.trans ?_ (congrArg Subtype.val
        ((congrArg (L'.functor.map) (pathLinearMap_single g a c)).trans
          (L'.functor_single _ c))).symm)
      exact congrArg (fun h : G => MonoidAlgebra.single h⁻¹ c) (hd L.model hm).symm
  refine CategoryTheory.Functor.ext hobj fun X Z f => ?_
  refine Subtype.ext ((key _ _ f).trans ?_)
  change _ = ((eqToHom (hobj Z).symm).val *
      (L'.functor.map ((pathLinearMap g).map f)).val) * (eqToHom (hobj X)).val
  rw [algebraicTransport_eqToHom_val, algebraicTransport_eqToHom_val, one_mul, mul_one]
  rfl

end Novikov
