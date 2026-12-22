module

public import Novikov.SerreClass.GrassmannPontryagin
public import Novikov.SerreClass.PlaneStable
public import Novikov.SerreClass.Element.PlaneClass
public import Novikov.SerreClass.Projection.Statements
public import Novikov.LinearClassifying

@[expose] public section

noncomputable section

open Matrix Set Function Topology CategoryTheory AlgebraicTopology Novikov.PontryaginDef
open Novikov.HomotopySphere
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

theorem pullback_planeSum {q k d n i : ℕ} (hq : q = k+d) (hs : q+q = (k+k)+(d+d))
    (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) (deg : 4*(i+1) = n)
    (h h' : C(OnePoint (Fin n → ℝ), OrientedPlane q k)) :
    rationalCohomologyMap (TopCat.ofHom ((planeSum q k q k).comp (h.prodMk h'))) (4*(i+1))
        (planeTangentClass hs (c i)) =
      rationalCohomologyMap (TopCat.ofHom h) (4*(i+1)) (planeTangentClass hq (c i)) +
        rationalCohomologyMap (TopCat.ofHom h') (4*(i+1)) (planeTangentClass hq (c i)) := by
  have W := planeTangentClass_planeSum (i := i) hq hq hs c hc hn
  have e : TopCat.ofHom ((planeSum q k q k).comp (h.prodMk h')) =
      TopCat.ofHom (h.prodMk h') ≫ TopCat.ofHom (planeSum q k q k) := rfl
  have e1 : TopCat.ofHom h = TopCat.ofHom (h.prodMk h') ≫ TopCat.ofHom ContinuousMap.fst := rfl
  have e2 : TopCat.ofHom h' = TopCat.ofHom (h.prodMk h') ≫ TopCat.ofHom ContinuousMap.snd := rfl
  rw [e,cohomologyMap_comp,W,map_add,map_add,← cohomologyMap_comp,← cohomologyMap_comp,← e1,
    ← e2,map_sum,Finset.sum_eq_zero,add_zero]
  intro a _
  rw [rationalCupProduct_pullback,← cohomologyMap_comp,← e1]
  have : Subsingleton (rationalHomology (TopCat.of (OnePoint (Fin n → ℝ))) (4*(a.val+1))) :=
    subsingleton_rationalHomology_sphere n (4*(a.val+1)) (by omega)
      (by have := a.isLt; omega)
  have z : rationalCohomologyMap (TopCat.ofHom h) (4*(a.val+1))
      (planeTangentClass hq (c a.val)) = 0 :=
    LinearMap.ext fun w => by
      rw [Subsingleton.elim w 0,map_zero,LinearMap.zero_apply]
  rw [z]
  exact rationalCupProduct_zero_left ..

def loopClass {X : Type} [TopologicalSpace X] {x : X} (m N : ℕ)
    (p : rationalCohomology (TopCat.of X) N) :
    π_ (m+1) X x → rationalCohomology (TopCat.of (OnePoint (Fin (m+1) → ℝ))) N :=
  Quotient.lift (fun a => rationalCohomologyMap
      (TopCat.ofHom ((cubeSphereModel m).descLoop a)) N p)
    (fun a b r => cohomologyMap_homotopic ((cubeSphereModel m).homotopic_of_genLoop r _ _
      ((cubeSphereModel m).descLoop_map a) ((cubeSphereModel m).descLoop_map b)) _ _)

theorem loopClass_mk {X : Type} [TopologicalSpace X] {x : X} (m N : ℕ)
    (p : rationalCohomology (TopCat.of X) N) (F : C(OnePoint (Fin (m+1) → ℝ), X))
    (a : Ω^ (Fin (m+1)) X x) (ha : ∀ t, F (cubeCollapse (m+1) t) = a t) :
    loopClass m N p (Quotient.mk _ a) = rationalCohomologyMap (TopCat.ofHom F) N p := by
  refine cohomologyMap_homotopic ?_ _ _
  have e : (cubeSphereModel m).descLoop a = F := by
    refine ContinuousMap.ext fun s => ?_
    obtain ⟨t,rfl⟩ := (cubeSphereModel m).surj s
    rw [(cubeSphereModel m).descLoop_map]
    exact (ha t).symm
  rw [e]

theorem loopClass_mul {q k d m i : ℕ} (hq : q = k+d)
    (c : ∀ j : ℕ, LinearStableCochain (4*(j+1))) (hc : ∀ j, IsLinearStableCocycle (c j))
    (hn : ∀ j, LinearNormalizedPontryagin j (c j)) (deg : 4*(i+1) = m+1)
    (V : OrientedPlane q k) (a b : π_ (m+1) (OrientedPlane q k) V) :
    loopClass m (4*(i+1)) (planeTangentClass hq (c i)) (a * b) =
      loopClass m (4*(i+1)) (planeTangentClass hq (c i)) a +
        loopClass m (4*(i+1)) (planeTangentClass hq (c i)) b := by
  induction a, b using Quotient.inductionOn₂ with
  | h a b =>
    obtain ⟨c0,hc0⟩ := Quotient.exists_rep (s := GenLoop.Homotopic.setoid (Fin (m+1)) V)
      ((show π_ (m+1) (OrientedPlane q k) V from Quotient.mk _ a) *
        (show π_ (m+1) (OrientedPlane q k) V from Quotient.mk _ b))
    set A := (cubeSphereModel m).descLoop a with hA
    set B := (cubeSphereModel m).descLoop b with hB
    set C0 := (cubeSphereModel m).descLoop c0 with hC
    have split := class_planeSum (n := m) V a b
    have image : (show π_ (m+1) (OrientedPlane (q+q) (k+k))
            (planeSum q k q k (V,V)) from
          Quotient.mk _ (genLoopMap (stabilizeRight q k V) V c0)) =
        (show π_ (m+1) (OrientedPlane (q+q) (k+k))
            (planeSum q k q k (V,V)) from
          Quotient.mk _ (genLoopMap (stabilizeRight q k V) V a)) *
        (show π_ (m+1) (OrientedPlane (q+q) (k+k))
            (planeSum q k q k (V,V)) from
          Quotient.mk _ (genLoopMap (stabilizeRight q k V) V b)) := by
      have m1 := map_mul (homotopyGroupMap (stabilizeRight q k V) V m)
        (show π_ (m+1) (OrientedPlane q k) V from Quotient.mk _ a)
        (show π_ (m+1) (OrientedPlane q k) V from Quotient.mk _ b)
      rw [← hc0] at m1
      exact m1
    have same := Quotient.exact (split.trans image.symm)
    have homo : ((planeSum q k q k).comp (A.prodMk B)).Homotopic
        ((planeSum q k q k).comp (C0.prodMk (ContinuousMap.const _ V))) := by
      refine (cubeSphereModel m).homotopic_of_genLoop same _ _ (fun t => ?_) fun t => ?_
      · change planeSum q k q k (A (cubeCollapse (m+1) t),B (cubeCollapse (m+1) t)) =
          planeSum q k q k (a t,b t)
        rw [show A (cubeCollapse (m+1) t) = a t from (cubeSphereModel m).descLoop_map a t,
          show B (cubeCollapse (m+1) t) = b t from (cubeSphereModel m).descLoop_map b t]
      · change planeSum q k q k (C0 (cubeCollapse (m+1) t),V) =
          planeSum q k q k (c0 t,V)
        rw [show C0 (cubeCollapse (m+1) t) = c0 t from (cubeSphereModel m).descLoop_map c0 t]
    have hs : q+q = (k+k)+(d+d) := by omega
    have pull := cohomologyMap_homotopic homo (4*(i+1)) (planeTangentClass hs (c i))
    rw [pullback_planeSum (q := q) (k := k) (d := d) hq hs c hc hn deg,
      pullback_planeSum (q := q) (k := k) (d := d) hq hs c hc hn deg,
      cohomologyMap_const V _ (by omega),add_zero] at pull
    rw [← hc0]
    exact pull.symm

end Novikov.Serre
