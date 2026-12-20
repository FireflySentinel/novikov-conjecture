module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

noncomputable section

open CategoryTheory Finsupp
open scoped Classical BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

def subgroupAverage (H : Subgroup G) [Fintype H] (A : Rep.{u} ℚ G) (a : A) : A :=
  (Fintype.card H : ℚ)⁻¹ • ∑ h : H, A.ρ h.val a

theorem subgroupAverage_fixed (H : Subgroup G) [Fintype H] (A : Rep.{u} ℚ G)
    (a : A) (h : H) : A.ρ h.val (subgroupAverage H A a) = subgroupAverage H A a := by
  unfold subgroupAverage
  rw [map_smul,map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun g : H => A.ρ g.val a)]
  apply Finset.sum_congr rfl
  intro g _
  change A.ρ h.val (A.ρ g.val a) = A.ρ (h.val*g.val) a
  rw [map_mul]
  rfl

theorem subgroupAverage_map (H : Subgroup G) [Fintype H] {A B : Rep.{u} ℚ G}
    (f : A ⟶ B) (a : A) : f.hom (subgroupAverage H A a) = subgroupAverage H B (f.hom a) := by
  unfold subgroupAverage
  rw [map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  exact Rep.hom_comm_apply f g.val a

theorem subgroupAverage_of_fixed (H : Subgroup G) [Fintype H] (A : Rep.{u} ℚ G)
    (a : A) (h : ∀ g : H, A.ρ g.val a=a) : subgroupAverage H A a=a := by
  unfold subgroupAverage
  simp only [h,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_smul]

section PermutationProjective

variable {X : Type u} [MulAction G X]

abbrev actionOrbit := MulAction.orbitRel.Quotient G X

def actionOrbitRepresentative (o : actionOrbit (G:=G) (X:=X)) : X := o.out

theorem actionOrbitRepresentative_class (o : actionOrbit (G:=G) (X:=X)) :
    (⟦actionOrbitRepresentative o⟧ : actionOrbit (G:=G) (X:=X))=o := Quotient.out_eq _

theorem actionOrbitRepresentative_reachable (x : X) :
    ∃ g : G, g • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X)) = x := by
  exact Quotient.exact (actionOrbitRepresentative_class (⟦x⟧ : actionOrbit (G:=G) (X:=X))).symm

def orbitTransportLabel (x : X) : G := Classical.choose (actionOrbitRepresentative_reachable (G:=G) x)

theorem orbitTransportLabel_spec (x : X) :
    orbitTransportLabel (G:=G) x • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X)) = x :=
  Classical.choose_spec (actionOrbitRepresentative_reachable (G:=G) x)

def orbitFixedLift (A : Rep.{u} ℚ G) (a : actionOrbit (G:=G) (X:=X) → A)
    (x : X) : A := A.ρ (orbitTransportLabel (G:=G) x) (a ⟦x⟧)

theorem orbitFixedLift_eq (A : Rep.{u} ℚ G) (a : actionOrbit (G:=G) (X:=X) → A)
    (ha : ∀ o (h : MulAction.stabilizer G (actionOrbitRepresentative o)), A.ρ h.val (a o)=a o)
    (x : X) (g : G)
    (hg : g • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X))=x) :
    orbitFixedLift A a x = A.ρ g (a ⟦x⟧) := by
  let t := orbitTransportLabel (G:=G) x
  have ht : t • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X))=x :=
    orbitTransportLabel_spec x
  let h : MulAction.stabilizer G (actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X))) :=
    ⟨t⁻¹*g,by
      change (t⁻¹*g) • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X)) = _
      calc
        (t⁻¹*g) • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X)) = t⁻¹ • x := by rw [mul_smul,hg]
        _ = t⁻¹ • (t • actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X))) := congrArg (fun z => t⁻¹ • z) ht.symm
        _ = _ := inv_smul_smul _ _⟩
  have he : t*h.val=g := by simp [h]
  change A.ρ t (a ⟦x⟧) = A.ρ g (a ⟦x⟧)
  rw [←he,map_mul]
  change A.ρ t (a ⟦x⟧) = A.ρ t (A.ρ h.val (a ⟦x⟧))
  rw [ha]

theorem orbitFixedLift_smul (A : Rep.{u} ℚ G) (a : actionOrbit (G:=G) (X:=X) → A)
    (ha : ∀ o (h : MulAction.stabilizer G (actionOrbitRepresentative o)), A.ρ h.val (a o)=a o)
    (g : G) (x : X) : orbitFixedLift A a (g • x) = A.ρ g (orbitFixedLift A a x) := by
  have he : (⟦g • x⟧ : actionOrbit (G:=G) (X:=X))=⟦x⟧ :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  rw [orbitFixedLift_eq A a ha (g • x) (g * orbitTransportLabel (G:=G) x) (by
    rw [he,mul_smul,orbitTransportLabel_spec]),he,map_mul]
  rfl

def permutationLinearMap (A : Rep.{u} ℚ G) (v : X → A) : MonoidAlgebra ℚ X →ₗ[ℚ] A :=
  (Finsupp.lsum ℚ (fun x => LinearMap.toSpanSingleton ℚ A (v x))).comp
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

omit [MulAction G X] in
theorem permutationLinearMap_single (A : Rep.{u} ℚ G) (v : X → A) (x : X) (r : ℚ) :
    permutationLinearMap A v (MonoidAlgebra.single x r) = r • v x := by
  rw [permutationLinearMap,LinearMap.comp_apply]
  change Finsupp.lsum ℚ (fun x => LinearMap.toSpanSingleton ℚ A (v x)) (Finsupp.single x r) = _
  simp

def permutationRepMap (A : Rep.{u} ℚ G) (v : X → A)
    (hv : ∀ (g : G) x, v (g • x)=A.ρ g (v x)) :
    Rep.ofMulAction ℚ G X ⟶ A :=
  Rep.ofHom ⟨permutationLinearMap A v, by
    intro g
    apply LinearMap.ext
    intro c
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [LinearMap.comp_apply,map_add] at ha hb ⊢; rw [ha,hb]
    | single x r =>
      change permutationLinearMap A v (Representation.ofMulAction ℚ G X g (MonoidAlgebra.single x r)) =
        A.ρ g (permutationLinearMap A v (MonoidAlgebra.single x r))
      rw [Representation.ofMulAction_single,permutationLinearMap_single,permutationLinearMap_single,hv,map_smul]⟩

theorem permutationRepMap_single (A : Rep.{u} ℚ G) (v : X→A)
    (hv : ∀ (g : G) x, v (g • x)=A.ρ g (v x)) (x : X) (r : ℚ) :
    (permutationRepMap A v hv).hom (MonoidAlgebra.single x r)=r • v x :=
  permutationLinearMap_single A v x r

theorem permutationRep_projective (hfin : ∀ x : X, Finite (MulAction.stabilizer G x)) :
    Projective (Rep.ofMulAction ℚ G X) := by
  constructor
  intro B C f e he
  have hs := (Rep.epi_iff_surjective e).mp he
  let value (o : actionOrbit (G:=G) (X:=X)) : C :=
    f.hom (MonoidAlgebra.single (actionOrbitRepresentative o) 1)
  have hpre (o : actionOrbit (G:=G) (X:=X)) : ∃ a : B, e.hom a=value o := hs (value o)
  choose pre hp using hpre
  let finiteStab (o : actionOrbit (G:=G) (X:=X)) :
      Fintype (MulAction.stabilizer G (actionOrbitRepresentative o)) :=
    @Fintype.ofFinite _ (hfin _)
  let avg (o : actionOrbit (G:=G) (X:=X)) : B :=
    subgroupAverage (MulAction.stabilizer G (actionOrbitRepresentative o)) B (pre o)
  have hfix (o : actionOrbit (G:=G) (X:=X))
      (h : MulAction.stabilizer G (actionOrbitRepresentative o)) : B.ρ h.val (avg o)=avg o :=
    subgroupAverage_fixed _ _ _ h
  have hmap (o : actionOrbit (G:=G) (X:=X)) : e.hom (avg o) = value o := by
    dsimp only [avg]
    rw [subgroupAverage_map,hp,subgroupAverage_of_fixed]
    intro h
    unfold value
    rw [← Rep.hom_comm_apply f h.val]
    change f.hom (Representation.ofMulAction ℚ G X h.val (MonoidAlgebra.single (actionOrbitRepresentative o) 1)) = _
    rw [Representation.ofMulAction_single]
    exact congrArg (fun z => f.hom (MonoidAlgebra.single z 1)) h.property
  let v := orbitFixedLift B avg
  have hv := orbitFixedLift_smul B avg hfix
  refine ⟨permutationRepMap B v hv,?_⟩
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha,hb]
  | single x r =>
    change e.hom ((permutationRepMap B v hv).hom (MonoidAlgebra.single x r)) =
      f.hom (MonoidAlgebra.single x r)
    rw [permutationRepMap_single,map_smul]
    change r • e.hom (B.ρ (orbitTransportLabel (G:=G) x) (avg ⟦x⟧)) = _
    rw [Rep.hom_comm_apply,hmap]
    unfold value
    rw [←Rep.hom_comm_apply f]
    change r • f.hom (Representation.ofMulAction ℚ G X (orbitTransportLabel (G:=G) x)
      (MonoidAlgebra.single (actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X))) 1)) = _
    rw [Representation.ofMulAction_single,orbitTransportLabel_spec,←map_smul]
    exact congrArg f.hom (by simp [MonoidAlgebra.smul_single])


def orbitPush : MonoidAlgebra ℚ X →ₗ[ℚ] (actionOrbit (G:=G) (X:=X) →₀ ℚ) :=
  (Finsupp.lmapDomain ℚ ℚ (fun x : X => (⟦x⟧ : actionOrbit (G:=G) (X:=X)))).comp
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp] theorem orbitPush_single (x : X) (r : ℚ) :
    orbitPush (G:=G) (MonoidAlgebra.single x r) =
      Finsupp.single (⟦x⟧ : actionOrbit (G:=G) (X:=X)) r := by
  simp [orbitPush]

theorem orbitPush_invariant (g : G) :
    (orbitPush (G:=G) (X:=X)).comp (Representation.ofMulAction ℚ G X g) = orbitPush := by
  apply LinearMap.ext
  intro c
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [LinearMap.comp_apply,map_add] at ha hb ⊢; rw [ha,hb]
  | single x r => simp [Representation.ofMulAction_single,MulAction.orbitRel.Quotient.quotient_smul_eq]

open Representation.Coinvariants

abbrev permutationCoinvariants :=
  Representation.Coinvariants (Representation.ofMulAction ℚ G X)

def permutationCoinvariantsMap :
    permutationCoinvariants (G:=G) (X:=X) →ₗ[ℚ] (actionOrbit (G:=G) (X:=X) →₀ ℚ) :=
  Representation.Coinvariants.lift _ orbitPush orbitPush_invariant

@[simp] theorem permutationCoinvariantsMap_single (x : X) (r : ℚ) :
    permutationCoinvariantsMap (G:=G)
      (Representation.Coinvariants.mk (Representation.ofMulAction ℚ G X) (MonoidAlgebra.single x r)) =
      Finsupp.single (⟦x⟧ : actionOrbit (G:=G) (X:=X)) r := by
  simp [permutationCoinvariantsMap]

def permutationCoinvariantsInverse :
    (actionOrbit (G:=G) (X:=X) →₀ ℚ) →ₗ[ℚ] permutationCoinvariants (G:=G) (X:=X) :=
  Finsupp.lsum ℚ fun o =>
    LinearMap.toSpanSingleton ℚ _ ((Representation.Coinvariants.mk (Representation.ofMulAction ℚ G X))
      (MonoidAlgebra.single (actionOrbitRepresentative o) 1))

@[simp] theorem permutationCoinvariantsInverse_single (o : actionOrbit (G:=G) (X:=X)) (r : ℚ) :
    permutationCoinvariantsInverse (Finsupp.single o r) =
      Representation.Coinvariants.mk (Representation.ofMulAction ℚ G X)
        (MonoidAlgebra.single (actionOrbitRepresentative o) r) := by
  rw [permutationCoinvariantsInverse,Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,←map_smul]
  congr 1
  simp [MonoidAlgebra.smul_single]

def permutationCoinvariantsEquiv :
    permutationCoinvariants (G:=G) (X:=X) ≃ₗ[ℚ] (actionOrbit (G:=G) (X:=X) →₀ ℚ) :=
  LinearEquiv.ofLinearMap permutationCoinvariantsMap permutationCoinvariantsInverse
    (by
      apply LinearMap.ext
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [LinearMap.comp_apply,map_add] at ha hb ⊢; rw [ha,hb]
      | single o r =>
        simp [actionOrbitRepresentative_class])
    (by
      apply LinearMap.ext
      intro x
      refine Representation.Coinvariants.induction_on x ?_
      intro c
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [LinearMap.comp_apply,map_add] at ha hb ⊢; rw [ha,hb]
      | single x r =>
        simp only [LinearMap.comp_apply,permutationCoinvariantsMap_single,permutationCoinvariantsInverse_single,LinearMap.id_apply]
        have h := Representation.Coinvariants.mk_self_apply (ρ:=Representation.ofMulAction ℚ G X)
          (orbitTransportLabel (G:=G) x) (MonoidAlgebra.single (actionOrbitRepresentative (⟦x⟧ : actionOrbit (G:=G) (X:=X))) r)
        rw [Representation.ofMulAction_single,orbitTransportLabel_spec] at h
        exact h.symm)

end PermutationProjective

end Novikov
