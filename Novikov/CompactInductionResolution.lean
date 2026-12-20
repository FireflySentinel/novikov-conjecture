module

public import Novikov.CosetStageInducedIso
public import Novikov.FiniteRestriction
public import Bost.KK.Orbit.Splitting
public import Bost.KK.Coproduct.Pullback
public import Bost.Analytic.RelativeResolution
public import Bost.MeyerNest.KKCone.Cofiber
public import Bost.KK.SuspensionFullyFaithful

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Bost.KK Bost.Analytic.Resolution Bost.MeyerNest

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

instance countableFiniteSubgroups : Countable (FiniteSubgroup G) := by
  classical
  let s (H : FiniteSubgroup G) : Finset G := by
    have : Finite H.1 := H.2
    exact (Set.toFinite (H.1 : Set G)).toFinset
  have hs (H : FiniteSubgroup G) : (s H : Set G) = H.1 := Set.Finite.coe_toFinset _
  apply Function.Injective.countable (f := s)
  intro H K e
  exact Subtype.ext (SetLike.coe_injective ((hs H).symm.trans ((congrArg (↑· : Finset G → Set G) e).trans (hs K))))

attribute [local instance] cosetCountable cosetDiscrete

local instance inputStar (X : Obj.{u} ℂ G) : Fact (Bost.Statement.IsCStar ℂ X.alg.carrier) :=
  ⟨X.admissible.2.1⟩

def cosetArrow (X : Obj.{u} ℂ G) (H : FiniteSubgroup G) : cosetStage X H ⟶ X :=
  Bost.KK.Orbit.counit (G ⧸ H.1) X

abbrev replacement (X : Obj.{u} ℂ G) := ∐ (cosetStage X)

def replacementMap (X : Obj.{u} ℂ G) : replacement X ⟶ X := Sigma.desc (cosetArrow X)

theorem replacementMap_split (X : Obj.{u} ℂ G) (H : FiniteSubgroup G) :
    IsSplitEpi ((restricted H).map (replacementMap X)) := by
  have hs : IsSplitEpi ((restricted H).map (cosetArrow X H)) := by
    apply Bost.KK.Orbit.split (G ⧸ H.1) X H.1 ((1 : G) : G ⧸ H.1)
    intro k
    change (k : G) ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H.1)
    rw [MulAction.stabilizer_quotient]
    exact k.property
  refine ⟨⟨⟨section_ ((restricted H).map (cosetArrow X H)) ≫
    (restricted H).map (Sigma.ι (cosetStage X) H), ?_⟩⟩⟩
  erw [Category.assoc, ← Functor.map_comp, replacementMap, Sigma.ι_comp_desc, IsSplitEpi.id]

inductive CompactGenerated : Obj.{u} ℂ G → Prop
  | induced (H : FiniteSubgroup G) (Y : Obj.{u} ℂ H.1) : CompactGenerated (compactInduced H Y)
  | iso {A B : Obj.{u} ℂ G} (e : A ≅ B) (h : CompactGenerated A) : CompactGenerated B
  | cofiber {A B Q : Obj.{u} ℂ G} (f : EquivHom A B) (e : Q.susp ≅ KKCone.obj f)
      (hA : CompactGenerated A) (hB : CompactGenerated B) : CompactGenerated Q
  | sum {ι : Type} [Countable ι] (A : ι → Obj.{u} ℂ G) (h : ∀ i, CompactGenerated (A i)) :
      CompactGenerated (∐ A)

def initial (A : Obj.{u} ℂ G) :
    RelativeProjectiveReplacement restricted CompactGenerated A where
  obj := replacement A
  toTarget := replacementMap A
  generated := CompactGenerated.sum _ (fun H => CompactGenerated.iso (cosetStageInducedIso A H).symm
    (CompactGenerated.induced H (A.res H.1)))
  sec H := by
    have := replacementMap_split A H
    exact section_ ((restricted H).map (replacementMap A))
  split H := by
    have := replacementMap_split A H
    exact IsSplitEpi.id ((restricted H).map (replacementMap A))

def presentation : Presentation (restricted.{u} (G := G)) CompactGenerated where
  replace := initial
  kernel f := by
    obtain ⟨K,u,hu,hk⟩ := KKCone.relative_kernel f
    exact ⟨K,u,hu,fun H a ha => hk H.1 a ha⟩
  cofiber := by
    intro E X q hE hX
    obtain ⟨r⟩ := nonempty_skandalisFactorization q
    let B := suspension.objPreimage (KKCone.obj r.η)
    let e : B.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
    have ht := CompactGenerated.iso (A := E) ⟨r.inv,ofHom r.θ,r.inv_hom,r.hom_inv⟩ hE
    obtain ⟨v,hv,hl,he⟩ := KKCone.relative_cofiber q r B e
    refine ⟨B,v,CompactGenerated.cofiber r.η e ht hX,hv,hl,?_⟩
    intro H hm
    exact he H.1 hm

theorem exists_compact_resolution (A : Obj.{u} ℂ G) :
    ∃ (P : Obj.{u} ℂ G) (D : P ⟶ A), CompactGenerated P ∧
      ∀ H : FiniteSubgroup G, IsIso ((restricted H).map D) :=
  exists_equivalence restricted presentation
    (fun H => Coproduct.restriction_preserves H.1) (fun A h => CompactGenerated.sum A h) A

theorem trivialOnFinite_of_susp {A : Obj.{u} ℂ G} (h : TrivialOnFinite A.susp) :
    TrivialOnFinite A := by
  intro H
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (suspension (G:=H.1) (𝕜:=ℂ)).map_injective
  rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]
  exact (IsZero.iff_id_eq_zero _).mp (h H)

theorem exists_localizing_triangle (A : Obj.{u} ℂ G) :
    ∃ (P N : Obj.{u} ℂ G) (f : EquivHom P A), CompactGenerated P ∧
      WeakMap (ofHom f) ∧ Nonempty (N.susp ≅ KKCone.obj f) ∧ TrivialOnFinite N := by
  obtain ⟨P,D,hP,hD⟩ := exists_compact_resolution A
  obtain ⟨r⟩ := nonempty_skandalisFactorization D
  have ht := CompactGenerated.iso (A := P) ⟨r.inv,ofHom r.θ,r.inv_hom,r.hom_inv⟩ hP
  have hw : WeakMap D := by
    intro K hK
    exact hD ⟨K,hK.finite_of_discrete.to_subtype⟩
  have hη := hw.factor r
  have hz := cone_trivialOnFinite r.η (fun H => by
    have : Finite H.1 := H.2
    exact hη.restrict H.1 (Set.toFinite (H.1 : Set G)).isCompact)
  let N := suspension.objPreimage (KKCone.obj r.η)
  let e : N.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
  refine ⟨r.src,N,r.η,ht,hη,⟨e⟩,trivialOnFinite_of_susp ?_⟩
  intro H
  exact (hz H).of_iso ((restricted H).mapIso e)

end Novikov.KK
