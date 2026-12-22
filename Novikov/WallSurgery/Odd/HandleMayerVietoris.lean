module

public import Novikov.WallSurgery.Odd.HandleModel
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Even (sphereClass)
open Novikov.SmoothCobordism (HandleSphere)

section Helpers

variable {X : Type*} [TopologicalSpace X]

def handleCoverInterMap (U V : Set X) :
    ChainMap (singularComplex ℤ (↥(U∩V))) ((Chains.supportedComplex ℤ U) ⊓ (Chains.supportedComplex ℤ V)).complex :=
  (Subcomplex.inclusionOfLE (show Chains.supportedComplex ℤ (U∩V) ≤
    Chains.supportedComplex ℤ U ⊓ Chains.supportedComplex ℤ V from (Chains.supportedComplex_inter (R := ℤ) (A := U) (B := V)).le)).comp
      (Chains.subspaceMap ℤ (U∩V))

lemma handleCoverInterMap_quasiIso (U V : Set X) :
    (handleCoverInterMap U V).QuasiIso := by
  unfold handleCoverInterMap
  apply ChainMap.quasiIso_comp
  · apply Chains.quasiIso_subspaceMap
  · apply ChainMap.quasiIso_of_bijective
    intro n
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun x : ((Chains.supportedComplex ℤ U) ⊓ (Chains.supportedComplex ℤ V)).complex.M n => x.val) h)
    · intro z
      obtain ⟨z,hz⟩ := z
      refine ⟨⟨z,?_⟩,rfl⟩
      rwa [Chains.supportedComplex_inter (R := ℤ) (A := U) (B := V)]

def handleCoverInterEquiv (U V : Set X) (n : ℕ) :
    Homology ℤ (↥(U∩V)) n ≃ₗ[ℤ] ((Chains.supportedComplex ℤ U) ⊓ (Chains.supportedComplex ℤ V)).complex.Homology n :=
  (handleCoverInterMap U V).homologyEquiv (handleCoverInterMap_quasiIso U V) n

def handleCoverSumEquiv (U V : Set X) (n : ℕ) :
    (OAI.Topology.SingularHomology.DirectSum.complex (Chains.supportedComplex ℤ U).complex
      (Chains.supportedComplex ℤ V).complex).Homology n ≃ₗ[ℤ] (Homology ℤ (↥U) n × Homology ℤ (↥V) n) :=
  (OAI.Topology.SingularHomology.DirectSum.homologyEquiv _ _ n).trans
    ((Excision.subspaceEquiv ℤ (U := U) n).symm.prodCongr (Excision.subspaceEquiv ℤ (U := V) n).symm)

def handleCoverInterInclusionLeft (U V : Set X) : C(↥(U∩V),↥U) :=
  ⟨fun q => ⟨q.val,q.property.1⟩,continuous_subtype_val.subtype_mk _⟩

def handleCoverInterInclusionRight (U V : Set X) : C(↥(U∩V),↥V) :=
  ⟨fun q => ⟨q.val,q.property.2⟩,continuous_subtype_val.subtype_mk _⟩

lemma handleMayerVietoris_coverLeft (U V : Set X) (n : ℕ)
    (z : Homology ℤ (↥(U∩V)) n) :
    (handleCoverSumEquiv U V n
      ((Subcomplex.signedDiagonal (Chains.supportedComplex ℤ U) (Chains.supportedComplex ℤ V)).homologyMap n
        (handleCoverInterEquiv U V n z))).1 =
      Homology.map ℤ (handleCoverInterInclusionLeft U V) n z := by
  obtain ⟨c,h,rfl⟩ := (singularComplex ℤ (↥(U∩V))).exists_representative n z
  apply (Excision.subspaceEquiv ℤ (U := U) n).injective
  change (Excision.subspaceEquiv ℤ (U := U) n)
      ((Excision.subspaceEquiv ℤ (U := U) n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [ChainMap.homologyMap_cycleClass]
  apply congrArg ((Chains.supportedComplex ℤ U).complex.quotientMap n)
  apply Subtype.ext
  apply Subtype.ext
  change Chains.push ℤ (Chains.inclusion (U∩V)) n c =
    Chains.push ℤ (Chains.inclusion U) n (Chains.push ℤ (handleCoverInterInclusionLeft U V) n c)
  rw (transparency := .default) [push_comp]
  rfl

lemma handleMayerVietoris_coverRight (U V : Set X) (n : ℕ)
    (z : Homology ℤ (↥(U∩V)) n) :
    (handleCoverSumEquiv U V n
      ((Subcomplex.signedDiagonal (Chains.supportedComplex ℤ U) (Chains.supportedComplex ℤ V)).homologyMap n
        (handleCoverInterEquiv U V n z))).2 =
      -Homology.map ℤ (handleCoverInterInclusionRight U V) n z := by
  obtain ⟨c,h,rfl⟩ := (singularComplex ℤ (↥(U∩V))).exists_representative n z
  apply (Excision.subspaceEquiv ℤ (U := V) n).injective
  change (Excision.subspaceEquiv ℤ (U := V) n)
      ((Excision.subspaceEquiv ℤ (U := V) n).symm _) = _
  rw [LinearEquiv.apply_symm_apply,map_neg]
  simp only [Complex.cycleClass]
  rw [←map_neg]
  apply congrArg ((Chains.supportedComplex ℤ V).complex.quotientMap n)
  apply Subtype.ext
  apply Subtype.ext
  simp only [map_neg,Submodule.coe_neg]
  change -(Chains.push ℤ (Chains.inclusion (U∩V)) n c) =
    -(Chains.push ℤ (Chains.inclusion V) n (Chains.push ℤ (handleCoverInterInclusionRight U V) n c))
  rw (transparency := .default) [push_comp]
  rfl

end Helpers

section MayerVietoris

theorem eq_zero_of_mayerVietoris {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ) [Subsingleton (Homology ℤ X (n + 1))]
    (z : Homology ℤ (↥(U ∩ V)) n)
    (h₁ : Homology.map ℤ (handleCoverInterInclusionLeft U V) n z = 0)
    (h₂ : Homology.map ℤ (handleCoverInterInclusionRight U V) n z = 0) : z = 0 := by
  let s := Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U) (Chains.supportedComplex ℤ V)
  set e := handleCoverInterEquiv U V n with he
  have h₃ : (Subcomplex.signedDiagonal (Chains.supportedComplex ℤ U)
      (Chains.supportedComplex ℤ V)).homologyMap n (e z) = 0 := by
    refine (handleCoverSumEquiv U V n).injective (Prod.ext ?_ ?_)
    · rw [handleMayerVietoris_coverLeft, h₁, map_zero, Prod.fst_zero]
    · rw [handleMayerVietoris_coverRight, h₂, map_zero, neg_zero, Prod.snd_zero]
  obtain ⟨a, ha⟩ := (s.exact_left n (e z)).1 h₃
  have h₄ : a = 0 := by
    have : Subsingleton (Homology ℤ X (n + 1)) := inferInstance
    exact (Excision.coverEquiv ℤ hU hV hcov (n + 1)).injective.eq_iff.1
      (Subsingleton.elim _ _)
  rw [h₄, map_zero] at ha
  exact e.injective (ha.symm.trans (map_zero e).symm)

theorem coverEquiv_sumMap {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ) (a : Homology ℤ (↥U) n)
    (b : Homology ℤ (↥V) n) :
    Excision.coverEquiv ℤ hU hV hcov n ((Subcomplex.sumMap (Chains.supportedComplex ℤ U)
      (Chains.supportedComplex ℤ V)).homologyMap n ((handleCoverSumEquiv U V n).symm (a, b))) =
      Homology.map ℤ ⟨Subtype.val, continuous_subtype_val⟩ n a +
        Homology.map ℤ ⟨Subtype.val, continuous_subtype_val⟩ n b := by
  obtain ⟨c, h, rfl⟩ := (singularComplex ℤ (↥U)).exists_representative n a
  obtain ⟨d, h', rfl⟩ := (singularComplex ℤ (↥V)).exists_representative n b
  have h0 : ((Chains.subspaceMap ℤ U).f n c, (Chains.subspaceMap ℤ V).f n d) ∈
      (DirectSum.complex (Chains.supportedComplex ℤ U).complex
        (Chains.supportedComplex ℤ V).complex).cycles n :=
    (DirectSum.mem_cycles _ _ n _).2
      ⟨(Chains.subspaceMap ℤ U).maps_cycles h, (Chains.subspaceMap ℤ V).maps_cycles h'⟩
  have hy : (handleCoverSumEquiv U V n).symm ((singularComplex ℤ (↥U)).cycleClass c h,
      (singularComplex ℤ (↥V)).cycleClass d h') =
        (DirectSum.complex (Chains.supportedComplex ℤ U).complex
          (Chains.supportedComplex ℤ V).complex).cycleClass _ h0 := by
    refine (LinearEquiv.symm_apply_eq _).2 (Prod.ext ?_ ?_)
    · change _ = (Excision.subspaceEquiv ℤ (U := U) n).symm _
      exact ((LinearEquiv.symm_apply_eq _).2 rfl).symm
    · change _ = (Excision.subspaceEquiv ℤ (U := V) n).symm _
      exact ((LinearEquiv.symm_apply_eq _).2 rfl).symm
  rw [hy]
  change _ = (singularComplex ℤ X).cycleClass ((Chains.push ℤ (Chains.inclusion U) n) c) _ +
    (singularComplex ℤ X).cycleClass ((Chains.push ℤ (Chains.inclusion V) n) d) _
  refine Eq.trans ?_ ((singularComplex ℤ X).cycleClass_add _ _)
  exact congrArg ((singularComplex ℤ X).quotientMap n) (Subtype.ext rfl)

theorem mayerVietoris_descent {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    (U V : Set X) (U' V' : Set X') (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hcov' : U' ∪ V' = univ) (f : C(X, X'))
    (hfU : MapsTo f U U') (hfV : MapsTo f V V') (g : C(↥(U ∩ V), ↥(U' ∩ V')))
    (hg : ∀ x, (g x).1 = f x.1) (n : ℕ) (z : Homology ℤ X (n + 1))
    (hz : Homology.map ℤ f (n + 1) z = 0) :
    ∃ w : Homology ℤ (↥(U ∩ V)) n,
      Homology.map ℤ (handleCoverInterInclusionLeft U V) n w = 0 ∧
        Homology.map ℤ (handleCoverInterInclusionRight U V) n w = 0 ∧
          Homology.map ℤ g n w = 0 ∧
            (w = 0 → ∃ (a : Homology ℤ (↥U) (n + 1)) (b : Homology ℤ (↥V) (n + 1)),
              z = Homology.map ℤ ⟨Subtype.val, continuous_subtype_val⟩ (n + 1) a +
                Homology.map ℤ ⟨Subtype.val, continuous_subtype_val⟩ (n + 1) b) := by
  set A := Chains.supportedComplex ℤ U with hA
  set B := Chains.supportedComplex ℤ V with hB
  set A' := Chains.supportedComplex ℤ U' with hA'
  set B' := Chains.supportedComplex ℤ V' with hB'
  let s := Subcomplex.shortExact_sum A B
  let t := Subcomplex.shortExact_sum A' B'
  set F := inducedMap ℤ f with hF
  have hFA : ∀ m, ∀ x ∈ A.chains m, F.f m x ∈ A'.chains m := fun m x hx =>
    Chains.push_supportedIn ℤ f hfU m hx
  have hFB : ∀ m, ∀ x ∈ B.chains m, F.f m x ∈ B'.chains m := fun m x hx =>
    Chains.push_supportedIn ℤ f hfV m hx
  let a : ChainMap (A ⊓ B).complex (A' ⊓ B').complex :=
    ⟨fun m => (F.f m).restrict fun x hx => ⟨hFA m x hx.1, hFB m x hx.2⟩,
      fun m x => Subtype.ext (F.comm m x.1)⟩
  let b : ChainMap (DirectSum.complex A.complex B.complex)
      (DirectSum.complex A'.complex B'.complex) :=
    ⟨fun m => ((F.f m).restrict (hFA m)).prodMap ((F.f m).restrict (hFB m)),
      fun m x => Prod.ext (Subtype.ext (F.comm m x.1.1)) (Subtype.ext (F.comm m x.2.1))⟩
  let c : ChainMap (A ⊔ B).complex (A' ⊔ B').complex :=
    ⟨fun m => (F.f m).restrict fun x hx => by
        obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
        rw [map_add]
        exact Submodule.add_mem_sup (hFA m y hy) (hFB m v hv),
      fun m x => Subtype.ext (F.comm m x.1)⟩
  have k₁ : (Subcomplex.signedDiagonal A' B').comp a = b.comp (Subcomplex.signedDiagonal A B) :=
    ChainMap.ext (funext fun m => LinearMap.ext fun x =>
      Prod.ext (Subtype.ext rfl) (Subtype.ext (map_neg (F.f m) x.1).symm))
  have k₂ : (Subcomplex.sumMap A' B').comp b = c.comp (Subcomplex.sumMap A B) :=
    ChainMap.ext (funext fun m => LinearMap.ext fun x =>
      Subtype.ext (map_add (F.f m) x.1.1 x.2.1).symm)
  set y := (Excision.coverEquiv ℤ hU hV hcov (n + 1)).symm z with hy
  have hcy : c.homologyMap (n + 1) y = 0 := by
    refine (Excision.coverEquiv ℤ hU' hV' hcov' (n + 1)).injective (Eq.trans ?_ (map_zero _).symm)
    have h : ∀ v, Excision.coverEquiv ℤ hU' hV' hcov' (n + 1) (c.homologyMap (n + 1) v) =
        F.homologyMap (n + 1) (Excision.coverEquiv ℤ hU hV hcov (n + 1) v) := by
      intro v
      obtain ⟨e, he, rfl⟩ := (A ⊔ B).complex.exists_representative (n + 1) v
      rfl
    refine (h y).trans ?_
    rw [hy, LinearEquiv.apply_symm_apply]
    exact hz
  set e := handleCoverInterEquiv U V n with he
  have h0 : (Subcomplex.signedDiagonal (Chains.supportedComplex ℤ U)
      (Chains.supportedComplex ℤ V)).homologyMap n (s.connecting n y) = 0 :=
    (s.exact_left n).apply_apply_eq_zero y
  refine ⟨e.symm (s.connecting n y), ?_, ?_, ?_, ?_⟩
  · have h := handleMayerVietoris_coverLeft U V n (e.symm (s.connecting n y))
    rw [← he, LinearEquiv.apply_symm_apply, h0, map_zero] at h
    exact h.symm
  · have h := handleMayerVietoris_coverRight U V n (e.symm (s.connecting n y))
    rw [← he, LinearEquiv.apply_symm_apply, h0, map_zero] at h
    exact neg_eq_zero.1 h.symm
  · refine (handleCoverInterEquiv U' V' n).injective (Eq.trans ?_ (map_zero _).symm)
    have h : ∀ v, handleCoverInterEquiv U' V' n (Homology.map ℤ g n v) =
        a.homologyMap n (e v) := by
      intro v
      obtain ⟨d, hd, rfl⟩ := (singularComplex ℤ (↥(U ∩ V))).exists_representative n v
      refine congrArg ((A' ⊓ B').complex.quotientMap n) (Subtype.ext (Subtype.ext ?_))
      change Chains.push ℤ (Chains.inclusion (U' ∩ V')) n (Chains.push ℤ g n d) =
        Chains.push ℤ f n (Chains.push ℤ (Chains.inclusion (U ∩ V)) n d)
      have hc : (Chains.inclusion (U' ∩ V')).comp g = f.comp (Chains.inclusion (U ∩ V)) :=
        ContinuousMap.ext hg
      rw (transparency := .default) [push_comp, push_comp, hc]
    refine (h _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
    have hn := LinearMap.congr_fun (s.connecting_natural t k₁ k₂ n) y
    change t.connecting n (c.homologyMap (n + 1) y) = a.homologyMap n (s.connecting n y) at hn
    rw [hcy, map_zero] at hn
    exact hn.symm
  · intro hw
    have h₀ : s.connecting n y = 0 := by
      have h := congrArg e hw
      rwa [LinearEquiv.apply_symm_apply, map_zero] at h
    obtain ⟨v, hv⟩ := (s.exact_right n y).1 h₀
    set p := handleCoverSumEquiv U V (n + 1) v with hp
    refine ⟨p.1, p.2, ?_⟩
    rw [← coverEquiv_sumMap U V hU hV hcov (n + 1) p.1 p.2, Prod.mk.eta, hp,
      LinearEquiv.symm_apply_apply, hv, hy, LinearEquiv.apply_symm_apply]

theorem exists_of_mayerVietoris {X : Type*} [TopologicalSpace X] (U V : Set X) (hU : IsOpen U)
    (hV : IsOpen V) (hcov : U ∪ V = univ) (n : ℕ) (z : Homology ℤ (↥U) n)
    (hz : Homology.map ℤ ⟨Subtype.val, continuous_subtype_val⟩ n z = 0) :
    ∃ w : Homology ℤ (↥(U ∩ V)) n,
      Homology.map ℤ (handleCoverInterInclusionLeft U V) n w = z ∧
        Homology.map ℤ (handleCoverInterInclusionRight U V) n w = 0 := by
  let s := Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U) (Chains.supportedComplex ℤ V)
  set y := (handleCoverSumEquiv U V n).symm (z, 0) with hy
  have h₁ : (Subcomplex.sumMap (Chains.supportedComplex ℤ U)
      (Chains.supportedComplex ℤ V)).homologyMap n y = 0 := by
    refine (Excision.coverEquiv ℤ hU hV hcov n).injective ?_
    refine Eq.trans ?_ (map_zero _).symm
    rw [hy, coverEquiv_sumMap U V hU hV hcov, map_zero, add_zero]
    exact hz
  obtain ⟨v, hv⟩ := (s.exact_middle n y).1 h₁
  refine ⟨(handleCoverInterEquiv U V n).symm v, ?_, ?_⟩
  · have h := handleMayerVietoris_coverLeft U V n ((handleCoverInterEquiv U V n).symm v)
    rw [LinearEquiv.apply_symm_apply, hv, hy, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  · have h := handleMayerVietoris_coverRight U V n ((handleCoverInterEquiv U V n).symm v)
    rw [LinearEquiv.apply_symm_apply, hv, hy, LinearEquiv.apply_symm_apply] at h
    exact neg_eq_zero.1 h.symm

theorem sphereImage_const {Z : Type*} [TopologicalSpace Z] {k : ℕ} (hk : 1 ≤ k) (x : Z) :
    (sphereImage (ContinuousMap.const (HandleSphere (k + 1)) x) : Homology ℤ Z k) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have : Subsingleton (Homology ℤ PUnit.{1} (m + 1)) := Chains.subsingleton_of_contractible ℤ m
  have h : ContinuousMap.const (HandleSphere (m + 1 + 1)) x =
      (ContinuousMap.const PUnit.{1} x).comp
        (ContinuousMap.const (HandleSphere (m + 1 + 1)) PUnit.unit) := rfl
  rw [sphereImage, h, inducedMap_comp, ChainMap.homologyMap_comp, LinearMap.comp_apply,
    Subsingleton.elim ((inducedMap ℤ (ContinuousMap.const (HandleSphere (m + 1 + 1))
      PUnit.unit.{1})).homologyMap (m + 1) (sphereClass (m + 1))) 0, map_zero]

theorem sphereImage_comp {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {k : ℕ}
    (g : C(X, Z)) (f : C(HandleSphere (k + 1), X)) :
    (sphereImage (g.comp f) : Homology ℤ Z k) = (inducedMap ℤ g).homologyMap k (sphereImage f) := by
  rw [sphereImage, sphereImage, inducedMap_comp, ChainMap.homologyMap_comp]
  rfl

theorem sphereImage_homotopic {Z : Type*} [TopologicalSpace Z] {k : ℕ}
    {f g : C(HandleSphere (k + 1), Z)} (h : f.Homotopic g) :
    (sphereImage f : Homology ℤ Z k) = sphereImage g :=
  LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ h k) (sphereClass k)

end MayerVietoris

end Novikov.WallSurgery.Odd
