module

public import OAI.Topology.SingularHomology.Excision
public import Mathlib

@[expose] public section

noncomputable section

open scoped Classical Topology
open Set Function

namespace Novikov

open OAI.Topology.SingularHomology

variable (R : Type) [CommRing R]

abbrev OAIH (X : Type) [TopologicalSpace X] (n : ℕ) := OAI.Topology.SingularHomology.Homology R X n

def oaiHomologyHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : OAIH R X n ≃ₗ[R] OAIH R Y n :=
  (inducedMap R e.toFun).homologyEquiv
    (Homology.quasiIso_of_homotopy_inverse R e.toFun e.invFun e.left_inv e.right_inv) n

def oaiCoverInterMap {X : Type} [TopologicalSpace X] (U V : Set X) :
    ChainMap (singularComplex R (↥(U∩V))) ((Chains.supportedComplex R U) ⊓ (Chains.supportedComplex R V)).complex :=
  (Subcomplex.inclusionOfLE (show Chains.supportedComplex R (U∩V) ≤
    Chains.supportedComplex R U ⊓ Chains.supportedComplex R V from (Chains.supportedComplex_inter (R := R) (A := U) (B := V)).le)).comp
      (Chains.subspaceMap R (U∩V))

lemma oaiCoverInterMap_quasiIso {X : Type} [TopologicalSpace X] (U V : Set X) :
    (oaiCoverInterMap R U V).QuasiIso := by
  unfold oaiCoverInterMap
  apply ChainMap.quasiIso_comp
  · apply Chains.quasiIso_subspaceMap
  · apply ChainMap.quasiIso_of_bijective
    intro n
    constructor
    · intro a b h
      exact Subtype.ext (congrArg (fun x : ((Chains.supportedComplex R U) ⊓ (Chains.supportedComplex R V)).complex.M n => x.val) h)
    · intro z
      obtain ⟨z,hz⟩ := z
      refine ⟨⟨z,?_⟩,rfl⟩
      rwa [Chains.supportedComplex_inter (R := R) (A := U) (B := V)]

def oaiCoverInterEquiv {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    OAIH R (↥(U∩V)) n ≃ₗ[R] ((Chains.supportedComplex R U) ⊓ (Chains.supportedComplex R V)).complex.Homology n :=
  (oaiCoverInterMap R U V).homologyEquiv (oaiCoverInterMap_quasiIso R U V) n

def oaiCoverSumEquiv {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    (OAI.Topology.SingularHomology.DirectSum.complex (Chains.supportedComplex R U).complex
      (Chains.supportedComplex R V).complex).Homology n ≃ₗ[R] (OAIH R (↥U) n × OAIH R (↥V) n) :=
  (OAI.Topology.SingularHomology.DirectSum.homologyEquiv _ _ n).trans
    ((Excision.subspaceEquiv R (U := U) n).symm.prodCongr (Excision.subspaceEquiv R (U := V) n).symm)

lemma oaiCoverSumSubsingleton {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    [Subsingleton (OAIH R (↥U) n)] [Subsingleton (OAIH R (↥V) n)] :
    Subsingleton ((OAI.Topology.SingularHomology.DirectSum.complex (Chains.supportedComplex R U).complex
      (Chains.supportedComplex R V).complex).Homology n) :=
  (oaiCoverSumEquiv R U V n).injective.subsingleton

def oaiMayerVietorisShift {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V=univ) (n : ℕ)
    [Subsingleton (OAIH R (↥U) n)] [Subsingleton (OAIH R (↥V) n)]
    [Subsingleton (OAIH R (↥U) (n+1))] [Subsingleton (OAIH R (↥V) (n+1))] :
    OAIH R X (n+1) ≃ₗ[R] OAIH R (↥(U∩V)) n := by
  let A := Chains.supportedComplex R U
  let B := Chains.supportedComplex R V
  let s := Subcomplex.shortExact_sum A B
  letI := oaiCoverSumSubsingleton R U V n
  letI := oaiCoverSumSubsingleton R U V (n+1)
  exact (Excision.coverEquiv R hU hV hcov (n+1)).symm.trans
    ((LinearEquiv.ofBijective (s.connecting n)
      ⟨ExactPair.injective_of_subsingleton (s.exact_right n),
        ExactPair.surjective_of_subsingleton (s.exact_left n)⟩).trans (oaiCoverInterEquiv R U V n).symm)

def oaiCoverInterInclusionLeft {X : Type} [TopologicalSpace X] (U V : Set X) : C(↥(U∩V),↥U) :=
  ⟨fun q => ⟨q.val,q.property.1⟩,continuous_subtype_val.subtype_mk _⟩

def oaiCoverInterInclusionRight {X : Type} [TopologicalSpace X] (U V : Set X) : C(↥(U∩V),↥V) :=
  ⟨fun q => ⟨q.val,q.property.2⟩,continuous_subtype_val.subtype_mk _⟩

lemma oaiMayerVietoris_coverLeft {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (z : OAIH R (↥(U∩V)) n) :
    (oaiCoverSumEquiv R U V n
      ((Subcomplex.signedDiagonal (Chains.supportedComplex R U) (Chains.supportedComplex R V)).homologyMap n
        (oaiCoverInterEquiv R U V n z))).1 =
      Homology.map R (oaiCoverInterInclusionLeft U V) n z := by
  obtain ⟨c,h,rfl⟩ := (singularComplex R (↥(U∩V))).exists_representative n z
  apply (Excision.subspaceEquiv R (U := U) n).injective
  change (Excision.subspaceEquiv R (U := U) n)
      ((Excision.subspaceEquiv R (U := U) n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [ChainMap.homologyMap_cycleClass]
  apply congrArg ((Chains.supportedComplex R U).complex.quotientMap n)
  apply Subtype.ext
  apply Subtype.ext
  change Chains.push R (Chains.inclusion (U∩V)) n c =
    Chains.push R (Chains.inclusion U) n (Chains.push R (oaiCoverInterInclusionLeft U V) n c)
  rw (transparency := .default) [push_comp]
  rfl

lemma oaiMayerVietoris_coverRight {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (z : OAIH R (↥(U∩V)) n) :
    (oaiCoverSumEquiv R U V n
      ((Subcomplex.signedDiagonal (Chains.supportedComplex R U) (Chains.supportedComplex R V)).homologyMap n
        (oaiCoverInterEquiv R U V n z))).2 =
      -Homology.map R (oaiCoverInterInclusionRight U V) n z := by
  obtain ⟨c,h,rfl⟩ := (singularComplex R (↥(U∩V))).exists_representative n z
  apply (Excision.subspaceEquiv R (U := V) n).injective
  change (Excision.subspaceEquiv R (U := V) n)
      ((Excision.subspaceEquiv R (U := V) n).symm _) = _
  rw [LinearEquiv.apply_symm_apply,map_neg]
  simp only [Complex.cycleClass]
  rw [←map_neg]
  apply congrArg ((Chains.supportedComplex R V).complex.quotientMap n)
  apply Subtype.ext
  apply Subtype.ext
  simp only [map_neg,Submodule.coe_neg]
  change -(Chains.push R (Chains.inclusion (U∩V)) n c) =
    -(Chains.push R (Chains.inclusion V) n (Chains.push R (oaiCoverInterInclusionRight U V) n c))
  rw (transparency := .default) [push_comp]
  rfl

abbrev oaiReducedH0 (X : Type) [TopologicalSpace X] := LinearMap.ker (Homology.augment R : OAIH R X 0 →ₗ[R] R)

def oaiMayerVietorisOne {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V=univ)
    [ContractibleSpace (↥U)] [ContractibleSpace (↥V)] :
    OAIH R X 1 ≃ₗ[R] oaiReducedH0 R (↥(U∩V)) := by
  let A := Chains.supportedComplex R U
  let B := Chains.supportedComplex R V
  let s := Subcomplex.shortExact_sum A B
  let f := (Subcomplex.signedDiagonal A B).homologyMap 0
  letI : Subsingleton (OAIH R (↥U) 1) := Chains.subsingleton_of_contractible R 0
  letI : Subsingleton (OAIH R (↥V) 1) := Chains.subsingleton_of_contractible R 0
  letI := oaiCoverSumSubsingleton R U V 1
  let e := oaiCoverInterEquiv R U V 0
  have hker (z : OAIH R (↥(U∩V)) 0) : f (e z) = 0 ↔ Homology.augment R z = 0 := by
    constructor
    · intro h
      have h' := congrArg (fun w => (oaiCoverSumEquiv R U V 0 w).1) h
      rw [oaiMayerVietoris_coverLeft R] at h'
      have h'' := congrArg (Homology.augment R : OAIH R (↥U) 0 →ₗ[R] R) h'
      rw [Homology.augment_map] at h''
      simpa using h''
    · intro h
      apply (oaiCoverSumEquiv R U V 0).injective
      rw [map_zero]
      apply Prod.ext
      · rw [oaiMayerVietoris_coverLeft R]
        apply (Homology.equivOfPathConnected R (↥U)).injective
        change Homology.augment R (Homology.map R (oaiCoverInterInclusionLeft U V) 0 z) =
          Homology.augment R (0 : OAIH R (↥U) 0)
        rw [map_zero]
        exact (Homology.augment_map R (oaiCoverInterInclusionLeft U V) z).trans h
      · rw [oaiMayerVietoris_coverRight R]
        apply (Homology.equivOfPathConnected R (↥V)).injective
        change Homology.augment R (-Homology.map R (oaiCoverInterInclusionRight U V) 0 z) =
          Homology.augment R (0 : OAIH R (↥V) 0)
        rw [map_zero,map_neg,neg_eq_zero]
        exact (Homology.augment_map R (oaiCoverInterInclusionRight U V) z).trans h
  have he : (LinearMap.ker f).map e.symm.toLinearMap = oaiReducedH0 R (↥(U∩V)) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact LinearMap.mem_ker.mpr ((hker (e.symm y)).mp (by
        rw [LinearEquiv.apply_symm_apply]
        exact LinearMap.mem_ker.mp hy))
    · intro hz
      exact ⟨e z,LinearMap.mem_ker.mpr ((hker z).mpr (LinearMap.mem_ker.mp hz)),e.symm_apply_apply z⟩
  exact (Excision.coverEquiv R hU hV hcov 1).symm.trans
    ((ExactPair.equivKer (s.exact_left 0) (ExactPair.injective_of_subsingleton (s.exact_right 0))).trans
      (e.symm.ofSubmodules _ _ he))

end Novikov
