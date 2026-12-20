module

public import Novikov.IntegralMayerVietoris

@[expose] public section

noncomputable section

open scoped Classical Topology
open Set Function

namespace Novikov

open OAI.Topology.SingularHomology

variable (R : Type) [CommRing R]

def oaiReducedH0HomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) : oaiReducedH0 R X ≃ₗ[R] oaiReducedH0 R Y :=
  (oaiHomologyHomotopyEquiv R e 0).ofSubmodules _ _ (by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr ((Homology.augment_map R e.toFun x).trans (LinearMap.mem_ker.mp hx))
    · intro hz
      obtain ⟨x,rfl⟩ := (oaiHomologyHomotopyEquiv R e 0).surjective z
      refine ⟨x,LinearMap.mem_ker.mpr ?_,rfl⟩
      exact (Homology.augment_map R e.toFun x).symm.trans (LinearMap.mem_ker.mp hz))

def oaiSimplexZeroBoolEquiv : SingularSimplex Bool 0 ≃ Bool where
  toFun s := s (vertex 0)
  invFun b := ContinuousMap.const _ b
  left_inv s := (Endpoints.simplex_zero_eq_const s).symm
  right_inv _ := rfl

lemma oaiBoolBoundaryZero : Chains.boundary (X := Bool) R 0 = 0 := by
  apply Chains.hom_ext
  intro t
  rw [Chains.boundary_generator,Fin.sum_univ_two,LinearMap.zero_apply]
  have hconn : PathConnectedSpace (Simplex 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (OAI.Analysis.FunctionSimplex.isPathConnected_stdSimplex (Fin 2))
  have h : t (vertex 0) = t (vertex 1) :=
    (isPreconnected_range t.continuous).subsingleton ⟨_,rfl⟩ ⟨_,rfl⟩
  rw [Endpoints.facet_zero,Endpoints.facet_one]
  simp [h]

def oaiBoolH0ChainEquiv : OAIH R Bool 0 ≃ₗ[R] Chains R Bool 0 := by
  let A := singularComplex R Bool
  have h : A.boundariesInCycles 0 = ⊥ := by
    ext z
    change z.val ∈ LinearMap.range (Chains.boundary R 0) ↔ z ∈ (⊥ : Submodule R (A.cycles 0))
    rw (transparency := .default) [oaiBoolBoundaryZero R,LinearMap.range_zero,Submodule.mem_bot,Submodule.mem_bot]
    constructor
    · intro hz
      apply Subtype.ext
      exact hz
    · intro hz
      rw [hz]
      rfl
  exact ((A.boundariesInCycles 0).quotEquivOfEqBot h).trans
    (Submodule.topEquiv : (⊤ : Submodule R (Chains R Bool 0)) ≃ₗ[R] Chains R Bool 0)

def oaiBoolH0Coordinates : OAIH R Bool 0 ≃ₗ[R] (Bool → R) :=
  (oaiBoolH0ChainEquiv R).trans ((Finsupp.domLCongr oaiSimplexZeroBoolEquiv).trans (Finsupp.linearEquivFunOnFinite R R Bool))

lemma oaiBoolH0Coordinates_aug (x : OAIH R Bool 0) :
    Homology.augment R x = oaiBoolH0Coordinates R x false + oaiBoolH0Coordinates R x true := by
  obtain ⟨c,h,rfl⟩ := (singularComplex R Bool).exists_representative 0 x
  rw [Homology.augment_cycleClass]
  change Chains.augment R c =
    Finsupp.domLCongr (R := R) oaiSimplexZeroBoolEquiv c false +
      Finsupp.domLCongr (R := R) oaiSimplexZeroBoolEquiv c true
  have hh : Chains.augment R = (((LinearMap.proj false : (Bool→R) →ₗ[R] R) + LinearMap.proj true).comp
      ((Finsupp.domLCongr (R := R) oaiSimplexZeroBoolEquiv).trans
          (Finsupp.linearEquivFunOnFinite R R Bool)).toLinearMap) := by
    apply Chains.hom_ext
    intro s
    rw [Chains.augment_generator]
    simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearEquiv.coe_coe,
      LinearEquiv.trans_apply,LinearMap.proj_apply]
    change (1 : R) = Finsupp.domLCongr (R := R) oaiSimplexZeroBoolEquiv (Chains.generator s) false +
      Finsupp.domLCongr (R := R) oaiSimplexZeroBoolEquiv (Chains.generator s) true
    rw [show Chains.generator (R := R) s = Finsupp.single s 1 from rfl,Finsupp.domLCongr_single]
    cases oaiSimplexZeroBoolEquiv s <;> simp
  exact DFunLike.congr_fun hh c

def oaiBoolReducedH0Equiv : oaiReducedH0 R Bool ≃ₗ[R] R := by
  let f : (Bool → R) →ₗ[R] R := (LinearMap.proj false : (Bool → R) →ₗ[R] R) + LinearMap.proj true
  have h : (oaiReducedH0 R Bool).map (oaiBoolH0Coordinates R).toLinearMap = LinearMap.ker f := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr ((oaiBoolH0Coordinates_aug R x).symm.trans (LinearMap.mem_ker.mp hx))
    · intro hz
      obtain ⟨x,rfl⟩ := (oaiBoolH0Coordinates R).surjective z
      refine ⟨x,LinearMap.mem_ker.mpr ?_,rfl⟩
      exact (oaiBoolH0Coordinates_aug R x).trans (LinearMap.mem_ker.mp hz)
  refine ((oaiBoolH0Coordinates R).ofSubmodules _ _ h).trans (LinearEquiv.ofBijective
    ((LinearMap.proj true).comp (LinearMap.ker f).subtype) ?_)
  constructor
  · intro x y he
    apply Subtype.ext
    funext b
    have hx : x.val false + x.val true = 0 := LinearMap.mem_ker.mp x.property
    have hy : y.val false + y.val true = 0 := LinearMap.mem_ker.mp y.property
    have ht : x.val true = y.val true := he
    cases b
    · rw [ht] at hx
      exact add_right_cancel (hx.trans hy.symm)
    · exact ht
  · intro a
    refine ⟨⟨fun b => if b then a else -a,LinearMap.mem_ker.mpr ?_⟩,rfl⟩
    change -a + a = 0
    exact neg_add_cancel a

lemma oaiBoolHomologyPositiveSubsingleton (n : ℕ) : Subsingleton (OAIH R Bool (n+1)) := by
  let U : Set Bool := {true}
  let V : Set Bool := {false}
  have hU : IsOpen U := isOpen_discrete U
  have hV : IsOpen V := isOpen_discrete V
  have hcov : U ∪ V = univ := by
    ext b
    cases b <;> simp [U,V]
  have hsep : Disjoint U V := by simp [U,V]
  let : Nonempty U := ⟨⟨true,by simp [U]⟩⟩
  let : Nonempty V := ⟨⟨false,by simp [V]⟩⟩
  let : Subsingleton U := ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
  let : Subsingleton V := ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
  let : Subsingleton (OAIH R (↥U) (n+1)) := Chains.subsingleton_of_contractible R n
  let : Subsingleton (OAIH R (↥V) (n+1)) := Chains.subsingleton_of_contractible R n
  exact (Excision.disjointUnionEquiv R hsep hU hV hcov (n+1)).symm.injective.subsingleton

end Novikov
