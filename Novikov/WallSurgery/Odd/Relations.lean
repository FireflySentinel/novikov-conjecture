module

public import Novikov.WallSurgery.Odd.Formation

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Combination

variable {R : Type*} [Ring R] {H : Type*} [AddCommGroup H] [Module Rᵐᵒᵖ H] {ι τ : Type*}
  [Fintype ι] [Fintype τ]

def combination (v : ι → H) : (ι → R) →ₗ[Rᵐᵒᵖ] H where
  toFun x := ∑ i, op (x i) • v i
  map_add' x y := by simp only [Pi.add_apply, op_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_smul]
      rfl

theorem combination_apply (v : ι → H) (x : ι → R) : combination v x = ∑ i, op (x i) • v i := rfl

theorem range_combination (v : ι → H) :
    LinearMap.range (combination (R := R) v) = Submodule.span Rᵐᵒᵖ (range v) := by
  ext a
  rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i => op (x i), rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => (c i).unop, rfl⟩

theorem combination_comp_equiv (v : τ → H) (e : ι ≃ τ) (x : ι → R) :
    combination (v ∘ e) x = combination v (x ∘ e.symm) := by
  rw [combination_apply, combination_apply]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [comp_apply, comp_apply, e.symm_apply_apply]

end Combination

section Off

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ} {τ τ' : Type*}

def offMap (φ : C(M, Y)) (C : Set M) : C(↥Cᶜ, Y) := φ.comp ⟨Subtype.val, continuous_subtype_val⟩

def liftOff (C : Set M) (g : C(HandleSphere (k + 1), Cover U φ)) (h : ∀ a, (g a).1.1 ∈ Cᶜ) :
    C(HandleSphere (k + 1), Cover U (offMap φ C)) :=
  ⟨fun a => ⟨(⟨(g a).1.1, h a⟩, (g a).1.2), (g a).2⟩,
    (((continuous_fst.comp (continuous_subtype_val.comp g.continuous)).subtype_mk _).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp g.continuous))).subtype_mk _⟩

def relationsOff (w : π →* ℤˣ) [Fintype τ] (C : Set M)
    (g : τ → C(HandleSphere (k + 1), Cover U φ)) (h : ∀ t a, (g t a).1.1 ∈ Cᶜ) :
    Submodule (OrientedGroupRing w)ᵐᵒᵖ (τ → OrientedGroupRing w) :=
  LinearMap.ker (combination fun t =>
    (sphereImage (liftOff C (g t) (h t)) : Homology ℤ (Cover U (offMap φ C)) k))

variable {w : π →* ℤˣ} [Fintype τ] [Fintype τ']

theorem mem_relationsOff {C : Set M} {g : τ → C(HandleSphere (k + 1), Cover U φ)}
    {h : ∀ t a, (g t a).1.1 ∈ Cᶜ} (x : τ → OrientedGroupRing w) :
    x ∈ relationsOff w C g h ↔
      ∑ t, op (x t) • (sphereImage (liftOff C (g t) (h t)) :
        Homology ℤ (Cover U (offMap φ C)) k) = 0 := Iff.rfl

theorem relationsOff_congr {C C' : Set M} (hC : C = C')
    {g : τ → C(HandleSphere (k + 1), Cover U φ)} (h : ∀ t a, (g t a).1.1 ∈ Cᶜ)
    (h' : ∀ t a, (g t a).1.1 ∈ C'ᶜ) : relationsOff w C g h = relationsOff w C' g h' := by
  subst hC
  rfl

theorem relationsOff_comp_equiv {C : Set M} (e : τ' ≃ τ)
    {g : τ → C(HandleSphere (k + 1), Cover U φ)} (h : ∀ t a, (g t a).1.1 ∈ Cᶜ) :
    relationsOff w C (g ∘ e) (fun t => h (e t)) =
      (relationsOff w C g h).comap (LinearMap.funLeft _ _ e.symm) := by
  ext x
  change combination ((fun t => (sphereImage (liftOff C (g t) (h t)) :
    Homology ℤ (Cover U (offMap φ C)) k)) ∘ e) x = 0 ↔ _
  rw [combination_comp_equiv]
  rfl

end Off

section Tubes

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι κ : Type*}

structure DegreeOneNormalMap.IsTubeSystem (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (f : ι → FramedTube U P.map k) : Prop where
  framed : ∀ i, IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) (f i)
  disjoint : Pairwise fun i j =>
    Disjoint (range fun p => (f i p).1.1) (range fun p => (f j p).1.1)

variable {P : DegreeOneNormalMap.{u} w U A ξ k z} {f : ι → FramedTube U P.map k}

theorem DegreeOneNormalMap.IsTubeSystem.comp (hf : P.IsTubeSystem f) {e : κ → ι}
    (he : Injective e) : P.IsTubeSystem (f ∘ e) :=
  ⟨fun i => hf.framed (e i), fun _ _ h => hf.disjoint (he.ne h)⟩

theorem DegreeOneNormalMap.IsTubeSystem.notMem_coreUnion (hf : P.IsTubeSystem f) (i : ι)
    (a : HandleSphere (k + 1)) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : b ≠ 0) :
    (f i (a, b)).1.1 ∈ (coreUnion f)ᶜ := by
  intro h
  obtain ⟨j, c, hc⟩ := mem_iUnion.1 h
  by_cases hij : i = j
  · subst hij
    exact hb (congrArg Prod.snd
      ((hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective hc)).symm
  · exact Set.disjoint_left.1 (hf.disjoint hij) (mem_range_self (a, b)) ⟨(c, 0), hc⟩

def boundarySpheres (f : ι → FramedTube U P.map k) :
    ι ⊕ ι → C(HandleSphere (k + 1), Cover U P.map) :=
  Sum.elim (fun i => (f i).comp (meridian k)) fun i => (f i).comp (parallel k)

theorem DegreeOneNormalMap.IsTubeSystem.boundary_notMem (hf : P.IsTubeSystem f) (t : ι ⊕ ι)
    (a : HandleSphere (k + 1)) : (boundarySpheres f t a).1.1 ∈ (coreUnion f)ᶜ := by
  rcases t with i | i
  · exact hf.notMem_coreUnion i _ (ne_zero_of_mem_unit_sphere a)
  · exact hf.notMem_coreUnion i a (ne_zero_of_mem_unit_sphere (basePoint k))

def DegreeOneNormalMap.IsTubeSystem.relations [Fintype ι] (hf : P.IsTubeSystem f) :
    Submodule (OrientedGroupRing w)ᵐᵒᵖ (ι ⊕ ι → OrientedGroupRing w) :=
  relationsOff w (coreUnion f) (boundarySpheres f) hf.boundary_notMem

def coreClass (f : ι → FramedTube U P.map k) (i : ι) : Homology ℤ (Cover U P.map) k :=
  sphereImage ((f i).comp (coreSphere k))

theorem DegreeOneNormalMap.hasMatrix_iff {r : ℕ} (a : SU w k r) :
    P.HasMatrix a ↔ ∃ (f : Fin r → FramedTube U P.map k) (hf : P.IsTubeSystem f),
      surgeryKernel w U P.map k =
          Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)) ∧
        ∀ x, x ∈ hf.relations ↔
          ∃ y : Fin r → OrientedGroupRing w, x = Matrix.mulVec (blockMatrix a.1) (Sum.elim y 0) := by
  have key : ∀ (f : Fin r → FramedTube U P.map k) (hf : P.IsTubeSystem f)
      (x : Fin r ⊕ Fin r → OrientedGroupRing w), x ∈ hf.relations ↔
        (∑ i, op (x (.inl i)) • (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inl i))
            (hf.boundary_notMem _)) : Homology ℤ (Cover U (coreComplementMap f)) k)) +
          ∑ i, op (x (.inr i)) • (sphereImage (liftOff (coreUnion f) (boundarySpheres f (.inr i))
            (hf.boundary_notMem _)) : Homology ℤ (Cover U (coreComplementMap f)) k) = 0 := by
    intro f hf x
    rw [DegreeOneNormalMap.IsTubeSystem.relations, mem_relationsOff, Fintype.sum_sum_type]
    rfl
  have lifts : ∀ (f : Fin r → FramedTube U P.map k) (hf : P.IsTubeSystem f) (i : Fin r),
      LiesOver f i (meridian k) (liftOff (coreUnion f) (boundarySpheres f (.inl i))
          (hf.boundary_notMem _)) ∧
        LiesOver f i (parallel k) (liftOff (coreUnion f) (boundarySpheres f (.inr i))
          (hf.boundary_notMem _)) :=
    fun _ _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  constructor
  · rintro ⟨f, hfr, hd, hs, m, p, hm, hp, h⟩
    have hf : P.IsTubeSystem f := ⟨hfr, hd⟩
    refine ⟨f, hf, hs, fun x => (key f hf x).trans ?_⟩
    have em : m = fun i => liftOff (coreUnion f) (boundarySpheres f (.inl i))
        (hf.boundary_notMem _) := funext fun i => (hm i).unique (lifts f hf i).1
    have ep : p = fun i => liftOff (coreUnion f) (boundarySpheres f (.inr i))
        (hf.boundary_notMem _) := funext fun i => (hp i).unique (lifts f hf i).2
    have h' := h x
    rw [em, ep] at h'
    exact h'
  · rintro ⟨f, hf, hs, h⟩
    exact ⟨f, hf.framed, hf.disjoint, hs, _, _, fun i => (lifts f hf i).1,
      fun i => (lifts f hf i).2, fun x => (key f hf x).symm.trans (h x)⟩

end Tubes

end Novikov.WallSurgery.Odd
