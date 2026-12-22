module

public import Novikov.LefschetzDuality.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

open Set Function OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis

namespace Novikov.HomotopySphere.EvenSurgery

open LefschetzDuality (compactCochains compactCocycles compactCoboundaries CompactCohomology
  compactClass coboundary)

universe u

variable {R : Type} [CommRing R] {X : Type u} [TopologicalSpace X]

theorem supportedIn_empty_eq_bot (n : ℕ) : supportedIn R (∅ : Set X) n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h := (mem_supportedIn x).1 hx
  refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun f hf => ?_)
  have hv : f (vertex 0) ∈ geometricSupport x :=
    mem_iUnion₂.2 ⟨f, hf, mem_range_self _⟩
  exact h hv

theorem compactCochains_empty [CompactSpace X] (q : ℕ) :
    compactCochains R (∅ : Set X) q = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  have h0 : ∀ c ∈ supportedIn R (∅ : Set X) q, φ c = 0 := fun c hc => by
    rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
    rw [hc, map_zero]
  exact ⟨h0, univ, isCompact_univ, by rwa [compl_univ]⟩

def pathSimplex {x y : X} (γ : Path x y) : SingularSimplex X 1 :=
  ⟨fun t => γ ⟨t.1 1, t.2.1 1,
      t.2.2 ▸ Finset.single_le_sum (fun i _ => t.2.1 i) (Finset.mem_univ (1 : Fin 2))⟩,
    γ.continuous.comp (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩

theorem boundary_pathSimplex {x y : X} (γ : Path x y) :
    Chains.boundary R 0 (generator (pathSimplex γ)) =
      generator (ContinuousMap.const (Simplex 0) y) -
        generator (ContinuousMap.const (Simplex 0) x) := by
  have : Subsingleton (Simplex 0) :=
    inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
  have h₀ : (pathSimplex γ).comp (facet 0) = ContinuousMap.const (Simplex 0) y := by
    ext t
    obtain rfl : t = vertex 0 := Subsingleton.elim _ _
    rw [ContinuousMap.comp_apply, facet_vertex, ContinuousMap.const_apply]
    refine (congrArg γ (Subtype.ext ?_)).trans γ.target
    change (vertex (Fin.succAbove 0 0) : Simplex 1).1 1 = 1
    simp
  have h₁ : (pathSimplex γ).comp (facet 1) = ContinuousMap.const (Simplex 0) x := by
    ext t
    obtain rfl : t = vertex 0 := Subsingleton.elim _ _
    rw [ContinuousMap.comp_apply, facet_vertex, ContinuousMap.const_apply]
    refine (congrArg γ (Subtype.ext ?_)).trans γ.source
    change (vertex (Fin.succAbove 1 0) : Simplex 1).1 1 = 0
    simp
  rw [boundary_generator, Fin.sum_univ_two, h₀, h₁]
  simp [sub_eq_add_neg]

theorem ker_augment_le_range_boundary [PathConnectedSpace X] :
    LinearMap.ker (augment R (X := X)) ≤ LinearMap.range (Chains.boundary R (X := X) 0) := by
  have : Subsingleton (Simplex 0) :=
    inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  set b₀ : Chains R X 0 := generator (ContinuousMap.const (Simplex 0) x₀)
  have key : ∀ c : Chains R X 0, c - augment R c • b₀ ∈
      LinearMap.range (Chains.boundary R (X := X) 0) := by
    intro c
    induction c using Chains.induction with
    | z => simp
    | add a b ha hb =>
      rw [map_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
    | unit f r =>
      have hf : f = ContinuousMap.const (Simplex 0) (f (vertex 0)) := by
        ext t
        exact congrArg f (Subsingleton.elim _ _)
      rw [map_smul, augment_generator, smul_eq_mul, mul_one, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      refine ⟨generator (pathSimplex (PathConnectedSpace.somePath x₀ (f (vertex 0)))), ?_⟩
      rw [boundary_pathSimplex, ← hf]
  intro c hc
  have h := key c
  rwa [LinearMap.mem_ker.1 hc, zero_smul, sub_zero] at h

theorem projective_homology_zero [PathConnectedSpace X] :
    Module.Projective R (Homology R X 0) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let f : (singularComplex R X).cycles 0 →ₗ[R] R :=
    (augment R).comp ((singularComplex R X).cycles 0).subtype
  have hf : (singularComplex R X).boundariesInCycles 0 = LinearMap.ker f := by
    refine le_antisymm ?_ fun c hc => ?_
    · rintro c ⟨d, hd⟩
      change augment R (((singularComplex R X).cycles 0).subtype c) = 0
      rw [← hd]
      exact augment_boundary R d
    · exact ker_augment_le_range_boundary (X := X)
        (show ((singularComplex R X).cycles 0).subtype c ∈ LinearMap.ker (augment R) from hc)
  have hs : Surjective f := fun a =>
    ⟨⟨a • generator (ContinuousMap.const (Simplex 0) x₀), Submodule.mem_top⟩, by
      change augment R (a • generator _) = a
      rw [map_smul, augment_generator, smul_eq_mul, mul_one]⟩
  exact Module.Projective.of_equiv
    ((Submodule.quotEquivOfEq _ _ hf).trans (f.quotKerEquivOfSurjective hs)).symm

theorem exists_retraction_boundaries (A : Complex.{u} R) [∀ n, Module.Projective R (A.M n)]
    (k : ℕ) (h0 : Module.Projective R (A.Homology 0))
    (hH : ∀ i, 0 < i → i < k → Subsingleton (A.Homology i)) (j : ℕ) (hj : j < k) :
    ∃ r : A.M j →ₗ[R] A.boundaries j, ∀ b : A.boundaries j, r b = b := by
  induction j with
  | zero =>
    let q : A.M 0 →ₗ[R] A.Homology 0 :=
      (A.quotientMap 0).comp (LinearMap.id.codRestrict (A.cycles 0) fun _ => Submodule.mem_top)
    have hq : Surjective q := fun a => by
      obtain ⟨c, hc, rfl⟩ := A.exists_representative 0 a
      exact ⟨c, rfl⟩
    have hker : ∀ x, q x = 0 ↔ x ∈ A.boundaries 0 := fun x =>
      Submodule.Quotient.mk_eq_zero _
    obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id hq
    have hs' : ∀ y, q (s y) = y := fun y => LinearMap.congr_fun hs y
    have hmem : ∀ x : A.M 0, (LinearMap.id - s.comp q : A.M 0 →ₗ[R] A.M 0) x ∈
        A.boundaries 0 := fun x => by
      rw [← hker]
      simp [hs']
    refine ⟨(LinearMap.id - s.comp q).codRestrict _ hmem, fun b => Subtype.ext ?_⟩
    have hb : q b = 0 := (hker _).2 b.2
    simp [hb]
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih (by omega)
    have : Module.Projective R (A.boundaries j) :=
      Module.Projective.of_split (A.boundaries j).subtype r (LinearMap.ext hr)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (A.d j).rangeRestrict LinearMap.id
      (A.d j).surjective_rangeRestrict
    have hs' : ∀ y : A.boundaries j, A.d j (s y) = y := fun y =>
      congrArg Subtype.val (LinearMap.congr_fun hs y)
    let p : A.M (j + 1) →ₗ[R] A.M (j + 1) := LinearMap.id - s.comp (A.d j).rangeRestrict
    have hmem : ∀ x, p x ∈ A.boundaries (j + 1) := fun x => by
      have hc : p x ∈ A.cycles (j + 1) := by
        rw [A.mem_cycles_succ]
        simp [p, hs']
      have h : A.cycleClass _ hc = 0 :=
        (hH (j + 1) j.succ_pos hj).elim _ _
      exact (Submodule.Quotient.mk_eq_zero (A.boundariesInCycles (j + 1))).1 h
    refine ⟨p.codRestrict _ hmem, fun b => Subtype.ext ?_⟩
    have hb : (A.d j).rangeRestrict (b : A.M (j + 1)) = 0 := by
      apply Subtype.ext
      have := A.boundaries_le_cycles (j + 1) b.2
      exact (A.mem_cycles_succ j _).1 this
    simp [p, hb]

theorem exists_retraction_cycles (A : Complex.{u} R) [∀ n, Module.Projective R (A.M n)]
    (j : ℕ) (h0 : Module.Projective R (A.Homology 0))
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (A.Homology i)) :
    ∃ r : A.M (j + 1) →ₗ[R] A.cycles (j + 1), ∀ z : A.cycles (j + 1), r z = z := by
  obtain ⟨r, hr⟩ := exists_retraction_boundaries A (j + 1) h0 hH j j.lt_succ_self
  have : Module.Projective R (A.boundaries j) :=
    Module.Projective.of_split (A.boundaries j).subtype r (LinearMap.ext hr)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (A.d j).rangeRestrict LinearMap.id
    (A.d j).surjective_rangeRestrict
  have hs' : ∀ y : A.boundaries j, A.d j (s y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let p : A.M (j + 1) →ₗ[R] A.M (j + 1) := LinearMap.id - s.comp (A.d j).rangeRestrict
  have hmem : ∀ x, p x ∈ A.cycles (j + 1) := fun x => by
    rw [A.mem_cycles_succ]
    simp [p, hs']
  refine ⟨p.codRestrict _ hmem, fun z => Subtype.ext ?_⟩
  have hz : (A.d j).rangeRestrict (z : A.M (j + 1)) = 0 :=
    Subtype.ext ((A.mem_cycles_succ j _).1 z.2)
  simp [p, hz]

theorem exists_kroneckerEquiv [CompactSpace X] (j : ℕ)
    (h0 : Module.Projective R (Homology R X 0))
    (hH : ∀ i, 0 < i → i < j + 1 → Subsingleton (Homology R X i)) :
    ∃ e : CompactCohomology R (∅ : Set X) (j + 1) ≃ₗ[R] Module.Dual R (Homology R X (j + 1)),
      ∀ (φ : compactCocycles R (∅ : Set X) (j + 1))
        (z : (singularComplex R X).cycles (j + 1)),
        e (compactClass R φ) ((singularComplex R X).cycleClass z.1 z.2) = φ.1 z.1 := by
  set A := singularComplex R X with hA
  have : ∀ n, Module.Projective R (A.M n) := fun n =>
    inferInstanceAs (Module.Projective R (SingularSimplex X n →₀ R))
  obtain ⟨r, hr⟩ := exists_retraction_cycles A j h0 hH
  obtain ⟨t, ht⟩ := exists_retraction_boundaries A (j + 1) h0 hH j j.lt_succ_self
  have hcocycle (φ : compactCocycles R (∅ : Set X) (j + 1)) (c : A.M (j + 2)) :
      φ.1 (A.d (j + 1) c) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2.2) c
  have hvan (φ : compactCocycles R (∅ : Set X) (j + 1)) :
      A.boundariesInCycles (j + 1) ≤
        LinearMap.ker (φ.1.comp (A.cycles (j + 1)).subtype) := by
    rintro z ⟨c, hc⟩
    change φ.1 (z : A.M (j + 1)) = 0
    rw [show (z : A.M (j + 1)) = A.d (j + 1) c from hc.symm, hcocycle]
  let f : compactCocycles R (∅ : Set X) (j + 1) →ₗ[R] Module.Dual R (A.Homology (j + 1)) :=
    { toFun := fun φ => (A.boundariesInCycles (j + 1)).liftQ _ (hvan φ)
      map_add' := fun φ ψ => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        rfl
      map_smul' := fun a φ => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
        rfl }
  have hf : Surjective f := by
    intro g
    let ψ : A.M (j + 1) →ₗ[R] R := (g.comp (A.quotientMap (j + 1))).comp r
    have hψ : coboundary R (j + 1) ψ = 0 := by
      refine LinearMap.ext fun c => ?_
      have e : r (A.d (j + 1) c) = ⟨A.d (j + 1) c, A.d_mem_cycles (j + 1) c⟩ :=
        hr ⟨A.d (j + 1) c, A.d_mem_cycles (j + 1) c⟩
      change g (A.quotientMap (j + 1) (r (A.d (j + 1) c))) = 0
      rw [e]
      have h0' : A.quotientMap (j + 1) ⟨A.d (j + 1) c, A.d_mem_cycles (j + 1) c⟩ = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩
      rw [h0', map_zero]
    refine ⟨⟨ψ, ?_, hψ⟩, ?_⟩
    · rw [compactCochains_empty]
      exact Submodule.mem_top
    · refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
      change g (A.quotientMap (j + 1) (r z)) = g (A.quotientMap (j + 1) z)
      rw [hr]
  have hker : LinearMap.ker f = (compactCoboundaries R (∅ : Set X) (j + 1)).comap
      (compactCocycles R (∅ : Set X) (j + 1)).subtype := by
    refine le_antisymm (fun φ hφ => ?_) fun φ hφ => ?_
    · have hz (z : A.M (j + 1)) (h : z ∈ A.cycles (j + 1)) : φ.1 z = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.1 hφ) (A.quotientMap (j + 1) ⟨z, h⟩)
      obtain ⟨s, hs⟩ := Module.projective_lifting_property (A.d j).rangeRestrict LinearMap.id
        (A.d j).surjective_rangeRestrict (h := by
          exact Module.Projective.of_split (A.boundaries j).subtype t (LinearMap.ext ht))
      have hs' : ∀ y : A.boundaries j, A.d j (s y) = y := fun y =>
        congrArg Subtype.val (LinearMap.congr_fun hs y)
      let ψ : A.M j →ₗ[R] R := (φ.1.comp s).comp t
      have key : ∀ c : A.M (j + 1), φ.1 (s (t (A.d j c))) = φ.1 c := fun c => by
        have e : t (A.d j c) = (A.d j).rangeRestrict c := ht ((A.d j).rangeRestrict c)
        rw [e, ← sub_eq_zero]
        refine (φ.1.map_sub _ _).symm.trans (hz _ ?_)
        exact (A.mem_cycles_succ j _).2 (((A.d j).map_sub _ _).trans (sub_eq_zero.2 (hs' _)))
      change φ.1 ∈ (compactCochains R (∅ : Set X) j).map (coboundary R j)
      exact ⟨ψ, by rw [compactCochains_empty]; exact Submodule.mem_top, LinearMap.ext key⟩
    · change φ.1 ∈ (compactCochains R (∅ : Set X) j).map (coboundary R j) at hφ
      obtain ⟨ψ, -, hψ⟩ := hφ
      refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
      change φ.1 (z : A.M (j + 1)) = 0
      rw [← hψ]
      change ψ (A.d j z) = 0
      exact (congrArg ψ ((A.mem_cycles_succ j _).1 z.2)).trans ψ.map_zero
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf),
    fun φ z => rfl⟩

end Novikov.HomotopySphere.EvenSurgery
