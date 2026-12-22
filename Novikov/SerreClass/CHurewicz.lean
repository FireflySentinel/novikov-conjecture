module

public import Novikov.DeltaSingularComparison
public import Novikov.StableExactness

@[expose] public section

noncomputable section

open CategoryTheory Opposite Function Set
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup
open scoped Classical Simplicial unitInterval

namespace Novikov.Serre

open Novikov.DeltaComparison

variable {X : Type} [TopologicalSpace X] (x : X) (r : ℕ)

def reducedInclusion (n : ℕ) (a : (reducedSet x r).obj (op ⦋n⦌ₛ)) : C(Simplex n, X) := a.1

theorem reducedInclusion_sface (n m : ℕ) (e : Fin (m+1) ↪o Fin (n+1))
    (a : (reducedSet x r).obj (op ⦋n⦌ₛ)) :
    reducedInclusion x r m (sface (reducedSet x r) e a) =
      (reducedInclusion x r n a).comp (orderSimplexMap e) :=
  sface_reducedSet x r e a

theorem boundaryExtensions_reducedSet (hv : ∀ i < r, Hurewicz.Vanishes x i) :
    BoundaryExtensions (reducedSet x r) (reducedInclusion x r) := by
  intro n τ y _ hy
  by_cases hn : n < r
  · have low : ∀ s ∈ SimplexBoundary.boundary n, τ s = x := by
      intro s hs
      rcases n with _|n
      · rw [Hurewicz.boundary_zero] at hs
        exact hs.elim
      obtain ⟨i,hi⟩ := hs
      obtain ⟨s',rfl⟩ := (SimplexBoundary.mem_range_facet s i).2 hi
      have h := hy n (cofaceEmb i) (Nat.lt_succ_self n)
      have e := reducedSet_eq_point x r (by omega : n < r) (y n (cofaceEmb i) (Nat.lt_succ_self n))
      rw [e,orderSimplexMap_coface] at h
      exact (DFunLike.congr_fun h s').symm
    refine ⟨reducedBasepoint x r n,fun m e hm => ?_,hv n hn ⟨τ,low⟩⟩
    rw [reducedBasepoint_sface,reducedSet_eq_point x r (by omega : m < r) (y m e hm)]
  · have low : LowConst x r τ := by
      intro m hm e
      have h := hy m e (by omega)
      have e0 := (y m e (by omega)).2 m hm (RelEmbedding.refl _)
      rw [orderSimplexMap_refl,ContinuousMap.comp_id] at e0
      exact h.symm.trans e0
    let a : (reducedSet x r).obj (op ⦋n⦌ₛ) := ⟨τ,low⟩
    refine ⟨a,fun m e hm => ?_,ContinuousMap.HomotopicRel.refl _⟩
    refine Subtype.ext ?_
    exact (sface_reducedSet x r e a).trans (hy m e hm).symm

def sphereChain (n : ℕ) (f : BasedSimplex x n) : Chains ℚ X n :=
  Chains.generator f.simplex - Chains.generator (BasedSimplex.const x n).simplex

theorem boundary_sphereChain (n : ℕ) (f : BasedSimplex x (n+1)) :
    Chains.boundary ℚ n (sphereChain x (n+1) f) = 0 := by
  rw [sphereChain,map_sub,sub_eq_zero,Chains.boundary_generator,Chains.boundary_generator]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show f.simplex.comp (facet i) = (BasedSimplex.const x (n+1)).simplex.comp (facet i)
    from ContinuousMap.ext fun s => f.boundary_eq _ (SimplexBoundary.facet_mem_boundary i s)]

theorem exists_sphere_cycle (hr : 2 ≤ r) (hv : ∀ i < r, Hurewicz.Vanishes x i) (n : ℕ)
    (hn : n+1 < 2*r) (z : Chains ℚ X (n+1)) (hz : Chains.boundary ℚ n z = 0) :
    ∃ c : BasedSimplex x (n+1) →₀ ℚ, ∃ w : Chains ℚ X (n+2),
      z - Finsupp.linearCombination ℚ (sphereChain x (n+1)) c = Chains.boundary ℚ (n+1) w := by
  obtain ⟨w,hw,b,hb⟩ := surjective_succ (reducedInclusion_sface x r)
    (boundaryExtensions_reducedSet x r hv) n z hz
  have low : ∀ (m : ℕ) (a : (reducedSet x r).obj (op ⦋m⦌ₛ)),
      Vanishes (reducedKan x r) r m a := fun m a k hk e => by
    refine Subtype.ext ?_
    rw [sface_reducedSet]
    exact a.2 k hk e
  obtain ⟨y,hy,u,hu⟩ := stable_iterate stableExactness (reducedKan x r) n (n+1) le_rfl r hr hn w
    (fun a _ => low _ a) (by
      rw [hw]
      exact Submodule.zero_mem _)
  have hyc : chainBd (reducedSet x r) n y = 0 := by
    have h := congrArg (chainBd (reducedSet x r) n) hu
    rw [map_sub,hw,chainBd_chainBd,zero_sub,neg_eq_zero] at h
    exact h
  have sph : ∀ a ∈ y.support, ∀ s ∈ SimplexBoundary.boundary (n+1), a.1 s = x := by
    intro a ha s hs
    obtain ⟨i,hi⟩ := hs
    obtain ⟨s',rfl⟩ := (SimplexBoundary.mem_range_facet s i).2 hi
    have h := congrArg Subtype.val (hy ha n (Nat.lt_succ_self n) (cofaceEmb i))
    rw [sface_reducedSet,orderSimplexMap_coface] at h
    exact DFunLike.congr_fun h s'
  let π := Finsupp.lmapDomain ℚ ℚ (reducedInclusion x r (n+1))
  have homologous : ∃ b' : Chains ℚ X (n+2),
      (show Chains ℚ X (n+1) from π y) - z = Chains.boundary ℚ (n+1) b' := by
    refine ⟨b - Finsupp.lmapDomain ℚ ℚ (reducedInclusion x r (n+2)) u,?_⟩
    have nat := mapDomain_chainBd (A := reducedSet x r) (B := singularDelta X)
      (reducedInclusion x r) (fun p q e a =>
        (reducedInclusion_sface x r p q e a).trans (sface_singularDelta e _).symm) (n+1) u
    have e1 : Chains.boundary ℚ (n+1)
        (show Chains ℚ X (n+2) from Finsupp.lmapDomain ℚ ℚ (reducedInclusion x r (n+2)) u) =
          (show Chains ℚ X (n+1) from π (w - y)) := by
      rw [hu]
      exact (chainBd_singularDelta (n+1) _).symm.trans nat
    rw [map_sub,← hb,e1,map_sub]
    change π y - z = (π w - z) - (π w - π y)
    abel
  obtain ⟨b',hb'⟩ := homologous
  let q : (reducedSet x r).obj (op ⦋n+1⦌ₛ) → BasedSimplex x (n+1) := fun a =>
    if h : ∀ s ∈ SimplexBoundary.boundary (n+1), a.1 s = x then ⟨a.1,h⟩
    else BasedSimplex.const x (n+1)
  have qs : ∀ a ∈ y.support, (q a).simplex = a.1 := fun a ha => by
    simp only [q,dite_eq_left (sph a ha)]
  let total : ℚ := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) y
  let κ : SingularSimplex X (n+1) := (BasedSimplex.const x (n+1)).simplex
  have split : (show Chains ℚ X (n+1) from π y) =
      Finsupp.linearCombination ℚ (sphereChain x (n+1)) (Finsupp.lmapDomain ℚ ℚ q y) +
        total • Chains.generator κ := by
    refine supported_eq (M := Chains ℚ X (n+1)) π
      ((Finsupp.linearCombination ℚ (sphereChain x (n+1))).comp (Finsupp.lmapDomain ℚ ℚ q) +
        (Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))).smulRight (Chains.generator κ))
      {a | (q a).simplex = a.1} (fun a ha => ?_) y
      (fun a ha => qs a ha)
    have one : Finsupp.lmapDomain ℚ ℚ q (Finsupp.single a 1) = Finsupp.single (q a) 1 :=
      Finsupp.mapDomain_single
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smulRight_apply,one,
      Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul,
      one_smul,sphereChain]
    refine Eq.trans ?_ (sub_add_cancel _ _).symm
    rw [ha]
    exact Finsupp.mapDomain_single
  have constant : ∃ d : Chains ℚ X (n+2),
      total • Chains.generator κ = Chains.boundary ℚ (n+1) d := by
    have face : ∀ (p : ℕ) (i : Fin (p+2)),
        (BasedSimplex.const x (p+1)).simplex.comp (facet i) = (BasedSimplex.const x p).simplex :=
      fun _ _ => rfl
    have bd : ∀ p : ℕ, Chains.boundary ℚ p (Chains.generator (BasedSimplex.const x (p+1)).simplex) =
        (if Even (p+2) then (0 : ℚ) else 1) •
          Chains.generator (BasedSimplex.const x p).simplex := by
      intro p
      rw [Chains.boundary_generator]
      simp only [face]
      rw [← Finset.sum_smul,Fin.sum_neg_one_pow]
    by_cases he : Even (n+3)
    · have zero : total = 0 := by
        have h0 : Chains.boundary ℚ n (show Chains ℚ X (n+1) from π y) = 0 := by
          have nat := mapDomain_chainBd (A := reducedSet x r) (B := singularDelta X)
            (reducedInclusion x r) (fun p q' e a =>
              (reducedInclusion_sface x r p q' e a).trans (sface_singularDelta e _).symm) n y
          refine (chainBd_singularDelta n _).symm.trans (nat.trans ?_)
          rw [hyc,map_zero]
          rfl
        have sl : ∀ d : BasedSimplex x (n+1) →₀ ℚ,
            Chains.boundary ℚ n (Finsupp.linearCombination ℚ (sphereChain x (n+1)) d) = 0 := by
          intro d
          rw [Finsupp.linearCombination_apply,map_finsuppSum]
          exact Finset.sum_eq_zero fun f _ => by
            change Chains.boundary ℚ n (d f • sphereChain x (n+1) f) = 0
            rw [map_smul,boundary_sphereChain,smul_zero]
        have odd : ¬Even (n+2) := by
          rw [Nat.even_add_one] at he
          exact he
        rw [split,map_add,sl,zero_add,map_smul] at h0
        change total • Chains.boundary ℚ n
          (Chains.generator (BasedSimplex.const x (n+1)).simplex) = 0 at h0
        rw [bd,ite_eq_right odd,one_smul] at h0
        exact (Finsupp.single_eq_zero.mp (show Finsupp.single (BasedSimplex.const x n).simplex total =
          0 by rwa [← Finsupp.smul_single_one]))
      exact ⟨0,by rw [zero,zero_smul,map_zero]⟩
    · have he' : ¬Even (n+1+2) := he
      refine ⟨total • Chains.generator (BasedSimplex.const x (n+2)).simplex,?_⟩
      rw [map_smul,bd,ite_eq_right he',one_smul]
  obtain ⟨d,hd⟩ := constant
  refine ⟨Finsupp.lmapDomain ℚ ℚ q y,d - b',?_⟩
  rw [map_sub,← hd,← hb',split]
  abel

theorem torsion_of_rationalHomology_vanishes (hr : 2 ≤ r) (hv : ∀ i < r, Hurewicz.Vanishes x i)
    (n : ℕ) (hn : n+3 < 2*r)
    (hH : ∀ z : Chains ℚ X (n+2), Chains.boundary ℚ (n+1) z = 0 →
      ∃ w : Chains ℚ X (n+3), Chains.boundary ℚ (n+2) w = z)
    (f : BasedSimplex x (n+2)) : ∃ k : ℤ, k ≠ 0 ∧ k • f.homotopyClass = 0 := by
  obtain ⟨w,hw⟩ := hH (sphereChain x (n+2) f) (boundary_sphereChain x (n+1) f)
  exact sphere_torsion_of_boundary x r stableExactness hr hv n hn f w hw

end Novikov.Serre
