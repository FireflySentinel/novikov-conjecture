module

public import Novikov.WallSurgery.Odd.LagrangianEvenNumberKernel

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.HomotopySphere.EvenSurgery (supportedIn_empty_eq_bot)
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass deckAction)
open Novikov.SmoothCobordism

universe u

section Relative

variable {X : Type*} [TopologicalSpace X] (B : Set X)

def relCycleSub (m : ℕ) : Submodule ℤ (Chains ℤ X (m + 1)) :=
  (supportedIn ℤ B m).comap (boundary ℤ m)

def relCycleMap (m : ℕ) : relCycleSub B m →ₗ[ℤ] (Relative.complex ℤ B).cycles (m + 1) :=
  LinearMap.codRestrict ((Relative.complex ℤ B).cycles (m + 1))
    (((supportedComplex ℤ B).projection.f (m + 1)).comp (relCycleSub B m).subtype)
    fun c => (Subcomplex.projection_mem_cycles _).2 c.2

def relCl (m : ℕ) : relCycleSub B m →ₗ[ℤ] Relative.Homology ℤ B (m + 1) :=
  ((Relative.complex ℤ B).boundariesInCycles (m + 1)).mkQ.comp (relCycleMap B m)

theorem relCl_eq_of_sub_mem {m : ℕ} (c c' : relCycleSub B m)
    (h : c.1 - c'.1 ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ B (m + 1)) :
    relCl B m c = relCl B m c' :=
  relativeClass_eq_of_sub_mem (A := B) ((Subcomplex.projection_mem_cycles _).2 c.2)
    ((Subcomplex.projection_mem_cycles _).2 c'.2) h

end Relative

theorem map_finsupp_zsmul_eq {α β M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (L : M →ₗ[ℤ] N) (R : P →ₗ[ℤ] N) (a : α → M) (p : α → P)
    (h : ∀ x, L (a x) = R (p x)) (s : β →₀ ℤ) (f : β → α) :
    L (s.sum fun g n => n • a (f g)) = R (s.sum fun g n => n • p (f g)) := by
  rw [map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_zsmul, map_zsmul, h]

theorem coe_finsupp_zsmul {β M : Type*} [AddCommGroup M] (S : Submodule ℤ M) (s : β →₀ ℤ)
    (f : β → S) : ((s.sum fun g n => n • f g : S) : M) = s.sum fun g n => n • (f g : M) := by
  rw [Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
  rfl

theorem eval_of_dual {X : Type*} [TopologicalSpace X] [T2Space X] {B : Set X} {k : ℕ}
    (hcol : IsCollaredManifold (2 * k + 1) B) (μ : FundamentalFamily B (2 * k + 1))
    (ψ : compactCocycles ℤ B (k + 1)) (y : Chains ℤ X (k + 1))
    (hy : y ∈ (singularComplex ℤ X).cycles (k + 1))
    (hdual : IsDualClass μ ψ ((singularComplex ℤ X).cycleClass y hy))
    (V : relCycleSub B k)
    (hyV : y + V.1 ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔ supportedIn ℤ B (k + 1))
    (Ψ : compactCocycles ℤ (∅ : Set X) (k + 1))
    (hΨ : ∀ D : CompactCohomology ℤ (∅ : Set X) (k + 1) ≃ₗ[ℤ] Relative.Homology ℤ B (k + 1),
      (∀ (φ : compactCocycles ℤ (∅ : Set X) (k + 1)) (K : Set X) (hK : IsCompact K),
        (∀ c ∈ supportedIn ℤ Kᶜ (k + 1), φ.1 c = 0) →
          ∃ hc : (supportedComplex ℤ B).projection.f (k + 1)
              (capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) φ.1
                (intCast ℤ (2 * k + 1 + 1) (μ.chain K hK))) ∈
              (Relative.complex ℤ B).cycles (k + 1),
            D (compactClass ℤ φ) = (Relative.complex ℤ B).cycleClass _ hc) →
      D (compactClass ℤ Ψ) = relCl B k V) :
    ψ.1 y = -Ψ.1 y := by
  have hψcoc : coboundary ℤ (k + 1) ψ.1 = 0 := LinearMap.mem_ker.1 ψ.2.2
  obtain ⟨K, hK, hψo⟩ := ψ.2.1.2
  have h0 : ∀ c ∈ supportedIn ℤ (∅ : Set X) (k + 1), ψ.1 c = 0 := fun c hc => by
    rw [supportedIn_empty_eq_bot, Submodule.mem_bot] at hc
    rw [hc, map_zero]
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : compactCocycles ℤ (∅ : Set X) (k + 1), ψ'.1 = ψ.1 :=
    ⟨⟨ψ.1, ⟨h0, K, hK, hψo⟩, ψ.2.2⟩, rfl⟩
  have hψ'o : ∀ c ∈ supportedIn ℤ Kᶜ (k + 1), ψ'.1 c = 0 := fun c hc => by
    rw [hψ']
    exact hψo c hc
  obtain ⟨D, hD⟩ := exists_absoluteDuality ℤ hcol μ (k + 1) (k + 1) (by omega)
  obtain ⟨hc₁, hD₁⟩ := hD ψ' K hK hψ'o
  obtain ⟨hc₂, hD₂⟩ := hdual K hK hψo
  set cp : Chains ℤ X (k + 1) := capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) ψ.1
    (intCast ℤ (2 * k + 1 + 1) (μ.chain K hK)) with hcp
  have hcpy : cp - y ∈ LinearMap.range (boundary ℤ (k + 1)) := by
    obtain ⟨v, hv⟩ := ((singularComplex ℤ X).cycleClass_eq_iff hy hc₂).1 hD₂.symm
    exact ⟨-v, (map_neg (boundary ℤ (k + 1)) v).trans ((congrArg Neg.neg hv).trans (neg_sub _ _))⟩
  have hcp' : capAt ℤ (k + 1) (k + 1) (2 * k + 1 + 1) (by omega) ψ'.1
      (intCast ℤ (2 * k + 1 + 1) (μ.chain K hK)) = cp := by
    rw [hψ']
  have hmem : cp ∈ relCycleSub B k := by
    rw [← hcp']
    exact (Subcomplex.projection_mem_cycles _).1 hc₁
  have h₁ : D (compactClass ℤ ψ') = relCl B k ⟨cp, hmem⟩ := by
    refine hD₁.trans ?_
    refine relativeClass_eq_of_sub_mem (A := B) hc₁ ((Subcomplex.projection_mem_cycles _).2 hmem) ?_
    rw [hcp', sub_self]
    exact Submodule.zero_mem _
  have h₂ : relCl B k ⟨cp, hmem⟩ = relCl B k (-V) := by
    refine relCl_eq_of_sub_mem B _ _ ?_
    have e : cp - (-V).1 = (cp - y) + (y + V.1) := by
      rw [NegMemClass.coe_neg]
      abel
    change cp - (-V).1 ∈ _
    rw [e]
    exact add_mem (Submodule.mem_sup_left hcpy) hyV
  have h₃ : compactClass ℤ (ψ' + Ψ) = 0 := by
    refine D.injective ?_
    rw [map_add, map_add, h₁, h₂, map_neg, map_zero]
    exact (congrArg (fun a => -relCl B k V + a) (hΨ D hD)).trans (neg_add_cancel _)
  obtain ⟨η, -, hη⟩ := (Submodule.Quotient.mk_eq_zero _).1 h₃
  have hηe : coboundary ℤ k η = ψ'.1 + Ψ.1 := hη
  have h := LinearMap.congr_fun hηe y
  have hyb : boundary ℤ k y = 0 := hy
  change η (boundary ℤ k y) = ψ'.1 y + Ψ.1 y at h
  rw [hyb, map_zero, hψ'] at h
  exact eq_neg_of_add_eq_zero_left h.symm

section Deck

variable {π : Type} [Group π] {κ : Type*} [Fintype κ] {Z Z' : Type*} [TopologicalSpace Z]
  [MulAction π Z] [ContinuousConstSMul π Z] [TopologicalSpace Z'] [MulAction π Z']
  [ContinuousConstSMul π Z']

def translateSum (s : κ → π →₀ ℤ) {n : ℕ} (c : κ → Chains ℤ Z n) : Chains ℤ Z n :=
  ∑ t, (s t).sum fun g m => m • push ℤ (translate π g⁻¹) n (c t)

theorem push_translateSum (q : C(Z, Z')) (hq : ∀ (g : π) z, q (g • z) = g • q z) (s : κ → π →₀ ℤ)
    {n : ℕ} (c : κ → Chains ℤ Z n) :
    push ℤ q n (translateSum s c) = translateSum s fun t => push ℤ q n (c t) := by
  unfold translateSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun g _ => ?_
  have h : q.comp (translate π g⁻¹) = (translate π g⁻¹).comp q :=
    ContinuousMap.ext fun z => hq g⁻¹ z
  rw [map_zsmul, push_comp, push_comp, h]

theorem boundary_translateSum (s : κ → π →₀ ℤ) {n : ℕ} (c : κ → Chains ℤ Z (n + 1)) :
    boundary ℤ n (translateSum s c) = translateSum s fun t => boundary ℤ n (c t) := by
  unfold translateSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [map_zsmul, ← push_boundary]

end Deck

theorem exists_chain_of_relation {d : ℕ} {Y : Type*} [TopologicalSpace Y] {M : Type*}
    [TopologicalSpace M] {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y} {φ : C(M, Y)}
    {k : ℕ} {κ : Type*} [Fintype κ]
    (x : κ → OrientedGroupRing (1 : Multiplicative (Fin d → ℤ) →* ℤˣ))
    (L : κ → C(HandleSphere (k + 1), Cover U φ))
    (h : ∑ t, (op (x t)) • (sphereImage (L t) : Homology ℤ (Cover U φ) k) = 0) :
    ∃ C : Chains ℤ (Cover U φ) (k + 1), boundary ℤ k C =
      translateSum (fun t => (OrientedGroupRing.toGroupRing (x t)).coeff)
        fun t => push ℤ (L t) k (sphereCycle k) := by
  have hcyc : ∀ t, push ℤ (L t) k (sphereCycle k) ∈
      (singularComplex ℤ (Cover U φ)).cycles k := fun t =>
    (inducedMap ℤ (L t)).maps_cycles (sphereCycle_mem k)
  have himg : ∀ t, (sphereImage (L t) : Homology ℤ (Cover U φ) k) =
      (singularComplex ℤ (Cover U φ)).cycleClass _ (hcyc t) := fun t => by
    unfold sphereImage
    rw [← cycleClass_sphereCycle]
    exact (inducedMap ℤ (L t)).homologyMap_cycleClass (sphereCycle_mem k)
  choose hmem hclass using fun t => op_smul_cycleClass (x t)
    (push ℤ (L t) k (sphereCycle k)) (hcyc t)
  let cl : (singularComplex ℤ (Cover U φ)).cycles k →ₗ[ℤ] Homology ℤ (Cover U φ) k :=
    ((singularComplex ℤ (Cover U φ)).boundariesInCycles k).mkQ
  have h₂ : cl (∑ t, ⟨_, hmem t⟩) = 0 := by
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [himg t]
    exact (hclass t).symm
  have h₃ := (Submodule.Quotient.mk_eq_zero _).1 h₂
  obtain ⟨C, hC⟩ := h₃
  refine ⟨C, hC.trans ?_⟩
  exact AddSubmonoidClass.coe_finsetSum (fun t =>
    (⟨_, hmem t⟩ : (singularComplex ℤ (Cover U φ)).cycles k)) Finset.univ

end Novikov.WallSurgery.Odd
