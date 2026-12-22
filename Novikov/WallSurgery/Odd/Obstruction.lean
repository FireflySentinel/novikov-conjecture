module

public import Novikov.WallSurgery.Odd.SurgeryKernel
public import Novikov.WallSurgery.Odd.SpanUniqueness

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)

universe u

section Obstruction

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

variable {P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z}

theorem exists_hasStableClass (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) {r : ℕ} (v : Fin r → Homology ℤ (Cover U P.map) k)
    (hv : surgeryKernel w U P.map k = Submodule.span Λᵐᵒᵖ (range v)) :
    ∃ θ, HasStableClass P v θ := by
  obtain ⟨f, hf, rfl⟩ := exists_tubeSystem hk P hP v fun i =>
    hv ▸ Submodule.subset_span (mem_range_self i)
  obtain ⟨-, -, -, ⟨p, q, ⟨e₁⟩⟩, p', q', ⟨e₂⟩⟩ := relations_isLagrangian hk hX P hP f hf hv
  obtain ⟨g, hg, hgc, hgr⟩ := exists_adjoin_trivial hk P hP f hf (p + p')
  have hgs : surgeryKernel w U P.map k = Submodule.span Λᵐᵒᵖ (range (coreClass g)) := by
    rw [hgc, Set.Sum.elim_range, Submodule.span_union, ← hv]
    refine (sup_eq_left.2 (Submodule.span_le.2 ?_)).symm
    rintro _ ⟨i, rfl⟩
    exact zero_mem _
  obtain ⟨h₁, h₂, h₃, -, -⟩ := relations_isLagrangian hk hX P hP g hg hgs
  have eL := (LinearEquiv.ofEq _ _ hgr).trans
    ((adjoinPlanesEquiv hf.relations).trans (freeOfStablyFree e₁ (Nat.le_add_right p p')))
  have eQ := (Submodule.quotEquivOfEq _ _ hgr).trans
    ((quotientAdjoinPlanesEquiv hf.relations).trans (freeOfStablyFree e₂ (Nat.le_add_left p' p)))
  obtain ⟨θ, hθ⟩ := exists_isClassOf (k := k) hg.relations h₁ h₂ h₃ eL eQ
  exact ⟨θ, p + p', g, hg, hgc, hθ⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem hasClass_of_hasMatrix {r : ℕ} {a : SU w k r} (ha : P.HasMatrix a) :
    ∃ v : Fin r → Homology ℤ (Cover U P.map) k,
      surgeryKernel w U P.map k = Submodule.span Λᵐᵒᵖ (range v) ∧
        HasClass P v (OddLGroup.mk a) := by
  obtain ⟨f, hf, hs, hr⟩ := (P.hasMatrix_iff a).1 ha
  refine ⟨coreClass f, hs, f, hf, rfl, r, Equiv.refl _, a, fun x => ?_, rfl⟩
  have e : x ∘ ((Equiv.refl (Fin r)).sumCongr (Equiv.refl (Fin r))).symm = x := by
    funext i
    rcases i with i | i <;> rfl
  rw [e]
  exact hr x

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] in
theorem HasClass.hasInvariant (hP : IsConnectedMap k P.map)
    {v : ι → Homology ℤ (Cover U P.map) k}
    (hv : surgeryKernel w U P.map k = Submodule.span Λᵐᵒᵖ (range v)) {θ : OddLGroup w k}
    (h : HasClass P v θ) : P.HasInvariant θ := by
  obtain ⟨f, hf, rfl, n, e, a, ha, rfl⟩ := h
  refine ⟨hP, n, a, (P.hasMatrix_iff a).2 ⟨f ∘ e, hf.comp e.injective, ?_, fun x => ?_⟩, rfl⟩
  · rw [hv]
    exact congrArg _ (e.surjective.range_comp (coreClass f)).symm
  · rw [relations_comp_equiv hf e]
    exact ha x

theorem hasInvariant_unique (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {θ θ' : OddLGroup w k} (h : P.HasInvariant θ) (h' : P.HasInvariant θ') : θ = θ' := by
  obtain ⟨hP, r, a, ha, rfl⟩ := h
  obtain ⟨-, t, b, hb, rfl⟩ := h'
  obtain ⟨v, hv, hva⟩ := hasClass_of_hasMatrix ha
  obtain ⟨u, hu, hub⟩ := hasClass_of_hasMatrix hb
  exact hva.hasStableClass.eq_of_span hk hX hP (hv.symm.trans hu) hub.hasStableClass

end Obstruction

end Novikov.WallSurgery.Odd
