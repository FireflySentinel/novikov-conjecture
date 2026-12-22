module

public import Novikov.WallSurgery.Odd.Transvection

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)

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

variable (P) in
def HasClass (v : ι → Homology ℤ (Cover U P.map) k) (θ : OddLGroup w k) : Prop :=
  ∃ (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f),
    coreClass f = v ∧ IsClassOf k hf.relations θ

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] [DecidableEq κ] in
theorem relations_comp_equiv {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (e : κ ≃ ι) :
    (hf.comp e.injective).relations =
      hf.relations.comap (LinearMap.funLeft _ _ (e.sumCongr e).symm) := by
  have hC : coreUnion (f ∘ e) = coreUnion f :=
    e.surjective.iUnion_comp fun i => range fun a => (f i (a, 0)).1.1
  have hb : boundarySpheres (f ∘ e) = boundarySpheres f ∘ e.sumCongr e := by
    funext t
    rcases t with i | i <;> rfl
  have h : ∀ t a, ((boundarySpheres f ∘ e.sumCongr e) t a).1.1 ∈ (coreUnion f)ᶜ := fun t a =>
    hf.boundary_notMem _ a
  refine Eq.trans ?_ (relationsOff_comp_equiv («w» := w) (e.sumCongr e) hf.boundary_notMem)
  refine (relationsOff_congr hC _ fun t a => ?_).trans ?_
  · rw [hb]
    exact h t a
  · congr 1

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] [DecidableEq ι] [DecidableEq κ] in
theorem HasClass.reindex {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasClass P v θ) (e : κ ≃ ι) : HasClass P (v ∘ e) θ := by
  obtain ⟨f, hf, rfl, hθ⟩ := h
  refine ⟨f ∘ e, hf.comp e.injective, rfl, ?_⟩
  rw [relations_comp_equiv]
  exact hθ.reindex e

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem HasClass.changes {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasClass P v θ) {E : GL ι Λ} (hE : Changes P E) :
    HasClass P (fun i => combination v fun j => E.val j i) θ := by
  obtain ⟨f, hf, rfl, hθ⟩ := h
  obtain ⟨g, hg, hc, hr⟩ := hE f hf
  refine ⟨g, hg, hc, ?_⟩
  rw [hr]
  exact hθ.comap_TU (star E)⁻¹ _ fun _ => rfl

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem HasClass.adjoin (hk : 2 ≤ k)
    (hP : IsConnectedMap k P.map) {v : ι → Homology ℤ (Cover U P.map) k} {θ : OddLGroup w k}
    (h : HasClass P v θ) (s : ℕ) : HasClass P (Sum.elim v (0 : Fin s → _)) θ := by
  obtain ⟨f, hf, rfl, hθ⟩ := h
  obtain ⟨g, hg, hc, hr⟩ := exists_adjoin_trivial hk P hP f hf s
  refine ⟨g, hg, hc, ?_⟩
  rw [hr]
  exact hθ.adjoin s

theorem HasClass.unique (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (hP : IsConnectedMap k P.map) {v : ι → Homology ℤ (Cover U P.map) k} {θ θ' : OddLGroup w k}
    (h : HasClass P v θ) (h' : HasClass P v θ') : θ = θ' := by
  obtain ⟨f, hf, hfv, hθ⟩ := h
  obtain ⟨g, hg, hgv, hθ'⟩ := h'
  exact (isClassOf_of_coreClass_eq hk hX P hP f g hf hg (hfv.trans hgv.symm) hθ).unique hθ'

end Obstruction

end Novikov.WallSurgery.Odd
