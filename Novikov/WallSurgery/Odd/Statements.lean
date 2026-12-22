module

public import Novikov.WallSurgery.Odd.StatementsBase
public import Novikov.WallSurgery.Odd.ComplementAlgebra

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere CompactManifold closedModel cobordismModel
  RelativeCobordism IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel Orientation DegreeOneData
  IsPoincarePair sphereClass sphereSign FramingExtendsIn twistRelations IsOrientationChain
  identityNormalMap)

universe u

section Theorem64

variable {n k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin n → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin n → ℤ) →* ℤˣ)

theorem hasInvariant_eq_zero_iff (hk : 3 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {θ : OddLGroup w k}
    (hθ : P.HasInvariant θ) :
    θ = 0 ↔ ∃ Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      NormalBordant P.toNormalMap Q.toNormalMap ∧
        ∃ h : ContinuousMap.HomotopyEquiv Q.manifold Y, ⇑h.toFun = Q.map := by
  constructor
  · intro h0
    obtain ⟨hP, r, a, ha, rfl⟩ := hθ
    have hRU : StableSU.of w k r a ∈ RU w k := (QuotientGroup.eq_one_iff _).1 h0
    obtain ⟨M, hrM, D, M₀, -, hM₀⟩ := hasStableComplement_of_of_mem_RU a hRU
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hrM
    have hpad : padSU hrM a = sumSU a (sigmaSU w k s) := (sumSU_sigmaSU_eq_padSU a s).symm
    rw [hpad] at hM₀
    obtain ⟨f, hf, hs, hr⟩ := (P.hasMatrix_iff a).1 ha
    obtain ⟨g, hg, hgc, hgr⟩ := exists_adjoin_trivial (by omega) P hP f hf s
    obtain ⟨g', hg', hc', hr'⟩ := exists_regularHomotopy (by omega) P hP g hg
      (D.submatrix finSumFinEquiv finSumFinEquiv)
    refine exists_homotopyEquiv_of_surgery (by omega) hX P hP g' hg' ?_ fun x => ?_
    · rw [hc', hgc, Set.Sum.elim_range, Submodule.span_union, ← hs]
      refine (sup_eq_left.2 (Submodule.span_le.2 ?_)).symm
      rintro _ ⟨i, rfl⟩
      exact zero_mem _
    have hρ : D.submatrix finSumFinEquiv finSumFinEquiv -
        sign k • (D.submatrix finSumFinEquiv finSumFinEquiv).conjTranspose =
        (D - sign k • D.conjTranspose).submatrix finSumFinEquiv finSumFinEquiv := by
      rw [Matrix.conjTranspose_submatrix]
      rfl
    rw [hr', hρ]
    refine exists_comap_upperGL_of_complement finSumFinEquiv
      (blockMatrix (sumSU a (sigmaSU w k s)).1) (D - sign k • D.conjTranspose) M₀ hM₀
      hg.relations (fun y => ?_) x
    obtain ⟨hu₁, hu₂⟩ := (exists_mulVec_sumSU_sigmaSU a _).1 ⟨y, rfl⟩
    rw [hgr, mem_adjoinPlanes]
    refine ⟨(hr _).2 ?_, fun j => hu₂ j⟩
    obtain ⟨y₀, hy₀⟩ := hu₁
    refine ⟨y₀, Eq.trans ?_ hy₀⟩
    funext i
    rcases i with i | i <;> rfl
  · rintro ⟨Q, hPQ, e, he⟩
    exact hasInvariant_eq_of_normalBordant hk hX P Q hPQ hθ
      (Q.hasInvariant_zero_of_homotopyEquiv e he)

end Theorem64

end Novikov.WallSurgery.Odd
