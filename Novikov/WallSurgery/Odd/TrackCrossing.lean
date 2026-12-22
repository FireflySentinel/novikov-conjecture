module

public import Novikov.WallSurgery.Odd.TrackFinger
public import Novikov.WallSurgery.Odd.FingerRelations

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_relations_of_crossing (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (hgen : IsGenericTrack K)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (h0 : ∀ i p, K i (0, p) = f i p)
    (t₀ : ℝ) (ht₀ : t₀ ∈ crossingTimes K) (a b : ℝ) (ha : 0 ≤ a) (hat : a < t₀) (htb : t₀ < b)
    (hb : b ≤ 1) (hfree : ∀ τ ∈ Icc a b, τ ∈ crossingTimes K → τ = t₀) :
    ∃ s ∈ Ico a t₀, ∃ t ∈ Ioc t₀ b, ∃ (g g' : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g)
      (hg' : P.IsTubeSystem g'), IsShrinking K g s ∧ IsShrinking K g' t ∧
      ∃ D : Matrix ι ι Λ, hg'.relations =
        hg.relations.comap (mulVecRight (upperGL (D - sign k • Dᴴ)).val) := by
  obtain ⟨s, hs, t, ht, g, g', hg, hg', hgs, hgt, K', i, j, α, β, Θ, s', t', h, h', hh, hh',
    hK', hc, hhs, hht, e, e'⟩ := exists_isLinearCrossing P K hK hgen f hf h0 t₀ ht₀ a b ha
      hat htb hb hfree
  refine ⟨s, hs, t, ht, g, g', hg, hg', hgs, hgt, ?_⟩
  obtain ⟨i₀, j₀, f', H, G, c, ℓ, m, r, x1, z1, σ₀, κ, e₀, ε, D, E, hF, hcase⟩ :=
    exists_fingerData_of_isLinearCrossing hk P K' hK' i j α β Θ s' t' hc h h' hh hh' hhs hht
  set B : Matrix ι ι Λ := single i₀ j₀
    (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single c (ε : ℤ)) : Λ)
  have hR : E.system.relations =
      D.straight.relations.comap (mulVecRight (upperGL (B - sign k • Bᴴ)).val) :=
    Submodule.ext fun x => by
      rw [Submodule.mem_comap, mulVecRight_apply]
      exact relations_fingerTubes hk D E hF x
  rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨B, by rw [← e', ← h₂, hR, h₁, e]⟩
  · refine ⟨-B, ?_⟩
    have hm : (upperGL (B - sign k • Bᴴ)).val * (upperGL (-B - sign k • (-B)ᴴ)).val = 1 := by
      change fromBlocks 1 (B - sign k • Bᴴ) 0 1 * fromBlocks 1 (-B - sign k • (-B)ᴴ) 0 1 = 1
      have h₀ : -B - sign k • (-B)ᴴ + (B - sign k • Bᴴ) = 0 := by
        rw [conjTranspose_neg, smul_neg]
        abel
      rw [fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, h₀]
      exact fromBlocks_one
    rw [← e, ← h₂, ← e', ← h₁, hR]
    ext x
    simp only [Submodule.mem_comap, mulVecRight_apply, mulVec_mulVec, hm, one_mulVec]

end

end Novikov.WallSurgery.Odd
