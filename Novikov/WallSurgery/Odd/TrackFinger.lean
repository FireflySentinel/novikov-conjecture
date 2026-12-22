module

public import Novikov.WallSurgery.Odd.TrackFingerSweep
public import Novikov.WallSurgery.Odd.FingerClasses

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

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

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_fingerData_of_isLinearCrossing (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Fintype ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (i j : ι)
    (α β : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1))
    (Θ : FingerSpace k → P.manifold) (s t : ℝ) (hc : IsLinearCrossing K i j α β Θ s t)
    (h h' : ι → FramedTube U P.map k) (hh : P.IsTubeSystem h) (hh' : P.IsTubeSystem h')
    (hs : IsShrinking K h s) (ht : IsShrinking K h' t) :
    ∃ (i₀ j₀ : ι) (f H G : ι → FramedTube U P.map k) (a : Multiplicative (Fin d → ℤ))
      (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
      (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) (r : ℝ)
      (x1 z1 : EuclideanSpace ℝ (Fin k)) (σ κ : ℝ) (e' : EuclideanSpace ℝ (Fin k)) (ε : ℤˣ)
      (D : IsFingerData f H i₀ j₀ a ℓ m r x1 z1 σ κ e')
      (E : IsFingerTubes P f H G i₀ j₀ a ℓ m σ κ x1 z1), IsFingerFrame ℓ m ε ∧
      (D.straight.relations = hh.relations ∧ E.system.relations = hh'.relations ∨
        D.straight.relations = hh'.relations ∧ E.system.relations = hh.relations) := by
  obtain ⟨β₀, K₀, α', β', Θ', N, φ, ρ, C, h0, hK₀v, hβr, hφ, hρ, hg₁, hg₂⟩ :=
    exists_crossData hk P K hK i j α β Θ s t hc h hh hs
  obtain ⟨Z, γ, Ξ, ℓ, m, ε, f, hf, lam, ε₀, ρf, ρj, hframe, hZ, hΞ, hΞo, hlam, hlam1, hε, hε4,
    hρf, hρj, hup, hlow, hgf, hgj, hcore, hnear⟩ :=
    exists_fingerPre hk P C h hh h0 φ hφ ρ hρ hg₁ hg₂
  obtain ⟨H, hH, a, r, Z', ψ, L, hHr, hstr, hoff, hrρf, -, hZ'm, hψ, hL, hHin, hHout, hthin⟩ :=
    exists_fingerStraight P C h hh h0 hZ hΞ hΞo hlam hlam1 hε hε4 hρf hρj hup hlow hgf hgj
      hcore hnear
  obtain ⟨κ, hp⟩ := exists_fingerParameters_of_offset hk hf hH hstr hoff
  obtain ⟨e', he', hbase⟩ := hframe.base
  have D : IsFingerData f H i j a ℓ m r 0 0 (r / 2) κ e' :=
    ⟨hf, hH, hstr, hoff, hp, he', hbase, hframe.mbase⟩
  obtain ⟨G, hG, -, hoffG, hinner, houter⟩ := exists_fingerTubes hf hH hstr hp
  have E : IsFingerTubes P f H G i j a ℓ m (r / 2) κ 0 0 := ⟨hG, hoffG, hinner, houter⟩
  refine ⟨i, j, f, H, G, a, ℓ, m, r, 0, 0, r / 2, κ, e', ε, D, E, hframe, Or.inl ⟨hHr, ?_⟩⟩
  exact relations_eq_of_fingerTubes P K hK C hK₀v hβr h' hh' ht hf hH hG hstr hp hoffG hinner
    houter hlam hlam1 hε hε4 hrρf hgf hZ'm hup hL hψ hHin hHout hthin

end

end Novikov.WallSurgery.Odd
