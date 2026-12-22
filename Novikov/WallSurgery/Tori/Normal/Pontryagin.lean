module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.WallSurgery.Tori.Normal.Cells
public import Novikov.WallSurgery.Tori.Normal.Grass
public import Novikov.WallSurgery.Tori.Normal.PontryaginClosed
public import Novikov.WallSurgery.Tori.Normal.PontryaginVanishing

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace unitInterval Matrix Novikov.PontryaginDef
open scoped Manifold ContDiff Topology Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold)

variable {k n K m r : ℕ} (y : StructureRep k n) (hr : 2 ≤ r) (hm : m = n + k + r + K)
  (hK : n + k + 2 ≤ K)
  (D : (x : y.manifold) →
    (TangentSpace (manifoldModel (k + n)) x × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ))
  (hDc : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold × (Fin r → ℝ) =>
    D p.1.proj (p.1.2, p.2))
  (hDi : ∀ x, Injective (D x))
  (J : (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ))
  (hD : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → ∀ v w,
    D (y.collar.toFun a)
        (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a v, w) =
      J (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarCoord a v, w))
  (P : C(y.manifold, NormalGrass m K)) (hP : ∀ x v, (P x).1.mulVec (D x v) = 0)
  (P₀ : NormalGrass m K)
  (hP₀ : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → P (y.collar.toFun a) = P₀)
  (χ : Disc k ≃ₜ (Fin k → unitInterval))
  (hχ : ∀ u : Disc k, ‖(u : EuclideanSpace ℝ (Fin k))‖ = 1 ↔ χ u ∈ Cube.boundary (Fin k))
  (f : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀))
  (F : C(y.manifold, NormalGrass m K)) (hF : ∀ x, F x = f (y.map x).2 (χ (y.map x).1))
  (H : ContinuousMap.HomotopicRel P F
    {x | ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1})

include hr hm hDc hDi hD hP hP₀ in
theorem exists_normalFraming (k0 : 0 < k) : ∃ Fr : NormalFraming y r m K,
    Fr.P = P ∧ HEq Fr.P₀ P₀ := by
  have inj : Injective J := by
    refine (injective_iff_map_eq_zero J).2 fun p h => ?_
    obtain ⟨z, w⟩ := p
    obtain ⟨c, hc⟩ := NormalFraming.exists_collar_quarter (k := k) (n := n) k0
    have s : (c.1.2.2 : ℝ) < 1 / 2 := by
      rw [hc]
      norm_num
    obtain ⟨v, hv⟩ := surjective_mfderiv_collarVec c (by rw [hc]; norm_num) z
    have e := hD c s v w
    change _ = J (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarVec c v, w) at e
    rw [hv, h] at e
    have q := hDi (y.collar.toFun c) (e.trans (map_zero _).symm)
    obtain ⟨h1, h2⟩ := Prod.mk.inj q
    have v0 : v = 0 :=
      ((y.collar.isLocalDiffeomorph c).mfderivToContinuousLinearEquiv (by simp)).injective
        (h1.trans (map_zero _).symm)
    refine Prod.ext ?_ h2
    change z = 0
    rw [← hv, v0]
    exact map_zero _
  exact ⟨{
    rank := by omega
    extra := by omega
    D := D
    continuous_D := hDc
    injective_D := hDi
    J := J
    injective_J := inj
    collar_D := hD
    P := P
    normal := hP
    P₀ := P₀
    collar_P := hP₀ }, rfl, HEq.rfl⟩

include hr hm hDc hDi hD hP hP₀ hχ hF H in
theorem exists_vanishing_map (k0 : 0 < k) :
    ∃ Φ : C(Torus n × Torus k, NormalGrass m K), (∀ t u, Φ (t, cubeTorus k u) = f t u) ∧
      ∀ (j : ℕ) (c : LinearStableCochain (4*(j+1))), IsLinearStableCocycle c →
        LinearNormalizedPontryagin j c → ∀ a,
          IsFrameClass (d := n + k + r) (fun w => 1 - (Φ w).1) c a → a = 0 := by
  obtain ⟨Fr, hP', hP₀'⟩ := exists_normalFraming y hr hm D hDc hDi J hD P hP P₀ hP₀ k0
  subst hP'
  cases hP₀'
  exact Fr.exists_vanishing k0 χ hχ f F hF H

include hr hm hK hDc hDi hD hP hP₀ hχ hF H

theorem isOfFinOrder_gaussCell :
    ∀ (s : ℕ) (e : Fin (s + 1) ↪ Fin n) (l : ℕ), l ≠ 0 →
      ∀ g : C(Torus n, Ω^ (Fin k) (NormalGrass m K) P₀),
      g.Homotopic (f.comp (torusNsmul n l)) → (∀ z ∈ torusSkeleton n s, g z = f 0) →
      ∀ a : Ω^ (Fin (s + 1)) (Ω^ (Fin k) (NormalGrass m K) P₀) (f 0),
        (∀ t, a t = g (torusExtend e (cubeTorus (s + 1) t))) → IsOfFinOrder (loopClass a) := by
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · exact isOfFinOrder_gaussCell_closed y hr hm hK D hDc hDi J hD P hP P₀ hP₀ χ hχ f F hF H k0
  · obtain ⟨Φ, hΦ, hvan⟩ := exists_vanishing_map y hr hm D hDc hDi J hD P hP P₀ hP₀ χ hχ f F hF
      H k0
    exact isOfFinOrder_cell_of_vanishing hr hm hK P₀ f Φ hΦ hvan

theorem isOfFinOrder_gaussBase [NeZero k] :
    IsOfFinOrder (loopClass (f 0)) := by
  obtain ⟨Φ, hΦ, hvan⟩ := exists_vanishing_map y hr hm D hDc hDi J hD P hP P₀ hP₀ χ hχ f F hF
    H (Nat.pos_of_ne_zero (NeZero.ne k))
  exact isOfFinOrder_base_of_vanishing hr hm hK P₀ f Φ hΦ hvan

end Novikov.WallSurgery.Tori
