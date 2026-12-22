module

public import Novikov.WallSurgery.Even.Kernel51

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open _root_.Novikov.WallSurgery.Even

universe u

section Kernel

variable {r : ℕ} (w : Multiplicative (Fin r → ℤ) →* ℤˣ) {Y M : Type u} [TopologicalSpace Y]
  [TopologicalSpace M] (U : UniversalCover (Multiplicative (Fin r → ℤ)) Y) (φ : C(M, Y))

theorem kernel_vanishing_of_odd_duality (k : ℕ) {B : Set (Cover U φ)}
    {B' : Set U.space} (hfB : MapsTo (Cover.map U φ) B B')
    (hB' : ∀ g : Multiplicative (Fin r → ℤ),
      MapsTo (translate (Multiplicative (Fin r → ℤ)) g) B' B')
    {zM : Chains ℤ (Cover U φ) (2 * k + 1)} {z : Chains ℤ U.space (2 * k + 1)}
    (hM : IsCapDuality w B (2 * k + 1) zM) (hX : IsCapDuality w B' (2 * k + 1) z)
    (hz : push ℤ (Cover.map U φ) (2 * k + 1) zM - z ∈
      LinearMap.range (boundary ℤ (2 * k + 1)) ⊔ supportedIn ℤ B' (2 * k + 1) ⊔
        twistRelations w (2 * k + 1))
    (hbd : (boundaryMap (Cover.map U φ) hfB).QuasiIso)
    (hlow : ∀ n < k, ∀ x, (inducedMap ℤ (Cover.map U φ)).homologyMap n x = 0 → x = 0)
    (hf : ∀ (g : Multiplicative (Fin r → ℤ)) (x : Cover U φ),
      Cover.map U φ (g • x) = g • Cover.map U φ x) :
    (∀ n, ChainSurjective (Cover.map U φ) n) ∧
    (∀ n, n ≠ k → n ≠ k + 1 → ChainInjective (Cover.map U φ) n) ∧
    (∀ q, ∀ β : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
      IsEquivariantCochain β → β ∘ₗ boundary ℤ q = 0 →
      β ∘ₗ push ℤ (Cover.map U φ) q ∈ equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ))
        (∅ : Set (Cover U φ)) q →
      β ∈ equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set U.space) q) ∧
    (∀ q, k + 2 ≤ q → ∀ α : Chains ℤ (Cover U φ) q →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)), IsEquivariantCochain α →
      α ∘ₗ boundary ℤ q = 0 →
      ∃ δ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
        IsEquivariantCochain δ ∧ δ ∘ₗ boundary ℤ q = 0 ∧ α - δ ∘ₗ push ℤ (Cover.map U φ) q ∈
          equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) q) := by
  have hrel : ∀ p q, p + q = 2 * k + 1 →
      Surjective ((inducedMap ℤ (Cover.map U φ)).homologyMap p) := by
    intro p q h
    obtain ⟨D, hD⟩ := hM.relative p q h
    obtain ⟨D', hD'⟩ := hX.relative p q h
    refine (injective_and_surjective_of_section D D'
      (cohomologyPullback (Cover.map U φ) hf hfB q)
      ((inducedMap ℤ (Cover.map U φ)).homologyMap p) fun u => ?_).2.1
    obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨hc, e⟩ := hD (cocyclePullback (Cover.map U φ) hf hfB q ψ)
    obtain ⟨hc', e'⟩ := hD' ψ
    exact (congrArg _ e).trans
      ((homologyMap_cap_relative w (Cover.map U φ) hf hfB hz p q h ψ hc hc').trans e'.symm)
  have habs : ∀ p q, p + q = 2 * k + 1 →
      Injective (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q) ∧
      Surjective ((Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p) ∧
      ((∀ x, (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p x = 0 → x = 0) →
        Surjective (cohomologyPullback (Cover.map U φ) hf
          (mapsTo_empty _ (∅ : Set U.space)) q)) ∧
      (Surjective (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q) →
        ∀ x, (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p x = 0 → x = 0) := by
    intro p q h
    obtain ⟨D, hD⟩ := hM.absolute p q h
    obtain ⟨D', hD'⟩ := hX.absolute p q h
    have key : ∀ u, (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p
        (D (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q u)) =
          D' u := by
      intro u
      obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ u
      obtain ⟨hc, e⟩ := hD (cocyclePullback (Cover.map U φ) hf (mapsTo_empty _ _) q ψ)
      obtain ⟨hc', e'⟩ := hD' ψ
      exact (congrArg _ e).trans ((homologyMap_cap_absolute w (Cover.map U φ) hf hfB hz hB' p q h
        ψ hc hc').trans e'.symm)
    have h3 := injective_and_surjective_of_section D D' _ _ key
    refine ⟨h3.1, h3.2.1, h3.2.2, fun hs x hx => ?_⟩
    obtain ⟨v, hv⟩ := hs (D.symm x)
    have hx' : x = D (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ _) q v) := by
      rw [hv, D.apply_symm_apply]
    have h0 : v = 0 := D'.injective (by rw [← key, ← hx', hx, map_zero])
    rw [hx', h0, map_zero, map_zero]
  have hs : ∀ n, ChainSurjective (Cover.map U φ) n := by
    intro n
    refine chainSurjective_of_surjective _ n ?_
    by_cases hn : n ≤ 2 * k + 1
    · exact hrel n (2 * k + 1 - n) (by omega)
    · have := (hX.vanishing n (by omega)).1
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
  have hlowrel : ∀ p < k, ∀ x,
      (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p x = 0 → x = 0 :=
    fun p hp => injective_relative_of_injective (Cover.map U φ) hfB hbd p (hlow p hp)
  have hsurj : ∀ q, k + 2 ≤ q →
      Surjective (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q) := by
    intro q hq
    by_cases hn : q ≤ 2 * k + 1
    · exact (habs (2 * k + 1 - q) q (by omega)).2.2.1 (hlowrel _ (by omega))
    · have := (hM.vanishing q (by omega)).2.2.1
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
  have hinjco : ∀ q, ∀ β : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
      IsEquivariantCochain β → β ∘ₗ boundary ℤ q = 0 →
      β ∘ₗ push ℤ (Cover.map U φ) q ∈ equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ))
        (∅ : Set (Cover U φ)) q →
      β ∈ equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set U.space) q := by
    intro q β hβ hβc hcob
    have hβ0 : ∀ c ∈ supportedIn ℤ (∅ : Set U.space) q, β c = 0 := by
      intro c hc
      have h0 : supportedIn ℤ (∅ : Set U.space) q ≤ ⊥ :=
        supported_le fun σ hσ => (hσ (vertex 0)).elim
      rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
    set ψ : equivariantCocycles ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set U.space) q :=
      ⟨β, ⟨hβ, hβ0⟩, hβc⟩ with hψ
    have hcl : equivariantClass ℤ (Multiplicative (Fin r → ℤ)) ψ = 0 := by
      by_cases hn : q ≤ 2 * k + 1
      · refine (habs (2 * k + 1 - q) q (by omega)).1 ?_
        rw [map_zero, cohomologyPullback_class]
        exact (Submodule.Quotient.mk_eq_zero _).2 hcob
      · have := (hX.vanishing q (by omega)).2.2.1
        exact Subsingleton.elim _ _
    have := (Submodule.Quotient.mk_eq_zero _ (x := ψ)).1 hcl
    exact this
  have hsurjco : ∀ q, k + 2 ≤ q → ∀ α : Chains ℤ (Cover U φ) q →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)), IsEquivariantCochain α →
      α ∘ₗ boundary ℤ q = 0 →
      ∃ δ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
        IsEquivariantCochain δ ∧ δ ∘ₗ boundary ℤ q = 0 ∧ α - δ ∘ₗ push ℤ (Cover.map U φ) q ∈
          equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) q := by
    intro q hq α hα hαc
    have hα0 : ∀ c ∈ supportedIn ℤ (∅ : Set (Cover U φ)) q, α c = 0 := by
      intro c hc
      have h0 : supportedIn ℤ (∅ : Set (Cover U φ)) q ≤ ⊥ :=
        supported_le fun σ hσ => (hσ (vertex 0)).elim
      rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
    set ψ : equivariantCocycles ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) q :=
      ⟨α, ⟨hα, hα0⟩, hαc⟩ with hψ
    obtain ⟨v, hv⟩ := hsurj q hq (equivariantClass ℤ (Multiplicative (Fin r → ℤ)) ψ)
    obtain ⟨δ, rfl⟩ := Submodule.mkQ_surjective _ v
    refine ⟨δ.1, δ.2.1.1, δ.2.2, ?_⟩
    have h := (Submodule.Quotient.eq _).1 hv.symm
    exact h
  have hbelow : ∀ q < k, ∀ α : Chains ℤ (Cover U φ) q →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)), IsEquivariantCochain α →
      α ∘ₗ boundary ℤ q = 0 →
      ∃ δ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
        IsEquivariantCochain δ ∧ δ ∘ₗ boundary ℤ q = 0 ∧ α - δ ∘ₗ push ℤ (Cover.map U φ) q ∈
          equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) q := by
    intro q hq α hα hαc
    have hfreeU := U.eq_one_of_smul_eq
    have hfreeC : ∀ (g : Multiplicative (Fin r → ℤ)) (x : Cover U φ), g • x = x → g = 1 :=
      fun g x h => hfreeU g x.1.2 (congrArg (fun y : Cover U φ => y.1.2) h)
    have hP : ∀ i, Module.Projective (MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)))
        (coneModule (Multiplicative (Fin r → ℤ)) (Cover U φ) U.space i) := by
      intro i
      cases i with
      | zero => exact projective_equivariantChains hfreeU 0
      | succ i =>
        have := projective_equivariantChains (π := Multiplicative (Fin r → ℤ)) hfreeC i
        have := projective_equivariantChains (π := Multiplicative (Fin r → ℤ)) hfreeU (i + 1)
        exact inferInstanceAs (Module.Projective (MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)))
          (EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) i ×
            EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (i + 1)))
    set d := coneBoundary (π := Multiplicative (Fin r → ℤ)) (Cover.map U φ) hf with hd
    have hexact : ∀ i < k + 1, chainCycles d i ≤ LinearMap.range (d i) := fun i hi =>
      chainCycles_le_range_of_degree _ hf i hs fun n hn =>
        chainInjective_of_injective _ n (hlow n (by omega))
    set a := equivariantCochainMap α hα with ha
    have hcone : ∃ t : coneModule (Multiplicative (Fin r → ℤ)) (Cover U φ) U.space (q + 1)
        →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))]
          MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
        (∀ (x : EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) q)
          (y : EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (q + 1)),
            t (x, y) = a x) :=
      ⟨(a ∘ₗ LinearMap.fst _ (EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) q)
        (EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (q + 1)) :
          EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) q ×
            EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (q + 1) →ₗ[_] _),
        fun _ _ => rfl⟩
    obtain ⟨t, ht⟩ := hcone
    have htc : t ∘ₗ d (q + 1) = 0 := by
      refine LinearMap.ext fun ⟨x, y⟩ => ?_
      change t (-(chainBoundary q x), chainPush (Cover.map U φ) hf (q + 1) x +
        chainBoundary (q + 1) y) = 0
      rw [ht, map_neg]
      exact neg_eq_zero.2 (LinearMap.congr_fun hαc
        ((toEquivariant (Multiplicative (Fin r → ℤ)) (Cover U φ) (q + 1)).symm x))
    obtain ⟨g, hg⟩ := cocycle_coboundary_of_exact_below d (coneBoundary_boundary _ hf) hexact q
      (by omega) t htc
    cases q with
    | zero =>
      change EquivariantChains (Multiplicative (Fin r → ℤ)) U.space 0
        →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))] _ at g
      have h : ∀ x y, g (chainPush (Cover.map U φ) hf 0 x + chainBoundary 0 y) = a x :=
        fun x y => (LinearMap.congr_fun hg (x, y)).trans (ht x y)
      refine ⟨underlyingCochain g, underlyingCochain_equivariant g,
        LinearMap.ext fun y => ?_, ?_⟩
      · have h0 := h 0 (toEquivariant (Multiplicative (Fin r → ℤ)) U.space 1 y)
        rw [map_zero, zero_add, map_zero] at h0
        exact h0
      · change _ = 0
        refine LinearMap.ext fun x => ?_
        have h0 := h (toEquivariant (Multiplicative (Fin r → ℤ)) (Cover U φ) 0 x) 0
        rw [map_zero, add_zero] at h0
        exact sub_eq_zero.2 h0.symm
    | succ q =>
      change EquivariantChains (Multiplicative (Fin r → ℤ)) (Cover U φ) q ×
        EquivariantChains (Multiplicative (Fin r → ℤ)) U.space (q + 1)
          →ₗ[MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ))] _ at g
      set g₁ := g ∘ₗ LinearMap.inl _ _ _ with hg₁
      set g₂ := g ∘ₗ LinearMap.inr _ _ _ with hg₂
      have hsplit : ∀ x y, g (x, y) = g₁ x + g₂ y := fun x y => by
        change g (x, y) = g (x, 0) + g (0, y)
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      have h : ∀ x y, g₁ (-(chainBoundary q x)) +
          g₂ (chainPush (Cover.map U φ) hf (q + 1) x + chainBoundary (q + 1) y) = a x :=
        fun x y => (hsplit _ _).symm.trans ((LinearMap.congr_fun hg (x, y)).trans (ht x y))
      refine ⟨underlyingCochain g₂, underlyingCochain_equivariant g₂,
        LinearMap.ext fun y => ?_, -underlyingCochain g₁, ⟨?_, fun c hc => ?_⟩, ?_⟩
      · have h0 := h 0 (toEquivariant (Multiplicative (Fin r → ℤ)) U.space (q + 2) y)
        rw [map_zero, neg_zero, map_zero, zero_add, map_zero, zero_add, map_zero] at h0
        exact h0
      · intro g' c
        rw [LinearMap.neg_apply, LinearMap.neg_apply, underlyingCochain_equivariant g₁, mul_neg]
      · have h0 : supportedIn ℤ (∅ : Set (Cover U φ)) q ≤ ⊥ :=
          supported_le fun σ hσ => (hσ (vertex 0)).elim
        rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
      · refine LinearMap.ext fun x => ?_
        have h0 := h (toEquivariant (Multiplicative (Fin r → ℤ)) (Cover U φ) (q + 1) x) 0
        rw [map_zero, add_zero, map_neg] at h0
        change -(g₁ (chainBoundary q (toEquivariant _ (Cover U φ) (q + 1) x))) =
          α x - g₂ (chainPush (Cover.map U φ) hf (q + 1) (toEquivariant _ (Cover U φ) (q + 1) x))
        exact eq_sub_of_add_eq h0
  have hsurjlow : ∀ q < k,
      Surjective (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q) := by
    intro q hq u
    obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ u
    obtain ⟨δ, hδ, hδc, hcob⟩ := hbelow q hq α.1 α.2.1.1 α.2.2
    have hδ0 : ∀ c ∈ supportedIn ℤ (∅ : Set U.space) q, δ c = 0 := by
      intro c hc
      have h0 : supportedIn ℤ (∅ : Set U.space) q ≤ ⊥ :=
        supported_le fun σ hσ => (hσ (vertex 0)).elim
      rw [(Submodule.mem_bot ℤ).1 (h0 hc), map_zero]
    refine ⟨equivariantClass ℤ (Multiplicative (Fin r → ℤ)) ⟨δ, ⟨hδ, hδ0⟩, hδc⟩, ?_⟩
    refine (cohomologyPullback_class _ hf _ q _).trans ((Submodule.Quotient.eq _).2 ?_)
    change δ ∘ₗ push ℤ (Cover.map U φ) q - α.1 ∈
      equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) q
    rw [← neg_sub]
    exact neg_mem hcob
  have hi : ∀ n, n ≠ k → n ≠ k + 1 → ChainInjective (Cover.map U φ) n := by
    intro n hn hn'
    refine chainInjective_of_injective _ n ?_
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hlow n hlt
    by_cases hbig : n ≤ 2 * k + 1
    · refine injective_of_injective_relative (Cover.map U φ) hfB hbd n
        ((habs n (2 * k + 1 - n) (by omega)).2.2.2 (hsurjlow _ (by omega))) ?_
      by_cases h1 : n + 1 ≤ 2 * k + 1
      · exact (habs (n + 1) (2 * k + 1 - (n + 1)) (by omega)).2.1
      · have := (hX.vanishing (n + 1) (by omega)).2.1
        exact fun y => ⟨0, Subsingleton.elim _ _⟩
    · have := (hM.vanishing n (by omega)).1
      exact fun x _ => Subsingleton.elim _ _
  exact ⟨hs, hi, hinjco, hsurjco⟩

end Kernel

end Novikov.WallSurgery.Odd
