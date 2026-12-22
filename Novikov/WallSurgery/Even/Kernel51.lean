module

public import Novikov.WallSurgery.Even.StablyFree

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality

universe u

structure IsCapDuality {π : Type} [Group π] (w : π →* ℤˣ) {E : Type u} [TopologicalSpace E]
    [MulAction π E] [ContinuousConstSMul π E] (B : Set E) (n : ℕ) (z : Chains ℤ E n) :
    Prop where
  vanishing : ∀ p, n < p → Subsingleton (Homology ℤ E p) ∧
    Subsingleton (Relative.Homology ℤ B p) ∧
    Subsingleton (EquivariantCohomology ℤ π (∅ : Set E) p) ∧
    Subsingleton (EquivariantCohomology ℤ π B p)
  absolute : ∀ (p q : ℕ) (h : p + q = n),
    ∃ D : EquivariantCohomology ℤ π (∅ : Set E) q ≃ₗ[ℤ] Relative.Homology ℤ B p,
      ∀ ψ : equivariantCocycles ℤ π (∅ : Set E) q,
        ∃ hc : (supportedComplex ℤ B).projection.f p (twistedCap w p q n h ψ.1 z) ∈
            (Relative.complex ℤ B).cycles p,
          D (equivariantClass ℤ π ψ) = (Relative.complex ℤ B).cycleClass _ hc
  relative : ∀ (p q : ℕ) (h : p + q = n),
    ∃ D : EquivariantCohomology ℤ π B q ≃ₗ[ℤ] Homology ℤ E p,
      ∀ ψ : equivariantCocycles ℤ π B q,
        ∃ hc : twistedCap w p q n h ψ.1 z ∈ (singularComplex ℤ E).cycles p,
          D (equivariantClass ℤ π ψ) = (singularComplex ℤ E).cycleClass _ hc

theorem IsDualityPair.isCapDuality {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type u}
    [TopologicalSpace Y] {U : UniversalCover π Y} {A : Set Y} {n : ℕ} {z : Chains ℤ U.space n}
    (h : IsDualityPair w U A n z) : IsCapDuality w (U.proj ⁻¹' A) n z :=
  ⟨h.vanishing, h.absolute, h.relative⟩

theorem cocycle_coboundary_of_exact_below {R : Type} [CommRing R] {C : ℕ → Type u}
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] (d : ∀ i, C (i + 1) →ₗ[R] C i)
    [∀ i, Module.Projective R (C i)] (hd : ∀ i, d i ∘ₗ d (i + 1) = 0) {r : ℕ}
    (hr : ∀ i < r, chainCycles d i ≤ LinearMap.range (d i)) (i : ℕ) (hi : i + 1 < r)
    (f : C (i + 1) →ₗ[R] R) (hf : f ∘ₗ d (i + 1) = 0) :
    ∃ g : C i →ₗ[R] R, g ∘ₗ d i = f := by
  have hZ := projective_chainCycles d hd (r := r - 1) (fun j hj => hr j (by omega))
  have := hZ i (by omega)
  set p : C (i + 1) →ₗ[R] chainCycles d i := (d i).codRestrict (chainCycles d i)
    fun x => range_le_chainCycles d hd i (LinearMap.mem_range_self _ x) with hp
  have hps : Surjective p := fun z => by
    obtain ⟨x, hx⟩ := hr i (by omega) z.2
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property p LinearMap.id hps
  have hpσ (z : chainCycles d i) : p (σ z) = z := LinearMap.congr_fun hσ z
  have hsplit : ∃ ρ : C i →ₗ[R] chainCycles d i, ∀ z : chainCycles d i, ρ z = z := by
    cases i with
    | zero => exact ⟨LinearMap.id.codRestrict _ fun _ => Submodule.mem_top, fun z => rfl⟩
    | succ j =>
      have := hZ j (by omega)
      set q : C (j + 1) →ₗ[R] chainCycles d j := (d j).codRestrict (chainCycles d j)
        fun x => range_le_chainCycles d hd j (LinearMap.mem_range_self _ x) with hq
      have hqs : Surjective q := fun z => by
        obtain ⟨x, hx⟩ := hr j (by omega) z.2
        exact ⟨x, Subtype.ext hx⟩
      obtain ⟨τ, hτ⟩ := Module.projective_lifting_property q LinearMap.id hqs
      have hqτ (z : chainCycles d j) : q (τ z) = z := LinearMap.congr_fun hτ z
      refine ⟨(LinearMap.id - τ ∘ₗ q).codRestrict _ fun x => ?_, fun z => Subtype.ext ?_⟩
      · change (z : C (j + 1)) - τ (q z) = z
        rw [show q z = 0 from Subtype.ext z.2, map_zero]
        exact sub_zero _
      · change d j (x - τ (q x)) = 0
        have h : q (x - τ (q x)) = 0 := by rw [map_sub, hqτ, sub_self]
        exact congrArg Subtype.val h
  obtain ⟨ρ, hρ⟩ := hsplit
  refine ⟨f ∘ₗ σ ∘ₗ ρ, LinearMap.ext fun x => ?_⟩
  change f (σ (ρ (d i x))) = f x
  have h1 : ρ (d i x) = p x := hρ (p x)
  rw [h1]
  have h2 : σ (p x) - x ∈ chainCycles d (i + 1) := by
    change d i (σ (p x) - x) = 0
    have h : p (σ (p x) - x) = 0 := by rw [map_sub, hpσ, sub_self]
    exact congrArg Subtype.val h
  obtain ⟨y, hy⟩ := hr (i + 1) hi h2
  have h3 := LinearMap.congr_fun hf y
  rw [LinearMap.comp_apply, hy, map_sub, LinearMap.zero_apply, sub_eq_zero] at h3
  exact h3

section Pair

variable {π : Type} [CommGroup π] (w : π →* ℤˣ) {E E' : Type u} [TopologicalSpace E]
  [TopologicalSpace E'] (f : C(E, E')) {B : Set E} {B' : Set E'} (hfB : MapsTo f B B')

def boundaryMap : ChainMap (supportedComplex ℤ B).complex (supportedComplex ℤ B').complex :=
  Subcomplex.restrictMap (A := supportedComplex ℤ B) (F := supportedComplex ℤ B')
    (f := inducedMap ℤ f) (push_supportedIn ℤ f hfB)

theorem relative_inclusion_natural (n : ℕ) (x : (supportedComplex ℤ B).complex.Homology n) :
    (inducedMap ℤ f).homologyMap n ((supportedComplex ℤ B).inclusion.homologyMap n x) =
      (supportedComplex ℤ B').inclusion.homologyMap n ((boundaryMap f hfB).homologyMap n x) := by
  obtain ⟨c, hc, rfl⟩ := (supportedComplex ℤ B).complex.exists_representative n x
  rfl

theorem relative_projection_natural (n : ℕ) (x : Homology ℤ E n) :
    (Relative.inducedMap ℤ B B' f hfB).homologyMap n
        ((supportedComplex ℤ B).projection.homologyMap n x) =
      (supportedComplex ℤ B').projection.homologyMap n ((inducedMap ℤ f).homologyMap n x) := by
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ E).exists_representative n x
  rfl

theorem injective_relative_of_injective (hbd : (boundaryMap f hfB).QuasiIso) (n : ℕ)
    (hinj : ∀ y, (inducedMap ℤ f).homologyMap n y = 0 → y = 0)
    (x : Relative.Homology ℤ B n) (hx : (Relative.inducedMap ℤ B B' f hfB).homologyMap n x = 0) :
    x = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, (supportedComplex ℤ B).projection.homologyMap n y = x := by
    cases n with
    | zero => exact (supportedComplex ℤ B).shortExact.surjective_zero x
    | succ n =>
      refine ((supportedComplex ℤ B).shortExact.exact_right n x).1 ((hbd n).1 ?_)
      have h := LinearMap.congr_fun ((supportedComplex ℤ B).shortExact.connecting_natural
        (supportedComplex ℤ B').shortExact
        (Subcomplex.inclusion_restrictMap (A := supportedComplex ℤ B) (F := supportedComplex ℤ B')
          (f := inducedMap ℤ f) (push_supportedIn ℤ f hfB))
        (Subcomplex.projection_quotientMap (A := supportedComplex ℤ B) (F := supportedComplex ℤ B')
          (f := inducedMap ℤ f) (push_supportedIn ℤ f hfB)) n) x
      rw [map_zero]
      refine h.symm.trans ?_
      change (supportedComplex ℤ B').shortExact.connecting n
        ((Relative.inducedMap ℤ B B' f hfB).homologyMap (n + 1) x) = 0
      rw [hx, map_zero]
  rw [relative_projection_natural] at hx
  obtain ⟨v, hv⟩ := ((supportedComplex ℤ B').shortExact.exact_middle n _).1 hx
  obtain ⟨u, rfl⟩ := (hbd n).2 v
  have hy : y - (supportedComplex ℤ B).inclusion.homologyMap n u = 0 := by
    refine hinj _ ?_
    rw [map_sub, relative_inclusion_natural f hfB, hv, sub_self]
  rw [sub_eq_zero.1 hy]
  exact ((supportedComplex ℤ B).shortExact.exact_middle n _).2 ⟨u, rfl⟩ |> fun h => h

theorem injective_of_injective_relative (hbd : (boundaryMap f hfB).QuasiIso) (n : ℕ)
    (hinj : ∀ y, (Relative.inducedMap ℤ B B' f hfB).homologyMap n y = 0 → y = 0)
    (hsurj : Surjective ((Relative.inducedMap ℤ B B' f hfB).homologyMap (n + 1)))
    (x : Homology ℤ E n) (hx : (inducedMap ℤ f).homologyMap n x = 0) : x = 0 := by
  have hj : (supportedComplex ℤ B).projection.homologyMap n x = 0 := by
    refine hinj _ ?_
    rw [relative_projection_natural f hfB, hx, map_zero]
  obtain ⟨y, rfl⟩ := ((supportedComplex ℤ B).shortExact.exact_middle n _).1 hj
  have hay : (supportedComplex ℤ B').inclusion.homologyMap n
      ((boundaryMap f hfB).homologyMap n y) = 0 := by
    rw [← relative_inclusion_natural f hfB, hx]
  obtain ⟨v, hv⟩ := ((supportedComplex ℤ B').shortExact.exact_left n _).1 hay
  obtain ⟨u, rfl⟩ := hsurj v
  have hy : y = (supportedComplex ℤ B).shortExact.connecting n u := by
    refine (hbd n).1 (hv.symm.trans ?_)
    exact LinearMap.congr_fun ((supportedComplex ℤ B).shortExact.connecting_natural
      (supportedComplex ℤ B').shortExact
      (Subcomplex.inclusion_restrictMap (A := supportedComplex ℤ B) (F := supportedComplex ℤ B')
        (f := inducedMap ℤ f) (push_supportedIn ℤ f hfB))
      (Subcomplex.projection_quotientMap (A := supportedComplex ℤ B) (F := supportedComplex ℤ B')
        (f := inducedMap ℤ f) (push_supportedIn ℤ f hfB)) n) u
  rw [hy]
  exact ((supportedComplex ℤ B).shortExact.exact_left n _).2 ⟨u, rfl⟩

end Pair

theorem chainSurjective_of_surjective {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E']
    (f : C(E, E')) (n : ℕ) (h : Surjective ((inducedMap ℤ f).homologyMap n)) :
    ChainSurjective f n := by
  intro y0 hy
  let y : Chains ℤ E' n := y0
  obtain ⟨u, hu⟩ := h ((singularComplex ℤ E').cycleClass y hy)
  obtain ⟨x, hx, rfl⟩ := (singularComplex ℤ E).exists_representative n u
  have h' := ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_iff _ _ _).1
    ((ChainMap.homologyMap_cycleClass (inducedMap ℤ f) hx).symm.trans hu))
  obtain ⟨b0, hb0⟩ := h'
  let b : Chains ℤ E' (n + 1) := b0
  have hb : boundary ℤ n b = push ℤ f n x - y := hb0
  refine ⟨x, hx, -b, ?_⟩
  change y = push ℤ f n x + boundary ℤ n (-b)
  rw [map_neg, hb]
  abel

theorem chainInjective_of_injective {E E' : Type u} [TopologicalSpace E] [TopologicalSpace E']
    (f : C(E, E')) (n : ℕ) (h : ∀ x, (inducedMap ℤ f).homologyMap n x = 0 → x = 0) :
    ChainInjective f n := by
  intro x hx b hb
  have h0 : (inducedMap ℤ f).homologyMap n ((singularComplex ℤ E).cycleClass x hx) = 0 :=
    (ChainMap.homologyMap_cycleClass (inducedMap ℤ f) hx).trans
      ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).2 ⟨b, hb.symm⟩)
  obtain ⟨a, ha⟩ := (OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).1 (h _ h0)
  exact ⟨a, ha.symm⟩

section Kernel

variable {r : ℕ} (w : Multiplicative (Fin r → ℤ) →* ℤˣ) {Y M : Type u} [TopologicalSpace Y]
  [TopologicalSpace M] (U : UniversalCover (Multiplicative (Fin r → ℤ)) Y) (φ : C(M, Y))

theorem kernel_vanishing_of_duality (k : ℕ) {B : Set (Cover U φ)}
    {B' : Set U.space} (hfB : MapsTo (Cover.map U φ) B B')
    (hB' : ∀ g : Multiplicative (Fin r → ℤ),
      MapsTo (translate (Multiplicative (Fin r → ℤ)) g) B' B')
    {zM : Chains ℤ (Cover U φ) (k + k)} {z : Chains ℤ U.space (k + k)}
    (hM : IsCapDuality w B (k + k) zM) (hX : IsCapDuality w B' (k + k) z)
    (hz : push ℤ (Cover.map U φ) (k + k) zM - z ∈
      LinearMap.range (boundary ℤ (k + k)) ⊔ supportedIn ℤ B' (k + k) ⊔
        twistRelations w (k + k))
    (hbd : (boundaryMap (Cover.map U φ) hfB).QuasiIso)
    (hlow : ∀ n < k, ∀ x, (inducedMap ℤ (Cover.map U φ)).homologyMap n x = 0 → x = 0)
    (hf : ∀ (g : Multiplicative (Fin r → ℤ)) (x : Cover U φ),
      Cover.map U φ (g • x) = g • Cover.map U φ x) :
    (∀ n, ChainSurjective (Cover.map U φ) n) ∧ (∀ n ≠ k, ChainInjective (Cover.map U φ) n) ∧
    (∀ q, ∀ β : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
      IsEquivariantCochain β → β ∘ₗ boundary ℤ q = 0 →
      β ∘ₗ push ℤ (Cover.map U φ) q ∈ equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ))
        (∅ : Set (Cover U φ)) q →
      β ∈ equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set U.space) q) ∧
    (∀ q, k + 1 ≤ q → ∀ α : Chains ℤ (Cover U φ) q →ₗ[ℤ]
      MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)), IsEquivariantCochain α →
      α ∘ₗ boundary ℤ q = 0 →
      ∃ δ : Chains ℤ U.space q →ₗ[ℤ] MonoidAlgebra ℤ (Multiplicative (Fin r → ℤ)),
        IsEquivariantCochain δ ∧ δ ∘ₗ boundary ℤ q = 0 ∧ α - δ ∘ₗ push ℤ (Cover.map U φ) q ∈
          equivariantCoboundaries ℤ (Multiplicative (Fin r → ℤ)) (∅ : Set (Cover U φ)) q) := by
  have hrel : ∀ p q, p + q = k + k →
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
  have habs : ∀ p q, p + q = k + k →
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
    by_cases hn : n ≤ k + k
    · exact hrel n (k + k - n) (by omega)
    · have := (hX.vanishing n (by omega)).1
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
  have hlowrel : ∀ p < k, ∀ x,
      (Relative.inducedMap ℤ B B' (Cover.map U φ) hfB).homologyMap p x = 0 → x = 0 :=
    fun p hp => injective_relative_of_injective (Cover.map U φ) hfB hbd p (hlow p hp)
  have hsurj : ∀ q, k + 1 ≤ q →
      Surjective (cohomologyPullback (Cover.map U φ) hf (mapsTo_empty _ (∅ : Set U.space)) q) := by
    intro q hq
    by_cases hn : q ≤ k + k
    · exact (habs (k + k - q) q (by omega)).2.2.1 (hlowrel _ (by omega))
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
      by_cases hn : q ≤ k + k
      · refine (habs (k + k - q) q (by omega)).1 ?_
        rw [map_zero, cohomologyPullback_class]
        exact (Submodule.Quotient.mk_eq_zero _).2 hcob
      · have := (hX.vanishing q (by omega)).2.2.1
        exact Subsingleton.elim _ _
    have := (Submodule.Quotient.mk_eq_zero _ (x := ψ)).1 hcl
    exact this
  have hsurjco : ∀ q, k + 1 ≤ q → ∀ α : Chains ℤ (Cover U φ) q →ₗ[ℤ]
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
  have hi : ∀ n ≠ k, ChainInjective (Cover.map U φ) n := by
    intro n hn
    refine chainInjective_of_injective _ n ?_
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact hlow n hlt
    by_cases hbig : n ≤ k + k
    · refine injective_of_injective_relative (Cover.map U φ) hfB hbd n
        ((habs n (k + k - n) (by omega)).2.2.2 (hsurjlow _ (by omega))) ?_
      by_cases h1 : n + 1 ≤ k + k
      · exact (habs (n + 1) (k + k - (n + 1)) (by omega)).2.1
      · have := (hX.vanishing (n + 1) (by omega)).2.1
        exact fun y => ⟨0, Subsingleton.elim _ _⟩
    · have := (hM.vanishing n (by omega)).1
      exact fun x _ => Subsingleton.elim _ _
  exact ⟨hs, hi, hinjco, hsurjco⟩

theorem exists_stablyFree_surgeryKernel_of_duality (k : ℕ) {B : Set (Cover U φ)}
    {B' : Set U.space} (hfB : MapsTo (Cover.map U φ) B B')
    (hB' : ∀ g : Multiplicative (Fin r → ℤ),
      MapsTo (translate (Multiplicative (Fin r → ℤ)) g) B' B')
    {zM : Chains ℤ (Cover U φ) (k + k)} {z : Chains ℤ U.space (k + k)}
    (hM : IsCapDuality w B (k + k) zM) (hX : IsCapDuality w B' (k + k) z)
    (hz : push ℤ (Cover.map U φ) (k + k) zM - z ∈
      LinearMap.range (boundary ℤ (k + k)) ⊔ supportedIn ℤ B' (k + k) ⊔
        twistRelations w (k + k))
    (hbd : (boundaryMap (Cover.map U φ) hfB).QuasiIso)
    (hlow : ∀ n < k, ∀ x, (inducedMap ℤ (Cover.map U φ)).homologyMap n x = 0 → x = 0)
    [Module.Finite (OrientedGroupRing w)ᵐᵒᵖ (surgeryKernel w U φ k)] :
    ∃ p q : ℕ, Nonempty ((surgeryKernel w U φ k × (Fin p → OrientedGroupRing w))
      ≃ₗ[(OrientedGroupRing w)ᵐᵒᵖ] (Fin q → OrientedGroupRing w)) := by
  obtain ⟨hs, hi, hinjco, hsurjco⟩ :=
    kernel_vanishing_of_duality w U φ k hfB hB' hM hX hz hbd hlow fun _ _ => rfl
  exact exists_stablyFree_kernel_of_vanishing w U φ k hs hi hinjco hsurjco

end Kernel

end Novikov.WallSurgery.Even
