module

public import Novikov.LefschetzDuality.Split

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision

namespace Novikov.LefschetzDuality

universe u v w

section IntCast

variable (R : Type v) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

lemma intCast_generator (σ : SingularSimplex X n) :
    intCast R n (generator σ : Chains ℤ X n) = generator σ := by
  change Finsupp.mapRange (Int.castAddHom R) (map_zero _) (Finsupp.single σ (1 : ℤ)) =
    Finsupp.single σ 1
  rw [Finsupp.mapRange_single]
  change Finsupp.single σ (((1 : ℤ)) : R) = _
  rw [Int.cast_one]

lemma intCast_smul_generator (a : ℤ) (σ : SingularSimplex X n) :
    intCast R n (a • generator σ : Chains ℤ X n) = (a : R) • generator σ := by
  rw [map_zsmul, intCast_generator, Int.cast_smul_eq_zsmul]

lemma intCast_push (f : C(X, Y)) (c : Chains ℤ X n) :
    intCast R n (push ℤ f n c) = push R f n (intCast R n c) := by
  induction c using Chains.induction with
  | z => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | unit σ a =>
    rw [map_smul, push_generator, intCast_smul_generator, intCast_smul_generator, map_smul,
      push_generator]

lemma intCast_boundary (c : Chains ℤ X (n + 1)) :
    intCast R n (boundary ℤ n c) = boundary R n (intCast R (n + 1) c) := by
  induction c using Chains.induction with
  | z => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | unit σ a =>
    rw [map_smul, intCast_smul_generator, map_smul (boundary R n), boundary_generator,
      boundary_generator, map_zsmul, map_sum, Int.cast_smul_eq_zsmul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, intCast_generator]
    rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma intCast_supported {S : Set X} {c : Chains ℤ X n} (hc : c ∈ supportedIn ℤ S n) :
    intCast R n c ∈ supportedIn R S n := by
  change c ∈ Finsupp.supported ℤ ℤ (simplicesIn S n) at hc
  change Finsupp.mapRange (Int.castAddHom R) (map_zero _) c ∈
    Finsupp.supported R R (simplicesIn S n)
  rw [Finsupp.mem_supported] at hc ⊢
  exact (Finset.coe_subset.mpr Finsupp.support_mapRange).trans hc

end IntCast

section Subdivision

variable (R : Type v) [CommRing R] {X : Type*} [TopologicalSpace X] {n : ℕ}

lemma iterate_supported (k : ℕ) {S : Set X} {c : Chains R X n} (hc : c ∈ supportedIn R S n) :
    iterate R k n c ∈ supportedIn R S n := by
  induction k with
  | zero => rwa [BarycentricSubdivision.iterate_zero]
  | succ k ih =>
    rw [BarycentricSubdivision.iterate_succ]
    exact subdivide_supported R S n ih

lemma iterate_boundary (k : ℕ) (c : Chains R X (n + 1)) :
    iterate R k n (boundary R n c) = boundary R n (iterate R k (n + 1) c) := by
  induction k with
  | zero => rw [BarycentricSubdivision.iterate_zero, BarycentricSubdivision.iterate_zero]
  | succ k ih =>
    rw [BarycentricSubdivision.iterate_succ, BarycentricSubdivision.iterate_succ, ih]
    exact (chainMap (X := X) R).comm n _

lemma iterate_add (k l : ℕ) (c : Chains R X n) :
    iterate R (k + l) n c = iterate R k n (iterate R l n c) := by
  unfold iterate
  rw [pow_add]
  rfl

lemma iterate_homotopic (k : ℕ) {S : Set X} {c : Chains R X n}
    (hc : (supportedComplex R S).projection.f n c ∈ (Relative.complex R S).cycles n) :
    c - iterate R k n c ∈ LinearMap.range (boundary R n) ⊔ supportedIn R S n := by
  induction k with
  | zero => rw [BarycentricSubdivision.iterate_zero, sub_self]; exact Submodule.zero_mem _
  | succ k ih =>
    have hs : iterate R k n c - subdivide R n (iterate R k n c) ∈
        LinearMap.range (boundary R n) ⊔ supportedIn R S n := by
      cases n with
      | zero =>
        rw [homotopy_zero]
        exact Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
      | succ m =>
        rw [homotopy_succ]
        refine add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
          (Submodule.mem_sup_right (homotopyOp_supported R S m ?_))
        rw [← iterate_boundary]
        exact iterate_supported R k ((Subcomplex.projection_mem_cycles _).mp hc)
    have := add_mem ih hs
    rwa [sub_add_sub_cancel, ← BarycentricSubdivision.iterate_succ] at this

lemma eventually_iterate_two {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q) {c : Chains R X n}
    (hc : c ∈ supportedIn R (P ∪ Q) n) :
    ∃ k, iterate R k n c ∈ supportedIn R P n ⊔ supportedIn R Q n :=
  (Excision.eventually_mem_smallChains R hP hQ c hc).exists

lemma iterate_two_mono (k : ℕ) {P Q : Set X} {c : Chains R X n}
    (hc : c ∈ supportedIn R P n ⊔ supportedIn R Q n) :
    iterate R k n c ∈ supportedIn R P n ⊔ supportedIn R Q n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (iterate_supported R k ha))
    (Submodule.mem_sup_right (iterate_supported R k hb))

lemma eventually_iterate_four {P₁ P₂ Q₁ Q₂ : Set X} (hP₁ : IsOpen P₁) (hP₂ : IsOpen P₂)
    (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂) {c : Chains R X n}
    (hc : c ∈ supportedIn R ((P₁ ∪ P₂) ∪ (Q₁ ∪ Q₂)) n) :
    ∃ k, ∃ a ∈ supportedIn R P₁ n, ∃ b ∈ supportedIn R P₂ n, ∃ d ∈ supportedIn R Q₁ n,
      ∃ e ∈ supportedIn R Q₂ n, iterate R k n c = a + b + d + e := by
  obtain ⟨k, hk⟩ := eventually_iterate_two R (hP₁.union hP₂) (hQ₁.union hQ₂) hc
  obtain ⟨p, hp, q, hq, he⟩ := Submodule.mem_sup.mp hk
  obtain ⟨l, hl⟩ := eventually_iterate_two R hP₁ hP₂ hp
  obtain ⟨m, hm⟩ := eventually_iterate_two R hQ₁ hQ₂ hq
  have h1 : iterate R (m + l) n p ∈ supportedIn R P₁ n ⊔ supportedIn R P₂ n := by
    rw [iterate_add]
    exact iterate_two_mono R m hl
  have h2 : iterate R (l + m) n q ∈ supportedIn R Q₁ n ⊔ supportedIn R Q₂ n := by
    rw [iterate_add]
    exact iterate_two_mono R l hm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨d, hd, e, he', hde⟩ := Submodule.mem_sup.mp h2
  refine ⟨(m + l) + k, a, ha, b, hb, d, hd, e, he', ?_⟩
  rw [iterate_add, ← he, map_add]
  conv_lhs => arg 2; rw [add_comm m l]
  rw [← hab, ← hde]
  abel

lemma homologous_in {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q) {x : Chains R X n}
    (hx : x ∈ supportedIn R P n ⊔ supportedIn R Q n) {y : Chains R X (n + 1)}
    (hy : y ∈ supportedIn R (P ∪ Q) (n + 1)) (h : x = boundary R n y) :
    ∃ y' ∈ supportedIn R P (n + 1) ⊔ supportedIn R Q (n + 1), x = boundary R n y' := by
  obtain ⟨z, -, hz⟩ := Excision.exists_small_representative (R := R) (U := P) (V := Q) hP hQ y hy
    ((Subcomplex.projection_mem_cycles _).mpr (show boundary R n y ∈ _ by rwa [← h]))
  refine ⟨y - boundary R (n + 1) z, hz, ?_⟩
  rw [map_sub, show boundary R n (boundary R (n + 1) z) = 0 from (singularComplex R X).d_sq n z,
    sub_zero, h]

end Subdivision

structure OrientationFamily (M : Type u) [TopologicalSpace M] (N : ℕ) where
  chain (K : Set M) : IsCompact K → Chains ℤ M N
  relative (K : Set M) (hK : IsCompact K) :
    (supportedComplex ℤ Kᶜ).projection.f N (chain K hK) ∈ (Relative.complex ℤ Kᶜ).cycles N
  sub_mem (K L : Set M) (hK : IsCompact K) (hL : IsCompact L) : K ⊆ L →
    chain L hL - chain K hK ∈ LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ Kᶜ N
  isLocalGenerator (K : Set M) (hK : IsCompact K) (x : M) : x ∈ K →
    IsLocalGenerator N x (chain K hK)

section Duality

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E M : Type u} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}
  (hf : IsQuotientCoveringMap f π) {N : ℕ} (μ : OrientationFamily M N)

include hf in
omit [ContinuousConstSMul π E] in
lemma map_smul_eq (g : π) (x : E) : f (g • x) = f x :=
  hf.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩

include hf in
omit [ContinuousConstSMul π E] in
lemma preimage_invariant (S : Set M) (g : π) (x : E) (hx : x ∈ f ⁻¹' S) : g • x ∈ f ⁻¹' S := by
  change f (g • x) ∈ S
  rw [map_smul_eq hf]
  exact hx

include hf in
omit [ContinuousConstSMul π E] in
lemma free_of_covering (g : π) (x : E) (h : g • x = x) : g = 1 := by
  obtain ⟨U, hU, hd⟩ := hf.disjoint x
  exact hd g ⟨x, ⟨x, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩


variable (f) in
def Off {q : ℕ} (K : Set M) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) : Prop :=
  ∀ c ∈ supportedIn R (f ⁻¹' Kᶜ) q, ψ c = 0

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma Off.mono {q : ℕ} {K L : Set M} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : Off f K ψ) (hKL : K ⊆ L) : Off f L ψ := fun c hc =>
  h c (supportedComplex_mono (preimage_mono (compl_subset_compl.mpr hKL)) q hc)

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma Off.add {q : ℕ} {K : Set M} {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : Off f K ψ) (h' : Off f K χ) : Off f K (ψ + χ) := fun c hc => by
  rw [LinearMap.add_apply, h c hc, h' c hc, add_zero]

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma Off.sub {q : ℕ} {K : Set M} {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : Off f K ψ) (h' : Off f K χ) : Off f K (ψ - χ) := fun c hc => by
  rw [LinearMap.sub_apply, h c hc, h' c hc, sub_zero]

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma Off.smul {q : ℕ} {K : Set M} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : Off f K ψ) (r : R) : Off f K (r • ψ) := fun c hc => by
  rw [LinearMap.smul_apply, h c hc, smul_zero]

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma Off.comp_boundary {q : ℕ} {K : Set M} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : Off f K ψ) : Off f K (ψ.comp (boundary R q)) := fun _ hc =>
  h _ ((supportedComplex R (f ⁻¹' Kᶜ)).d_mem hc)

lemma eq_add {q : ℕ} {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : IsEquivariantCochain ψ) (h' : IsEquivariantCochain χ) :
    IsEquivariantCochain (ψ + χ) := fun g c => by
  rw [LinearMap.add_apply, LinearMap.add_apply, h g c, h' g c, mul_add]

lemma eq_sub {q : ℕ} {ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : IsEquivariantCochain ψ) (h' : IsEquivariantCochain χ) :
    IsEquivariantCochain (ψ - χ) := fun g c => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, h g c, h' g c, mul_sub]

lemma eq_smul {q : ℕ} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : IsEquivariantCochain ψ) (r : R) : IsEquivariantCochain (r • ψ) := fun g c => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, h g c, mul_smul_comm]

lemma eq_zero' (q : ℕ) :
    IsEquivariantCochain (0 : Chains R E q →ₗ[R] MonoidAlgebra R π) := fun _ _ => by
  rw [LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]

lemma eq_comp_boundary {q : ℕ} {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (h : IsEquivariantCochain ψ) : IsEquivariantCochain (ψ.comp (boundary R q)) := fun g c => by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← push_boundary, h g]

omit [MulAction π E] [ContinuousConstSMul π E] in
lemma comp_boundary_boundary {q : ℕ} (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) :
    (ψ.comp (boundary R q)).comp (boundary R (q + 1)) = 0 := by
  apply LinearMap.ext
  intro c
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    show boundary R q (boundary R (q + 1) c) = 0 from (singularComplex R E).d_sq q c, map_zero,
    LinearMap.zero_apply]

variable (f) in
def CochainOn (V : Set M) {q : ℕ} (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) : Prop :=
  IsEquivariantCochain ψ ∧ ∃ K, IsCompact K ∧ K ⊆ V ∧ Off f K ψ

def IsCocycle {q : ℕ} (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π) : Prop :=
  ψ.comp (boundary R q) = 0

variable (f) in
def Cobound (V : Set M) :
    (q : ℕ) → (Chains R E q →ₗ[R] MonoidAlgebra R π) → Prop
  | 0, ψ => ψ = 0
  | k + 1, ψ => ∃ χ : Chains R E k →ₗ[R] MonoidAlgebra R π,
      CochainOn f V χ ∧ ψ = χ.comp (boundary R k)

structure IsRep (V K : Set M) (hK : IsCompact K) (z : Chains ℤ M N) : Prop where
  supported : z ∈ supportedIn ℤ V N
  relative : (supportedComplex ℤ Kᶜ).projection.f N z ∈ (Relative.complex ℤ Kᶜ).cycles N
  homologous : z - μ.chain K hK ∈ LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ Kᶜ N

variable (R) in
def cap (p q : ℕ) (h : p + q = N) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (z : Chains ℤ M N) : Chains R E p :=
  baseCap hf p q N h ψ (intCast R N z)

variable (R f) in
def Bounds (V : Set M) (p : ℕ) (c : Chains R E p) : Prop :=
  ∃ w ∈ supportedIn R (f ⁻¹' V) (p + 1), c = boundary R p w

variable {V : Set M} {p q : ℕ}

lemma Bounds.add {c d : Chains R E p} (hc : Bounds R f V p c) (hd : Bounds R f V p d) :
    Bounds R f V p (c + d) := by
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨b, hb, rfl⟩ := hd
  exact ⟨a + b, add_mem ha hb, (map_add _ _ _).symm⟩

lemma Bounds.smul {c : Chains R E p} (hc : Bounds R f V p c) (r : R) : Bounds R f V p (r • c) := by
  obtain ⟨a, ha, rfl⟩ := hc
  exact ⟨r • a, Submodule.smul_mem _ _ ha, (map_smul _ _ _).symm⟩

lemma Bounds.neg {c : Chains R E p} (hc : Bounds R f V p c) : Bounds R f V p (-c) := by
  simpa using hc.smul (-1 : R)

lemma Bounds.sub {c d : Chains R E p} (hc : Bounds R f V p c) (hd : Bounds R f V p d) :
    Bounds R f V p (c - d) := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

lemma Bounds.zero : Bounds R f V p (0 : Chains R E p) :=
  ⟨0, Submodule.zero_mem _, (map_zero _).symm⟩

lemma Bounds.mono {W : Set M} {c : Chains R E p} (hc : Bounds R f V p c) (h : V ⊆ W) :
    Bounds R f W p c := by
  obtain ⟨a, ha, rfl⟩ := hc
  exact ⟨a, supportedComplex_mono (preimage_mono h) _ ha, rfl⟩

lemma cap_add (h : p + q = N) (ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π) (z : Chains ℤ M N) :
    cap R hf p q h (ψ + χ) z = cap R hf p q h ψ z + cap R hf p q h χ z :=
  baseCap_add hf h ψ χ _

lemma cap_smul (h : p + q = N) (r : R) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (z : Chains ℤ M N) : cap R hf p q h (r • ψ) z = r • cap R hf p q h ψ z :=
  baseCap_smul hf h r ψ _

lemma cap_sub (h : p + q = N) (ψ χ : Chains R E q →ₗ[R] MonoidAlgebra R π) (z : Chains ℤ M N) :
    cap R hf p q h (ψ - χ) z = cap R hf p q h ψ z - cap R hf p q h χ z := by
  rw [eq_sub_iff_add_eq, ← cap_add, sub_add_cancel]

lemma cap_add_chain (h : p + q = N) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    (z z' : Chains ℤ M N) :
    cap R hf p q h ψ (z + z') = cap R hf p q h ψ z + cap R hf p q h ψ z' := by
  unfold cap
  rw [map_add, map_add]

lemma cap_off (h : p + q = N) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π} {K : Set M}
    (hψ : Off f K ψ) {z : Chains ℤ M N} (hz : z ∈ supportedIn ℤ Kᶜ N) :
    cap R hf p q h ψ z = 0 :=
  baseCap_eq_zero hf h hψ (intCast_supported R hz)

lemma cap_supported (h : p + q = N) (ψ : Chains R E q →ₗ[R] MonoidAlgebra R π)
    {z : Chains ℤ M N} (hz : z ∈ supportedIn ℤ V N) :
    cap R hf p q h ψ z ∈ supportedIn R (f ⁻¹' V) p :=
  baseCap_supported hf h ψ (intCast_supported R hz)

lemma cap_boundary {n : ℕ} (h : p + q = n) (hN : p + 1 + q = N) (hN' : p + (q + 1) = N)
    (hn : N = n + 1) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (z : Chains ℤ M N) :
    boundary R p (cap R hf (p + 1) q hN ψ z) =
      baseCap hf p q n h ψ (boundary R n (intCast R (n + 1) (hn ▸ z))) +
        (-1 : R) ^ (p + 1) • cap R hf p (q + 1) hN' (ψ.comp (boundary R q)) z := by
  subst hn
  exact baseCap_boundary_succ hf h hψ (intCast R (n + 1) z)

lemma baseCap_boundary_zero {n : ℕ} (h : p + q = n) (hn : N = n + 1)
    {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π} {K : Set M} (hψ : Off f K ψ) {z : Chains ℤ M N}
    (hz : (supportedComplex ℤ Kᶜ).projection.f N z ∈ (Relative.complex ℤ Kᶜ).cycles N) :
    baseCap hf p q n h ψ (boundary R n (intCast R (n + 1) (hn ▸ z))) = 0 := by
  subst hn
  refine baseCap_eq_zero hf h hψ ?_
  rw [← intCast_boundary]
  exact intCast_supported R ((Subcomplex.projection_mem_cycles _).mp hz)

lemma cap_cycle (h : p + q = N) {ψ : Chains R E q →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hc : IsCocycle ψ) {K : Set M} (ho : Off f K ψ)
    {z : Chains ℤ M N}
    (hz : (supportedComplex ℤ Kᶜ).projection.f N z ∈ (Relative.complex ℤ Kᶜ).cycles N) :
    cap R hf p q h ψ z ∈ (singularComplex R E).cycles p := by
  cases p with
  | zero => exact Complex.mem_cycles_zero _ _
  | succ p =>
    change boundary R p (cap R hf (p + 1) q h ψ z) = 0
    rw [cap_boundary hf (n := p + q) rfl h (by omega) (by omega) hψ,
      baseCap_boundary_zero hf rfl (by omega) ho hz, zero_add, hc]
    unfold cap
    rw [baseCap_zero, smul_zero]

variable {K L : Set M} {hK : IsCompact K} {hL : IsCompact L} {z z' : Chains ℤ M N}


lemma IsRep.mono (h : IsRep μ V L hL z) (hKL : K ⊆ L) : IsRep μ V K hK z := by
  have hs : supportedIn ℤ Lᶜ N ≤ supportedIn ℤ Kᶜ N := fun c hc =>
    supportedComplex_mono (compl_subset_compl.mpr hKL) N hc
  refine ⟨h.supported, ?_, ?_⟩
  · cases N with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      exact (Subcomplex.projection_mem_cycles _).mpr
        (supportedComplex_mono (compl_subset_compl.mpr hKL) n
          ((Subcomplex.projection_mem_cycles _).mp h.relative))
  · have h1 := (sup_le_sup_left hs _ : _ ≤ LinearMap.range (boundary ℤ N) ⊔ _) h.homologous
    have h2 := μ.sub_mem K L hK hL hKL
    have := add_mem h1 h2
    rwa [sub_add_sub_cancel] at this

lemma IsRep.mono_open {W : Set M} (h : IsRep μ V K hK z) (hVW : V ⊆ W) : IsRep μ W K hK z :=
  ⟨supportedComplex_mono hVW _ h.supported, h.relative, h.homologous⟩

variable [T2Space M]

lemma exists_rep (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ z, IsRep μ V K hK z := by
  have hcov : μ.chain K hK ∈ supportedIn ℤ (V ∪ Kᶜ) N := by
    have : V ∪ Kᶜ = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ K
      exacts [Or.inl (hKV hx), Or.inr hx]
    rw [this]
    exact mem_supportedIn_univ _
  obtain ⟨k, hk⟩ := eventually_iterate_two ℤ hV hK.isClosed.isOpen_compl hcov
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hk
  have hh := iterate_homotopic ℤ k (μ.relative K hK)
  refine ⟨a, ha, ?_, ?_⟩
  · have hr := μ.relative K hK
    cases N with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ n =>
      replace hr : boundary ℤ n (μ.chain K hK) ∈ supportedIn ℤ Kᶜ n :=
        (Subcomplex.projection_mem_cycles _).mp hr
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      change boundary ℤ n a ∈ supportedIn ℤ Kᶜ n
      have ha' : a = iterate ℤ k (n + 1) (μ.chain K hK) - b := by rw [← he, add_sub_cancel_right]
      rw [ha', map_sub, ← iterate_boundary]
      exact sub_mem (iterate_supported ℤ k hr) ((supportedComplex ℤ Kᶜ).d_mem hb)
  · have ha' : a - μ.chain K hK = -(μ.chain K hK - iterate ℤ k N (μ.chain K hK)) - b := by
      rw [← he]
      abel
    rw [ha']
    exact sub_mem (neg_mem hh) (Submodule.mem_sup_right hb)

lemma IsRep.sub_bounds (hV : IsOpen V) (hKV : K ⊆ V) (h : IsRep μ V K hK z)
    (h' : IsRep μ V K hK z') :
    ∃ w ∈ supportedIn ℤ V (N + 1), ∃ r ∈ supportedIn ℤ Kᶜ N, z - z' = boundary ℤ N w + r := by
  have hm := sub_mem h.homologous h'.homologous
  rw [sub_sub_sub_cancel_right] at hm
  obtain ⟨b, ⟨y, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp hm
  have hx : z - z' ∈ supportedIn ℤ V N := sub_mem h.supported h'.supported
  have hcov : y ∈ supportedIn ℤ (V ∪ Kᶜ) (N + 1) := by
    have : V ∪ Kᶜ = univ := by
      refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ K
      exacts [Or.inl (hKV hx), Or.inr hx]
    rw [this]
    exact mem_supportedIn_univ _
  have hsm : (z - z' - s) ∈ supportedIn ℤ V N ⊔ supportedIn ℤ Kᶜ N :=
    sub_mem (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hs)
  obtain ⟨y', hy', e⟩ := homologous_in ℤ hV hK.isClosed.isOpen_compl hsm hcov
    (by rw [← he, add_sub_cancel_right])
  obtain ⟨a, ha, b', hb', rfl⟩ := Submodule.mem_sup.mp hy'
  refine ⟨a, ha, boundary ℤ N b' + s, add_mem ((supportedComplex ℤ Kᶜ).d_mem hb') hs, ?_⟩
  rw [map_add] at e
  rw [← add_assoc, ← e, sub_add_cancel]

end Duality

end Novikov.LefschetzDuality
