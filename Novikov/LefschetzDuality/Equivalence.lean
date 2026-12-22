module

public import Novikov.LefschetzDuality.Absolute

@[expose] public section

noncomputable section

open Set Function Topology unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E X : Type u} [TopologicalSpace E]
  [TopologicalSpace X] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, X)}
  (hf : IsQuotientCoveringMap f π) {A : Set X} {n p q : ℕ} (μ : FundamentalFamily A n)

variable [T2Space X]

omit [T2Space X] in
theorem exists_relativeEquiv {Z : Type*} [AddCommGroup Z] [Module R Z]
    (ι : Z →ₗ[R] (Chains R E q →ₗ[R] MonoidAlgebra R π)) (hinj : Injective ι)
    (B : Submodule R Z)
    (hι : ∀ z, IsEquivariantCochain (ι z) ∧ IsCocycle (ι z) ∧
      (∀ x ∈ supportedIn R (f ⁻¹' A) q, ι z x = 0) ∧ ∃ K, IsCompact K ∧ Off f K (ι z))
    (hsurjZ : ∀ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ →
      IsCocycle ψ → (∀ x ∈ supportedIn R (f ⁻¹' A) q, ψ x = 0) →
        (∃ K, IsCompact K ∧ Off f K ψ) → ∃ z, ι z = ψ)
    (hB : ∀ z, z ∈ B ↔ RelCobound π f A q (ι z))
    (h : p + q = n + 1) (hs : RelSurj (R := R) hf μ p q h) (hi : RelInj (R := R) hf μ p q h) :
    ∃ D : (Z ⧸ B) ≃ₗ[R] Homology R E p,
      ∀ (z : Z) (K : Set X) (hK : IsCompact K), Off f K (ι z) →
        ∃ hc : cap R hf p q h (ι z) (μ.chain K hK) ∈ (singularComplex R E).cycles p,
          D (Submodule.Quotient.mk z) = (singularComplex R E).cycleClass _ hc := by
  have hcyc : ∀ (z : Z) (K : Set X) (hK : IsCompact K), Off f K (ι z) →
      cap R hf p q h (ι z) (μ.chain K hK) ∈ (singularComplex R E).cycles p := fun z K hK ho =>
    cap_rel_cycle hf μ h (hι z).1 (hι z).2.1 (hι z).2.2.1 hK ho
  have hclass : ∀ (z : Z) (K L : Set X) (hK : IsCompact K) (hL : IsCompact L)
      (hoK : Off f K (ι z)) (hoL : Off f L (ι z)),
      (singularComplex R E).cycleClass _ (hcyc z K hK hoK) =
        (singularComplex R E).cycleClass _ (hcyc z L hL hoL) := by
    have key : ∀ (z : Z) (K L : Set X) (hK : IsCompact K) (hL : IsCompact L)
        (hoK : Off f K (ι z)) (hoL : Off f L (ι z)), K ⊆ L →
        (singularComplex R E).cycleClass _ (hcyc z L hL hoL) =
          (singularComplex R E).cycleClass _ (hcyc z K hK hoK) := by
      intro z K L hK hL hoK hoL hKL
      refine ((singularComplex R E).cycleClass_eq_iff _ _).mpr ?_
      obtain ⟨w, -, hw⟩ := cap_congr hf h (hι z).1 (hι z).2.1 (hι z).2.2.1 hoK
        (μ.sub_mem K L hK hL hKL)
      exact ⟨w, hw.symm⟩
    intro z K L hK hL hoK hoL
    have hoU : Off f (K ∪ L) (ι z) := hoK.mono subset_union_left
    exact (key z K (K ∪ L) hK (hK.union hL) hoK hoU subset_union_left).symm.trans
      (key z L (K ∪ L) hL (hK.union hL) hoL hoU subset_union_right)
  choose K₀ hK₀ ho₀ using fun z => (hι z).2.2.2
  let F : Z → Homology R E p := fun z =>
    (singularComplex R E).cycleClass _ (hcyc z (K₀ z) (hK₀ z) (ho₀ z))
  have hF : ∀ (z : Z) (K : Set X) (hK : IsCompact K) (ho : Off f K (ι z)),
      F z = (singularComplex R E).cycleClass _ (hcyc z K hK ho) := fun z K hK ho =>
    hclass z (K₀ z) K (hK₀ z) hK (ho₀ z) ho
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    intro a b
    have hL : IsCompact (K₀ a ∪ K₀ b) := (hK₀ a).union (hK₀ b)
    have hoa : Off f (K₀ a ∪ K₀ b) (ι a) := (ho₀ a).mono subset_union_left
    have hob : Off f (K₀ a ∪ K₀ b) (ι b) := (ho₀ b).mono subset_union_right
    have hoab : Off f (K₀ a ∪ K₀ b) (ι (a + b)) := by
      rw [map_add]
      exact hoa.add hob
    rw [hF a _ hL hoa, hF b _ hL hob, hF (a + b) _ hL hoab]
    change (singularComplex R E).quotientMap p _ =
      (singularComplex R E).quotientMap p _ + (singularComplex R E).quotientMap p _
    rw [← map_add]
    refine congrArg _ (Subtype.ext ?_)
    change cap R hf p q h (ι (a + b)) _ = cap R hf p q h (ι a) _ + cap R hf p q h (ι b) _
    rw [map_add, cap_add]
  have hsmul : ∀ (r : R) a, F (r • a) = r • F a := by
    intro r a
    have hor : Off f (K₀ a) (ι (r • a)) := by
      rw [map_smul]
      exact (ho₀ a).smul r
    rw [hF (r • a) _ (hK₀ a) hor]
    change (singularComplex R E).quotientMap p _ = r • (singularComplex R E).quotientMap p _
    rw [← map_smul]
    refine congrArg _ (Subtype.ext ?_)
    change cap R hf p q h (ι (r • a)) _ = r • cap R hf p q h (ι a) _
    rw [map_smul, cap_smul]
  let G : Z →ₗ[R] Homology R E p := { toFun := F, map_add' := hadd, map_smul' := hsmul }
  have hker : LinearMap.ker G = B := by
    ext z
    rw [LinearMap.mem_ker, hB]
    change F z = 0 ↔ _
    constructor
    · intro h0
      obtain ⟨w, hw⟩ := ((singularComplex R E).cycleClass_eq_zero_iff
        (hcyc z (K₀ z) (hK₀ z) (ho₀ z))).mp h0
      refine hi (ι z) (K₀ z) (hK₀ z) (hι z).1 (hι z).2.1 (hι z).2.2.1 (ho₀ z)
        ⟨w, ?_, hw.symm⟩
      rw [preimage_univ]
      exact mem_supportedIn_univ _
    · intro hco
      refine ((singularComplex R E).cycleClass_eq_zero_iff _).mpr ?_
      cases q with
      | zero =>
        have h0 : ι z = 0 := hco
        have h1 : cap R hf p 0 h (ι z) (μ.chain (K₀ z) (hK₀ z)) = 0 := by
          rw [h0]
          exact baseCap_zero hf h _
        rw [h1]
        exact Submodule.zero_mem _
      | succ k =>
        obtain ⟨χ, hχ, he⟩ := hco
        obtain ⟨L, hL, hoL⟩ := hχ.compact
        have hM : IsCompact (K₀ z ∪ L) := (hK₀ z).union hL
        have hoz : Off f (K₀ z ∪ L) (ι z) := (ho₀ z).mono subset_union_left
        have h1 := cap_rel_coboundary hf μ h hχ.equivariant hχ.vanishes hM
          (hoL.mono subset_union_right)
        rw [← he] at h1
        obtain ⟨w, -, hw⟩ := h1
        have h2 : (singularComplex R E).cycleClass _ (hcyc z _ hM hoz) = 0 :=
          ((singularComplex R E).cycleClass_eq_zero_iff _).mpr ⟨w, hw.symm⟩
        have e := hclass z (K₀ z ∪ L) (K₀ z) hM (hK₀ z) hoz (ho₀ z)
        exact ((singularComplex R E).cycleClass_eq_zero_iff _).mp (e.symm.trans h2)
  have hsur : Surjective G := by
    intro x
    obtain ⟨c, hc, rfl⟩ := (singularComplex R E).exists_representative p x
    obtain ⟨ψ, hψ, hψc, hψA, K, hK, ho, hb⟩ := hs c hc
    obtain ⟨z, hz⟩ := hsurjZ ψ hψ hψc hψA ⟨K, hK, ho⟩
    subst hz
    refine ⟨z, ?_⟩
    change F z = _
    rw [hF z K hK ho]
    refine ((singularComplex R E).cycleClass_eq_iff _ _).mpr ?_
    obtain ⟨w, -, hw⟩ := hb
    refine ⟨-w, ?_⟩
    change boundary R p (-w) =
      cap R hf p q h (ι z) (μ.chain K hK) - (show Chains R E p from c)
    rw [map_neg, ← hw]
    exact neg_sub _ _
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (G.quotKerEquivOfSurjective hsur),
    fun z K hK ho => ⟨hcyc z K hK ho, ?_⟩⟩
  exact hF z K hK ho

omit [T2Space X] in
theorem exists_absoluteEquiv {Z : Type*} [AddCommGroup Z] [Module R Z]
    (ι : Z →ₗ[R] (Chains R E q →ₗ[R] MonoidAlgebra R π)) (hinj : Injective ι)
    (B : Submodule R Z)
    (hι : ∀ z, IsEquivariantCochain (ι z) ∧ IsCocycle (ι z) ∧ ∃ K, IsCompact K ∧ Off f K (ι z))
    (hsurjZ : ∀ ψ : Chains R E q →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain ψ →
      IsCocycle ψ → (∃ K, IsCompact K ∧ Off f K ψ) → ∃ z, ι z = ψ)
    (hB : ∀ z, z ∈ B ↔ Cobound f univ q (ι z))
    (h : p + q = n + 1) (hs : AbsSurj (R := R) hf μ p q h) (hi : AbsInj (R := R) hf μ p q h) :
    ∃ D : (Z ⧸ B) ≃ₗ[R] Relative.Homology R (f ⁻¹' A) p,
      ∀ (z : Z) (K : Set X) (hK : IsCompact K), Off f K (ι z) →
        ∃ hc : (supportedComplex R (f ⁻¹' A)).projection.f p
            (cap R hf p q h (ι z) (μ.chain K hK)) ∈ (Relative.complex R (f ⁻¹' A)).cycles p,
          D (Submodule.Quotient.mk z) = (Relative.complex R (f ⁻¹' A)).cycleClass _ hc := by
  set S := supportedComplex R (f ⁻¹' A) with hS
  set Q := Relative.complex R (f ⁻¹' A) with hQ
  have hbd : ∀ (c : Chains R E p), S.projection.f p c ∈ Q.boundaries p ↔
      c ∈ absBoundaries R f A p := by
    intro c
    constructor
    · intro hc
      obtain ⟨y, hy⟩ := (Subcomplex.projection_mem_boundaries _).mp hc
      have e : c = boundary R p y + (c - boundary R p y) := by rw [add_sub_cancel]
      rw [e]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
        (Submodule.mem_sup_right hy)
    · intro hc
      obtain ⟨b, ⟨y, rfl⟩, s, hs', he⟩ := Submodule.mem_sup.mp hc
      refine (Subcomplex.projection_mem_boundaries _).mpr ⟨y, ?_⟩
      change c - boundary R p y ∈ supportedIn R (f ⁻¹' A) p
      rw [← he, add_sub_cancel_left]
      exact hs'
  have hcyc : ∀ (z : Z) (K : Set X) (hK : IsCompact K), Off f K (ι z) →
      S.projection.f p (cap R hf p q h (ι z) (μ.chain K hK)) ∈ Q.cycles p := by
    intro z K hK ho
    cases p with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ k =>
      refine (Subcomplex.projection_mem_cycles _).mpr ?_
      change boundary R k (cap R hf (k + 1) q h (ι z) (μ.chain K hK)) ∈
        supportedIn R (f ⁻¹' A) k
      have hkq : k + q = n := by omega
      have e := cap_boundaryFormula hf μ hkq h (by omega) (hι z).1 hK ho
        (boundaryPart_spec μ K hK)
      rw [(hι z).2.1] at e
      have h0 : cap R hf k (q + 1) (by omega)
          (0 : Chains R E (q + 1) →ₗ[R] MonoidAlgebra R π) (μ.chain K hK) = 0 :=
        baseCap_zero hf _ _
      rw [h0, smul_zero, add_zero] at e
      rw [e]
      exact push_supportedIn R (inclTop hf A) (A := univ) (fun y _ => y.2) _
        (mem_supportedIn_univ _)
  have heq : ∀ (a b : Chains R E p) (ha : S.projection.f p a ∈ Q.cycles p)
      (hb : S.projection.f p b ∈ Q.cycles p), a - b ∈ absBoundaries R f A p →
      Q.cycleClass _ ha = Q.cycleClass _ hb := by
    intro a b ha hb hab
    refine (Q.cycleClass_eq_iff ha hb).mpr ?_
    have e : S.projection.f p (a - b) = S.projection.f p a - S.projection.f p b := map_sub _ _ _
    exact e ▸ (hbd _).mpr hab
  have hclass : ∀ (z : Z) (K L : Set X) (hK : IsCompact K) (hL : IsCompact L)
      (hoK : Off f K (ι z)) (hoL : Off f L (ι z)),
      Q.cycleClass _ (hcyc z K hK hoK) = Q.cycleClass _ (hcyc z L hL hoL) := by
    intro z K L hK hL hoK hoL
    have hoU : Off f (K ∪ L) (ι z) := hoK.mono subset_union_left
    have h1 := heq _ _ (hcyc z _ (hK.union hL) hoU) (hcyc z K hK hoK)
      (cap_abs_congr hf μ h (hι z).1 (hι z).2.1 hoK hK (hK.union hL) subset_union_left)
    have h2 := heq _ _ (hcyc z _ (hK.union hL) hoU) (hcyc z L hL hoL)
      (cap_abs_congr hf μ h (hι z).1 (hι z).2.1 hoL hL (hK.union hL) subset_union_right)
    exact h1.symm.trans h2
  choose K₀ hK₀ ho₀ using fun z => (hι z).2.2
  let F : Z → Q.Homology p := fun z => Q.cycleClass _ (hcyc z (K₀ z) (hK₀ z) (ho₀ z))
  have hF : ∀ (z : Z) (K : Set X) (hK : IsCompact K) (ho : Off f K (ι z)),
      F z = Q.cycleClass _ (hcyc z K hK ho) := fun z K hK ho =>
    hclass z (K₀ z) K (hK₀ z) hK (ho₀ z) ho
  have hadd : ∀ a b, F (a + b) = F a + F b := by
    intro a b
    have hL : IsCompact (K₀ a ∪ K₀ b) := (hK₀ a).union (hK₀ b)
    have hoa : Off f (K₀ a ∪ K₀ b) (ι a) := (ho₀ a).mono subset_union_left
    have hob : Off f (K₀ a ∪ K₀ b) (ι b) := (ho₀ b).mono subset_union_right
    have hoab : Off f (K₀ a ∪ K₀ b) (ι (a + b)) := by
      rw [map_add]
      exact hoa.add hob
    rw [hF a _ hL hoa, hF b _ hL hob, hF (a + b) _ hL hoab]
    change Q.quotientMap p _ = Q.quotientMap p _ + Q.quotientMap p _
    rw [← map_add]
    refine congrArg _ (Subtype.ext ?_)
    change S.projection.f p (cap R hf p q h (ι (a + b)) _) =
      S.projection.f p (cap R hf p q h (ι a) _) + S.projection.f p (cap R hf p q h (ι b) _)
    rw [map_add, cap_add]
    exact map_add _ _ _
  have hsmul : ∀ (r : R) a, F (r • a) = r • F a := by
    intro r a
    have hor : Off f (K₀ a) (ι (r • a)) := by
      rw [map_smul]
      exact (ho₀ a).smul r
    rw [hF (r • a) _ (hK₀ a) hor]
    change Q.quotientMap p _ = r • Q.quotientMap p _
    rw [← map_smul]
    refine congrArg _ (Subtype.ext ?_)
    change S.projection.f p (cap R hf p q h (ι (r • a)) _) =
      r • S.projection.f p (cap R hf p q h (ι a) _)
    rw [map_smul, cap_smul]
    exact map_smul _ _ _
  let G : Z →ₗ[R] Q.Homology p := { toFun := F, map_add' := hadd, map_smul' := hsmul }
  have hker : LinearMap.ker G = B := by
    ext z
    rw [LinearMap.mem_ker, hB]
    change F z = 0 ↔ _
    constructor
    · intro h0
      have h1 := (hbd _).mp ((Q.cycleClass_eq_zero_iff (hcyc z (K₀ z) (hK₀ z) (ho₀ z))).mp h0)
      exact hi (ι z) (K₀ z) (hK₀ z) (hι z).1 (hι z).2.1 (ho₀ z) h1
    · intro hco
      refine (Q.cycleClass_eq_zero_iff _).mpr ((hbd _).mpr ?_)
      cases q with
      | zero =>
        have h0 : ι z = 0 := hco
        have h1 : cap R hf p 0 h (ι z) (μ.chain (K₀ z) (hK₀ z)) = 0 := by
          rw [h0]
          exact baseCap_zero hf h _
        rw [h1]
        exact Submodule.zero_mem _
      | succ k =>
        obtain ⟨χ, ⟨hχ, L, hL, -, hoL⟩, he⟩ := hco
        have hM : IsCompact (K₀ z ∪ L) := (hK₀ z).union hL
        have hoz : Off f (K₀ z ∪ L) (ι z) := (ho₀ z).mono subset_union_left
        have hoχ : Off f (K₀ z ∪ L) χ := hoL.mono subset_union_right
        have hpk : p + k = n := by omega
        have hpk' : p + 1 + k = n + 1 := by omega
        have e := cap_boundaryFormula hf μ hpk hpk' h hχ hM hoχ (boundaryPart_spec μ _ hM)
        rw [← he] at e
        have h1 : cap R hf p (k + 1) h (ι z) (μ.chain (K₀ z ∪ L) hM) ∈ absBoundaries R f A p := by
          have e1 : cap R hf p (k + 1) h (ι z) (μ.chain (K₀ z ∪ L) hM) =
              (-1 : R) ^ (p + 1) • (boundary R p (cap R hf (p + 1) k hpk' χ
                (μ.chain (K₀ z ∪ L) hM)) - push R (inclTop hf A) p
                  (cap R (restrictCover_covering hf A) p k hpk
                    (χ.comp (push R (inclTop hf A) k)) (boundaryPart μ _ hM))) := by
            rw [e, add_sub_cancel_left, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
              one_smul]
          rw [e1]
          exact Submodule.smul_mem _ _ (sub_mem
            (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
            (Submodule.mem_sup_right (push_supportedIn R (inclTop hf A) (A := univ)
              (fun y _ => y.2) _ (mem_supportedIn_univ _))))
        have h2 := sub_mem h1 (cap_abs_congr hf μ h (hι z).1 (hι z).2.1 (ho₀ z) (hK₀ z) hM
          subset_union_left)
        rwa [sub_sub_cancel] at h2
  have hsur : Surjective G := by
    intro x
    obtain ⟨d, hd, rfl⟩ := Q.exists_representative p x
    obtain ⟨c, rfl⟩ := S.shortExact.surjective p d
    have hc : IsRelCycle R (f ⁻¹' A) p c := by
      cases p with
      | zero => trivial
      | succ k => exact (Subcomplex.projection_mem_cycles _).mp hd
    obtain ⟨ψ, hψ, hψc, K, hK, ho, hb⟩ := hs c hc
    obtain ⟨z, hz⟩ := hsurjZ ψ hψ hψc ⟨K, hK, ho⟩
    subst hz
    refine ⟨z, ?_⟩
    change F z = _
    rw [hF z K hK ho]
    refine heq _ _ (hcyc z K hK ho) hd ?_
    exact (neg_sub (show Chains R E p from c) _) ▸ neg_mem hb
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (G.quotKerEquivOfSurjective hsur),
    fun z K hK ho => ⟨hcyc z K hK ho, ?_⟩⟩
  exact hF z K hK ho

end Novikov.LefschetzDuality
