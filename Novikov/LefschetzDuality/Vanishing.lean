module

public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

variable {R : Type v} [CommRing R] {π : Type w} [Group π] {E W : Type u} [TopologicalSpace E]
  [TopologicalSpace W] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, W)}
  (hf : IsQuotientCoveringMap f π) {A : Set W} {n : ℕ} (μ : FundamentalFamily A n)
  [T2Space W] (hA : IsClosed A) (C : Collar A)

include hf μ hA C in
theorem mem_range_boundary_of_above [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set W)] {p : ℕ}
    (hp : n + 1 < p) (c : Chains R E p) (hc : c ∈ (singularComplex R E).cycles p) :
    c ∈ LinearMap.range (boundary R p) := by
  obtain ⟨H⟩ := exists_coverDeformation hf C awayParameter awayParameter_one awayParameter_zero
  have hg : ∀ x, H.final x ∈ f ⁻¹' Aᶜ := fun x => by
    change f (H.lift (1, x)) ∈ Aᶜ
    rw [H.lift_spec]
    exact away_one_not_mem (f x)
  let r : C(E, invariantPart hf (Aᶜ : Set W)) :=
    ⟨fun y => ⟨H.final y, hg y⟩, Continuous.subtype_mk H.final.continuous _⟩
  have hcc : c - push R H.final p c ∈ LinearMap.range (boundary R p) := by
    have hb := push_sub_mem R H.homotopy p (S := (∅ : Set E)) (S₀ := (∅ : Set E))
      (fun _ x hx => hx.elim) c (fun k e => by
        subst e
        change boundary R k c ∈ _
        rw [show boundary R k c = 0 from hc]
        exact Submodule.zero_mem _)
    rw [push_id] at hb
    have h0 : supportedIn R (∅ : Set E) p = ⊥ :=
      eq_bot_iff.mpr (supported_le fun τ hτ => (hτ (vertex 0)).elim)
    rwa [h0, sup_bot_eq] at hb
  have hr : push R r p c ∈ (singularComplex R (invariantPart hf (Aᶜ : Set W))).cycles p := by
    cases p with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ k =>
      change boundary R k (push R r (k + 1) c) = 0
      rw [← push_boundary, show boundary R k c = 0 from hc, map_zero]
  have hdual : Dual R (restrictCover_covering hf Aᶜ) (interiorFamily μ hA) univ := dual_univ
  obtain ⟨w, -, hw⟩ := hdual.vanHo p hp (push R r p c)
    (by rw [preimage_univ]; exact mem_supportedIn_univ _) hr
  have h1 : push R H.final p c = boundary R p (push R (inclTop hf Aᶜ) (p + 1) w) := by
    rw [← push_boundary, ← hw, push_comp]
    rfl
  have h2 := add_mem hcc (LinearMap.mem_range_self (boundary R p) (push R (inclTop hf Aᶜ) (p + 1) w))
  rwa [← h1, sub_add_cancel] at h2

include hf μ hA C in
theorem mem_absBoundaries_of_above [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set W)]
    [ChartedSpace (Fin n → ℝ) A] {p : ℕ} (hp : n + 1 < p) (c : Chains R E p)
    (hc : IsRelCycle R (f ⁻¹' A) p c) : c ∈ absBoundaries R f A p := by
  cases p with
  | zero => omega
  | succ k =>
    have hdA : Dual R (restrictCover_covering hf A) (boundaryFamily μ C) univ := dual_univ
    obtain ⟨e, he⟩ := exists_push_incl hf A (c := boundary R k c) hc
    have hec : e ∈ (singularComplex R (invariantPart hf A)).cycles k := by
      cases k with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ j =>
        change boundary R j e = 0
        refine injective_push R (inclTop hf A) Subtype.val_injective j ?_
        rw [map_zero, push_boundary, he]
        exact (singularComplex R E).d_sq j c
    obtain ⟨w, -, hw⟩ := hdA.vanHo k (by omega) e
      (by rw [preimage_univ]; exact mem_supportedIn_univ _) hec
    have h1 := mem_range_boundary_of_above hf μ hA C hp (c - push R (inclTop hf A) (k + 1) w) (by
      change boundary R k (c - push R (inclTop hf A) (k + 1) w) = 0
      rw [map_sub, ← push_boundary, ← hw, he, sub_self])
    have h2 : push R (inclTop hf A) (k + 1) w ∈ supportedIn R (f ⁻¹' A) (k + 1) :=
      push_supportedIn R (inclTop hf A) (A := univ) (fun y _ => y.2) _ (mem_supportedIn_univ w)
    have h3 := add_mem (Submodule.mem_sup_left h1 : _ ∈ absBoundaries R f A (k + 1))
      (Submodule.mem_sup_right h2)
    rwa [sub_add_cancel] at h3

variable [CompactSpace W]

include hf μ hA C in
theorem relCobound_of_above [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set W)] {k : ℕ}
    (hk : n + 1 < k + 1) {ψ : Chains R E (k + 1) →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hψc : IsCocycle ψ)
    (hψA : ∀ x ∈ supportedIn R (f ⁻¹' A) (k + 1), ψ x = 0) :
    ∃ χ : Chains R E k →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain χ ∧
      (∀ x ∈ supportedIn R (f ⁻¹' A) k, χ x = 0) ∧ ψ = χ.comp (boundary R k) := by
  obtain ⟨H⟩ := exists_coverDeformation hf C intoParameter intoParameter_one intoParameter_zero
  have hGA : ∀ t, ∀ x ∈ A, C.deform intoParameter (t, x) ∈ A := by
    intro t x hx
    have e : x = C.map (⟨x, hx⟩, 0) := (C.zero ⟨x, hx⟩).symm
    rw [e, C.deform_map, intoParameter_apply_zero, C.mem_iff]
  set N := C.below (1 / 4) with hN
  have hNo : IsOpen N := C.isOpen_below (by norm_num)
  have hAN : A ⊆ N := C.subset_below (by norm_num)
  have hGN : ∀ x ∈ N, C.deform intoParameter (1, x) ∈ A := by
    rintro x ⟨a, ha, rfl⟩
    rw [C.deform_map, intoParameter_one_of_lt ha, C.mem_iff]
  set ψ₁ := ψ.comp (push R H.final (k + 1)) with hψ₁
  have hψ₁e : IsEquivariantCochain ψ₁ :=
    equivariant_comp_push H.final (fun g x => H.equivariant g 1 x) hψ
  have hψ₁c : IsCocycle ψ₁ := by
    refine LinearMap.ext fun x => ?_
    change ψ (push R H.final (k + 1) (boundary R (k + 1) x)) = 0
    rw [push_boundary]
    exact DFunLike.congr_fun hψc _
  have hψ₁N : ∀ x ∈ supportedIn R (f ⁻¹' N) (k + 1), ψ₁ x = 0 := fun x hx =>
    hψA _ (push_supportedIn R H.final (A := f ⁻¹' N) (fun y hy => by
      change f (H.lift (1, y)) ∈ A
      rw [H.lift_spec]
      exact hGN _ hy) (k + 1) hx)
  set χ₀ := ψ.comp (prismOp R H.homotopy k) with hχ₀
  have hχ₀e : IsEquivariantCochain χ₀ := fun g x => by
    rw [hχ₀, LinearMap.comp_apply, LinearMap.comp_apply,
      prismOp_translate R H.homotopy (fun a t y => H.equivariant a t y), hψ]
  have hχ₀A : ∀ x ∈ supportedIn R (f ⁻¹' A) k, χ₀ x = 0 := fun x hx =>
    hψA _ (prismOp_supported R H.homotopy k (fun t y hy => by
      change f (H.lift (t, y)) ∈ A
      rw [H.lift_spec]
      exact hGA t _ hy) hx)
  have e1 : ψ₁ = ψ - χ₀.comp (boundary R k) := by
    refine LinearMap.ext fun x => ?_
    have h0 := prismOp_succ R H.homotopy k x
    rw [push_id] at h0
    have h1 := congrArg ψ h0
    rw [map_sub, map_add, show ψ (boundary R (k + 1) (prismOp R H.homotopy (k + 1) x)) = 0
      from DFunLike.congr_fun hψc _, zero_add] at h1
    rw [LinearMap.sub_apply]
    exact (sub_eq_of_eq_add' (by rw [← sub_eq_iff_eq_add]; exact h1)).symm
  have hK₂c : IsCompact Nᶜ := hNo.isClosed_compl.isCompact
  have hK₂A : Nᶜ ⊆ Aᶜ := compl_subset_compl.2 hAN
  have hψ₁o : Off f Nᶜ ψ₁ := by
    unfold Off
    rw [compl_compl]
    exact hψ₁N
  set ψM := ψ₁.comp (push R (inclTop hf Aᶜ) (k + 1)) with hψM
  set KM := inclBase (Aᶜ : Set W) ⁻¹' Nᶜ with hKM
  have hKMc : IsCompact KM := by
    refine IsInducing.subtypeVal.isCompact_preimage' hK₂c ?_
    rw [Subtype.range_val]
    exact hK₂A
  have hψMe : IsEquivariantCochain ψM :=
    equivariant_comp_push (inclTop hf Aᶜ) (fun _ _ => rfl) hψ₁e
  have hψMc : IsCocycle ψM := by
    refine LinearMap.ext fun x => ?_
    change ψ₁ (push R (inclTop hf Aᶜ) (k + 1) (boundary R (k + 1) x)) = 0
    rw [push_boundary]
    exact DFunLike.congr_fun hψ₁c _
  have hψMo : Off (restrictCover hf Aᶜ) KM ψM := fun x hx =>
    hψ₁o _ (push_supportedIn R (inclTop hf Aᶜ) (A := restrictCover hf Aᶜ ⁻¹' KMᶜ)
      (fun y hy => hy) (k + 1) hx)
  have hdual : Dual R (restrictCover_covering hf Aᶜ) (interiorFamily μ hA) univ := dual_univ
  obtain ⟨a, ⟨ha, K₃, hK₃, -, hao⟩, hψMa⟩ :=
    hdual.van (k + 1) hk ψM ⟨hψMe, KM, hKMc, subset_univ _, hψMo⟩ hψMc
  set θ := extendCochain hf Aᶜ a with hθ
  have hθe : IsEquivariantCochain θ := extendCochain_equivariant hf Aᶜ ha
  set K₄ := Nᶜ ∪ inclBase (Aᶜ : Set W) '' K₃ with hK₄
  have hK₄c : IsCompact K₄ := hK₂c.union (hK₃.image (inclBase Aᶜ).continuous)
  have hK₄A : A ⊆ K₄ᶜ := by
    rintro x hx (h | ⟨y, -, rfl⟩)
    exacts [hK₂A h hx, y.2 hx]
  have hcov : (Aᶜ : Set W) ∪ K₄ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    exacts [Or.inr (hK₄A hx), Or.inl hx]
  have hθo : Off f (inclBase Aᶜ '' K₃) θ := extendCochain_off hf Aᶜ hao
  set ρ := ψ₁ - θ.comp (boundary R k) with hρ
  have hρA : ∀ x ∈ supportedIn R (f ⁻¹' Aᶜ) (k + 1), ρ x = 0 := by
    intro x hx
    obtain ⟨x₀, rfl⟩ := exists_push_incl hf Aᶜ hx
    change ψ₁ _ - θ (boundary R k (push R (inclTop hf Aᶜ) (k + 1) x₀)) = 0
    rw [← push_boundary, hθ, extendCochain_push]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hψMa x₀)
  have hρK : Off f K₄ ρ :=
    (hψ₁o.mono subset_union_left).sub (hθo.comp_boundary.mono subset_union_right)
  obtain ⟨τ, hτ, -, hτK, hρτ⟩ := cocycle_cover hf hA.isOpen_compl hK₄c.isClosed.isOpen_compl
    hcov (eq_sub hψ₁e (eq_comp_boundary hθe))
    (cocycle_sub hψ₁c (cocycle_comp_boundary θ)) hρA hρK
  have hθK : Off f K₄ θ := hθo.mono subset_union_right
  refine ⟨θ + τ + χ₀, eq_add (eq_add hθe hτ) hχ₀e, fun x hx => ?_, ?_⟩
  · have hx4 := supportedComplex_mono (preimage_mono (f := f) hK₄A) _ hx
    rw [LinearMap.add_apply, LinearMap.add_apply, hθK x hx4, hτK x hx4, hχ₀A x hx, add_zero,
      add_zero]
  · rw [LinearMap.add_comp, LinearMap.add_comp, ← hρτ, e1]
    abel

include hf μ hA C in
theorem cobound_of_above [ChartedSpace (Fin (n + 1) → ℝ) (Aᶜ : Set W)]
    [ChartedSpace (Fin n → ℝ) A] {k : ℕ}
    (hk : n + 1 < k + 1) {ψ : Chains R E (k + 1) →ₗ[R] MonoidAlgebra R π}
    (hψ : IsEquivariantCochain ψ) (hψc : IsCocycle ψ) :
    ∃ χ : Chains R E k →ₗ[R] MonoidAlgebra R π, IsEquivariantCochain χ ∧
      ψ = χ.comp (boundary R k) := by
  have hdA : Dual R (restrictCover_covering hf A) (boundaryFamily μ C) univ := dual_univ
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have hψAc : IsCocycle (ψ.comp (push R (inclTop hf A) (k + 1))) := by
    refine LinearMap.ext fun x => ?_
    change ψ (push R (inclTop hf A) (k + 1) (boundary R (k + 1) x)) = 0
    rw [push_boundary]
    exact DFunLike.congr_fun hψc _
  obtain ⟨a, ⟨ha, -⟩, hψa⟩ := hdA.van (k + 1) (by omega) (ψ.comp (push R (inclTop hf A) (k + 1)))
    ⟨equivariant_comp_push (inclTop hf A) (fun _ _ => rfl) hψ, univ, isCompact_univ,
      Subset.rfl, off_univ R _⟩ hψAc
  have hθe : IsEquivariantCochain (extendCochain hf A a) := extendCochain_equivariant hf A ha
  obtain ⟨χ, hχ, -, e⟩ := relCobound_of_above hf μ hA C hk
    (ψ := ψ - (extendCochain hf A a).comp (boundary R k)) (eq_sub hψ (eq_comp_boundary hθe))
    (cocycle_sub hψc (cocycle_comp_boundary _)) (fun x hx => by
      obtain ⟨x₀, rfl⟩ := exists_push_incl hf A hx
      rw [LinearMap.sub_apply, LinearMap.comp_apply, ← push_boundary, extendCochain_push]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hψa x₀))
  refine ⟨χ + extendCochain hf A a, eq_add hχ hθe, ?_⟩
  rw [LinearMap.add_comp, ← e, sub_add_cancel]

omit μ C in
theorem subsingleton_above (R : Type v) [CommRing R] (hW : IsCollaredManifold n A)
    {z : Chains ℤ W (n + 1)} (hz : IsFundamentalChain A n z) (hf : IsQuotientCoveringMap f π)
    (p : ℕ) (hp : n + 1 < p) :
    Subsingleton (Homology R E p) ∧ Subsingleton (Relative.Homology R (f ⁻¹' A) p) ∧
      Subsingleton (EquivariantCohomology R π (∅ : Set E) p) ∧
      Subsingleton (EquivariantCohomology R π (f ⁻¹' A) p) := by
  obtain ⟨⟨C⟩, hA⟩ := hW.exists_collar
  obtain ⟨_⟩ := hW.interiorCharts
  obtain ⟨_⟩ := hW.boundaryCharts
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  refine ⟨((singularComplex R E).subsingleton_homology_iff (k + 1)).2 fun c hc =>
      mem_range_boundary_of_above hf hz.family hA C hp c hc,
    ((Relative.complex R (f ⁻¹' A)).subsingleton_homology_iff (k + 1)).2 fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c
    refine (Subcomplex.projection_mem_boundaries (C := singularComplex R E) _).2 ?_
    have h := mem_absBoundaries_of_above hf hz.family hA C hp c
      ((Subcomplex.projection_mem_cycles _).1 hc)
    obtain ⟨_, ⟨w, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 h
    exact ⟨w, by rw [← e]; exact (add_sub_cancel_left _ b).symm ▸ hb⟩
  · refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ a
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨χ, hχ, e⟩ := cobound_of_above hf hz.family hA C hp ψ.2.1.1 ψ.2.2
    refine ⟨χ, ⟨hχ, fun c hc => ?_⟩, e.symm⟩
    have h0 : supportedIn R (∅ : Set E) k ≤ ⊥ :=
      supported_le fun τ hτ => (hτ (vertex 0)).elim
    rw [(Submodule.mem_bot R).mp (h0 hc), map_zero]
  · refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨ψ, rfl⟩ := Submodule.mkQ_surjective _ a
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨χ, hχ, hχA, e⟩ := relCobound_of_above hf hz.family hA C hp ψ.2.1.1 ψ.2.2 ψ.2.1.2
    exact ⟨χ, ⟨hχ, hχA⟩, e.symm⟩

end Novikov.LefschetzDuality
