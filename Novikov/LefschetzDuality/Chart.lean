module

public import Novikov.LefschetzDuality.Base

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

section Ball

variable (R : Type v) [CommRing R] (N : ℕ) (r : ℝ)

local instance trivialAction : MulAction PUnit.{1} (Fin N → ℝ) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

local instance : ContinuousConstSMul PUnit.{1} (Fin N → ℝ) := ⟨fun _ => continuous_id⟩

theorem ball_homology (hr : 0 ≤ r) {z₀ : Chains ℤ (Fin N → ℝ) N}
    (hz : IsRelCycle ℤ (ballRadius N r) N z₀)
    (hgen : ∀ h : (supportedComplex ℤ ({0}ᶜ : Set (Fin N → ℝ))).projection.f N z₀ ∈
        (Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycles N,
      ∃ e : Relative.Homology ℤ ({0}ᶜ : Set (Fin N → ℝ)) N ≃ₗ[ℤ] ℤ,
        e ((Relative.complex ℤ ({0}ᶜ : Set (Fin N → ℝ))).cycleClass _ h) = 1) :
    (∀ (q : ℕ) (x : Chains R (Fin N → ℝ) q), IsRelCycle R (ballRadius N r) q x →
      ∃ y : Chains R (Fin N → ℝ) (q + 1),
        x - boundary R q y ∈ supportedIn R (ballRadius N r) q ⊔
          if h : N = q then Submodule.span R {h ▸ intCast R N z₀} else ⊥) ∧
    (∀ a : R, a • intCast R N z₀ ∈
      LinearMap.range (boundary R N) ⊔ supportedIn R (ballRadius N r) N → a = 0) := by
  set B := ballRadius N r with hB
  obtain ⟨hgens, -, hfree⟩ := ball_local_homology N r hr hz hgen
  let D : SplitData ℤ PUnit.{1} (Fin N → ℝ) :=
    { total := univ
      left := B
      right := B
      total_invariant := fun _ _ _ => mem_univ _
      left_invariant := fun _ _ h => h
      right_invariant := fun _ _ h => h
      free := fun _ _ _ => rfl
      degree := N
      fundamental := z₀
      fundamental_mem := mem_supportedIn_univ z₀ }
  have hsmall : ∀ q, D.small q = supportedIn ℤ B q := fun q => sup_idem _
  have htriv : ∀ (q : ℕ) (a : MonoidAlgebra ℤ PUnit.{1}) (c : Chains ℤ (Fin N → ℝ) q),
      deckSum ℤ PUnit.{1} q a c = a.coeff 1 • c := by
    intro q a c
    have h : a = MonoidAlgebra.single 1 (a.coeff 1) := by
      apply (MonoidAlgebra.coeffLinearEquiv ℤ).injective
      refine Finsupp.unique_ext ?_
      change a.coeff 1 = (Finsupp.single (1 : PUnit.{1}) (a.coeff 1)) 1
      rw [Finsupp.single_eq_same]
    conv_lhs => rw [h]
    rw [deckSum_single]
    congr 1
    have ht : translate (E := Fin N → ℝ) PUnit.{1} (1 : PUnit.{1})⁻¹ = ContinuousMap.id _ := rfl
    rw [ht, push_id]
  have hD : D.IsSplit := by
    refine ⟨?_, fun a ha => ?_, fun q x _ hx => ?_⟩
    · change D.IsRelativeCycle N z₀
      have key : ∀ (q : ℕ) (x : Chains ℤ (Fin N → ℝ) q), IsRelCycle ℤ B q x →
          D.IsRelativeCycle q x := by
        intro q x h
        cases q with
        | zero => trivial
        | succ k =>
          change boundary ℤ k x ∈ D.small k
          rw [hsmall]
          exact h
      exact key N z₀ hz
    · change deckSum ℤ PUnit.{1} N a z₀ = 0
      change deckSum ℤ PUnit.{1} N a z₀ ∈
        (supportedIn ℤ univ (N + 1)).map (boundary ℤ N) ⊔ D.small N at ha
      rw [htriv] at ha ⊢
      obtain ⟨b, ⟨y, -, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp ha
      rw [hsmall] at hs
      rw [hfree _ (Submodule.mem_sup.mpr ⟨_, ⟨y, rfl⟩, s, hs, he⟩), zero_smul]
    · have hx' : IsRelCycle ℤ B q x := by
        cases q with
        | zero => trivial
        | succ k =>
          change boundary ℤ k x ∈ supportedIn ℤ B k
          rw [← hsmall]
          exact hx
      by_cases hq : q = N
      · obtain ⟨y, a, -, ha⟩ := hgens q x hx'
        refine ⟨y, mem_supportedIn_univ y, ?_⟩
        rw [hsmall]
        subst hq
        have h := ha rfl
        have e : x - boundary ℤ q y = (x - boundary ℤ q y - a • z₀) + a • z₀ := by
          rw [sub_add_cancel]
        rw [e]
        refine add_mem (Submodule.mem_sup_left h) (Submodule.mem_sup_right ?_)
        unfold SplitData.span
        rw [dite_eq_left (show D.degree = q from rfl)]
        refine ⟨MonoidAlgebra.single 1 a, ?_⟩
        change deckSum ℤ PUnit.{1} q (MonoidAlgebra.single 1 a) z₀ = a • z₀
        rw [htriv, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · obtain ⟨y, hy⟩ := (ball_local_homology N r hr hz hgen).2.1 q x hq hx'
        refine ⟨y, mem_supportedIn_univ y, ?_⟩
        rw [hsmall]
        exact Submodule.mem_sup_left hy
  have hfreeD : ∀ a : MonoidAlgebra ℤ PUnit.{1},
      deckSum ℤ PUnit.{1} D.degree a D.fundamental = 0 → a = 0 := by
    intro a ha
    change deckSum ℤ PUnit.{1} N a z₀ = 0 at ha
    rw [htriv] at ha
    have h0 : a.coeff 1 = 0 := hfree _ (by rw [ha]; exact Submodule.zero_mem _)
    apply (MonoidAlgebra.coeffLinearEquiv ℤ).injective
    rw [map_zero]
    exact Finsupp.unique_ext h0
  set h : (q : ℕ) → Chains R (Fin N → ℝ) q →ₗ[R] Chains R (Fin N → ℝ) (q + 1) :=
    fun q => linearExtend fun σ => intCast R (q + 1) (D.contraction q (generator σ)) with hh
  have hcast : ∀ (q : ℕ) (c : Chains ℤ (Fin N → ℝ) q),
      h q (intCast R q c) = intCast R (q + 1) (D.contraction q c) := by
    intro q c
    induction c using Chains.induction with
    | z => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | unit σ a =>
      rw [intCast_smul_generator, map_smul, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]
      congr 1
      exact linearExtend_generator _ _
  have hkill : ∀ q, ∀ c ∈ supportedIn R B q, h q c = 0 := by
    intro q c hc
    have key : supportedIn R B q ≤ LinearMap.ker (h q) := by
      refine supported_le fun σ hσ => ?_
      have hs : (generator σ : Chains ℤ (Fin N → ℝ) q) ∈ D.small q := by
        rw [hsmall]
        exact generator_mem_supported hσ
      rw [LinearMap.mem_ker, hh]
      change linearExtend _ (generator σ) = 0
      rw [linearExtend_generator, D.contraction_small q hs, map_zero]
    exact key hc
  refine ⟨fun q x hx => ⟨h q x, ?_⟩, fun a ha => ?_⟩
  · set T := supportedIn R B q ⊔
      (if h : N = q then Submodule.span R {h ▸ intCast R N z₀} else ⊥) with hT
    have hcastT : ∀ c ∈ D.small q ⊔ D.span q, intCast R q c ∈ T := by
      intro c hc
      obtain ⟨t, ht, s, hs, rfl⟩ := Submodule.mem_sup.mp hc
      rw [map_add]
      refine add_mem (Submodule.mem_sup_left (intCast_supported R (hsmall q ▸ ht)))
        (Submodule.mem_sup_right ?_)
      unfold SplitData.span at hs
      by_cases h : N = q
      · subst h
        rw [dite_eq_left (show D.degree = N from rfl)] at hs
        rw [dite_eq_left (rfl : N = N)]
        obtain ⟨b, rfl⟩ := hs
        change intCast R N (deckSum ℤ PUnit.{1} N b z₀) ∈ _
        rw [htriv, map_zsmul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [dite_eq_right (show ¬D.degree = q from h)] at hs
        rw [(Submodule.mem_bot ℤ).mp hs, map_zero]
        exact Submodule.zero_mem _
    have hid : ∀ (q : ℕ) (x : Chains R (Fin N → ℝ) q) (T : Submodule R (Chains R (Fin N → ℝ) q)),
        (∀ c ∈ D.small q ⊔ D.span q, intCast R q c ∈ T) →
          (match q, x with
            | 0, x => x
            | k + 1, x => x - h k (boundary R k x)) - boundary R q (h q x) ∈ T := by
      intro q x T hcT
      have hσ : ∀ σ : SingularSimplex (Fin N → ℝ) q,
          intCast R q (D.residual q (generator σ) -
            boundary ℤ q (D.contraction q (generator σ))) ∈ T := fun σ =>
        hcT _ (D.split hD q _ (mem_supportedIn_univ _))
      cases q with
      | zero =>
        change x - boundary R 0 (h 0 x) ∈ T
        induction x using Chains.induction with
        | z => simp
        | add a b ha hb =>
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem ha hb
        | unit σ a =>
          rw [map_smul, map_smul, ← smul_sub]
          refine Submodule.smul_mem _ _ ?_
          have := hσ σ
          rw [map_sub, intCast_boundary, ← hcast] at this
          change intCast R 0 (generator σ) -
            boundary R 0 (h 0 (intCast R 0 (generator σ))) ∈ T at this
          rwa [intCast_generator] at this
      | succ k =>
        change x - h k (boundary R k x) - boundary R (k + 1) (h (k + 1) x) ∈ T
        induction x using Chains.induction with
        | z => simp
        | add a b ha hb =>
          have e : a + b - h k (boundary R k (a + b)) - boundary R (k + 1) (h (k + 1) (a + b)) =
              (a - h k (boundary R k a) - boundary R (k + 1) (h (k + 1) a)) +
                (b - h k (boundary R k b) - boundary R (k + 1) (h (k + 1) b)) := by
            simp only [map_add]
            abel
          rw [e]
          exact add_mem ha hb
        | unit σ a =>
          have e : a • generator σ - h k (boundary R k (a • generator σ)) -
              boundary R (k + 1) (h (k + 1) (a • generator σ)) =
              a • (generator σ - h k (boundary R k (generator σ)) -
                boundary R (k + 1) (h (k + 1) (generator σ))) := by
            simp only [map_smul, smul_sub]
          rw [e]
          refine Submodule.smul_mem _ _ ?_
          have := hσ σ
          change intCast R (k + 1) (generator σ - D.contraction k (boundary ℤ k (generator σ)) -
            boundary ℤ (k + 1) (D.contraction (k + 1) (generator σ))) ∈ T at this
          rw [map_sub, map_sub, intCast_boundary, ← hcast, ← hcast, intCast_boundary,
            intCast_generator] at this
          exact this
    have key := hid q x T hcastT
    cases q with
    | zero => exact key
    | succ k =>
      change x - h k (boundary R k x) - boundary R (k + 1) (h (k + 1) x) ∈ T at key
      rwa [hkill k _ hx, sub_zero] at key
  · obtain ⟨ψ, -, hψs, hψc, hψg⟩ := D.exists_cocycle hD hfreeD 1
    let Ψ : Chains R (Fin N → ℝ) N →ₗ[R] R :=
      linearExtend fun σ => (((ψ (generator σ)).coeff 1 : ℤ) : R)
    have hΨ : ∀ c : Chains ℤ (Fin N → ℝ) N, Ψ (intCast R N c) = (((ψ c).coeff 1 : ℤ) : R) := by
      intro c
      induction c using Chains.induction with
      | z => simp
      | add x y hx hy =>
        have e : (ψ (x + y)).coeff 1 = (ψ x).coeff 1 + (ψ y).coeff 1 := by
          rw [show ψ (x + y) = ψ x + ψ y from map_add ψ x y]
          rfl
        rw [map_add, map_add, e, Int.cast_add, hx, hy]
      | unit σ b =>
        have e : (ψ (b • generator σ)).coeff 1 = b * (ψ (generator σ)).coeff 1 := by
          rw [show ψ (b • generator σ) = b • ψ (generator σ) from map_zsmul ψ b _]
          exact smul_eq_mul b _
        rw [intCast_smul_generator, map_smul, e, smul_eq_mul, Int.cast_mul]
        congr 1
        exact linearExtend_generator _ _
    have hΨB : ∀ c ∈ supportedIn R B N, Ψ c = 0 := by
      intro c hc
      have key : supportedIn R B N ≤ LinearMap.ker Ψ := by
        refine supported_le fun σ hσ => ?_
        rw [LinearMap.mem_ker, ← intCast_generator, hΨ,
          hψs _ (by rw [hsmall]; exact generator_mem_supported hσ),
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_zero]
      exact key hc
    have hΨd : ∀ c : Chains R (Fin N → ℝ) (N + 1), Ψ (boundary R N c) = 0 := by
      intro c
      induction c using Chains.induction with
      | z => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | unit σ b =>
        rw [map_smul, map_smul, ← intCast_generator, ← intCast_boundary, hΨ,
          show ψ (boundary ℤ N (generator σ)) = 0 from hψc _ (mem_supportedIn_univ _),
          MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.cast_zero, smul_zero]
    obtain ⟨b, ⟨y, rfl⟩, t, ht, e⟩ := Submodule.mem_sup.mp ha
    have h1 := congrArg Ψ e
    rw [map_add, hΨd, hΨB t ht, add_zero, map_smul, hΨ,
      show ψ z₀ = 1 from hψg] at h1
    have h2 : ((1 : MonoidAlgebra ℤ PUnit.{1}).coeff 1) = 1 := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    rw [h2, Int.cast_one, smul_eq_mul, mul_one] at h1
    exact h1.symm

end Ball

end Novikov.LefschetzDuality
