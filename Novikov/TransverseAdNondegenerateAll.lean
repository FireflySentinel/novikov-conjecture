module
public import Novikov.TransverseAdNondegenerate
public import Novikov.TransverseAdPointModel

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive CategoryTheory.Idempotents
  HomologicalComplex Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Classical

namespace Novikov

variable {q k n : ℕ} {Y : Type} [TopologicalSpace Y] {τ : C(Simplex n, ThomSpace q k Y)}

theorem pos_of_mem_zeroSet_of_le (hτ : IsTransverseSimplex τ) (hnk : n ≤ k)
    (x : zeroSet τ (𝟙 ⦋n⦌ₛ)) (i : Fin (n+1)) : 0 < x.1.1 i := by
  refine lt_of_le_of_ne (x.1.2.1 i) fun h0 => ?_
  cases n with
  | zero =>
    have h1 := x.1.2.2
    change ∑ j : Fin 1, x.1.1 j = 1 at h1
    rw [Fin.sum_univ_one] at h1
    rw [Fin.fin_one_eq_zero i] at h0
    exact zero_ne_one (h0.trans h1)
  | succ n =>
    obtain ⟨j, y, -⟩ := (mem_zeroEdge_iff τ (𝟙 ⦋n+1⦌ₛ) x).mp ⟨i, h0.symm⟩
    have h1 := le_of_mem_zeroSet hτ n _ y
    omega

theorem discreteTopology_zeroSet_of_le (hτ : IsTransverseSimplex τ) (hnk : n ≤ k) :
    DiscreteTopology (zeroSet τ (𝟙 ⦋n⦌ₛ)) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  have hr : n = 0+k := by
    have := le_of_mem_zeroSet hτ n (𝟙 ⦋n⦌ₛ) x
    omega
  obtain ⟨e, ε, H⟩ := exists_frameParametrization hτ (𝟙 ⦋n⦌ₛ) hr x
    (pos_of_mem_zeroSet_of_le hτ hnk x)
  have hs : e.source = {x} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨H.1, fun y hy => e.injOn hy H.1 (Subsingleton.elim _ _)⟩
  rw [← hs]
  exact e.open_source

theorem projection_zeroChain {Z : Type} [TopologicalSpace Z] [DiscreteTopology Z] (x : Z)
    (c : Chains ℤ Z 0) :
    (supportedComplex ℤ ({x}ᶜ : Set Z)).projection.f 0 c =
      (show SingularSimplex Z 0 →₀ ℤ from c) (ContinuousMap.const (Simplex 0) x) •
        (supportedComplex ℤ ({x}ᶜ : Set Z)).projection.f 0 (pointChain x) := by
  let P := (supportedComplex ℤ ({x}ᶜ : Set Z)).projection.f 0
  suffices h : ∀ d : SingularSimplex Z 0 →₀ ℤ, P d =
      d (ContinuousMap.const (Simplex 0) x) • P (pointChain x) from h c
  intro d
  induction d using Finsupp.induction_linear with
  | zero => exact (P.map_zero).trans (zero_smul ℤ _).symm
  | add a b ha hb =>
    exact (P.map_add a b).trans ((congrArg₂ (· + ·) ha hb).trans
      ((add_smul _ _ _).symm.trans (congrArg (· • P (pointChain x))
        (Finsupp.add_apply a b _).symm)))
  | single t a =>
    obtain ⟨y, rfl⟩ := exists_eq_const_of_discrete t
    have h₀ : (Finsupp.single (ContinuousMap.const (Simplex 0) y) a :
        SingularSimplex Z 0 →₀ ℤ) = a • pointChain y := (Finsupp.smul_single_one _ _).symm
    refine (congrArg P h₀).trans ((P.map_smul a (pointChain y)).trans ?_)
    by_cases h : y = x
    · subst h
      exact congrArg (· • P (pointChain y)) Finsupp.single_eq_same.symm
    · have h₁ : Finsupp.single (ContinuousMap.const (Simplex 0) y) a
          (ContinuousMap.const (Simplex 0) x) = 0 :=
        Finsupp.single_eq_of_ne fun e => h (DFunLike.congr_fun e
          (FunctionSimplex.stdSimplex.vertex 0)).symm
      have h₂ : P (pointChain y) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (Chains.generator_mem_supported fun _ => h)
      rw [h₁, zero_smul, h₂]
      exact smul_zero a

theorem mul_self_of_isOrientedZeroChain (hτ : IsTransverseSimplex τ) (hnk : n ≤ k)
    (hr : n = 0+k) (c : Chains ℤ (zeroSet τ (𝟙 ⦋n⦌ₛ)) 0)
    (hc : IsOrientedZeroChain τ (𝟙 ⦋n⦌ₛ) 0 c) (x : zeroSet τ (𝟙 ⦋n⦌ₛ)) :
    (show SingularSimplex (zeroSet τ (𝟙 ⦋n⦌ₛ)) 0 →₀ ℤ from c) (ContinuousMap.const _ x) *
      (show SingularSimplex (zeroSet τ (𝟙 ⦋n⦌ₛ)) 0 →₀ ℤ from c) (ContinuousMap.const _ x) =
        1 := by
  have := discreteTopology_zeroSet_of_le hτ hnk
  set a : ℤ := (show SingularSimplex (zeroSet τ (𝟙 ⦋n⦌ₛ)) 0 →₀ ℤ from c)
    (ContinuousMap.const _ x) with ha
  obtain ⟨e, ε, H⟩ := exists_frameParametrization hτ (𝟙 ⦋n⦌ₛ) hr x
    (pos_of_mem_zeroSet_of_le hτ hnk x)
  obtain ⟨h, heq⟩ := hc hr x e ε (pos_of_mem_zeroSet_of_le hτ hnk x) H
  obtain ⟨E, hE⟩ := exists_chartLocalClass_generator 0 e x H.1
  rw [chartLocalClass_zero] at heq hE
  set P := (supportedComplex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).projection.f 0 with hP
  let g := (Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).cycleClass (P (pointChain x))
    (Complex.mem_cycles_zero _ _)
  have h₁ : P ((orientationSign 0 * (ε : ℤ)) • c) =
      (orientationSign 0 * (ε : ℤ) * a) • P (pointChain x) := by
    refine (map_zsmul _ _ _).trans ?_
    rw [mul_smul (orientationSign 0 * (ε : ℤ)) a]
    exact congrArg _ (projection_zeroChain x c)
  have h₂ : (Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).cycleClass
      (P ((orientationSign 0 * (ε : ℤ)) • c)) h = (orientationSign 0 * (ε : ℤ) * a) • g := by
    change (Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).quotientMap 0 ⟨_, _⟩ =
      (orientationSign 0 * (ε : ℤ) * a) •
        (Relative.complex ℤ ({x}ᶜ : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)))).quotientMap 0 ⟨_, _⟩
    rw [← map_zsmul]
    exact congrArg _ (Subtype.ext h₁)
  have h₃ : E ((orientationSign 0 * (ε : ℤ) * a) • g) = 1 :=
    (congrArg E (h₂.symm.trans heq)).trans hE
  rw [map_zsmul, smul_eq_mul] at h₃
  refine Int.isUnit_mul_self (isUnit_iff_exists_inv.mpr
    ⟨orientationSign 0 * (ε : ℤ) * E g, ?_⟩)
  linear_combination h₃

theorem boundarySieve_not_mem_of_le (hτ : IsTransverseSimplex τ) (hnk : n ≤ k) (p : ℕ)
    (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))) : ¬ (boundarySieve τ).mem p σ := by
  rintro ⟨x, -, hx⟩
  have hns : ¬ Function.Surjective (SemiSimplexCategory.homEquiv x.val.face.hom) := fun hs => by
    have h₁ := Fintype.card_le_of_surjective _ hs
    rw [Fintype.card_fin, Fintype.card_fin] at h₁
    exact absurd x.property (not_lt.mpr (Nat.le_of_succ_le_succ h₁))
  obtain ⟨b, hb⟩ := not_forall.mp hns
  exact (pos_of_mem_zeroSet_of_le hτ hnk (σ (FunctionSimplex.stdSimplex.vertex 0)) b).ne'
    (hx (Set.mem_range_self _) b fun i hi => hb ⟨i, hi⟩)

theorem boundaryNondegeneracy_of_le (hnk : n ≤ k) : BoundaryNondegeneracy q k n Y := by
  intro τ hτ T vt hv hcm _ hT0 z _ hzor _ _ B _ hB0 g hg Φ hΦ sq s hs
  have := discreteTopology_zeroSet_of_le hτ hnk
  have : Finite (zeroSet τ (𝟙 ⦋n⦌ₛ)) := finite_of_compact_of_discrete
  let f := zeroLabel τ (𝟙 ⦋n⦌ₛ)
  let V : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := ∅
  have hVe : IsEmpty V := Set.isEmpty_coe_sort.mpr rfl
  have hQe := boundarySieve_not_mem_of_le hτ hnk
  have hQ : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))), (boundarySieve τ).mem p σ →
      ∀ a, σ a ∈ V := fun p σ h => (hQe p σ h).elim
  have : IsIso (sieveToSubspace f V (boundarySieve τ) hQ) := by
    have h₁ (p : ℕ) : IsZero ((sieveChains f (boundarySieve τ)).X p) :=
      (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun σ => (hQe p σ.1 σ.2).elim)
    have h₂ (p : ℕ) : IsZero ((coverChains (f.comp (subspaceVal V))).X p) :=
      (IsZero.iff_id_eq_zero _).mpr (Sigma.hom_ext _ _ fun σ =>
        (hVe.false (σ (FunctionSimplex.stdSimplex.vertex 0))).elim)
    exact ⟨⟨0, HomologicalComplex.hom_ext _ _ fun p => (h₁ p).eq_of_src _ _,
      HomologicalComplex.hom_ext _ _ fun p => (h₂ p).eq_of_src _ _⟩⟩
  let π : C(V, V) := ContinuousMap.id V
  have hW : ∀ (p : ℕ) (σ : C(Simplex p, V)),
      (boundarySieve τ).mem p (((subspaceVal V).comp π).comp σ) := fun p σ =>
    (hVe.false (σ (FunctionSimplex.stdSimplex.vertex 0))).elim
  have hB₀ (i : ℤ) : IsZero ((pointComplex (f.comp (subspaceVal V))).X i) :=
    isZero_pointComplex_X_of_isEmpty _ i
  have pair₀ : VertexPair f (subspaceVal V) (pointComplex f) (pointVertex f)
      (pointComplex (f.comp (subspaceVal V))) (pointVertex (f.comp (subspaceVal V))) 0 :=
    { chain := isVertexChain_pointVertex f
      boundaryChain := isVertexChain_pointVertex _
      split := fun i => ⟨⟨{ retraction := 0, id := (hB₀ i).eq_of_src _ _ }⟩⟩
      compatible := fun p σ =>
        (hVe.false (σ (FunctionSimplex.stdSimplex.vertex 0))).elim }
  obtain ⟨pair, hiff⟩ := isNondegeneratePair_iff_of_coverModels f V (boundarySieve τ) hQ
    π hW T vt hv hcm hT0 B hB0 g hg Φ sq
    (pointComplex f) (pointVertex f) (pointComplex (f.comp (subspaceVal V)))
    (pointVertex (f.comp (subspaceVal V))) 0 pair₀ (isCoverModel_pointVertex f)
    (isCoverModel_pointVertex _) (fun j hj => isZero_pointComplex_X f j hj.ne)
    (fun j _ => hB₀ j)
  let y : ∀ p, Chains ℤ V p := fun _ => 0
  have hm : ∀ p : ℕ, (p : ℤ) ≠ ((n : ℤ)-k)-1 := fun p => by omega
  have hz₁ : ∀ p : ℕ, (p : ℤ) = ((n : ℤ)-k)-1 → boundary ℤ p (z (p+1)) =
      push ℤ ((subspaceVal V).comp π) p (y p) := fun p hp => (hm p hp).elim
  have hz₂ : ∀ p : ℕ, (p : ℤ) = ((n : ℤ)-k)-1 → boundary ℤ p (z (p+1)) =
      push ℤ (subspaceVal V) p (push ℤ π p (y p)) := fun p hp => (hm p hp).elim
  have h₀ : IsNondegeneratePair pair₀ ((n : ℤ)-k) z (fun p => push ℤ π p (y p)) hz₂ := by
    refine nondegenerate_pointStructure f hB₀ 0 _ _ z rfl ?_ fun hm0 x => ?_
    · by_cases h : n = k
      · exact Or.inl (by omega)
      · refine Or.inr ⟨fun x => ?_⟩
        have := le_of_mem_zeroSet hτ n (𝟙 ⦋n⦌ₛ) x
        omega
    · exact mul_self_of_isOrientedZeroChain hτ hnk (by omega) (z 0) (hzor 0) x
  have hpair : IsNondegeneratePair pair ((n : ℤ)-k) z y hz₁ :=
    (hiff ((n : ℤ)-k) z y hz₁ hz₂).mpr h₀
  let vs := vertexStructure pair ((n : ℤ)-k) z y hz₁
  have hlead : s.leading = vs.leading := hs
  have hbd : s.boundaryStructure.leading = vs.boundaryStructure.leading := by
    refine pushPairing_injective_of_split g hg _ ?_
    exact s.leadingBoundary.symm.trans
      ((congrArg (AdditiveAdjoint.pairingBoundary (pathMatrixAdjoint Y) T _) hlead).trans
        vs.leadingBoundary)
  refine (AdditiveAdjoint.relativeSymmetricNondegenerate_iff_of_boundary (pathMatrixAdjoint Y)
    vs s 0 ?_ ?_).mp hpair
  · rw [map_zero, add_zero]
    exact hbd
  · rw [map_zero, add_zero]
    exact hlead

theorem boundaryNondegeneracy
    (hY : ∃ (G : Type) (_ : Group G) (ψ : C(RealizationModel (groupNerve G), Y))
      (c : C(Y, RealizationModel (groupNerve G))), (ψ.comp c).Homotopic (ContinuousMap.id Y)) :
    BoundaryNondegeneracy q k n Y := by
  by_cases hnk : n ≤ k
  · exact boundaryNondegeneracy_of_le hnk
  obtain ⟨e, rfl⟩ : ∃ e, n = e+k+1 := ⟨n-k-1, by omega⟩
  obtain ⟨G, _, ψ, c, hc⟩ := hY
  intro τ hτ T vt hv hcm _ hT0 z _ hzor _ hfc B _ hB0 g hg Φ hΦ sq s
  obtain ⟨zf, hzf, hz⟩ := hfc
  have hm : ((e+k+1 : ℕ) : ℤ)-k = ((e+1 : ℕ) : ℤ) := by
    push_cast
    ring
  revert s
  rw [hm]
  intro s hs
  exact exists_collaredNondegenerate e hτ ψ c hc zf hzf z hzor hz T vt hv hcm hT0 B hB0 g hg Φ
    sq s hs

end Novikov

end
