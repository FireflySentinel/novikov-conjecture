module

public import Novikov.WallSurgery.Odd.TrackSqueeze
public import Novikov.WallSurgery.Odd.TrackDeriv
public import Novikov.WallSurgery.Odd.TrackGood
public import Novikov.WallSurgery.Even.CoverEquivalence

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)
open Novikov.SmoothCobordism.Whitney (Ambient nonempty_ambient)

universe u v

section Tube

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  [T2Space M] [SecondCountableTopology M] {k : ℕ}
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] [IsManifold (manifoldModel (2 * k + 1)) ∞ M]
  {U : UniversalCover π Y} {φ : C(M, Y)}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "S₁" => HandleSphere (k + 1)

local notation "J" => manifoldModel (2 * k + 1)

local notation "T₁" => Normal.tubeModel (k + 1) k

local notation "V" => Fin (2 * k + 1) → ℝ

theorem exists_smooth_tube (G : C(I × (S₁ × F₁), Cover U φ))
    (hd : ∀ t, IsLocalDiffeomorph T₁ J ∞ fun p => (G (t, p)).1.1)
    (hc : Continuous fun q : I × TangentBundle T₁ (S₁ × F₁) =>
      tangentMap T₁ J (fun p => (G (q.1, p)).1.1) q.2) :
    ∃ K : C(ℝ × (S₁ × F₁), Cover U φ),
      ContMDiff (𝓘(ℝ).prod T₁) J ∞ (fun q => (K q).1.1) ∧
      (∀ t, IsLocalDiffeomorph T₁ J ∞ fun p => (K (t, p)).1.1) ∧
      (∀ p, K (0, p) = G (0, p)) ∧ ∀ p, K (1, p) = G (1, p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hint : ∀ s p, (J).IsInteriorPoint (G (s, p)).1.1 := fun s p =>
    ((hd s p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  let Gm : I → S₁ × F₁ → ManifoldInterior J M := fun s p =>
    ManifoldInterior.mk (G (s, p)).1.1 (hint s p)
  have hGm : ∀ s, ContMDiff T₁ 𝓘(ℝ, V) ∞ (Gm s) := fun s p =>
    ManifoldInterior.contMDiffAt_iff_val.mpr ((hd s).contMDiff p)
  have : Nonempty (ManifoldInterior J M) := ⟨Gm 0 (basePoint k, 0)⟩
  obtain ⟨A⟩ := nonempty_ambient V (ManifoldInterior J M)
  let H : I → S₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun s p => A.e (Gm s p)
  have hH : ∀ s, ContMDiff T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (H s) := fun s =>
    A.contMDiff.comp (hGm s)
  let R : F₁ × F₁ → S₁ × F₁ := fun q => (sphereRetract k q.1, q.2)
  set Ω : Set (F₁ × F₁) := {q | q.1 ≠ 0} with hΩ
  have hΩo : IsOpen Ω := isOpen_ne_fun continuous_fst continuous_const
  have hR : ∀ q ∈ Ω, ContMDiffAt 𝓘(ℝ, F₁ × F₁) T₁ ∞ R q := fun q hq => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ((contMDiffAt_sphereRetract hq).comp q contMDiffAt_fst).prodMk contMDiffAt_snd
  let Ht : I → F₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun s q => H s (R q)
  have hHt : ∀ s, ∀ q ∈ Ω, ContDiffAt ℝ ∞ (Ht s) q := fun s q hq =>
    contMDiffAt_iff_contDiffAt.1 ((hH s _).comp q (hR q hq))
  let D : I → F₁ × F₁ → (F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin A.N) := fun s q =>
    fderiv ℝ (Ht s) q
  set eInv := (ManifoldInterior.isOpenEmbedding_val.toOpenPartialHomeomorph
    (ManifoldInterior.val : ManifoldInterior J M → M)).symm with heInv
  let ge : M → EuclideanSpace ℝ (Fin A.N) := fun x => A.e (eInv x)
  have hint_open : IsOpen ((J).interior M) := ModelWithCorners.isOpen_interior (n := ∞) (by simp)
  have hge : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ ge ((J).interior M) :=
    A.contMDiff.comp_contMDiffOn ManifoldInterior.contMDiffOn_symm_val
  have hge' : ∀ s p, H s p = ge (G (s, p)).1.1 := fun s p => by
    change A.e (Gm s p) = A.e (eInv (Gm s p).val)
    rw [show eInv (Gm s p).val = Gm s p from
      ManifoldInterior.isOpenEmbedding_val.toOpenPartialHomeomorph_left_inv
        (ManifoldInterior.val : ManifoldInterior J M → M)]
  have hD : ContinuousOn (fun w : I × (F₁ × F₁) => D w.1 w.2) (univ ×ˢ Ω) := by
    have h := continuousOn_fderiv_comp_family
      (fun s p => (G (s, p)).1.1) (fun s => (hd s).contMDiff.of_le (by simp)) hc ge hint_open
      (hge.of_le (by simp)) hint R hΩo
      (fun q hq => ((hR q hq).of_le (by simp)).contMDiffWithinAt)
    refine h.congr fun w _ => ?_
    change fderiv ℝ (Ht w.1) w.2 = _
    rw [show Ht w.1 = ge ∘ (fun p => (G (w.1, p)).1.1) ∘ R from funext fun q => hge' w.1 (R q)]
  set W : Set (EuclideanSpace ℝ (Fin A.N)) := interior {w | ContMDiffAt
    𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) ∞ A.retract w} with hW
  have hWe : ∀ x, A.e x ∈ W := fun x => mem_interior_iff_mem_nhds.2 (A.contMDiffAt_retract x)
  have hret : ∀ w ∈ W, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, V) ∞ A.retract w :=
    fun w hw => (interior_subset hw : _)
  let Φ : EuclideanSpace ℝ (Fin A.N) → EuclideanSpace ℝ (Fin A.N) := fun w => A.e (A.retract w)
  have hΦ : ContDiffOn ℝ ∞ Φ W := fun w hw =>
    (contMDiffAt_iff_contDiffAt.1 (A.contMDiff.contMDiffAt.comp w (hret w hw))).contDiffWithinAt
  have hΦd : ContinuousOn (fderiv ℝ Φ) W :=
    hΦ.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)
  let Ξ : EuclideanSpace ℝ (Fin A.N) × ((F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) × F₁ →
      (F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin A.N) × ℝ := fun x =>
    ((fderiv ℝ Φ x.1).comp x.2.1).prod ((innerSL ℝ x.2.2).comp (ContinuousLinearMap.fst ℝ F₁ F₁))
  set Good : Set (EuclideanSpace ℝ (Fin A.N) × ((F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) × F₁) :=
    {x | x.1 ∈ W ∧ Injective (Ξ x)} with hGood
  have hGoodo : IsOpen Good := by
    have hΞ : ContinuousOn Ξ (W ×ˢ univ) := by
      have h₁ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin A.N) ×
          ((F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) × F₁ => (fderiv ℝ Φ x.1).comp x.2.1)
          (W ×ˢ univ) :=
        (hΦd.comp continuousOn_fst fun x hx => hx.1).clm_comp
          (continuousOn_fst.comp continuousOn_snd fun _ _ => mem_univ _)
      have h₂ : Continuous fun x : EuclideanSpace ℝ (Fin A.N) ×
          ((F₁ × F₁) →L[ℝ] EuclideanSpace ℝ (Fin A.N)) × F₁ =>
          (innerSL ℝ x.2.2).comp (ContinuousLinearMap.fst ℝ F₁ F₁) :=
        ((innerSL ℝ).continuous.comp (continuous_snd.comp continuous_snd)).clm_comp
          continuous_const
      exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn
        (h₁.prodMk h₂.continuousOn)
    have h := hΞ.isOpen_inter_preimage (isOpen_interior.prod isOpen_univ)
      (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := F₁ × F₁)
        (F := EuclideanSpace ℝ (Fin A.N) × ℝ))
    have e : Good = W ×ˢ univ ∩ Ξ ⁻¹' {f | Injective f} := by
      ext x
      simp [hGood]
    rwa [e]
  have hGmi : ∀ s p, Injective (mfderiv T₁ 𝓘(ℝ, V) (Gm s) p) := fun s p => by
    have h₇ : (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] V from
        mfderiv T₁ 𝓘(ℝ, V) (Gm s) p) = mfderiv T₁ J (fun p => (G (s, p)).1.1) p :=
      ManifoldInterior.mfderiv_eq_val (K := T₁) (Gm s) p
    have hG : Injective (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] V from
        mfderiv T₁ J (fun p => (G (s, p)).1.1) p) := by
      change Injective (mfderiv T₁ J (fun p => (G (s, p)).1.1) p)
      rw [← (hd s).mfderivToContinuousLinearEquiv_coe (by simp) p]
      exact ((hd s).mfderivToContinuousLinearEquiv (by simp) p).injective
    intro a b hab
    exact hG ((DFunLike.congr_fun h₇ a).symm.trans (hab.trans (DFunLike.congr_fun h₇ b)))
  have hexact : ∀ s, ∀ q ∈ Ω, ‖q.1‖ = 1 → (Ht s q, D s q, q.1) ∈ Good := fun s q _ hq1 =>
    ⟨hWe _, injective_tubeData A (hGm s) (hGmi s) (fun x =>
      (hΦ.contDiffAt (isOpen_interior.mem_nhds (hWe x))).differentiableAt (by simp)) hq1⟩
  set B : Set (F₁ × F₁) := sphere (0 : F₁) 1 ×ˢ closedBall (0 : F₁) 2 with hB
  have hBc : IsCompact B := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  have hBΩ : B ⊆ Ω := fun q hq => norm_ne_zero_iff.1
    (by rw [mem_sphere_zero_iff_norm.1 hq.1]; exact one_ne_zero)
  have hBc' : IsCompact ((univ : Set I) ×ˢ B) := isCompact_univ.prod hBc
  have hHtc : ContinuousOn (fun w : I × (F₁ × F₁) => Ht w.1 w.2) (univ ×ˢ Ω) := by
    have hRc : ContinuousOn (fun w : I × (F₁ × F₁) => R w.2) (univ ×ˢ Ω) := fun w hw =>
      ((hR w.2 hw.2).continuousAt.comp continuousAt_snd).continuousWithinAt
    have hGc : Continuous fun w : I × (S₁ × F₁) => H w.1 w.2 := by
      have h₁ : Continuous fun w : I × (S₁ × F₁) => Gm w.1 w.2 :=
        Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp G.continuous)) _
      exact A.contMDiff.continuous.comp h₁
    exact hGc.comp_continuousOn (continuousOn_fst.prodMk hRc)
  have hdata : ContinuousOn (fun w : I × (F₁ × F₁) => (Ht w.1 w.2, D w.1 w.2, w.2.1))
      (univ ×ˢ B) :=
    (hHtc.mono (prod_mono_right hBΩ)).prodMk ((hD.mono (prod_mono_right hBΩ)).prodMk
      (continuous_fst.comp continuous_snd).continuousOn)
  obtain ⟨ε, hε, hthick⟩ := (hBc'.image_of_continuousOn hdata).exists_thickening_subset_open
    hGoodo (by
      rintro _ ⟨w, hw, rfl⟩
      exact hexact _ _ (hBΩ hw.2) (mem_sphere_zero_iff_norm.1 hw.2.1))
  have huc := hBc'.uniformContinuousOn_of_continuous (hdata.fst.prodMk (hdata.snd.fst))
  obtain ⟨η, hη, huc'⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  set N := n + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hNη : (1 : ℝ) / N < η := by
    rw [hN]
    push_cast
    exact hn
  let node : ℕ → I := fun j => projIcc 0 1 zero_le_one ((j : ℝ) / N)
  let θ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  let μ : ℝ → ℝ := fun t => Real.smoothTransition (16 * t - 2) * Real.smoothTransition (14 - 16 * t)
  have hθ₀ : ∀ t, 0 ≤ θ t := fun t => Real.smoothTransition.nonneg _
  have hθ₁ : ∀ t, θ t ≤ 1 := fun t => Real.smoothTransition.le_one _
  have hμ₀ : ∀ t, 0 ≤ μ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hμ₁ : ∀ t, μ t ≤ 1 := fun t => by
    have h₁ := Real.smoothTransition.le_one (16 * t - 2)
    have h₂ := Real.smoothTransition.le_one (14 - 16 * t)
    have h₃ := Real.smoothTransition.nonneg (16 * t - 2)
    have h₄ := Real.smoothTransition.nonneg (14 - 16 * t)
    change Real.smoothTransition (16 * t - 2) * Real.smoothTransition (14 - 16 * t) ≤ 1
    nlinarith
  let s₀ : ℝ → I := fun t => projIcc 0 1 zero_le_one (θ t)
  have hθc : Continuous θ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hs₀c : Continuous s₀ := continuous_projIcc.comp hθc
  let Sm : ℝ → S₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun t p =>
    ∑ j ∈ Finset.range (N + 1), hatWeight N j (θ t) • H (node j) p
  let Sq : ℝ → F₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun t q =>
    ∑ j ∈ Finset.range (N + 1), hatWeight N j (θ t) • Ht (node j) q
  let P : ℝ × (S₁ × F₁) → S₁ × F₁ := fun x => (x.2.1, squeeze (μ x.1) x.2.2)
  have hnode : ∀ t, ∀ j ≤ N, |(N : ℝ) * θ t - j| < 1 → dist (node j) (s₀ t) < η := by
    intro t j hj h
    have hj1 : (j : ℝ) / N ≤ 1 := by
      rw [div_le_one hN0]
      exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j / N := by positivity
    have e₁ : ((node j : I) : ℝ) = j / N := by
      change ((projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / N) : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one ⟨hj0, hj1⟩]
    have e₂ : ((s₀ t : I) : ℝ) = θ t := by
      change ((projIcc (0 : ℝ) 1 zero_le_one (θ t) : I) : ℝ) = _
      rw [projIcc_of_mem zero_le_one ⟨hθ₀ t, hθ₁ t⟩]
    change dist ((node j : I) : ℝ) (s₀ t : ℝ) < η
    rw [e₁, e₂, Real.dist_eq]
    refine lt_trans ?_ hNη
    have e₃ : (j : ℝ) / N - θ t = -((N : ℝ) * θ t - j) / N := by
      field_simp
      ring
    rw [e₃, abs_div, abs_neg, abs_of_pos hN0]
    exact (div_lt_div_iff_of_pos_right hN0).2 h
  have hclose : ∀ t, ∀ q ∈ B, (Sq t q, fderiv ℝ (Sq t) q, q.1) ∈ Good := by
    intro t q hq
    refine hthick (Metric.mem_thickening_iff.2
      ⟨(Ht (s₀ t) q, D (s₀ t) q, q.1), ⟨(s₀ t, q), ⟨mem_univ _, hq⟩, rfl⟩, ?_⟩)
    have hnear : ∀ j ≤ N, |(N : ℝ) * θ t - j| < 1 →
        ‖Ht (node j) q - Ht (s₀ t) q‖ ≤ ε / 2 ∧ ‖D (node j) q - D (s₀ t) q‖ ≤ ε / 2 := by
      intro j hj h
      have h' := huc' (node j, q) ⟨mem_univ _, hq⟩ (s₀ t, q) ⟨mem_univ _, hq⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hnode t j hj h)
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at h'
      exact ⟨h'.1.le, h'.2.le⟩
    have hsum := norm_sum_hatWeight_sub_lt (n := N) (hθ₀ t) (hθ₁ t) (fun j => Ht (node j) q)
      (Ht (s₀ t) q) (ε := ε / 2) fun j hj h => (hnear j hj h).1
    have hsumD := norm_sum_hatWeight_sub_lt (n := N) (hθ₀ t) (hθ₁ t) (fun j => D (node j) q)
      (D (s₀ t) q) (ε := ε / 2) fun j hj h => (hnear j hj h).2
    have hder : fderiv ℝ (Sq t) q =
        ∑ j ∈ Finset.range (N + 1), hatWeight N j (θ t) • D (node j) q := by
      have h₁ : ∀ j ∈ Finset.range (N + 1),
          DifferentiableAt ℝ (fun x => hatWeight N j (θ t) • Ht (node j) x) q := fun j _ =>
        ((hHt _ q (hBΩ hq)).differentiableAt (by simp)).fun_const_smul _
      rw [show Sq t = fun x => ∑ j ∈ Finset.range (N + 1),
        hatWeight N j (θ t) • Ht (node j) x from rfl, fderiv_fun_sum h₁]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact fderiv_fun_const_smul ((hHt _ q (hBΩ hq)).differentiableAt (by simp)) _
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm, hder]
    exact max_lt (lt_of_le_of_lt hsum (half_lt_self hε))
      (max_lt (lt_of_le_of_lt hsumD (half_lt_self hε)) hε)
  have hcases : ∀ t : ℝ, t < 1 / 4 ∨ 3 / 4 < t ∨ (3 / 16 < t ∧ t < 13 / 16) := by
    intro t
    by_cases h₁ : t < 1 / 4
    · exact Or.inl h₁
    by_cases h₂ : 3 / 4 < t
    · exact Or.inr (Or.inl h₂)
    exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  have hθlow : ∀ t ≤ 1 / 4, θ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθhigh : ∀ t, 3 / 4 ≤ t → θ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hμone : ∀ t, 3 / 16 ≤ t → t ≤ 13 / 16 → μ t = 1 := fun t h₁ h₂ => by
    change Real.smoothTransition (16 * t - 2) * Real.smoothTransition (14 - 16 * t) = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hflat : ∀ t p, θ t = 0 ∨ θ t = 1 → Sm t p = H (s₀ t) p := by
    intro t p h
    have key : ∀ (j₀ : ℕ), j₀ ≤ N → (N : ℝ) * θ t = j₀ → node j₀ = s₀ t →
        Sm t p = H (s₀ t) p := by
      intro j₀ hj hx hnj
      rw [← hnj]
      exact sum_hatWeight_smul_of_end N (fun j => H (node j) p) j₀ hj hx
    rcases h with h | h
    · refine key 0 (Nat.zero_le _) (by rw [h, mul_zero, Nat.cast_zero]) ?_
      change projIcc (0 : ℝ) 1 zero_le_one (((0 : ℕ) : ℝ) / N) = projIcc 0 1 zero_le_one (θ t)
      rw [h, Nat.cast_zero, zero_div]
    · refine key N le_rfl (by rw [h, mul_one]) ?_
      change projIcc (0 : ℝ) 1 zero_le_one ((N : ℝ) / N) = projIcc 0 1 zero_le_one (θ t)
      rw [h, div_self hN0.ne']
  have hPB : ∀ t, 3 / 16 < t → t < 13 / 16 → ∀ p : S₁ × F₁,
      (((P (t, p)).1 : F₁), (P (t, p)).2) ∈ B := by
    intro t h₁ h₂ p
    refine ⟨p.1.2, mem_closedBall_zero_iff.2 ?_⟩
    change ‖squeeze (μ t) p.2‖ ≤ 2
    rw [hμone t h₁.le h₂.le, squeeze_one]
    exact norm_fibreStretch_le _
  have hSmSq : ∀ t (p : S₁ × F₁), Sm t p = Sq t ((p.1 : F₁), p.2) := fun t p => by
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = _ • H (node j) (sphereRetract k (p.1 : F₁), p.2)
    rw [sphereRetract_coe]
  have hμs : ContDiff ℝ ∞ μ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub
        (contDiff_const.mul contDiff_id)))
  have hθs : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hPs : ContMDiff (𝓘(ℝ).prod T₁) T₁ ∞ P := by
    refine (contMDiff_fst.comp contMDiff_snd).prodMk fun x => ?_
    have h₁ : ContMDiffAt (𝓘(ℝ).prod T₁) 𝓘(ℝ, ℝ × F₁) ∞ (fun y => (μ y.1, y.2.2)) x := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (hμs.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk
        (contMDiff_snd.comp contMDiff_snd).contMDiffAt
    have h₂ : ContMDiffAt 𝓘(ℝ, ℝ × F₁) 𝓘(ℝ, F₁) ∞ (fun q : ℝ × F₁ => squeeze q.1 q.2)
        (μ x.1, x.2.2) :=
      contMDiffAt_iff_contDiffAt.2 (contDiffAt_squeeze (hμ₀ x.1) (hμ₁ x.1) x.2.2)
    exact h₂.comp (f := fun y : ℝ × (S₁ × F₁) => (μ y.1, y.2.2)) x h₁
  let Km : ℝ × (S₁ × F₁) → ManifoldInterior J M := fun x => A.retract (Sm x.1 (P x))
  have hflatK : ∀ x : ℝ × (S₁ × F₁), θ x.1 = 0 ∨ θ x.1 = 1 → Km x = Gm (s₀ x.1) (P x) := by
    intro x h
    change A.retract (Sm x.1 (P x)) = _
    rw [hflat x.1 (P x) h]
    exact A.retract_e _
  have hSmW : ∀ x : ℝ × (S₁ × F₁), 3 / 16 < x.1 → x.1 < 13 / 16 → Sm x.1 (P x) ∈ W := by
    intro x h₁ h₂
    rw [hSmSq]
    exact (hclose x.1 _ (hPB x.1 h₁ h₂ x.2)).1
  have hSmP : ContMDiff (𝓘(ℝ).prod T₁) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      fun x => Sm x.1 (P x) := by
    have h₁ : ∀ j ∈ Finset.range (N + 1),
        ContMDiff (𝓘(ℝ).prod T₁) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
          fun x => hatWeight N j (θ x.1) • H (node j) (P x) := fun j _ =>
      (((contDiff_hatWeight N j).comp hθs).contMDiff.comp contMDiff_fst).smul
        ((hH (node j)).comp hPs)
    exact contMDiff_finsetSum h₁
  have hnhds : ∀ x : ℝ × (S₁ × F₁), x.1 < 1 / 4 ∨ 3 / 4 < x.1 →
      ∃ s : I, ∀ᶠ y in 𝓝 x, Km y = Gm s (P y) := by
    intro x h
    rcases h with h | h
    · refine ⟨0, ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with y hy
      have h0 := hθlow y.1 (le_of_lt hy)
      rw [hflatK y (Or.inl h0)]
      congr 1
      change projIcc (0 : ℝ) 1 zero_le_one (θ y.1) = 0
      rw [h0, projIcc_left]
      rfl
    · refine ⟨1, ?_⟩
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with y hy
      have h0 := hθhigh y.1 (le_of_lt hy)
      rw [hflatK y (Or.inr h0)]
      congr 1
      change projIcc (0 : ℝ) 1 zero_le_one (θ y.1) = 1
      rw [h0, projIcc_right]
      rfl
  have hKm : ContMDiff (𝓘(ℝ).prod T₁) 𝓘(ℝ, V) ∞ Km := by
    intro x
    rcases hcases x.1 with h | h | h
    · obtain ⟨s, hs⟩ := hnhds x (Or.inl h)
      exact (((hGm s).comp hPs) x).congr_of_eventuallyEq hs
    · obtain ⟨s, hs⟩ := hnhds x (Or.inr h)
      exact (((hGm s).comp hPs) x).congr_of_eventuallyEq hs
    · exact (hret _ (hSmW x h.1 h.2)).comp x (hSmP x)
  have hKs : ContMDiff (𝓘(ℝ).prod T₁) J ∞ fun x => (Km x).val :=
    ManifoldInterior.contMDiff_val.comp hKm
  have hslice : ∀ t : ℝ, ContMDiff T₁ (𝓘(ℝ).prod T₁) ∞ fun p : S₁ × F₁ => (t, p) := fun t =>
    contMDiff_const.prodMk contMDiff_id
  have hinj : ∀ t p, Injective (mfderiv T₁ J (fun p => (Km (t, p)).val) p) := by
    intro t p
    have hPt : ContMDiff T₁ T₁ ∞ fun p => P (t, p) := hPs.comp (hslice t)
    have hPi : Injective (mfderiv T₁ T₁ (fun p => P (t, p)) p) := by
      have h₁ : ContDiffAt ℝ ∞ (squeeze (F := F₁) (μ t)) p.2 :=
        (contDiffAt_squeeze (hμ₀ t) (hμ₁ t) p.2).comp p.2
          (contDiffAt_const.prodMk contDiffAt_id)
      have hq2 : MDifferentiableAt 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) (squeeze (F := F₁) (μ t)) p.2 :=
        (h₁.differentiableAt (by simp)).mdifferentiableAt
      have hid : HasMFDerivAt (𝓡 (k + 1 - 1)) (𝓡 (k + 1 - 1)) (id : S₁ → S₁) p.1
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1 - 1)))) := hasMFDerivAt_id p.1
      have h₂ := HasMFDerivAt.prodMap (p := p) hid hq2.hasMFDerivAt
      have h₄ := h₂.mfderiv
      rw [mfderiv_id] at h₄
      intro a b hab
      have h₅ := (DFunLike.congr_fun h₄ a).symm.trans (hab.trans (DFunLike.congr_fun h₄ b))
      refine Prod.ext (congrArg Prod.fst h₅ :) ?_
      have h₆ : fderiv ℝ (squeeze (F := F₁) (μ t)) p.2
          (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ from a).2 =
          fderiv ℝ (squeeze (F := F₁) (μ t)) p.2
          (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ from b).2 := by
        have h₇ := congrArg Prod.snd h₅
        change (show F₁ →L[ℝ] F₁ from mfderiv 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) (squeeze (F := F₁) (μ t)) p.2)
          (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ from a).2 =
          (show F₁ →L[ℝ] F₁ from mfderiv 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) (squeeze (F := F₁) (μ t)) p.2)
          (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ from b).2 at h₇
        rwa [mfderiv_eq_fderiv] at h₇
      exact injective_fderiv_squeeze (hμ₀ t) (hμ₁ t) p.2 h₆
    rcases hcases t with h | h | h
    all_goals try
      (have h' : t < 1 / 4 ∨ 3 / 4 < t := by first | exact Or.inl h | exact Or.inr h
       obtain ⟨s, hs⟩ := hnhds (t, p) h'
       have e : (fun p => (Km (t, p)).val) =ᶠ[𝓝 p] (fun p => (G (s, p)).1.1) ∘ fun p => P (t, p) := by
         have hcont : Continuous fun p : S₁ × F₁ => (t, p) := continuous_const.prodMk continuous_id
         filter_upwards [hcont.continuousAt.eventually hs] with y hy
         exact congrArg ManifoldInterior.val hy
       rw [e.mfderiv_eq, mfderiv_comp p ((hd s).contMDiff.mdifferentiableAt (by simp))
         (hPt.mdifferentiableAt (by simp))]
       have hG : Injective (mfderiv T₁ J (fun p => (G (s, p)).1.1) (P (t, p))) := by
         rw [← (hd s).mfderivToContinuousLinearEquiv_coe (by simp) (P (t, p))]
         exact ((hd s).mfderivToContinuousLinearEquiv (by simp) (P (t, p))).injective
       exact hG.comp hPi)
    have hZ := hclose t _ (hPB t h.1 h.2 p)
    set q : F₁ × F₁ := (((P (t, p)).1 : F₁), (P (t, p)).2) with hq
    have hqΩ : q ∈ Ω := hBΩ (hPB t h.1 h.2 p)
    have hSqd : DifferentiableAt ℝ (Sq t) q := by
      have h₁ : ∀ j ∈ Finset.range (N + 1),
          DifferentiableAt ℝ (fun x => hatWeight N j (θ t) • Ht (node j) x) q := fun j _ =>
        ((hHt _ q hqΩ).differentiableAt (by simp)).fun_const_smul _
      exact DifferentiableAt.fun_sum h₁
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1 - 1 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hΦat : DifferentiableAt ℝ Φ (Sq t q) := by
      rw [← show Sm t (P (t, p)) = Sq t q from hSmSq t (P (t, p))]
      exact (hΦ.contDiffAt (isOpen_interior.mem_nhds (hSmW (t, p) h.1 h.2))).differentiableAt
        (by simp)
    set g₀ : S₁ × F₁ → EuclideanSpace ℝ (Fin A.N) := fun x => Φ (Sq t ((x.1 : F₁), x.2)) with hg₀
    have hgi : Injective (mfderiv T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) g₀ (P (t, p))) :=
      injective_mfderiv_of_tubeData (Sq := Sq t) (Φ := Φ) (x := (P (t, p)).1)
        (b := (P (t, p)).2) hSqd hΦat hZ.2
    have hE₀ : ContMDiff T₁ 𝓘(ℝ, F₁ × F₁) ∞ fun x : S₁ × F₁ => ((x.1 : F₁), x.2) :=
      (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd
    have h₃ : MDifferentiableAt 𝓘(ℝ, F₁ × F₁) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (Φ ∘ Sq t) q :=
      (hΦat.comp q hSqd).mdifferentiableAt
    have hgd : MDifferentiableAt T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) g₀ (P (t, p)) :=
      h₃.comp (f := fun x : S₁ × F₁ => ((x.1 : F₁), x.2)) (P (t, p))
        (hE₀.mdifferentiableAt (by simp))
    have hKd : MDifferentiableAt T₁ 𝓘(ℝ, V) (fun p => Km (t, p)) p :=
      (hKm.comp (hslice t)).mdifferentiableAt (by simp)
    have hAe := mfderiv_comp p (g := A.e) (f := fun p => Km (t, p))
      (A.contMDiff.mdifferentiableAt (by simp)) hKd
    have hfac : (A.e ∘ fun p => Km (t, p)) = g₀ ∘ fun p => P (t, p) := funext fun x => by
      change A.e (A.retract (Sm t (P (t, x)))) = Φ (Sq t _)
      rw [hSmSq]
    have hgP := mfderiv_comp p (g := g₀) (f := fun p => P (t, p)) hgd
      (hPt.mdifferentiableAt (by simp))
    have hval : (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] V from
          mfderiv T₁ 𝓘(ℝ, V) (fun p => Km (t, p)) p) =
        mfderiv T₁ J (fun p => (Km (t, p)).val) p :=
      ManifoldInterior.mfderiv_eq_val (K := T₁) (fun p => Km (t, p)) p
    have hcomp : Injective (mfderiv T₁ 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
        (A.e ∘ fun p => Km (t, p)) p) := by
      rw [hfac, hgP]
      exact hgi.comp hPi
    change Injective (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] V from
      mfderiv T₁ J (fun p => (Km (t, p)).val) p)
    rw [← hval]
    rw [hAe] at hcomp
    intro a b hab
    refine hcomp ?_
    exact congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (Km (t, p))) hab
  have hlocal : ∀ t, IsLocalDiffeomorph T₁ J ∞ fun p => (Km (t, p)).val := fun t => by
    refine isLocalDiffeomorph_of_bijective_mfderiv (hKs.comp (hslice t)) (fun p => ?_)
      fun p => (Km (t, p)).val_mem
    have hi := hinj t p
    set L : EuclideanSpace ℝ (Fin (k + 1 - 1)) × F₁ →L[ℝ] V :=
      mfderiv T₁ J (fun p => (Km (t, p)).val) p with hL
    refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) ?_).1 hi⟩
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_fin_fun]
    omega
  let Lm : I × (ℝ × (S₁ × F₁)) → ManifoldInterior J M := fun y =>
    A.retract ((1 - (y.1 : ℝ)) • Sm y.2.1 (P y.2) + (y.1 : ℝ) • H (s₀ y.2.1) (P y.2))
  have hGc : Continuous fun w : I × (S₁ × F₁) => Gm w.1 w.2 :=
    Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp G.continuous)) _
  have hHP : Continuous fun y : ℝ × (S₁ × F₁) => H (s₀ y.1) (P y) :=
    A.contMDiff.continuous.comp (hGc.comp ((hs₀c.comp continuous_fst).prodMk hPs.continuous))
  have hseg : ∀ y : I × (ℝ × (S₁ × F₁)),
      (1 - (y.1 : ℝ)) • Sm y.2.1 (P y.2) + (y.1 : ℝ) • H (s₀ y.2.1) (P y.2) ∈ W := by
    intro y
    have hfl : θ y.2.1 = 0 ∨ θ y.2.1 = 1 →
        (1 - (y.1 : ℝ)) • Sm y.2.1 (P y.2) + (y.1 : ℝ) • H (s₀ y.2.1) (P y.2) ∈ W := fun h => by
      rw [hflat _ _ h, ← add_smul, sub_add_cancel, one_smul]
      exact hWe _
    rcases hcases y.2.1 with h | h | h
    · exact hfl (Or.inl (hθlow _ h.le))
    · exact hfl (Or.inr (hθhigh _ h.le))
    have hqB := hPB y.2.1 h.1 h.2 y.2.2
    set q : F₁ × F₁ := (((P (y.2.1, y.2.2)).1 : F₁), (P (y.2.1, y.2.2)).2) with hq
    have hZ : Sm y.2.1 (P y.2) = Sq y.2.1 q := hSmSq _ _
    have hH' : H (s₀ y.2.1) (P y.2) = Ht (s₀ y.2.1) q := by
      change _ = H (s₀ y.2.1) (sphereRetract k ((P y.2).1 : F₁), (P y.2).2)
      rw [sphereRetract_coe]
    have hn : ‖Sq y.2.1 q - Ht (s₀ y.2.1) q‖ ≤ ε / 2 := by
      refine norm_sum_hatWeight_sub_lt (n := N) (hθ₀ _) (hθ₁ _) (fun j => Ht (node j) q)
        (Ht (s₀ y.2.1) q) (ε := ε / 2) fun j hj hj' => ?_
      have h' := huc' (node j, q) ⟨mem_univ _, hqB⟩ (s₀ y.2.1, q) ⟨mem_univ _, hqB⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hnode y.2.1 j hj hj')
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm] at h'
      exact h'.1.le
    rw [hZ, hH']
    refine (hthick (Metric.mem_thickening_iff.2
      ⟨(Ht (s₀ y.2.1) q, D (s₀ y.2.1) q, q.1), ⟨(s₀ y.2.1, q), ⟨mem_univ _, hqB⟩, rfl⟩,
        ?_⟩) : ((1 - (y.1 : ℝ)) • Sq y.2.1 q + (y.1 : ℝ) • Ht (s₀ y.2.1) q,
          D (s₀ y.2.1) q, q.1) ∈ Good).1
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self, max_eq_left dist_nonneg,
      dist_eq_norm]
    have e : (1 - (y.1 : ℝ)) • Sq y.2.1 q + (y.1 : ℝ) • Ht (s₀ y.2.1) q - Ht (s₀ y.2.1) q =
        (1 - (y.1 : ℝ)) • (Sq y.2.1 q - Ht (s₀ y.2.1) q) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith [y.1.2.2])]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [y.1.2.1])).trans hn
  have hLm : Continuous Lm := by
    have h₁ : Continuous fun y : I × (ℝ × (S₁ × F₁)) =>
        (1 - (y.1 : ℝ)) • Sm y.2.1 (P y.2) + (y.1 : ℝ) • H (s₀ y.2.1) (P y.2) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hSmP.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hHP.comp continuous_snd))
    exact continuous_iff_continuousAt.2 fun y =>
      (hret _ (hseg y)).continuousAt.comp (x := y) h₁.continuousAt
  let Γ₀ : C(ℝ × (S₁ × F₁), Cover U φ) :=
    ⟨fun y => G (s₀ y.1, P y), G.continuous.comp
      ((hs₀c.comp continuous_fst).prodMk hPs.continuous)⟩
  let Hm : C(I × (ℝ × (S₁ × F₁)), M) :=
    ⟨fun y => (Lm (unitInterval.symm y.1, y.2)).val, ManifoldInterior.continuous_val.comp
      (hLm.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
  have hcov : IsCoveringMap (Cover.base U φ) :=
    (Even.Cover.isQuotientCoveringMap_base U φ).isCoveringMap
  have h0 : ∀ y, Hm (0, y) = Cover.base U φ (Γ₀ y) := fun y => by
    change (Lm (unitInterval.symm 0, y)).val = (G (s₀ y.1, P y)).1.1
    rw [unitInterval.symm_zero]
    have e : Lm (1, y) = Gm (s₀ y.1) (P y) := by
      change A.retract ((1 - ((1 : I) : ℝ)) • Sm y.1 (P y) +
        ((1 : I) : ℝ) • H (s₀ y.1) (P y)) = _
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact A.retract_e _
    rw [e]
    rfl
  set Γ := hcov.liftHomotopy Hm Γ₀ h0 with hΓdef
  have hΓ : ∀ y, Cover.base U φ (Γ y) = Hm y := fun y =>
    congrFun (hcov.liftHomotopy_lifts Hm Γ₀ h0) y
  have hΓ0 : ∀ y, Γ (0, y) = Γ₀ y := fun y => hcov.liftHomotopy_zero Hm Γ₀ h0 y
  let K : C(ℝ × (S₁ × F₁), Cover U φ) :=
    ⟨fun y => Γ (1, y), Γ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hK : (fun y => (K y).1.1) = fun y => (Km y).val := funext fun y => by
    change Cover.base U φ (Γ (1, y)) = _
    rw [hΓ]
    change (Lm (unitInterval.symm 1, y)).val = _
    rw [unitInterval.symm_one]
    have e : Lm (0, y) = Km y := by
      change A.retract ((1 - ((0 : I) : ℝ)) • Sm y.1 (P y) +
        ((0 : I) : ℝ) • H (s₀ y.1) (P y)) = A.retract (Sm y.1 (P y))
      rw [Set.Icc.coe_zero, sub_zero, zero_smul, one_smul, add_zero]
    rw [e]
  have hend : ∀ y : ℝ × (S₁ × F₁), θ y.1 = 0 ∨ θ y.1 = 1 → K y = Γ₀ y := by
    intro y hy
    have hconst : ∀ r, Hm (r, y) = Cover.base U φ (Γ₀ y) := fun r => by
      rw [← h0]
      change (Lm (unitInterval.symm r, y)).val = (Lm (unitInterval.symm 0, y)).val
      have e : ∀ s : I, Lm (s, y) = A.retract (H (s₀ y.1) (P y)) := fun s => by
        change A.retract ((1 - (s : ℝ)) • Sm y.1 (P y) + (s : ℝ) • H (s₀ y.1) (P y)) = _
        rw [hflat _ _ hy, ← add_smul, sub_add_cancel, one_smul]
      rw [e, e]
    have h := hcov.eq_of_comp_eq
      (g₁ := fun r : I => Γ (r, y)) (g₂ := fun _ => Γ₀ y)
      (Γ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun r => (hΓ (r, y)).trans (hconst r)) 0 (hΓ0 y)
    exact congrFun h 1
  have hP0 : ∀ p : S₁ × F₁, P (0, p) = p := fun p => by
    refine Prod.ext rfl ?_
    have e : μ 0 = 0 := by
      change Real.smoothTransition (16 * 0 - 2) * Real.smoothTransition (14 - 16 * 0) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), zero_mul]
    change squeeze (μ 0) p.2 = p.2
    rw [e, squeeze_zero]
  have hP1 : ∀ p : S₁ × F₁, P (1, p) = p := fun p => by
    refine Prod.ext rfl ?_
    have e : μ 1 = 0 := by
      change Real.smoothTransition (16 * 1 - 2) * Real.smoothTransition (14 - 16 * 1) = 0
      rw [Real.smoothTransition.zero_of_nonpos (x := 14 - 16 * 1) (by norm_num), mul_zero]
    change squeeze (μ 1) p.2 = p.2
    rw [e, squeeze_zero]
  refine ⟨K, hK ▸ hKs, fun t => ?_, fun p => ?_, fun p => ?_⟩
  · have e : (fun p => (K (t, p)).1.1) = fun p => (Km (t, p)).val :=
      funext fun p => congrFun hK (t, p)
    rw [e]
    exact hlocal t
  · have h := hθlow 0 (by norm_num)
    rw [hend (0, p) (Or.inl h)]
    change G (s₀ 0, P (0, p)) = G (0, p)
    rw [hP0, show s₀ 0 = 0 from by
      change projIcc (0 : ℝ) 1 zero_le_one (θ 0) = 0
      rw [h, projIcc_left]
      rfl]
  · have h := hθhigh 1 (by norm_num)
    rw [hend (1, p) (Or.inr h)]
    change G (s₀ 1, P (1, p)) = G (1, p)
    rw [hP1, show s₀ 1 = 1 from by
      change projIcc (0 : ℝ) 1 zero_le_one (θ 1) = 1
      rw [h, projIcc_right]
      rfl]

end Tube

end Novikov.WallSurgery.Odd
