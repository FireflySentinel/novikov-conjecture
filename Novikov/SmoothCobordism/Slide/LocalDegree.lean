module

public import Novikov.TopologicalBordism.LocalDegree
public import Novikov.PositiveDeterminantPath
public import Novikov.LocalReflection
public import Novikov.OrientationSign
public import Novikov.CollarSign
public import OAI.Topology.LocalHomology
public import Novikov.SmoothCobordism.Whitney.Defs

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

theorem localDegree_eq_one_of_det_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : 0 < A.det)
    (f : C(Fin n → ℝ, Fin n → ℝ)) (hf : PunctureMap f) (h : ∀ v, f v = A.mulVec v) :
    localDegree f hf = 1 := by
  obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos A hA
  let T : ContinuousMap.Homotopy (ContinuousMap.id (Fin n → ℝ)) f :=
    { toFun := fun w => (γ w.1).mulVec w.2
      continuous_toFun := (γ.continuous.comp continuous_fst).matrix_mulVec continuous_snd
      map_zero_left := fun v => by
        change (γ 0).mulVec v = v
        rw [γ.source, Matrix.one_mulVec]
      map_one_left := fun v => by
        change (γ 1).mulVec v = f v
        rw [γ.target, h] }
  rw [← localDegree_eq_of_homotopy (punctureMap_id n) hf T
    (fun t x hx e => hx (Matrix.eq_zero_of_mulVec_eq_zero (hγ t) e)), localDegree_id]

theorem localDegree_reflection (n : ℕ)
    (hr : PunctureMap (reflectionEquiv n : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))) :
    localDegree (reflectionEquiv n : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) hr = -1 := by
  refine localDegree_eq_of_apply ?_
  rw [neg_one_smul]
  exact relative_reflection n _

theorem localDegree_eq_sign_det_linear {n : ℕ}
    (L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (hL : L.det ≠ 0)
    (f : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) (hf : PunctureMap f) (h : ∀ v, f v = L v) :
    localDegree f hf = (SignType.sign L.det : ℤ) := by
  have key : ∀ (M : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)), 0 < LinearMap.det M →
      ∀ (g : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) (hg : PunctureMap g), (∀ v, g v = M v) →
        localDegree g hg = 1 := by
    intro M hM g hg hgM
    refine localDegree_eq_one_of_det_pos (LinearMap.toMatrix' M) (by rwa [LinearMap.det_toMatrix'])
      g hg fun v => ?_
    rw [hgM, LinearMap.toMatrix'_mulVec]
  rcases hL.lt_or_gt with hlt | hgt
  · rw [sign_neg hlt]
    change localDegree f hf = -1
    set R := reflectionEquiv n
    let M : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
      R.symm.toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap
    have hdetR : LinearMap.det R.symm.toLinearEquiv.toLinearMap = -1 := by
      have h₁ : R.symm.toLinearEquiv.toLinearMap ∘ₗ R.toLinearEquiv.toLinearMap =
          LinearMap.id := by
        ext v
        simp
      have h₂ := congrArg LinearMap.det h₁
      rw [LinearMap.det_comp, det_reflectionEquiv, LinearMap.det_id, mul_neg_one] at h₂
      linarith
    have hM : 0 < LinearMap.det M := by
      rw [LinearMap.det_comp, hdetR, neg_one_mul]
      exact neg_pos.mpr hlt
    let g : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ) :=
      (R.symm : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)).comp f
    have hg : PunctureMap g := fun v hv e => by
      have h₁ : R.symm (f v) = 0 := e
      exact hf hv (R.symm.injective (h₁.trans (map_zero R.symm).symm))
    have hR : PunctureMap (R : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) := mapsTo_punctured R
    have e : f = (R : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)).comp g :=
      ContinuousMap.ext fun v => (R.apply_symm_apply (f v)).symm
    have h₃ := localDegree_comp _ g hR hg
    rw [localDegree_reflection n hR, key M hM g hg (fun v => congrArg R.symm (h v)),
      mul_one] at h₃
    refine Eq.trans ?_ h₃
    congr 1
  · rw [sign_pos hgt]
    exact key L.toLinearMap hgt f hf h

theorem localDegree_eq_sign_det {n : ℕ} (g : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
    (hg : PunctureMap g) (h0 : g 0 = 0) (L : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (hd : HasFDerivAt g L 0) (hL : L.det ≠ 0) :
    localDegree g hg = (SignType.sign L.det : ℤ) := by
  set L' := L.toContinuousLinearEquivOfDetNeZero hL with hL'
  have hLL' : ∀ v, L' v = L v := fun _ => rfl
  set C := ‖(L'.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  have hbound : ∀ v, ‖v‖ ≤ C * ‖L v‖ := fun v => by
    have h := (L'.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).le_opNorm (L v)
    rwa [show (L'.symm : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (L v) = v from
      L'.symm_apply_apply v] at h
  have hsmall : ∀ᶠ v in 𝓝 (0 : Fin (n + 1) → ℝ), ‖g v - L v‖ ≤ (2 * C + 2)⁻¹ * ‖v‖ := by
    have h := hd.isLittleO.def (show (0 : ℝ) < (2 * C + 2)⁻¹ by positivity)
    filter_upwards [h] with v hv
    simpa [h0] using hv
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hsmall
  have hclose : ∀ v, ‖v‖ ≤ r → ‖g v - L v‖ ≤ ‖L v‖ / 2 := by
    intro v hv
    refine (hball (by simpa using hv)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (hbound v).trans ?_
    have := norm_nonneg (L v)
    nlinarith
  set ρ := ballRetraction (n + 1) r hr with hρ
  have hρp : PunctureMap ρ := punctureMap_ballRetraction _ _ _
  set l : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ) := ⟨L, L.continuous⟩ with hl
  have hlp : PunctureMap l := fun v hv e =>
    hv (L'.injective ((show L' v = 0 from e).trans (map_zero L').symm))
  have h₁ : localDegree (g.comp ρ) (hg.comp hρp) = localDegree g hg := by
    rw [localDegree_comp g ρ hg hρp, localDegree_ballRetraction, mul_one]
  have h₂ : localDegree (l.comp ρ) (hlp.comp hρp) = localDegree l hlp := by
    rw [localDegree_comp l ρ hlp hρp, localDegree_ballRetraction, mul_one]
  let T : ContinuousMap.Homotopy (l.comp ρ) (g.comp ρ) :=
    { toFun := fun w => L (ρ w.2) + (w.1 : ℝ) • (g (ρ w.2) - L (ρ w.2))
      continuous_toFun :=
        (L.continuous.comp (ρ.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((g.continuous.comp (ρ.continuous.comp continuous_snd)).sub
              (L.continuous.comp (ρ.continuous.comp continuous_snd))))
      map_zero_left := fun v => by
        change L (ρ v) + ((0 : unitInterval) : ℝ) • (g (ρ v) - L (ρ v)) = L (ρ v)
        rw [Set.Icc.coe_zero, zero_smul, add_zero]
      map_one_left := fun v => by
        change L (ρ v) + ((1 : unitInterval) : ℝ) • (g (ρ v) - L (ρ v)) = g (ρ v)
        rw [Set.Icc.coe_one, one_smul, add_sub_cancel] }
  have hT : ∀ (t : unitInterval) (v : Fin (n + 1) → ℝ), v ≠ 0 → T (t, v) ≠ 0 := by
    intro t v hv e
    have hw : ρ v ≠ 0 := hρp hv
    have hLw : 0 < ‖L (ρ v)‖ := norm_pos_iff.mpr (hlp hw)
    have hc := hclose (ρ v) (norm_ballRetraction_le hr v)
    have e' : L (ρ v) = -((t : ℝ) • (g (ρ v) - L (ρ v))) :=
      eq_neg_of_add_eq_zero_left e
    have h₃ := congrArg norm e'
    rw [norm_neg, norm_smul, Real.norm_of_nonneg t.2.1] at h₃
    have h₄ : (t : ℝ) * ‖g (ρ v) - L (ρ v)‖ ≤ ‖L (ρ v)‖ / 2 :=
      (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hc
    linarith
  rw [← h₁, ← localDegree_eq_of_homotopy (hlp.comp hρp) (hg.comp hρp) T hT, h₂]
  exact localDegree_eq_sign_det_linear L hL l hlp fun _ => rfl

theorem sub_smul_mem_boundaries_of_cycleClass (A : Complex ℤ) (n : ℕ) (x y : A.M n)
    (hx : x ∈ A.cycles n) (hy : y ∈ A.cycles n) (m : ℤ)
    (h : A.cycleClass x hx = m • A.cycleClass y hy) : x - m • y ∈ A.boundaries n := by
  have h' : A.cycleClass x hx = A.cycleClass (m • y) (zsmul_mem hy m) :=
    h.trans (map_zsmul (A.quotientMap n) m ⟨y, hy⟩).symm
  exact (Complex.cycleClass_eq_iff A _ _).mp h'

theorem sum_zsmul_cycleClass (A : Complex ℤ) (n : ℕ) {ι : Type*} (t : Finset ι) (m : ι → ℤ)
    (y : ι → A.M n) (hy : ∀ i, y i ∈ A.cycles n) :
    ∑ i ∈ t, m i • A.cycleClass (y i) (hy i) =
      A.cycleClass (∑ i ∈ t, m i • y i)
        (Submodule.sum_mem _ fun i _ => zsmul_mem (hy i) (m i)) := by
  have h : ∑ i ∈ t, m i • A.cycleClass (y i) (hy i) =
      A.quotientMap n (∑ i ∈ t, m i • (⟨y i, hy i⟩ : A.cycles n)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm
  refine h.trans (congrArg _ (Subtype.ext ?_))
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

section Decomposition

variable {S : Type*} [TopologicalSpace S] {Y : Type*} [TopologicalSpace Y]

theorem inducedMap_eq_sum_local [T2Space S] {n : ℕ}
    (hS : OAI.Topology.LocalHomology.HasCharts S (n + 1)) (F : C(S, Y)) (W : Set Y)
    (Z : Finset S) (hF : MapsTo F (↑Z)ᶜ W) (z : Relative.Homology ℤ (∅ : Set S) (n + 1))
    (ψ : S → C(Fin (n + 1) → ℝ, S)) (hψ0 : ∀ x ∈ Z, ψ x 0 = x)
    (hψZ : ∀ x ∈ Z, ∀ v, ψ x v ∈ Z → v = 0)
    (hψm : ∀ x ∈ Z, MapsTo (ψ x) ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({x}ᶜ : Set S))
    (σ : S → ℤ)
    (hz : ∀ x (hx : x ∈ Z), (Relative.inducedMap ℤ (∅ : Set S) ({x}ᶜ : Set S) (ContinuousMap.id S)
        (mapsTo_empty _ _)).homologyMap (n + 1) z =
      σ x • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({x}ᶜ : Set S) (ψ x)
        (hψm x hx)).homologyMap (n + 1) (localStandardClass (n + 1)))
    (hFψ : ∀ x ∈ Z, MapsTo (F.comp (ψ x)) ({0}ᶜ : Set (Fin (n + 1) → ℝ)) W) :
    (Relative.inducedMap ℤ (∅ : Set S) W F (mapsTo_empty _ _)).homologyMap (n + 1) z =
      ∑ x ∈ Z.attach, σ x.1 • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) W
        (F.comp (ψ x.1)) (hFψ x.1 x.2)).homologyMap (n + 1) (localStandardClass (n + 1)) := by
  classical
  have hm0 : MapsTo (ContinuousMap.id S) (∅ : Set S) ∅ := mapsTo_empty _ _
  obtain ⟨q, hq, hqz⟩ :=
    (Relative.complex ℤ (∅ : Set S)).exists_representative (n + 1) z
  obtain ⟨ζ', rfl⟩ := (Chains.supportedComplex ℤ (∅ : Set S)).shortExact.surjective (n + 1) q
  obtain ⟨ζ, rfl⟩ : ∃ ζ : Chains ℤ S (n + 1), ζ = ζ' := ⟨ζ', rfl⟩
  have hζ : boundary ℤ n ζ ∈ supportedIn ℤ (∅ : Set S) n :=
    (Chains.supportedComplex ℤ (∅ : Set S)).projection_mem_cycles.mp hq
  obtain ⟨qc, hqc, hqcs⟩ := (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).exists_representative
    (n + 1) (localStandardClass (n + 1))
  obtain ⟨κ', rfl⟩ :=
    (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).shortExact.surjective (n + 1) qc
  obtain ⟨κ, rfl⟩ : ∃ κ : Chains ℤ (Fin (n + 1) → ℝ) (n + 1), κ = κ' := ⟨κ', rfl⟩
  have hκ : boundary ℤ n κ ∈ supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) n :=
    (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection_mem_cycles.mp hqc
  set w := ζ - ∑ x ∈ Z, σ x • push ℤ (ψ x) (n + 1) κ with hw
  have hcyc : w ∈ OAI.Topology.LocalHomology.RelativeChains.cycles ℤ (↑Z) (n + 1) := by
    refine (OAI.Topology.LocalHomology.RelativeChains.mem_cycles_iff_fills _ _).2 ?_
    change boundary ℤ n w - 0 ∈ supportedIn ℤ (↑Z)ᶜ n
    rw [sub_zero, hw, map_sub, map_sum]
    refine Submodule.sub_mem _ (supportedComplex_mono (empty_subset _) n hζ)
      (Submodule.sum_mem _ fun x hx => ?_)
    rw [map_zsmul, ← push_boundary]
    refine Submodule.smul_mem _ _ (push_supportedIn ℤ (ψ x) (A := ({0}ᶜ : Set _))
      (U := (↑Z : Set S)ᶜ) (fun v hv h => hv (hψZ x hx v h)) n hκ)
  have hpt : ∀ p ∈ (↑Z : Set S),
      w ∈ OAI.Topology.LocalHomology.RelativeChains.boundaries ℤ {p} (n + 1) := by
    intro p hp
    have hp' : p ∈ Z := hp
    have e : w = (ζ - σ p • push ℤ (ψ p) (n + 1) κ) -
        ∑ x ∈ Z.erase p, σ x • push ℤ (ψ x) (n + 1) κ := by
      rw [hw, ← Finset.add_sum_erase Z _ hp', sub_add_eq_sub_sub]
    rw [e]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun x hx => ?_)
    · have h := hz p hp'
      rw [← hqz, ← hqcs] at h
      have h' := sub_smul_mem_boundaries_of_cycleClass _ _ _ _ _ _ _ h
      have hid : push ℤ (ContinuousMap.id S) (n + 1) ζ = ζ :=
        congrArg (fun φ : ChainMap (singularComplex ℤ S) (singularComplex ℤ S) => φ.f (n + 1) ζ)
          (inducedMap_id (R := ℤ) (X := S))
      change (Chains.supportedComplex ℤ ({p}ᶜ : Set S)).projection.f (n + 1)
        (ζ - σ p • push ℤ (ψ p) (n + 1) κ) ∈ (Relative.complex ℤ ({p}ᶜ : Set S)).boundaries (n + 1)
      have h'' : (Chains.supportedComplex ℤ ({p}ᶜ : Set S)).projection.f (n + 1)
          (push ℤ (ContinuousMap.id S) (n + 1) ζ) - σ p •
          (Chains.supportedComplex ℤ ({p}ᶜ : Set S)).projection.f (n + 1)
            (push ℤ (ψ p) (n + 1) κ) ∈
          (Relative.complex ℤ ({p}ᶜ : Set S)).boundaries (n + 1) := h'
      rw [hid] at h''
      have e₂ : (Chains.supportedComplex ℤ ({p}ᶜ : Set S)).projection.f (n + 1)
          (ζ - σ p • push ℤ (ψ p) (n + 1) κ) =
          (Chains.supportedComplex ℤ ({p}ᶜ : Set S)).projection.f (n + 1) ζ - σ p •
            (Chains.supportedComplex ℤ ({p}ᶜ : Set S)).projection.f (n + 1)
              (push ℤ (ψ p) (n + 1) κ) :=
        (map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _))
      rw [e₂]
      exact h''
    · have hx' := Finset.mem_erase.mp hx
      refine Submodule.smul_mem _ _
        (OAI.Topology.LocalHomology.RelativeChains.away_mem_boundaries _ ?_)
      have hm : MapsTo (ψ x) univ ({p}ᶜ : Set S) := by
        intro v _ h
        have h' : ψ x v = p := h
        have hv := hψZ x hx'.2 v (h' ▸ hp')
        rw [hv, hψ0 x hx'.2] at h'
        exact hx'.1 h'
      exact push_supportedIn ℤ (ψ x) hm (n + 1) (mem_supportedIn_univ κ)
  have hbd : w ∈ OAI.Topology.LocalHomology.RelativeChains.boundaries ℤ (↑Z) (n + 1) :=
    OAI.Topology.LocalHomology.HomologyWithSupport.detected_compact ℤ hS
      Z.finite_toSet.isCompact n le_rfl w hcyc hpt
  obtain ⟨y, hy⟩ := (OAI.Topology.LocalHomology.RelativeChains.mem_boundaries _).1 hbd
  have hFw : (Relative.complex ℤ W).cycleClass
      ((Chains.supportedComplex ℤ W).projection.f (n + 1) (push ℤ F (n + 1) ζ)) (by
        refine (Chains.supportedComplex ℤ W).projection_mem_cycles.mpr ?_
        change boundary ℤ n (push ℤ F (n + 1) ζ) ∈ supportedIn ℤ W n
        rw [← push_boundary]
        exact push_supportedIn ℤ F (mapsTo_empty _ _) n hζ) =
      ∑ x ∈ Z.attach, σ x.1 • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) W
        (F.comp (ψ x.1)) (hFψ x.1 x.2)).homologyMap (n + 1) (localStandardClass (n + 1)) := by
    have hcy : ∀ x ∈ Z, (Chains.supportedComplex ℤ W).projection.f (n + 1)
        (push ℤ F (n + 1) (push ℤ (ψ x) (n + 1) κ)) ∈ (Relative.complex ℤ W).cycles (n + 1) := by
      intro x hx
      refine (Chains.supportedComplex ℤ W).projection_mem_cycles.mpr ?_
      change boundary ℤ n (push ℤ F (n + 1) (push ℤ (ψ x) (n + 1) κ)) ∈ supportedIn ℤ W n
      rw [← push_boundary, ← push_boundary, push_comp]
      exact push_supportedIn ℤ (F.comp (ψ x)) (hFψ x hx) n hκ
    have hterm : ∀ x : Z, (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) W
          (F.comp (ψ x.1)) (hFψ x.1 x.2)).homologyMap (n + 1) (localStandardClass (n + 1)) =
        (Relative.complex ℤ W).cycleClass _ (hcy x.1 x.2) := by
      intro x
      rw [← hqcs]
      change (Relative.complex ℤ W).cycleClass
        ((Chains.supportedComplex ℤ W).projection.f (n + 1)
          (push ℤ (F.comp (ψ x.1)) (n + 1) κ)) _ = _
      congr 1
      rw [push_comp]
    simp only [hterm]
    rw [sum_zsmul_cycleClass (Relative.complex ℤ W) (n + 1) Z.attach (fun x => σ x.1) _
      (fun x => hcy x.1 x.2), Complex.cycleClass_eq_iff]
    have hlin : ∀ Q : Chains ℤ Y (n + 1) →ₗ[ℤ] (Relative.complex ℤ W).M (n + 1),
        Q (push ℤ F (n + 1) ζ) - ∑ x ∈ Z.attach, σ x.1 •
          Q (push ℤ F (n + 1) (push ℤ (ψ x.1) (n + 1) κ)) = Q (push ℤ F (n + 1) w) := by
      intro Q
      rw [hw, map_sub, map_sub, map_sum, map_sum,
        Finset.sum_attach Z (fun x => σ x • Q (push ℤ F (n + 1) (push ℤ (ψ x) (n + 1) κ)))]
      refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
      rw [map_zsmul, map_zsmul]
    have hsub : (Chains.supportedComplex ℤ W).projection.f (n + 1) (push ℤ F (n + 1) ζ) -
        ∑ x ∈ Z.attach, σ x.1 • (Chains.supportedComplex ℤ W).projection.f (n + 1)
          (push ℤ F (n + 1) (push ℤ (ψ x.1) (n + 1) κ)) =
        (Chains.supportedComplex ℤ W).projection.f (n + 1) (push ℤ F (n + 1) w) :=
      hlin ((Chains.supportedComplex ℤ W).projection.f (n + 1))
    refine hsub ▸ (Chains.supportedComplex ℤ W).projection_mem_boundaries.mpr
      ⟨push ℤ F (n + 1 + 1) y, ?_⟩
    change push ℤ F (n + 1) w - boundary ℤ (n + 1) (push ℤ F (n + 1 + 1) y) ∈
      supportedIn ℤ W (n + 1)
    rw [← push_boundary, ← map_sub]
    exact push_supportedIn ℤ F hF (n + 1) hy
  rw [← hqz]
  exact hFw

end Decomposition

end Novikov.SmoothCobordism.Slide
