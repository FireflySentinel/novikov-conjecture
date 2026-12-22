module

public import Novikov.Fibering.Splitting
public import OAI.Analysis.Sard.CriticalValues
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Topology Filter TopologicalSpace MeasureTheory
open Novikov.SmoothCobordism
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterII

universe u

theorem contMDiff_and_surjective_mfderiv_of_isSmoothFiberBundle {E H E' H' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {J : ModelWithCorners ℝ E' H'} {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
    {p : C(N, Circle)} (h : IsSmoothFiberBundle I J p) :
    ContMDiff I (𝓡 1) ∞ p ∧ ∀ x, Surjective (mfderiv I (𝓡 1) p x) := by
  classical
  have key (x : N) : ContMDiffAt I (𝓡 1) ∞ p x ∧ Surjective (mfderiv I (𝓡 1) p x) := by
    obtain ⟨U, hxU, F, Φ, hΦ⟩ := h.trivial (p x)
    let P : Opens N := ⟨p ⁻¹' U, U.isOpen.preimage p.continuous⟩
    let x' : P := ⟨x, hxU⟩
    have hsmooth : ContMDiffAt I (𝓡 1) ∞ p x := by
      have h1 : ContMDiff I (𝓡 1) ∞ (fun y : P => ((Φ.symm y).2 : Circle)) :=
        contMDiff_subtype_val.comp (contMDiff_snd.comp Φ.symm.contMDiff)
      have h2 : (fun y : P => ((Φ.symm y).2 : Circle)) = fun y : P => p y := by
        funext y
        have := hΦ (Φ.symm y)
        rw [Φ.apply_symm_apply] at this
        exact this.symm
      rw [h2] at h1
      exact contMDiffAt_subtype_iff.1 (h1 x')
    refine ⟨hsmooth, ?_⟩
    let z := Φ.symm x'
    let s : Circle → N := fun y => if hy : y ∈ U then ((Φ (z.1, ⟨y, hy⟩) : P) : N) else x
    have hsval : s ∘ (Subtype.val : U → Circle) = fun y : U => ((Φ (z.1, y) : P) : N) := by
      funext y
      exact dite_eq_left y.2
    have hz2 : (z.2 : Circle) = p x := by
      have := hΦ z
      rw [Φ.apply_symm_apply] at this
      exact this.symm
    have hsz : s (p x) = x := by
      have h1 : s (p x) = ((Φ (z.1, z.2) : P) : N) := by
        rw [← hz2]
        exact congrFun hsval z.2
      rw [h1]
      exact congrArg Subtype.val (Φ.apply_symm_apply x')
    have hs : ContMDiffAt (𝓡 1) I ∞ s (p x) := by
      have h1 : ContMDiff (𝓡 1) I ∞ (fun y : U => ((Φ (z.1, y) : P) : N)) :=
        contMDiff_subtype_val.comp (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
      rw [← hsval] at h1
      exact contMDiffAt_subtype_iff.1 (h1 ⟨p x, hxU⟩)
    have hid : p ∘ s =ᶠ[𝓝 (p x)] id := by
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy
      have h1 : s y = ((Φ (z.1, ⟨y, hy⟩) : P) : N) := dite_eq_left hy
      change p (s y) = y
      rw [h1]
      exact hΦ _
    have hpd : MDifferentiableAt I (𝓡 1) p (s (p x)) := by
      rw [hsz]
      exact hsmooth.mdifferentiableAt (by simp)
    have hc := mfderiv_comp (p x) hpd (hs.mdifferentiableAt (by simp))
    rw [hid.mfderiv_eq, mfderiv_id, hsz] at hc
    intro v
    exact ⟨mfderiv (𝓡 1) I s (p x) v, (DFunLike.congr_fun hc v).symm⟩
  exact ⟨fun x => (key x).1, fun x => (key x).2⟩

section Extension

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (β : BoundaryParametrization B M)

include β in
theorem isClosed_boundary : IsClosed ((manifoldModel (k + 1)).boundary M) := by
  rw [← β.range_eq]
  exact (isCompact_range β.isSmoothEmbedding.contMDiff.continuous).isClosed

theorem exists_local_extension (g : B → ℂ)
    (hg : ContMDiff (closedModel k) 𝓘(ℝ, ℂ) ∞ g) (b : B) :
    ∃ U : Set M, IsOpen U ∧ β b ∈ U ∧ ∃ G : M → ℂ,
      ContMDiffOn (manifoldModel (k + 1)) 𝓘(ℝ, ℂ) ∞ G U ∧ ∀ b', β b' ∈ U → G (β b') = g b' := by
  have h := β.isSmoothEmbedding.isImmersion.isImmersionAt b
  let φ := h.domChart
  let ψ := h.codChart
  have hφ : φ ∈ IsManifold.maximalAtlas (closedModel k) ∞ B := h.domChart_mem_maximalAtlas
  have hψ : ψ ∈ IsManifold.maximalAtlas (manifoldModel (k + 1)) ∞ M :=
    h.codChart_mem_maximalAtlas
  obtain ⟨V, hV, hVim⟩ := β.isSmoothEmbedding.isEmbedding.isOpen_iff.1 φ.open_source
  let q : M → (Fin k → ℝ) := fun y =>
    (h.equiv.symm (ψ.extend (manifoldModel (k + 1)) y)).1
  have hq : ContMDiffOn (manifoldModel (k + 1)) 𝓘(ℝ, Fin k → ℝ) ∞ q ψ.source := by
    have h1 : ContMDiffOn (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
        (ψ.extend (manifoldModel (k + 1))) ψ.source :=
      (manifoldModel (k + 1)).contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hψ)
    have h2 : ContDiff ℝ ∞ fun v => (h.equiv.symm v).1 :=
      contDiff_fst.comp h.equiv.symm.contDiff
    exact h2.contMDiff.comp_contMDiffOn h1
  have htarget' : (φ.extend (closedModel k)).target = closedModel k '' φ.target :=
    φ.extend_target'
  have htarget : IsOpen (φ.extend (closedModel k)).target := by
    have : (φ.extend (closedModel k)).target = φ.target := by
      rw [htarget']
      exact image_id _
    rw [this]
    exact φ.open_target
  let W : Set M := ψ.source ∩ q ⁻¹' (φ.extend (closedModel k)).target
  have hW : IsOpen W := hq.continuousOn.isOpen_inter_preimage ψ.open_source htarget
  have hqβ (b' : B) (hb' : b' ∈ φ.source) : q (β b') = φ.extend (closedModel k) b' := by
    have hmem : φ.extend (closedModel k) b' ∈ (φ.extend (closedModel k)).target :=
      (φ.extend (closedModel k)).map_source (by simpa [OpenPartialHomeomorph.extend_source])
    have h1 := h.writtenInCharts hmem
    simp only [comp_apply] at h1
    rw [φ.extend_left_inv hb'] at h1
    change (h.equiv.symm (ψ.extend (manifoldModel (k + 1)) (β b'))).1 = _
    change (ψ.extend (manifoldModel (k + 1))) (β b') =
      h.equiv (φ.extend (closedModel k) b', 0) at h1
    rw [h1, h.equiv.symm_apply_apply]
  refine ⟨V ∩ W, hV.inter hW, ?_, fun y => g ((φ.extend (closedModel k)).symm (q y)), ?_, ?_⟩
  · have hbV : β b ∈ V := by
      have : b ∈ β ⁻¹' V := by
        rw [hVim]
        exact h.mem_domChart_source
      exact this
    refine ⟨hbV, h.mem_codChart_source, ?_⟩
    change q (β b) ∈ (φ.extend (closedModel k)).target
    rw [hqβ b h.mem_domChart_source]
    exact (φ.extend (closedModel k)).map_source
      (by simpa [OpenPartialHomeomorph.extend_source] using h.mem_domChart_source)
  · have h1 : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) (closedModel k) ∞ (φ.extend (closedModel k)).symm
        (φ.extend (closedModel k)).target := by
      rw [htarget']
      exact contMDiffOn_extend_symm hφ
    have h2 := hg.comp_contMDiffOn h1
    exact h2.comp (hq.mono fun y hy => hy.2.1) fun y hy => hy.2.2
  · intro b' hb'
    have hb'φ : b' ∈ φ.source := by
      rw [← hVim]
      exact hb'.1
    change g ((φ.extend (closedModel k)).symm (q (β b'))) = g b'
    rw [hqβ b' hb'φ, φ.extend_left_inv hb'φ]

theorem exists_extension (g : B → ℂ) (hg : ContMDiff (closedModel k) 𝓘(ℝ, ℂ) ∞ g) :
    ∃ G : M → ℂ, ContMDiff (manifoldModel (k + 1)) 𝓘(ℝ, ℂ) ∞ G ∧ ∀ b, G (β b) = g b := by
  let t : M → Set ℂ := fun x => {z | ∀ b, β b = x → z = g b}
  have ht (x : M) : Convex ℝ (t x) := by
    intro z hz w hw a c ha hc hac b hb
    rw [hz b hb, hw b hb, ← add_smul, hac, one_smul]
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local (manifoldModel (k + 1))
    (n := ⊤) ht fun x => by
      by_cases hx : x ∈ range β
      · obtain ⟨b, rfl⟩ := hx
        obtain ⟨U, hU, hbU, G, hG, hGg⟩ := exists_local_extension β g hg b
        refine ⟨U, hU.mem_nhds hbU, G, hG, fun y hy b' hb' => ?_⟩
        subst hb'
        exact hGg b' hy
      · have hr : IsClosed (range β) :=
          (isCompact_range β.isSmoothEmbedding.contMDiff.continuous).isClosed
        refine ⟨(range β)ᶜ, hr.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
          fun y hy b hb => (hy ⟨b, hb⟩).elim⟩
  exact ⟨G, G.contMDiff, fun b => hG (β b) b rfl⟩

end Extension

def toCircle (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖ : ℂ)⁻¹ * z, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]⟩

theorem toCircle_coe (w : Circle) (h : (w : ℂ) ≠ 0) : toCircle w h = w := by
  refine Subtype.ext ?_
  change (‖(w : ℂ)‖ : ℂ)⁻¹ * (w : ℂ) = w
  rw [Circle.norm_coe, Complex.ofReal_one, inv_one, one_mul]

theorem ne_zero_of_norm_sub_lt_one {z : ℂ} {w : Circle} (h : ‖z - w‖ < 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_sub, norm_neg, Circle.norm_coe] at h
  exact lt_irrefl 1 h

theorem contMDiff_toCircle {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] (h : N → ℂ) (hh : ContMDiff I 𝓘(ℝ, ℂ) ∞ h) (h0 : ∀ x, h x ≠ 0) :
    ContMDiff I (𝓡 1) ∞ fun x => toCircle (h x) (h0 x) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (‖h x‖ : ℂ)⁻¹ * h x := by
    intro x
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)⁻¹ * z) (h x) := by
      have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖ : ℂ)) (h x) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp (h x) (contDiffAt_norm ℝ (h0 x))
      refine (h3.inv ?_).mul contDiffAt_id
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))
    exact h2.contMDiffAt.comp x (hh x)
  exact h1.codRestrict_sphere fun x => (toCircle (h x) (h0 x)).2

section Smoothing

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (β : BoundaryParametrization B M)

theorem exists_contMDiff_homotopicRel (f : C(M, Circle))
    (hf : ContMDiff (closedModel k) (𝓡 1) ∞ fun b => f (β b)) :
    ∃ g : C(M, Circle), ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g ∧
      f.HomotopicRel g ((manifoldModel (k + 1)).boundary M) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hfβ : ContMDiff (closedModel k) 𝓘(ℝ, ℂ) ∞ fun b => (f (β b) : ℂ) :=
    (contMDiff_coe_sphere (n := 1) (E := ℂ)).comp hf
  obtain ⟨G, hG, hGβ⟩ := exists_extension β _ hfβ
  have hfc : Continuous fun x => (f x : ℂ) := continuous_subtype_val.comp f.continuous
  let U : Set M := {x | ‖G x - f x‖ < 1 / 2}
  have hU : IsOpen U :=
    isOpen_lt ((hG.continuous.sub hfc).norm) continuous_const
  have hbd := isClosed_boundary β
  have hbU : (manifoldModel (k + 1)).boundary M ⊆ U := by
    intro x hx
    rw [← β.range_eq] at hx
    obtain ⟨b, rfl⟩ := hx
    change ‖G (β b) - f (β b)‖ < 1 / 2
    rw [hGβ, sub_self, norm_zero]
    norm_num
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (manifoldModel (k + 1)) (M := M) (n := ⊤) hU.isClosed_compl hbd
    (disjoint_left.2 fun x hx hxb => hx (hbU hxb))
  let h0 : M → ℂ := fun x => φ x • G x + (1 - φ x) • (f x : ℂ)
  have hh0 : Continuous h0 :=
    (φ.contMDiff.continuous.smul hG.continuous).add
      ((continuous_const.sub φ.contMDiff.continuous).smul hfc)
  have hnear (x : M) : ‖h0 x - f x‖ ≤ 1 / 2 := by
    have h1 : h0 x - f x = φ x • (G x - f x) := by
      simp only [h0, sub_smul, one_smul, smul_sub]
      abel
    rw [h1, norm_smul, Real.norm_of_nonneg (hφI x).1]
    by_cases hx : x ∈ U
    · calc φ x * ‖G x - f x‖ ≤ 1 * (1 / 2) :=
            mul_le_mul (hφI x).2 (le_of_lt hx) (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    · have h2 : φ x = 0 := (eventually_nhdsSet_iff_forall.1 hφ0 x hx).self_of_nhds
      rw [h2, zero_mul]
      norm_num
  obtain ⟨O, hO, hbO, h1O⟩ := eventually_nhdsSet_iff_exists.1 hφ1
  have hsm : ContMDiffOn (manifoldModel (k + 1)) 𝓘(ℝ, ℂ) ∞ h0 O := by
    refine hG.contMDiffOn.congr fun x hx => ?_
    simp only [h0, h1O x hx, sub_self, zero_smul, one_smul, add_zero]
  obtain ⟨h, hha, hhe, -⟩ := hh0.exists_contMDiff_approx_and_eqOn (manifoldModel (k + 1)) ⊤
    (ε := fun _ => (1 / 2 : ℝ)) continuous_const (fun _ => by norm_num) hbd
    (hO.mem_nhdsSet.2 hbO) hsm
  have hlt (x : M) : ‖h x - f x‖ < 1 := by
    have h1 := hha x
    rw [dist_eq_norm] at h1
    calc ‖h x - f x‖ ≤ ‖h x - h0 x‖ + ‖h0 x - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le h1 (hnear x)
      _ = 1 := by norm_num
  have h0' (x : M) : h x ≠ 0 := ne_zero_of_norm_sub_lt_one (hlt x)
  have hg := contMDiff_toCircle h h.contMDiff h0'
  let g : C(M, Circle) := ⟨fun x => toCircle (h x) (h0' x), hg.continuous⟩
  refine ⟨g, hg, ?_⟩
  let L : unitInterval × M → ℂ := fun p => (1 - (p.1 : ℝ)) • (f p.2 : ℂ) + (p.1 : ℝ) • h p.2
  have hL : Continuous L := by
    have hs : Continuous fun p : unitInterval × M => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hs).smul (hfc.comp continuous_snd)).add
      (hs.smul (h.contMDiff.continuous.comp continuous_snd))
  have hL0 (p : unitInterval × M) : L p ≠ 0 := by
    refine ne_zero_of_norm_sub_lt_one (w := f p.2) ?_
    have h1 : L p - f p.2 = (p.1 : ℝ) • (h p.2 - f p.2) := by
      simp only [L, sub_smul, one_smul, smul_sub]
      abel
    rw [h1, norm_smul, Real.norm_of_nonneg p.1.2.1]
    calc (p.1 : ℝ) * ‖h p.2 - f p.2‖ ≤ 1 * ‖h p.2 - f p.2‖ :=
          mul_le_mul_of_nonneg_right p.1.2.2 (norm_nonneg _)
      _ = ‖h p.2 - f p.2‖ := one_mul _
      _ < 1 := hlt _
  have hLc : Continuous fun p => toCircle (L p) (hL0 p) := by
    refine Continuous.subtype_mk ?_ _
    exact ((Complex.continuous_ofReal.comp hL.norm).inv₀ fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hL0 p))).mul hL
  refine ⟨{ toFun := fun p => toCircle (L p) (hL0 p)
            continuous_toFun := hLc
            map_zero_left := fun x => ?_
            map_one_left := fun x => ?_
            prop' := fun s x hx => ?_ }⟩
  · have h1 : L (0, x) = f x := by simp [L]
    exact (Subtype.ext (by simp only [toCircle, h1])).trans
      (toCircle_coe (f x) (Circle.coe_ne_zero _))
  · have h1 : L (1, x) = h x := by simp [L]
    change toCircle (L (1, x)) (hL0 _) = toCircle (h x) (h0' x)
    exact Subtype.ext (by simp only [toCircle, h1])
  · have h1 : h x = f x := by
      have h2 := hhe hx
      rw [h2]
      rw [← β.range_eq] at hx
      obtain ⟨b, rfl⟩ := hx
      have h3 : φ (β b) = 1 := by
        refine h1O _ (hbO ?_)
        rw [← β.range_eq]
        exact mem_range_self b
      simp only [h0, h3, sub_self, zero_smul, one_smul, add_zero, hGβ]
    have h2 : L (s, x) = f x := by
      simp only [L, h1, sub_smul, one_smul, sub_add_cancel]
    change toCircle (L (s, x)) (hL0 _) = f x
    exact (Subtype.ext (by simp only [toCircle, h2])).trans
      (toCircle_coe (f x) (Circle.coe_ne_zero _))

end Smoothing

section Regular

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

theorem surjective_mfderiv_iff_of_eventuallyEq_exp {g : N → Circle} {θ : N → ℝ} {x : N}
    {z : Circle} (hg : MDifferentiableAt I (𝓡 1) g x) (hθ : MDifferentiableAt I 𝓘(ℝ) θ x)
    (h : g =ᶠ[𝓝 x] fun y => z * Circle.exp (θ y)) :
    Surjective (mfderiv I (𝓡 1) g x) ↔ mfderiv I 𝓘(ℝ) θ x ≠ 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hval : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (g x) :=
    ((contMDiff_coe_sphere (n := 1) (E := ℂ) (m := ∞)) (g x)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp x hval hg
  let c : ℂ := z * (Complex.exp (θ x * Complex.I) * Complex.I)
  have hc : c ≠ 0 :=
    mul_ne_zero (Circle.coe_ne_zero z) (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)
  have h2 : HasDerivAt (fun t : ℝ => (z : ℂ) * Complex.exp (t * Complex.I)) c (θ x) := by
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I (θ x) := by
      simpa using ((hasDerivAt_id (θ x)).ofReal_comp).mul_const Complex.I
    exact h3.cexp.const_mul (z : ℂ)
  have h4 := h2.hasFDerivAt.hasMFDerivAt.comp x hθ.hasMFDerivAt
  have h5 : (fun w : Circle => (w : ℂ)) ∘ g =ᶠ[𝓝 x]
      (fun t : ℝ => (z : ℂ) * Complex.exp (t * Complex.I)) ∘ θ := by
    filter_upwards [h] with y hy
    simp only [comp_apply, hy, Circle.coe_mul, Circle.coe_exp]
  rw [h5.mfderiv_eq, h4.mfderiv] at h1
  have hinj := injective_mvfderiv_subtypeVal_sphere (n := 1) (E := ℂ) (g x)
  let d : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) θ x
  let ι : TangentSpace (𝓡 1) (g x) →L[ℝ] ℂ :=
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun w : Circle => (w : ℂ)) (g x)
  have hι : Injective ι := fun a b h => hinj h
  have key (v : TangentSpace I x) : mfderiv I (𝓡 1) g x v = 0 ↔ d v = 0 := by
    have h6 : d v • c = ι (mfderiv I (𝓡 1) g x v) := DFunLike.congr_fun h1 v
    constructor
    · intro hv
      rw [hv, map_zero] at h6
      exact (smul_eq_zero.1 h6).resolve_right hc
    · intro hv
      rw [hv, zero_smul] at h6
      exact hι (h6.symm.trans (map_zero _).symm)
  have : FiniteDimensional ℝ (TangentSpace (𝓡 1) (g x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  have hrank : Module.finrank ℝ (TangentSpace (𝓡 1) (g x)) = 1 :=
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
  let D : TangentSpace I x →ₗ[ℝ] TangentSpace (𝓡 1) (g x) := (mfderiv I (𝓡 1) g x).toLinearMap
  have hD : Surjective D ↔ D ≠ 0 := by
    constructor
    · intro hs h0
      have : Subsingleton (TangentSpace (𝓡 1) (g x)) := by
        refine ⟨fun a b => ?_⟩
        obtain ⟨a', rfl⟩ := hs a
        obtain ⟨b', rfl⟩ := hs b
        rw [h0]
        rfl
      rw [Module.finrank_zero_of_subsingleton] at hrank
      exact zero_ne_one hrank
    · intro h0
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact h0 (LinearMap.ext hcon)
      intro w
      obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (D v) hv).1 hrank w
      exact ⟨a • v, by rw [map_smul, ha]⟩
  change Surjective D ↔ _
  rw [hD, not_iff_not]
  constructor
  · intro h0
    change d = 0
    refine ContinuousLinearMap.ext fun v => (key v).1 ?_
    exact LinearMap.congr_fun h0 v
  · intro h0
    refine LinearMap.ext fun v => (key v).2 ?_
    change d = 0 at h0
    rw [h0]
    rfl

def angle (G : N → Circle) (z : Circle) (y : N) : ℝ := Complex.arg ((z⁻¹ * G y : Circle) : ℂ)

def angleDomain (G : N → Circle) (z : Circle) : Set N :=
  {y | ((z⁻¹ * G y : Circle) : ℂ) ∈ Complex.slitPlane}

omit [TopologicalSpace N] in
theorem eq_mul_exp_angle (G : N → Circle) (z : Circle) (y : N) :
    G y = z * Circle.exp (angle G z y) := by
  rw [angle, Circle.exp_arg, mul_inv_cancel_left]

theorem isOpen_angleDomain {G : N → Circle} (hG : Continuous G) (z : Circle) :
    IsOpen (angleDomain G z) :=
  Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp (continuous_const.mul hG))

omit [TopologicalSpace N] in
theorem mem_angleDomain (G : N → Circle) (x : N) : x ∈ angleDomain G (G x) := by
  simp [angleDomain, Complex.one_mem_slitPlane]

theorem contMDiffOn_angle {G : N → Circle} (hG : ContMDiff I (𝓡 1) ∞ G) (z : Circle) :
    ContMDiffOn I 𝓘(ℝ) ∞ (angle G z) (angleDomain G z) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => ((z⁻¹ * G y : Circle) : ℂ) := by
    have h2 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => ((z⁻¹ : Circle) : ℂ) * (G y : ℂ) := by
      have h3 : ContDiff ℝ ∞ fun w : ℂ => ((z⁻¹ : Circle) : ℂ) * w :=
        contDiff_const.mul contDiff_id
      exact h3.contMDiff.comp ((contMDiff_coe_sphere (n := 1) (E := ℂ)).comp hG)
    exact h2
  intro y hy
  have harg : ContDiffAt ℝ ∞ Complex.arg ((z⁻¹ * G y : Circle) : ℂ) := by
    have h2 : ContDiffAt ℝ ∞ (fun w => (Complex.log w).im) ((z⁻¹ * G y : Circle) : ℂ) := by
      have h3 : ContDiffAt ℝ ∞ Complex.log ((z⁻¹ * G y : Circle) : ℂ) :=
        (Complex.contDiffAt_log hy).restrict_scalars ℝ
      exact Complex.imCLM.contDiff.contDiffAt.comp _ h3
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun w => (Complex.log_im w).symm)
  exact (harg.contMDiffAt.comp y (h1 y)).contMDiffWithinAt

variable [IsManifold I ∞ N]

theorem isOpen_setOf_mfderiv_add_smul_ne_zero {θ ρ : N → ℝ} {O : Set N} (hO : IsOpen O)
    (hθ : ContMDiffOn I 𝓘(ℝ) ∞ θ O) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) :
    IsOpen {p : ℝ × N | p.2 ∈ O ∧ mfderiv I 𝓘(ℝ) (fun y => θ y + p.1 * ρ y) p.2 ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s₀, x₀⟩ ⟨hx₀, hne⟩
  let e := extChartAt I x₀
  let S : Set E := e.target ∩ e.symm ⁻¹' O
  have hSud : UniqueDiffOn ℝ S := by
    have h1 : S = e.target ∩ e.symm ⁻¹' O := rfl
    intro v hv
    have h2 : v ∈ e.target := hv.1
    have h3 : UniqueDiffWithinAt ℝ (range I) v :=
      I.uniqueDiffOn v (extChartAt_target_subset_range x₀ h2)
    have h4 : e.symm ⁻¹' O ∈ 𝓝[range I] v := by
      have h5 : ContinuousWithinAt e.symm (range I) v := by
        have h6 := (continuousOn_extChartAt_symm (I := I) x₀) v h2
        exact h6.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem h2)
      exact h5.preimage_mem_nhdsWithin (hO.mem_nhds hv.2)
    have h7 : S ∈ 𝓝[range I] v :=
      inter_mem (extChartAt_target_mem_nhdsWithin_of_mem h2) h4
    obtain ⟨W, hW, hvW, hWS⟩ := mem_nhdsWithin.1 h7
    refine UniqueDiffWithinAt.mono ?_ (show range I ∩ W ⊆ S by rwa [inter_comm])
    exact h3.inter (hW.mem_nhds hvW)
  have hc (τ : N → ℝ) (hτ : ContMDiffOn I 𝓘(ℝ) ∞ τ O) : ContDiffOn ℝ ∞ (τ ∘ e.symm) S := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target := contMDiffOn_extChartAt_symm x₀
    exact contMDiffOn_iff_contDiffOn.1
      (hτ.comp (h1.mono inter_subset_left) fun v hv => hv.2)
  let Dθ : E → E →L[ℝ] ℝ := fderivWithin ℝ (θ ∘ e.symm) S
  let Dρ : E → E →L[ℝ] ℝ := fderivWithin ℝ (ρ ∘ e.symm) S
  have hDθ : ContinuousOn Dθ S := (hc θ hθ).continuousOn_fderivWithin hSud (by simp)
  have hDρ : ContinuousOn Dρ S :=
    (hc ρ hρ.contMDiffOn).continuousOn_fderivWithin hSud (by simp)
  let V : Set N := e.source ∩ O
  have hVo : IsOpen V := (isOpen_extChartAt_source x₀).inter hO
  have hmem (x : N) (hx : x ∈ V) : e x ∈ S :=
    ⟨e.map_source hx.1, by
      change e.symm (e x) ∈ O
      rw [e.left_inv hx.1]
      exact hx.2⟩
  have key (s : ℝ) (x : N) (hx : x ∈ V) :
      mfderiv I 𝓘(ℝ) (fun y => θ y + s * ρ y) x ≠ 0 ↔ Dθ (e x) + s • Dρ (e x) ≠ 0 := by
    have hτ : ContMDiffOn I 𝓘(ℝ) ∞ (fun y => θ y + s * ρ y) O := by
      have h1 : ContDiff ℝ ∞ fun r : ℝ => s * r := contDiff_const.mul contDiff_id
      exact hθ.add (h1.contMDiff.comp_contMDiffOn hρ.contMDiffOn)
    let τ : N → ℝ := fun y => θ y + s * ρ y
    have hsum : fderivWithin ℝ (τ ∘ e.symm) S (e x) = Dθ (e x) + s • Dρ (e x) := by
      have h1 : DifferentiableWithinAt ℝ (θ ∘ e.symm) S (e x) :=
        ((hc θ hθ) _ (hmem x hx)).differentiableWithinAt (by simp)
      have h2 : DifferentiableWithinAt ℝ (ρ ∘ e.symm) S (e x) :=
        ((hc ρ hρ.contMDiffOn) _ (hmem x hx)).differentiableWithinAt (by simp)
      have h3 : τ ∘ e.symm = (θ ∘ e.symm) + fun v => s * (ρ ∘ e.symm) v := rfl
      rw [h3, fderivWithin_add (hSud _ (hmem x hx)) h1 (h2.const_mul s),
        fderivWithin_const_mul (hSud _ (hmem x hx)) h2]
    have hxs : x ∈ (chartAt H x₀).source := by
      rw [← extChartAt_source I]
      exact hx.1
    have hτx : MDifferentiableAt I 𝓘(ℝ) τ x :=
      ((hτ x hx.2).contMDiffAt (hO.mem_nhds hx.2)).mdifferentiableAt (by simp)
    have he : MDifferentiableAt I 𝓘(ℝ, E) e x := mdifferentiableAt_extChartAt hxs
    have hfd : DifferentiableWithinAt ℝ (τ ∘ e.symm) S (e x) :=
      ((hc τ hτ) _ (hmem x hx)).differentiableWithinAt (by simp)
    have hchain : mfderiv I 𝓘(ℝ) τ x =
        (fderivWithin ℝ (τ ∘ e.symm) S (e x)).comp (mfderiv I 𝓘(ℝ, E) e x) := by
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ) (τ ∘ e.symm) S (e x)
          (fderivWithin ℝ (τ ∘ e.symm) S (e x)) :=
        hfd.hasFDerivWithinAt.hasMFDerivWithinAt
      have h2 : HasMFDerivWithinAt I 𝓘(ℝ, E) e V x (mfderiv I 𝓘(ℝ, E) e x) :=
        he.hasMFDerivAt.hasMFDerivWithinAt
      have h3 := h1.comp x h2 fun y hy => hmem y hy
      have h4 := h3.hasMFDerivAt (hVo.mem_nhds hx)
      have h5 : (τ ∘ e.symm) ∘ e =ᶠ[𝓝 x] τ := by
        filter_upwards [hVo.mem_nhds hx] with y hy
        simp only [comp_apply, e.left_inv hy.1]
      exact (h4.congr_of_eventuallyEq h5.symm).mfderiv
    have hinv := isInvertible_mfderiv_extChartAt (I := I) hx.1
    change mfderiv I 𝓘(ℝ) τ x ≠ 0 ↔ _
    rw [hchain, hsum, not_iff_not]
    constructor
    · intro h0
      obtain ⟨A, hA⟩ := hinv
      have hsur : Surjective (mfderiv I 𝓘(ℝ, E) e x) := hA ▸ A.surjective
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, hw⟩ := hsur v
      exact (congrArg (Dθ (e x) + s • Dρ (e x)) hw).symm.trans (DFunLike.congr_fun h0 w)
    · intro h0
      rw [h0]
      exact ContinuousLinearMap.zero_comp _
  let Φ : ℝ × N → E →L[ℝ] ℝ := fun p => Dθ (e p.2) + p.1 • Dρ (e p.2)
  have hΦ : ContinuousOn Φ (univ ×ˢ V) := by
    have he : ContinuousOn (fun p : ℝ × N => e p.2) (univ ×ˢ V) :=
      (continuousOn_extChartAt x₀).comp continuousOn_snd fun p hp => hp.2.1
    have hm : MapsTo (fun p : ℝ × N => e p.2) (univ ×ˢ V) S := fun p hp => hmem _ hp.2
    exact (hDθ.comp he hm).add (continuousOn_fst.smul (hDρ.comp he hm))
  have hx₀V : x₀ ∈ V := ⟨mem_extChartAt_source x₀, hx₀⟩
  have h0 : Φ (s₀, x₀) ≠ 0 := (key s₀ x₀ hx₀V).1 hne
  have hopen : IsOpen ((univ ×ˢ V) ∩ Φ ⁻¹' {0}ᶜ) :=
    hΦ.isOpen_inter_preimage (isOpen_univ.prod hVo) isOpen_compl_singleton
  refine mem_of_superset (hopen.mem_nhds ⟨⟨mem_univ _, hx₀V⟩, h0⟩) fun p hp => ?_
  exact ⟨hp.1.2.2, (key p.1 p.2 hp.1.2).2 hp.2⟩

end Regular

section Perturbation

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))}

def perturb (g : C(M, Circle)) (ρ : C(M, ℝ)) (s : ℝ) : C(M, Circle) :=
  ⟨fun x => g x * Circle.exp (s * ρ x),
    g.continuous.mul (Circle.exp.continuous.comp (continuous_const.mul ρ.continuous))⟩

theorem contMDiff_perturb {g : C(M, Circle)} {ρ : C(M, ℝ)}
    (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g)
    (hρ : ContMDiff (manifoldModel (k + 1)) 𝓘(ℝ) ∞ ρ) (s : ℝ) :
    ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ (perturb g ρ s) := by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => s * r := contDiff_const.mul contDiff_id
  exact hg.mul (contMDiff_circleExp.comp (h1.contMDiff.comp hρ))

theorem isOpen_setOf_surjective_perturb {g : C(M, Circle)} {ρ : C(M, ℝ)}
    (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g)
    (hρ : ContMDiff (manifoldModel (k + 1)) 𝓘(ℝ) ∞ ρ) :
    IsOpen {p : ℝ × M | Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) (perturb g ρ p.1) p.2)} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s₁, x₁⟩ h1
  let z := g x₁
  let O := angleDomain g z
  have hO : IsOpen O := isOpen_angleDomain g.continuous z
  have hθ : ContMDiffOn (manifoldModel (k + 1)) 𝓘(ℝ) ∞ (angle g z) O := contMDiffOn_angle hg z
  have key (s : ℝ) (x : M) (hx : x ∈ O) :
      Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) (perturb g ρ s) x) ↔
        mfderiv (manifoldModel (k + 1)) 𝓘(ℝ) (fun y => angle g z y + s * ρ y) x ≠ 0 := by
    have h2 : ContDiff ℝ ∞ fun r : ℝ => s * r := contDiff_const.mul contDiff_id
    have h3 : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ) ∞ (fun y => angle g z y + s * ρ y) x :=
      ((hθ x hx).contMDiffAt (hO.mem_nhds hx)).add (h2.contMDiff.comp hρ x)
    refine surjective_mfderiv_iff_of_eventuallyEq_exp (z := z)
      ((contMDiff_perturb hg hρ s x).mdifferentiableAt (by simp))
      (h3.mdifferentiableAt (by simp)) (Eventually.of_forall fun y => ?_)
    change g y * Circle.exp (s * ρ y) = z * Circle.exp (angle g z y + s * ρ y)
    rw [Circle.exp_add, ← mul_assoc, ← eq_mul_exp_angle]
  have hx₁ : x₁ ∈ O := mem_angleDomain g x₁
  have hopen := isOpen_setOf_mfderiv_add_smul_ne_zero (I := manifoldModel (k + 1)) hO hθ hρ
  refine mem_of_superset (hopen.mem_nhds ⟨hx₁, (key s₁ x₁ hx₁).1 h1⟩) fun p hp => ?_
  exact (key p.1 p.2 hp.1).2 hp.2

theorem volume_critical_angles {g : C(M, Circle)}
    (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g) :
    volume {t : ℝ | ∃ x, (manifoldModel (k + 1)).IsInteriorPoint x ∧ g x = Circle.exp t ∧
      ¬ Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) g x)} = 0 := by
  let I := manifoldModel (k + 1)
  let N : Opens M := ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp)⟩
  have hloc (x₀ : N) : ∃ V : Set N, IsOpen V ∧ x₀ ∈ V ∧
      volume {t : ℝ | ∃ x ∈ V, g x.1 = Circle.exp t ∧ ¬ Surjective (mfderiv I (𝓡 1) g x.1)} = 0 := by
    let e := extChartAt I x₀.1
    let z := g x₀.1
    let O := angleDomain g z
    have hO : IsOpen O := isOpen_angleDomain g.continuous z
    have hθ : ContMDiffOn I 𝓘(ℝ) ∞ (angle g z) O := contMDiffOn_angle hg z
    let S : Set (Fin (k + 1) → ℝ) := interior e.target ∩ e.symm ⁻¹' O
    have hS : IsOpen S :=
      ((continuousOn_extChartAt_symm (I := I) x₀.1).mono interior_subset).isOpen_inter_preimage
        isOpen_interior hO
    have hsm : ContDiffOn ℝ ∞ (angle g z ∘ e.symm) S := by
      have h1 : ContMDiffOn 𝓘(ℝ, Fin (k + 1) → ℝ) I ∞ e.symm e.target :=
        contMDiffOn_extChartAt_symm x₀.1
      exact contMDiffOn_iff_contDiffOn.1
        (hθ.comp (h1.mono (inter_subset_left.trans interior_subset)) fun v hv => hv.2)
    let V : Set N := {x | x.1 ∈ e.source ∧ e x.1 ∈ S}
    have hV : IsOpen V := by
      have h1 : IsOpen (e.source ∩ e ⁻¹' S) :=
        (continuousOn_extChartAt x₀.1).isOpen_inter_preimage (isOpen_extChartAt_source x₀.1) hS
      exact h1.preimage continuous_subtype_val
    have hx₀ : x₀ ∈ V := by
      have h1 : x₀.1 ∈ e.source := mem_extChartAt_source x₀.1
      refine ⟨h1, ?_, ?_⟩
      · exact (I.isInteriorPoint_iff).1 x₀.2
      · change e.symm (e x₀.1) ∈ O
        rw [e.left_inv h1]
        exact mem_angleDomain g x₀.1
    refine ⟨V, hV, hx₀, ?_⟩
    let crit : Set ℝ := (angle g z ∘ e.symm) ''
      (S ∩ {v | ¬ Surjective (fderiv ℝ (angle g z ∘ e.symm) v)})
    have hcrit : volume crit = 0 :=
      OAI.Analysis.Sard.measure_criticalValues volume _ S hS fun v hv =>
        hsm.contDiffAt (hS.mem_nhds hv)
    let a : ℝ := Complex.arg (z : ℂ)
    have hz : Circle.exp a = z := Circle.exp_arg z
    refine measure_mono_null (t := ⋃ n : ℤ, (fun c => c - (a + n * (2 * Real.pi))) ⁻¹' crit)
      ?_ (measure_iUnion_null fun n => ?_)
    · rintro t ⟨x, ⟨hxs, hxS⟩, hxt, hcr⟩
      have hxO : x.1 ∈ O := by
        have := hxS.2
        change e.symm (e x.1) ∈ O at this
        rwa [e.left_inv hxs] at this
      have hexp : Circle.exp t = Circle.exp (a + angle g z x.1) := by
        rw [Circle.exp_add, hz, ← eq_mul_exp_angle, hxt]
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hexp
      refine mem_iUnion.2 ⟨n, ?_⟩
      have hval : t - (a + n * (2 * Real.pi)) = angle g z x.1 := by
        rw [hn]
        ring
      change t - (a + n * (2 * Real.pi)) ∈ crit
      rw [hval]
      refine ⟨e x.1, ⟨hxS, fun hsur => hcr ?_⟩, congrArg (angle g z) (e.left_inv hxs)⟩
      have hxc : x.1 ∈ (chartAt (ManifoldHalfSpace (k + 1)) x₀.1).source := by
        rw [← extChartAt_source I]
        exact hxs
      have he : MDifferentiableAt I 𝓘(ℝ, Fin (k + 1) → ℝ) e x.1 := mdifferentiableAt_extChartAt hxc
      have hdiff : DifferentiableAt ℝ (angle g z ∘ e.symm) (e x.1) :=
        (hsm.contDiffAt (hS.mem_nhds hxS)).differentiableAt (by simp)
      have hθx : MDifferentiableAt I 𝓘(ℝ) (angle g z) x.1 :=
        ((hθ x.1 hxO).contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp)
      have heq : angle g z =ᶠ[𝓝 x.1] (angle g z ∘ e.symm) ∘ e := by
        filter_upwards [(isOpen_extChartAt_source x₀.1).mem_nhds hxs] with y hy
        simp only [comp_apply, e.left_inv hy]
      have hchain : mfderiv I 𝓘(ℝ) (angle g z) x.1 =
          (fderiv ℝ (angle g z ∘ e.symm) (e x.1)).comp
            (mfderiv I 𝓘(ℝ, Fin (k + 1) → ℝ) e x.1) := by
        have h1 := hdiff.hasFDerivAt.hasMFDerivAt.comp x.1 he.hasMFDerivAt
        exact (h1.congr_of_eventuallyEq heq).mfderiv
      refine (surjective_mfderiv_iff_of_eventuallyEq_exp (z := z)
        ((hg x.1).mdifferentiableAt (by simp)) hθx
        (Eventually.of_forall (eq_mul_exp_angle g z))).2 fun h0 => ?_
      obtain ⟨A, hA⟩ := isInvertible_mfderiv_extChartAt (I := I) hxs
      have hsurA : Surjective (mfderiv I 𝓘(ℝ, Fin (k + 1) → ℝ) e x.1) := hA ▸ A.surjective
      have hzero : fderiv ℝ (angle g z ∘ e.symm) (e x.1) = 0 := by
        refine ContinuousLinearMap.ext fun v => ?_
        obtain ⟨w, hw⟩ := hsurA v
        exact (congrArg (fderiv ℝ (angle g z ∘ e.symm) (e x.1)) hw).symm.trans
          (DFunLike.congr_fun (hchain.symm.trans h0) w)
      obtain ⟨w, hw⟩ := hsur 1
      rw [hzero] at hw
      exact zero_ne_one hw
    · rw [show (fun c => c - (a + n * (2 * Real.pi))) ⁻¹' crit =
          (fun c => c + -(a + n * (2 * Real.pi))) ⁻¹' crit from
        preimage_congr fun c => by rw [sub_eq_add_neg], measure_preimage_add_right]
      exact hcrit
  choose V hV hxV h0 using hloc
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable V hV
  have hcov (x : N) : ∃ x₀ ∈ T, x ∈ V x₀ := by
    have h1 : x ∈ ⋃ i, V i := mem_iUnion.2 ⟨x, hxV x⟩
    rw [← hTU] at h1
    simpa only [mem_iUnion, exists_prop] using h1
  refine measure_mono_null (t := ⋃ x₀ ∈ T,
    {t : ℝ | ∃ x ∈ V x₀, g x.1 = Circle.exp t ∧ ¬ Surjective (mfderiv I (𝓡 1) g x.1)}) ?_
    ((measure_biUnion_null_iff hT).2 fun x₀ _ => h0 x₀)
  rintro t ⟨x, hx, hxt, hcr⟩
  obtain ⟨x₀, hx₀, hxx⟩ := hcov ⟨x, hx⟩
  exact mem_iUnion₂.2 ⟨x₀, hx₀, ⟨x, hx⟩, hxx, hxt, hcr⟩

theorem exists_regular_homotopicRel {B : CompactManifold.{u} (closedModel k)}
    (β : BoundaryParametrization B M) (g : C(M, Circle))
    (hg : ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g)
    (hsub : ∀ b, Surjective (mfderiv (closedModel k) (𝓡 1) (fun c => g (β c)) b)) :
    ∃ g' : C(M, Circle), ContMDiff (manifoldModel (k + 1)) (𝓡 1) ∞ g' ∧
      (∀ x, g' x = 1 → Surjective (mfderiv (manifoldModel (k + 1)) (𝓡 1) g' x)) ∧
      (∀ b, g' (β b) = g (β b)) ∧
      g.HomotopicRel g' ((manifoldModel (k + 1)).boundary M) := by
  let I := manifoldModel (k + 1)
  have hbd := isClosed_boundary β
  let zρ : C(M, ℝ) := ContinuousMap.const M 0
  have hzρ : ContMDiff I 𝓘(ℝ) ∞ zρ := contMDiff_const
  have h0g : perturb g zρ 0 = g := ContinuousMap.ext fun x => by
    change g x * Circle.exp (0 * 0) = g x
    rw [zero_mul, Circle.exp_zero, mul_one]
  let R : Set M := {x | Surjective (mfderiv I (𝓡 1) g x)}
  have hR : IsOpen R := by
    have h1 := isOpen_setOf_surjective_perturb hg hzρ
    have h2 : IsOpen ((fun x : M => ((0 : ℝ), x)) ⁻¹'
        {p : ℝ × M | Surjective (mfderiv I (𝓡 1) (perturb g zρ p.1) p.2)}) :=
      h1.preimage (continuous_const.prodMk continuous_id)
    have h3 : (fun x : M => ((0 : ℝ), x)) ⁻¹'
        {p : ℝ × M | Surjective (mfderiv I (𝓡 1) (perturb g zρ p.1) p.2)} = R := by
      ext x
      change Surjective (mfderiv I (𝓡 1) (perturb g zρ 0) x) ↔ _
      rw [h0g]
      rfl
    rwa [h3] at h2
  have hbR : I.boundary M ⊆ R := by
    intro x hx
    rw [← β.range_eq] at hx
    obtain ⟨b, rfl⟩ := hx
    have h1 := mfderiv_comp b (I'' := 𝓡 1) (g := g) (f := β)
      ((hg (β b)).mdifferentiableAt (by simp))
      ((β.isSmoothEmbedding.contMDiff b).mdifferentiableAt (by simp))
    intro v
    obtain ⟨w, hw⟩ := hsub b v
    refine ⟨mfderiv (closedModel k) I β b w, ?_⟩
    have h2 := DFunLike.congr_fun h1 w
    exact h2.symm.trans hw
  obtain ⟨W, hW, hbW, hWR⟩ := normal_exists_closure_subset hbd hR hbR
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (M := M)
    (n := ⊤) hbd hW.isClosed_compl (disjoint_left.2 fun x hx hxW => hxW (hbW hx))
  let ρc : C(M, ℝ) := ⟨ρ, ρ.contMDiff.continuous⟩
  have hρ : ContMDiff I 𝓘(ℝ) ∞ ρc := ρ.contMDiff
  have h0 (x : M) : perturb g ρc 0 x = g x := by
    change g x * Circle.exp (0 * ρ x) = g x
    rw [zero_mul, Circle.exp_zero, mul_one]
  have h0' : perturb g ρc 0 = g := ContinuousMap.ext h0
  have htube : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ closure W,
      Surjective (mfderiv I (𝓡 1) (perturb g ρc s) x) := by
    refine isClosed_closure.isCompact.eventually_forall_of_forall_eventually fun x hx => ?_
    refine (isOpen_setOf_surjective_perturb hg hρ).mem_nhds ?_
    change Surjective (mfderiv I (𝓡 1) (perturb g ρc 0) x)
    rw [h0']
    exact hWR hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 htube
  have hex : ∃ t : ℝ, t ∈ Ioo (-δ) δ ∧
      t ∉ {t : ℝ | ∃ x, I.IsInteriorPoint x ∧ g x = Circle.exp t ∧
        ¬ Surjective (mfderiv I (𝓡 1) g x)} := by
    by_contra hcon
    push Not at hcon
    have h1 : volume (Ioo (-δ) δ) = 0 :=
      measure_mono_null (fun t ht => hcon t ht) (volume_critical_angles hg)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  obtain ⟨t, ht, hcr⟩ := hex
  let s : ℝ := -t
  have hs : dist s 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_neg, abs_lt]
    exact ht
  have hρb (x : M) (hx : x ∈ I.boundary M) : ρ x = 0 :=
    (eventually_nhdsSet_iff_forall.1 hρ0 x hx).self_of_nhds
  have hagree (r : ℝ) (x : M) (hx : x ∈ I.boundary M) : perturb g ρc r x = g x := by
    change g x * Circle.exp (r * ρ x) = g x
    rw [hρb x hx, mul_zero, Circle.exp_zero, mul_one]
  refine ⟨perturb g ρc s, contMDiff_perturb hg hρ s, fun x hx => ?_, fun b => ?_, ?_⟩
  · by_cases hxW : x ∈ closure W
    · exact hball hs x hxW
    have hx1 : ρ x = 1 :=
      (eventually_nhdsSet_iff_forall.1 hρ1 x fun h => hxW (subset_closure h)).self_of_nhds
    have hxi : I.IsInteriorPoint x := by
      rw [I.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => hxW (subset_closure (hbW hb))
    have hgx : g x = Circle.exp t := by
      change g x * Circle.exp (s * ρ x) = 1 at hx
      rw [hx1, mul_one, show s = -t from rfl, Circle.exp_neg] at hx
      exact mul_inv_eq_one.1 hx
    have hsur : Surjective (mfderiv I (𝓡 1) g x) := by
      by_contra h
      exact hcr ⟨x, hxi, hgx, h⟩
    let z := g x
    have hθ : ContMDiffAt I 𝓘(ℝ) ∞ (angle g z) x :=
      (contMDiffOn_angle hg z x (mem_angleDomain g x)).contMDiffAt
        ((isOpen_angleDomain g.continuous z).mem_nhds (mem_angleDomain g x))
    have h1 := (surjective_mfderiv_iff_of_eventuallyEq_exp (z := z)
      ((hg x).mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp))
      (Eventually.of_forall (eq_mul_exp_angle g z))).1 hsur
    have h2 : perturb g ρc s =ᶠ[𝓝 x]
        fun y => (z * Circle.exp s) * Circle.exp (angle g z y) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxW] with y hy
      have hy1 : ρ y = 1 :=
        (eventually_nhdsSet_iff_forall.1 hρ1 y fun h => hy (subset_closure h)).self_of_nhds
      change g y * Circle.exp (s * ρ y) = _
      rw [hy1, mul_one, mul_right_comm, ← eq_mul_exp_angle]
    exact (surjective_mfderiv_iff_of_eventuallyEq_exp
      ((contMDiff_perturb hg hρ s x).mdifferentiableAt (by simp))
      (hθ.mdifferentiableAt (by simp)) h2).2 h1
  · refine hagree s _ ?_
    rw [← β.range_eq]
    exact mem_range_self b
  · have hc : Continuous fun p : unitInterval × M => perturb g ρc ((p.1 : ℝ) * s) p.2 := by
      refine (g.continuous.comp continuous_snd).mul (Circle.exp.continuous.comp ?_)
      exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
        (ρc.continuous.comp continuous_snd)
    refine ⟨{ toFun := fun p => perturb g ρc ((p.1 : ℝ) * s) p.2
              continuous_toFun := hc
              map_zero_left := fun x => ?_
              map_one_left := fun x => ?_
              prop' := fun r x hx => hagree _ x hx }⟩
    · change perturb g ρc ((0 : ℝ) * s) x = g x
      rw [zero_mul, h0']
    · change perturb g ρc ((1 : ℝ) * s) x = perturb g ρc s x
      rw [one_mul]

end Perturbation

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 1))} {f : C(M, Circle)}
  {B : CompactManifold.{u} (closedModel k)} {β : BoundaryParametrization B M}

theorem exists_height (C : CircleCover f) (g : C(M, Circle)) {S : Set M}
    (h : f.HomotopicRel g S) :
    ∃ height : C(C.total, ℝ), (∀ x, Circle.exp (height x) = g (C.proj x)) ∧
      ∀ (γ : C.group) (x : C.total),
        height (γ • x) = height x + 2 * Real.pi * (Multiplicative.toAdd (C.degree γ) : ℤ) := by
  obtain ⟨H⟩ := h
  let K : C(unitInterval × C.total, Circle) :=
    ⟨fun p => H (p.1, C.proj p.2),
      H.continuous.comp (continuous_fst.prodMk (C.proj.continuous.comp continuous_snd))⟩
  have cov := Circle.isCoveringMap_exp
  have h0 : ∀ a, K (0, a) = Circle.exp (C.height a) := fun a => by
    change H (0, C.proj a) = _
    rw [H.apply_zero, C.exp_height]
  let L := IsCoveringMap.liftHomotopy cov K C.height h0
  have hL (p : unitInterval × C.total) : Circle.exp (L p) = K p :=
    congrFun (IsCoveringMap.liftHomotopy_lifts cov K C.height h0) p
  have hL0 (a : C.total) : L (0, a) = C.height a :=
    IsCoveringMap.liftHomotopy_zero cov K C.height h0 a
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_, fun γ x => ?_⟩
  · change Circle.exp (L (1, x)) = g (C.proj x)
    rw [hL]
    exact H.apply_one _
  · have hproj : C.proj (γ • x) = C.proj x :=
      (C.isQuotientCoveringMap.apply_eq_iff_mem_orbit).2 ⟨γ, rfl⟩
    let n : ℤ := Multiplicative.toAdd (C.degree γ)
    let g₁ : unitInterval → ℝ := fun t => L (t, γ • x)
    let g₂ : unitInterval → ℝ := fun t => L (t, x) + 2 * Real.pi * (n : ℝ)
    have hg₁ : Continuous g₁ := L.continuous.comp (continuous_id.prodMk continuous_const)
    have hg₂ : Continuous g₂ :=
      (L.continuous.comp (continuous_id.prodMk continuous_const)).add continuous_const
    have hper (y : ℝ) : Circle.exp (y + 2 * Real.pi * (n : ℝ)) = Circle.exp y := by
      rw [mul_comm]
      exact Circle.periodic_exp.int_mul n y
    have heq : Circle.exp ∘ g₁ = Circle.exp ∘ g₂ := by
      funext t
      change Circle.exp (L (t, γ • x)) = Circle.exp (L (t, x) + 2 * Real.pi * (n : ℝ))
      rw [hper, hL, hL]
      change H (t, C.proj (γ • x)) = H (t, C.proj x)
      rw [hproj]
    have h1 : g₁ 0 = g₂ 0 := by
      change L (0, γ • x) = L (0, x) + 2 * Real.pi * (n : ℝ)
      rw [hL0, hL0, C.height_smul]
    exact congrFun (IsCoveringMap.eq_of_comp_eq cov hg₁ hg₂ heq 0 h1) 1

theorem exists_splitting
    (hf : IsSmoothFiberBundle (closedModel k) (closedModel (k - 1))
      (f.comp ⟨β, β.isSmoothEmbedding.contMDiff.continuous⟩))
    (C : CircleCover f) : Nonempty (Splitting β C) := by
  obtain ⟨hp, hps⟩ := contMDiff_and_surjective_mfderiv_of_isSmoothFiberBundle hf
  obtain ⟨g, hg, hfg⟩ := exists_contMDiff_homotopicRel β f hp
  have hagree (b : B) : g (β b) = f (β b) := by
    obtain ⟨H⟩ := hfg
    have hb : β b ∈ (manifoldModel (k + 1)).boundary M := by
      rw [← β.range_eq]
      exact mem_range_self b
    rw [← H.apply_one]
    exact H.prop 1 _ hb
  have hsub (b : B) : Surjective (mfderiv (closedModel k) (𝓡 1) (fun c => g (β c)) b) := by
    rw [show (fun c => g (β c)) = f.comp ⟨β, β.isSmoothEmbedding.contMDiff.continuous⟩ from
      funext hagree]
    exact hps b
  obtain ⟨g', hg', hreg, hag', hgg'⟩ := exists_regular_homotopicRel β g hg hsub
  have hfg' := hfg.trans hgg'
  obtain ⟨height, he, hs⟩ := exists_height C g' hfg'
  refine ⟨⟨g', hg', hreg, fun b _ => ?_, hfg', height, he, hs⟩⟩
  have h1 : (g' ∘ β) = (fun c => g (β c)) := funext hag'
  rw [h1]
  exact hsub b

end Novikov.Fibering.ChapterII
