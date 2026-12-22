module

public import Novikov.TopologicalBordism.CollapseStable
public import Novikov.TopologicalBordism.PowerLoop
public import Novikov.TopologicalBordism.SmoothTransverse
public import Novikov.TopologicalBordism.BordismFilling
public import Novikov.TopologicalBordism.Boundaryless
public import Novikov.Microbundle.AppendixA
public import Novikov.TransverseAdBorel
public import Novikov.GoodZeroSet

@[expose] public section

noncomputable section

open Set Function Filter Topology CategoryTheory
open OAI.Topology.SingularHomology
open scoped unitInterval Topology.Homotopy ContDiff Manifold

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

theorem compatibleLocalClasses_pointClass {d : ℕ} {M : Type} [TopologicalSpace M]
    (c : Chains ℤ M d) (hc : c ∈ (singularComplex ℤ M).cycles d) :
    CompatibleLocalClasses d (fun x => pointClass d c hc x) := by
  refine fun x => ⟨univ, univ_mem, fun C _ _ => ?_⟩
  refine ⟨(Chains.supportedComplex ℤ Cᶜ).projection.homologyMap d
    ((singularComplex ℤ M).cycleClass c hc), fun y hy => ?_⟩
  change (Relative.inducedMap ℤ Cᶜ ({y}ᶜ : Set M) (ContinuousMap.id M) _).homologyMap d
    ((Chains.supportedComplex ℤ Cᶜ).projection.homologyMap d
      ((singularComplex ℤ M).cycleClass c hc)) = pointClass d c hc y
  unfold pointClass
  erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
  refine congrArg ((Relative.complex ℤ ({y}ᶜ : Set M)).quotientMap d) (Subtype.ext ?_)
  change (Chains.supportedComplex ℤ ({y}ᶜ : Set M)).projection.f d
    (Chains.push ℤ (ContinuousMap.id M) d c) = _
  rw [push_id]

def boxClamp {m : ℕ} (a w y : Fin m → ℝ) : Fin m → I :=
  fun i => projIcc 0 1 zero_le_one ((y i - a i) / w i)

theorem continuous_boxClamp {m : ℕ} {Z : Type} [TopologicalSpace Z] {a w y : Z → Fin m → ℝ}
    (ha : Continuous a) (hw : Continuous w) (hy : Continuous y) (h0 : ∀ z i, w z i ≠ 0) :
    Continuous fun z => boxClamp (a z) (w z) (y z) :=
  continuous_pi fun i => continuous_projIcc.comp
    ((((continuous_apply i).comp hy).sub ((continuous_apply i).comp ha)).div
      ((continuous_apply i).comp hw) fun z => h0 z i)

theorem boxClamp_mem_boundary {m : ℕ} {a w y : Fin m → ℝ} (hw : ∀ i, 0 < w i) (i : Fin m)
    (h : y i ≤ a i ∨ a i + w i ≤ y i) : boxClamp a w y ∈ Cube.boundary (Fin m) := by
  refine ⟨i, ?_⟩
  rcases h with h | h
  · left
    exact projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (hw i).le)
  · right
    refine projIcc_of_right_le zero_le_one ((one_le_div (hw i)).mpr (by linarith))

theorem boxClamp_coe {m : ℕ} {a w y : Fin m → ℝ} (hw : ∀ i, 0 < w i) (i : Fin m)
    (h1 : a i ≤ y i) (h2 : y i ≤ a i + w i) : (boxClamp a w y i : ℝ) = (y i - a i) / w i := by
  have h : (y i - a i) / w i ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) (hw i).le, (div_le_one (hw i)).mpr (by linarith)⟩
  change (projIcc (0 : ℝ) 1 zero_le_one _ : ℝ) = _
  rw [projIcc_of_mem zero_le_one h]

theorem exists_le_abs_of_le_norm {m : ℕ} (hm : 0 < m) {R : ℝ} {y : Fin m → ℝ} (h : R ≤ ‖y‖)
    (hR : 0 < R) : ∃ i, R ≤ |y i| := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_contra c
  refine absurd h (not_le.mpr ((pi_norm_lt_iff hR).mpr fun i => ?_))
  rw [Real.norm_eq_abs]
  exact not_le.mp fun hi => c ⟨i, hi⟩

theorem exists_isMicrobundleTransverse_of_piece {d k : ℕ} (hd : 0 < d) {Y : Type}
    [TopologicalSpace Y] (f : C(Fin (d + k) → ℝ, Y)) {Z : Set Y} (ξ : NormalMicrobundle Z k)
    {L : Set (Fin (d + k) → ℝ)} (ν : NormalMicrobundle L k) (h : IsTransversePiece f ξ ν)
    (hL : L = f ⁻¹' Z) [ChartedSpace (Fin d → ℝ) L] :
    letI := boundarylessCharts (M := Fin (d + k) → ℝ) (Homeomorph.refl (Fin (d + k) → ℝ))
    ∃ ν' : NormalMicrobundle (univ ∩ f ⁻¹' Z) k, ν'.total = ν.total ∧
      (∀ x (h1 : x ∈ ν'.total) (h2 : x ∈ ν.total),
        (ν'.bundle.projection ⟨x, h1⟩).1 = (ν.bundle.projection ⟨x, h2⟩).1) ∧
      IsMicrobundleTransverse (d + k) f ξ univ ν' := by
  let := boundarylessCharts (M := Fin (d + k) → ℝ) (Homeomorph.refl (Fin (d + k) → ℝ))
  have hdk : d + k - k = d := by omega
  have key : ∀ (S : Set (Fin (d + k) → ℝ)), S = L →
      ∃ ν' : NormalMicrobundle S k, ν'.total = ν.total ∧
        (∀ x (h1 : x ∈ ν'.total) (h2 : x ∈ ν.total),
          (ν'.bundle.projection ⟨x, h1⟩).1 = (ν.bundle.projection ⟨x, h2⟩).1) ∧
        ∀ hS : S = univ ∩ f ⁻¹' Z, IsMicrobundleTransverse (d + k) f ξ univ (hS ▸ ν') := by
    rintro S rfl
    refine ⟨ν, rfl, fun _ _ _ => rfl, fun hS => ?_⟩
    have hman : Nonempty (ChartedSpace (ManifoldHalfSpace (d + k - k))
        ↥(univ ∩ f ⁻¹' Z)) := by
      rw [hdk, ← hS]
      let : ChartedSpace (ManifoldHalfSpace d) (Fin d → ℝ) :=
        boundarylessCharts (M := Fin d → ℝ) (Homeomorph.refl (Fin d → ℝ))
      exact ⟨ChartedSpace.comp (ManifoldHalfSpace d) (Fin d → ℝ) S⟩
    have gen : ∀ (T : Set (Fin (d + k) → ℝ)) (hT : S = T),
        Nonempty (ChartedSpace (ManifoldHalfSpace (d + k - k)) T) → T = univ ∩ f ⁻¹' Z →
        ∀ e : T = univ ∩ f ⁻¹' Z, IsMicrobundleTransverse (d + k) f ξ univ (e ▸ hT ▸ ν) := by
      rintro T rfl _ _ e
      subst e
      exact
        { isOpen := isOpen_univ
          total_subset := subset_univ _
          manifold := hman
          mapsTo := h.mapsTo
          projection_comm := h.projection_comm
          fiber_isOpenEmbedding := h.fiber_isOpenEmbedding }
    exact gen S rfl (hS ▸ hman) hS hS
  have hS : univ ∩ f ⁻¹' Z = L := by rw [univ_inter, hL]
  obtain ⟨ν', h1, h2, h3⟩ := key _ hS
  exact ⟨ν', h1, h2, h3 rfl⟩

theorem exists_filling_of_thom (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G]
    (M : ClosedOrientedManifold.{0} d) (f : M.space ⟶ classifyingSpace G)
    (hT : ∀ (k : ℕ) (φ₀ : C(M.space, OrientedBase k)), ∃ s₀ : ℕ, ∀ s, s₀ ≤ s →
      ∀ (γ : C(Fin (d + (k + s)) → ℝ, MicrobundleThomSpace
          (((orientedUniversalTwist (k + s)).universalMicrobundle.comap
            ((orientedBaseStabilizeIter k s).comp φ₀)).prodSpace M.space)))
        (R : ℝ) (hR : 0 < R), (∀ y, R ≤ ‖y‖ → γ y = MicrobundleThomSpace.infinity _) →
      ∀ (g : C(Fin (d + (k + s)) → ℝ,
          MicrobundleThomSpace (orientedThomBundle (k + s) (classifyingSpace G))))
        (hg : ∀ y, R ≤ ‖y‖ → g y = MicrobundleThomSpace.infinity _),
        (∀ y, g y = Option.map (fun q => (q.1.1.2, f q.2)) (γ y)) →
      ∃ (N : ℕ) (_ : 0 < N) (q : ℕ) (Y : Type) (_ : TopologicalSpace Y) (_ : Nonempty Y)
        (ι : C(ThomSpace q (k + s) Y,
          MicrobundleThomSpace (orientedThomBundle (k + s) (classifyingSpace G))))
        (lab : Y → classifyingSpace G)
        (c' : Ω^ (Fin (d + (k + s))) (ThomSpace q (k + s) Y) ThomSpace.base)
        (hι : ∀ t ∈ Cube.boundary (Fin (d + (k + s))), ι (c' t) = MicrobundleThomSpace.infinity _),
        ι ThomSpace.base = MicrobundleThomSpace.infinity _ ∧
        (∀ t, ι t ∈ MicrobundleThomSpace.zeroSection
          (orientedThomBundle (k + s) (classifyingSpace G)) → ThomSpace.height t = 0) ∧
        (∀ P : OrientedPlane q (k + s), ∃ (b : OrientedBase (k + s))
          (F : {v : EuclideanSpace ℝ (Fin q) // P.projection v = v ∧ ‖v‖ < 1} →
            {z : (orientedUniversalTwist (k + s)).Total //
              (orientedUniversalTwist (k + s)).universalMicrobundle.projection z = b}),
          IsOpenEmbedding F ∧
          (∀ h0, (F ⟨0, h0⟩).1 =
            (orientedUniversalTwist (k + s)).universalMicrobundle.sectionMap b) ∧
          ∀ (y : Y) v, ι (ThomSpace.point P v.1 y) = MicrobundleThomSpace.of _ ((F v).1, lab y)) ∧
        (have : Nonempty (Fin (d + (k + s))) := ⟨⟨0, by omega⟩⟩
         loopClass ⟨ι.comp c'.1, hι⟩ = loopClass (cubeLoop g hR hg) ^ N)) :
    ∃ (k : ℕ) (_ : 0 < k) (N : ClosedOrientedManifold.{0} d)
      (_ : PontryaginDef.IsSmoothAtlas N) (g : N.space ⟶ classifyingSpace G),
      Nonempty (TopologicalFilling (Y := classifyingSpace G) (ι := Fin k ⊕ Unit)
        (Sum.elim (fun _ => M) fun _ => N) (Sum.elim (fun _ => 1) fun _ => -1)
        (fun i => match i with
          | Sum.inl _ => f
          | Sum.inr _ => g)) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have := M.hausdorff
  have := M.compact
  let _ := M.charts
  let X : Type := classifyingSpace G
  have : Nonempty X := ⟨(realizationModelIso (groupNerve G)).inv.hom (borelBasePoint G)⟩
  obtain ⟨cM, hcM, hcMc⟩ := (singularComplex ℤ M.space).exists_representative (n + 1)
    (integralAbsoluteHomologyEquiv M.space (n + 1) M.fundamentalClass)
  have hbM : Chains.boundary ℤ n cM = 0 :=
    ((singularComplex ℤ M.space).mem_cycles_succ n cM).mp hcM
  let μ (x : M.space) := pointClass (n + 1) cM hcM x
  have hμg (x : M.space) : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M.space) (n + 1) ≃ₗ[ℤ] ℤ,
      e (μ x) = 1 := by
    obtain ⟨e, he⟩ := M.localOrientation x
    refine ⟨(integralLocalHomologyEquiv M.space x (n + 1)).symm.trans e, ?_⟩
    have h := integralLocalHomologyEquiv_projection M.space x (n + 1) M.fundamentalClass
    rw [← hcMc] at h
    change e ((integralLocalHomologyEquiv M.space x (n + 1)).symm (μ x)) = 1
    rw [show μ x = _ from h.symm, LinearEquiv.symm_apply_apply]
    exact he
  obtain ⟨k₀, φ₀, hcol⟩ :=
    exists_oriented_collapse_stable (n + 1) M.space μ
      (compatibleLocalClasses_pointClass cM hcM) hμg
  obtain ⟨s₀, hT⟩ := hT k₀ φ₀
  obtain ⟨g, R, chL, ν, h, e, o, hfar, -, hpush, hopos, hval, γc, hγc, hgγ⟩ :=
    hcol s₀ (X := X) f.hom
  obtain ⟨N, hN, q, Y, _, _, ι, lb, c', hι, hιbase, hιzero, hιfib, hpi⟩ :=
    hT s₀ le_rfl γc (max R 1) (lt_of_lt_of_le one_pos (le_max_right _ _)) (fun y hy => hγc y ((le_max_left _ _).trans hy)) g
      (fun y hy => hfar y ((le_max_left _ _).trans hy)) hgγ
  clear hT hcol hγc hgγ γc
  let k : ℕ := k₀ + s₀
  let ξ := orientedThomBundle k X
  let L : Set (Fin (n + 1 + k) → ℝ) := g ⁻¹' zeroSection ξ
  have hm0 : 0 < n + 1 + k := by omega
  let R₁ : ℝ := max R 1
  have hR1 : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hg1 (y : Fin (n + 1 + k) → ℝ) (hy : R₁ ≤ ‖y‖) : g y = infinity ξ :=
    hfar y ((le_max_left _ _).trans hy)
  let eC : C(M.space, L) := ⟨e, e.continuous⟩
  let mL : Chains ℤ L (n + 1) := Chains.push ℤ eC (n + 1) cM
  have hmL : mL ∈ (singularComplex ℤ L).cycles (n + 1) := (inducedMap ℤ eC).maps_cycles hcM
  have hmLo (y : L) : pointClass (n + 1) mL hmL y = o y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    refine (pointClass_push (n + 1) eC e.injective cM hcM hmL x).trans ?_
    exact hpush x
  have hmLpos (p : ProductFrame (Subtype.val : L → Fin (n + 1 + k) → ℝ))
      (hp : FiberedFrame ν p) (hP : h.Positive p hp) (u : Fin (n + 1) → ℝ) (x : L)
      (c : p.base u = x) : pointClass (n + 1) mL hmL x = p.sign u • p.classAt u x c := by
    rw [hmLo]
    exact hopos p hp hP u x c
  have : Nonempty (Fin (n + 1 + k)) := ⟨⟨0, hm0⟩⟩
  obtain ⟨g', chL', ν', h', i, e', o', m', hm', he', ho', ho'pos, hm'o, hm'sum, hfar', hnear',
    hval'⟩ := exists_copies (n + 1) k N hm0 g hR1 hg1 ν h mL hmL hmLpos
  obtain ⟨cN, hcN, hcNpow⟩ := exists_copies_loop hm0 hN g g' hR1 hg1 hfar' hnear'
  have hH1 : cN.1.HomotopicRel (ι.comp c'.1) (Cube.boundary (Fin (n + 1 + k))) :=
    Quotient.exact (hcNpow.trans hpi.symm)
  obtain ⟨H⟩ := hH1
  let z : Fin (n + 1 + k) := ⟨0, hm0⟩
  let aB : Fin (n + 1 + k) → ℝ := fun _ => -R₁
  let wB : Fin (n + 1 + k) → ℝ := fun j => if j.val = 0 then 2 * R₁ * N else 2 * R₁
  let δ : ℝ := 1 / (4 * ((n + 1 + k : ℕ) + 1))
  have hδ : 0 < δ := by positivity
  let aA : Fin (n + 1 + k) → ℝ := fun _ => δ
  let wA : Fin (n + 1 + k) → ℝ := fun _ => 2 * δ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hwB (j) : 0 < wB j := by
    change 0 < ite _ _ _
    split
    · exact mul_pos (mul_pos two_pos hR1) (by linarith)
    · exact mul_pos two_pos hR1
  have hwA (j : Fin (n + 1 + k)) : 0 < wA j := mul_pos two_pos hδ
  have hfarc (y : Fin (n + 1 + k) → ℝ) (j₀ : Fin (n + 1 + k))
      (hj : y j₀ ≤ aB j₀ ∨ aB j₀ + wB j₀ ≤ y j₀) : g' y = infinity ξ := by
    refine hfar' y fun j => le_norm_of_le_abs _ j₀ ?_
    have hjN : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    change R₁ ≤ |y j₀ - (if j₀.val = 0 then 2 * R₁ * j.val else 0)|
    by_cases h0 : j₀.val = 0
    · rw [ite_eq_left h0]
      rcases hj with hj | hj
      · change y j₀ ≤ -R₁ at hj
        refine le_abs.mpr (Or.inr ?_)
        nlinarith
      · change -R₁ + (if j₀.val = 0 then 2 * R₁ * N else 2 * R₁) ≤ y j₀ at hj
        rw [ite_eq_left h0] at hj
        refine le_abs.mpr (Or.inl ?_)
        nlinarith
    · rw [ite_eq_right h0, sub_zero]
      rcases hj with hj | hj
      · change y j₀ ≤ -R₁ at hj
        exact le_abs.mpr (Or.inr (by linarith))
      · change -R₁ + (if j₀.val = 0 then 2 * R₁ * N else 2 * R₁) ≤ y j₀ at hj
        rw [ite_eq_right h0] at hj
        exact le_abs.mpr (Or.inl (by linarith))
  have hgc (y : Fin (n + 1 + k) → ℝ) : g' y = cN (boxClamp aB wB y) := by
    by_cases hin : ∀ j, aB j ≤ y j ∧ y j ≤ aB j + wB j
    · rw [hcN]
      refine congrArg g' (funext fun j => ?_)
      have hc (j) := boxClamp_coe hwB j (hin j).1 (hin j).2
      by_cases h0 : j.val = 0
      · have e0 : j = z := Fin.ext h0
        subst e0
        change y z = if z.val = 0 then R₁ * (2 * (N * (boxClamp aB wB y z : ℝ)) - 1) else _
        rw [ite_eq_left (show z.val = 0 from rfl), hc]
        change _ = R₁ * (2 * (N * ((y z - -R₁) / ite _ _ _)) - 1)
        rw [ite_eq_left (show z.val = 0 from rfl)]
        have : (N : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      · change y j = if j.val = 0 then _ else R₁ * (2 * (boxClamp aB wB y j : ℝ) - 1)
        rw [ite_eq_right h0, hc]
        change _ = R₁ * (2 * ((y j - -R₁) / ite _ _ _) - 1)
        rw [ite_eq_right h0]
        field_simp
        ring
    · obtain ⟨j, hj⟩ := not_forall.mp hin
      have hj' : y j ≤ aB j ∨ aB j + wB j ≤ y j := by
        rcases not_and_or.mp hj with h | h
        · exact Or.inl (not_le.mp h).le
        · exact Or.inr (not_le.mp h).le
      rw [hfarc y j hj']
      exact (cN.2 _ (boxClamp_mem_boundary hwB j hj')).symm
  let γ : C(Fin (n + 1 + k) → ℝ, ThomSpace q k Y) :=
    ⟨fun y => c' (boxClamp aA wA y), c'.1.continuous.comp
      (continuous_boxClamp continuous_const continuous_const continuous_id
        fun _ j => (hwA j).ne')⟩
  have hδm : 3 * δ * (n + 1 + k : ℕ) < 1 := by
    have h0 : (0 : ℝ) < 4 * ((n + 1 + k : ℕ) + 1) := by positivity
    change 3 * (1 / (4 * (((n + 1 + k : ℕ) : ℝ) + 1))) * ((n + 1 + k : ℕ) : ℝ) < 1
    rw [mul_one_div, div_mul_eq_mul_div, div_lt_one h0]
    have : (0 : ℝ) ≤ (n + 1 + k : ℕ) := Nat.cast_nonneg _
    linarith
  have hγ (y : Fin (n + 1 + k) → ℝ) (hy : y ∉ openCoordinates (n + 1 + k)) :
      γ y = ThomSpace.base := by
    have h1 : ¬ ∀ j, δ < y j ∧ y j < 3 * δ := fun hin => hy
      ⟨fun j => hδ.trans (hin j).1, by
        refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => (hin j).2.le) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        exact hδm⟩
    obtain ⟨j, hj⟩ := not_forall.mp h1
    refine c'.2 _ (boxClamp_mem_boundary hwA j ?_)
    rcases not_and_or.mp hj with h | h
    · exact Or.inl (not_lt.mp h)
    · refine Or.inr (le_trans (le_of_eq ?_) (not_lt.mp h))
      change δ + 2 * δ = 3 * δ
      ring
  obtain ⟨Z, hZc, hZch, hZsm, γ', ν₁, w, ⟨H3⟩, hZ, hnormal, hfib⟩ :=
    exists_transverse_thomMap (n + 1) k q hm0 γ hγ
  let g₁ : C(Fin (n + 1 + k) → ℝ, MicrobundleThomSpace ξ) := ι.comp γ'
  have hzero (x : Fin (n + 1 + k) → ℝ) (hx : ThomSpace.height (γ' x) = 0) :
      ∀ h1 : ThomSpace.height (γ' x) < 1, γ' x =
        ThomSpace.point (ThomSpace.plane ⟨_, h1⟩) 0 (ThomSpace.label (γ' x)) := by
    intro h1
    have hv : ThomSpace.vector (γ' x) = 0 := by
      rw [← norm_eq_zero, (ThomSpace.data_of_height_lt h1).2.2.2.2, hx]
    have h2 := ThomSpace.point_plane ⟨γ' x, h1⟩
    rw [hv] at h2
    exact h2.symm
  have hmem0 (x : Fin (n + 1 + k) → ℝ) (hx : ThomSpace.height (γ' x) = 0) :
      g₁ x ∈ zeroSection ξ := by
    have h1 : ThomSpace.height (γ' x) < 1 := by
      rw [hx]
      exact one_pos
    obtain ⟨b, F, -, hF0, hF⟩ := hιfib (ThomSpace.plane ⟨_, h1⟩)
    have h00 : (ThomSpace.plane ⟨_, h1⟩).projection 0 = 0 ∧
        ‖(0 : EuclideanSpace ℝ (Fin q))‖ < 1 := ⟨map_zero _, by rw [norm_zero]; exact one_pos⟩
    refine ⟨(b, lb (ThomSpace.label (γ' x))), ?_⟩
    have e1 : g₁ x = ι (ThomSpace.point (ThomSpace.plane ⟨_, h1⟩) 0 (ThomSpace.label (γ' x))) :=
      congrArg ι (hzero x hx h1)
    refine Eq.trans ?_ (e1.trans (hF _ ⟨0, h00⟩)).symm
    rw [hF0]
    rfl
  have hZ1 : Z = g₁ ⁻¹' zeroSection ξ := by
    ext x
    rw [← hZ]
    exact ⟨hmem0 x, hιzero _⟩
  subst hZ1
  have hι' (x : Fin (n + 1 + k) → ℝ) (hx : x ∉ openCoordinates (n + 1 + k)) :
      g₁ x = infinity ξ := by
    change ι (γ' x) = infinity ξ
    have e1 : γ' x = γ x := (H3.apply_one x).symm.trans (H3.eq_fst 1 hx)
    rw [e1, hγ x hx, hιbase]
  have hZ0 (x : g₁ ⁻¹' zeroSection ξ) : ThomSpace.height (γ' x.1) = 0 := (hZ _).mpr x.2
  have hmaps : MapsTo g₁ ν₁.total (thomNormalMicrobundle ξ).total := by
    intro y hy
    obtain ⟨h1, hw1, hwP, he1⟩ := hnormal ⟨y, hy⟩
    obtain ⟨b, F, -, -, hF⟩ := hιfib (ThomSpace.plane ⟨_, h1⟩)
    have e1 : g₁ y = of ξ ((F ⟨w y, hwP, hw1⟩).1, lb (ThomSpace.label (γ'
        (ν₁.bundle.projection ⟨y, hy⟩).1))) :=
      (congrArg ι he1).trans (hF _ ⟨w y, hwP, hw1⟩)
    rw [e1]
    exact mem_range_self _
  let α := ((isOpenEmbedding_of ξ).isEmbedding.comp ξ.sectionMap_isEmbedding).toHomeomorph
  let β := (isOpenEmbedding_of ξ).isEmbedding.toHomeomorph
  have hproj (a : (orientedUniversalTwist k).Total × X)
      (ha : of ξ a ∈ (thomNormalMicrobundle ξ).total) :
      ((thomNormalMicrobundle ξ).bundle.projection ⟨of ξ a, ha⟩ : MicrobundleThomSpace ξ) =
        of ξ (ξ.sectionMap (ξ.projection a)) := by
    change (α (ξ.projection (β.symm ⟨of ξ a, ha⟩))).1 = _
    have e1 : β.symm ⟨of ξ a, ha⟩ = a := β.symm_apply_eq.mpr (Subtype.ext rfl)
    rw [e1]
    rfl
  have hcomm (y : ν₁.total) :
      ((thomNormalMicrobundle ξ).bundle.projection ⟨g₁ y, hmaps y.2⟩ : MicrobundleThomSpace ξ) =
        g₁ (ν₁.bundle.projection y).1 := by
    obtain ⟨h1, hw1, hwP, he1⟩ := hnormal y
    obtain ⟨b, F, -, hF0, hF⟩ := hιfib (ThomSpace.plane ⟨_, h1⟩)
    let x := ν₁.bundle.projection y
    have e1 : g₁ y.1 = of ξ ((F ⟨w y.1, hwP, hw1⟩).1, lb (ThomSpace.label (γ' x.1))) :=
      (congrArg ι he1).trans (hF _ ⟨w y.1, hwP, hw1⟩)
    have h00 : (ThomSpace.plane ⟨_, h1⟩).projection 0 = 0 ∧
        ‖(0 : EuclideanSpace ℝ (Fin q))‖ < 1 := ⟨map_zero _, by rw [norm_zero]; exact one_pos⟩
    have e2 : g₁ x.1 = of ξ ((orientedUniversalTwist k).universalMicrobundle.sectionMap b,
        lb (ThomSpace.label (γ' x.1))) := by
      have e3 : g₁ x.1 = ι (ThomSpace.point (ThomSpace.plane ⟨_, h1⟩) 0
          (ThomSpace.label (γ' x.1))) := congrArg ι (hzero x.1 (hZ0 x) h1)
      refine e3.trans ((hF _ ⟨0, h00⟩).trans ?_)
      rw [hF0]
    have e4 : (⟨g₁ y.1, hmaps y.2⟩ : (thomNormalMicrobundle ξ).total) =
        ⟨of ξ ((F ⟨w y.1, hwP, hw1⟩).1, lb (ThomSpace.label (γ' x.1))), mem_range_self _⟩ :=
      Subtype.ext e1
    rw [e4]
    refine (hproj _ _).trans ?_
    rw [e2]
    have eb : ξ.projection ((F ⟨w y.1, hwP, hw1⟩).1, lb (ThomSpace.label (γ' x.1))) =
        (b, lb (ThomSpace.label (γ' x.1))) :=
      Prod.ext (F ⟨w y.1, hwP, hw1⟩).2 rfl
    rw [eb]
    rfl
  have hfibopen (x : g₁ ⁻¹' zeroSection ξ) : IsOpenEmbedding
      (fun y : {y : ν₁.total // ν₁.bundle.projection y = x} =>
        (⟨⟨g₁ y.1.1, hmaps y.1.2⟩, Subtype.ext ((hcomm y.1).trans
          (congrArg (fun a : g₁ ⁻¹' zeroSection ξ => g₁ a.1) y.2))⟩ :
          {v : (thomNormalMicrobundle ξ).total //
            (thomNormalMicrobundle ξ).bundle.projection v = ⟨g₁ x.1, x.2⟩})) := by
    have h1 : ThomSpace.height (γ' x.1) < 1 := by
      rw [hZ0 x]
      exact one_pos
    obtain ⟨b, F, hFo, hF0, hF⟩ := hιfib (ThomSpace.plane ⟨_, h1⟩)
    obtain ⟨ev, hev, hevw⟩ := hfib x
    have hPP : (ThomSpace.plane ⟨_, h1⟩).projection = ThomSpace.projection (γ' x.1) :=
      ThomSpace.projection_plane _
    have hfacts (y : {y : ν₁.total // ν₁.bundle.projection y = x}) :
        (ThomSpace.plane ⟨_, h1⟩).projection (w y.1.1) = w y.1.1 ∧ ‖w y.1.1‖ < 1 ∧
          g₁ y.1.1 = ι (ThomSpace.point (ThomSpace.plane ⟨_, h1⟩) (w y.1.1)
            (ThomSpace.label (γ' x.1))) := by
      obtain ⟨h2, hw1, hwP, he1⟩ := hnormal y.1
      have key (a : g₁ ⁻¹' zeroSection ξ) (ha : a = x) (h2 : ThomSpace.height (γ' a.1) < 1)
          (hwP : (ThomSpace.plane ⟨_, h2⟩).projection (w y.1.1) = w y.1.1)
          (he1 : γ' y.1.1 = ThomSpace.point (ThomSpace.plane ⟨_, h2⟩) (w y.1.1)
            (ThomSpace.label (γ' a.1))) :
          (ThomSpace.plane ⟨_, h1⟩).projection (w y.1.1) = w y.1.1 ∧
            γ' y.1.1 = ThomSpace.point (ThomSpace.plane ⟨_, h1⟩) (w y.1.1)
              (ThomSpace.label (γ' x.1)) := by
        subst ha
        exact ⟨hwP, he1⟩
      obtain ⟨k1, k2⟩ := key _ y.2 h2 hwP he1
      exact ⟨k1, hw1, congrArg ι k2⟩
    let V := {v : EuclideanSpace ℝ (Fin q) //
      (ThomSpace.plane ⟨_, h1⟩).projection v = v ∧ ‖v‖ < 1}
    let φ : {y : ν₁.total // ν₁.bundle.projection y = x} → V :=
      fun y => ⟨w y.1.1, (hfacts y).1, (hfacts y).2.1⟩
    have hφ : IsOpenEmbedding φ := by
      let j : V → {v : EuclideanSpace ℝ (Fin q) // ThomSpace.projection (γ' x.1) v = v} :=
        fun v => ⟨v.1, hPP ▸ v.2.1⟩
      have hj : IsEmbedding j := by
        have h2 : IsEmbedding (Subtype.val ∘ j) := IsEmbedding.subtypeVal
        exact IsEmbedding.of_comp (Continuous.subtype_mk continuous_subtype_val _)
          continuous_subtype_val h2
      have hje : j ∘ φ = ev := funext fun y => Subtype.ext (hevw y).symm
      refine ⟨IsEmbedding.of_comp ?_ hj.continuous (hje ▸ hev.isEmbedding), ?_⟩
      · refine Continuous.subtype_mk ?_ _
        have e1 : (fun y : {y : ν₁.total // ν₁.bundle.projection y = x} => w y.1.1) =
            fun y => (ev y).1 := funext fun y => (hevw y).symm
        rw [e1]
        exact continuous_subtype_val.comp hev.continuous
      · have e1 : range φ = j ⁻¹' range ev := by
          ext v
          constructor
          · rintro ⟨y, rfl⟩
            exact ⟨y, (congrFun hje y).symm⟩
          · rintro ⟨y, hy⟩
            refine ⟨y, hj.injective ?_⟩
            exact (congrFun hje y).trans hy
        rw [e1]
        exact hev.isOpen_range.preimage hj.continuous
    let y₀ : X := lb (ThomSpace.label (γ' x.1))
    have hbase : (⟨g₁ x.1, x.2⟩ : zeroSection ξ) = α (b, y₀) := by
      refine Subtype.ext ?_
      have h00 : (ThomSpace.plane ⟨_, h1⟩).projection 0 = 0 ∧
          ‖(0 : EuclideanSpace ℝ (Fin q))‖ < 1 := ⟨map_zero _, by rw [norm_zero]; exact one_pos⟩
      have e3 : g₁ x.1 = ι (ThomSpace.point (ThomSpace.plane ⟨_, h1⟩) 0
          (ThomSpace.label (γ' x.1))) :=
        congrArg ι (hzero x.1 (hZ0 x) h1)
      refine e3.trans ((hF _ ⟨0, h00⟩).trans ?_)
      rw [hF0]
      rfl
    let κ : {z : (orientedUniversalTwist k).Total //
          (orientedUniversalTwist k).universalMicrobundle.projection z = b} ≃ₜ
        {v : (thomNormalMicrobundle ξ).total //
          (thomNormalMicrobundle ξ).bundle.projection v = ⟨g₁ x.1, x.2⟩} :=
      { toFun := fun z => ⟨β (z.1, y₀), by
          refine Subtype.ext ((hproj (z.1, y₀) (mem_range_self _)).trans ?_)
          rw [hbase]
          exact congrArg (fun a => of ξ (ξ.sectionMap a)) (Prod.ext z.2 rfl)⟩
        invFun := fun v => ⟨(β.symm v.1).1, by
          have h2 : α (ξ.projection (β.symm v.1)) = α (b, y₀) := v.2.trans hbase
          exact congrArg Prod.fst (α.injective h2)⟩
        left_inv := fun z => Subtype.ext (by
          change (β.symm (β (z.1, y₀))).1 = z.1
          rw [β.symm_apply_apply])
        right_inv := fun v => by
          refine Subtype.ext ?_
          have h2 : α (ξ.projection (β.symm v.1)) = α (b, y₀) := v.2.trans hbase
          have h3 : (β.symm v.1).2 = y₀ := congrArg Prod.snd (α.injective h2)
          change β ((β.symm v.1).1, y₀) = v.1
          rw [← h3]
          exact β.apply_symm_apply v.1
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact β.continuous.comp (continuous_subtype_val.prodMk continuous_const)
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact continuous_fst.comp (β.symm.continuous.comp continuous_subtype_val) }
    have H4 := κ.isOpenEmbedding.comp (hFo.comp hφ)
    refine (congrArg IsOpenEmbedding (funext fun y => ?_)).mp H4
    refine Subtype.ext (Subtype.ext ?_)
    change of ξ ((F (φ y)).1, y₀) = g₁ y.1.1
    exact ((hfacts y).2.2.trans (hF _ (φ y))).symm
  have h1 : ThomTransverse g₁ ν₁ := ⟨⟨subset_rfl, hmaps, hcomm, hfibopen⟩⟩
  have : SecondCountableTopology (g₁ ⁻¹' zeroSection ξ) := inferInstance
  obtain ⟨o₁, ho₁, hg₁gen, ho₁pos⟩ := h1.exists_orientation
  obtain ⟨m₁, hm₁, hm₁o⟩ := exists_fundamentalCycle_of_compatible o₁ ho₁
  let N' : ClosedOrientedManifold.{0} (n + 1) :=
    closedOrientedManifoldOfCycle (n + 1) (g₁ ⁻¹' zeroSection ξ) m₁ hm₁ fun x => by
      rw [hm₁o]
      exact hg₁gen x
  have hN' : PontryaginDef.IsSmoothAtlas N' := hZsm
  let lab : C(g₁ ⁻¹' zeroSection ξ, X) :=
    ⟨fun x => (β.symm ⟨g₁ x.1, by
        obtain ⟨a, ha⟩ := x.2
        exact ⟨_, ha⟩⟩).2,
      continuous_snd.comp (β.symm.continuous.comp
        ((g₁.continuous.comp continuous_subtype_val).subtype_mk fun x => by
          obtain ⟨a, ha⟩ := x.2
          exact ⟨_, ha⟩))⟩
  have hlab (x : g₁ ⁻¹' zeroSection ξ) (a : (orientedUniversalTwist k).Total × X)
      (ha : g₁ x.1 = of ξ a) : lab x = a.2 := by
    have e1 : β.symm ⟨g₁ x.1, ⟨a, ha.symm⟩⟩ = a := β.symm_apply_eq.mpr (Subtype.ext ha)
    exact congrArg Prod.snd e1
  let R₂ : ℝ := 2 * R₁ * N + R₁ + 2
  have hR2 : 0 < R₂ := by positivity
  let K : Set (Fin (n + 1 + k) → ℝ) := {y | R₂ ≤ ‖y‖}
  have hK : IsClosed K := isClosed_le continuous_const continuous_norm
  have hKout (s : I) (y : Fin (n + 1 + k) → ℝ) (hy : y ∈ K) : ∃ j,
      y j ≤ (1 - (s : ℝ)) * aB j + s * aA j ∨
        ((1 - (s : ℝ)) * aB j + s * aA j) + ((1 - (s : ℝ)) * wB j + s * wA j) ≤ y j := by
    obtain ⟨j, hj⟩ := exists_le_abs_of_le_norm hm0 hy hR2
    refine ⟨j, ?_⟩
    have hwBj : wB j ≤ 2 * R₁ * N := by
      change ite _ _ _ ≤ _
      split
      · exact le_rfl
      · nlinarith
    have hδ1 : δ ≤ 1 / 4 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (0 : ℝ) ≤ (n + 1 + k : ℕ) := Nat.cast_nonneg _
      linarith
    have hs0 := s.2.1
    have hs1 := s.2.2
    rcases le_abs.mp hj with h | h
    · refine Or.inr (le_trans ?_ h)
      change (1 - (s : ℝ)) * (-R₁) + s * δ + ((1 - (s : ℝ)) * wB j + s * (2 * δ)) ≤ R₂
      have h2 : (1 - (s : ℝ)) * wB j ≤ 2 * R₁ * N :=
        (mul_le_of_le_one_left (hwB j).le (by linarith)).trans hwBj
      have h3 : (1 - (s : ℝ)) * (-R₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h4 : (s : ℝ) * δ ≤ 1 / 4 := (mul_le_of_le_one_left hδ.le hs1).trans hδ1
      have h5 : (s : ℝ) * (2 * δ) ≤ 1 / 2 :=
        (mul_le_of_le_one_left (by positivity) hs1).trans (by linarith)
      change _ ≤ 2 * R₁ * N + R₁ + 2
      linarith
    · refine Or.inl ((le_neg.mp h).trans ?_)
      change -R₂ ≤ (1 - (s : ℝ)) * (-R₁) + s * δ
      have h2 : -R₁ ≤ (1 - (s : ℝ)) * (-R₁) := by nlinarith
      have h3 : 0 ≤ (s : ℝ) * δ := mul_nonneg hs0 hδ.le
      have h4 : -R₂ ≤ -R₁ := by
        change -(2 * R₁ * N + R₁ + 2) ≤ -R₁
        have : 0 ≤ 2 * R₁ * N := by positivity
        linarith
      linarith
  have hwI (s : I) (j : Fin (n + 1 + k)) : 0 < (1 - (s : ℝ)) * wB j + s * wA j := by
    have h1 := hwB j
    have h2 := hwA j
    rcases eq_or_lt_of_le s.2.2 with hs | hs
    · rw [hs, sub_self, zero_mul, zero_add, one_mul]
      exact h2
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h1) (mul_nonneg s.2.1 h2.le)
  have hA0 (y : Fin (n + 1 + k) → ℝ) (hy : y ∈ K) :
      cN (boxClamp aA wA y) = infinity ξ := by
    obtain ⟨j, hj⟩ := hKout 1 y hy
    refine cN.2 _ (boxClamp_mem_boundary hwA j ?_)
    simpa using hj
  have hB0 (y : Fin (n + 1 + k) → ℝ) (hy : y ∈ K) : g' y = infinity ξ := by
    obtain ⟨j, hj⟩ := hKout 0 y hy
    refine hfarc y j ?_
    simpa using hj
  let g'' : C(Fin (n + 1 + k) → ℝ, MicrobundleThomSpace ξ) :=
    ⟨fun y => cN (boxClamp aA wA y), cN.1.continuous.comp
      (continuous_boxClamp continuous_const continuous_const continuous_id
        fun _ j => (hwA j).ne')⟩
  let K1 : g'.HomotopyRel g'' K :=
    { toFun := fun p => cN (boxClamp (fun j => (1 - (p.1 : ℝ)) * aB j + p.1 * aA j)
        (fun j => (1 - (p.1 : ℝ)) * wB j + p.1 * wA j) p.2)
      continuous_toFun := by
        have h1 : Continuous fun p : I × (Fin (n + 1 + k) → ℝ) => (p.1 : ℝ) :=
          continuous_subtype_val.comp continuous_fst
        refine cN.1.continuous.comp (continuous_boxClamp ?_ ?_ continuous_snd
          fun p j => (hwI p.1 j).ne')
        · exact continuous_pi fun j => ((continuous_const.sub h1).mul continuous_const).add
            (h1.mul continuous_const)
        · exact continuous_pi fun j => ((continuous_const.sub h1).mul continuous_const).add
            (h1.mul continuous_const)
      map_zero_left := fun y => by
        change cN (boxClamp (fun j => (1 - (0 : ℝ)) * aB j + 0 * aA j)
          (fun j => (1 - (0 : ℝ)) * wB j + 0 * wA j) y) = g' y
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact (hgc y).symm
      map_one_left := fun y => by
        change cN (boxClamp (fun j => (1 - (1 : ℝ)) * aB j + 1 * aA j)
          (fun j => (1 - (1 : ℝ)) * wB j + 1 * wA j) y) = cN (boxClamp aA wA y)
        simp only [sub_self, one_mul, zero_mul, zero_add]
      prop' := fun s y hy => by
        obtain ⟨j, hj⟩ := hKout s y hy
        exact (cN.2 _ (boxClamp_mem_boundary (hwI s) j hj)).trans (hB0 y hy).symm }
  let K2 : g''.HomotopyRel (ι.comp γ) K :=
    { toFun := fun p => H (p.1, boxClamp aA wA p.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        ((continuous_boxClamp continuous_const continuous_const continuous_id
          fun _ j => (hwA j).ne').comp continuous_snd))
      map_zero_left := fun y => H.apply_zero _
      map_one_left := fun y => H.apply_one _
      prop' := fun s y hy => by
        obtain ⟨j, hj⟩ := hKout 1 y hy
        have hb : boxClamp aA wA y ∈ Cube.boundary (Fin (n + 1 + k)) :=
          boxClamp_mem_boundary hwA j (by simpa using hj)
        exact H.eq_fst s hb }
  have hKopen : K ⊆ (openCoordinates (n + 1 + k))ᶜ := by
    intro y hy ho
    have h2 : ‖y‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
      rw [Real.norm_of_nonneg (ho.1 j).le]
      exact (Finset.single_le_sum (fun l _ => (ho.1 l).le) (Finset.mem_univ j)).trans ho.2.le
    have h3 : (1 : ℝ) < R₂ := by
      change 1 < 2 * R₁ * N + R₁ + 2
      have : 0 ≤ 2 * R₁ * N := by positivity
      linarith
    exact absurd (le_trans hy h2) (not_le.mpr h3)
  let K3 : (ι.comp γ).HomotopyRel g₁ K :=
    { toFun := fun p => ι (H3 p)
      continuous_toFun := ι.continuous.comp H3.continuous
      map_zero_left := fun y => congrArg ι (H3.apply_zero y)
      map_one_left := fun y => congrArg ι (H3.apply_one y)
      prop' := fun s y hy => congrArg ι (H3.eq_fst s (hKopen hy)) }
  let GK : g'.HomotopyRel g₁ K := K1.trans (K2.trans K3)
  have hrange : IsClosed (range ξ.sectionMap) := by
    have e1 : range ξ.sectionMap =
        range (orientedUniversalTwist k).universalMicrobundle.sectionMap ×ˢ univ := by
      ext a
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨mem_range_self _, mem_univ _⟩
      · rintro ⟨⟨b, hb⟩, -⟩
        exact ⟨(b, a.2), Prod.ext hb rfl⟩
    rw [e1]
    exact (orientedUniversalTwist k).isClosed_range_universalSection.prod isClosed_univ
  obtain ⟨ν₀u, t0, p0, htr0⟩ := exists_isMicrobundleTransverse_of_piece (d := n + 1)
    (by omega) g' (thomNormalMicrobundle ξ) ν' h'.piece rfl
  obtain ⟨ν₁u, t1, p1, htr1⟩ := exists_isMicrobundleTransverse_of_piece (d := n + 1)
    (by omega) g₁ (thomNormalMicrobundle ξ) ν₁ h1.piece rfl
  obtain ⟨HH, hH0, hH1', hHK, νH, hνH, Γ, hΓ, hΓ0, hΓ1, hΓν0, hΓν1⟩ :=
    microbundleThom_transverse_cobordism (d := n + 1) hd ξ hrange hK g' g₁ GK hB0 ν₀u ν₁u
      htr0 htr1
  let cyl := cylinderCoordinates (n + 1) k
  let G' : C(Fin (n + 1 + 1 + k) → ℝ, MicrobundleThomSpace ξ) := HH.comp ⟨cyl.symm,
    cyl.symm.continuous⟩
  have hG' (a) : G' (cyl a) = HH a := congrArg HH (cyl.symm_apply_apply a)
  have hZG : cyl '' (univ ∩ HH ⁻¹' zeroSection ξ) = G' ⁻¹' zeroSection ξ := by
    rw [univ_inter]
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      change G' (cyl a) ∈ zeroSection ξ
      rw [hG']
      exact ha
    · intro hy
      refine ⟨cyl.symm y, ?_, cyl.apply_symm_apply y⟩
      exact hy
  have hcast : ∀ (S S' : Set (Fin (n + 1 + 1 + k) → ℝ)) (ν : NormalMicrobundle S k), S = S' →
      ∃ ν' : NormalMicrobundle S' k, ν'.total = ν.total ∧
        ∀ x (h1 : x ∈ ν'.total) (h2 : x ∈ ν.total),
          (ν'.bundle.projection ⟨x, h1⟩).1 = (ν.bundle.projection ⟨x, h2⟩).1 := by
    rintro S S' ν rfl
    exact ⟨ν, rfl, fun _ _ _ => rfl⟩
  obtain ⟨νG, tG, pG⟩ := hcast _ _ (νH.transport cyl) hZG
  have htG (a) : cyl a ∈ νG.total ↔ a ∈ νH.total := by
    rw [tG]
    exact cyl.injective.mem_set_image
  have hpG (a) (h2 : a ∈ νH.total) (h1 : cyl a ∈ νG.total) :
      (νG.bundle.projection ⟨cyl a, h1⟩).1 = cyl (νH.bundle.projection ⟨a, h2⟩).1 := by
    have h3 : cyl a ∈ (νH.transport cyl).total := mem_image_of_mem _ h2
    rw [pG _ h1 h3]
    change cyl (νH.proj (cyl.symm (cyl a))) = _
    rw [cyl.symm_apply_apply, νH.proj_eq h2]
  have hZH (a : (Fin (n + 1 + k) → ℝ) × ℝ) (ha : cyl a ∈ G' ⁻¹' zeroSection ξ) :
      a ∈ univ ∩ HH ⁻¹' zeroSection ξ := by
    refine ⟨mem_univ _, ?_⟩
    change HH a ∈ zeroSection ξ
    rw [← hG']
    exact ha
  let eZ : (univ ∩ HH ⁻¹' zeroSection ξ : Set _) ≃ₜ (G' ⁻¹' zeroSection ξ) :=
    (cyl.image _).trans (Homeomorph.setCongr hZG)
  have hGtr : ThomTransverse (m := n + 1 + 1) G' νG := by
    have hmapsG : MapsTo G' νG.total (thomNormalMicrobundle ξ).total := by
      intro y hy
      obtain ⟨a, rfl⟩ := cyl.surjective y
      rw [hG']
      exact hνH.mapsTo ((htG a).mp hy)
    have hcommG (y : νG.total) : ((thomNormalMicrobundle ξ).bundle.projection
        ⟨G' y, hmapsG y.2⟩ : MicrobundleThomSpace ξ) = G' (νG.bundle.projection y).1 := by
      obtain ⟨y, hy⟩ := y
      obtain ⟨a, rfl⟩ := cyl.surjective y
      have ha := (htG a).mp hy
      have e1 : (⟨G' (cyl a), hmapsG hy⟩ : (thomNormalMicrobundle ξ).total) =
          ⟨HH a, hνH.mapsTo ha⟩ := Subtype.ext (hG' a)
      rw [e1, hpG a ha hy, hG']
      exact hνH.projection_comm ⟨a, ha⟩
    refine ⟨⟨subset_rfl, hmapsG, hcommG, fun x => ?_⟩⟩
    obtain ⟨x₀, rfl⟩ := eZ.surjective x
    have hx0 : (eZ x₀).1 = cyl x₀.1 := rfl
    let A := {y : νG.total // νG.bundle.projection y = eZ x₀}
    let B := {y : νH.total // νH.bundle.projection y = x₀}
    have hA (y : A) : cyl.symm y.1.1 ∈ νH.total := by
      refine (htG _).mp ?_
      rw [cyl.apply_symm_apply]
      exact y.1.2
    have hAp (y : A) : νH.bundle.projection ⟨cyl.symm y.1.1, hA y⟩ = x₀ := by
      refine Subtype.ext (cyl.injective ?_)
      have h1 : cyl (cyl.symm y.1.1) ∈ νG.total := by
        rw [cyl.apply_symm_apply]
        exact y.1.2
      rw [← hpG _ (hA y) h1]
      have e2 : (⟨cyl (cyl.symm y.1.1), h1⟩ : νG.total) = y.1 :=
        Subtype.ext (cyl.apply_symm_apply _)
      rw [e2]
      exact congrArg Subtype.val y.2
    have hB (y : B) : cyl y.1.1 ∈ νG.total := (htG _).mpr y.1.2
    have hBp (y : B) : νG.bundle.projection ⟨cyl y.1.1, hB y⟩ = eZ x₀ := by
      refine Subtype.ext ?_
      rw [hpG _ y.1.2 (hB y), hx0]
      exact congrArg (fun a => cyl a.1) y.2
    let φ : A ≃ₜ B :=
      { toFun := fun y => ⟨⟨cyl.symm y.1.1, hA y⟩, hAp y⟩
        invFun := fun y => ⟨⟨cyl y.1.1, hB y⟩, hBp y⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (cyl.apply_symm_apply _))
        right_inv := fun y => Subtype.ext (Subtype.ext (cyl.symm_apply_apply _))
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
          (cyl.symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _) _
        continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
          (cyl.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) _) _ }
    have hbase : (⟨G' (eZ x₀).1, (eZ x₀).2⟩ : zeroSection ξ) = ⟨HH x₀.1, x₀.2.2⟩ :=
      Subtype.ext (hG' _)
    let κ : {v : (thomNormalMicrobundle ξ).total //
          (thomNormalMicrobundle ξ).bundle.projection v = ⟨HH x₀.1, x₀.2.2⟩} ≃ₜ
        {v : (thomNormalMicrobundle ξ).total //
          (thomNormalMicrobundle ξ).bundle.projection v = ⟨G' (eZ x₀).1, (eZ x₀).2⟩} :=
      { toFun := fun v => ⟨v.1, v.2.trans hbase.symm⟩
        invFun := fun v => ⟨v.1, v.2.trans hbase⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have H5 := κ.isOpenEmbedding.comp ((hνH.fiber_isOpenEmbedding x₀).comp φ.isOpenEmbedding)
    refine (congrArg IsOpenEmbedding (funext fun y => ?_)).mp H5
    refine Subtype.ext (Subtype.ext ?_)
    rfl
  have hGch : Nonempty (ChartedSpace (Fin (n + 1 + 1) → ℝ) (G' ⁻¹' zeroSection ξ)) := by
    have hdim : n + 1 + k + 1 - k = n + 1 + 1 := by omega
    have hman := hνH.manifold
    rw [hdim] at hman
    obtain ⟨c0⟩ := hman
    let := c0
    let c1 : ChartedSpace (ManifoldHalfSpace (n + 1 + 1)) (G' ⁻¹' zeroSection ξ) :=
      pulledChartedSpace eZ.symm
    have hch (x : G' ⁻¹' zeroSection ξ) :
        ∃ c : OpenPartialHomeomorph (G' ⁻¹' zeroSection ξ) (Fin (n + 1 + 1) → ℝ),
          x ∈ c.source :=
      exists_boundaryless_chart_of_microbundle (m := n + 1 + 1) (k := k)
        (T := Fin (n + 1 + 1 + k) → ℝ) νG.isOpen_total νG.bundle x
    choose ch hch' using hch
    exact ⟨{ atlas := range ch
             chartAt := ch
             mem_chart_source := hch'
             chart_mem_atlas := mem_range_self }⟩
  obtain ⟨chG⟩ := hGch
  obtain ⟨W, _, _, _, _, A, _, collar, βW, m0, hm0c, m1, hm1c, D, F, hm0o, hm1o, hDedge,
    hF0, hF1⟩ := exists_filling_of_transverse (d := n + 1) (k := k) (X := X) G' hGtr g' g₁ h' h1
      (fun x t ht => (hG' (x, t)).trans (hH0 x t ht))
      (fun x t ht => (hG' (x, t)).trans (hH1' x t ht))
      (R := R₂) (fun x t hx => (hG' (x, t)).trans (hHK x hx t)) o' o₁ ho' ho₁ ho'pos ho₁pos
      Γ Γ hΓ hΓ (fun x t ht hz => hΓ0 x t ht hz) (fun x t ht hz => hΓ1 x t ht hz)
      (fun x t ht hxt hx => by
        have hx' : x ∈ ν₀u.total := t0 ▸ hx
        obtain ⟨hmem, hp⟩ := hΓν0 x t hxt ht hx'
        refine ⟨(htG _).mpr hmem, ?_⟩
        rw [hpG _ hmem, hp, p0 x hx' hx])
      (fun x t ht hxt hx => by
        have hx' : x ∈ ν₁u.total := t1 ▸ hx
        obtain ⟨hmem, hp⟩ := hΓν1 x t hxt ht hx'
        refine ⟨(htG _).mpr hmem, ?_⟩
        rw [hpG _ hmem, hp, p1 x hx' hx])
  have : CompactSpace L := e.compactSpace
  have : CompactSpace (g' ⁻¹' zeroSection ξ) := e'.compactSpace
  obtain ⟨b0, hb0⟩ := exists_boundary_of_pointClass_eq (n + 1) m0 m' hm0c hm'
    fun x => (hm0o x).trans (hm'o x).symm
  obtain ⟨b1, hb1⟩ := exists_boundary_of_pointClass_eq (n + 1) m1 m₁ hm1c hm₁
    fun x => (hm1o x).trans (hm₁o x).symm
  let j0 : C(g' ⁻¹' zeroSection ξ, A) :=
    ⟨fun y => βW (.inl y), βW.continuous.comp continuous_inl⟩
  let j1 : C(g₁ ⁻¹' zeroSection ξ, A) :=
    ⟨fun y => βW (.inr y), βW.continuous.comp continuous_inr⟩
  let S0 : (Σ _ : Fin N, M.space) ≃ₜ g' ⁻¹' zeroSection ξ :=
    have : CompactSpace M.space := M.compact
    have : T2Space (g ⁻¹' zeroSection ξ) := inferInstance
    let eS : (Σ _ : Fin N, M.space) ≃ Σ _ : Fin N, g ⁻¹' zeroSection ξ :=
      Equiv.sigmaCongrRight fun _ => e.toEquiv
    (Continuous.homeoOfEquivCompactToT2 (f := eS)
      (continuous_sigma fun j => (continuous_sigmaMk (i := j)).comp e.continuous)).trans e'
  have hS0 (j : Fin N) (x : M.space) : S0 ⟨j, x⟩ = i j (e x) := he' j (e x)
  let Φ : (Σ a : Fin N ⊕ Unit,
      (Sum.elim (fun _ => M) (fun _ => N') a : ClosedOrientedManifold.{0} (n + 1)).space) → A :=
    fun p => match p with
      | ⟨.inl j, x⟩ => j0 (S0 ⟨j, x⟩)
      | ⟨.inr _, y⟩ => j1 y
  have hΦc : Continuous Φ := by
    refine continuous_sigma fun a => ?_
    rcases a with j | u
    · exact j0.continuous.comp (S0.continuous.comp
        (continuous_sigmaMk (i := j)))
    · exact j1.continuous
  have hΦi : Injective Φ := by
    rintro ⟨a | a, x⟩ ⟨b | b, y⟩ h
    · have h2 := S0.injective (Sum.inl.inj (βW.injective h))
      obtain ⟨h3, h4⟩ := Sigma.mk.inj h2
      subst h3
      rw [eq_of_heq h4]
    · exact absurd (βW.injective h) Sum.inl_ne_inr
    · exact absurd (βW.injective h) Sum.inr_ne_inl
    · have h2 := Sum.inr.inj (βW.injective h)
      cases a
      cases b
      exact congrArg (Sigma.mk (Sum.inr ())) h2
  have hΦs : Surjective Φ := by
    intro a
    obtain ⟨s, rfl⟩ := βW.surjective a
    rcases s with y | y
    · obtain ⟨⟨j, x⟩, rfl⟩ := S0.surjective y
      exact ⟨⟨.inl j, x⟩, rfl⟩
    · exact ⟨⟨.inr (), y⟩, rfl⟩
  have hcpt (a : Fin N ⊕ Unit) : CompactSpace
      (Sum.elim (fun _ => M) (fun _ => N') a : ClosedOrientedManifold.{0} (n + 1)).space :=
    (Sum.elim (fun _ => M) (fun _ => N') a : ClosedOrientedManifold.{0} (n + 1)).compact
  let βt := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hΦi, hΦs⟩) hΦc
  have hβl (j : Fin N) (x : M.space) : βt ⟨.inl j, x⟩ = j0 (i j (e x)) :=
    congrArg j0 (hS0 j x)
  have hβr (y : g₁ ⁻¹' zeroSection ξ) : βt ⟨.inr (), y⟩ = j1 y := rfl
  have hfinal : Nonempty (TopologicalFilling (Y := classifyingSpace G) (ι := Fin N ⊕ Unit)
      (Sum.elim (fun _ => M) fun _ => N') (Sum.elim (fun _ => 1) fun _ => -1)
      (fun a => match a with
        | Sum.inl _ => f
        | Sum.inr _ => TopCat.ofHom lab)) := by
    refine nonempty_topologicalFilling_of_collared n (Y := classifyingSpace G) M N' f
      (TopCat.ofHom lab) (TopCat.of W) A collar βt D cM hbM hcMc.symm m₁ ?_ ?_
      (Chains.push ℤ j0 (n + 1 + 1) b0 - Chains.push ℤ j1 (n + 1 + 1) b1) ?_
      (TopCat.ofHom F) ?_ ?_
    · exact ((singularComplex ℤ (g₁ ⁻¹' zeroSection ξ)).mem_cycles_succ n m₁).mp hm₁
    · exact LinearEquiv.apply_symm_apply _ _
    · have e0 : Chains.push ℤ j0 (n + 1) m0 =
          (∑ j : Fin N, Chains.push ℤ (⟨fun x => βt ⟨.inl j, x⟩,
            βt.continuous.comp continuous_sigmaMk⟩ : C(M.space, A)) (n + 1) cM) +
            Chains.boundary ℤ (n + 1) (Chains.push ℤ j0 (n + 1 + 1) b0) := by
        rw [hb0, map_add, hm'sum, map_sum, Chains.push_boundary]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) rfl
        change Chains.push ℤ j0 (n + 1) (Chains.push ℤ (i j) (n + 1)
          (Chains.push ℤ eC (n + 1) cM)) = _
        erw [push_comp, push_comp]
        have ec : (j0.comp (i j)).comp eC = ⟨fun x => βt ⟨.inl j, x⟩,
            βt.continuous.comp continuous_sigmaMk⟩ :=
          ContinuousMap.ext fun x => (hβl j x).symm
        rw [ec]
      have e1 : Chains.push ℤ j1 (n + 1) m1 = Chains.push ℤ (⟨fun x => βt ⟨.inr (), x⟩,
          βt.continuous.comp continuous_sigmaMk⟩ : C(N'.space, A)) (n + 1) m₁ +
            Chains.boundary ℤ (n + 1) (Chains.push ℤ j1 (n + 1 + 1) b1) := by
        rw [hb1, map_add, Chains.push_boundary]
        rfl
      rw [hDedge]
      change Chains.push ℤ j0 (n + 1) m0 - Chains.push ℤ j1 (n + 1) m1 = _
      rw [e0, e1, map_sub]
      abel
    · intro j x
      change F (βt ⟨.inl j, x⟩).1 = f x
      rw [hβl]
      refine (hF0 _).trans ((hval' j (e x)).trans (hval x))
    · intro y
      change F (βt ⟨.inr (), y⟩).1 = lab y
      refine (congrArg (fun a : A => F a.1) (hβr y)).trans ((hF1 _).trans ?_)
      have h00 := hZ0 y
      have h11 : ThomSpace.height (γ' y.1) < 1 := by
        rw [h00]
        exact one_pos
      obtain ⟨b, F₁, -, hF0', hF⟩ := hιfib (ThomSpace.plane ⟨_, h11⟩)
      have h0v : (ThomSpace.plane ⟨_, h11⟩).projection 0 = 0 ∧
          ‖(0 : EuclideanSpace ℝ (Fin q))‖ < 1 := ⟨map_zero _, by rw [norm_zero]; exact one_pos⟩
      let y' : g₁ ⁻¹' zeroSection ξ := y
      have e2 : g₁ y'.1 = of ξ ((F₁ ⟨0, h0v⟩).1, lb (ThomSpace.label (γ' y'.1))) :=
        (congrArg ι (hzero y'.1 h00 h11)).trans (hF _ ⟨0, h0v⟩)
      have e3 : h1.value (ν₁.bundle.sectionMap y') = ((F₁ ⟨0, h0v⟩).1, lab y') := by
        refine (isOpenEmbedding_of ξ).injective ?_
        rw [h1.of_value, ν₁.section_eq]
        exact e2.trans (congrArg (of ξ) (Prod.ext rfl (hlab y' _ e2).symm))
      have e4 := congrArg Prod.snd e3
      exact e4
  have hNpos : 0 < N := hN
  exact ⟨N, hNpos, N', hN', TopCat.ofHom lab, hfinal⟩

end Novikov
