module

public import Novikov.StableHomeomorphism.End.Cut.Embed
public import Novikov.SmoothCobordism.Basic
public import Novikov.SmoothCobordism.SphereSum.Move
public import OAI.DifferentialTopology.IsotopyExtension
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney EndCollar SphereSum

theorem exists_perturbation {EN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [FiniteDimensional ℝ EN] [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    (A : Ambient EN N) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) {f g : E → N} (hf : ContinuousOn f K)
    {U : Set E} (hU : IsOpen U) (hLU : L ⊆ U) (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ g U)
    (hfg : EqOn g f (L ∩ K)) {ι : Type} [Countable ι] {d : ι → ℕ}
    (r : ∀ i, EuclideanSpace ℝ (Fin (d i)) → N) (W : ∀ i, Set (EuclideanSpace ℝ (Fin (d i))))
    (hW : ∀ i, IsOpen (W i))
    (hr : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d i))) 𝓘(ℝ, EN) ∞ (r i) (W i))
    {t : ℕ} (ht : ∀ i, d i ≤ t) (hdim : finrank ℝ E + t < finrank ℝ EN) :
    ∃ h : E → N, (∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ h z) ∧ EqOn h g L ∧
      (∀ x ∈ L, fderiv ℝ (A.e ∘ h) x = fderiv ℝ (A.e ∘ g) x) ∧
      (∀ x ∈ K, x ∉ L → ∀ i, h x ∉ r i '' W i) ∧
      (2 * finrank ℝ E ≤ finrank ℝ EN → ∀ x ∈ K, x ∉ L →
        Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EN) h x)) ∧
      (2 * finrank ℝ E < finrank ℝ EN → ∀ x ∈ K, x ∉ L → ∀ y ∈ K, h x = h y → x = y) ∧
      ∃ H : ℝ × E → N, ContinuousOn H (Icc 0 1 ×ˢ K) ∧ (∀ x ∈ K, H (0, x) = f x ∧ H (1, x) = h x) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L ∩ K, H (s, x) = f x := by
  let _ := A.copyRetract
  set f0 : E → A.Copy := fun x => A.toCopy (f x) with hf0
  set g0 : E → A.Copy := fun x => A.toCopy (g x) with hg0
  have hamb : ∀ b : E → A.Copy, ambientMap b = fun u => (b u).1 := by
    intro b
    rw [ambientMap_eq_comp]
    rfl
  have heg : ∀ x ∈ U, ContDiffAt ℝ ∞ (A.e ∘ g) x := fun x hx =>
    (A.contMDiff.contMDiffAt.comp x (hg.contMDiffAt (hU.mem_nhds hx))).contDiffAt
  have hw : ∀ x ∈ L, DifferentialTopology.SmoothAt g0 x := fun x hx => by
    change SmoothNear (ambientMap g0) x
    rw [hamb]
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    exact heg y hy
  have hq : EqOn g0 f0 (L ∩ K) := fun x hx => congrArg A.toCopy (hfg hx)
  have hf0c : ContinuousOn f0 K := A.continuous_toCopy.comp_continuousOn hf
  set F : E → EuclideanSpace ℝ (Fin A.N) := fun x => A.e (f x) with hF
  have hFc : ContinuousOn F K := A.contMDiff.continuous.comp_continuousOn hf
  set Ω : Set (EuclideanSpace ℝ (Fin A.N)) := interior {w | ContinuousAt A.retract w} with hΩ
  have hmemΩ : F '' K ⊆ Ω := by
    rintro _ ⟨x, -, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    exact (A.contMDiffAt_retract (f x)).mono fun w hw => hw.continuousAt
  obtain ⟨ε, hε, hthick⟩ :=
    (hK.image_of_continuousOn hFc).exists_thickening_subset_open isOpen_interior hmemΩ
  have hnear : ∀ᶠ b in compactOpenNhds K f0, ∀ x ∈ K, dist (b x).1 (F x) < ε := by
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hFc) (ε / 2) (half_pos hε)
    obtain ⟨s, hsK, hs, hcov⟩ := finite_cover_balls_of_compact hK (half_pos hδ)
    have h1 : ∀ y ∈ s, ∀ᶠ b in compactOpenNhds K f0,
        MapsTo b (K ∩ closedBall y (δ / 2)) {z : A.Copy | dist z.1 (F y) < ε / 2} := by
      intro y hy
      refine compactOpenNhds_open (hK.inter_right isClosed_closedBall) inter_subset_left
        (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
        fun x hx => ?_
      change dist (F x) (F y) < ε / 2
      exact huc x hx.1 y (hsK hy) (lt_of_le_of_lt (mem_closedBall.1 hx.2) (half_lt_self hδ))
    filter_upwards [(eventually_all_finite hs).2 h1] with b hb x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    have h2 : dist (b x).1 (F y) < ε / 2 := hb y hy ⟨hx, ball_subset_closedBall hxy⟩
    have h3 : dist (F x) (F y) < ε / 2 :=
      huc x hx y (hsK hy) ((mem_ball.1 hxy).trans (half_lt_self hδ))
    calc dist (b x).1 (F x) ≤ dist (b x).1 (F y) + dist (F x) (F y) := dist_triangle_right _ _ _
      _ < ε := by linarith
  set p : ∀ i, EuclideanSpace ℝ (Fin (d i)) → A.Copy := fun i u => A.toCopy (r i u) with hp
  set R0 : Set A.Copy := {y | ∃ i, A.ofCopy y ∈ r i '' W i} with hR0
  set Acov : Set (ParametrizedMap A.Copy) :=
    range fun i => ⟨EuclideanSpace ℝ (Fin (d i)), p i⟩ with hAcov
  have hcov : HasParametrizedCover t R0 Acov := by
    rintro y ⟨i, u, hu, huy⟩
    refine ⟨_, mem_range_self i, u, ?_, ?_, ?_⟩
    · change SmoothNear (ambientMap (p i)) u
      have ha : ambientMap (p i) = A.e ∘ r i := by
        rw [ambientMap_eq_comp]
        rfl
      rw [ha]
      filter_upwards [(hW i).mem_nhds hu] with v hv
      exact (A.contMDiff.contMDiffAt.comp v ((hr i).contMDiffAt ((hW i).mem_nhds hv))).contDiffAt
    · exact (localDim_eq_finrank (E := EuclideanSpace ℝ (Fin (d i))) u).trans_le
        (finrank_euclideanSpace_fin.trans_le (ht i))
    · change A.toCopy (r i u) = y
      rw [huy]
      exact toCopy_ofCopy A y
  have hpos := generalPosition_position (X := E) (Y := A.Copy) (f := f0) (g := g0) (A := Acov)
    hK hL (countable_range _) hf0c hw hq
  obtain ⟨h0, ⟨hfix, hgp⟩, hclose⟩ := (hpos.and_eventually hnear).exists
  set h : E → N := fun x => A.ofCopy (h0 x) with hh
  have heh : A.e ∘ h = fun x => (h0 x).1 := funext fun x => A.e_ofCopy _
  have hto : ∀ x, A.toCopy (h x) = h0 x := fun x => toCopy_ofCopy A _
  have hsm : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (A.e ∘ h) z := by
    intro x hx
    have h1 := hgp.smoothAt x hx
    change SmoothNear (ambientMap h0) x at h1
    rw [hamb] at h1
    rw [heh]
    exact h1
  have hcm : ∀ z, ContDiffAt ℝ ∞ (A.e ∘ h) z → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ h z := by
    intro z hz
    have hr' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EN) ∞ A.retract
        ((A.e ∘ h) z) := (A.contMDiffAt_retract (h z)).self_of_nhds
    exact (hr'.comp z hz.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (A.retract_e (h y)).symm)
  have hdx : ∀ x : E, localDim x = finrank ℝ E := fun x => localDim_eq_finrank x
  have hdy : ∀ y : A.Copy, localDim y = finrank ℝ EN := A.localDim_copy
  refine ⟨h, fun x hx => (hsm x hx).mono hcm, fun x hx => ?_, fun x hx => ?_,
    fun x hx hxL i hmem => ?_, fun h2 x hx hxL => ?_, fun h2 x hx hxL y hy e => ?_, ?_⟩
  · change A.ofCopy (h0 x) = g x
    rw [hfix.eqOn hx]
    exact A.ofCopy_toCopy _
  · have h1 := hfix.sameDifferential x hx
    change fderiv ℝ (ambientMap h0) x = fderiv ℝ (ambientMap g0) x at h1
    rw [hamb, hamb, ← heh] at h1
    exact h1
  · refine hgp.off hcov hx hxL ?_ ⟨i, hmem⟩
    rw [hdx, hdy]
    exact hdim
  · have h1 := (hgp.immersive x hx hxL (by rw [hdx, hdy]; exact h2)).injectiveDifferential
    rw [InjectiveDifferential.iff_injective_of_vectorSource] at h1
    change Injective (fderiv ℝ (ambientMap h0) x) at h1
    rw [hamb, ← heh] at h1
    have hax : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EN) ∞ h x := hcm x (hsm x hx).self_of_nhds
    have h3 := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, EN))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := h)
      (A.contMDiff.mdifferentiableAt (by simp)) (hax.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h3
    intro v w e
    refine h1 ?_
    have e1 := DFunLike.congr_fun h3 v
    have e2 := DFunLike.congr_fun h3 w
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg (show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (h x)) e
  · refine hgp.miss hx hy hxL ?_ ?_
    · rw [hdx, hdx, hdy]
      omega
    · rw [← hto x, ← hto y, e]
  · refine ⟨fun z => A.retract ((1 - z.1) • F z.2 + z.1 • (h0 z.2).1), ?_, fun x hx => ?_,
      fun s _ x hx => ?_⟩
    · have hsn : ∀ x ∈ K, ContinuousAt (A.e ∘ h) x := fun x hx =>
        (hsm x hx).self_of_nhds.continuousAt
      rw [heh] at hsn
      have hc : ContinuousOn (fun z : ℝ × E => (1 - z.1) • F z.2 + z.1 • (h0 z.2).1)
          (Icc 0 1 ×ˢ K) := by
        have h1 : ContinuousOn (fun z : ℝ × E => F z.2) (Icc 0 1 ×ˢ K) :=
          hFc.comp continuousOn_snd fun z hz => hz.2
        have h2 : ContinuousOn (fun z : ℝ × E => (h0 z.2).1) (Icc 0 1 ×ˢ K) :=
          (continuousOn_of_forall_continuousAt hsn).comp continuousOn_snd fun z hz => hz.2
        exact ((continuousOn_const.sub continuousOn_fst).smul h1).add (continuousOn_fst.smul h2)
      intro z hz
      have hmem : (1 - z.1) • F z.2 + z.1 • (h0 z.2).1 ∈ Ω := by
        refine hthick (mem_thickening_iff.2 ⟨F z.2, mem_image_of_mem _ hz.2, ?_⟩)
        have e : (1 - z.1) • F z.2 + z.1 • (h0 z.2).1 - F z.2 = z.1 • ((h0 z.2).1 - F z.2) := by
          module
        rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hz.1.1]
        refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hz.1.2) ?_
        rw [← dist_eq_norm]
        exact hclose z.2 hz.2
      exact ContinuousAt.comp_continuousWithinAt (g := A.retract) (interior_subset (s := {w |
        ContinuousAt A.retract w}) hmem) (hc z hz)
    · simp only [sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
      exact ⟨A.retract_e _, rfl⟩
    · have e : (h0 x).1 = F x := by
        rw [hfix.eqOn hx.1]
        exact congrArg A.e (hfg hx)
      change A.retract ((1 - s) • F x + s • (h0 x).1) = f x
      rw [e, ← add_smul, sub_add_cancel, one_smul]
      exact A.retract_e _

def circlePoint : HandleSphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩

def circleProj (x : EuclideanSpace ℝ (Fin 2)) : HandleSphere 2 :=
  if h : x = 0 then circlePoint else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem coe_circleProj {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    (circleProj x : EuclideanSpace ℝ (Fin 2)) = ‖x‖⁻¹ • x := by
  simp only [circleProj, dite_eq_right hx]

theorem circleProj_smul (s : ℝ) (hs : 0 < s) (θ : HandleSphere 2) :
    circleProj (s • (θ : EuclideanSpace ℝ (Fin 2))) = θ := by
  have hn : ‖s • (θ : EuclideanSpace ℝ (Fin 2))‖ = s := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, norm_eq_of_mem_sphere, mul_one]
  refine Subtype.ext ?_
  rw [coe_circleProj (norm_ne_zero_iff.1 (by rw [hn]; exact hs.ne')), hn, inv_smul_smul₀ hs.ne']

theorem contMDiffAt_circleProj {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ circleProj x := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set S : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨{y | y ≠ 0}, isOpen_ne⟩ with hS
  have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun y : S => ‖(y : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (y : EuclideanSpace ℝ (Fin 2)) := by
    intro y
    have h : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => ‖w‖⁻¹ • w) y.1 :=
      ((contDiffAt_norm ℝ y.2).inv (norm_ne_zero_iff.2 y.2)).smul contDiffAt_id
    exact h.contMDiffAt.comp y (contMDiff_subtype_val.contMDiffAt)
  have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 1) ∞ fun y : S => circleProj y.1 := by
    have h := h1.codRestrict_sphere (n := 1) fun y => by
      rw [← coe_circleProj y.2]
      exact (circleProj y.1).2
    exact h.congr fun y => Subtype.ext (coe_circleProj y.2)
  exact (contMDiffAt_subtype_iff (U := S) (x := ⟨x, hx⟩)).1 (h2 _)

theorem exists_isotopy_circle {EN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [FiniteDimensional ℝ EN] [TopologicalSpace N] [ChartedSpace EN N] [IsManifold 𝓘(ℝ, EN) ∞ N]
    [T2Space N] [SecondCountableTopology N] (hdim : 4 < finrank ℝ EN) {T G : HandleSphere 2 → N}
    (hT : ContMDiff (𝓡 1) 𝓘(ℝ, EN) ∞ T) (hG : ContMDiff (𝓡 1) 𝓘(ℝ, EN) ∞ G) (hTi : Injective T)
    (hGi : Injective G) (hTd : ∀ θ, Injective (mfderiv (𝓡 1) 𝓘(ℝ, EN) T θ))
    (hGd : ∀ θ, Injective (mfderiv (𝓡 1) 𝓘(ℝ, EN) G θ))
    (hTG : (⟨T, hT.continuous⟩ : C(HandleSphere 2, N)).Homotopic ⟨G, hG.continuous⟩) :
    ∃ F : Isotopy N N, F.IsSmooth (DiffStructure.ofChartedSpace 𝓘(ℝ, EN) N)
        (DiffStructure.ofChartedSpace 𝓘(ℝ, EN) N) ∧ F.slice 0 = Homeomorph.refl N ∧
      IsCompact F.support ∧ ∀ θ, F.slice 1 (T θ) = G θ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty (HandleSphere 2) := ⟨circlePoint⟩
  have : Nonempty N := ⟨T circlePoint⟩
  obtain ⟨A⟩ := nonempty_ambient EN N
  set proj : EuclideanSpace ℝ (Fin 2) → HandleSphere 2 := circleProj with hproj
  set g : EuclideanSpace ℝ (Fin 2) → N := fun x => if ‖x‖ < 3 / 2 then T (proj x) else G (proj x)
    with hg
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 1 / 4 < ‖x‖ ∧ ‖x‖ < 11 / 8} ∪ {x | 13 / 8 < ‖x‖ ∧ ‖x‖ < 3} with hUd
  set K : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 2} with hKd
  set L : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 4} ∪ {x | 7 / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ 5 / 2} with hLd
  have hUo : IsOpen U :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).union
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  have hbox : ∀ a b : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} := by
    intro a b
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) b).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => ?_
    exact mem_closedBall_zero_iff.2 hx.2
  have hLU : L ⊆ U := by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hLK : L ⊆ K := by
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by linarith⟩
    · exact ⟨by linarith, h2⟩
  have hne : ∀ x : EuclideanSpace ℝ (Fin 2), 0 < ‖x‖ → x ≠ 0 := fun x hx => norm_pos_iff.1 hx
  have hgs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EN) ∞ g U := by
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h0 : x ≠ 0 := hne x (by linarith)
      refine (hT.contMDiffAt.comp x (contMDiffAt_circleProj h0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const
        (show ‖x‖ < 3 / 2 by linarith)] with y hy
      exact ite_eq_left hy
    · have h0 : x ≠ 0 := hne x (by linarith)
      refine (hG.contMDiffAt.comp x (contMDiffAt_circleProj h0)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt
        (show 3 / 2 < ‖x‖ by linarith)] with y hy
      exact ite_eq_right (not_lt.2 hy.le)
  obtain ⟨H⟩ := hTG
  set f : EuclideanSpace ℝ (Fin 2) → N := fun x =>
    H (projIcc 0 1 zero_le_one (2 * ‖x‖ - 5 / 2), proj x) with hf
  have hfc : ContinuousOn f K := by
    refine H.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (continuous_projIcc.comp ((continuous_const.mul continuous_norm).sub
        continuous_const)).continuousOn
    · intro x hx
      exact (contMDiffAt_circleProj (hne x (lt_of_lt_of_le (by norm_num) hx.1))).continuousAt.continuousWithinAt
  have hfg : EqOn g f (L ∩ K) := by
    rintro x ⟨(⟨-, h2⟩ | ⟨h1, -⟩), -⟩
    · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ‖x‖ - 5 / 2) = 0 :=
        projIcc_of_le_left _ (by linarith)
      simp only [hf, hg, e, ite_eq_left (show ‖x‖ < 3 / 2 by linarith)]
      exact (H.apply_zero _).symm
    · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * ‖x‖ - 5 / 2) = 1 :=
        projIcc_of_right_le _ (by linarith)
      simp only [hf, hg, e, ite_eq_right (show ¬‖x‖ < 3 / 2 by linarith)]
      exact (H.apply_one _).symm
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hLc : IsCompact L := (hbox _ _).union (hbox _ _)
  obtain ⟨h, hsm, heq, hder, -, himm, hinj, -⟩ := exists_perturbation A (hbox (1 / 2) (5 / 2)) hLc
    hfc hUo hLU hgs hfg (ι := Empty) (d := fun _ => 0) (fun i => i.elim) (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) (t := 0) (fun i => i.elim) (by omega)
  have hmemK : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ θ : HandleSphere 2,
      ‖(1 + s) • (θ : EuclideanSpace ℝ (Fin 2))‖ = 1 + s ∧
        (1 + s) • (θ : EuclideanSpace ℝ (Fin 2)) ∈ K := by
    intro s hs θ
    have hn : ‖(1 + s) • (θ : EuclideanSpace ℝ (Fin 2))‖ = 1 + s := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1]), norm_eq_of_mem_sphere, mul_one]
    refine ⟨hn, ?_, ?_⟩ <;> rw [hn] <;> linarith [hs.1, hs.2]
  set j : ℝ → HandleSphere 2 → N := fun s θ => h ((1 + s) • (θ : EuclideanSpace ℝ (Fin 2))) with hj
  set ι : ℝ → HandleSphere 2 → EuclideanSpace ℝ (Fin 2) := fun s θ =>
    (1 + s) • (θ : EuclideanSpace ℝ (Fin 2)) with hι
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)) := contMDiff_coe_sphere
  have hιs : ∀ s, ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (ι s) := fun s =>
    (contDiff_id.const_smul (1 + s)).contMDiff.comp hcoe
  have hιd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ,
      Injective (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ι s) θ) := by
    intro s hs θ
    have h1 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) θ
      (g := fun w : EuclideanSpace ℝ (Fin 2) => (1 + s) • w)
      (f := (Subtype.val : HandleSphere 2 → EuclideanSpace ℝ (Fin 2)))
      ((contDiff_id.const_smul (1 + s) : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) =>
        (1 + s) • w).contMDiff.mdifferentiableAt (by simp))
      (hcoe.mdifferentiableAt (by simp))
    have h3 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (1 + s) • w)
        (θ : EuclideanSpace ℝ (Fin 2)) = (1 + s) • ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) (θ : EuclideanSpace ℝ (Fin 2))).const_smul (1 + s)).fderiv
    rw [mfderiv_eq_fderiv, h3] at h1
    have h4 := injective_mvfderiv_subtypeVal_sphere (n := 1) (E := EuclideanSpace ℝ (Fin 2)) θ
    intro v w e
    refine h4 ?_
    have e1 := DFunLike.congr_fun h1 v
    have e2 := DFunLike.congr_fun h1 w
    have e3 := (e1.symm.trans e).trans e2
    have h0 : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) h0 e3
  have hjs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, ∀ᶠ θ' in 𝓝 θ,
      ContMDiffAt (𝓡 1) 𝓘(ℝ, EN) ∞ (j s) θ' := by
    intro s hs θ
    filter_upwards [(hιs s).continuous.continuousAt.eventually (hsm _ (hmemK s hs θ).2)]
      with θ' h'
    exact h'.comp θ' (hιs s).contMDiffAt
  have hjd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, Injective (mfderiv (𝓡 1) 𝓘(ℝ, EN) (j s) θ) := by
    intro s hs θ
    have hx := hmemK s hs θ
    have hax : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EN) ∞ h (ι s θ) :=
      (hsm _ hx.2).self_of_nhds
    by_cases hL : ι s θ ∈ L
    swap
    · have h1 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (I'' := 𝓘(ℝ, EN)) θ (g := h) (f := ι s) (hax.mdifferentiableAt (by simp))
        ((hιs s).mdifferentiableAt (by simp))
      have h3 := himm (by omega) _ hx.2 hL
      intro v w e
      refine hιd s hs θ (h3 ?_)
      exact ((DFunLike.congr_fun h1 v).symm.trans e).trans (DFunLike.congr_fun h1 w)
    · have key : ∀ (P : HandleSphere 2 → N), ContMDiff (𝓡 1) 𝓘(ℝ, EN) ∞ P →
          (∀ θ', Injective (mfderiv (𝓡 1) 𝓘(ℝ, EN) P θ')) → g ∘ ι s = P →
          Injective (mfderiv (𝓡 1) 𝓘(ℝ, EN) (j s) θ) := by
        intro P hP hPd hgP
        have hgx : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EN) ∞ g (ι s θ) :=
          hgs.contMDiffAt (hUo.mem_nhds (hLU hL))
        have heh : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ h) (ι s θ) :=
          A.contMDiff.contMDiffAt.comp _ hax
        have heg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ g) (ι s θ) :=
          A.contMDiff.contMDiffAt.comp _ hgx
        have h1 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e ∘ h) (f := ι s)
          (heh.mdifferentiableAt (by simp)) ((hιs s).mdifferentiableAt (by simp))
        have h3 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e ∘ g) (f := ι s)
          (heg.mdifferentiableAt (by simp)) ((hιs s).mdifferentiableAt (by simp))
        have hde : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
              (A.e ∘ h) (ι s θ) =
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
              (A.e ∘ g) (ι s θ) := by
          rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
          exact hder _ hL
        have hcomp : (A.e ∘ g) ∘ ι s = A.e ∘ P := by rw [comp_assoc, hgP]
        have h4 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, EN))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e) (f := P)
          (A.contMDiff.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
        have h5 := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, EN))
          (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) θ (g := A.e) (f := j s)
          (A.contMDiff.mdifferentiableAt (by simp))
          ((hjs s hs θ).self_of_nhds.mdifferentiableAt (by simp))
        rw [hcomp] at h3
        have hej : (A.e ∘ h) ∘ ι s = A.e ∘ j s := rfl
        rw [hej] at h1
        intro v w e
        refine hPd θ (A.injective_mfderiv (P θ) ?_)
        have E1 : ∀ u, mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j s) θ u =
            mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ P) θ u := by
          intro u
          refine (DFunLike.congr_fun h1 u).trans (Eq.trans ?_ (DFunLike.congr_fun h3 u).symm)
          exact DFunLike.congr_fun hde _
        have E2 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j s) θ v =
            mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ j s) θ w :=
          (DFunLike.congr_fun h5 v).trans ((congrArg (show EN →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
            mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (j s θ)) e).trans
              (DFunLike.congr_fun h5 w).symm)
        exact (DFunLike.congr_fun h4 v).symm.trans ((E1 v).symm.trans (E2.trans
          ((E1 w).trans (DFunLike.congr_fun h4 w))))
      by_cases hlt : 1 + s < 3 / 2
      · refine key T hT hTd (funext fun θ' => ?_)
        change g (ι s θ') = T θ'
        have hn : ‖ι s θ'‖ = 1 + s := (hmemK s hs θ').1
        simp only [hg, hn, ite_eq_left hlt]
        exact congrArg T (circleProj_smul _ (by linarith [hs.1]) θ')
      · refine key G hG hGd (funext fun θ' => ?_)
        change g (ι s θ') = G θ'
        have hn : ‖ι s θ'‖ = 1 + s := (hmemK s hs θ').1
        simp only [hg, hn, ite_eq_right hlt]
        exact congrArg G (circleProj_smul _ (by linarith [hs.1]) θ')
  have hjg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ, ι s θ ∈ L →
      j s θ = if 1 + s < 3 / 2 then T θ else G θ := by
    intro s hs θ hL
    have hn : ‖ι s θ‖ = 1 + s := (hmemK s hs θ).1
    refine (heq hL).trans ?_
    simp only [hg, hn]
    have e : proj (ι s θ) = θ := circleProj_smul _ (by linarith [hs.1]) θ
    rw [e]
  have hji : ∀ s ∈ Icc (0 : ℝ) 1, Injective (j s) := by
    intro s hs θ θ' e
    have h0 : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
    have hιi : ι s θ = ι s θ' → θ = θ' := fun h =>
      Subtype.ext (smul_right_injective (EuclideanSpace ℝ (Fin 2)) h0 h)
    have hLL : ι s θ ∈ L ↔ ι s θ' ∈ L := by
      have h1 : ‖ι s θ‖ = 1 + s := (hmemK s hs θ).1
      have h2 : ‖ι s θ'‖ = 1 + s := (hmemK s hs θ').1
      simp only [hLd, mem_union, mem_ofPred_eq, h1, h2]
    by_cases hL : ι s θ ∈ L
    · rw [hjg s hs θ hL, hjg s hs θ' (hLL.1 hL)] at e
      split_ifs at e
      exacts [hTi e, hGi e]
    · exact hιi (hinj (by omega) _ (hmemK s hs θ).2 hL _ (hmemK s hs θ').2 e)
  obtain ⟨AS⟩ := nonempty_ambient (EuclideanSpace ℝ (Fin 1)) (HandleSphere 2)
  let _ := A.copyRetract
  let _ := AS.copyRetract
  set φ : ℝ × AS.Copy → A.Copy := fun z => copyMap A AS (j z.1) z.2 with hφ
  have hfam : ∀ s ∈ Icc (0 : ℝ) 1, EmbeddingFamily φ s univ := by
    intro s hs
    have hback : ∀ y : AS.Copy, AS.toCopy (AS.ofCopy y) = y := toCopy_ofCopy AS
    refine ⟨⟨fun y _ => ?_, fun y _ y' _ e => ?_⟩, fun y _ => ?_⟩
    · rw [← hback y]
      exact ⟨smoothAt_copyMap A AS (hjs s hs _),
        (injectiveDifferential_copyMap A AS (hjs s hs _)).2 (hjd s hs _)⟩
    · have e1 := congrArg A.ofCopy e
      change A.ofCopy (A.toCopy (j s (AS.ofCopy y))) =
        A.ofCopy (A.toCopy (j s (AS.ofCopy y'))) at e1
      rw [A.ofCopy_toCopy, A.ofCopy_toCopy] at e1
      rw [← hback y, ← hback y', hji s hs e1]
    · rw [← hback y]
      set θ := AS.ofCopy y
      have : Nonempty (ℝ × AS.Copy) := ⟨(s, AS.toCopy θ)⟩
      have : Nonempty AS.Copy := ⟨AS.toCopy θ⟩
      change SmoothNear (ambientMap φ) (s, AS.e θ)
      have hamb : ambientMap φ = fun w : ℝ × EuclideanSpace ℝ (Fin AS.N) =>
          A.e (h ((1 + w.1) • (AS.retract w.2 : EuclideanSpace ℝ (Fin 2)))) := by
        rw [ambientMap_eq_comp]
        funext w
        change A.e (h ((1 + w.1) • ((AS.retract (AS.e (AS.retract w.2)) : HandleSphere 2) :
          EuclideanSpace ℝ (Fin 2)))) = _
        rw [AS.retract_e]
      rw [hamb]
      have hr := AS.contMDiffAt_retract θ
      have htend : Tendsto AS.retract (𝓝 (AS.e θ)) (𝓝 θ) := by
        have h := hr.self_of_nhds.continuousAt.tendsto
        rwa [AS.retract_e] at h
      have hm : ContinuousAt (fun w : ℝ × EuclideanSpace ℝ (Fin AS.N) =>
          (1 + w.1) • (AS.retract w.2 : EuclideanSpace ℝ (Fin 2))) (s, AS.e θ) := by
        refine (continuousAt_const.add continuousAt_fst).smul ?_
        exact continuous_subtype_val.continuousAt.comp
          (ContinuousAt.comp (x := (s, AS.e θ)) (f := Prod.snd) hr.self_of_nhds.continuousAt
            continuousAt_snd)
      have hm0 : (1 + s) • (AS.retract (AS.e θ) : EuclideanSpace ℝ (Fin 2)) =
          (1 + s) • (θ : EuclideanSpace ℝ (Fin 2)) := by rw [AS.retract_e]
      have hev : ∀ᶠ w : ℝ × EuclideanSpace ℝ (Fin AS.N) in 𝓝 (s, AS.e θ),
          ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EN) ∞ h
            ((1 + w.1) • (AS.retract w.2 : EuclideanSpace ℝ (Fin 2))) :=
        hm.tendsto.eventually (hm0 ▸ hsm _ (hmemK s hs θ).2)
      filter_upwards [hev, (continuous_snd.tendsto (s, AS.e θ)).eventually hr] with w h1 h2
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin AS.N)) (𝓡 1) ∞
          (fun w : ℝ × EuclideanSpace ℝ (Fin AS.N) => AS.retract w.2) w :=
        h2.comp w contDiffAt_snd.contMDiffAt
      have h4 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin AS.N))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun w : ℝ × EuclideanSpace ℝ (Fin AS.N) =>
            (1 + w.1) • (AS.retract w.2 : EuclideanSpace ℝ (Fin 2))) w :=
        (contDiffAt_const.add contDiffAt_fst).contMDiffAt.smul (hcoe.contMDiffAt.comp w h3)
      have h5 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EN) ∞ h
          ((1 + w.1) • (AS.retract w.2 : EuclideanSpace ℝ (Fin 2))) := h1
      exact (A.contMDiff.contMDiffAt.comp w (h5.comp w h4)).contDiffAt
  have : CompactSpace AS.Copy :=
    isCompact_iff_compactSpace.1 (isCompact_range AS.contMDiff.continuous)
  have horb := orbit_embeddingFamily (U := univ) isPreconnected_Icc hfam isCompact_univ
    (fun _ _ => univ_mem) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  obtain ⟨e, he, -, hee⟩ := horb
  obtain ⟨F, hF, hF0, hFc, -, hF1⟩ := exists_isotopy_of_isAmbientIsotopyEnd A (U := univ) e he
  refine ⟨F, hF, hF0, hFc, fun θ => ?_⟩
  have hpt := hee.self_of_nhdsSet (mem_univ (AS.toCopy θ))
  have h01 : ∀ s ∈ Icc (0 : ℝ) 1, ι s θ ∈ L → φ (s, AS.toCopy θ) =
      A.toCopy (if 1 + s < 3 / 2 then T θ else G θ) := by
    intro s hs hL
    change A.toCopy (j s (AS.ofCopy (AS.toCopy θ))) = _
    rw [AS.ofCopy_toCopy, hjg s hs θ hL]
  have hL0 : ι 0 θ ∈ L := by
    have hn : ‖ι 0 θ‖ = 1 + 0 := (hmemK 0 (left_mem_Icc.2 zero_le_one) θ).1
    refine Or.inl ?_
    change 1 / 2 ≤ ‖ι 0 θ‖ ∧ ‖ι 0 θ‖ ≤ 5 / 4
    rw [hn]
    norm_num
  have hL1 : ι 1 θ ∈ L := by
    have hn : ‖ι 1 θ‖ = 1 + 1 := (hmemK 1 (right_mem_Icc.2 zero_le_one) θ).1
    refine Or.inr ?_
    change 7 / 4 ≤ ‖ι 1 θ‖ ∧ ‖ι 1 θ‖ ≤ 5 / 2
    rw [hn]
    norm_num
  rw [hF1]
  change e (φ (0, AS.toCopy θ)) = φ (1, AS.toCopy θ) at hpt
  rw [h01 0 (left_mem_Icc.2 zero_le_one) hL0, h01 1 (right_mem_Icc.2 zero_le_one) hL1,
    ite_eq_left (show (1 : ℝ) + 0 < 3 / 2 by norm_num),
    ite_eq_right (show ¬(1 : ℝ) + 1 < 3 / 2 by norm_num)] at hpt
  rw [hpt, A.ofCopy_toCopy]

end Novikov.SmoothCobordism.Slide
