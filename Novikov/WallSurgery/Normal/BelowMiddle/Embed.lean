module

public import Novikov.WallSurgery.Normal.BelowMiddle.EmbedPerturb
public import Novikov.WallSurgery.Normal.BelowMiddle.EmbedIsotopy

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open HomotopySphere.OddSurgery.Representation (fibreScale fibreScale_zero contDiff_fibreScale
  norm_fibreScale_lt fibreScale_injective isLocalDiffeomorph_fibreScale
  isLocalDiffeomorphAt_prodMap_id)
open HomotopySphere

universe u

theorem exists_surgeryTube_regularHomotopic_of_two_mul_le {n q m : ℕ}
    {V : CompactManifold.{u} (manifoldModel n)} (h : q + m = n) (hq : 2 * q ≤ n)
    (g : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V) (hg : IsTubeImmersion V g) :
    ∃ T : SurgeryTube V q m, RegularHomotopic g T.toFun := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · have he : IsEmpty (HandleSphere 0 × EuclideanSpace ℝ (Fin (m + 1))) := inferInstance
    refine ⟨⟨h, g, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      continuous_of_discreteTopology (fun a => isEmptyElim a) hg.isOpenMap, hg⟩⟩,
      ⟨fun _ => g, rfl, rfl, fun _ => hg, ?_⟩⟩
    have : IsEmpty (unitInterval × TangentBundle (tubeModel 0 m)
        (HandleSphere 0 × EuclideanSpace ℝ (Fin (m + 1)))) :=
      ⟨fun p => he.false p.2.proj⟩
    exact continuous_of_discreteTopology
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hint (p) : g p ∈ (manifoldModel n).interior V :=
    ((hg p).isInteriorPoint_iff hne).1 BoundarylessManifold.isInteriorPoint
  let Ω := ManifoldInterior (manifoldModel n) V
  let g' : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → Ω := fun p =>
    ManifoldInterior.mk (g p) (hint p)
  have hg's : ContMDiff (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) ∞ g' := fun p =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hg p).contMDiffAt
  have hg'd (p) : Injective (mfderiv (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) g' p) := by
    have h : Injective (mfderiv (tubeModel q m) (manifoldModel n) g p) :=
      ((hg p).mfderivToContinuousLinearEquiv hne).injective
    intro v w hvw
    refine h ?_
    have e := ManifoldInterior.mfderiv_eq_val (K := tubeModel q m)
      (I := manifoldModel n) (M := V) g' p
    exact (DFunLike.congr_fun e v).symm.trans (hvw.trans (DFunLike.congr_fun e w))
  have : Nonempty (HandleSphere q) :=
    ⟨⟨EuclideanSpace.single ⟨0, hq0⟩ 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty Ω := ⟨g' (Classical.arbitrary _, 0)⟩
  obtain ⟨A⟩ := SmoothCobordism.Whitney.nonempty_ambient (EV := Fin n → ℝ) (V := Ω)
  obtain ⟨R, hdim, hsm⟩ := exists_retract_of_manifold (𝓡 (q - 1))
    (X := HandleSphere q)
  let _ := A.copyRetract
  have hchart (y : HandleSphere q) :
      OAI.DifferentialTopology.SmoothAt
          (extendedChart (𝓡 (q - 1)) y).chartMap y ∧
        ∀ᶠ z in 𝓝 (extChartAt (𝓡 (q - 1)) y y),
          ContDiffAt ℝ ∞ (fun z => R.embed ((extChartAt (𝓡 (q - 1)) y).symm z)) z := by
    have h := hsm y y (mem_extChartAt_source (I := 𝓡 (q - 1)) y)
    refine ⟨h.smoothAt, ?_⟩
    have g₂ := h.inverseSmoothAt
    unfold OAI.DifferentialTopology.SmoothAt SmoothNear at g₂
    have : Nonempty (extendedChart (𝓡 (q - 1)) y).targetSpace :=
      ⟨(0 : EuclideanSpace ℝ (Fin (q - 1)))⟩
    rw [ambientMap_eq_comp] at g₂
    exact g₂
  have hembed : ContMDiff (𝓡 (q - 1)) 𝓘(ℝ, R.Ambient) ∞ R.embed := fun y => by
    have h₁ := (hchart y).2.self_of_nhds.contMDiffAt.comp y
      (contMDiffAt_extChartAt (I := 𝓡 (q - 1)) (n := ∞) (x := y))
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 (q - 1)) y] with w hw
    exact (congrArg R.embed ((extChartAt (𝓡 (q - 1)) y).left_inv hw)).symm
  let f₀ : HandleSphere q → A.Copy := fun x => A.toCopy (g' (x, 0))
  have hAg : ContMDiff (tubeModel q m) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ g') :=
    A.contMDiff.comp hg's
  have hsmooth (b : HandleSphere q → Ω)
      (hb : ContMDiff (𝓡 (q - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ b))
      (x : HandleSphere q) :
      OAI.DifferentialTopology.SmoothAt (fun y => A.toCopy (b y)) x := by
    let φ := extChartAt (𝓡 (q - 1)) x
    let h : EuclideanSpace ℝ (Fin (q - 1)) → A.Copy := fun z => A.toCopy (b (φ.symm z))
    have hh : OAI.DifferentialTopology.SmoothAt h (φ x) := by
      unfold OAI.DifferentialTopology.SmoothAt SmoothNear
      rw [ambientMap_eq_comp]
      change ∀ᶠ z in 𝓝 (φ x), ContDiffAt ℝ ∞ (fun z => A.e (b (φ.symm z))) z
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
      refine ContMDiffAt.contDiffAt ?_
      have h₁ := (contMDiffOn_extChartAt_symm (I := 𝓡 (q - 1)) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz)
      exact (hb _).comp z h₁
    have hc' : OAI.DifferentialTopology.SmoothAt (h ∘ φ) x := (hchart x).1.thenComp hh
    refine hc'.congrOfEqOnNhd ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 (q - 1)) x] with w hw
    exact (congrArg (fun y => A.toCopy (b y)) (φ.left_inv hw)).symm
  have hf₀ (x : HandleSphere q) : OAI.DifferentialTopology.SmoothAt f₀ x :=
    hsmooth (fun y => g' (y, 0)) (hAg.comp (contMDiff_id.prodMk contMDiff_const)) x
  obtain ⟨P, _, _, _, nu, d⟩ := exists_perturbationFamily (HandleSphere q)
    (EuclideanSpace ℝ (Fin A.N))
  have hn : ContMDiff (𝓡 (q - 1)) 𝓘(ℝ, P →L[ℝ] EuclideanSpace ℝ (Fin A.N)) ∞ nu := by
    intro x
    have h : ContDiffAt ℝ ∞ (ambientMap nu) (R.embed x) := (d.smoothAt x).self_of_nhds
    have e : ambientMap nu ∘ R.embed = nu := funext fun y => ambientMap_embed nu y
    rw [← e]
    exact h.contMDiffAt.comp x (hembed x)
  have hgen : ∀ᶠ s in genericNearZero P, Injective fun x =>
      A.retract (A.e (g' (x, 0)) + nu x s) := by
    have h := near_generalPosition (X := HandleSphere q) (Y := A.Copy) (f := f₀)
      (n := nu) (b := fun _ => (1 : ℝ)) (K := univ) (L := ∅)
      (A := (∅ : Set (ParametrizedMap A.Copy))) isCompact_univ
      countable_empty (fun x _ => hf₀ x) d
      (fun x => OAI.DifferentialTopology.SmoothAt.const x (1 : ℝ))
      (by
        rw [compl_empty]
        exact eq_univ_of_forall fun _ => one_ne_zero)
    refine h.mono fun s p => ?_
    have e (z : HandleSphere q) : perturbedMap f₀ nu (fun _ => (1 : ℝ)) s z =
        A.toCopy (A.retract (A.e (g' (z, 0)) + nu z s)) := by
      change A.toCopy (A.retract (A.e (g' (z, 0)) + ((1 : ℝ) * 1) • nu z s)) = _
      rw [one_mul, one_smul]
    intro x y hxy
    refine p.miss (mem_univ x) (mem_univ y) (notMem_empty x) ?_
      ((e x).trans ((congrArg A.toCopy hxy).trans (e y).symm))
    rw [hdim x, hdim y, A.localDim_copy, finrank_euclideanSpace_fin, finrank_fin_fun]
    omega
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let w : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) →
      EuclideanSpace ℝ (Fin A.N) := fun q => A.e (g' q.2) + β q.2.2 • nu q.2.1 q.1
  have hw : ContMDiff (𝓘(ℝ, P).prod (tubeModel q m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      w := by
    have h₁ : ContMDiff (𝓘(ℝ, P).prod (tubeModel q m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
        fun q : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) => A.e (g' q.2) :=
      hAg.comp contMDiff_snd
    have h₂ : ContMDiff (𝓘(ℝ, P).prod (tubeModel q m)) 𝓘(ℝ, ℝ) ∞
        fun q : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) => β q.2.2 :=
      β.contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)
    have h₃ : ContMDiff (𝓘(ℝ, P).prod (tubeModel q m))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
        fun q : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) => nu q.2.1 q.1 :=
      (hn.comp (contMDiff_fst.comp contMDiff_snd)).clm_apply contMDiff_fst
    exact h₁.add (h₂.smul h₃)
  have hwout (s : P) (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (hp : 1 < ‖p.2‖) :
      w (s, p) = A.e (g' p) := by
    change A.e (g' p) + β p.2 • nu p.1 s = _
    have h0 : β p.2 = 0 := β.zero_of_le_dist (by rw [dist_zero_right]; exact hp.le)
    rw [h0, zero_smul, add_zero]
  have hw0 (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) :
      w (0, p) = A.e (g' p) := by
    change A.e (g' p) + β p.2 • nu p.1 0 = _
    rw [map_zero, smul_zero, add_zero]
  have hgood := eventually_injective_mfderiv_perturbation A g' hg's hg'd w hw hw0 hwout
  let G : P × (HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) → Ω := fun q => A.retract (w q)
  obtain ⟨r, hr, hrgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  have hsmall : ∀ᶠ s in genericNearZero P, s ∈ ball (0 : P) r :=
    Filter.Eventually.filter_mono inf_le_left (ball_mem_nhds _ hr)
  obtain ⟨s, hs, hsinj⟩ := (hsmall.and hgen).exists
  have hsm (t : P) (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) (ht : ‖t‖ < r) :
      ContMDiffAt (𝓘(ℝ, P).prod (tubeModel q m)) 𝓘(ℝ, Fin n → ℝ) ∞ G (t, p) :=
    ((hrgood t (mem_ball_zero_iff.2 ht) p).1.self_of_nhds).comp (t, p) (hw (t, p))
  have hld (t : P) (ht : ‖t‖ < r) : IsLocalDiffeomorph (tubeModel q m)
      𝓘(ℝ, Fin n → ℝ) ∞ fun p => G (t, p) := by
    intro p
    have hon : ContMDiff (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) ∞ (fun p => G (t, p)) := fun x =>
      (hsm t x ht).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    let L : (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ]
        (Fin n → ℝ) :=
      mfderiv (tubeModel q m) 𝓘(ℝ, Fin n → ℝ) (fun p => G (t, p)) p
    have hL : Injective L := (hrgood t (mem_ball_zero_iff.2 ht) p).2
    let e := (L.toLinearMap.linearEquivOfInjective hL (by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega)).toContinuousLinearEquiv
    refine EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ hon.contMDiffOn
      (mem_univ p) e ?_
    exact ((hon p).mdifferentiableAt hne).hasMFDerivAt
  have hsr : ‖s‖ < r := mem_ball_zero_iff.1 hs
  have hG0 (p : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1))) : (G (0, p)).val = g p := by
    change (A.retract (w (0, p))).val = g p
    rw [hw0, A.retract_e]
    rfl
  have hcore : InjOn (fun p => G (s, p))
      (range fun x : HandleSphere q => (x, (0 : EuclideanSpace ℝ (Fin (m + 1))))) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have e (z : HandleSphere q) :
        G (s, (z, 0)) = A.retract (A.e (g' (z, 0)) + nu z s) := by
      change A.retract (A.e (g' (z, 0)) +
        β (0 : EuclideanSpace ℝ (Fin (m + 1))) • nu z s) = _
      rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), one_smul]
    rw [hsinj ((e x).symm.trans (hxy.trans (e y)))]
  exact exists_surgeryTube_of_perturbation h g G hsr hsm hld hG0 hcore

end Novikov.WallSurgery.Normal
