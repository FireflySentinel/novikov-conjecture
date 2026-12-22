module

public import Novikov.HomotopySphere.EvenSurgery.Spheres
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Whitney.DiskEmbedding
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.WallSurgery.Normal.Basic
public import OAI.DifferentialTopology.ManifoldRetracts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery.Representation

open SmoothCobordism (CompactManifold SurgeryTube HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open WallSurgery.Normal (IsTubeImmersion RegularHomotopic tubeModel)

universe u

section Scale

variable {m : ℕ}

def fibreScale (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (Real.sqrt (1 + c ^ 2 * ‖v‖ ^ 2))⁻¹ • v

lemma sqrt_fibreScale_pos (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    0 < Real.sqrt (1 + c ^ 2 * ‖v‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

lemma fibreScale_zero (v : EuclideanSpace ℝ (Fin m)) : fibreScale 0 v = v := by
  simp [fibreScale]

lemma contDiff_fibreScale :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin m) => fibreScale p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin m) => 1 + p.1 ^ 2 * ‖p.2‖ ^ 2 :=
    contDiff_const.add ((contDiff_fst.pow 2).mul (contDiff_snd.norm_sq ℝ))
  exact ((h.sqrt fun p => (by positivity : (0 : ℝ) < 1 + p.1 ^ 2 * ‖p.2‖ ^ 2).ne').inv
    fun p => (sqrt_fibreScale_pos p.1 p.2).ne').smul contDiff_snd

lemma fibreScale_eq {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin m)) :
    fibreScale c v = c⁻¹ • OpenPartialHomeomorph.univUnitBall (c • v) := by
  rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
    smul_comm (Real.sqrt _)⁻¹ c v, inv_smul_smul₀ hc.ne']
  rfl

lemma norm_fibreScale_lt {ε : ℝ} (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin m)) :
    ‖fibreScale ε⁻¹ v‖ < ε := by
  have h : OpenPartialHomeomorph.univUnitBall (ε⁻¹ • v) ∈
      ball (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
  rw [mem_ball_zero_iff] at h
  rw [fibreScale_eq (inv_pos.2 hε), inv_inv, norm_smul, Real.norm_of_nonneg hε.le]
  exact (mul_lt_mul_of_pos_left h hε).trans_eq (mul_one ε)

lemma fibreScale_injective {c : ℝ} (hc : 0 < c) :
    Injective (fibreScale (m := m) c) := by
  intro v w h
  rw [fibreScale_eq hc, fibreScale_eq hc] at h
  have h' := OpenPartialHomeomorph.univUnitBall.injOn (mem_univ (c • v)) (mem_univ (c • w))
    (smul_right_injective _ (inv_ne_zero hc.ne') h)
  exact smul_right_injective _ hc.ne' h'

lemma isLocalDiffeomorph_fibreScale {c : ℝ} (hc : 0 ≤ c) :
    IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ (fibreScale (m := m) c) := by
  intro v
  rcases hc.eq_or_lt with rfl | hc
  · have h : fibreScale (m := m) 0 = Diffeomorph.refl (𝓡 m) (EuclideanSpace ℝ (Fin m)) ∞ :=
      funext fibreScale_zero
    rw [h]
    exact (Diffeomorph.refl (𝓡 m) (EuclideanSpace ℝ (Fin m)) ∞).isLocalDiffeomorph v
  · let L := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin m))
      (Units.mk0 c hc.ne')).toDiffeomorph
    have h : fibreScale (m := m) c = EvenSurgery.ballDiffeomorph m (inv_pos.2 hc) ∘ L :=
      funext fun w => fibreScale_eq hc w
    rw [h]
    exact (L.isLocalDiffeomorph v).comp (𝓡 m) _
      ((EvenSurgery.ballDiffeomorph m (inv_pos.2 hc)).isLocalDiffeomorphAt _ _ _ (mem_univ _))

end Scale

lemma isLocalDiffeomorphAt_prodMap_id {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : N → N} {x : M} {y : N}
    (h : IsLocalDiffeomorphAt J J ∞ f y) :
    IsLocalDiffeomorphAt (I.prod J) (I.prod J) ∞ (Prod.map (id : M → M) f) (x, y) := by
  let Φ := h.localInverse.symm
  have hy : y ∈ Φ.source := h.localInverse_mem_target
  have he : EqOn f Φ Φ.source := fun z hz => by
    have h₁ := h.localInverse_right_inv (Φ.toPartialEquiv.map_source hz)
    have h₂ : h.localInverse (Φ z) = z := Φ.toPartialEquiv.left_inv hz
    rwa [h₂] at h₁
  let Ψ : PartialDiffeomorph (I.prod J) (I.prod J) (M × N) (M × N) ∞ :=
    { toFun := Prod.map id Φ
      invFun := Prod.map id Φ.symm
      source := univ ×ˢ Φ.source
      target := univ ×ˢ Φ.target
      map_source' := fun p hp => ⟨mem_univ _, Φ.map_source' hp.2⟩
      map_target' := fun p hp => ⟨mem_univ _, Φ.map_target' hp.2⟩
      left_inv' := fun p hp => Prod.ext rfl (Φ.left_inv' hp.2)
      right_inv' := fun p hp => Prod.ext rfl (Φ.right_inv' hp.2)
      open_source := isOpen_univ.prod Φ.open_source
      open_target := isOpen_univ.prod Φ.open_target
      contMDiffOn_toFun := contMDiffOn_fst.prodMk
        (Φ.contMDiffOn_toFun.comp contMDiffOn_snd fun _ h => h.2)
      contMDiffOn_invFun := contMDiffOn_fst.prodMk
        (Φ.contMDiffOn_invFun.comp contMDiffOn_snd fun _ h => h.2) }
  have hxy : (x, y) ∈ Ψ.source := ⟨mem_univ _, hy⟩
  refine EvenSurgery.isLocalDiffeomorphAt_congr (Ψ.isLocalDiffeomorphAt _ _ _ hxy) ?_
  filter_upwards [Ψ.open_source.mem_nhds hxy] with p hp
  exact Prod.ext rfl (he hp.2).symm

theorem exists_surgeryTube_regularHomotopic_disjoint {k : ℕ}
    {V : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (g : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → V) (hg : IsTubeImmersion V g)
    {ι : Type*} [Finite ι] (c : ι → HandleSphere (k + 1) → V)
    (hc : ∀ i, ContMDiff (𝓡 (k + 1 - 1)) (manifoldModel (2 * k + 1)) ∞ (c i))
    (hci : ∀ i x, c i x ∈ (manifoldModel (2 * k + 1)).interior V) :
    ∃ T : SurgeryTube V (k + 1) k, RegularHomotopic g T.toFun ∧
      ∀ i x y, T.toFun (x, 0) ≠ c i y := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hint (p) : g p ∈ (manifoldModel (2 * k + 1)).interior V :=
    ((hg p).isInteriorPoint_iff hne).1 BoundarylessManifold.isInteriorPoint
  let Ω := ManifoldInterior (manifoldModel (2 * k + 1)) V
  let g' : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → Ω := fun p =>
    ManifoldInterior.mk (g p) (hint p)
  have hg's : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ g' := fun p =>
    ManifoldInterior.contMDiffAt_iff_val.2 (hg p).contMDiffAt
  have hg'd (p) : Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) g' p) := by
    have h : Injective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) g p) :=
      ((hg p).mfderivToContinuousLinearEquiv hne).injective
    intro v w hvw
    refine h ?_
    have e := ManifoldInterior.mfderiv_eq_val (K := tubeModel (k + 1) k)
      (I := manifoldModel (2 * k + 1)) (M := V) g' p
    exact (DFunLike.congr_fun e v).symm.trans (hvw.trans (DFunLike.congr_fun e w))
  have : Nonempty (HandleSphere (k + 1)) :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  have : Nonempty Ω := ⟨g' (Classical.arbitrary _, 0)⟩
  obtain ⟨A⟩ := SmoothCobordism.Whitney.nonempty_ambient (EV := Fin (2 * k + 1) → ℝ) (V := Ω)
  obtain ⟨R, hdim, hsm⟩ := exists_retract_of_manifold (𝓡 (k + 1 - 1))
    (X := HandleSphere (k + 1))
  let _ := A.copyRetract
  have hchart (y : HandleSphere (k + 1)) :
      OAI.DifferentialTopology.SmoothAt
          (extendedChart (𝓡 (k + 1 - 1)) y).chartMap y ∧
        ∀ᶠ z in 𝓝 (extChartAt (𝓡 (k + 1 - 1)) y y),
          ContDiffAt ℝ ∞ (fun z => R.embed ((extChartAt (𝓡 (k + 1 - 1)) y).symm z)) z := by
    have h := hsm y y (mem_extChartAt_source (I := 𝓡 (k + 1 - 1)) y)
    refine ⟨h.smoothAt, ?_⟩
    have g₂ := h.inverseSmoothAt
    unfold OAI.DifferentialTopology.SmoothAt SmoothNear at g₂
    have : Nonempty (extendedChart (𝓡 (k + 1 - 1)) y).targetSpace :=
      ⟨(0 : EuclideanSpace ℝ (Fin (k + 1 - 1)))⟩
    rw [ambientMap_eq_comp] at g₂
    exact g₂
  have hembed : ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, R.Ambient) ∞ R.embed := fun y => by
    have h₁ := (hchart y).2.self_of_nhds.contMDiffAt.comp y
      (contMDiffAt_extChartAt (I := 𝓡 (k + 1 - 1)) (n := ∞) (x := y))
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 (k + 1 - 1)) y] with w hw
    exact (congrArg R.embed ((extChartAt (𝓡 (k + 1 - 1)) y).left_inv hw)).symm
  let f₀ : HandleSphere (k + 1) → A.Copy := fun x => A.toCopy (g' (x, 0))
  have hAg : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ g') :=
    A.contMDiff.comp hg's
  have hsmooth (b : HandleSphere (k + 1) → Ω)
      (hb : ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ b))
      (x : HandleSphere (k + 1)) :
      OAI.DifferentialTopology.SmoothAt (fun y => A.toCopy (b y)) x := by
    let φ := extChartAt (𝓡 (k + 1 - 1)) x
    let h : EuclideanSpace ℝ (Fin (k + 1 - 1)) → A.Copy := fun z => A.toCopy (b (φ.symm z))
    have hh : OAI.DifferentialTopology.SmoothAt h (φ x) := by
      unfold OAI.DifferentialTopology.SmoothAt SmoothNear
      rw [ambientMap_eq_comp]
      change ∀ᶠ z in 𝓝 (φ x), ContDiffAt ℝ ∞ (fun z => A.e (b (φ.symm z))) z
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
      refine ContMDiffAt.contDiffAt ?_
      have h₁ := (contMDiffOn_extChartAt_symm (I := 𝓡 (k + 1 - 1)) (n := ∞) x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hz)
      exact (hb _).comp z h₁
    have hc' : OAI.DifferentialTopology.SmoothAt (h ∘ φ) x := (hchart x).1.thenComp hh
    refine hc'.congrOfEqOnNhd ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 (k + 1 - 1)) x] with w hw
    exact (congrArg (fun y => A.toCopy (b y)) (φ.left_inv hw)).symm
  have hf₀ (x : HandleSphere (k + 1)) : OAI.DifferentialTopology.SmoothAt f₀ x :=
    hsmooth (fun y => g' (y, 0)) (hAg.comp (contMDiff_id.prodMk contMDiff_const)) x
  let c' : ι → HandleSphere (k + 1) → Ω := fun i y => ManifoldInterior.mk (c i y) (hci i y)
  have hc' (i : ι) : ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      (A.e ∘ c' i) :=
    A.contMDiff.comp fun y => ManifoldInterior.contMDiffAt_iff_val.2 (hc i y)
  let Q : ι → ParametrizedMap A.Copy := fun i =>
    { source := HandleSphere (k + 1)
      map := fun y => A.toCopy (c' i y) }
  obtain ⟨P, _, _, _, n, d⟩ := exists_perturbationFamily (HandleSphere (k + 1))
    (EuclideanSpace ℝ (Fin A.N))
  have hn : ContMDiff (𝓡 (k + 1 - 1)) 𝓘(ℝ, P →L[ℝ] EuclideanSpace ℝ (Fin A.N)) ∞ n := by
    intro x
    have h : ContDiffAt ℝ ∞ (ambientMap n) (R.embed x) := (d.smoothAt x).self_of_nhds
    have e : ambientMap n ∘ R.embed = n := funext fun y => ambientMap_embed n y
    rw [← e]
    exact h.contMDiffAt.comp x (hembed x)
  have hgen : ∀ᶠ s in genericNearZero P, (Injective fun x =>
      A.retract (A.e (g' (x, 0)) + n x s)) ∧
      ∀ i x y, A.retract (A.e (g' (x, 0)) + n x s) ≠ c' i y := by
    have h := near_generalPosition (X := HandleSphere (k + 1)) (Y := A.Copy) (f := f₀)
      (n := n) (b := fun _ => (1 : ℝ)) (K := univ) (L := ∅) (A := range Q) isCompact_univ
      (countable_range Q) (fun x _ => hf₀ x) d
      (fun x => OAI.DifferentialTopology.SmoothAt.const x (1 : ℝ))
      (by
        rw [compl_empty]
        exact eq_univ_of_forall fun _ => one_ne_zero)
    have cover : HasParametrizedCover k (⋃ i, range fun y => A.toCopy (c' i y)) (range Q) := by
      intro z hz
      obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hz
      refine ⟨Q i, mem_range_self i, y, hsmooth (c' i) (hc' i) y, ?_, rfl⟩
      change localDim y ≤ k
      rw [hdim y, finrank_euclideanSpace_fin]
      omega
    refine h.mono fun s p => ?_
    have e (z : HandleSphere (k + 1)) : perturbedMap f₀ n (fun _ => (1 : ℝ)) s z =
        A.toCopy (A.retract (A.e (g' (z, 0)) + n z s)) := by
      change A.toCopy (A.retract (A.e (g' (z, 0)) + ((1 : ℝ) * 1) • n z s)) = _
      rw [one_mul, one_smul]
    refine ⟨fun x y hxy => ?_, fun i x y hxy => ?_⟩
    · refine p.miss (mem_univ x) (mem_univ y) (notMem_empty x) ?_
        ((e x).trans ((congrArg A.toCopy hxy).trans (e y).symm))
      rw [hdim x, hdim y, A.localDim_copy, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega
    · refine p.off cover (mem_univ x) (notMem_empty x) ?_
        (mem_iUnion.2 ⟨i, y, ((e x).trans (congrArg A.toCopy hxy)).symm⟩)
      rw [hdim x, A.localDim_copy, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 1))) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let w : P × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) →
      EuclideanSpace ℝ (Fin A.N) := fun q => A.e (g' q.2) + β q.2.2 • n q.2.1 q.1
  have hw : ContMDiff (𝓘(ℝ, P).prod (tubeModel (k + 1) k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
      w := by
    have h₁ : ContMDiff (𝓘(ℝ, P).prod (tubeModel (k + 1) k))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
        fun q : P × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) => A.e (g' q.2) :=
      hAg.comp contMDiff_snd
    have h₂ : ContMDiff (𝓘(ℝ, P).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞
        fun q : P × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) => β q.2.2 :=
      β.contDiff.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)
    have h₃ : ContMDiff (𝓘(ℝ, P).prod (tubeModel (k + 1) k))
        𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞
        fun q : P × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) => n q.2.1 q.1 :=
      (hn.comp (contMDiff_fst.comp contMDiff_snd)).clm_apply contMDiff_fst
    exact h₁.add (h₂.smul h₃)
  let O : Set (EuclideanSpace ℝ (Fin A.N)) := {z | ∀ᶠ z' in 𝓝 z,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ A.retract z'}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have hAO (y : Ω) : A.e y ∈ O := A.contMDiffAt_retract y
  let G : P × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → Ω := fun q =>
    A.retract (w q)
  have hG (q) (hq : w q ∈ O) : ContMDiffAt (𝓘(ℝ, P).prod (tubeModel (k + 1) k))
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ G q := (Filter.Eventually.self_of_nhds hq).comp q (hw q)
  have hwoff (s : P) (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))
      (hp : β p.2 = 0) : w (s, p) = A.e (g' p) := by
    change A.e (g' p) + β p.2 • n p.1 s = _
    rw [hp, zero_smul, add_zero]
  have hw0 (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
      w (0, p) = A.e (g' p) := by
    change A.e (g' p) + β p.2 • n p.1 0 = _
    rw [map_zero, smul_zero, add_zero]
  have hgood : ∀ᶠ s in 𝓝 (0 : P), ∀ p, w (s, p) ∈ O ∧
      Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
        (fun p => G (s, p)) p) := by
    have hK : IsCompact ((univ : Set (HandleSphere (k + 1))) ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :=
      isCompact_univ.prod (isCompact_closedBall _ _)
    have hcpt : ∀ᶠ s in 𝓝 (0 : P), ∀ p ∈ (univ : Set (HandleSphere (k + 1))) ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, w (s, p) ∈ O ∧
          Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))
            (fun p => A.e (G (s, p))) p) := by
      refine hK.eventually_forall_of_forall_eventually fun p₀ _ => ?_
      let φ := extChartAt (tubeModel (k + 1) k) p₀
      let F : P × (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →
          EuclideanSpace ℝ (Fin A.N) := fun q => A.e (G (q.1, φ.symm q.2))
      let D : Set (P × (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)))) :=
        (univ ×ˢ φ.target) ∩ (fun q => w (q.1, φ.symm q.2)) ⁻¹' O
      have hpair : ContMDiffOn (𝓘(ℝ, P).prod
            𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))))
          (𝓘(ℝ, P).prod (tubeModel (k + 1) k)) ∞ (fun q => (q.1, φ.symm q.2))
          (univ ×ˢ φ.target) :=
        contMDiff_fst.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm p₀).comp
          contMDiff_snd.contMDiffOn fun q (hq : q ∈ (univ : Set P) ×ˢ φ.target) => hq.2)
      have hDo : IsOpen D :=
        (hw.continuous.comp_continuousOn hpair.continuousOn).isOpen_inter_preimage
          (isOpen_univ.prod (isOpen_extChartAt_target p₀)) hO
      have hF : ContDiffOn ℝ ∞ F D := by
        rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        intro q hq
        have h₁ := (hpair q hq.1).contMDiffAt
          ((isOpen_univ.prod (isOpen_extChartAt_target p₀)).mem_nhds hq.1)
        exact (A.contMDiff.contMDiffAt.comp q ((hG _ hq.2).comp q h₁)).contMDiffWithinAt
      let dF := fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ P
        (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))))
      have hdF : ContinuousOn dF D :=
        (hF.continuousOn_fderiv_of_isOpen hDo (by simp)).clm_comp continuousOn_const
      have hslice (q) (hq : q ∈ D) : HasFDerivAt (fun z => F (q.1, z)) (dF q) q.2 := by
        have h₁ : HasFDerivAt F (fderiv ℝ F q) q :=
          ((hF.contDiffAt (hDo.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
        exact h₁.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 q.2)
      have hpart (q) (hq : q ∈ D) : fderiv ℝ (fun z => F (q.1, z)) q.2 = dF q :=
        (hslice q hq).fderiv
      have h0 : ((0 : P), φ p₀) ∈ D := by
        refine ⟨⟨mem_univ _, mem_extChartAt_target p₀⟩, ?_⟩
        change w (0, φ.symm (φ p₀)) ∈ O
        rw [extChartAt_to_inv, hw0]
        exact hAO _
      have hinj0 : Injective (dF (0, φ p₀)) := by
        rw [← hpart _ h0]
        have e : (fun z => F (0, z)) = (A.e ∘ g') ∘ φ.symm := funext fun z => by
          change A.e (A.retract (w (0, φ.symm z))) = _
          rw [hw0, A.retract_e]
          rfl
        have hm : mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g') p₀ =
            fderiv ℝ ((A.e ∘ g') ∘ φ.symm) (φ p₀) := by
          rw [((hAg p₀).mdifferentiableAt hne).mfderiv,
            (tubeModel (k + 1) k).range_eq_univ, fderivWithin_univ]
          rfl
        change Injective (fderiv ℝ (fun z => F (0, z)) (φ p₀))
        rw [e]
        have h₁ : Injective (mfderiv (tubeModel (k + 1) k)
            𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g') p₀) := by
          rw [mfderiv_comp p₀ (A.contMDiff.mdifferentiableAt hne) ((hg's p₀).mdifferentiableAt hne)]
          exact (A.injective_mfderiv _).comp (hg'd p₀)
        rw [hm] at h₁
        exact h₁
      have hev : ∀ᶠ q in 𝓝 ((0 : P), φ p₀), q ∈ D ∧ Injective (dF q) := by
        refine Filter.Eventually.and (hDo.mem_nhds h0) ?_
        exact (hdF.continuousAt (hDo.mem_nhds h0)).preimage_mem_nhds
          (ContinuousLinearMap.isOpen_injective.mem_nhds hinj0)
      have hlim : Tendsto (fun q : P × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
          (q.1, φ q.2)) (𝓝 (0, p₀)) (𝓝 (0, φ p₀)) :=
        continuousAt_fst.prodMk (ContinuousAt.comp (g := φ) (f := Prod.snd)
          (x := ((0 : P), p₀)) (continuousAt_extChartAt p₀) continuousAt_snd)
      have hsrc : ∀ᶠ q in 𝓝 ((0 : P), p₀), q.2 ∈ φ.source :=
        continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds p₀)
      filter_upwards [hlim.eventually hev, hsrc] with q hq hs
      have hqO : w (q.1, q.2) ∈ O := by
        have h : w (q.1, φ.symm (φ q.2)) ∈ O := hq.1.2
        rwa [φ.left_inv hs] at h
      refine ⟨hqO, ?_⟩
      have hFz : DifferentiableAt ℝ (fun z => F (q.1, z)) (φ q.2) :=
        (hslice _ hq.1).differentiableAt
      have hs' : q.2 ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin (k + 1 - 1)))
          (EuclideanSpace ℝ (Fin (k + 1)))) p₀).source := by
        rwa [← extChartAt_source (tubeModel (k + 1) k)]
      have e : (fun p => A.e (G (q.1, p))) =ᶠ[𝓝 q.2] (fun z => F (q.1, z)) ∘ φ := by
        filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hs] with p hp
        change _ = A.e (G (q.1, φ.symm (φ p)))
        rw [φ.left_inv hp]
      rw [e.mfderiv_eq, mfderiv_comp q.2 hFz.mdifferentiableAt
        (mdifferentiableAt_extChartAt hs'), mfderiv_eq_fderiv, hpart _ hq.1]
      exact hq.2.comp (isInvertible_mfderiv_extChartAt hs).bijective.injective
    filter_upwards [hcpt] with s hs p
    by_cases hp : p.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
    · obtain ⟨h₁, h₂⟩ := hs p ⟨mem_univ _, hp⟩
      refine ⟨h₁, ?_⟩
      have hGs : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          (fun p => G (s, p)) p :=
        (((hG _ h₁).comp p (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt hne :)
      have e := mfderiv_comp p (A.contMDiff.mdifferentiableAt hne) hGs
      intro a b hab
      refine h₂ ?_
      exact (DFunLike.congr_fun e a).trans ((congrArg _ hab).trans (DFunLike.congr_fun e b).symm)
    · have h1 : 1 < ‖p.2‖ := by
        rwa [mem_closedBall_zero_iff, not_le] at hp
      have hoff : ∀ᶠ p' in 𝓝 p, β p'.2 = 0 := by
        have h : ∀ᶠ p' in 𝓝 p, 1 < ‖p'.2‖ :=
          (isOpen_lt continuous_const continuous_snd.norm).mem_nhds h1
        refine h.mono fun p' hp' => β.zero_of_le_dist ?_
        rw [dist_zero_right]
        exact hp'.le
      refine ⟨by
        rw [hwoff s p hoff.self_of_nhds]
        exact hAO _, ?_⟩
      have e : (fun p => G (s, p)) =ᶠ[𝓝 p] g' := hoff.mono fun p' hp' => by
        change A.retract (w (s, p')) = _
        rw [hwoff s p' hp', A.retract_e]
      rw [e.mfderiv_eq]
      exact hg'd p
  obtain ⟨r, hr, hrgood⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  have hsmall : ∀ᶠ s in genericNearZero P, s ∈ ball (0 : P) r :=
    Filter.Eventually.filter_mono inf_le_left (ball_mem_nhds _ hr)
  obtain ⟨s, hs, hsinj, hsoff⟩ := (hsmall.and hgen).exists
  have hld (t : P) (ht : ‖t‖ < r) : IsLocalDiffeomorph (tubeModel (k + 1) k)
      𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ fun p => G (t, p) := by
    have hbt := hrgood t (mem_ball_zero_iff.2 ht)
    intro p
    let U := {p | w (t, p) ∈ O}
    have hUo : IsOpen U := hO.preimage
      (hw.continuous.comp (continuous_const.prodMk continuous_id))
    have hon : ContMDiffOn (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
        (fun p => G (t, p)) U := fun q hq =>
      ((hG _ hq).comp q (contMDiffAt_const.prodMk contMDiffAt_id)).contMDiffWithinAt
    let L : (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ]
        (Fin (2 * k + 1) → ℝ) :=
      mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (fun p => G (t, p)) p
    have hL : Injective L := (hbt p).2
    let e := (L.toLinearMap.linearEquivOfInjective hL (by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega)).toContinuousLinearEquiv
    refine EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hUo hon (hbt p).1 e ?_
    exact ((hon.contMDiffAt (hUo.mem_nhds (hbt p).1)).mdifferentiableAt hne).hasMFDerivAt
  have hsr : ‖s‖ < r := mem_ball_zero_iff.1 hs
  have hcore : InjOn (fun p => G (s, p))
      (range fun x : HandleSphere (k + 1) => (x, (0 : EuclideanSpace ℝ (Fin (k + 1))))) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    have e (z : HandleSphere (k + 1)) :
        G (s, (z, 0)) = A.retract (A.e (g' (z, 0)) + n z s) := by
      change A.retract (A.e (g' (z, 0)) +
        β (0 : EuclideanSpace ℝ (Fin (k + 1))) • n z s) = _
      rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), one_smul]
    rw [hsinj ((e x).symm.trans (hxy.trans (e y)))]
  obtain ⟨N, hN, hNinj⟩ := hcore.exists_mem_nhdsSet
    (isCompact_range (continuous_id.prodMk continuous_const))
    (fun p _ => (hld s hsr p).contMDiffAt.continuousAt) fun p _ => by
      have h := hld s hsr p
      refine ⟨h.localInverse.target,
        h.localInverse.open_target.mem_nhds h.localInverse_mem_target, fun a ha b hb e => ?_⟩
      exact (h.localInverse_left_inv ha).symm.trans
        ((congrArg h.localInverse e).trans (h.localInverse_left_inv hb))
  obtain ⟨N', hN'o, hcN, hN'N⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨a, b, -, hbo, ha, hb, hab⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (HandleSphere (k + 1))))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (k + 1))))) hN'o
    (by
      rintro ⟨x, v⟩ ⟨-, hv⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact hcN ⟨x, rfl⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbo 0 (hb rfl)
  let Φ : ℝ → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → V := fun t p =>
    (G (Real.smoothTransition t • s,
      (p.1, fibreScale (Real.smoothTransition t * ε⁻¹) p.2))).val
  have hsmul (t : ℝ) : ‖Real.smoothTransition t • s‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    exact (mul_le_of_le_one_left (norm_nonneg s) (Real.smoothTransition.le_one t)).trans_lt hsr
  have hΦld (t : ℝ) : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      (Φ t) := fun p => by
    have hρ : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
        (Prod.map id (fibreScale (Real.smoothTransition t * ε⁻¹))) p :=
      isLocalDiffeomorphAt_prodMap_id (isLocalDiffeomorph_fibreScale
        (mul_nonneg (Real.smoothTransition.nonneg t) (inv_nonneg.2 hε.le)) p.2)
    exact (hρ.comp 𝓘(ℝ, Fin (2 * k + 1) → ℝ) _ (hld _ (hsmul t) _)).comp
      (manifoldModel (2 * k + 1)) _ (ManifoldInterior.isLocalDiffeomorphAt_val _)
  have hΦ1 (p) : Φ 1 p = (G (s, (p.1, fibreScale ε⁻¹ p.2))).val := by
    change (G (Real.smoothTransition 1 • s,
      (p.1, fibreScale (Real.smoothTransition 1 * ε⁻¹) p.2))).val = _
    rw [Real.smoothTransition.one, one_smul, one_mul]
  have hinj : Injective (Φ 1) := fun p q hpq => by
    rw [hΦ1, hΦ1] at hpq
    have hmem (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
        (p.1, fibreScale ε⁻¹ p.2) ∈ N :=
      hN'N (hab ⟨ha (mem_univ _), hball (mem_ball_zero_iff.2 (norm_fibreScale_lt hε _))⟩)
    have h := hNinj (hmem p) (hmem q) (ManifoldInterior.val_injective hpq)
    exact Prod.ext (Prod.ext_iff.1 h).1
      (fibreScale_injective (inv_pos.2 hε) (Prod.ext_iff.1 h).2)
  have hcont : Continuous (Φ 1) := continuous_iff_continuousAt.2 fun p =>
    (hΦld 1 p).contMDiffAt.continuousAt
  have hdim' : k + 1 + k = 2 * k + 1 := by omega
  have hoff : ∀ i x y, Φ 1 (x, 0) ≠ c i y := by
    intro i x y h
    have h0 : fibreScale ε⁻¹ (0 : EuclideanSpace ℝ (Fin (k + 1))) = 0 := smul_zero _
    rw [hΦ1] at h
    change (G (s, (x, fibreScale ε⁻¹ 0))).val = (c' i y).val at h
    rw [h0] at h
    refine hsoff i x y (Eq.trans ?_ (ManifoldInterior.val_injective h))
    change _ = A.retract (A.e (g' (x, 0)) +
      β (0 : EuclideanSpace ℝ (Fin (k + 1))) • n x s)
    rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), one_smul]
  refine ⟨⟨hdim', Φ 1, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    (hΦld 1).isOpenMap, hΦld 1⟩⟩, ⟨fun t => Φ t, ?_, rfl, fun t => hΦld t, ?_⟩, hoff⟩
  · funext p
    change (G (Real.smoothTransition 0 • s,
      (p.1, fibreScale (Real.smoothTransition 0 * ε⁻¹) p.2))).val = g p
    rw [Real.smoothTransition.zero, zero_smul, zero_mul, fibreScale_zero]
    change (A.retract (w (0, p))).val = g p
    rw [hw0, A.retract_e]
    rfl
  · let F : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → V := fun q =>
      Φ q.1 q.2
    have hF : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞ F := by
      intro q
      have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ) ∞
          fun q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            Real.smoothTransition q.1 :=
        Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
      have h₁ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, P) ∞
          fun q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            Real.smoothTransition q.1 • s := hτ.smul contMDiff_const
      have h₂ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (𝓡 (k + 1)) ∞
          fun q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            fibreScale (Real.smoothTransition q.1 * ε⁻¹) q.2.2 := by
        have h := (hτ.mul (contMDiff_const (c := ε⁻¹))).prodMk_space
          (contMDiff_snd.comp contMDiff_snd)
        exact contDiff_fibreScale.contMDiff.comp h
      have h₃ : ContMDiff (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
          (𝓘(ℝ, P).prod (tubeModel (k + 1) k)) ∞
          fun q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            (Real.smoothTransition q.1 • s,
              (q.2.1, fibreScale (Real.smoothTransition q.1 * ε⁻¹) q.2.2)) :=
        h₁.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk h₂)
      have hbt := hrgood _ (mem_ball_zero_iff.2 (hsmul q.1))
      have hGF : ContMDiffAt (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
          (fun q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
            G (Real.smoothTransition q.1 • s,
              (q.2.1, fibreScale (Real.smoothTransition q.1 * ε⁻¹) q.2.2))) q :=
        ContMDiffAt.comp (g := G) q (hG (Real.smoothTransition q.1 • s,
          (q.2.1, fibreScale (Real.smoothTransition q.1 * ε⁻¹) q.2.2))
            (hbt (q.2.1, fibreScale (Real.smoothTransition q.1 * ε⁻¹) q.2.2)).1) (h₃ q)
      exact ManifoldInterior.contMDiff_val.contMDiffAt.comp q hGF
    let z : unitInterval × TangentBundle (tubeModel (k + 1) k)
          (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) →
        TangentBundle (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
          (ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))) := fun q =>
      (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (tubeModel (k + 1) k)
        (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))).symm
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm ((q.1 : ℝ), (0 : ℝ)), q.2)
    have hz : Continuous z := by
      refine (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous.comp
        (Continuous.prodMk ?_ continuous_snd)
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
    refine ((hF.continuous_tangentMap (mod_cast le_top)).comp hz).congr fun q => ?_
    have hι : ContMDiff (tubeModel (k + 1) k) (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) ∞
        fun p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) => ((q.1 : ℝ), p) :=
      contMDiff_const.prodMk contMDiff_id
    have hcomp := tangentMap_comp_at (I := tubeModel (k + 1) k)
      (I' := 𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k)) (I'' := manifoldModel (2 * k + 1))
      (g := F) (f := fun p => ((q.1 : ℝ), p)) q.2
      ((hF _).mdifferentiableAt hne) ((hι _).mdifferentiableAt hne)
    have hιq : tangentMap (tubeModel (k + 1) k) (𝓘(ℝ, ℝ).prod (tubeModel (k + 1) k))
        (fun p => ((q.1 : ℝ), p)) q.2 = z q := by
      rw [tangentMap, mfderiv_prod_right]
      rfl
    rw [hιq] at hcomp
    exact hcomp.symm

theorem exists_surgeryTube_regularHomotopic {k : ℕ}
    {V : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (g : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → V) (hg : IsTubeImmersion V g) :
    ∃ T : SurgeryTube V (k + 1) k, RegularHomotopic g T.toFun := by
  obtain ⟨T, hT, -⟩ := exists_surgeryTube_regularHomotopic_disjoint g hg (ι := Empty)
    (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  exact ⟨T, hT⟩

end Novikov.HomotopySphere.OddSurgery.Representation
