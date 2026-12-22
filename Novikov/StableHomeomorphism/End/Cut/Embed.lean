module

public import Novikov.SmoothCobordism.Whitney.DiskEmbedding

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.EndCollar

open Novikov.SmoothCobordism.Whitney

variable {EV V EM M : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace M]
  [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem continuous_ofCopy (A : Ambient EV V) : Continuous A.ofCopy := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  obtain ⟨y, x, rfl⟩ := y
  have h : ContinuousAt A.retract (A.e x) :=
    ((A.contMDiffAt_retract x).self_of_nhds).continuousAt
  exact ContinuousAt.comp (x := (⟨A.e x, mem_range_self x⟩ : A.Copy)) (f := Subtype.val) h
    continuous_subtype_val.continuousAt

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem toCopy_ofCopy (A : Ambient EV V) (y : A.Copy) : A.toCopy (A.ofCopy y) = y :=
  Subtype.ext (A.e_ofCopy y)

def copyMap (A : Ambient EV V) (AM : Ambient EM M) (f : M → V) : AM.Copy → A.Copy :=
  fun z => A.toCopy (f (AM.ofCopy z))

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem ambientMap_copyMap [Nonempty M] (A : Ambient EV V) (AM : Ambient EM M) (f : M → V) :
    letI := A.copyRetract
    letI := AM.copyRetract
    ambientMap (copyMap A AM f) = A.e ∘ f ∘ AM.retract := by
  let _ := A.copyRetract
  let _ := AM.copyRetract
  have : Nonempty AM.Copy := ⟨AM.toCopy (Classical.arbitrary M)⟩
  rw [ambientMap_eq_comp]
  funext w
  change A.e (f (AM.retract (AM.e (AM.retract w)))) = A.e (f (AM.retract w))
  rw [AM.retract_e]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem eventually_contDiffAt_copyMap (A : Ambient EV V) (AM : Ambient EM M) {f : M → V} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ f y) :
    ∀ᶠ w in 𝓝 (AM.e x), ContDiffAt ℝ ∞ (A.e ∘ f ∘ AM.retract) w := by
  have hr := AM.contMDiffAt_retract x
  have htend : Tendsto AM.retract (𝓝 (AM.e x)) (𝓝 x) := by
    have h := hr.self_of_nhds.continuousAt.tendsto
    rwa [AM.retract_e] at h
  filter_upwards [hr, htend.eventually hf] with w h1 h2
  exact (A.contMDiff.contMDiffAt.comp w (h2.comp w h1)).contDiffAt

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem smoothAt_copyMap (A : Ambient EV V) (AM : Ambient EM M) {f : M → V} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ f y) :
    letI := A.copyRetract
    letI := AM.copyRetract
    OAI.DifferentialTopology.SmoothAt (copyMap A AM f) (AM.toCopy x) := by
  let _ := A.copyRetract
  let _ := AM.copyRetract
  have : Nonempty M := ⟨x⟩
  change SmoothNear (ambientMap (copyMap A AM f)) (AM.e x)
  rw [ambientMap_copyMap]
  exact eventually_contDiffAt_copyMap A AM hf

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem injectiveDifferential_copyMap (A : Ambient EV V) (AM : Ambient EM M) {f : M → V} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ f y) :
    letI := A.copyRetract
    letI := AM.copyRetract
    InjectiveDifferential (copyMap A AM f) (AM.toCopy x) ↔
      Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x) := by
  let _ := A.copyRetract
  let _ := AM.copyRetract
  have : Nonempty M := ⟨x⟩
  have hfx := hf.self_of_nhds
  have hρ : DifferentiableAt ℝ (A.e ∘ f ∘ AM.retract) (AM.e x) :=
    (eventually_contDiffAt_copyMap A AM hf).self_of_nhds.differentiableAt (by simp)
  have he : (A.e ∘ f ∘ AM.retract) ∘ AM.e = A.e ∘ f := funext fun z => by
    change A.e (f (AM.retract (AM.e z))) = A.e (f z)
    rw [AM.retract_e]
  have h1 := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e ∘ f ∘ AM.retract) (f := AM.e)
    hρ.mdifferentiableAt (AM.contMDiff.mdifferentiableAt (by simp))
  rw [he, mfderiv_eq_fderiv] at h1
  have h2 := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := f)
    (A.contMDiff.mdifferentiableAt (by simp)) (hfx.mdifferentiableAt (by simp))
  set P : EM →L[ℝ] EuclideanSpace ℝ (Fin AM.N) :=
    mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) AM.e x with hP
  set Q : EM →L[ℝ] EV := mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x with hQ
  set R : EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
    mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (f x) with hR
  have hkey : ∀ w : EM, (show EuclideanSpace ℝ (Fin A.N) from
      differential (copyMap A AM f) (AM.toCopy x) (P w)) = R (Q w) := by
    intro w
    change fderiv ℝ (ambientMap (copyMap A AM f)) (AM.e x) (P w) = R (Q w)
    rw [ambientMap_copyMap]
    exact (DFunLike.congr_fun h1 w).symm.trans (DFunLike.congr_fun h2 w)
  have hRi : Injective R := A.injective_mfderiv (f x)
  have hPi : Injective P := AM.injective_mfderiv x
  have htan : tangentSpace (AM.toCopy x) = LinearMap.range P.toLinearMap := AM.tangentSpace_copy x
  constructor
  · intro h
    change Injective Q
    refine (injective_iff_map_eq_zero Q).2 fun w hw => ?_
    have h0 : P w = 0 := by
      refine h (P w) (htan ▸ ⟨w, rfl⟩) ?_
      exact (hkey w).trans (by rw [hw, map_zero])
    exact hPi (h0.trans (map_zero P).symm)
  · intro h v hv h0
    rw [htan] at hv
    obtain ⟨w, rfl⟩ := hv
    have h3 : R (Q w) = 0 := (hkey w).symm.trans h0
    have h4 : Q w = 0 := hRi (h3.trans (map_zero R).symm)
    have h5 : w = 0 := h (h4.trans (map_zero Q).symm)
    change P w = 0
    rw [h5, map_zero]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem eventually_contMDiffAt_of_smoothAt [Nonempty M] (A : Ambient EV V) (AM : Ambient EM M)
    {a : M → V} {x : M}
    (h : letI := A.copyRetract
      letI := AM.copyRetract
      OAI.DifferentialTopology.SmoothAt (copyMap A AM a) (AM.toCopy x)) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ a y := by
  let _ := A.copyRetract
  let _ := AM.copyRetract
  change SmoothNear (ambientMap (copyMap A AM a)) (AM.e x) at h
  rw [ambientMap_copyMap] at h
  filter_upwards [(AM.contMDiff.continuous.tendsto x).eventually h] with y hy
  have h1 : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ a) y := by
    refine (hy.contMDiffAt.comp y AM.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)
    change A.e (a z) = A.e (a (AM.retract (AM.e z)))
    rw [AM.retract_e]
  refine ((A.contMDiffAt_retract (a y)).self_of_nhds.comp y h1).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  exact (A.retract_e (a z)).symm

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] [FiniteDimensional ℝ EM]
  [IsManifold 𝓘(ℝ, EM) ∞ M] in
theorem exists_embedding_rel [Nonempty M] (A : Ambient EV V) (AM : Ambient EM M)
    (h : 2 * finrank ℝ EM < finrank ℝ EV) {K L : Set M} (hK : IsCompact K) (hL : IsCompact L)
    {f g : M → V} (hf : ContinuousOn f K) {U : Set M} (hU : IsOpen U) (hLU : L ⊆ U)
    (hg : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ g U)
    (hgd : ∀ x ∈ L, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x)) (hgi : InjOn g L)
    (hfg : EqOn g f (L ∩ K)) {ι : Type*} [Finite ι] {C : ι → Set M} {O : ι → Set V}
    (hC : ∀ n, IsCompact (C n)) (hCK : ∀ n, C n ⊆ K) (hO : ∀ n, IsOpen (O n))
    (hfO : ∀ n, MapsTo f (C n) (O n)) :
    ∃ a : M → V, (∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ a z) ∧
      (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) a x)) ∧ InjOn a K ∧ EqOn a g L ∧
      ∀ n, MapsTo a (C n) (O n) := by
  let _ := A.copyRetract
  let _ := AM.copyRetract
  set f0 : AM.Copy → A.Copy := copyMap A AM f with hf0
  set g0 : AM.Copy → A.Copy := copyMap A AM g with hg0
  have hback : ∀ x, AM.ofCopy (AM.toCopy x) = x := AM.ofCopy_toCopy
  have htoinj : Injective AM.toCopy := LeftInverse.injective (g := AM.ofCopy) hback
  have hf0c : ContinuousOn f0 (AM.toCopy '' K) := by
    refine A.continuous_toCopy.comp_continuousOn (hf.comp (continuous_ofCopy AM).continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    rwa [hback]
  have hev : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ g y := fun x hx => by
    filter_upwards [hU.mem_nhds (hLU hx)] with y hy
    exact hg.contMDiffAt (hU.mem_nhds hy)
  have hg0e : EmbeddingOn g0 (AM.toCopy '' L) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨smoothAt_copyMap A AM (hev x hx),
        (injectiveDifferential_copyMap A AM (hev x hx)).2 (hgd x hx)⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
      have h1 := congrArg A.ofCopy hxy
      change A.ofCopy (A.toCopy (g (AM.ofCopy (AM.toCopy x)))) =
        A.ofCopy (A.toCopy (g (AM.ofCopy (AM.toCopy y)))) at h1
      rw [hback, hback, A.ofCopy_toCopy, A.ofCopy_toCopy] at h1
      rw [hgi hx hy h1]
  have hq : EqOn g0 f0 (AM.toCopy '' L ∩ AM.toCopy '' K) := by
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
    have h1 : y = x := htoinj hxy
    subst h1
    change A.toCopy (g (AM.ofCopy (AM.toCopy y))) = A.toCopy (f (AM.ofCopy (AM.toCopy y)))
    rw [hback]
    exact congrArg A.toCopy (hfg ⟨hx, hy⟩)
  have hpos := embeddingOn_position (X := AM.Copy) (Y := A.Copy) (f := f0) (g := g0)
    (hK.image AM.continuous_toCopy) (hL.image AM.continuous_toCopy) hf0c hg0e hq (t := 0)
    (R := ∅) ⟨∅, countable_empty, fun y hy => hy.elim⟩ (n := finrank ℝ EM) (m := finrank ℝ EV)
    AM.localDim_copy A.localDim_copy h (by omega)
  have hnear : ∀ n, ∀ᶠ b in compactOpenNhds (AM.toCopy '' K) f0,
      MapsTo b (AM.toCopy '' C n) {y | A.ofCopy y ∈ O n} := by
    intro n
    have hOo : IsOpen {y : A.Copy | A.ofCopy y ∈ O n} := (hO n).preimage (continuous_ofCopy A)
    refine compactOpenNhds_open ((hC n).image AM.continuous_toCopy) (image_mono (hCK n)) hOo ?_
    rintro _ ⟨x, hx, rfl⟩
    change A.ofCopy (A.toCopy (f (AM.ofCopy (AM.toCopy x)))) ∈ O n
    rw [hback, A.ofCopy_toCopy]
    exact hfO n hx
  obtain ⟨a0, ⟨ha0e, ha0j, -⟩, ha0O⟩ :=
    (hpos.and_eventually (eventually_all.mpr hnear)).exists
  set a : M → V := fun x => A.ofCopy (a0 (AM.toCopy x)) with ha
  have ha0 : a0 = copyMap A AM a := by
    funext z
    change a0 z = A.toCopy (A.ofCopy (a0 (AM.toCopy (AM.ofCopy z))))
    rw [toCopy_ofCopy, toCopy_ofCopy]
  have hsm : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ a z := fun x hx =>
    eventually_contMDiffAt_of_smoothAt A AM
      (ha0 ▸ (ha0e.immersionAt _ (mem_image_of_mem _ hx)).smoothAt)
  refine ⟨a, hsm, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_, fun n x hx => ?_⟩
  · refine (injectiveDifferential_copyMap A AM (hsm x hx)).1 ?_
    exact ha0 ▸ (ha0e.immersionAt _ (mem_image_of_mem _ hx)).injectiveDifferential
  · refine htoinj (ha0e.injOn (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ?_)
    have h1 := congrArg A.toCopy hxy
    change A.toCopy (A.ofCopy (a0 (AM.toCopy x))) = A.toCopy (A.ofCopy (a0 (AM.toCopy y))) at h1
    rwa [toCopy_ofCopy, toCopy_ofCopy] at h1
  · change A.ofCopy (a0 (AM.toCopy x)) = g x
    rw [ha0j.eqOn (mem_image_of_mem _ hx)]
    change A.ofCopy (A.toCopy (g (AM.ofCopy (AM.toCopy x)))) = g x
    rw [hback, A.ofCopy_toCopy]
  · exact ha0O n (mem_image_of_mem _ hx)

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem exists_compacts_homotopic (A : Ambient EV V) {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (f : C(X, V)) {O : Set V} (hO : IsOpen O) (hfO : ∀ x, f x ∈ O) :
    ∃ (t : Finset X) (C : X → Set X) (U : X → Set V), (∀ i, IsCompact (C i)) ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, MapsTo f (C i) (U i)) ∧
      ∀ a : C(X, V), (∀ i ∈ t, MapsTo a (C i) (U i)) →
        ∃ H : ContinuousMap.Homotopy f a, ∀ p, H p ∈ O := by
  set G : Set (EuclideanSpace ℝ (Fin A.N)) := interior {w | ContinuousAt A.retract w} with hG
  set D : Set (EuclideanSpace ℝ (Fin A.N)) := G ∩ A.retract ⁻¹' O with hD
  have hGc : ContinuousOn A.retract G := fun w hw =>
    (interior_subset hw : ContinuousAt A.retract w).continuousWithinAt
  have hDo : IsOpen D := hGc.isOpen_inter_preimage isOpen_interior hO
  have hmem : ∀ x, A.e (f x) ∈ D := fun x => by
    refine ⟨mem_interior_iff_mem_nhds.2 ?_, ?_⟩
    · exact (A.contMDiffAt_retract (f x)).mono fun w hw => hw.continuousAt
    · change A.retract (A.e (f x)) ∈ O
      rw [A.retract_e]
      exact hfO x
  choose r hr hball using fun x => Metric.isOpen_iff.1 hDo _ (hmem x)
  set U : X → Set V := fun i => A.e ⁻¹' ball (A.e (f i)) (r i) with hU
  have hUo : ∀ i, IsOpen (U i) := fun i => isOpen_ball.preimage A.contMDiff.continuous
  have hC : ∀ i, ∃ C : Set X, IsCompact C ∧ i ∈ interior C ∧ C ⊆ f ⁻¹' U i := fun i =>
    exists_compact_subset ((hUo i).preimage f.continuous) (mem_ball_self (hr i))
  choose C hCc hCi hCs using hC
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun i => interior (C i))
    fun i _ => isOpen_interior.mem_nhds (hCi i)
  refine ⟨t, C, U, hCc, hUo, fun i x hx => hCs i hx, fun a ha => ?_⟩
  set w : unitInterval × X → EuclideanSpace ℝ (Fin A.N) := fun p =>
    (1 - (p.1 : ℝ)) • A.e (f p.2) + (p.1 : ℝ) • A.e (a p.2) with hw
  have hwc : Continuous w := by
    have h1 : Continuous fun p : unitInterval × X => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub h1).smul
      (A.contMDiff.continuous.comp (f.continuous.comp continuous_snd))).add
      (h1.smul (A.contMDiff.continuous.comp (a.continuous.comp continuous_snd)))
  have hwD : ∀ p, w p ∈ D := by
    intro p
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.1 (ht (mem_univ p.2))
    refine hball i ?_
    exact (convex_ball (A.e (f i)) (r i)) (hCs i (interior_subset hp))
      (ha i hi (interior_subset hp)) (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)
  have hrc : Continuous fun p => A.retract (w p) :=
    hGc.comp_continuous hwc fun p => (hwD p).1
  refine ⟨⟨⟨fun p => A.retract (w p), hrc⟩, fun x => ?_, fun x => ?_⟩, fun p => (hwD p).2⟩
  · simp [hw, A.retract_e]
  · simp [hw, A.retract_e]

end Novikov.EndCollar
