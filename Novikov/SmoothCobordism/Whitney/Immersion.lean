module

public import Novikov.SmoothCobordism.Whitney.Nearby
public import Novikov.SmoothCobordism.Whitney.Statements

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

variable {EV V EM M : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [T2Space V] [SecondCountableTopology V] [ChartedSpace EV V]
  [IsManifold 𝓘(ℝ, EV) ∞ V] [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]

omit [CompactSpace M] [T2Space M] in
theorem exists_isOpen_injOn {f : M → V} (hf : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ f) {x : M}
    (hx : Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x)) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ InjOn f O := by
  have : Nonempty V := ⟨f x⟩
  obtain ⟨A⟩ := nonempty_ambient EV V
  set a := chartAt EM x with ha
  have has : ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EM) ∞ a.symm (a x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, EM)) (n := ∞) (x := x)).contMDiffAt
      (a.open_target.mem_nhds (mem_chart_target EM x))
  have h1 : ContDiffAt ℝ ∞ (A.e ∘ f ∘ a.symm) (a x) :=
    contMDiffAt_iff_contDiffAt.mp ((A.contMDiff.comp hf).contMDiffAt.comp _ has)
  have hinj : Injective (fderiv ℝ (A.e ∘ f ∘ a.symm) (a x)) := by
    refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
    have e1 := fderiv_comp_chart_symm A hf x w
    rw [e1] at hw
    have h2 := A.injective_mfderiv (f x) (hw.trans (map_zero _).symm)
    have h3 := hx (h2.trans (map_zero (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) f x)).symm)
    exact mfderiv_chart_symm_injective x (h3.trans (map_zero _).symm)
  obtain ⟨u, hu, hui⟩ := exists_injOn_nhds_of_injective_fderiv
    (h1.hasStrictFDerivAt' (h1.differentiableAt (by simp)).hasFDerivAt (by simp)) hinj
  obtain ⟨u', hu'sub, hu'o, hxu⟩ := _root_.mem_nhds_iff.mp hu
  refine ⟨a.source ∩ a ⁻¹' u', a.isOpen_inter_preimage hu'o, ⟨mem_chart_source EM x, hxu⟩,
    fun p hp q hq h => ?_⟩
  refine a.injOn hp.1 hq.1 (hui (hu'sub hp.2) (hu'sub hq.2) ?_)
  change A.e (f (a.symm (a p))) = A.e (f (a.symm (a q)))
  rw [a.left_inv hp.1, a.left_inv hq.1, h]

omit [T2Space M] in
theorem finite_doublePoints (hdim : finrank ℝ EV = finrank ℝ EM + finrank ℝ EM) {f : M → V}
    (hf : IsGenericImmersion EM 𝓘(ℝ, EV) f) : (doublePoints f).Finite := by
  have hfc : Continuous f := hf.contMDiff.continuous
  have hcl : IsClosed (doublePoints f) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_)
    rintro ⟨x, y⟩ h
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨O, hO, hxO, hi⟩ := exists_isOpen_injOn hf.contMDiff (hf.injective_mfderiv x)
      refine mem_of_superset ((hO.prod hO).mem_nhds ⟨hxO, hxO⟩) fun p hp hd => ?_
      exact hd.1 (hi hp.1 hp.2 hd.2)
    · have h1 : f x ≠ f y := fun h1 => h ⟨hxy, h1⟩
      have h2 : IsOpen {p : M × M | f p.1 ≠ f p.2} :=
        isOpen_ne_fun (hfc.comp continuous_fst) (hfc.comp continuous_snd)
      exact mem_of_superset (h2.mem_nhds h1) fun p hp hd => hp hd.2
  refine hcl.isCompact.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  rintro ⟨x, y⟩ hxy
  obtain ⟨O, hO, h⟩ := exists_isOpen_inter_eq_singleton hdim hf.contMDiff hf.contMDiff hxy.2
    (hf.transverse x y hxy.1 hxy.2)
  have hm : (x, y) ∈ O ∩ {p : M × M | f p.1 = f p.2} := h.symm ▸ mem_singleton _
  refine ⟨O, hO, Subset.antisymm (fun p hp => ?_) (singleton_subset_iff.mpr ⟨hm.1, hxy⟩)⟩
  have h1 : p ∈ O ∩ {p : M × M | f p.1 = f p.2} := ⟨hp.1, hp.2.2⟩
  rwa [h] at h1

theorem exists_isGenericImmersion_homotopic (hdim : finrank ℝ EV = 2 * finrank ℝ EM)
    (hm : 0 < finrank ℝ EM) (f : C(M, V)) :
    ∃ g : C(M, V), f.Homotopic g ∧ IsGenericImmersion EM 𝓘(ℝ, EV) g := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨f, ContinuousMap.Homotopic.refl f, ?_, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    exact fun x => isEmptyElim x
  have : Nonempty V := ⟨f (Classical.arbitrary M)⟩
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact EM M
  obtain ⟨A⟩ := nonempty_ambient EV V
  obtain ⟨AM⟩ := nonempty_ambient EM M
  let _ := A.copyRetract
  let _ := AM.copyRetract
  have : CompactSpace AM.Copy :=
    isCompact_iff_compactSpace.mp (isCompact_range AM.contMDiff.continuous)
  have hofc : Continuous AM.ofCopy := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    obtain ⟨y, x, rfl⟩ := y
    have h : ContinuousAt AM.retract (AM.e x) :=
      ((AM.contMDiffAt_retract x).self_of_nhds).continuousAt
    exact ContinuousAt.comp (x := (⟨AM.e x, mem_range_self x⟩ : AM.Copy)) (f := Subtype.val) h
      continuous_subtype_val.continuousAt
  set f0 : AM.Copy → A.Copy := fun y => A.toCopy (f (AM.ofCopy y)) with hf0
  have hf0c : Continuous f0 := A.continuous_toCopy.comp (f.continuous.comp hofc)
  obtain ⟨δ, hδ, hhom⟩ := exists_homotopic_nhds A f
  have hδ3 : 0 < δ / 3 := by positivity
  have hcov : ∀ y : AM.Copy, ∃ C : Set AM.Copy, C ∈ 𝓝 y ∧ IsCompact C ∧
      MapsTo f0 C (Metric.ball (f0 y) (δ / 3)) := by
    intro y
    have h1 : f0 ⁻¹' Metric.ball (f0 y) (δ / 3) ∈ 𝓝 y :=
      hf0c.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ3)
    obtain ⟨C, hC, hCs, hCc⟩ := local_compact_nhds h1
    exact ⟨C, hC, hCc, hCs⟩
  choose C hC hCc hCm using hcov
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover C fun y _ => hC y
  have hnear : ∀ᶠ h in compactOpenNhds univ f0,
      ∀ y ∈ t, MapsTo h (C y) (Metric.ball (f0 y) (δ / 3)) :=
    (eventually_all_finset t).mpr fun y _ =>
      compactOpenNhds_open (hCc y) (subset_univ _) Metric.isOpen_ball (hCm y)
  obtain ⟨h, ⟨-, hgp⟩, hh⟩ := ((generalPosition_position (X := AM.Copy) (Y := A.Copy)
    (f := f0) (g := f0) (K := univ) (L := ∅) (A := ∅) isCompact_univ isCompact_empty
    countable_empty hf0c.continuousOn (fun _ h => h.elim) (fun _ h => h.1.elim)).and_eventually
    hnear).exists
  set g : M → V := fun x => A.ofCopy (h (AM.toCopy x)) with hg
  have hcomp : ambientMap h = (A.e ∘ g) ∘ AM.retract := by
    have : Nonempty AM.Copy := ⟨AM.toCopy (Classical.arbitrary M)⟩
    rw [ambientMap_eq_comp]
    funext w
    change (h (AM.toCopy (AM.retract w))).1 = A.e (A.ofCopy (h (AM.toCopy (AM.retract w))))
    rw [A.e_ofCopy]
  have heg : A.e ∘ g = ambientMap h ∘ AM.e := by
    rw [hcomp]
    funext x
    change A.e (g x) = A.e (g (AM.retract (AM.e x)))
    rw [AM.retract_e]
  have hsm : ∀ x, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N))
      𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (ambientMap h) (AM.e x) := by
    intro x
    have h1 : SmoothNear (ambientMap h) (AM.e x) := hgp.smoothAt (AM.toCopy x) (mem_univ _)
    exact h1.self_of_nhds.contMDiffAt
  have hegs : ∀ x, ContMDiffAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) ∞ (A.e ∘ g) x := by
    intro x
    rw [heg]
    exact (hsm x).comp x AM.contMDiff.contMDiffAt
  have hgs : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ g := by
    intro x
    have hr : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract
        ((A.e ∘ g) x) := (A.contMDiffAt_retract (g x)).self_of_nhds
    refine (hr.comp x (hegs x)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (A.retract_e (g y)).symm
  have hde : ∀ (x : M) (v : EM), (show EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g) x v) =
      (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x))
        ((show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x) v) := fun x v =>
    DFunLike.congr_fun (mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EV))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := g)
      (A.contMDiff.mdifferentiableAt (by simp)) ((hgs x).mdifferentiableAt (by simp))) v
  have hdiff : ∀ (x : M) (u : EuclideanSpace ℝ (Fin AM.N)),
      (show EuclideanSpace ℝ (Fin A.N) from differential h (AM.toCopy x) u) =
      (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
        mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x))
        ((show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x)
          ((show EuclideanSpace ℝ (Fin AM.N) →L[ℝ] EM from
            mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract (AM.e x)) u)) := by
    intro x u
    have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract
        (AM.e x) := ((AM.contMDiffAt_retract x).self_of_nhds).mdifferentiableAt (by simp)
    have hre : AM.retract (AM.e x) = x := AM.retract_e x
    have he : MDifferentiableAt 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g)
        (AM.retract (AM.e x)) := (hegs _).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N))) (I' := 𝓘(ℝ, EM))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (AM.e x) he hr
    rw [mfderiv_eq_fderiv] at h1
    change fderiv ℝ (ambientMap h) (AM.e x) u = _
    rw [hcomp]
    refine (DFunLike.congr_fun h1 u).trans ?_
    refine (congrArg (fun z : M => (show EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) (A.e ∘ g) z
      ((show EuclideanSpace ℝ (Fin AM.N) →L[ℝ] EM from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract (AM.e x)) u))) hre).trans ?_
    exact hde x _
  have hre : ∀ (x : M) (v : EM), (show EuclideanSpace ℝ (Fin AM.N) →L[ℝ] EM from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract (AM.e x))
      ((show EM →L[ℝ] EuclideanSpace ℝ (Fin AM.N) from
        mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) AM.e x) v) = v := by
    intro x v
    have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract
        (AM.e x) := ((AM.contMDiffAt_retract x).self_of_nhds).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (I := 𝓘(ℝ, EM)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)))
      (I'' := 𝓘(ℝ, EM)) x (g := AM.retract) (f := AM.e) hr
      (AM.contMDiff.mdifferentiableAt (by simp))
    have h2 : AM.retract ∘ AM.e = _root_.id := funext fun z => AM.retract_e z
    rw [h2, mfderiv_id] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have himm : ∀ x, Injective (mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x) := by
    intro x
    have hi := hgp.immersive (AM.toCopy x) (mem_univ _) (notMem_empty _)
      (by rw [AM.localDim_copy, A.localDim_copy, hdim])
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    set w : EuclideanSpace ℝ (Fin AM.N) := (show EM →L[ℝ] EuclideanSpace ℝ (Fin AM.N) from
      mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) AM.e x) v with hw
    have hwt : w ∈ tangentSpace (AM.toCopy x) := by
      rw [AM.tangentSpace_copy]
      exact ⟨v, rfl⟩
    have h0 : differential h (AM.toCopy x) w = 0 := by
      have h1 := (hdiff x w).trans (congrArg (fun z : EM =>
        (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x))
          ((show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x) z)) (hre x v))
      have h2 : (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x) v = 0 := hv
      rw [h2, map_zero] at h1
      exact h1
    have h1 := hi.injectiveDifferential w hwt h0
    have h2 := hre x v
    rw [← hw, h1] at h2
    exact (h2.symm.trans (map_zero _) : v = (0 : EM))
  have htr : ∀ x y, x ≠ y → g x = g y →
      Surjective (crossingDerivative EM EM 𝓘(ℝ, EV) g g x y) := by
    intro x y hxy hgxy c
    have heq : h (AM.toCopy x) = h (AM.toCopy y) := by
      refine Subtype.ext ?_
      rw [← A.e_ofCopy (h (AM.toCopy x)), ← A.e_ofCopy (h (AM.toCopy y))]
      exact congrArg A.e hgxy
    have hne : AM.toCopy x ≠ AM.toCopy y := fun h' => hxy (by
      have := congrArg AM.ofCopy h'
      rwa [AM.ofCopy_toCopy, AM.ofCopy_toCopy] at this)
    have ht := hgp.transversePairs (AM.toCopy x) (mem_univ _) (AM.toCopy y) (mem_univ _)
      (notMem_empty _) hne (by rw [AM.localDim_copy, AM.localDim_copy, A.localDim_copy, hdim,
        two_mul]) heq
    set de : EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) :=
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x) with hdedef
    have hct : de c ∈ tangentSpace (h (AM.toCopy x)) := by
      have h1 : h (AM.toCopy x) = A.toCopy (g x) := by
        refine Subtype.ext ?_
        exact (A.e_ofCopy _).symm
      rw [h1, A.tangentSpace_copy]
      exact ⟨c, rfl⟩
    obtain ⟨u, v, huv⟩ := ht.spansTangent _ hct
    set a : EM := (show EuclideanSpace ℝ (Fin AM.N) →L[ℝ] EM from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract (AM.e x)) u with ha
    set b : EM := (show EuclideanSpace ℝ (Fin AM.N) →L[ℝ] EM from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin AM.N)) 𝓘(ℝ, EM) AM.retract (AM.e y)) v with hb
    refine ⟨(a, -b), ?_⟩
    change (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g x) a +
      (show EM →L[ℝ] EV from mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EV) g y) (-b) = c
    rw [map_neg, ← sub_eq_add_neg]
    refine A.injective_mfderiv (g x) ?_
    have h1 := hdiff x u
    have h2 := hdiff y v
    rw [← hgxy] at h2
    change de _ = de c
    rw [map_sub]
    refine Eq.trans ?_ huv
    exact (congrArg₂ (· - ·) h1 h2).symm
  have htriple : ∀ x y z, g x = g y → g y = g z → x = y ∨ y = z ∨ x = z := by
    intro x y z h1 h2
    by_contra hc
    push Not at hc
    obtain ⟨hxy, hyz, hxz⟩ := hc
    have heq : ∀ a b, g a = g b → h (AM.toCopy a) = h (AM.toCopy b) := by
      intro a b hab
      refine Subtype.ext ?_
      rw [← A.e_ofCopy (h (AM.toCopy a)), ← A.e_ofCopy (h (AM.toCopy b))]
      exact congrArg A.e hab
    have hne : ∀ a b : M, a ≠ b → AM.toCopy a ≠ AM.toCopy b := fun a b hab h' => hab (by
      have := congrArg AM.ofCopy h'
      rwa [AM.ofCopy_toCopy, AM.ofCopy_toCopy] at this)
    have ht := hgp.transversePairs (AM.toCopy y) (mem_univ _) (AM.toCopy z) (mem_univ _)
      (notMem_empty _) (hne _ _ hyz) (by
        rw [AM.localDim_copy, AM.localDim_copy, A.localDim_copy, hdim, two_mul]) (heq _ _ h2)
    exact hgp.avoidsTriples (AM.toCopy x) (mem_univ _) (AM.toCopy y) (mem_univ _)
      (AM.toCopy z) (mem_univ _) (notMem_empty _) (hne _ _ hxy) (hne _ _ hxz) (by
        rw [AM.localDim_copy, AM.localDim_copy, AM.localDim_copy, A.localDim_copy, hdim]
        omega) ht (heq _ _ h1)
  refine ⟨⟨g, hgs.continuous⟩, hhom _ fun x => ?_,
    ⟨hgs, himm, htr, fun _ => BoundarylessManifold.isInteriorPoint, htriple⟩⟩
  have hy : AM.toCopy x ∈ ⋃ y ∈ t, C y := ht (mem_univ _)
  obtain ⟨y, hyt, hyC⟩ := mem_iUnion₂.mp hy
  have h1 := Metric.mem_ball.mp (hh y hyt hyC)
  have h2 := Metric.mem_ball.mp (hCm y hyC)
  have h3 : f0 (AM.toCopy x) = A.toCopy (f x) := by
    change A.toCopy (f (AM.ofCopy (AM.toCopy x))) = _
    rw [AM.ofCopy_toCopy]
  rw [h3] at h2
  change dist (A.e (A.ofCopy (h (AM.toCopy x)))) (A.e (f x)) < δ
  rw [A.e_ofCopy]
  change dist (h (AM.toCopy x)) (A.toCopy (f x)) < δ
  have h4 := dist_triangle_right (h (AM.toCopy x)) (A.toCopy (f x)) (f0 y)
  linarith

end Novikov.SmoothCobordism.Whitney
