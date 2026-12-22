module

public import Novikov.Transversality.Basic
public import Novikov.Transversality.LevelSet
public import Novikov.Transversality.Tubular
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import OAI.Analysis.Sard.CriticalValues

@[expose] public section

noncomputable section

open Set Function Topology Module Filter MeasureTheory Metric
open scoped Manifold ContDiff

namespace Novikov.Transversality

variable {m n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin m → ℝ) M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]

structure IsZeroTransverse (m : ℕ) {n : ℕ} {M : Type} [TopologicalSpace M] (g : M → Fin n → ℝ)
    (W : Set M) (ν : NormalData n (W ∩ g ⁻¹' {0})) : Prop where
  isOpen : IsOpen W
  total_subset : ν.total ⊆ W
  manifold : Nonempty (ChartedSpace (ManifoldHalfSpace (m - n)) ↥(W ∩ g ⁻¹' {0}))
  fiber : ∀ x ∈ W ∩ g ⁻¹' {0}, IsOpenEmbedding (fun z : {z : ν.total // ν.retr z = x} => g z.1.1)

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem contMDiffAt_codomain_opens {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {U : TopologicalSpace.Opens M} {f : N → U} {x : N}
    (h : ContMDiffAt I' 𝓘(ℝ, Fin m → ℝ) ∞ (fun y => (f y).1) x) :
    ContMDiffAt I' 𝓘(ℝ, Fin m → ℝ) ∞ f x := by
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1, h.2⟩

theorem exists_relative_retraction {Ω : Set M} {g : M → Fin n → ℝ} {k : ℕ} (hΩ : IsOpen Ω)
    (hg : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ g Ω)
    (S : levelSet g Ω → SliceChart (m := m) k g Ω) (hS : ∀ z, z.1 ∈ (S z).θ.source)
    {E₀ K : Set M} (hE₀ : IsOpen E₀) (hK : IsClosed K) (hKE : K ⊆ E₀) (r₀ : M → M)
    (hr₀ : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ r₀ E₀)
    (hr₀m : MapsTo r₀ E₀ (levelSet g Ω)) (hr₀e : ∀ y ∈ levelSet g Ω, y ∈ E₀ → r₀ y = y) :
    ∃ (E : Set M) (r : M → M) (G : Set M), IsOpen E ∧ levelSet g Ω ⊆ E ∧
      ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ r E ∧ MapsTo r E (levelSet g Ω) ∧
      (∀ y ∈ levelSet g Ω, r y = y) ∧ IsOpen G ∧ K ⊆ G ∧ G ⊆ E₀ ∧ EqOn r r₀ (E ∩ G) := by
  let L := levelSet g Ω
  rcases isEmpty_or_nonempty L with hLe | hLne
  · refine ⟨∅, id, E₀, isOpen_empty, fun y hy => (hLe.false ⟨y, hy⟩).elim, contMDiffOn_empty,
      mapsTo_empty _ _, fun y hy => (hLe.false ⟨y, hy⟩).elim, hE₀, hKE, Subset.rfl, by simp⟩
  let := levelCharts S hS
  have := isManifold_levelCharts S hS
  have hcl : closure L ∩ Ω ⊆ L := by
    rintro y ⟨hy, hyΩ⟩
    refine ⟨hyΩ, ?_⟩
    have hc : ContinuousAt g y := hg.continuousOn.continuousAt (hΩ.mem_nhds hyΩ)
    by_contra h
    have h₁ : ∀ᶠ z in 𝓝 y, g z ∈ ({0}ᶜ : Set (Fin n → ℝ)) :=
      hc.eventually_mem (isOpen_compl_singleton.mem_nhds h)
    obtain ⟨z, hz, hzL⟩ := mem_closure_iff_nhds.mp hy _ h₁
    exact hz hzL.2
  have hclosed : IsClosed (closure L \ Ω) := isClosed_closure.sdiff hΩ
  let M' : TopologicalSpace.Opens M := ⟨(closure L \ Ω)ᶜ, hclosed.isOpen_compl⟩
  have hLM (y : L) : (y : M) ∈ M' := fun h => h.2 y.2.1
  let ι : L → M' := fun y => ⟨y.1, hLM y⟩
  have hι : IsClosedEmbedding ι := by
    refine ⟨(IsEmbedding.subtypeVal.codRestrict _ _), ?_⟩
    have h : range ι = Subtype.val ⁻¹' closure L := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact subset_closure y.2
      · intro hz
        have hzΩ : z.1 ∈ Ω := by
          by_contra h
          exact z.2 ⟨hz, h⟩
        exact ⟨⟨z.1, hcl ⟨hz, hzΩ⟩⟩, rfl⟩
    rw [h]
    exact isClosed_closure.preimage continuous_subtype_val
  have hval : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ (Subtype.val : L → M) :=
    contMDiff_val_levelSet S hS
  have hιs : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ ι := fun y =>
    contMDiffAt_codomain_opens (hval y)
  have hιd (y : L) : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin m → ℝ) ι y) := by
    have h := mfderiv_comp y (I'' := 𝓘(ℝ, Fin m → ℝ)) (g := (Subtype.val : M' → M))
      (f := ι) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hιs.mdifferentiableAt (by simp))
    have h₁ := injective_mfderiv_val_levelSet S hS y
    have e : (Subtype.val : M' → M) ∘ ι = Subtype.val := rfl
    rw [e] at h
    rw [h] at h₁
    exact Injective.of_comp h₁
  obtain ⟨N, e, hes, hee, hed⟩ := exists_closedEmbedding (m := m) M'
  let j : L → EuclideanSpace ℝ (Fin N) := e ∘ ι
  have hj : IsClosedEmbedding j := hee.comp hι
  have hjs : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ j := hes.comp hιs
  have hjd (y : L) : Injective (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) j y) := by
    rw [mfderiv_comp y (hes.mdifferentiableAt (by simp)) (hιs.mdifferentiableAt (by simp))]
    exact (hed _).comp (hιd y)
  obtain ⟨π, hπj, hπs⟩ := exists_smooth_nearestPoint (k := k) j hj hjs hjd
  have : LocallyCompactSpace M' := ChartedSpace.locallyCompactSpace (Fin m → ℝ) M'
  have : SigmaCompactSpace M' := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : TopologicalSpace.MetrizableSpace M' := Manifold.metrizableSpace 𝓘(ℝ, Fin m → ℝ) M'
  obtain ⟨lam, h0, h1, hI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (M := M') 𝓘(ℝ, Fin m → ℝ) (n := ⊤)
    (s := Subtype.val ⁻¹' E₀ᶜ) (t := Subtype.val ⁻¹' K)
    (hE₀.isClosed_compl.preimage continuous_subtype_val) (hK.preimage continuous_subtype_val)
    (disjoint_left.mpr fun z hz hzK => hz (hKE hzK))
  obtain ⟨y₀⟩ := hLne
  classical
  let ρ₀ : M → M' := fun y => if h : y ∈ M' then ⟨y, h⟩ else ι y₀
  have hρ₀ (y : M') : ρ₀ y.1 = y := dite_eq_left y.2
  have hr₀M (y : M) (hy : y ∈ E₀) : r₀ y ∈ M' := hLM ⟨_, hr₀m hy⟩
  let w : M' → EuclideanSpace ℝ (Fin N) := fun y => lam y • e (ρ₀ (r₀ y.1)) + (1 - lam y) • e y
  have hw : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ w := by
    intro y
    by_cases hy : y.1 ∈ E₀
    · have h₁ : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
          (fun z : M' => r₀ z.1) y :=
        (hr₀.contMDiffAt (hE₀.mem_nhds hy)).comp y (contMDiff_subtype_val y)
      have h₂ : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞
          (fun z : M' => ρ₀ (r₀ z.1)) y := by
        refine contMDiffAt_codomain_opens (h₁.congr_of_eventuallyEq ?_)
        filter_upwards [(hE₀.preimage continuous_subtype_val).mem_nhds hy] with z hz
        simp only [ρ₀, dite_eq_left (hr₀M _ hz)]
      exact ((lam.contMDiff y).smul ((hes _).comp y h₂)).add
        ((contMDiffAt_const.sub (lam.contMDiff y)).smul (hes y))
    · refine (hes y).congr_of_eventuallyEq ?_
      have h : ∀ᶠ z in 𝓝 y, lam z = 0 := eventually_nhdsSet_iff_forall.mp h0 y hy
      filter_upwards [h] with z hz
      simp [w, hz]
  let O : Set (EuclideanSpace ℝ (Fin N)) :=
    interior {v | ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin k → ℝ) ∞ π v}
  let E' : Set M' := w ⁻¹' O
  have hE' : IsOpen E' := isOpen_interior.preimage hw.continuous
  let r' : M' → M := fun y => (π (w y)).1
  have hr' : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ r' E' := fun y hy => by
    have h₁ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin k → ℝ) ∞ π (w y) :=
      interior_subset (s := {v | ContMDiffAt _ _ ∞ π v}) hy
    exact (hval.contMDiffAt.comp y (h₁.comp y (hw y))).contMDiffWithinAt
  let r : M → M := fun y => r' (ρ₀ y)
  let E : Set M := Subtype.val '' E'
  have hE : IsOpen E := M'.isOpen.isOpenMap_subtype_val _ hE'
  have hwL (y : L) : w (ι y) = j y := by
    by_cases hy : y.1 ∈ E₀
    · have h : ρ₀ (r₀ y.1) = ι y := by
        rw [hr₀e y.1 y.2 hy]
        exact hρ₀ (ι y)
      change lam (ι y) • e (ρ₀ (r₀ y.1)) + (1 - lam (ι y)) • e (ι y) = e (ι y)
      rw [h, ← add_smul, add_sub_cancel, one_smul]
    · have h : lam (ι y) = 0 := (eventually_nhdsSet_iff_forall.mp h0 (ι y) hy).self_of_nhds
      simp [w, h, j]
  have hr'L (y : L) : r' (ι y) = y.1 := by
    change (π (w (ι y))).1 = y.1
    rw [hwL, hπj]
  have hLE : L ⊆ E := by
    intro y hy
    refine ⟨ι ⟨y, hy⟩, ?_, rfl⟩
    change w (ι ⟨y, hy⟩) ∈ O
    rw [hwL]
    exact mem_interior_iff_mem_nhds.mpr (hπs ⟨y, hy⟩)
  obtain ⟨G', hG', hKG', h1'⟩ := eventually_nhdsSet_iff_exists.mp h1
  have hKM (y : M) (hy : y ∈ E₀) : y ∈ M' := by
    rintro ⟨hyc, hyΩ⟩
    have : NeBot (𝓝[L] y) := mem_closure_iff_nhdsWithin_neBot.mp hyc
    have h₁ : Tendsto r₀ (𝓝[L] y) (𝓝 (r₀ y)) :=
      (hr₀.continuousOn.continuousAt (hE₀.mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : r₀ =ᶠ[𝓝[L] y] id := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hE₀.mem_nhds hy)]
        with z hzL hzE
      exact hr₀e z hzL hzE
    have h₃ : r₀ y = y :=
      tendsto_nhds_unique (h₁.congr' h₂) (tendsto_id.mono_left nhdsWithin_le_nhds)
    exact hyΩ (h₃ ▸ (hr₀m hy).1)
  have hGo : IsOpen (Subtype.val '' G' ∩ E₀) :=
    (M'.isOpen.isOpenMap_subtype_val _ hG').inter hE₀
  refine ⟨E, r, Subtype.val '' G' ∩ E₀, hE, hLE, ?_, ?_, fun y hy => ?_, hGo, fun y hy => ?_,
    inter_subset_right, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h₁ := hr'.contMDiffAt (hE'.mem_nhds hy)
    have h₂ : (r ∘ Subtype.val : M' → M) = r' := funext fun z => congrArg r' (hρ₀ z)
    have h₃ : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ (r ∘ Subtype.val : M' → M) y := by
      rw [h₂]
      exact h₁
    exact contMDiffAt_subtype_iff.mp h₃
  · rintro _ ⟨y, -, rfl⟩
    change r' (ρ₀ y.1) ∈ L
    exact (π _).2
  · change r' (ρ₀ y) = y
    have h : ρ₀ y = ι ⟨y, hy⟩ := hρ₀ (ι ⟨y, hy⟩)
    rw [h]
    exact hr'L ⟨y, hy⟩
  · exact ⟨⟨⟨y, hKM y (hKE hy)⟩,
      hKG' (show (⟨y, hKM y (hKE hy)⟩ : M') ∈ Subtype.val ⁻¹' K from hy), rfl⟩, hKE hy⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩, hyE₀⟩
    obtain rfl : z = y := Subtype.ext hzy
    have h₁ : lam z = 1 := h1' z hz
    have h₂ : w z = j ⟨r₀ z.1, hr₀m hyE₀⟩ := by
      have h₃ : ρ₀ (r₀ z.1) = ι ⟨r₀ z.1, hr₀m hyE₀⟩ := hρ₀ (ι ⟨r₀ z.1, hr₀m hyE₀⟩)
      simp [w, h₁, h₃, j]
    change r' (ρ₀ z.1) = r₀ z.1
    rw [hρ₀]
    change (π (w z)).1 = r₀ z.1
    rw [h₂, hπj]

omit [T2Space M] [SecondCountableTopology M] [ChartedSpace (Fin m → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem exists_normalData_of_local [TopologicalSpace.MetrizableSpace M] (g : M → Fin n → ℝ) {L E : Set M}
    (hE : IsOpen E) (r : M → M) (hr : ContinuousOn r E) (hrm : MapsTo r E L)
    (hre : ∀ x ∈ L, r x = x) (hLE : L ⊆ E) (hg : ∀ x ∈ L, g x = 0)
    (hloc : ∀ x ∈ L, ∃ (O : Set M) (h : MapsTo r O L), IsOpen O ∧ x ∈ O ∧ O ⊆ E ∧
      IsOpenEmbedding (fun z : O => ((⟨r z, h z.2⟩ : L), g z))) :
    ∃ ν : NormalData n L, ν.total ⊆ E ∧ ν.retr = r ∧
      ∀ x ∈ L, IsOpenEmbedding (fun z : {z : ν.total // ν.retr z = x} => g z.1.1) := by
  let := TopologicalSpace.metrizableSpaceMetric M
  choose O hm hO hxO hOE hemb using hloc
  let T : Set M := {z | z ∈ E ∧ ∃ (x : M) (hx : x ∈ L) (ρ : ℝ), dist z (r z) < ρ ∧
    ball (r z) ρ ⊆ O x hx}
  have hT : IsOpen T := by
    refine isOpen_iff_mem_nhds.mpr fun z ⟨hz, x, hx, ρ, hρ, hsub⟩ => ?_
    have hrc : ContinuousAt r z := hr.continuousAt (hE.mem_nhds hz)
    let η := (ρ - dist z (r z)) / 4
    have hη : 0 < η := by
      dsimp only [η]
      linarith
    filter_upwards [hE.mem_nhds hz, hrc (ball_mem_nhds (r z) hη), ball_mem_nhds z hη]
      with w hwE hwr hwz
    refine ⟨hwE, x, hx, ρ - η, ?_, ?_⟩
    · have h₁ : dist (r w) (r z) < η := hwr
      have h₂ : dist w z < η := hwz
      have h₃ := dist_triangle4 w z (r z) (r w)
      rw [dist_comm (r z) (r w)] at h₃
      dsimp only [η] at h₁ h₂ ⊢
      linarith
    · refine Subset.trans (ball_subset_ball' ?_) hsub
      have h₁ : dist (r w) (r z) < η := hwr
      linarith
  have hLT : L ⊆ T := by
    intro x hx
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp (hO x hx) x (hxO x hx)
    exact ⟨hLE hx, x, hx, ρ, by rwa [hre x hx, dist_self], by rwa [hre x hx]⟩
  have hTE : T ⊆ E := fun z hz => hz.1
  have hopen (x : M) (hx : x ∈ L) (W : Set M) (hW : IsOpen W) :
      ∃ (h : MapsTo r (O x hx ∩ W) L),
        IsOpenEmbedding (fun z : ↥(O x hx ∩ W) => ((⟨r z, h z.2⟩ : L), g z)) := by
    have hi : IsOpenEmbedding (inclusion (inter_subset_left : O x hx ∩ W ⊆ O x hx)) :=
      IsOpenEmbedding.inclusion _ (((hO x hx).inter hW).preimage continuous_subtype_val)
    exact ⟨(hm x hx).mono_left inter_subset_left, (hemb x hx).comp hi⟩
  let ν : NormalData n L :=
    { total := T
      isOpen_total := hT
      subset_total := hLT
      retr := r
      continuousOn_retr := hr.mono hTE
      mapsTo_retr := hrm.mono_left hTE
      retr_eq := hre
      chart := fun x hx => by
        obtain ⟨h, he⟩ := hopen x hx T hT
        exact ⟨O x hx ∩ T, g, h, (hO x hx).inter hT, ⟨hxO x hx, hLT hx⟩, inter_subset_right,
          fun y _ hyL => hg y hyL, he⟩ }
  refine ⟨ν, hTE, rfl, fun y hy => ?_⟩
  change IsOpenEmbedding (fun z : {z : T // r z = y} => g z.1.1)
  have hcont : Continuous (fun z : {z : T // r z = y} => g z.1.1) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨-, x, hx, ρ, hρ, hsub⟩ := z.1.2
    have hzO : z.1.1 ∈ O x hx := hsub hρ
    have h₁ : ContinuousOn g (O x hx) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_snd.comp (hemb x hx).continuous
    exact (h₁.continuousAt ((hO x hx).mem_nhds hzO)).comp
      (f := fun w : {w : T // r w = y} => w.1.1)
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hinj : Injective (fun z : {z : T // r z = y} => g z.1.1) := by
    intro a b hab
    obtain ⟨-, x, hx, ρ, hρ, hsub⟩ := a.1.2
    obtain ⟨-, x', hx', ρ', hρ', hsub'⟩ := b.1.2
    rw [a.2] at hρ hsub
    rw [b.2] at hρ' hsub'
    have key : ∀ (x : M) (hx : x ∈ L), a.1.1 ∈ O x hx → b.1.1 ∈ O x hx → a = b := by
      intro x hx ha hb
      have h := (hemb x hx).injective (a₁ := ⟨a.1.1, ha⟩) (a₂ := ⟨b.1.1, hb⟩)
        (Prod.ext (Subtype.ext (a.2.trans b.2.symm)) hab)
      exact Subtype.ext (Subtype.ext (congrArg (fun w : O x hx => w.1) h))
    rcases le_total ρ ρ' with h | h
    · exact key x' hx' (hsub' (lt_of_lt_of_le hρ h)) (hsub' hρ')
    · exact key x hx (hsub hρ) (hsub (lt_of_lt_of_le hρ' h))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj fun V hV => ?_
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hzV, rfl⟩
  obtain ⟨V', hV', hVe⟩ := isOpen_induced_iff.mp hV
  obtain ⟨V'', hV'', hVe'⟩ := isOpen_induced_iff.mp hV'
  have hzV'' : z.1.1 ∈ V'' := by
    have h₁ : z.1 ∈ V' := by
      rw [← hVe] at hzV
      exact hzV
    rw [← hVe'] at h₁
    exact h₁
  obtain ⟨-, x, hx, ρ, hρ, hsub⟩ := z.1.2
  have hzO : z.1.1 ∈ O x hx := hsub hρ
  obtain ⟨h, he⟩ := hopen x hx (T ∩ V'') (hT.inter hV'')
  let z' : ↥(O x hx ∩ (T ∩ V'')) := ⟨z.1.1, hzO, z.1.2, hzV''⟩
  have h₁ := he.isOpenMap.range_mem_nhds z'
  have h₂ : Continuous fun b : Fin n → ℝ => ((⟨y, hy⟩ : L), b) := by fun_prop
  have h₃ : ((⟨r z', h z'.2⟩ : L), g z') = (⟨y, hy⟩, g z.1.1) := Prod.ext (Subtype.ext z.2) rfl
  rw [h₃] at h₁
  filter_upwards [h₂.continuousAt.preimage_mem_nhds h₁] with b hb
  obtain ⟨w, hw⟩ := hb
  have hwr : r w.1 = y := congrArg (fun q : L × (Fin n → ℝ) => q.1.1) hw
  refine ⟨⟨⟨w.1, w.2.2.1⟩, hwr⟩, ?_, congrArg Prod.snd hw⟩
  rw [← hVe, mem_preimage, ← hVe']
  exact w.2.2.2

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem exists_local_product {Ω : Set M} {g : M → Fin n → ℝ} {k : ℕ}
    (S : levelSet g Ω → SliceChart (m := m) k g Ω) (hS : ∀ z, z.1 ∈ (S z).θ.source)
    {E : Set M} (hE : IsOpen E) (hLE : levelSet g Ω ⊆ E) (r : M → M)
    (hr : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ r E)
    (hrm : MapsTo r E (levelSet g Ω)) (hre : ∀ y ∈ levelSet g Ω, r y = y) :
    ∀ x ∈ levelSet g Ω, ∃ (O : Set M) (h : MapsTo r O (levelSet g Ω)), IsOpen O ∧ x ∈ O ∧ O ⊆ E ∧
      IsOpenEmbedding (fun z : O => ((⟨r z, h z.2⟩ : levelSet g Ω), g z)) := by
  intro x hx
  let z : levelSet g Ω := ⟨x, hx⟩
  let T := S z
  let c := T.levelChart z
  have hzc : z ∈ c.source := hS z
  let a := c z
  have ha : (a, (0 : Fin n → ℝ)) ∈ T.θ.target := c.map_source hzc
  have hsymm : T.θ.symm (a, 0) = x := by
    rw [← T.val_levelChart_symm z ha]
    exact congrArg Subtype.val (c.left_inv hzc)
  let ι : M → Fin k → ℝ := fun w => (T.θ w).1
  let Ω₁ : Set ((Fin k → ℝ) × (Fin n → ℝ)) :=
    T.θ.target ∩ T.θ.symm ⁻¹' (E ∩ r ⁻¹' (Subtype.val '' c.source))
  obtain ⟨Wc, hWc, hWce⟩ := isOpen_induced_iff.mp c.open_source
  have himg : E ∩ r ⁻¹' (Subtype.val '' c.source) = E ∩ r ⁻¹' Wc := by
    ext w
    constructor
    · rintro ⟨hw, v, hv, hvr⟩
      rw [← hWce] at hv
      exact ⟨hw, show r w ∈ Wc from hvr ▸ hv⟩
    · rintro ⟨hw, hwc⟩
      refine ⟨hw, ⟨r w, hrm hw⟩, ?_, rfl⟩
      rw [← hWce]
      exact hwc
  have hO₁ : IsOpen (E ∩ r ⁻¹' Wc) := hr.continuousOn.isOpen_inter_preimage hE hWc
  have hΩ₁ : IsOpen Ω₁ := by
    change IsOpen (T.θ.target ∩ T.θ.symm ⁻¹' (E ∩ r ⁻¹' (Subtype.val '' c.source)))
    rw [himg]
    exact T.θ.isOpen_inter_preimage_symm hO₁
  have haΩ : (a, (0 : Fin n → ℝ)) ∈ Ω₁ := by
    refine ⟨ha, ?_, ?_⟩
    · rw [hsymm]
      exact hLE hx
    · change r (T.θ.symm (a, 0)) ∈ Subtype.val '' c.source
      rw [hsymm, hre x hx]
      exact ⟨z, hzc, rfl⟩
  let ρ : (Fin k → ℝ) × (Fin n → ℝ) → Fin k → ℝ := fun u => (T.θ (r (T.θ.symm u))).1
  have hρs : ContDiffOn ℝ ∞ ρ Ω₁ := by
    rw [← contMDiffOn_iff_contDiffOn]
    have h₁ : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin m → ℝ) ∞
        (fun u => r (T.θ.symm u)) Ω₁ :=
      hr.comp (T.smooth_symm.mono inter_subset_left) fun u hu => hu.2.1
    have h₂ : ContMDiffOn 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
        𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) ∞ (fun u => T.θ (r (T.θ.symm u))) Ω₁ := by
      refine T.smooth.comp h₁ fun u hu => ?_
      obtain ⟨v, hv, hvr⟩ := hu.2.2
      change r (T.θ.symm u) ∈ T.θ.source
      rw [← hvr]
      exact hv
    exact (contDiff_fst (n := ∞)).contMDiff.comp_contMDiffOn h₂
  let Φ : (Fin k → ℝ) × (Fin n → ℝ) → (Fin k → ℝ) × (Fin n → ℝ) := fun u => (ρ u, u.2)
  have hΦs : ContDiffAt ℝ ∞ Φ (a, 0) :=
    (hρs.contDiffAt (hΩ₁.mem_nhds haΩ)).prodMk contDiffAt_snd
  have hρ0 : ∀ᶠ b in 𝓝 a, ρ (b, 0) = b := by
    have h₁ : ∀ᶠ b in 𝓝 a, (b, (0 : Fin n → ℝ)) ∈ T.θ.target :=
      (T.θ.open_target.preimage (continuous_id.prodMk continuous_const)).mem_nhds ha
    filter_upwards [h₁] with b hb
    have h₂ := T.symm_zero_mem hb
    change (T.θ (r (T.θ.symm (b, 0)))).1 = b
    rw [hre _ h₂, T.θ.right_inv hb]
  have hρd := (hρs.contDiffAt (hΩ₁.mem_nhds haΩ)).differentiableAt (by simp)
  let D := fderiv ℝ Φ (a, 0)
  have hD : D = (fderiv ℝ ρ (a, 0)).prod (ContinuousLinearMap.snd ℝ _ _) :=
    (hρd.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
  have hinl (b : Fin k → ℝ) : fderiv ℝ ρ (a, 0) (b, 0) = b := by
    have h₁ : HasFDerivAt (fun b' : Fin k → ℝ => ρ (b', (0 : Fin n → ℝ)))
        ((fderiv ℝ ρ (a, 0)).comp (ContinuousLinearMap.inl ℝ _ _)) a :=
      HasFDerivAt.comp a (f := fun b' : Fin k → ℝ => (b', (0 : Fin n → ℝ))) hρd.hasFDerivAt
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    have h₂ : HasFDerivAt (fun b' : Fin k → ℝ => ρ (b', (0 : Fin n → ℝ)))
        (ContinuousLinearMap.id ℝ (Fin k → ℝ)) a :=
      (hasFDerivAt_id a).congr_of_eventuallyEq hρ0
    exact DFunLike.congr_fun (h₁.unique h₂) b
  have hDinj : Injective D := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    rw [hD] at hu
    have h₁ : u.2 = 0 := congrArg Prod.snd hu
    have h₂ : fderiv ℝ ρ (a, 0) u = 0 := congrArg Prod.fst hu
    have h₃ : u = (u.1, 0) := Prod.ext rfl h₁
    rw [h₃, hinl] at h₂
    exact h₃.trans (Prod.ext h₂ rfl)
  let De : ((Fin k → ℝ) × (Fin n → ℝ)) ≃L[ℝ] ((Fin k → ℝ) × (Fin n → ℝ)) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hDe : HasFDerivAt Φ (De : ((Fin k → ℝ) × (Fin n → ℝ)) →L[ℝ] _) (a, 0) :=
    (hΦs.differentiableAt (by simp)).hasFDerivAt
  let e := hΦs.toOpenPartialHomeomorph Φ hDe (by simp)
  have he : ⇑e = Φ := hΦs.toOpenPartialHomeomorph_coe hDe (by simp)
  have hae : (a, (0 : Fin n → ℝ)) ∈ e.source := hΦs.mem_toOpenPartialHomeomorph_source hDe (by simp)
  let V : Set ((Fin k → ℝ) × (Fin n → ℝ)) :=
    (e.source ∩ Ω₁) ∩ e ⁻¹' ((fun u => (u.1, (0 : Fin n → ℝ))) ⁻¹' T.θ.target)
  have hV : IsOpen V := by
    have h₁ : ContinuousOn e (e.source ∩ Ω₁) := e.continuousOn.mono inter_subset_left
    exact h₁.isOpen_inter_preimage (e.open_source.inter hΩ₁)
      (T.θ.open_target.preimage (continuous_fst.prodMk continuous_const))
  have haV : (a, (0 : Fin n → ℝ)) ∈ V := by
    refine ⟨⟨hae, haΩ⟩, ?_⟩
    change ((e (a, 0)).1, (0 : Fin n → ℝ)) ∈ T.θ.target
    have h₁ : e (a, 0) = (a, 0) := by
      rw [he]
      exact Prod.ext hρ0.self_of_nhds rfl
    rw [h₁]
    exact ha
  let O : Set M := T.θ.source ∩ T.θ ⁻¹' V
  have hO : IsOpen O := T.θ.isOpen_inter_preimage hV
  have hxO : x ∈ O := by
    refine ⟨hS z, ?_⟩
    have h₁ : T.θ x = (a, 0) := by
      rw [← hsymm, T.θ.right_inv ha]
    rw [mem_preimage, h₁]
    exact haV
  have hfacts (w : M) (hw : w ∈ O) : w ∈ E ∧ ∃ v ∈ c.source, v.1 = r w := by
    have h₁ : T.θ.symm (T.θ w) ∈ E ∩ r ⁻¹' (Subtype.val '' c.source) := hw.2.1.2.2
    rw [T.θ.left_inv hw.1] at h₁
    exact ⟨h₁.1, h₁.2⟩
  have hOE : O ⊆ E := fun w hw => (hfacts w hw).1
  have hm : MapsTo r O (levelSet g Ω) := hrm.mono_left hOE
  refine ⟨O, hm, hO, hxO, hOE, ?_⟩
  have hrc (w : M) (hw : w ∈ O) : (⟨r w, hm hw⟩ : levelSet g Ω) ∈ c.source ∧
      c ⟨r w, hm hw⟩ = (e (T.θ w)).1 := by
    obtain ⟨-, v, hv, hvr⟩ := hfacts w hw
    have h₁ : (⟨r w, hm hw⟩ : levelSet g Ω) = v := Subtype.ext hvr.symm
    refine ⟨h₁ ▸ hv, ?_⟩
    change (T.θ (r w)).1 = (e (T.θ w)).1
    rw [he]
    change _ = (T.θ (r (T.θ.symm (T.θ w)))).1
    rw [T.θ.left_inv hw.1]
  let P : M → levelSet g Ω × (Fin n → ℝ) := fun w =>
    (c.symm (e (T.θ w)).1, (e (T.θ w)).2)
  have hP : ∀ w (hw : w ∈ O), P w = (⟨r w, hm hw⟩, g w) := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := hrc w hw
    refine Prod.ext ?_ ?_
    · change c.symm (e (T.θ w)).1 = _
      rw [← h₂, c.left_inv h₁]
    · change (e (T.θ w)).2 = g w
      rw [he]
      exact T.snd_eq w hw.1
  let e₁ : OpenPartialHomeomorph M ((Fin k → ℝ) × (Fin n → ℝ)) := T.θ.trans e
  let e₂ : OpenPartialHomeomorph ((Fin k → ℝ) × (Fin n → ℝ)) (levelSet g Ω × (Fin n → ℝ)) :=
    c.symm.prod (OpenPartialHomeomorph.refl _)
  have hsub : O ⊆ (e₁.trans e₂).source := by
    intro w hw
    have h₁ : T.θ w ∈ e.source := hw.2.1.1
    refine ⟨⟨hw.1, h₁⟩, ?_, mem_univ _⟩
    exact hw.2.2
  have hemb : IsOpenEmbedding (O.domRestrict (e₁.trans e₂)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuousOn_iff_continuous_domRestrict.mp ((e₁.trans e₂).continuousOn.mono hsub)
    · exact fun a b hab => Subtype.ext ((e₁.trans e₂).injOn (hsub a.2) (hsub b.2) hab)
    · intro W hW
      have h₁ : IsOpen (Subtype.val '' W) := hO.isOpenMap_subtype_val _ hW
      have h₂ := (e₁.trans e₂).isOpen_image_of_subset_source h₁
        ((image_subset_range _ _).trans (by rw [Subtype.range_coe]; exact hsub))
      rwa [image_image] at h₂
  refine (congrArg IsOpenEmbedding (funext fun w => ?_)).mp hemb
  exact hP w.1 w.2

def cutoffDist [MetricSpace M] (s : Set M) (x : M) : ℝ :=
  (min 1 (infEDist x s)).toReal

theorem diff_transversality (f : C(M, Fin n → ℝ)) {C D U V : Set M} (hC : IsClosed C)
    (hD : IsClosed D) (hV : IsOpen V) (hCU : C ⊆ U) (hDV : D ⊆ V) (hU : IsOpen U)
    (ν₀ : NormalData n (U ∩ f ⁻¹' {0})) (hνU : ν₀.total ⊆ U)
    (hfs : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ f ν₀.total)
    (hsurj : ∀ x ∈ U ∩ f ⁻¹' {0},
      Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) f x))
    (hrs : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) ∞ ν₀.retr ν₀.total)
    (δ : M → ℝ) (hδ : Continuous δ) (hδ0 : ∀ x, 0 < δ x) :
    ∃ (g : C(M, Fin n → ℝ)) (F : f.Homotopy g),
      (∀ t x, ‖F (t, x) - f x‖ ≤ δ x) ∧
      (∃ W : Set M, IsOpen W ∧ C ∪ Vᶜ ⊆ W ∧ ∀ t : unitInterval, ∀ x ∈ W, F (t, x) = f x) ∧
      ∃ W : Set M, C ∪ D ⊆ W ∧ ∃ ν : NormalData n (W ∩ g ⁻¹' {0}), IsZeroTransverse m g W ν ∧
        ∃ G : Set M, IsOpen G ∧ C ∩ g ⁻¹' {0} ⊆ G ∧ G ⊆ ν.total ∧ G ⊆ ν₀.total ∧
          EqOn ν.retr ν₀.retr G := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin m → ℝ) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, Fin m → ℝ) M
  let := TopologicalSpace.metrizableSpaceMetric M
  have hL₀ : U ∩ f ⁻¹' {0} ⊆ ν₀.total := ν₀.subset_total
  obtain ⟨A, hA, hCA, hAU⟩ := normal_exists_closure_subset hC hU hCU
  obtain ⟨A', hA', hCA', hA'A⟩ := normal_exists_closure_subset hC hA hCA
  obtain ⟨D', hD', hDD', hD'V⟩ := normal_exists_closure_subset hD hV hDV
  have hf0 : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage f.continuous
  let K : Set M := closure A ∩ f ⁻¹' {0}
  have hK : IsClosed K := isClosed_closure.inter hf0
  have hKν : K ⊆ ν₀.total := fun x hx => hL₀ ⟨hAU hx.1, hx.2⟩
  obtain ⟨N, hN, hKN, hNν⟩ := normal_exists_closure_subset hK ν₀.isOpen_total hKν
  obtain ⟨N₁, hN₁, hKN₁, hN₁N⟩ := normal_exists_closure_subset hK hN hKN
  have hN₁ν : N₁ ⊆ ν₀.total :=
    subset_closure.trans (hN₁N.trans (subset_closure.trans hNν))
  let Ω : Set M := D' \ closure A'
  have hΩ : IsOpen Ω := hD'.sdiff isClosed_closure
  have hd (s : Set M) : Continuous (cutoffDist s) := by
    refine ENNReal.continuousOn_toReal.comp_continuous (continuous_const.min continuous_infEDist)
      fun x => ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hd0 (s : Set M) (x : M) : 0 ≤ cutoffDist s x := ENNReal.toReal_nonneg
  have hdpos (s : Set M) (hs : IsClosed s) (x : M) (hx : x ∉ s) : 0 < cutoffDist s x := by
    refine ENNReal.toReal_pos (lt_min one_pos ?_).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    exact pos_iff_ne_zero.mpr fun h => hx (hs.closure_eq ▸ mem_closure_iff_infEDist_zero.mpr h)
  have hdz (s : Set M) (x : M) (hx : x ∈ s) : cutoffDist s x = 0 := by
    simp [cutoffDist, infEDist_zero_of_mem hx]
  let ε : M → ℝ := fun x =>
    min (min (‖f x‖ + cutoffDist (closure A \ N₁) x) (cutoffDist Ωᶜ x)) (min (δ x) (cutoffDist Ωᶜ x))
      / 2
  have hε : Continuous ε :=
    (((f.continuous.norm.add (hd _)).min (hd _)).min (hδ.min (hd _))).div_const _
  have hεpos (x : M) (hx : x ∈ Ω) : 0 < ε x := by
    refine half_pos (lt_min (lt_min ?_ (hdpos _ hΩ.isClosed_compl x (not_not.mpr hx)))
      (lt_min (hδ0 x) (hdpos _ hΩ.isClosed_compl x (not_not.mpr hx))))
    by_cases h : f x = 0
    · refine add_pos_of_nonneg_of_pos (norm_nonneg _) (hdpos _ (isClosed_closure.sdiff hN₁) x ?_)
      exact fun hx' => hx'.2 (hKN₁ ⟨hx'.1, h⟩)
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (hd0 _ _)
  have hε0 (x : M) : 0 ≤ ε x :=
    div_nonneg (le_min (le_min (add_nonneg (norm_nonneg _) (hd0 _ _)) (hd0 _ _))
      (le_min (hδ0 x).le (hd0 _ _))) zero_le_two
  have hεout (x : M) (hx : x ∉ Ω) : ε x = 0 := by
    have h : cutoffDist Ωᶜ x = 0 := hdz _ _ hx
    simp only [ε, h]
    rw [min_eq_right (add_nonneg (norm_nonneg _) (hd0 _ _)), min_eq_right (hδ0 x).le, min_self,
      zero_div]
  let Ωo : TopologicalSpace.Opens M := ⟨Ω, hΩ⟩
  have : LocallyCompactSpace Ωo := ChartedSpace.locallyCompactSpace (Fin m → ℝ) Ωo
  have : SigmaCompactSpace Ωo := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hfc : Continuous fun x : Ωo => f x.1 := f.continuous.comp continuous_subtype_val
  obtain ⟨g₁, hg₁ε, hg₁S, -⟩ := hfc.exists_contMDiff_approx_and_eqOn 𝓘(ℝ, Fin m → ℝ) ⊤
    (ε := fun x : Ωo => ε x.1) (hε.comp continuous_subtype_val) (fun x => hεpos x.1 x.2)
    (S := Subtype.val ⁻¹' closure N) (U := Subtype.val ⁻¹' ν₀.total)
    (isClosed_closure.preimage continuous_subtype_val)
    ((ν₀.isOpen_total.preimage continuous_subtype_val).mem_nhdsSet.mpr (preimage_mono hNν))
    (hfs.comp contMDiff_subtype_val.contMDiffOn fun x hx => hx)
  obtain ⟨σ, hσ, -, -⟩ := (hε.comp continuous_subtype_val (f := (Subtype.val : Ωo → M))).div_const 2
    |>.exists_contMDiff_approx_and_eqOn 𝓘(ℝ, Fin m → ℝ) ⊤
      (ε := fun x : Ωo => ε x.1 / 4) ((hε.comp continuous_subtype_val).div_const 4)
      (fun x => div_pos (hεpos x.1 x.2) four_pos) (S := ∅) (U := ∅) isClosed_empty
      (by simp) contMDiffOn_empty
  have hsupp : IsOpen (Subtype.val ⁻¹' (closure N₁)ᶜ : Set Ωo) :=
    isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨β₀, hβ₀supp, hβ₀s, hβ₀n⟩ :=
    hsupp.exists_contMDiff_support_eq 𝓘(ℝ, Fin m → ℝ) (n := ⊤)
  let β : Ωo → ℝ := fun x => β₀ x / (1 + β₀ x)
  have hβd (x : Ωo) : 0 < 1 + β₀ x := add_pos_of_pos_of_nonneg one_pos (hβ₀n x)
  have hβsupp : support β = Subtype.val ⁻¹' (closure N₁)ᶜ := by
    rw [← hβ₀supp]
    ext x
    simp [β, (hβd x).ne']
  have hβs : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ β :=
    hβ₀s.div₀ (contMDiff_const.add hβ₀s) fun x => (hβd x).ne'
  have hβ0 (x : Ωo) : 0 ≤ β x := div_nonneg (hβ₀n x) (hβd x).le
  have hβ1 (x : Ωo) : β x ≤ 1 := (div_le_one (hβd x)).mpr (le_add_of_nonneg_left zero_le_one)
  have hσpos (x : Ωo) : 0 < σ x ∧ σ x < 3 * ε x.1 / 4 := by
    have h := hσ x
    rw [Real.dist_eq, abs_lt] at h
    change -(ε x.1 / 4) < σ x - ε x.1 / 2 ∧ σ x - ε x.1 / 2 < ε x.1 / 4 at h
    have := hεpos x.1 x.2
    constructor <;> linarith [h.1, h.2]
  classical
  let b : M → ℝ := fun x => if h : x ∈ Ω then β ⟨x, h⟩ else 0
  let ρ : M → ℝ := fun x => if h : x ∈ Ω then β ⟨x, h⟩ * β ⟨x, h⟩ * σ ⟨x, h⟩ else 0
  have hbΩ (x : Ωo) : b x.1 = β x := dite_eq_left x.2
  let h₁ : M → Fin n → ℝ := fun x => if h : x ∈ Ω then g₁ ⟨x, h⟩ else f x
  have hρΩ (x : Ωo) : ρ x.1 = β x * β x * σ x := dite_eq_left x.2
  have hh₁Ω (x : Ωo) : h₁ x.1 = g₁ x := dite_eq_left x.2
  have hρout (x : M) (hx : x ∉ Ω) : ρ x = 0 := dite_eq_right hx
  have hh₁out (x : M) (hx : x ∉ Ω) : h₁ x = f x := dite_eq_right hx
  have hρ0 (x : M) : 0 ≤ ρ x := by
    by_cases hx : x ∈ Ω
    · rw [hρΩ ⟨x, hx⟩]
      exact mul_nonneg (mul_self_nonneg _) (hσpos _).1.le
    · exact (hρout x hx).ge
  have hρε (x : M) : ρ x ≤ 3 * ε x / 4 := by
    by_cases hx : x ∈ Ω
    · rw [hρΩ ⟨x, hx⟩]
      exact (mul_le_of_le_one_left (hσpos _).1.le ((mul_le_mul (hβ1 _) (hβ1 _) (hβ0 _) zero_le_one).trans (mul_one 1).le)).trans
        (hσpos _).2.le
    · rw [hρout x hx]
      exact div_nonneg (mul_nonneg zero_le_three (hε0 x)) zero_le_four
  have hh₁ε (x : M) : ‖h₁ x - f x‖ ≤ ε x := by
    by_cases hx : x ∈ Ω
    · rw [hh₁Ω ⟨x, hx⟩, ← dist_eq_norm]
      exact (hg₁ε ⟨x, hx⟩).le
    · rw [hh₁out x hx, sub_self, norm_zero]
      exact hε0 x
  have hρs (x : Ωo) : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ ρ x.1 := by
    refine contMDiffAt_subtype_iff.mp ?_
    have e : (fun y : Ωo => ρ y.1) = fun y => β y * β y * σ y := funext hρΩ
    rw [e]
    exact ((hβs.contMDiffAt).mul (hβs.contMDiffAt)).mul (σ.contMDiff x)
  have hbs (x : Ωo) : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ b x.1 := by
    refine contMDiffAt_subtype_iff.mp ?_
    have e : (fun y : Ωo => b y.1) = β := funext hbΩ
    rw [e]
    exact hβs.contMDiffAt
  have hσs (x : Ωo) : ∃ τ : M → ℝ, (∀ y : Ωo, τ y.1 = σ y) ∧
      ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ τ x.1 := by
    let τ : M → ℝ := fun y => if h : y ∈ Ω then σ ⟨y, h⟩ else 0
    have hτ (y : Ωo) : τ y.1 = σ y := dite_eq_left y.2
    refine ⟨τ, hτ, contMDiffAt_subtype_iff.mp ?_⟩
    have e : (fun y : Ωo => τ y.1) = σ := funext hτ
    rw [e]
    exact σ.contMDiff x
  have hh₁s (x : Ωo) : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ h₁ x.1 := by
    refine contMDiffAt_subtype_iff.mp ?_
    have e : (fun y : Ωo => h₁ y.1) = g₁ := funext hh₁Ω
    rw [e]
    exact g₁.contMDiff x
  have hbdry (u : M → Fin n → ℝ) (hu : ∀ x, ‖u x‖ ≤ 2 * ε x) (x : M) (hx : x ∉ Ω) :
      ContinuousAt u x := by
    have h0 : u x = 0 := norm_le_zero_iff.mp ((hu x).trans (by rw [hεout x hx, mul_zero]))
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm hu ?_
    have h := (hε.tendsto x).const_mul 2
    rwa [hεout x hx, mul_zero] at h
  have hρc : Continuous ρ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ Ω
    · exact (hρs ⟨x, hx⟩).continuousAt
    have h0 : ρ x = 0 := hρout x hx
    rw [ContinuousAt, h0]
    refine squeeze_zero hρ0 (fun y => (hρε y).trans ?_) (g := fun y => ε y) ?_
    · linarith [hε0 y]
    · have h := hε.tendsto x
      rwa [hεout x hx] at h
  have hh₁c : Continuous h₁ := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ Ω
    · exact (hh₁s ⟨x, hx⟩).continuousAt
    have h := (hbdry (fun y => h₁ y - f y) (fun y => (hh₁ε y).trans (by linarith [hε0 y])) x
      hx).add f.continuous.continuousAt
    exact h.congr (Eventually.of_forall fun y => sub_add_cancel (h₁ y) (f y))
  let P : Set M := Ω \ closure N₁
  have hP : IsOpen P := hΩ.sdiff isClosed_closure
  have hρP (x : M) (hx : x ∈ P) : 0 < ρ x := by
    rw [hρΩ ⟨x, hx.1⟩]
    have hβx : 0 < β ⟨x, hx.1⟩ := by
      refine lt_of_le_of_ne (hβ0 _) (Ne.symm ?_)
      have h : (⟨x, hx.1⟩ : Ωo) ∈ support β := by
        rw [hβsupp]
        exact hx.2
      exact h
    exact mul_pos (mul_pos hβx hβx) (hσpos _).1
  have hρN (x : M) (hx : x ∈ closure N₁) : ρ x = 0 := by
    by_cases h : x ∈ Ω
    · have hb : β ⟨x, h⟩ = 0 := by
        by_contra hc
        have h' : (⟨x, h⟩ : Ωo) ∈ support β := hc
        rw [hβsupp] at h'
        exact h' hx
      rw [hρΩ ⟨x, h⟩, hb, zero_mul, zero_mul]
    · exact hρout x h
  let q : M → Fin n → ℝ := fun x => -(ρ x)⁻¹ • h₁ x
  have hq (x : M) (hx : x ∈ P) : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ q x :=
    (((hρs ⟨x, hx.1⟩).inv₀ (hρP x hx).ne').neg).smul (hh₁s ⟨x, hx.1⟩)
  have hsard : volume (q '' {x | x ∈ P ∧
      ¬Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) q x)}) = 0 := by
    obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
      (fun x : M => chart_source_mem_nhds (Fin m → ℝ) x)
    let c (y : M) := chartAt (Fin m → ℝ) y
    let W (y : M) : Set (Fin m → ℝ) := (c y).target ∩ (c y).symm ⁻¹' P
    have hW (y : M) : IsOpen (W y) := (c y).isOpen_inter_preimage_symm hP
    have hqW (y : M) (u : Fin m → ℝ) (hu : u ∈ W y) : ContDiffAt ℝ ∞ (q ∘ (c y).symm) u := by
      have h : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (q ∘ (c y).symm) (W y) :=
        fun v hv => ((hq _ hv.2).comp v ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin m → ℝ))
          (n := ∞) (x := y)).contMDiffAt ((c y).open_target.mem_nhds hv.1))).contMDiffWithinAt
      exact (contMDiffOn_iff_contDiffOn.mp h).contDiffAt ((hW y).mem_nhds hu)
    refine measure_mono_null (t := ⋃ y ∈ s, (q ∘ (c y).symm) '' {u | u ∈ W y ∧
      ¬Surjective (fderiv ℝ (q ∘ (c y).symm) u)}) ?_ ?_
    · rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
      have hxc : x ∈ ⋃ y ∈ s, (chartAt (Fin m → ℝ) y).source := hcover ▸ mem_univ x
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hxc
      refine mem_iUnion₂.mpr ⟨y, hy, c y x, ⟨⟨(c y).map_source hxy, ?_⟩, fun hsur => hx ?_⟩, ?_⟩
      · change (c y).symm (c y x) ∈ P
        rwa [(c y).left_inv hxy]
      · have hu : c y x ∈ W y := ⟨(c y).map_source hxy, by
          change (c y).symm (c y x) ∈ P
          rwa [(c y).left_inv hxy]⟩
        have hcd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) (c y) x :=
          mdifferentiableAt_atlas (chart_mem_atlas _ _) hxy
        have hqd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) (q ∘ (c y).symm) (c y x) :=
          ((hqW y _ hu).differentiableAt (by simp)).mdifferentiableAt
        have he : q =ᶠ[𝓝 x] (q ∘ (c y).symm) ∘ c y := by
          filter_upwards [(c y).open_source.mem_nhds hxy] with w hw
          exact congrArg q ((c y).left_inv hw).symm
        have h := he.mfderiv_eq.trans (mfderiv_comp x hqd hcd)
        rw [h, mfderiv_eq_fderiv]
        have hcs : Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) (c y) x) :=
          (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Fin m → ℝ)) (chart_mem_atlas (Fin m → ℝ) y)
            ).mfderiv_surjective hxy
        exact hsur.comp hcs
      · exact congrArg q ((c y).left_inv hxy)
    · refine (measure_biUnion_null_iff hs).mpr fun y _ => ?_
      exact OAI.Analysis.Sard.measure_criticalValues volume (q ∘ (c y).symm) (W y) (hW y) (hqW y)
  obtain ⟨s, hsreg, hs1⟩ : ∃ s : Fin n → ℝ, s ∉ q '' {x | x ∈ P ∧
      ¬Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) q x)} ∧ ‖s‖ < 1 := by
    by_contra h
    push Not at h
    refine (measure_ball_pos volume (0 : Fin n → ℝ) one_pos).ne' (measure_mono_null ?_ hsard)
    intro s hs
    by_contra hc
    exact (mem_ball_zero_iff.mp hs).not_ge (h s hc)
  let g₂ : M → Fin n → ℝ := fun x => h₁ x + ρ x • s
  have hg₂c : Continuous g₂ := hh₁c.add (hρc.smul continuous_const)
  have hg₂ε (x : M) (hx : x ∈ Ω) : ‖g₂ x - f x‖ < 2 * ε x := by
    have e : g₂ x - f x = (h₁ x - f x) + ρ x • s := by
      simp only [g₂]
      abel
    have h₂ : ‖ρ x • s‖ ≤ ρ x := by
      rw [norm_smul, Real.norm_of_nonneg (hρ0 x)]
      exact mul_le_of_le_one_right (hρ0 x) hs1.le
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    linarith [hh₁ε x, hρε x, hεpos x hx]
  have hg₂out (x : M) (hx : x ∉ Ω) : g₂ x = f x := by
    simp only [g₂, hh₁out x hx, hρout x hx, zero_smul, add_zero]
  have hg₂N (x : M) (hx : x ∈ N) (hx₁ : x ∈ closure N₁) : g₂ x = f x := by
    by_cases h : x ∈ Ω
    · have h₂ : h₁ x = f x := by
        rw [hh₁Ω ⟨x, h⟩]
        exact hg₁S (show (⟨x, h⟩ : Ωo) ∈ Subtype.val ⁻¹' closure N from subset_closure hx)
      simp only [g₂, h₂, hρN x hx₁, zero_smul, add_zero]
    · exact hg₂out x h
  have hg₂N₁ (x : M) (hx : x ∈ N₁) : g₂ x = f x :=
    hg₂N x (hN₁N (subset_closure hx)) (subset_closure hx)
  have hzA (x : M) (hx : x ∈ closure A) (h0 : g₂ x = 0) : x ∈ N₁ := by
    by_contra h
    by_cases hΩx : x ∈ Ω
    · have h₂ := hg₂ε x hΩx
      rw [h0, zero_sub, norm_neg] at h₂
      have h₃ : cutoffDist (closure A \ N₁) x = 0 := hdz _ _ ⟨hx, h⟩
      have h₄ : 2 * ε x ≤ ‖f x‖ + cutoffDist (closure A \ N₁) x := by
        dsimp only [ε]
        linarith [(min_le_left (min (‖f x‖ + cutoffDist (closure A \ N₁) x) (cutoffDist Ωᶜ x))
          (min (δ x) (cutoffDist Ωᶜ x))).trans (min_le_left _ _)]
      linarith
    · exact h (hKN₁ ⟨hx, (hg₂out x hΩx).symm.trans h0⟩)
  let W : Set M := A ∪ D'
  have hW : IsOpen W := hA.union hD'
  have hCDW : C ∪ D ⊆ W := union_subset_union hCA hDD'
  let Ω' : Set M := W ∩ (N₁ ∪ Ω)
  have hΩ' : IsOpen Ω' := hW.inter (hN₁.union hΩ)
  have hg₂s : ∀ x ∈ N₁ ∪ Ω, ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ g₂ x := by
    rintro x (hx | hx)
    · refine (hfs.contMDiffAt (ν₀.isOpen_total.mem_nhds (hN₁ν hx))).congr_of_eventuallyEq ?_
      filter_upwards [hN₁.mem_nhds hx] with y hy
      exact hg₂N₁ y hy
    · exact (hh₁s ⟨x, hx⟩).add ((hρs ⟨x, hx⟩).smul contMDiffAt_const)
  have hzW (x : M) (hx : x ∈ W) (h0 : g₂ x = 0) : x ∈ N₁ ∪ Ω := by
    by_cases h : x ∈ closure A
    · exact Or.inl (hzA x h h0)
    · rcases hx with hx | hx
      · exact (h (subset_closure hx)).elim
      · exact Or.inr ⟨hx, fun h' => h (subset_closure (hA'A h'))⟩
  have hLe : levelSet g₂ Ω' = W ∩ g₂ ⁻¹' {0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hzW x hx.1 hx.2⟩, hx.2⟩⟩
  have hfzero (x : M) (hx : x ∈ ν₀.total) (h0 : f x = 0) :
      x ∈ U ∩ f ⁻¹' {0} := ⟨hνU hx, h0⟩
  have hreg (x : M) (hx : x ∈ levelSet g₂ Ω') :
      Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) g₂ x) := by
    have h0 : g₂ x = 0 := hx.2
    by_cases hxN₁ : x ∈ N₁
    · have he : g₂ =ᶠ[𝓝 x] f := by
        filter_upwards [hN₁.mem_nhds hxN₁] with y hy
        exact hg₂N₁ y hy
      rw [he.mfderiv_eq]
      exact hsurj x (hfzero x (hN₁ν hxN₁) ((hg₂N₁ x hxN₁).symm.trans h0))
    have hxΩ : x ∈ Ω := hx.1.2.resolve_left hxN₁
    by_cases hxc : x ∈ closure N₁
    · have hxN : x ∈ N := hN₁N hxc
      have hfx : f x = 0 := (hg₂N x hxN hxc).symm.trans h0
      have hxν : x ∈ ν₀.total := hNν (subset_closure hxN)
      have h₂ : h₁ =ᶠ[𝓝 x] f := by
        filter_upwards [hΩ.mem_nhds hxΩ, hN.mem_nhds hxN] with y hy hyN
        rw [hh₁Ω ⟨y, hy⟩]
        exact hg₁S (show (⟨y, hy⟩ : Ωo) ∈ Subtype.val ⁻¹' closure N from subset_closure hyN)
      have hb0 : b x = 0 := by
        rw [hbΩ ⟨x, hxΩ⟩]
        by_contra hc
        have h' : (⟨x, hxΩ⟩ : Ωo) ∈ support β := hc
        rw [hβsupp] at h'
        exact h' hxc
      obtain ⟨τ, hτ, hτs⟩ := hσs ⟨x, hxΩ⟩
      have hb := ((hbs ⟨x, hxΩ⟩).mdifferentiableAt (by simp)).hasMFDerivAt
      have ht := (hτs.mdifferentiableAt (by simp)).hasMFDerivAt
      have hρd : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ρ x 0 := by
        have h₃ := (hb.mul hb).mul ht
        have e : ((b * b) * τ : M → ℝ) =ᶠ[𝓝 x] ρ := by
          filter_upwards [hΩ.mem_nhds hxΩ] with y hy
          change b y * b y * τ y = ρ y
          rw [hbΩ ⟨y, hy⟩, hτ ⟨y, hy⟩, hρΩ ⟨y, hy⟩]
        refine (h₃.congr_of_eventuallyEq e.symm).congr_mfderiv ?_
        have key (A B : (Fin m → ℝ) →L[ℝ] ℝ) :
            (b x * b x) • A + τ x • (b x • B + b x • B) = 0 := by
          rw [hb0]
          simp
        exact key (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) τ x) (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) b x)
      have hL : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) (fun y => ρ y • s) x 0 := by
        have h₃ := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) s).hasMFDerivAt
          (x := ρ x) |>.comp x hρd
        exact h₃.congr_mfderiv (ContinuousLinearMap.comp_zero _)
      have hh : HasMFDerivAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) g₂ x
          (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) h₁ x) :=
        (((hh₁s ⟨x, hxΩ⟩).mdifferentiableAt (by simp)).hasMFDerivAt.add hL).congr_mfderiv
          (add_zero _)
      rw [hh.mfderiv, h₂.mfderiv_eq]
      exact hsurj x (hfzero x hxν hfx)
    have hxP : x ∈ P := ⟨hxΩ, hxc⟩
    have hqs : Surjective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) q x) := by
      by_contra h
      refine hsreg ⟨x, ⟨hxP, h⟩, ?_⟩
      have h₂ : h₁ x = -(ρ x • s) := eq_neg_of_add_eq_zero_left h0
      change -(ρ x)⁻¹ • h₁ x = s
      rw [h₂, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ (hρP x hxP).ne']
    let c := chartAt (Fin m → ℝ) x
    have hxs : x ∈ c.source := mem_chart_source _ x
    let u₀ := c x
    have hu₀ : u₀ ∈ c.target := c.map_source hxs
    have hsymm : c.symm u₀ = x := c.left_inv hxs
    have hcs : ContinuousAt c.symm u₀ := c.continuousAt_symm hu₀
    have hchart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : M → F)
        (hφ : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, F) ∞ φ x) :
        DifferentiableAt ℝ (φ ∘ c.symm) u₀ := by
      have h₃ : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, F) ∞ (φ ∘ c.symm) u₀ :=
        (hsymm.symm ▸ hφ : ContMDiffAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, F) ∞ φ (c.symm u₀)).comp u₀
          ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin m → ℝ)) (n := ∞) (x := x)).contMDiffAt
            (c.open_target.mem_nhds hu₀))
      exact (contMDiffAt_iff_contDiffAt.mp h₃).differentiableAt (by simp)
    have hG := hchart g₂ (hg₂s x (Or.inr hxΩ))
    have hR := hchart ρ (hρs ⟨x, hxΩ⟩)
    have hQ := hchart q (hq x hxP)
    have he : g₂ ∘ c.symm =ᶠ[𝓝 u₀] fun u => (ρ ∘ c.symm) u • (s - (q ∘ c.symm) u) := by
      have h₃ : ∀ᶠ u in 𝓝 u₀, c.symm u ∈ P :=
        hcs.eventually_mem (hsymm.symm ▸ hP.mem_nhds hxP)
      filter_upwards [h₃] with u hu
      have h₄ := (hρP _ hu).ne'
      change h₁ (c.symm u) + ρ (c.symm u) • s =
        ρ (c.symm u) • (s - -(ρ (c.symm u))⁻¹ • h₁ (c.symm u))
      rw [neg_smul, sub_neg_eq_add, smul_add, smul_inv_smul₀ h₄, add_comm]
    have hqs0 : s - (q ∘ c.symm) u₀ = 0 := by
      have h₂ : h₁ x = -(ρ x • s) := eq_neg_of_add_eq_zero_left h0
      change s - -(ρ (c.symm u₀))⁻¹ • h₁ (c.symm u₀) = 0
      rw [hsymm, h₂, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ (hρP x hxP).ne', sub_self]
    have hd : fderiv ℝ (g₂ ∘ c.symm) u₀ = -(ρ x • fderiv ℝ (q ∘ c.symm) u₀) := by
      have h₃ := hR.hasFDerivAt.smul (hQ.hasFDerivAt.const_sub s)
      rw [(h₃.congr_of_eventuallyEq he).fderiv, hqs0]
      have h₄ : (ρ ∘ c.symm) u₀ = ρ x := congrArg ρ hsymm
      rw [h₄]
      ext v i
      simp
    have hcd : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c x :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hxs
    have hm (φ : M → Fin n → ℝ) (hφ : DifferentiableAt ℝ (φ ∘ c.symm) u₀)
        (v : TangentSpace 𝓘(ℝ, Fin m → ℝ) x) :
        mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) φ x v =
          fderiv ℝ (φ ∘ c.symm) u₀ (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) c x v) := by
      have h₃ : φ =ᶠ[𝓝 x] (φ ∘ c.symm) ∘ c := by
        filter_upwards [c.open_source.mem_nhds hxs] with w hw
        exact congrArg φ (c.left_inv hw).symm
      have h₄ := mfderiv_comp x hφ.mdifferentiableAt hcd
      rw [h₃.mfderiv_eq]
      refine (DFunLike.congr_fun h₄ v).trans ?_
      rw [mfderiv_eq_fderiv]
      rfl
    intro y
    obtain ⟨v, hv⟩ := hqs (-(ρ x)⁻¹ • y)
    refine ⟨v, ?_⟩
    rw [hm g₂ hG, hd]
    rw [hm q hQ] at hv
    refine (congrArg (fun w => -(ρ x • w)) hv).trans ?_
    change -(ρ x • (-(ρ x)⁻¹ • (y : Fin n → ℝ))) = (y : Fin n → ℝ)
    rw [neg_smul, smul_neg, neg_neg, smul_inv_smul₀ (hρP x hxP).ne']
  have hg₂sm : ContMDiffOn 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ g₂ Ω' := fun x hx =>
    (hg₂s x hx.2).contMDiffWithinAt
  have hslice (z : levelSet g₂ Ω') :=
    exists_sliceChart (m := m) hΩ' hg₂sm z.2.1 (hreg z.1 z.2)
  have hslice' (z : levelSet g₂ Ω') : ∃ S : SliceChart (m := m) (m - n) g₂ Ω', z.1 ∈ S.θ.source :=
    (hslice z).2 (m - n) (Nat.sub_add_cancel (hslice z).1)
  choose S hS using hslice'
  have hC₀ : ∀ y ∈ C ∩ f ⁻¹' {0}, y ∈ N₁ ∩ A := fun y hy =>
    ⟨hKN₁ ⟨subset_closure (hCA hy.1), hy.2⟩, hCA hy.1⟩
  have hL₀' : ∀ y ∈ N₁ ∩ A, f y = 0 → y ∈ U ∩ f ⁻¹' {0} := fun y hy h =>
    ⟨hAU (subset_closure hy.2), h⟩
  let E₀ : Set M := N₁ ∩ A ∩ (ν₀.total ∩ ν₀.retr ⁻¹' (N₁ ∩ A))
  have hE₀ : IsOpen E₀ :=
    (hN₁.inter hA).inter (ν₀.continuousOn_retr.isOpen_inter_preimage ν₀.isOpen_total (hN₁.inter hA))
  have hr₀m : MapsTo ν₀.retr E₀ (levelSet g₂ Ω') := by
    intro y hy
    have hz := ν₀.mapsTo_retr hy.2.1
    have hzN : ν₀.retr y ∈ N₁ ∩ A := hy.2.2
    exact ⟨⟨Or.inl hzN.2, Or.inl hzN.1⟩, (hg₂N₁ _ hzN.1).trans hz.2⟩
  have hr₀e : ∀ y ∈ levelSet g₂ Ω', y ∈ E₀ → ν₀.retr y = y := fun y hy hyE =>
    ν₀.retr_eq y (hL₀' y hyE.1 ((hg₂N₁ y hyE.1.1).symm.trans hy.2))
  have hKE : C ∩ f ⁻¹' {0} ⊆ E₀ := by
    intro y hy
    have h := hC₀ y hy
    have hyL := hL₀' y h hy.2
    refine ⟨h, hL₀ hyL, ?_⟩
    rw [mem_preimage, ν₀.retr_eq y hyL]
    exact h
  obtain ⟨E, r, G, hE, hLE, hr, hrm, hre, hG, hKG, hGE, hrG⟩ :=
    exists_relative_retraction hΩ' hg₂sm S hS hE₀ (K := C ∩ f ⁻¹' {0}) (hC.inter hf0) hKE ν₀.retr
      (hrs.mono fun y hy => hy.2.1) hr₀m hr₀e
  have hLW : levelSet g₂ Ω' ⊆ E ∩ W := fun y hy => ⟨hLE hy, hy.1.1⟩
  have hloc := exists_local_product S hS (E := E ∩ W) (hE.inter hW) hLW r
    (hr.mono inter_subset_left) (hrm.mono_left inter_subset_left) hre
  have hman : Nonempty (ChartedSpace (ManifoldHalfSpace (m - n)) (levelSet g₂ Ω')) :=
    let := levelCharts S hS
    nonempty_halfSpaceCharts (m - n) _
  have hg₂L : ∀ y ∈ levelSet g₂ Ω', g₂ y = 0 := fun y hy => hy.2
  have hrc : ContinuousOn r (E ∩ W) := hr.continuousOn.mono inter_subset_left
  have hrm' : MapsTo r (E ∩ W) (levelSet g₂ Ω') := hrm.mono_left inter_subset_left
  rw [hLe] at hloc hman hg₂L hrm' hre hLW
  obtain ⟨ν, hνE, hνr, hνf⟩ := exists_normalData_of_local g₂ (hE.inter hW) r hrc hrm' hre hLW
    hg₂L hloc
  let g : C(M, Fin n → ℝ) := ⟨g₂, hg₂c⟩
  let F : f.Homotopy g :=
    { toFun := fun p => f p.2 + (p.1 : ℝ) • (g₂ p.2 - f p.2)
      continuous_toFun := (f.continuous.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul
          ((hg₂c.comp continuous_snd).sub (f.continuous.comp continuous_snd)))
      map_zero_left := fun x => by simp
      map_one_left := fun x => by
        change f x + (1 : ℝ) • (g₂ x - f x) = g₂ x
        rw [one_smul, add_sub_cancel] }
  have hFδ (t : unitInterval) (x : M) : ‖F (t, x) - f x‖ ≤ δ x := by
    have h₁ : ‖g₂ x - f x‖ ≤ δ x := by
      by_cases hx : x ∈ Ω
      · refine (hg₂ε x hx).le.trans ?_
        have h₂ : ε x ≤ δ x / 2 := by
          dsimp only [ε]
          linarith [(min_le_right (min (‖f x‖ + cutoffDist (closure A \ N₁) x) (cutoffDist Ωᶜ x))
            (min (δ x) (cutoffDist Ωᶜ x))).trans (min_le_left _ _)]
        linarith
      · rw [hg₂out x hx, sub_self, norm_zero]
        exact (hδ0 x).le
    change ‖f x + (t : ℝ) • (g₂ x - f x) - f x‖ ≤ δ x
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans h₁
  refine ⟨g, F, hFδ, ⟨A' ∪ (closure D')ᶜ, hA'.union isClosed_closure.isOpen_compl,
    union_subset_union hCA' (compl_subset_compl.mpr hD'V), fun t x hx => ?_⟩,
    W, hCDW, ν, ⟨hW, fun y hy => (hνE hy).2, hman, fun x hx => ?_⟩, G ∩ ν.total,
    hG.inter ν.isOpen_total, fun y hy => ?_, inter_subset_right,
    fun y hy => (hGE hy.1).2.1, fun y hy => ?_⟩
  · have hxΩ : x ∉ Ω := by
      rintro ⟨hxD, hxA⟩
      rcases hx with hx | hx
      · exact hxA (subset_closure hx)
      · exact hx (subset_closure hxD)
    change f x + (t : ℝ) • (g₂ x - f x) = f x
    rw [hg₂out x hxΩ, sub_self, smul_zero, add_zero]
  · exact hνf x hx
  · have hyΩ : y ∉ Ω := fun h => h.2 (subset_closure (hCA' hy.1))
    have hfy : f y = 0 := (hg₂out y hyΩ).symm.trans hy.2
    refine ⟨hKG ⟨hy.1, hfy⟩, ν.subset_total ⟨Or.inl (hCA hy.1), hy.2⟩⟩
  · rw [hνr]
    exact hrG ⟨(hνE hy.2).1, hy.1⟩

end Novikov.Transversality
