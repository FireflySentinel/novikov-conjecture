module

public import OAI.DifferentialTopology.GeneralPosition
public import Novikov.SmoothCobordism.Whitney.Ambient

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open OAI.GeometricTopology.SmoothEmbedding
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Whitney

namespace Ambient

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] (A : Ambient EV V)

abbrev Copy : Type := ↥(range A.e)

def toCopy (x : V) : A.Copy := ⟨A.e x, mem_range_self x⟩

def ofCopy (y : A.Copy) : V := A.retract y.1

omit [FiniteDimensional ℝ EV] in
theorem ofCopy_toCopy (x : V) : A.ofCopy (A.toCopy x) = x := A.retract_e x

omit [FiniteDimensional ℝ EV] in
theorem e_ofCopy (y : A.Copy) : A.e (A.ofCopy y) = y.1 := by
  obtain ⟨y, x, rfl⟩ := y
  exact congrArg A.e (A.retract_e x)

omit [FiniteDimensional ℝ EV] in
theorem eventually_contDiffAt_retraction (x : V) :
    ∀ᶠ w in 𝓝 (A.e x), ContDiffAt ℝ ∞ (A.e ∘ A.retract) w :=
  (A.contMDiffAt_retract x).mono fun w hw =>
    (A.contMDiff.contMDiffAt.comp w hw).contDiffAt

@[reducible] def copyRetract : SmoothRetract A.Copy where
  Ambient := EuclideanSpace ℝ (Fin A.N)
  embed := Subtype.val
  retract := fun w => A.toCopy (A.retract w)
  retract_embed y := Subtype.ext (A.e_ofCopy y)
  isEmbedding := IsEmbedding.subtypeVal
  smoothProjection y := by
    obtain ⟨y, x, rfl⟩ := y
    exact A.eventually_contDiffAt_retraction x

omit [FiniteDimensional ℝ EV] in
theorem continuous_toCopy : Continuous A.toCopy :=
  A.contMDiff.continuous.subtype_mk _

variable [IsManifold 𝓘(ℝ, EV) ∞ V]

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem tangentSpace_copy (x : V) :
    letI := A.copyRetract
    tangentSpace (A.toCopy x) = A.tangent x := by
  let _ := A.copyRetract
  set ρ : EuclideanSpace ℝ (Fin A.N) → EuclideanSpace ℝ (Fin A.N) := A.e ∘ A.retract with hρ
  have : Nonempty A.Copy := ⟨A.toCopy x⟩
  have hd : DifferentiableAt ℝ ρ (A.e x) :=
    (A.eventually_contDiffAt_retraction x).self_of_nhds.differentiableAt (by simp)
  have ha : ambientMap (_root_.id : A.Copy → A.Copy) = ρ := by
    rw [ambientMap_eq_comp]
    rfl
  change LinearMap.range (fderiv ℝ (ambientMap (_root_.id : A.Copy → A.Copy))
    (A.e x)).toLinearMap = _
  rw [ha]
  have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) A.retract (A.e x) :=
    ((A.contMDiffAt_retract x).self_of_nhds).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (I' := 𝓘(ℝ, EV))
    (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) (A.e x) (g := A.e) (f := A.retract)
    (A.contMDiff.mdifferentiableAt (by simp)) hr
  rw [mfderiv_eq_fderiv] at h1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have h2 := DFunLike.congr_fun h1 v
    have h3 : A.e (A.retract (A.e x)) = A.e x := by rw [A.retract_e]
    have h4 : (show EuclideanSpace ℝ (Fin A.N) from fderiv ℝ ρ (A.e x) v) ∈
        A.tangent (A.retract (A.e x)) := ⟨_, h2.symm⟩
    rwa [A.retract_e] at h4
  · rintro _ ⟨v, rfl⟩
    refine ⟨(show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e x) v, ?_⟩
    have h2 := mfderiv_comp (I := 𝓘(ℝ, EV)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := ρ) (f := A.e) hd.mdifferentiableAt
      (A.contMDiff.mdifferentiableAt (by simp))
    have he : ρ ∘ A.e = A.e := funext fun z => by
      change A.e (A.retract (A.e z)) = A.e z
      rw [A.retract_e]
    rw [he] at h2
    have h3 := (DFunLike.congr_fun h2 v).symm
    rw [mfderiv_eq_fderiv] at h3
    exact h3

omit [FiniteDimensional ℝ EV] [IsManifold 𝓘(ℝ, EV) ∞ V] in
theorem localDim_copy (y : A.Copy) :
    letI := A.copyRetract
    localDim y = finrank ℝ EV := by
  let _ := A.copyRetract
  obtain ⟨y, x, rfl⟩ := y
  change finrank ℝ (tangentSpace (A.toCopy x)) = _
  rw [A.tangentSpace_copy]
  exact LinearMap.finrank_range_of_inj (A.injective_mfderiv x)

end Ambient

theorem exists_disk_embedding {EV V EM M : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV]
    [FiniteDimensional ℝ EV] [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
    (A : Ambient EV V) [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] (AM : Ambient EM M)
    {r : M → V} (hr : ContMDiff 𝓘(ℝ, EM) 𝓘(ℝ, EV) ∞ r)
    (h4 : 4 < finrank ℝ EV) (hcodim : 2 + finrank ℝ EM < finrank ℝ EV)
    {K L : Set (ℝ × ℝ)} (hK : IsCompact K) (hL : IsCompact L) {f g : ℝ × ℝ → V}
    (hf : ContinuousOn f K) {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hLU : L ⊆ U)
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ g U)
    (hgd : ∀ x ∈ L, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) g x)) (hgi : InjOn g L)
    (hfg : EqOn g f (L ∩ K)) {ι : Type*} [Finite ι] {C : ι → Set (ℝ × ℝ)} {O : ι → Set V}
    (hC : ∀ n, IsCompact (C n)) (hCK : ∀ n, C n ⊆ K) (hO : ∀ n, IsOpen (O n))
    (hfO : ∀ n, MapsTo f (C n) (O n)) :
    ∃ a : ℝ × ℝ → V, (∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ a z) ∧
      (∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) a x)) ∧ InjOn a K ∧ EqOn a g L ∧
      (∀ x ∈ K, x ∉ L → a x ∉ range r) ∧ ∀ n, MapsTo a (C n) (O n) := by
  let _ := A.copyRetract
  let _ := AM.copyRetract
  set f0 : ℝ × ℝ → A.Copy := fun x => A.toCopy (f x) with hf0
  set g0 : ℝ × ℝ → A.Copy := fun x => A.toCopy (g x) with hg0
  have hamb : ∀ b : ℝ × ℝ → A.Copy, ambientMap b = fun u => (b u).1 := by
    intro b
    rw [ambientMap_eq_comp]
    rfl
  have heg : ∀ x ∈ U, ContDiffAt ℝ ∞ (A.e ∘ g) x := fun x hx =>
    (A.contMDiff.contMDiffAt.comp x (hg.contMDiffAt (hU.mem_nhds hx))).contDiffAt
  have hg0e : EmbeddingOn g0 L := by
    refine ⟨fun x hx => ⟨?_, ?_⟩, fun x hx y hy h => ?_⟩
    · change SmoothNear (ambientMap g0) x
      rw [hamb]
      filter_upwards [hU.mem_nhds (hLU hx)] with y hy
      exact heg y hy
    · rw [InjectiveDifferential.iff_injective_of_vectorSource]
      change Injective (fderiv ℝ (ambientMap g0) x)
      rw [hamb]
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, EV))
        (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := g)
        (A.contMDiff.mdifferentiableAt (by simp))
        ((hg.contMDiffAt (hU.mem_nhds (hLU hx))).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h
      intro v w e
      have e1 : (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin A.N) from fderiv ℝ (A.e ∘ g) x) v =
          (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin A.N) from fderiv ℝ (A.e ∘ g) x) w := e
      have e2 : ∀ u : ℝ × ℝ,
          (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin A.N) from fderiv ℝ (A.e ∘ g) x) u =
          (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
            mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (g x))
            ((show ℝ × ℝ →L[ℝ] EV from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) g x) u) := fun u =>
        DFunLike.congr_fun h u
      rw [e2, e2] at e1
      exact hgd x hx (A.injective_mfderiv (g x) e1)
    · exact hgi hx hy (by
        have := congrArg A.ofCopy h
        rwa [hg0, A.ofCopy_toCopy, A.ofCopy_toCopy] at this)
  set R0 : Set A.Copy := {y | A.ofCopy y ∈ range r} with hR0
  have hR : CountablyParametrized (finrank ℝ EM) R0 := by
    set p : AM.Copy → A.Copy := fun z => A.toCopy (r (AM.ofCopy z)) with hp
    refine ⟨{⟨AM.Copy, p⟩}, countable_singleton _, fun y hy => ?_⟩
    obtain ⟨m, hm⟩ := hy
    refine ⟨_, rfl, AM.toCopy m, ?_, (AM.localDim_copy _).le, ?_⟩
    · change SmoothNear (ambientMap p) (AM.e m)
      have : Nonempty AM.Copy := ⟨AM.toCopy m⟩
      have ha : ambientMap p = A.e ∘ r ∘ AM.retract := by
        rw [ambientMap_eq_comp]
        funext w
        change A.e (r (AM.retract (AM.e (AM.retract w)))) = A.e (r (AM.retract w))
        rw [AM.retract_e]
      rw [ha]
      refine (AM.contMDiffAt_retract m).mono fun w hw => ?_
      exact (A.contMDiff.contMDiffAt.comp w (hr.contMDiffAt.comp w hw)).contDiffAt
    · change A.toCopy (r (AM.ofCopy (AM.toCopy m))) = y
      rw [AM.ofCopy_toCopy, hm]
      exact Subtype.ext (A.e_ofCopy y)
  have hdx : HasDimension (ℝ × ℝ) 2 := fun x =>
    (localDim_eq_finrank x).trans (by rw [finrank_prod, finrank_self])
  have hdy : HasDimension A.Copy (finrank ℝ EV) := A.localDim_copy
  have hpos := embeddingOn_position (X := ℝ × ℝ) (Y := A.Copy) (f := f0) (g := g0) hK hL
    ((A.continuous_toCopy.comp_continuousOn hf) : ContinuousOn f0 K) hg0e
    (fun x hx => congrArg A.toCopy (hfg hx)) hR hdx hdy (by omega) hcodim
  have hnear : ∀ n, ∀ᶠ b in compactOpenNhds K f0, MapsTo b (C n) {y | A.ofCopy y ∈ O n} := by
    intro n
    have hOo : IsOpen {y : A.Copy | A.ofCopy y ∈ O n} := by
      refine (hO n).preimage (continuous_iff_continuousAt.mpr fun y => ?_)
      obtain ⟨y, x, rfl⟩ := y
      have h : ContinuousAt A.retract (A.e x) :=
        ((A.contMDiffAt_retract x).self_of_nhds).continuousAt
      exact ContinuousAt.comp (x := (⟨A.e x, mem_range_self x⟩ : A.Copy)) (f := Subtype.val) h
        continuous_subtype_val.continuousAt
    refine compactOpenNhds_open (hC n) (hCK n) hOo fun x hx => ?_
    change A.ofCopy (A.toCopy (f x)) ∈ O n
    rw [A.ofCopy_toCopy]
    exact hfO n hx
  obtain ⟨a0, ⟨ha0e, ha0j, ha0R⟩, ha0O⟩ :=
    (hpos.and_eventually (eventually_all.mpr hnear)).exists
  set a : ℝ × ℝ → V := fun x => A.ofCopy (a0 x) with ha
  have hea : A.e ∘ a = fun x => (a0 x).1 := funext fun x => A.e_ofCopy _
  have hsm : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (A.e ∘ a) z := by
    intro x hx
    have h := (ha0e.immersionAt x hx).smoothAt
    change SmoothNear (ambientMap a0) x at h
    rw [hamb] at h
    rw [hea]
    exact h
  have hcm : ∀ z, ContDiffAt ℝ ∞ (A.e ∘ a) z →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ a z := by
    intro z hz
    have hr' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) 𝓘(ℝ, EV) ∞ A.retract
        ((A.e ∘ a) z) := (A.contMDiffAt_retract (a z)).self_of_nhds
    have h := hr'.comp z hz.contMDiffAt
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    exact (A.retract_e (a y)).symm
  refine ⟨a, fun x hx => (hsm x hx).mono hcm, fun x hx => ?_, fun x hx y hy h => ?_,
    fun x hx => ?_, fun x hx hxL h => ?_, fun x _ hx => ?_⟩
  · have h1 := (ha0e.immersionAt x hx).injectiveDifferential
    rw [InjectiveDifferential.iff_injective_of_vectorSource] at h1
    change Injective (fderiv ℝ (ambientMap a0) x) at h1
    rw [hamb, ← hea] at h1
    have hax : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EV) ∞ a x := hcm x (hsm x hx).self_of_nhds
    have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, EV))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N))) x (g := A.e) (f := a)
      (A.contMDiff.mdifferentiableAt (by simp)) (hax.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    intro v w e
    refine h1 ?_
    have e1 := DFunLike.congr_fun h2 v
    have e2 := DFunLike.congr_fun h2 w
    refine e1.trans (Eq.trans ?_ e2.symm)
    exact congrArg (show EV →L[ℝ] EuclideanSpace ℝ (Fin A.N) from
      mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EuclideanSpace ℝ (Fin A.N)) A.e (a x)) e
  · exact ha0e.injOn hx hy (Subtype.ext (by
      rw [← A.e_ofCopy (a0 x), ← A.e_ofCopy (a0 y)]
      exact congrArg A.e h))
  · change A.ofCopy (a0 x) = g x
    rw [ha0j.eqOn hx]
    exact A.ofCopy_toCopy _
  · exact ha0R x hx hxL h
  · exact ha0O x hx

end Novikov.SmoothCobordism.Whitney
