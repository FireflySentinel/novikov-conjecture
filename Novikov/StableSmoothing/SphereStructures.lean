module

public import Novikov.HomotopySphere.Finite
public import Novikov.HomotopySphere.StandardSphere
public import Novikov.HomotopySphere.ContractibleBound
public import Novikov.HomotopySphere.Disc.Isotopy
public import Novikov.HomotopySphere.UnitSum
public import Novikov.StableHomeomorphism.Cap.Diffeomorphism
public import Novikov.StableSmoothing.Smoothing
public import Novikov.WallSurgery.Tori.Tools

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace Novikov.StableSmoothing

open HomotopySphere
open SmoothCobordism (closedModel)
open WallSurgery.Tori (SmoothAt smoothAt_of_restrict_eq smoothAt_ofChartedSpace_left
  smoothAt_ofChartedSpace_right smoothAt_iff_of_mem_atlas exists_diffStructure_of_atlas)

def sphereModel (k : ℕ) : TorusCover k 0 ≃L[ℝ] (Fin k → ℝ) :=
  (LinearEquiv.prodUnique (R := ℝ) (M := Fin k → ℝ)
    (M₂ := Fin 0 → ℝ)).toContinuousLinearEquiv

def sphereEmbed (k : ℕ) : OpenPartialHomeomorph (TorusCover k 0) (RoundSphere k) :=
  (sphereModel k).toHomeomorph.toOpenPartialHomeomorph.trans (northChart k).symm

theorem sphereEmbed_source (k : ℕ) : (sphereEmbed k).source = univ :=
  eq_univ_of_forall fun _ => ⟨mem_univ _, mem_univ _⟩

theorem mem_sphereEmbed_target {k : ℕ} (x : RoundSphere k) :
    x ∈ (sphereEmbed k).target ↔ x ≠ northPoint k := by
  have e : x ∈ (sphereEmbed k).target ↔ x ∈ (northChart k).source :=
    ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have s : (northChart k).source = {northPoint k}ᶜ :=
    stereographic_source (norm_northPole (n := k))
  rw [e, s]
  rfl

theorem continuous_sphereEmbed (k : ℕ) : Continuous (sphereEmbed k) :=
  continuousOn_univ.1 (sphereEmbed_source k ▸ (sphereEmbed k).continuousOn)

theorem sphereEmbed_symm_apply (k : ℕ) (w : TorusCover k 0) :
    (sphereEmbed k).symm (sphereEmbed k w) = w :=
  (sphereEmbed k).left_inv (sphereEmbed_source k ▸ mem_univ w)

theorem isOpen_sphereCap (k : ℕ) : IsOpen (sphereEmbed k '' closedBall 0 1)ᶜ :=
  ((isCompact_closedBall 0 1).image (continuous_sphereEmbed k)).isClosed.isOpen_compl

def capChart (k : ℕ) (j : Fin k) : OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ) :=
  (southChart k j).restr (sphereEmbed k '' closedBall 0 1)ᶜ

theorem capChart_source (k : ℕ) (j : Fin k) :
    (capChart k j).source = (southChart k j).source ∩ (sphereEmbed k '' closedBall 0 1)ᶜ :=
  (southChart k j).restr_source' _ (isOpen_sphereCap k)

def sphereStructureChart (k : ℕ) (e : OpenPartialHomeomorph (TorusCover k 0) (TorusCover k 0)) :
    OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ) :=
  ((sphereEmbed k).symm.trans e).transHomeomorph (sphereModel k).toHomeomorph

def sphereAtlas (k : ℕ) (j : Fin k) (σ : TorusCoverStructure k 0) :
    Set (OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ)) :=
  insert (capChart k j) (sphereStructureChart k '' σ.atlas)

theorem contDiffAt_chart_of_restrict_eq {k : ℕ} {σ : TorusCoverStructure k 0}
    {U : Opens (TorusCover k 0)}
    (h : σ.restrict U = (standardTorusStructure k 0).restrict U)
    {e : OpenPartialHomeomorph (TorusCover k 0) (TorusCover k 0)} (he : e ∈ σ.atlas)
    {w : TorusCover k 0} (hU : w ∈ U) (hw : w ∈ e.source) :
    ContDiffAt ℝ ∞ e w ∧ ContDiffAt ℝ ∞ e.symm (e w) := by
  have h₁ : SmoothAt σ (standardTorusStructure k 0) id w :=
    smoothAt_of_restrict_eq σ _ U h hU
  have h₂ : SmoothAt (standardTorusStructure k 0) σ id w :=
    smoothAt_of_restrict_eq _ σ U h.symm hU
  have std : chartAt (TorusCover k 0) w ∈ (standardTorusStructure k 0).atlas :=
    IsManifold.chart_mem_maximalAtlas w
  have e₂ := ((smoothAt_iff_of_mem_atlas std he (mem_univ _) hw).1 h₂).2
  have s₁ := ((smoothAt_iff_of_mem_atlas he std (e.map_target (e.map_source hw))
    (mem_univ _)).1 (show SmoothAt σ (standardTorusStructure k 0) id (e.symm (e w)) from
      (e.left_inv hw).symm ▸ h₁)).2
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, contDiffWithinAt_univ, chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm] at s₁ e₂
  rw [e.right_inv (e.map_source hw)] at s₁
  exact ⟨e₂, s₁⟩

theorem exists_sphereStructure {k : ℕ} (j : Fin k) (σ : TorusCoverStructure k 0)
    (hσ : IsRelTorusStructure σ) :
    ∃ ρ : DiffStructure (closedModel k) (RoundSphere k), sphereAtlas k j σ ⊆ ρ.atlas := by
  obtain ⟨U, hU, hr⟩ := hσ.standard
  have far : ∀ w : TorusCover k 0, sphereEmbed k w ∈ (sphereEmbed k '' closedBall 0 1)ᶜ →
      w ∈ U := by
    intro w hw
    have h1 : 1 < ‖w‖ := not_le.1 fun c => hw ⟨w, mem_closedBall_zero_iff.2 c, rfl⟩
    have e : ‖w.2‖ = 0 := by rw [Subsingleton.elim w.2 0, norm_zero]
    rw [Prod.norm_def, e, max_eq_left (norm_nonneg _)] at h1
    exact hU h1.le
  have std : ∀ e ∈ ({northChart k, southChart k j} :
      Set (OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ))), ∀ e' ∈ ({northChart k,
      southChart k j} : Set (OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ))),
      ∀ z ∈ (e.symm.trans e').source, ContDiffAt ℝ ∞ (e.symm.trans e') z :=
    fun e he e' he' z hz => (transition_data j e he e' he' z hz).1
  have north : northChart k ∈ ({northChart k, southChart k j} :
      Set (OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ))) := Or.inl rfl
  have south : southChart k j ∈ ({northChart k, southChart k j} :
      Set (OpenPartialHomeomorph (RoundSphere k) (Fin k → ℝ))) := Or.inr rfl
  refine exists_diffStructure_of_atlas (I := closedModel k) (sphereAtlas k j σ) (fun x => ?_)
    fun c hc c' hc' => contMDiffOn_iff_contDiffOn.2 ?_
  · by_cases hx : x = northPoint k
    · refine ⟨capChart k j, mem_insert _ _, ?_⟩
      rw [capChart_source]
      subst hx
      refine ⟨northPoint_mem_southChart_source j, ?_⟩
      rintro ⟨w, -, hw⟩
      exact (mem_sphereEmbed_target _).1
        ((sphereEmbed k).map_source (sphereEmbed_source k ▸ mem_univ w)) hw
    · have hx' := (mem_sphereEmbed_target x).2 hx
      obtain ⟨e, he, hxe⟩ := σ.cover ((sphereEmbed k).symm x)
      exact ⟨sphereStructureChart k e, mem_insert_of_mem _ (mem_image_of_mem _ he), hx', hxe⟩
  · rcases hc with rfl | ⟨e, he, rfl⟩ <;> rcases hc' with rfl | ⟨e', he', rfl⟩
    · exact contDiffOn_id.congr fun y hy => (capChart k j).right_inv hy.1
    · intro y hy
      have hx : (southChart k j).symm y ∈ (capChart k j).source := (capChart k j).map_target hy.1
      rw [capChart_source] at hx
      have hx₁ : (southChart k j).symm y ∈ (sphereEmbed k).target := hy.2.1
      have hw : (sphereEmbed k).symm ((southChart k j).symm y) ∈ e'.source := hy.2.2
      have hwU : (sphereEmbed k).symm ((southChart k j).symm y) ∈ U := by
        refine far _ ?_
        rw [(sphereEmbed k).right_inv hx₁]
        exact hx.2
      have t := std _ south _ north y ⟨hy.1.1, hx₁.1⟩
      have a := (contDiffAt_chart_of_restrict_eq hr he' hwU hw).1
      have b : ContDiffAt ℝ ∞ (fun z => (sphereModel k).symm
          (((southChart k j).symm.trans (northChart k)) z)) y :=
        (sphereModel k).symm.contDiff.contDiffAt.comp y t
      exact ((sphereModel k).contDiff.contDiffAt.comp y (a.comp y b)).contDiffWithinAt
    · intro y hy
      have hy₁ : (sphereModel k).symm y ∈ e.target := hy.1.1
      set w := e.symm ((sphereModel k).symm y) with hw
      have hwe : w ∈ e.source := e.map_target hy₁
      have hx : sphereEmbed k w ∈ (capChart k j).source := hy.2
      rw [capChart_source] at hx
      have a := (contDiffAt_chart_of_restrict_eq hr he (far w hx.2) hwe).2
      rw [hw, e.right_inv hy₁] at a
      have t := std _ north _ south (sphereModel k w) ⟨mem_univ _, hx.1⟩
      have b : ContDiffAt ℝ ∞ (fun z => sphereModel k (e.symm ((sphereModel k).symm z))) y :=
        (sphereModel k).contDiff.contDiffAt.comp y
          (a.comp y (sphereModel k).symm.contDiff.contDiffAt)
      exact (t.comp y b).contDiffWithinAt
    · have compatible := σ.compatible e he e' he'
      have smooth : ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source := by
        simpa [contDiffPregroupoid] using compatible.1
      refine ((sphereModel k).contDiff.comp_contDiffOn (smooth.comp
        (sphereModel k).symm.contDiff.contDiffOn fun y hy => ?_)).congr fun y _ => ?_
      · refine ⟨hy.1.1, ?_⟩
        have h := hy.2.2
        change (sphereEmbed k).symm (sphereEmbed k (e.symm ((sphereModel k).symm y))) ∈
          e'.source at h
        rwa [sphereEmbed_symm_apply] at h
      · change sphereModel k (e' ((sphereEmbed k).symm
          (sphereEmbed k (e.symm ((sphereModel k).symm y))))) =
          sphereModel k (e' (e.symm ((sphereModel k).symm y)))
        rw [sphereEmbed_symm_apply]

theorem smooth_of_sphere_smooth {k : ℕ} {j : Fin k} {σ τ : TorusCoverStructure k 0}
    {ρ ρ' : DiffStructure (closedModel k) (RoundSphere k)} (hρ : sphereAtlas k j σ ⊆ ρ.atlas)
    (hρ' : sphereAtlas k j τ ⊆ ρ'.atlas) {h : RoundSphere k → RoundSphere k}
    (hs : ρ.Smooth ρ' h) {g : TorusCover k 0 → TorusCover k 0} (gc : Continuous g)
    (hg : ∀ w, sphereEmbed k (g w) = h (sphereEmbed k w)) : σ.Smooth τ g := by
  intro w
  change SmoothAt σ τ g w
  obtain ⟨e, he, hw⟩ := σ.cover w
  obtain ⟨e', he', hw'⟩ := τ.cover (g w)
  have hc : sphereStructureChart k e ∈ ρ.atlas := hρ (mem_insert_of_mem _ (mem_image_of_mem _ he))
  have hc' : sphereStructureChart k e' ∈ ρ'.atlas := hρ' (mem_insert_of_mem _ (mem_image_of_mem _ he'))
  have mem : ∀ (f : OpenPartialHomeomorph (TorusCover k 0) (TorusCover k 0))
      (v : TorusCover k 0), v ∈ f.source → sphereEmbed k v ∈ (sphereStructureChart k f).source := by
    intro f v hv
    refine ⟨(sphereEmbed k).map_source (sphereEmbed_source k ▸ mem_univ v), ?_⟩
    change (sphereEmbed k).symm (sphereEmbed k v) ∈ f.source
    rwa [sphereEmbed_symm_apply]
  have at_w : SmoothAt ρ ρ' h (sphereEmbed k w) := hs (sphereEmbed k w)
  have hy : h (sphereEmbed k w) ∈ (sphereStructureChart k e').source := by
    rw [← hg]
    exact mem e' (g w) hw'
  have key := ((smoothAt_iff_of_mem_atlas hc hc' (mem e w hw) hy).1 at_w).2
  refine (smoothAt_iff_of_mem_atlas he he' hw hw').2 ⟨gc.continuousAt, ?_⟩
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, contDiffWithinAt_univ] at key ⊢
  have base : sphereStructureChart k e (sphereEmbed k w) = sphereModel k (e w) := by
    change sphereModel k (e ((sphereEmbed k).symm (sphereEmbed k w))) = sphereModel k (e w)
    rw [sphereEmbed_symm_apply]
  rw [base] at key
  have eq : (e' ∘ g ∘ e.symm) = (sphereModel k).symm ∘
      (sphereStructureChart k e' ∘ h ∘ (sphereStructureChart k e).symm) ∘ sphereModel k := by
    funext v
    change e' (g (e.symm v)) = (sphereModel k).symm (sphereModel k (e' ((sphereEmbed k).symm
      (h (sphereEmbed k (e.symm ((sphereModel k).symm (sphereModel k v))))))))
    rw [(sphereModel k).symm_apply_apply, (sphereModel k).symm_apply_apply, ← hg,
      sphereEmbed_symm_apply]
  rw [eq]
  exact (sphereModel k).symm.contDiff.contDiffAt.comp _
    (key.comp _ (sphereModel k).contDiff.contDiffAt)

theorem map_fundamentalClass_eq_or_neg {m : ℕ} (A B : OrientedHomotopySphere.{0} (m + 2))
    (g : A.space ≃ₜ B.space) :
    integralHomologyMap (TopCat.ofHom ⟨g, g.continuous⟩ : A.space ⟶ B.space) (m + 2)
        A.fundamentalClass = B.fundamentalClass ∨
      integralHomologyMap (TopCat.ofHom ⟨g, g.continuous⟩ : A.space ⟶ B.space) (m + 2)
        A.fundamentalClass = -B.fundamentalClass := by
  obtain ⟨i⟩ : Nonempty (integralHomology B.space (m + 2) ≃ₗ[ℤ] ℤ) := by
    obtain ⟨eS⟩ := B.homotopyEquivSphere
    have eS' : ContinuousMap.HomotopyEquiv B.space (SmoothCobordism.HandleSphere (m + 3)) := eS
    obtain ⟨s⟩ := (OddSurgery.exists_homology_sphere_equiv m).1
    exact ⟨(OddSurgery.homologyEquiv B.space (m + 2)).trans
      ((LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv eS' (m + 2))).trans s)⟩
  set F : A.space ⟶ B.space := TopCat.ofHom ⟨g, g.continuous⟩ with hF
  set G : B.space ⟶ A.space := TopCat.ofHom ⟨g.symm, g.symm.continuous⟩ with hG
  have cancel : ∀ {X Y : TopCat.{0}} (a : X ⟶ Y) (b : Y ⟶ X), a ≫ b = 𝟙 X →
      ∀ z, integralHomologyMap b (m + 2) (integralHomologyMap a (m + 2) z) = z := by
    intro X Y a b hab z
    rw [← integralHomologyMap_comp_apply, hab]
    unfold integralHomologyMap
    rw [CategoryTheory.Functor.map_id]
    rfl
  have FG : F ≫ G = 𝟙 A.space :=
    TopCat.hom_ext (ContinuousMap.ext fun x => g.symm_apply_apply x)
  have GF : G ≫ F = 𝟙 B.space :=
    TopCat.hom_ext (ContinuousMap.ext fun x => g.apply_symm_apply x)
  let E : integralHomology A.space (m + 2) ≃ₗ[ℤ] integralHomology B.space (m + 2) :=
    LinearEquiv.ofLinearMap (integralHomologyMap F (m + 2)) (integralHomologyMap G (m + 2))
      (LinearMap.ext (cancel G F GF)) (LinearMap.ext (cancel F G FG))
  have u := isUnit_fundamentalClass A (E.trans i)
  have v := isUnit_fundamentalClass B i
  change IsUnit (i (integralHomologyMap F (m + 2) A.fundamentalClass)) at u
  rcases Int.isUnit_iff.1 u with h | h <;> rcases Int.isUnit_iff.1 v with h' | h'
  · exact Or.inl (i.injective (h.trans h'.symm))
  · exact Or.inr (i.injective (by rw [map_neg, h, h', neg_neg]))
  · exact Or.inr (i.injective (by rw [map_neg, h, h']))
  · exact Or.inl (i.injective (h.trans h'.symm))

theorem exists_roundSphere_data {n : ℕ} (j : Fin n) :
    ∃ (std : DiffStructure (closedModel n) (RoundSphere n))
      (z : integralHomology (TopCat.of (RoundSphere n)) n), capChart n j ∈ std.atlas ∧
      ∀ x : TopCat.of (RoundSphere n),
        ∃ e : localIntegralHomology (TopCat.of (RoundSphere n)) x n ≃ₗ[ℤ] ℤ,
          e (localIntegralHomologyMap (TopCat.of (RoundSphere n)) x n z) = 1 := by
  let := orientedSphereCharts n j
  have := isManifold_orientedSphereCharts j
  have hpos : PositivelyOriented n (RoundSphere n) := fun e he e' he' z hz =>
    (transition_data j e he e' he' z hz).2
  obtain ⟨z, hz⟩ := exists_orientedIntegralFundamentalClass n (TopCat.of (RoundSphere n)) hpos
  exact ⟨DiffStructure.ofChartedSpace _ _, z,
    restr_mem_maximalAtlas (contDiffGroupoid ∞ (closedModel n))
      (IsManifold.subset_maximalAtlas (Or.inr rfl)) (isOpen_sphereCap n), hz⟩

def sphereWithStructure {n : ℕ} (κ : DiffStructure (closedModel n) (RoundSphere n))
    (z : integralHomology (TopCat.of (RoundSphere n)) n)
    (hz : ∀ x : TopCat.of (RoundSphere n),
      ∃ e : localIntegralHomology (TopCat.of (RoundSphere n)) x n ≃ₗ[ℤ] ℤ,
        e (localIntegralHomologyMap (TopCat.of (RoundSphere n)) x n z) = 1) :
    OrientedHomotopySphere.{0} n :=
  { space := TopCat.of (RoundSphere n)
    hausdorff := inferInstanceAs (T2Space (RoundSphere n))
    compact := inferInstanceAs (CompactSpace (RoundSphere n))
    secondCountable := inferInstanceAs (SecondCountableTopology (RoundSphere n))
    charts := κ.chartedSpace
    fundamentalClass := z
    localOrientation := hz
    smooth := κ.isManifold
    homotopyEquivSphere := ⟨ContinuousMap.HomotopyEquiv.refl (RoundSphere n)⟩ }

theorem exists_finite_sphere_invariant {k : ℕ} (hk : 5 ≤ k) :
    ∃ (ι : Type 1) (_ : Finite ι)
      (f : {σ : TorusCoverStructure k 0 // IsRelTorusStructure σ} → ι), ∀ σ τ, f σ = f τ →
        ∃ (R : ℝ) (ψ : TorusCover k 0 ≃ₜ TorusCover k 0),
          (∀ z : TorusCover k 0, R ≤ ‖z.1‖ → ψ z = z) ∧
            τ.1.comap ψ ψ.isOpenEmbedding = σ.1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨j⟩ : Nonempty (Fin (m + 2)) := ⟨0⟩
  obtain ⟨std, z, hstd, hz⟩ := exists_roundSphere_data j
  choose ρ hρ using fun σ : {σ : TorusCoverStructure (m + 2) 0 // IsRelTorusStructure σ} =>
    exists_sphereStructure j σ.1 σ.2
  have pcap : northPoint (m + 2) ∈ (capChart (m + 2) j).source := by
    rw [capChart_source]
    refine ⟨northPoint_mem_southChart_source j, ?_⟩
    rintro ⟨w, -, hw⟩
    exact (mem_sphereEmbed_target _).1
      ((sphereEmbed (m + 2)).map_source (sphereEmbed_source (m + 2) ▸ mem_univ w)) hw
  obtain ⟨φ, hφ, pφ, sφ, φpos⟩ := exists_positiveChart (sphereWithStructure std z hz) (northPoint (m + 2))
    (capChart (m + 2) j).open_source pcap
  change OpenPartialHomeomorph (RoundSphere (m + 2)) (Fin (m + 2) → ℝ) at φ
  set a : Fin (m + 2) → ℝ := φ (northPoint (m + 2)) with ha
  set χ := φ.transHomeomorph (Homeomorph.addRight (-a)) with hχ
  have χpos : IsPositiveChart (sphereWithStructure std z hz) χ := by
    refine isPositiveChart_of_det_pos (M := sphereWithStructure std z hz) χ fun x (hx : x ∈ φ.source) => ⟨φ, φpos, hx, ?_⟩
    have e : (φ.symm.trans χ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ)) =ᶠ[𝓝 (φ x)]
        fun v => v + -a := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with v hv
      change φ (φ.symm v) + -a = v + -a
      rw [φ.right_inv hv]
    change 0 < (fderiv ℝ (φ.symm.trans χ) (φ x)).det
    rw [e.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    change 0 < LinearMap.det LinearMap.id
    rw [LinearMap.det_id]
    exact one_pos
  have down : ContDiffOn ℝ ∞ ((capChart (m + 2) j).symm.trans φ)
      ((capChart (m + 2) j).symm.trans φ).source := by
    let := std.chartedSpace
    have := std.isManifold
    have cmax : capChart (m + 2) j ∈
        IsManifold.maximalAtlas (closedModel (m + 2)) ∞ (RoundSphere (m + 2)) :=
      IsManifold.subset_maximalAtlas hstd
    exact (IsManifold.compatible_of_mem_maximalAtlas cmax hφ).1.mono fun v hv => ⟨hv, v, rfl⟩
  have up : ContDiffOn ℝ ∞ (φ.symm.trans (capChart (m + 2) j))
      (φ.symm.trans (capChart (m + 2) j)).source := by
    let := std.chartedSpace
    have := std.isManifold
    have cmax : capChart (m + 2) j ∈
        IsManifold.maximalAtlas (closedModel (m + 2)) ∞ (RoundSphere (m + 2)) :=
      IsManifold.subset_maximalAtlas hstd
    exact (IsManifold.compatible_of_mem_maximalAtlas hφ cmax).1.mono fun v hv => ⟨hv, v, rfl⟩
  have smooth : ∀ κ : DiffStructure (closedModel (m + 2)) (RoundSphere (m + 2)),
      capChart (m + 2) j ∈ κ.atlas →
      ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
          (fun x : (sphereWithStructure κ z hz).space => χ x) χ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin (m + 2) → ℝ) (closedModel (m + 2))
          (M' := (sphereWithStructure κ z hz).space) ∞ χ.symm χ.target := by
    intro κ hκ
    let := κ.chartedSpace
    have := κ.isManifold
    have cκ : capChart (m + 2) j ∈
        IsManifold.maximalAtlas (closedModel (m + 2)) ∞ (RoundSphere (m + 2)) :=
      IsManifold.subset_maximalAtlas hκ
    have h₁ : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞ φ φ.source := by
      have inner := (contMDiffOn_of_mem_maximalAtlas cκ).mono sφ
      refine (down.contMDiffOn.comp inner fun x hx => ?_).congr fun x hx => ?_
      · refine ⟨(capChart (m + 2) j).map_source (sφ hx), ?_⟩
        change (capChart (m + 2) j).symm (capChart (m + 2) j x) ∈ φ.source
        rwa [(capChart (m + 2) j).left_inv (sφ hx)]
      · change φ x = φ ((capChart (m + 2) j).symm (capChart (m + 2) j x))
        rw [(capChart (m + 2) j).left_inv (sφ hx)]
    have h₂ : ContMDiffOn 𝓘(ℝ, Fin (m + 2) → ℝ) (closedModel (m + 2)) ∞ φ.symm φ.target := by
      have mid : ContMDiffOn 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
          (φ.symm.trans (capChart (m + 2) j)) φ.target :=
        up.contMDiffOn.mono fun v hv => ⟨hv, sφ (φ.map_target hv)⟩
      refine ((contMDiffOn_symm_of_mem_maximalAtlas cκ).comp mid fun v hv => ?_).congr
        fun v hv => ?_
      · exact (capChart (m + 2) j).map_source (sφ (φ.map_target hv))
      · exact ((capChart (m + 2) j).left_inv (sφ (φ.map_target hv))).symm
    constructor
    · exact (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn h₁
    · have shift : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
          fun v : Fin (m + 2) → ℝ => v - -a := (contDiff_id.sub contDiff_const).contMDiff
      exact h₂.comp shift.contMDiffOn fun v hv => hv
  have zero : χ (northPoint (m + 2)) = 0 := add_neg_cancel a
  have zt : (0 : Fin (m + 2) → ℝ) ∈ χ.target := zero ▸ χ.map_source pφ
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 χ.open_target 0 zt
  set K := closedBall (0 : Fin (m + 2) → ℝ) (r / 2) with hK
  have Kt : K ⊆ χ.target := (closedBall_subset_ball (half_lt_self r0)).trans hr
  set V := χ.symm '' ball (0 : Fin (m + 2) → ℝ) (r / 2) with hV
  have Vo : IsOpen V := χ.symm.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans Kt)
  have pV : northPoint (m + 2) ∈ V := by
    refine ⟨0, mem_ball_self (half_pos r0), ?_⟩
    rw [← zero]
    exact χ.left_inv pφ
  have Vt : Vᶜ ⊆ (sphereEmbed (m + 2)).target := fun x hx =>
    (mem_sphereEmbed_target x).2 fun e => hx (e ▸ pV)
  obtain ⟨R, hR⟩ := (Vo.isClosed_compl.isCompact.image_of_continuousOn
    ((sphereEmbed (m + 2)).continuousOn_symm.mono Vt)).isBounded.subset_ball 0
  refine ⟨Theta.{0} (m + 2) × Bool, ?_, fun σ => (Theta.mk (sphereWithStructure (ρ σ) z hz),
    decide (Nonempty (OrientedDiffeomorph (Theta.mk (sphereWithStructure (ρ σ) z hz)).out (sphereWithStructure (ρ σ) z hz)))),
    fun σ τ hf => ?_⟩
  · have := finite_theta.{0} (n := m + 2) hk
    infer_instance
  have hθ : Theta.mk (sphereWithStructure (ρ σ) z hz) = Theta.mk (sphereWithStructure (ρ τ) z hz) := congrArg Prod.fst hf
  have hP := decide_eq_decide.1 (congrArg Prod.snd hf)
  rw [← hθ] at hP
  obtain ⟨Φ⟩ : Nonempty (OrientedDiffeomorph (sphereWithStructure (ρ σ) z hz) (sphereWithStructure (ρ τ) z hz)) := by
    set q := (Theta.mk (sphereWithStructure (ρ σ) z hz)).out with hq
    have hσ : HCobordant q (sphereWithStructure (ρ σ) z hz) := Quotient.mk_out (s := hCobordismSetoid (m + 2)) (sphereWithStructure (ρ σ) z hz)
    have hτ : HCobordant q (sphereWithStructure (ρ τ) z hz) :=
      (hCobordant_equivalence (m + 2)).trans hσ (Quotient.exact hθ)
    by_cases P : Nonempty (OrientedDiffeomorph q (sphereWithStructure (ρ σ) z hz))
    · obtain ⟨α⟩ := P
      obtain ⟨β⟩ := hP.1 ⟨α⟩
      exact ⟨α.symm.trans β⟩
    · obtain ⟨g⟩ := Cap.nonempty_diffeomorph_of_hCobordant hk q (sphereWithStructure (ρ σ) z hz) hσ
      obtain ⟨g'⟩ := Cap.nonempty_diffeomorph_of_hCobordant hk q (sphereWithStructure (ρ τ) z hz) hτ
      have rev : ∀ (N : OrientedHomotopySphere.{0} (m + 2))
          (d : q.space ≃ₘ⟮closedModel (m + 2), closedModel (m + 2)⟯ N.space),
          ¬Nonempty (OrientedDiffeomorph q N) →
          integralHomologyMap (TopCat.ofHom ⟨d, d.continuous⟩ : q.space ⟶ N.space) (m + 2)
            q.fundamentalClass = -N.fundamentalClass := fun N d no =>
        (map_fundamentalClass_eq_or_neg q N d.toHomeomorph).resolve_left fun h =>
          no ⟨⟨d, h⟩⟩
      have r₁ := rev _ g P
      have r₂ := rev _ g' fun h => P (hP.2 h)
      refine ⟨⟨g.symm.trans g', ?_⟩⟩
      have back : integralHomologyMap (TopCat.ofHom ⟨g.symm, g.symm.continuous⟩ :
          (sphereWithStructure (ρ σ) z hz).space ⟶ q.space) (m + 2) (sphereWithStructure (ρ σ) z hz).fundamentalClass =
          -q.fundamentalClass := by
        have id : (TopCat.ofHom ⟨g, g.continuous⟩ : q.space ⟶ (sphereWithStructure (ρ σ) z hz).space) ≫
            TopCat.ofHom ⟨g.symm, g.symm.continuous⟩ = 𝟙 q.space :=
          TopCat.hom_ext (ContinuousMap.ext fun x => g.symm_apply_apply x)
        have e := integralHomologyMap_comp_apply
          (TopCat.ofHom ⟨g, g.continuous⟩ : q.space ⟶ (sphereWithStructure (ρ σ) z hz).space)
          (TopCat.ofHom ⟨g.symm, g.symm.continuous⟩) (m + 2) q.fundamentalClass
        have one : integralHomologyMap (𝟙 q.space) (m + 2)
            q.fundamentalClass = q.fundamentalClass := by
          unfold integralHomologyMap
          rw [CategoryTheory.Functor.map_id]
          rfl
        rw [id, one] at e
        have h := (congrArg (integralHomologyMap (TopCat.ofHom ⟨g.symm, g.symm.continuous⟩ :
          (sphereWithStructure (ρ σ) z hz).space ⟶ q.space) (m + 2)) r₁).symm.trans e.symm
        exact neg_eq_iff_eq_neg.1 ((LinearMap.map_neg _ _).symm.trans h)
      refine (integralHomologyMap_comp_apply
        (TopCat.ofHom ⟨g.symm, g.symm.continuous⟩ : (sphereWithStructure (ρ σ) z hz).space ⟶ q.space)
        (TopCat.ofHom ⟨g', g'.continuous⟩) (m + 2) _).trans ?_
      rw [back, LinearMap.map_neg, r₂, neg_neg]
  have hcσ : capChart (m + 2) j ∈ (ρ σ).atlas := hρ σ (mem_insert _ _)
  have hcτ : capChart (m + 2) j ∈ (ρ τ).atlas := hρ τ (mem_insert _ _)
  obtain ⟨d, hd⟩ : ∃ d : OpenPartialHomeomorph (Fin (m + 2) → ℝ) (sphereWithStructure (ρ τ) z hz).space,
      d = χ.symm.trans Φ.toDiffeomorph.toHomeomorph.toOpenPartialHomeomorph := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ d' : OpenPartialHomeomorph (Fin (m + 2) → ℝ) (sphereWithStructure (ρ τ) z hz).space,
      d' = χ.symm := ⟨_, rfl⟩
  have ds : d.source = χ.target := by
    rw [hd]
    exact inter_univ _
  have dt : ∀ y, y ∈ d.target → Φ.toDiffeomorph.symm y ∈ χ.source := fun y hy => by
    rw [hd] at hy
    exact hy.2
  have c₁ : ContMDiffOn 𝓘(ℝ, Fin (m + 2) → ℝ) (closedModel (m + 2)) ∞ d d.source := by
    rw [ds, hd]
    exact Φ.toDiffeomorph.contMDiff.comp_contMDiffOn (smooth _ hcσ).2
  have c₂ : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞ d.symm d.target := by
    have h := (smooth _ hcσ).1.comp Φ.toDiffeomorph.symm.contMDiff.contMDiffOn dt
    rw [hd] at h ⊢
    exact h
  have p₁ : IsPositiveChart (sphereWithStructure (ρ τ) z hz) d.symm := by
    rw [hd]
    exact isPositiveChart_of_orientedDiffeomorph Φ χ χpos
  have p₂ : IsPositiveChart (sphereWithStructure (ρ τ) z hz) d'.symm := by
    rw [hd']
    exact χpos
  have c₃ : ContMDiffOn 𝓘(ℝ, Fin (m + 2) → ℝ) (closedModel (m + 2)) ∞ d' d'.source := by
    rw [hd']
    exact (smooth _ hcτ).2
  have c₄ : ContMDiffOn (closedModel (m + 2)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞ d'.symm d'.target := by
    rw [hd']
    exact (smooth _ hcτ).1
  have Kd : K ⊆ d.source := ds.symm ▸ Kt
  have Kd' : K ⊆ d'.source := by
    rw [hd']
    exact Kt
  obtain ⟨Ξ, hΞ, -⟩ := exists_orientedDiffeomorph_eqOn (by omega) (sphereWithStructure (ρ τ) z hz) d d' c₁ c₂
    c₃ c₄ p₁ p₂ K (isCompact_closedBall _ _)
    ((convex_closedBall _ _).starConvex (mem_closedBall_self (half_pos r0).le))
    (mem_closedBall_self (half_pos r0).le) Kd Kd'
  set Ψ := Φ.toDiffeomorph.trans Ξ.toDiffeomorph with hΨ
  set h : RoundSphere (m + 2) ≃ₜ RoundSphere (m + 2) := Ψ.toHomeomorph with hh
  have fixed : ∀ x ∈ V, h x = x := by
    rintro _ ⟨v, hv, rfl⟩
    have h := hΞ v (ball_subset_closedBall hv)
    rw [hd, hd'] at h
    exact h
  have hp : h (northPoint (m + 2)) = northPoint (m + 2) := fixed _ pV
  have into : ∀ (g : RoundSphere (m + 2) ≃ₜ RoundSphere (m + 2)),
      g (northPoint (m + 2)) = northPoint (m + 2) → ∀ w,
      g (sphereEmbed (m + 2) w) ∈ (sphereEmbed (m + 2)).target := by
    intro g hg w
    refine (mem_sphereEmbed_target _).2 fun e => ?_
    exact (mem_sphereEmbed_target _).1
      ((sphereEmbed (m + 2)).map_source (sphereEmbed_source (m + 2) ▸ mem_univ w))
      (g.injective (e.trans hg.symm))
  have hp' : h.symm (northPoint (m + 2)) = northPoint (m + 2) :=
    (congrArg h.symm hp).symm.trans (h.symm_apply_apply _)
  have cont : ∀ (g : RoundSphere (m + 2) ≃ₜ RoundSphere (m + 2)),
      g (northPoint (m + 2)) = northPoint (m + 2) →
      Continuous fun w => (sphereEmbed (m + 2)).symm (g (sphereEmbed (m + 2) w)) :=
    fun g hg => (sphereEmbed (m + 2)).continuousOn_symm.comp_continuous
      (g.continuous.comp (continuous_sphereEmbed (m + 2))) (into g hg)
  have inv : ∀ (g : RoundSphere (m + 2) ≃ₜ RoundSphere (m + 2)),
      g (northPoint (m + 2)) = northPoint (m + 2) → ∀ w,
      (sphereEmbed (m + 2)).symm (g.symm (sphereEmbed (m + 2)
        ((sphereEmbed (m + 2)).symm (g (sphereEmbed (m + 2) w))))) = w := by
    intro g hg w
    rw [(sphereEmbed (m + 2)).right_inv (into g hg w), g.symm_apply_apply,
      sphereEmbed_symm_apply]
  let ψ : TorusCover (m + 2) 0 ≃ₜ TorusCover (m + 2) 0 :=
    { toFun := fun w => (sphereEmbed (m + 2)).symm (h (sphereEmbed (m + 2) w))
      invFun := fun w => (sphereEmbed (m + 2)).symm (h.symm (sphereEmbed (m + 2) w))
      left_inv := inv h hp
      right_inv := inv h.symm hp'
      continuous_toFun := cont h hp
      continuous_invFun := cont h.symm hp' }
  refine ⟨R, ψ, fun w hw => ?_, ?_⟩
  · have mV : sphereEmbed (m + 2) w ∈ V := by
      by_contra c
      have h1 := hR ⟨_, c, sphereEmbed_symm_apply (m + 2) w⟩
      exact absurd ((norm_fst_le w).trans_lt (mem_ball_zero_iff.1 h1)) (not_lt.2 hw)
    change (sphereEmbed (m + 2)).symm (h (sphereEmbed (m + 2) w)) = w
    rw [fixed _ mV, sphereEmbed_symm_apply]
  · have s₁ : (ρ σ).Smooth (ρ τ) h := Ψ.contMDiff
    have s₂ : (ρ τ).Smooth (ρ σ) h.symm := Ψ.symm.contMDiff
    refine comap_homeomorph_eq ψ
      (smooth_of_sphere_smooth (hρ σ) (hρ τ) s₁ ψ.continuous fun w => ?_)
      (smooth_of_sphere_smooth (hρ τ) (hρ σ) s₂ ψ.symm.continuous fun w => ?_)
    · exact (sphereEmbed (m + 2)).right_inv (into h hp w)
    · exact (sphereEmbed (m + 2)).right_inv (into h.symm hp' w)

end Novikov.StableSmoothing
