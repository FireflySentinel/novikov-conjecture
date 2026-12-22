module

public import Novikov.WallSurgery.Tori.CoverBordism
public import Novikov.WallSurgery.Tori.Cobordism
public import Novikov.WallSurgery.Tori.Laurent.Transfer
public import Novikov.WallSurgery.Even.Fundamental
public import Novikov.WallSurgery.Even.SimplexGenerator

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter MulOpposite Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere IsSmoothOpenEmbedding)
open _root_.Novikov.Wall (OddLGroup LaurentRing)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming NormalMap NormalBordant
  SphereDatum IsConnectedMap appendStab)
open _root_.Novikov.WallSurgery.Even (Cover Orientation DegreeOneData IsFramingOrientation
  BundleOrientation IsNormalFrame framingAt IsOrientationChain twistRelations surgeryKernel
  sphereClass FramingExtendsIn sphereSign simplexCoord simplexCoord_injective
  continuous_simplexCoord exists_simplexCoord_eq_smul simplexCoord_ne_zero_of_mem_boundary
  exists_shrink sliceSimplex sub_mem_of_homotopy)

variable {j k n m N : ℕ}

theorem mfderiv_of_lifted {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] {p : M' → M} {q : M'}
    (hp : ContinuousAt p q) (h : ∀ᶠ w in 𝓝 q, chartAt H q w = chartAt H (p q) (p w)) :
    (show E →L[ℝ] E from mfderiv I I p q) = ContinuousLinearMap.id ℝ E := by
  have hev : writtenInExtChartAt I I q p =ᶠ[𝓝[range I] (extChartAt I q q)] id := by
    have h₁ : ∀ᶠ w in 𝓝 q, w ∈ (chartAt H q).source ∧ chartAt H q w = chartAt H (p q) (p w) :=
      Filter.Eventually.and ((chartAt H q).open_source.mem_nhds (mem_chart_source H q)) h
    have h₂ : Tendsto (extChartAt I q).symm (𝓝[range I] (extChartAt I q q)) (𝓝 q) := by
      have c := (continuousAt_extChartAt_symm (I := I) q).continuousWithinAt (s := range I)
      rw [ContinuousWithinAt,extChartAt_to_inv] at c
      exact c
    have h₃ : ∀ᶠ z in 𝓝[range I] (extChartAt I q q), z ∈ (extChartAt I q).target :=
      extChartAt_target_mem_nhdsWithin q
    filter_upwards [h₂.eventually h₁, h₃] with z hz hz'
    change extChartAt I (p q) (p ((extChartAt I q).symm z)) = z
    have e : extChartAt I (p q) (p ((extChartAt I q).symm z)) =
        extChartAt I q ((extChartAt I q).symm z) := congrArg I hz.2.symm
    rw [e,(extChartAt I q).right_inv hz']
  have hbase : writtenInExtChartAt I I q p (extChartAt I q q) = id (extChartAt I q q) := by
    have h₀ := h.self_of_nhds
    change extChartAt I (p q) (p ((extChartAt I q).symm (extChartAt I q q))) = _
    rw [extChartAt_to_inv]
    exact congrArg I h₀.symm
  have d : HasMFDerivAt I I p q (ContinuousLinearMap.id ℝ E) :=
    ⟨hp, (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev hbase⟩
  exact d.mfderiv

theorem continuous_coverLift_map {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' X : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] [TopologicalSpace X]
    {l : Fin n → ℕ} (hl : ∀ i, l i ≠ 0) {p : M' → M} {f' : M' → Target j n}
    {f : M → Target j n} (h : IsCoverLift I I l p f' f) (hf' : Continuous f') {a : X → M}
    {b : X → Target j n} (ha : Continuous a) (hb : Continuous b) {g : X → M'}
    (h₁ : ∀ x, p (g x) = a x) (h₂ : ∀ x, f' (g x) = b x) : Continuous g := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  set v := h.isLocalDiffeomorph (g x) with hv
  have h0 : a x = p (g x) := (h₁ x).symm
  have hcont : ContinuousAt (fun w => v.localInverse (a w)) x := by
    have c := v.continuousAt_localInverse
    rw [← h0] at c
    exact c.comp (f := a) ha.continuousAt
  have hright : ∀ᶠ w in 𝓝 x, p (v.localInverse (a w)) = a w := by
    have c := v.localInverse_eventuallyEq_right
    rw [← h0] at c
    exact ha.continuousAt.eventually c
  have hff : ∀ᶠ w in 𝓝 x, f' (v.localInverse (a w)) = b w := by
    refine eventually_eq_of_coverMap l hl (f := fun w => f' (v.localInverse (a w)))
      (g := b) (hf'.continuousAt.comp hcont) hb.continuousAt ?_ ?_
    · filter_upwards [hright] with w hw
      rw [← h.comm, hw, ← h₁, ← h₂, h.comm]
    · rw [h0, v.localInverse_left_inv v.localInverse_mem_target]
      exact h₂ x
  refine hcont.congr ?_
  filter_upwards [hright, hff] with w hw hw'
  exact h.ext (hw.trans (h₁ w).symm) (hw'.trans (h₂ w).symm)

theorem isConnectedMap_coverLift {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M'] {l : Fin n → ℕ}
    (hl : ∀ i, l i ≠ 0) {p : C(M', M)} {f' : C(M', Target j n)} {f : C(M, Target j n)}
    (h : IsCoverLift I I l p f' f) {d : ℕ} (hf : IsConnectedMap d f) : IsConnectedMap d f' := by
  intro q hq α
  have hcov := isCoveringMap_coverMap (j := j) l hl
  set β : SphereDatum f q :=
    { sphere := p.comp α.sphere
      disc := (coverMap l).comp α.disc
      disc_sphere := fun z => by
        change coverMap l (α.disc (Normal.sphereToBall z)) = f (p (α.sphere z))
        rw [α.disc_sphere,h.comm] } with hβ
  obtain ⟨g, hg, ⟨F⟩⟩ := hf q hq β
  have F0 : ∀ x, F.symm.toContinuousMap (0, x) = coverMap l (α.disc x) := fun x =>
    F.symm.apply_zero x
  set L := hcov.liftHomotopy F.symm.toContinuousMap α.disc F0 with hL
  have lifts : ∀ t x, coverMap l (L (t, x)) = F.symm.toContinuousMap (t, x) := fun t x =>
    congrFun (hcov.liftHomotopy_lifts F.symm.toContinuousMap α.disc F0) (t, x)
  set e : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Target j n) :=
    L.comp ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩ with he
  have hcm : ∀ x, coverMap l (e x) = f (g x) := fun x => by
    change coverMap l (L (1, x)) = _
    rw [lifts]
    exact F.symm.apply_one x
  have rel : ∀ t, ∀ x ∈ range (Normal.sphereToBall (q := q)), L (t, x) = α.disc x := by
    intro t x hx
    have c : ∀ s : unitInterval, coverMap l (L (s, x)) = coverMap l (L (0, x)) := fun s => by
      rw [lifts,lifts]
      exact (F.symm.eq_fst s hx).trans (F.symm.eq_fst 0 hx).symm
    refine (hcov.const_of_comp (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun a b => (c a).trans (c b).symm) t 0).trans ?_
    exact hcov.liftHomotopy_zero F.symm.toContinuousMap α.disc F0 x
  have hex : ∀ x, ∃ r, p r = g x ∧ f' r = e x := fun x =>
    (h.existsUnique (g x) (e x) (hcm x).symm).exists
  choose g' g'₁ g'₂ using hex
  have gc : Continuous g' := continuous_coverLift_map hl h f'.continuous g.continuous
    e.continuous g'₁ g'₂
  refine ⟨⟨g', gc⟩, fun z => ?_, ⟨?_⟩⟩
  · refine h.ext ?_ ?_
    · change p (g' (Normal.sphereToBall z)) = p (α.sphere z)
      rw [g'₁,hg]
      rfl
    · change f' (g' (Normal.sphereToBall z)) = f' (α.sphere z)
      rw [g'₂,← α.disc_sphere]
      exact rel 1 _ (mem_range_self z)
  · have H : ContinuousMap.HomotopyRel α.disc e (range Normal.sphereToBall) :=
      { toFun := L
        continuous_toFun := L.continuous
        map_zero_left := hcov.liftHomotopy_zero F.symm.toContinuousMap α.disc F0
        map_one_left := fun _ => rfl
        prop' := fun t x hx => rel t x hx }
    have e' : f'.comp ⟨g', gc⟩ = e := ContinuousMap.ext g'₂
    rw [e']
    exact H.symm


section Lattice

variable {l : Fin n → ℕ}

def latticeScale (l : Fin n → ℕ) : FreeAbelian n →* FreeAbelian n :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x i => (l i : ℤ) * x i
      map_zero' := funext fun _ => mul_zero _
      map_add' := fun _ _ => funext fun _ => mul_add _ _ _ }

def cosetElement (u : ∀ i, Fin (l i)) : FreeAbelian n :=
  Multiplicative.ofAdd fun i => ((u i : ℕ) : ℤ)

theorem latticeScale_cosetQuot (hl : ∀ i, l i ≠ 0) (g : FreeAbelian n) (v : ∀ i, Fin (l i)) :
    latticeScale l (Multiplicative.ofAdd (cosetQuot l g.toAdd v)) *
        cosetElement (cosetRem l hl g.toAdd v) = g * cosetElement v := by
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  change (l i : ℤ) * cosetQuot l g.toAdd v i + ((cosetRem l hl g.toAdd v i : ℕ) : ℤ) =
    g.toAdd i + ((v i : ℕ) : ℤ)
  rw [add_comm]
  exact coset_spec l hl g.toAdd v i

theorem cosetRem_bijective (hl : ∀ i, l i ≠ 0) (g : FreeAbelian n) :
    Bijective fun v => cosetRem l hl g.toAdd v := by
  refine Finite.injective_iff_bijective.1 fun v v' h => ?_
  have h₁ := latticeScale_cosetQuot hl g v
  have h₂ := latticeScale_cosetQuot hl g v'
  rw [show cosetRem l hl g.toAdd v = cosetRem l hl g.toAdd v' from h] at h₁
  funext i
  have e₁ := congrFun (congrArg Multiplicative.toAdd h₁) i
  have e₂ := congrFun (congrArg Multiplicative.toAdd h₂) i
  change (l i : ℤ) * cosetQuot l g.toAdd v i + _ = g.toAdd i + ((v i : ℕ) : ℤ) at e₁
  change (l i : ℤ) * cosetQuot l g.toAdd v' i + _ = g.toAdd i + ((v' i : ℕ) : ℤ) at e₂
  have e : ((v i : ℕ) : ℤ) - (v' i : ℕ) =
      (l i : ℤ) * (cosetQuot l g.toAdd v i - cosetQuot l g.toAdd v' i) := by
    rw [mul_sub]
    omega
  have hd : (l i : ℤ) ∣ ((v i : ℕ) : ℤ) - (v' i : ℕ) := ⟨_, e⟩
  have b₁ := (v i).isLt
  have b₂ := (v' i).isLt
  have z := Int.eq_zero_of_abs_lt_dvd hd (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem cosetDecomposition_surjective (hl : ∀ i, l i ≠ 0) :
    Surjective fun p : FreeAbelian n × (∀ i, Fin (l i)) =>
      latticeScale l p.1 * cosetElement p.2 := by
  intro g
  let v₀ : ∀ i, Fin (l i) := fun i => ⟨0, Nat.pos_of_ne_zero (hl i)⟩
  refine ⟨(Multiplicative.ofAdd (cosetQuot l g.toAdd v₀), cosetRem l hl g.toAdd v₀), ?_⟩
  refine (latticeScale_cosetQuot hl g v₀).trans ?_
  rw [show cosetElement v₀ = 1 from Multiplicative.toAdd.injective (funext fun _ => rfl),mul_one]

theorem cosetDecomposition_injective (hl : ∀ i, l i ≠ 0) :
    Injective fun p : FreeAbelian n × (∀ i, Fin (l i)) =>
      latticeScale l p.1 * cosetElement p.2 := by
  rintro ⟨q, v⟩ ⟨q', v'⟩ h
  have e : ∀ i, (l i : ℤ) * q.toAdd i + (v i : ℕ) = (l i : ℤ) * q'.toAdd i + (v' i : ℕ) :=
    fun i => congrFun (congrArg Multiplicative.toAdd h) i
  have hv : v = v' := by
    funext i
    have hd : (l i : ℤ) ∣ ((v i : ℕ) : ℤ) - (v' i : ℕ) := ⟨q'.toAdd i - q.toAdd i, by
      rw [mul_sub]
      have := e i
      omega⟩
    have b₁ := (v i).isLt
    have b₂ := (v' i).isLt
    have z := Int.eq_zero_of_abs_lt_dvd hd (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
    exact Fin.ext (by omega)
  subst hv
  refine Prod.ext (Multiplicative.toAdd.injective (funext fun i => ?_)) rfl
  have hl' : (l i : ℤ) ≠ 0 := by exact_mod_cast hl i
  exact mul_left_cancel₀ hl' (add_right_cancel (e i))

variable {E : Type*} [TopologicalSpace E] [MulAction (FreeAbelian n) E]
  [ContinuousConstSMul (FreeAbelian n) E]

def cosetSum (d : ℕ) : Chains ℤ E d →ₗ[ℤ] Chains ℤ E d :=
  ∑ u : ∀ i, Fin (l i), push ℤ (LefschetzDuality.translate (FreeAbelian n) (cosetElement u)) d

def latticeRelations (l : Fin n → ℕ) (d : ℕ) : Submodule ℤ (Chains ℤ E d) :=
  Submodule.span ℤ (range fun p : FreeAbelian n × Chains ℤ E d =>
    push ℤ (LefschetzDuality.translate (FreeAbelian n) (latticeScale l p.1)) d p.2 - p.2)

theorem cosetSum_apply (d : ℕ) (c : Chains ℤ E d) :
    cosetSum (l := l) d c =
      ∑ u : ∀ i, Fin (l i),
        push ℤ (LefschetzDuality.translate (FreeAbelian n) (cosetElement u)) d c := by
  rw [cosetSum,LinearMap.sum_apply]

theorem push_translate_mul (g h : FreeAbelian n) (d : ℕ) (c : Chains ℤ E d) :
    push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d
        (push ℤ (LefschetzDuality.translate (FreeAbelian n) h) d c) =
      push ℤ (LefschetzDuality.translate (FreeAbelian n) (g * h)) d c := by
  rw [push_comp,show (LefschetzDuality.translate (FreeAbelian n) g : C(E, E)).comp
    (LefschetzDuality.translate (FreeAbelian n) h) =
      LefschetzDuality.translate (FreeAbelian n) (g * h) from
    ContinuousMap.ext fun x => (mul_smul g h x).symm]

theorem cosetSum_mem_latticeRelations (hl : ∀ i, l i ≠ 0) (d : ℕ) (c : Chains ℤ E d)
    (hc : c ∈ twistRelations (E := E) (1 : FreeAbelian n →* ℤˣ) d) :
    cosetSum (l := l) d c ∈ latticeRelations (E := E) l d := by
  have le : twistRelations (E := E) (1 : FreeAbelian n →* ℤˣ) d ≤
      (latticeRelations (E := E) l d).comap (cosetSum (l := l) d) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, b⟩, rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    change cosetSum d (push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d b -
      ((1 : FreeAbelian n →* ℤˣ) g : ℤ) • b) ∈ _
    rw [MonoidHom.one_apply,Units.val_one,one_smul,map_sub,cosetSum_apply,cosetSum_apply]
    let σ := Equiv.ofBijective _ (cosetRem_bijective hl g)
    rw [← Equiv.sum_comp σ (fun u => push ℤ (LefschetzDuality.translate (FreeAbelian n)
      (cosetElement u)) d b),← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun v _ => ?_
    refine Submodule.subset_span ⟨(Multiplicative.ofAdd (cosetQuot l g.toAdd v),
      push ℤ (LefschetzDuality.translate (FreeAbelian n) (cosetElement (σ v))) d b), ?_⟩
    change _ - _ = _ - _
    rw [push_translate_mul,push_translate_mul,
      show latticeScale l (Multiplicative.ofAdd (cosetQuot l g.toAdd v)) * cosetElement (σ v) =
        cosetElement v * g from (latticeScale_cosetQuot hl g v).trans (mul_comm _ _)]
  exact le hc

end Lattice

section CoverSpace

variable {l : Fin n → ℕ}

def coverShift (j : ℕ) (hl : ∀ i, l i ≠ 0) :
    (targetCover j n).space ≃ₜ (targetCover j n).space :=
  (Homeomorph.refl (Disc j)).prodCongr (diagonalScale l hl).toHomeomorph

theorem proj_coverShift (hl : ∀ i, l i ≠ 0) (u : (targetCover j n).space) :
    (targetCover j n).proj (coverShift j hl u) = coverMap l ((targetCover j n).proj u) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change (((l i : ℝ) * u.2 i : ℝ) : AddCircle (1 : ℝ)) = l i • (u.2 i : AddCircle (1 : ℝ))
  rw [← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem coverShift_smul (hl : ∀ i, l i ≠ 0) (g : FreeAbelian n) (u : (targetCover j n).space) :
    coverShift j hl (g • u) = latticeScale l g • coverShift j hl u := by
  refine Prod.ext rfl (funext fun i => ?_)
  change (l i : ℝ) * (u.2 i + (g.toAdd i : ℝ)) =
    (l i : ℝ) * u.2 i + (((l i : ℤ) * g.toAdd i : ℤ) : ℝ)
  push_cast
  ring

theorem coverShift_symm_smul (hl : ∀ i, l i ≠ 0) (g : FreeAbelian n)
    (u : (targetCover j n).space) :
    (coverShift j hl).symm (latticeScale l g • u) = g • (coverShift j hl).symm u := by
  refine (coverShift j hl).injective ?_
  rw [Homeomorph.apply_symm_apply,coverShift_smul,Homeomorph.apply_symm_apply]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M'] {pr : M' → M} {f' : C(M', Target j n)}
  {f : C(M, Target j n)}

theorem coverSpace_exists (h : IsCoverLift I I l pr f' f) (hl : ∀ i, l i ≠ 0)
    (c : Cover (targetCover j n) f) :
    ∃ q, pr q = c.1.1 ∧ f' q = (targetCover j n).proj ((coverShift j hl).symm c.1.2) := by
  refine (h.existsUnique c.1.1 _ ?_).exists
  rw [← proj_coverShift hl,Homeomorph.apply_symm_apply]
  exact c.2

theorem coverSpace_mem (h : IsCoverLift I I l pr f' f) (hl : ∀ i, l i ≠ 0)
    (c : Cover (targetCover j n) f') :
    f (pr c.1.1) = (targetCover j n).proj (coverShift j hl c.1.2) := by
  rw [h.comm,proj_coverShift,c.2]

def coverSpaceEquiv (h : IsCoverLift I I l pr f' f) (hl : ∀ i, l i ≠ 0) :
    Cover (targetCover j n) f' ≃ₜ Cover (targetCover j n) f where
  toFun c := ⟨(pr c.1.1, coverShift j hl c.1.2), coverSpace_mem h hl c⟩
  invFun c := ⟨((coverSpace_exists h hl c).choose, (coverShift j hl).symm c.1.2),
    (coverSpace_exists h hl c).choose_spec.2⟩
  left_inv c := by
    refine Subtype.ext (Prod.ext ?_ ((coverShift j hl).symm_apply_apply _))
    have s := (coverSpace_exists h hl
      ⟨(pr c.1.1, coverShift j hl c.1.2), coverSpace_mem h hl c⟩).choose_spec
    refine h.ext s.1 (s.2.trans ?_)
    change (targetCover j n).proj ((coverShift j hl).symm (coverShift j hl c.1.2)) = f' c.1.1
    rw [Homeomorph.symm_apply_apply]
    exact c.2.symm
  right_inv c := Subtype.ext (Prod.ext (coverSpace_exists h hl c).choose_spec.1
    ((coverShift j hl).apply_symm_apply _))
  continuous_toFun := Continuous.subtype_mk ((h.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      ((coverShift j hl).continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_
      ((coverShift j hl).symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
    exact continuous_coverLift_map hl h f'.continuous
      (a := fun c : Cover (targetCover j n) f => c.1.1)
      (b := fun c => (targetCover j n).proj ((coverShift j hl).symm c.1.2))
      (continuous_fst.comp continuous_subtype_val)
      ((targetCover j n).proj.continuous.comp ((coverShift j hl).symm.continuous.comp
        (continuous_snd.comp continuous_subtype_val)))
      (fun c => (coverSpace_exists h hl c).choose_spec.1)
      (fun c => (coverSpace_exists h hl c).choose_spec.2)

theorem coverSpaceEquiv_smul (h : IsCoverLift I I l pr f' f) (hl : ∀ i, l i ≠ 0)
    (g : FreeAbelian n) (c : Cover (targetCover j n) f') :
    coverSpaceEquiv h hl (g • c) = latticeScale l g • coverSpaceEquiv h hl c :=
  Subtype.ext (Prod.ext rfl (coverShift_smul hl g c.1.2))

end CoverSpace


end Novikov.WallSurgery.Tori
