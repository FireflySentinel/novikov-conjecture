module

public import Novikov.WallSurgery.Tori.CoverObstruction

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming NormalMap)
open _root_.Novikov.WallSurgery.Even (Cover Orientation DegreeOneData IsFramingOrientation
  BundleOrientation IsNormalFrame framingAt IsOrientationChain twistRelations simplexCoord
  simplexCoord_injective continuous_simplexCoord exists_simplexCoord_eq_smul
  simplexCoord_ne_zero_of_mem_boundary exists_shrink sliceSimplex sub_mem_of_homotopy)

variable {j n N : ℕ} {l : Fin n → ℕ}

local notation "w" => (1 : FreeAbelian n →* ℤˣ)

section Bundle

def coverBundleOrientation {ξ : ProjectionBundle (Target j n)} (hl : ∀ i, l i ≠ 0)
    (ε : BundleOrientation w (targetCover j n) ξ) :
    BundleOrientation w (targetCover j n) (ξ.pullback (coverMap l)) where
  sign u β := ε.sign (coverShift j hl u) β
  frame_change u β g hβ := by
    refine ε.frame_change (coverShift j hl u) β g ?_
    refine ⟨hβ.1, fun v => ?_⟩
    rw [proj_coverShift]
    exact hβ.2 v
  isLocallyConstant := by
    have hm : ∀ (u : (targetCover j n).space)
        (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)),
        IsNormalFrame (ξ.pullback (coverMap l)) ((targetCover j n).proj u) β →
          IsNormalFrame ξ ((targetCover j n).proj (coverShift j hl u)) β := fun u β hβ => by
      refine ⟨hβ.1, fun v => ?_⟩
      rw [proj_coverShift]
      exact hβ.2 v
    exact ε.isLocallyConstant.comp_continuous (f := fun p : {p : (targetCover j n).space ×
        ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
          IsNormalFrame (ξ.pullback (coverMap l)) ((targetCover j n).proj p.1) p.2} =>
      (⟨(coverShift j hl p.1.1, p.1.2), hm _ _ p.2⟩ : {p : (targetCover j n).space ×
        ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
          IsNormalFrame ξ ((targetCover j n).proj p.1) p.2}))
      (Continuous.subtype_mk (((coverShift j hl).continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _)
  equivariant g u β hβ := by
    have h : IsNormalFrame ξ ((targetCover j n).proj (coverShift j hl u)) β := by
      refine ⟨hβ.1, fun v => ?_⟩
      rw [proj_coverShift]
      exact hβ.2 v
    change ε.sign (coverShift j hl (g • u)) β = w g * ε.sign (coverShift j hl u) β
    rw [coverShift_smul,ε.equivariant _ _ _ h]
    rfl

end Bundle

section Lift

variable {M M' : CompactManifold.{0} (manifoldModel (N + 1))} {pr : M'.carrier → M.carrier}
  {φ : C(M, Target j n)} {φ' : C(M', Target j n)}
  (Φ : Cover (targetCover j n) φ' ≃ₜ Cover (targetCover j n) φ)

theorem lift_symm_smul
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (g : FreeAbelian n) (c : Cover (targetCover j n) φ) :
    Φ.symm (latticeScale l g • c) = g • Φ.symm c := by
  refine Φ.injective ?_
  rw [Homeomorph.apply_symm_apply,hΦsmul,Homeomorph.apply_symm_apply]

theorem lift_push_translate
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (g : FreeAbelian n) (d : ℕ) (c : Chains ℤ (Cover (targetCover j n) φ) d) :
    push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d
        (push ℤ (LefschetzDuality.translate (FreeAbelian n) (latticeScale l g)) d c) =
      push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d
        (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d c) := by
  rw [push_comp,push_comp]
  have e : (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')).comp
        (LefschetzDuality.translate (FreeAbelian n) (latticeScale l g)) =
      (LefschetzDuality.translate (FreeAbelian n) g).comp
        (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) :=
    ContinuousMap.ext fun x => lift_symm_smul Φ hΦsmul g x
  rw [e]

theorem lift_latticeRelations
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (d : ℕ) (c : Chains ℤ (Cover (targetCover j n) φ) d)
    (hc : c ∈ latticeRelations (E := Cover (targetCover j n) φ) l d) :
    push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d c ∈
      twistRelations (E := Cover (targetCover j n) φ') w d := by
  have le : latticeRelations (E := Cover (targetCover j n) φ) l d ≤
      (twistRelations (E := Cover (targetCover j n) φ') w d).comap
        (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, b⟩, rfl⟩
    refine Submodule.subset_span ⟨(g, push ℤ
      (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d b), ?_⟩
    change push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d
        (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d b) -
        (((1 : FreeAbelian n →* ℤˣ) g : ℤˣ) : ℤ) •
          push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d b =
      push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d (_ - b)
    rw [MonoidHom.one_apply,Units.val_one,one_smul,map_sub,lift_push_translate Φ hΦsmul]
  exact le hc

theorem lift_total
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (d : ℕ) (c : Chains ℤ (Cover (targetCover j n) φ) d) (S : Finset (FreeAbelian n)) :
    ∑ g ∈ S, push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d
        (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d
          (cosetSum (l := l) d c)) =
      push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d
        (∑ p ∈ S ×ˢ (Finset.univ : Finset (∀ i, Fin (l i))),
          push ℤ (LefschetzDuality.translate (FreeAbelian n)
            (latticeScale l p.1 * cosetElement p.2)) d c) := by
  rw [Finset.sum_product,map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← lift_push_translate Φ hΦsmul,cosetSum_apply,map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun u _ => push_translate_mul _ _ _ _)

theorem lift_eventually (hl : ∀ i, l i ≠ 0)
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (d : ℕ) (c t : Chains ℤ (Cover (targetCover j n) φ) d) (p : Cover (targetCover j n) φ)
    (hsum : ∀ᶠ S : Finset (FreeAbelian n) in atTop,
      ∑ g ∈ S, push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d c - t ∈
        LinearMap.range (boundary ℤ d) ⊔ supportedIn ℤ ({p}ᶜ : Set (Cover (targetCover j n) φ)) d) :
    ∀ᶠ S : Finset (FreeAbelian n) in atTop,
      ∑ g ∈ S, push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d
          (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d
            (cosetSum (l := l) d c)) -
          push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) d t ∈
        LinearMap.range (boundary ℤ d) ⊔
          supportedIn ℤ ({Φ.symm p}ᶜ : Set (Cover (targetCover j n) φ')) d := by
  classical
  let F : Finset (FreeAbelian n) → Finset (FreeAbelian n) := fun S =>
    (S ×ˢ (Finset.univ : Finset (∀ i, Fin (l i)))).image
      fun q => latticeScale l q.1 * cosetElement q.2
  have hF : Tendsto F atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun S S' hS => ?_) fun g => ?_
    · exact Finset.image_subset_image (Finset.product_subset_product_left hS)
    · obtain ⟨q, hq⟩ := cosetDecomposition_surjective (n := n) hl g
      exact ⟨{q.1}, Finset.mem_image.2 ⟨q, Finset.mem_product.2
        ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩, hq⟩⟩
  filter_upwards [hF.eventually hsum] with S hS
  rw [lift_total Φ hΦsmul]
  have e : ∑ h ∈ F S, push ℤ (LefschetzDuality.translate (FreeAbelian n) h) d c =
      ∑ q ∈ S ×ˢ (Finset.univ : Finset (∀ i, Fin (l i))),
        push ℤ (LefschetzDuality.translate (FreeAbelian n)
          (latticeScale l q.1 * cosetElement q.2)) d c :=
    Finset.sum_image fun q _ r _ h => cosetDecomposition_injective hl h
  change ∑ h ∈ F S, push ℤ (LefschetzDuality.translate (FreeAbelian n) h) d c - t ∈ _ at hS
  rw [e] at hS
  obtain ⟨b, ⟨a, rfl⟩, s, hs, hbs⟩ := Submodule.mem_sup.1 hS
  rw [← map_sub,← hbs,map_add,push_boundary]
  refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (push_supportedIn ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ'))
      (A := ({p}ᶜ : Set (Cover (targetCover j n) φ)))
      (U := ({Φ.symm p}ᶜ : Set (Cover (targetCover j n) φ')))
      (fun y (hy : y ≠ p) (hyx : Φ.symm y = Φ.symm p) => hy (Φ.symm.injective hyx)) _ hs)

theorem lift_shrink (d : ℕ) (σ : C(Simplex d, Cover (targetCover j n) φ))
    (p : Cover (targetCover j n) φ) (a₀ : Simplex d) (ha₀ : simplexCoord d a₀ = 0)
    (hp : σ a₀ = p) (V : Set (Cover (targetCover j n) φ)) (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ a b : Simplex d, simplexCoord d b = t • simplexCoord d a →
      σ b ∈ V := by
  have hemb : IsEmbedding (simplexCoord d) :=
    (continuous_simplexCoord.isClosedEmbedding simplexCoord_injective).isEmbedding
  have hW : IsOpen (σ ⁻¹' V) := hV.preimage σ.continuous
  obtain ⟨W, hWo, hWe⟩ := hemb.isInducing.isOpen_iff.1 hW
  have h0 : (0 : Fin d → ℝ) ∈ W := by
    have : a₀ ∈ simplexCoord d ⁻¹' W := by
      rw [hWe,mem_preimage,hp]
      exact hpV
    rwa [mem_preimage,ha₀] at this
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hWo 0 h0
  obtain ⟨C, hC0, hC⟩ :=
    (isCompact_range (continuous_simplexCoord (n := d))).isBounded.exists_pos_norm_le
  have ht : 0 ≤ min 1 (ρ / (2 * C)) := le_min zero_le_one (div_nonneg hρ.le (by linarith))
  refine ⟨min 1 (ρ / (2 * C)), lt_min one_pos (div_pos hρ (by linarith)), min_le_left _ _,
    fun a b hab => ?_⟩
  have : b ∈ simplexCoord d ⁻¹' W := by
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [hab,norm_smul,Real.norm_of_nonneg ht]
    have m : min 1 (ρ / (2 * C)) * ‖simplexCoord d a‖ ≤ ρ / (2 * C) * C :=
      mul_le_mul (min_le_right _ _) (hC _ (mem_range_self a)) (norm_nonneg _)
        (div_nonneg hρ.le (by linarith))
    have e : ρ / (2 * C) * C = ρ / 2 := by
      have := hC0.ne'
      field_simp
    linarith
  rwa [hWe] at this

end Lift

section Data

variable {M M' : CompactManifold.{0} (manifoldModel (N + 1))} {pr : M'.carrier → M.carrier}
  {φ : C(M, Target j n)} {φ' : C(M', Target j n)}
  (Φ : Cover (targetCover j n) φ' ≃ₜ Cover (targetCover j n) φ)

theorem lift_orientation
    (hpr : IsLocalDiffeomorph (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ pr)
    (hchart : ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (N + 1)) q v =
      chartAt (ManifoldHalfSpace (N + 1)) (pr q) (pr v))
    (hΦbase : ∀ c, (Φ c).1.1 = pr c.1.1)
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (o : Orientation (manifoldModel (N + 1)) w (targetCover j n) φ) :
    ∃ o' : Orientation (manifoldModel (N + 1)) w (targetCover j n) φ',
      ∀ c, o'.sign c = o.sign (Φ c) := by
  have hd : ∀ q, (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
      mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) pr q) =
        ContinuousLinearMap.id ℝ _ := fun q =>
    mfderiv_of_lifted (hpr q).contMDiffAt.continuousAt (hchart q)
  refine ⟨{ sign := fun c => o.sign (Φ c)
            compatible := fun x => ?_
            equivariant := fun g x => ?_ }, fun _ => rfl⟩
  · have h₁ := Φ.continuous.continuousAt.eventually (o.compatible (Φ x))
    have h₂ : ∀ᶠ y in 𝓝 x, ∀ᶠ v in 𝓝 y.1.1, chartAt (ManifoldHalfSpace (N + 1)) x.1.1 v =
        chartAt (ManifoldHalfSpace (N + 1)) (pr x.1.1) (pr v) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.eventually
        (hchart x.1.1).eventually_nhds
    have h₃ : ∀ᶠ y in 𝓝 x, (pr y.1.1) ∈
        (chartAt (ManifoldHalfSpace (N + 1)) (pr x.1.1)).source :=
      (hpr.contMDiff.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).continuousAt.preimage_mem_nhds
          ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _))
    filter_upwards [h₁, h₂, h₃] with y hy hy' hy''
    rw [hy]
    congr 2
    have d₁ : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel (N + 1))
        (chartAt (ManifoldHalfSpace (N + 1)) (pr x.1.1)) (pr y.1.1) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ _) hy''
    have d₂ : MDifferentiableAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) pr y.1.1 :=
      (hpr _).mdifferentiableAt (by simp)
    have c := mfderiv_comp y.1.1 d₁ d₂
    have ev : (chartAt (ManifoldHalfSpace (N + 1)) x.1.1 : M'.carrier → _) =ᶠ[𝓝 y.1.1]
        (chartAt (ManifoldHalfSpace (N + 1)) (pr x.1.1)) ∘ pr := hy'
    have e : (Φ x).1.1 = pr x.1.1 := hΦbase x
    have e' : (Φ y).1.1 = pr y.1.1 := hΦbase y
    rw [e,e']
    refine congrArg (fun L : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) =>
      SignType.sign L.det) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have c' := DFunLike.congr_fun (ev.mfderiv_eq.trans c) v
    have i := DFunLike.congr_fun (hd y.1.1) v
    refine Eq.trans ?_ c'.symm
    exact congrArg _ i.symm
  · change o.sign (Φ (g • x)) = w g * o.sign (Φ x)
    rw [hΦsmul,o.equivariant]
    rfl

theorem lift_framingOrientation {ξ : ProjectionBundle (Target j n)}
    {A : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ)} (hl : ∀ i, l i ≠ 0)
    (hA : 0 < LinearMap.det (A : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)))
    (h : IsCoverLift (manifoldModel (N + 1)) (manifoldModel (N + 1)) l pr φ' φ)
    (hchart : ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (N + 1)) q v =
      chartAt (ManifoldHalfSpace (N + 1)) (pr q) (pr v))
    (hΦbase : ∀ c, (Φ c).1.1 = pr c.1.1)
    (hΦfib : ∀ c, (Φ c).1.2 = coverShift j hl c.1.2)
    {s : ℕ} (F : StableFraming (manifoldModel (N + 1)) (ξ.pullback φ) s)
    (o : Orientation (manifoldModel (N + 1)) w (targetCover j n) φ)
    (o' : Orientation (manifoldModel (N + 1)) w (targetCover j n) φ')
    (ho : ∀ c, o'.sign c = o.sign (Φ c))
    (he : IsFramingOrientation (targetCover j n) F o) :
    IsFramingOrientation (targetCover j n) (coverFraming h F A) o' := by
  obtain ⟨ε, hε⟩ := he
  refine ⟨coverBundleOrientation hl ε, fun x β hβ => ?_⟩
  have e : (Φ x).1.1 = pr x.1.1 := hΦbase x
  have hβ' : IsNormalFrame ξ (φ (Φ x).1.1) β := by
    refine ⟨hβ.1, fun v => ?_⟩
    rw [e,h.comm]
    exact hβ.2 v
  change (o'.sign x : ℤ) = (ε.sign (coverShift j hl x.1.2) β : ℤ) *
    (SignType.sign (LinearMap.det (framingAt (coverFraming h F A) x.1.1 β)) : ℤ)
  rw [ho,hε (Φ x) β hβ',hΦfib]
  congr 1
  have hd : (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
      mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) pr x.1.1) =
        ContinuousLinearMap.id ℝ _ :=
    mfderiv_of_lifted (h.isLocalDiffeomorph x.1.1).contMDiffAt.continuousAt (hchart x.1.1)
  set B : ((Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ)) ≃ₗ[ℝ]
      (Fin (N + 1) → ℝ) × (Fin ξ.rank → ℝ) × (Fin s → ℝ) :=
    A.symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ _) with hB
  have e₁ : framingAt (coverFraming h F A) x.1.1 β =
      B.toLinearMap ∘ₗ framingAt F (pr x.1.1) β := by
    refine LinearMap.ext fun v => ?_
    change B (F.toFun (pr x.1.1) (mfderiv (manifoldModel (N + 1))
      (manifoldModel (N + 1)) pr x.1.1 v.1, β v.2.1, v.2.2)) =
      B (F.toFun (pr x.1.1) (v.1, β v.2.1, v.2.2))
    have i := DFunLike.congr_fun hd v.1
    exact congrArg (fun a => B (F.toFun (pr x.1.1) (a, β v.2.1, v.2.2))) i
  have dB : 0 < LinearMap.det B.toLinearMap := by
    have e₂ : B.toLinearMap =
        LinearMap.prodMap (A.symm.toLinearEquiv : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ))
          LinearMap.id := rfl
    rw [e₂,LinearMap.det_prodMap,LinearMap.det_id,mul_one]
    have m : LinearMap.det (A : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) *
        LinearMap.det (A.symm.toLinearEquiv :
          (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) = 1 := by
      rw [← LinearMap.det_comp,show (A : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) ∘ₗ
        (A.symm.toLinearEquiv : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) = LinearMap.id from
        LinearMap.ext A.apply_symm_apply,LinearMap.det_id]
    have p : 0 < LinearMap.det (A : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) *
        LinearMap.det (A.symm.toLinearEquiv :
          (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) := by
      rw [m]
      exact zero_lt_one
    exact pos_of_mul_pos_right p hA.le
  have dc : LinearMap.det (B.toLinearMap ∘ₗ framingAt F (pr x.1.1) β) =
      LinearMap.det B.toLinearMap * LinearMap.det (framingAt F (pr x.1.1) β) :=
    LinearMap.det_comp _ _
  have sg : SignType.sign (LinearMap.det (B.toLinearMap ∘ₗ framingAt F (pr x.1.1) β)) =
      SignType.sign (LinearMap.det (framingAt F (pr x.1.1) β)) := by
    rw [dc,sign_mul,sign_pos dB,one_mul]
  rw [e,e₁]
  exact congrArg _ sg.symm

theorem lift_orientationChain (hl : ∀ i, l i ≠ 0)
    (hpr : IsLocalDiffeomorph (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ pr)
    (hchart : ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (N + 1)) q v =
      chartAt (ManifoldHalfSpace (N + 1)) (pr q) (pr v))
    (hΦbase : ∀ c, (Φ c).1.1 = pr c.1.1)
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (o : Orientation (manifoldModel (N + 1)) w (targetCover j n) φ)
    (o' : Orientation (manifoldModel (N + 1)) w (targetCover j n) φ')
    (ho : ∀ c, o'.sign c = o.sign (Φ c))
    (ch : Chains ℤ (Cover (targetCover j n) φ) (N + 1))
    (hch : IsOrientationChain (manifoldModel (N + 1)) o (ContinuousLinearEquiv.refl ℝ _) ch) :
    IsOrientationChain (manifoldModel (N + 1)) o' (ContinuousLinearEquiv.refl ℝ _)
      (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) (N + 1)
        (cosetSum (l := l) (N + 1) ch)) := by
  intro x hx
  have hb : (Φ x).1.1 = pr x.1.1 := hΦbase x
  have hx' : (manifoldModel (N + 1)).IsInteriorPoint (Φ x).1.1 := by
    rw [hb]
    exact ((hpr x.1.1).isInteriorPoint_iff (by simp)).1 hx
  obtain ⟨σ, ⟨r, hr, hσ⟩, hσ0, hsum⟩ := hch (Φ x) hx'
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Simplex (N + 1), simplexCoord (N + 1) a₀ = 0 := by
    obtain ⟨a, ha⟩ := exists_simplexCoord_eq_smul (n := N + 1)
      (OAI.Analysis.FunctionSimplex.stdSimplex.vertex 0) le_rfl
      (by rw [zero_mul]; exact zero_le_one)
    exact ⟨a, by rw [ha,zero_smul]⟩
  have hV : ∀ᶠ y in 𝓝 x, chartAt (ManifoldHalfSpace (N + 1)) x.1.1 y.1.1 =
        chartAt (ManifoldHalfSpace (N + 1)) (pr x.1.1) (pr y.1.1) ∧
      y.1.1 ∈ (chartAt (ManifoldHalfSpace (N + 1)) x.1.1).source :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.eventually
      (Filter.Eventually.and (hchart x.1.1)
        ((chartAt _ _).open_source.mem_nhds (mem_chart_source _ _)))
  obtain ⟨V, hVsub, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hV
  obtain ⟨d, hd0, hd1, hsmall⟩ := lift_shrink (N + 1) σ (Φ x) a₀ ha₀ (hσ0 a₀ ha₀)
    (Φ '' V) (Φ.isOpenMap V hVo) ⟨x, hxV, rfl⟩
  obtain ⟨S₁, hS0, hSc⟩ := exists_shrink (N + 1) d hd0.le hd1
  set σd : C(Simplex (N + 1), Cover (targetCover j n) φ) :=
    σ.comp (S₁.comp ⟨fun a => (1, a), continuous_const.prodMk continuous_id⟩) with hσd
  have hcd : ∀ a, simplexCoord (N + 1) (S₁ (1, a)) = d • simplexCoord (N + 1) a := fun a => by
    rw [hSc,Set.Icc.coe_one,one_mul,sub_sub_cancel]
  set Ψ : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ') :=
    (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) with hΨ
  have hΨmem : ∀ a, Ψ (σd a) ∈ V := fun a => by
    obtain ⟨y, hy, e⟩ := hsmall a _ (hcd a)
    have : Ψ (σd a) = y := by
      change Φ.symm (σ (S₁ (1, a))) = y
      rw [← e]
      exact Φ.symm_apply_apply y
    rwa [this]
  have hbase : ∀ a, pr (Ψ (σd a)).1.1 = (σd a).1.1 := fun a => by
    rw [← hΦbase]
    exact congrArg (fun c : Cover (targetCover j n) φ => c.1.1) (Φ.apply_symm_apply (σd a))
  refine ⟨Ψ.comp σd, ⟨d * r, mul_pos hd0 hr, fun a => ?_⟩, fun a ha => ?_, ?_⟩
  · have v := hVsub (hΨmem a)
    refine ⟨v.2, ?_⟩
    have s := (hσ (S₁ (1, a))).2
    have c₁ : extChartAt (manifoldModel (N + 1)) x.1.1 (Ψ (σd a)).1.1 =
        extChartAt (manifoldModel (N + 1)) (pr x.1.1) (σd a).1.1 :=
      congrArg (manifoldModel (N + 1)) (v.1.trans (congrArg _ (hbase a)))
    have c₂ : extChartAt (manifoldModel (N + 1)) x.1.1 x.1.1 =
        extChartAt (manifoldModel (N + 1)) (pr x.1.1) (pr x.1.1) :=
      congrArg (manifoldModel (N + 1)) (hVsub hxV).1
    change extChartAt (manifoldModel (N + 1)) x.1.1 (Ψ (σd a)).1.1 =
      extChartAt (manifoldModel (N + 1)) x.1.1 x.1.1 + (d * r) • simplexCoord (N + 1) a
    rw [hb] at s
    rw [c₁,c₂]
    refine s.trans (congrArg _ ?_)
    change r • simplexCoord (N + 1) (S₁ (1, a)) = (d * r) • simplexCoord (N + 1) a
    rw [hcd,smul_smul,mul_comm r]
  · have e : σd a = Φ x := by
      change σ (S₁ (1, a)) = Φ x
      refine hσ0 _ ?_
      rw [hcd,ha,smul_zero]
    change Φ.symm (σd a) = x
    rw [e]
    exact Φ.symm_apply_apply x
  · have hhom : generator σ - generator σd ∈ LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ({Φ x}ᶜ : Set (Cover (targetCover j n) φ)) (N + 1) := by
      have c := sub_mem_of_homotopy (σ.comp S₁)
        (A := ({Φ x}ᶜ : Set (Cover (targetCover j n) φ))) (fun t a ha => ?_)
      · have e₀ : (σ.comp S₁).comp (sliceSimplex 0 (N + 1)) = σ :=
          ContinuousMap.ext fun a => congrArg σ (hS0 a)
        have e₁ : (σ.comp S₁).comp (sliceSimplex 1 (N + 1)) = σd :=
          ContinuousMap.ext fun _ => rfl
        rwa [e₀,e₁] at c
      · intro hp
        have s := (hσ (S₁ (t, a))).2
        have hp' : σ (S₁ (t, a)) = Φ x := hp
        rw [hp'] at s
        have z0 : r • simplexCoord (N + 1) (S₁ (t, a)) = 0 := add_eq_left.1 s.symm
        have z1 := (smul_eq_zero.1 z0).resolve_left hr.ne'
        rw [hSc] at z1
        have pos : 0 < 1 - (t : ℝ) * (1 - d) := by
          have h₀ := t.2.1
          have h₁ := t.2.2
          nlinarith
        exact simplexCoord_ne_zero_of_mem_boundary ha ((smul_eq_zero.1 z1).resolve_left pos.ne')
    have key : ∀ᶠ S : Finset (FreeAbelian n) in atTop,
        ∑ g ∈ S, push ℤ (LefschetzDuality.translate (FreeAbelian n) g) (N + 1) ch -
            (o'.sign x : ℤ) • generator σd ∈
          LinearMap.range (boundary ℤ (N + 1)) ⊔
            supportedIn ℤ ({Φ x}ᶜ : Set (Cover (targetCover j n) φ)) (N + 1) := by
      filter_upwards [hsum] with S hS
      have one : ∀ g : FreeAbelian n, (w g : ℤ) = 1 := fun _ => rfl
      simp only [one,one_smul] at hS
      have m := add_mem hS (Submodule.smul_mem _ (o.sign (Φ x) : ℤ) hhom)
      rw [smul_sub,sub_add_sub_cancel] at m
      rw [ho]
      exact m
    have res := lift_eventually Φ hl hΦsmul (N + 1) ch ((o'.sign x : ℤ) • generator σd) (Φ x) key
    filter_upwards [res] with S hS
    have one : ∀ g : FreeAbelian n, (w g : ℤ) = 1 := fun _ => rfl
    simp only [one,one_smul]
    rw [map_smul,push_generator,show Φ.symm (Φ x) = x from Φ.symm_apply_apply x] at hS
    exact hS

theorem lift_boundaryChain (hl : ∀ i, l i ≠ 0)
    (hpr : IsLocalDiffeomorph (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ pr)
    (hΦbase : ∀ c, (Φ c).1.1 = pr c.1.1)
    (hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c)
    (ch : Chains ℤ (Cover (targetCover j n) φ) (N + 1))
    (hch : boundary ℤ N ch ∈ supportedIn ℤ
      (Cover.base (targetCover j n) φ ⁻¹' (manifoldModel (N + 1)).boundary M) N ⊔
        twistRelations (E := Cover (targetCover j n) φ) w N) :
    boundary ℤ N (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ'))
        (N + 1) (cosetSum (l := l) (N + 1) ch)) ∈
      supportedIn ℤ (Cover.base (targetCover j n) φ' ⁻¹' (manifoldModel (N + 1)).boundary M') N ⊔
        twistRelations (E := Cover (targetCover j n) φ') w N := by
  have e₁ : boundary ℤ N (cosetSum (l := l) (N + 1) ch) =
      cosetSum (l := l) N (boundary ℤ N ch) := by
    rw [cosetSum_apply,cosetSum_apply,map_sum]
    exact Finset.sum_congr rfl fun u _ => (push_boundary ℤ _ _ _).symm
  rw [← push_boundary,e₁]
  obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.1 hch
  rw [← hst,map_add,map_add]
  refine Submodule.add_mem_sup ?_
    (lift_latticeRelations Φ hΦsmul _ _ (cosetSum_mem_latticeRelations hl N t ht))
  rw [cosetSum_apply,map_sum]
  refine Submodule.sum_mem _ fun u _ => ?_
  refine push_supportedIn ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ'))
    (A := Cover.base (targetCover j n) φ ⁻¹' (manifoldModel (N + 1)).boundary M)
    (fun y hy => ?_) _
    (push_supportedIn ℤ (LefschetzDuality.translate (FreeAbelian n) (cosetElement u))
      (A := Cover.base (targetCover j n) φ ⁻¹' (manifoldModel (N + 1)).boundary M)
      (fun y hy => hy) _ hs)
  have bpr := hpr.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  change (Φ.symm y).1.1 ∈ (manifoldModel (N + 1)).boundary M'
  rw [← bpr,mem_preimage]
  have : pr (Φ.symm y).1.1 = y.1.1 := by
    rw [← hΦbase]
    exact congrArg (fun c : Cover (targetCover j n) φ => c.1.1) (Φ.apply_symm_apply y)
  rw [this]
  exact hy

end Data

section Push

variable {M M' : CompactManifold.{0} (manifoldModel (N + 1))} {pr : M'.carrier → M.carrier}
  {φ : C(M, Target j n)} {φ' : C(M', Target j n)}
  (Φ : Cover (targetCover j n) φ' ≃ₜ Cover (targetCover j n) φ)

theorem deck_boundary (g : FreeAbelian n) (y : (targetCover j n).space)
    (hy : y ∈ (targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n))) :
    g • y ∈ (targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n)) := by
  change (targetCover j n).proj (g • y) ∈ (targetBoundary j n : Set (Target j n))
  rwa [(targetCover j n).proj_smul]

theorem shift_symm_boundary (hl : ∀ i, l i ≠ 0) :
    MapsTo ((coverShift j hl).symm : C((targetCover j n).space, (targetCover j n).space))
      ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n)))
      ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n))) := fun y hy => by
  have e : (targetCover j n).proj y =
      coverMap l ((targetCover j n).proj ((coverShift j hl).symm y)) := by
    rw [← proj_coverShift hl]
    exact congrArg (targetCover j n).proj ((coverShift j hl).apply_symm_apply y).symm
  change ‖(((targetCover j n).proj y).1 : EuclideanSpace ℝ (Fin j))‖ = 1 at hy
  rw [e] at hy
  exact hy

theorem shift_symm_latticeRelations (hl : ∀ i, l i ≠ 0) (d : ℕ)
    (c : Chains ℤ (targetCover j n).space d)
    (hc : c ∈ latticeRelations (E := (targetCover j n).space) l d) :
    push ℤ ((coverShift j hl).symm : C((targetCover j n).space, (targetCover j n).space)) d c ∈
      twistRelations (E := (targetCover j n).space) w d := by
  set L' : C((targetCover j n).space, (targetCover j n).space) :=
    ((coverShift j hl).symm : C((targetCover j n).space, (targetCover j n).space)) with hL'
  have le : latticeRelations (E := (targetCover j n).space) l d ≤
      (twistRelations (E := (targetCover j n).space) w d).comap (push ℤ L' d) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, b⟩, rfl⟩
    refine Submodule.subset_span ⟨(g, push ℤ L' d b), ?_⟩
    have e : L'.comp (LefschetzDuality.translate (FreeAbelian n) (latticeScale l g)) =
        (LefschetzDuality.translate (FreeAbelian n) g).comp L' :=
      ContinuousMap.ext fun y => coverShift_symm_smul hl g y
    change push ℤ (LefschetzDuality.translate (FreeAbelian n) g) d (push ℤ L' d b) -
        (((1 : FreeAbelian n →* ℤˣ) g : ℤˣ) : ℤ) • push ℤ L' d b = push ℤ L' d (_ - b)
    rw [MonoidHom.one_apply,Units.val_one,one_smul,map_sub,push_comp,push_comp,e]
  exact le hc

theorem lift_pushChain (hl : ∀ i, l i ≠ 0)
    (hΦfib : ∀ c, (Φ c).1.2 = coverShift j hl c.1.2)
    {z : Chains ℤ (targetCover j n).space (N + 1)}
    (htr : cosetSum (l := l) (N + 1) z -
        push ℤ (coverShift j hl : C((targetCover j n).space, (targetCover j n).space)) (N + 1) z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n)))
          (N + 1) ⊔ latticeRelations (E := (targetCover j n).space) l (N + 1))
    (ch : Chains ℤ (Cover (targetCover j n) φ) (N + 1))
    (hch : push ℤ (Cover.map (targetCover j n) φ) (N + 1) ch - z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n)))
          (N + 1) ⊔ twistRelations (E := (targetCover j n).space) w (N + 1)) :
    push ℤ (Cover.map (targetCover j n) φ') (N + 1)
        (push ℤ (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) (N + 1)
          (cosetSum (l := l) (N + 1) ch)) - z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n)))
          (N + 1) ⊔ twistRelations (E := (targetCover j n).space) w (N + 1) := by
  set L : C((targetCover j n).space, (targetCover j n).space) := (coverShift j hl : C((targetCover j n).space, (targetCover j n).space)) with hL
  set L' : C((targetCover j n).space, (targetCover j n).space) := ((coverShift j hl).symm : C((targetCover j n).space, (targetCover j n).space)) with hL'
  set Ψ : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ') := (Φ.symm : C(Cover (targetCover j n) φ, Cover (targetCover j n) φ')) with hΨ
  have comm : (Cover.map (targetCover j n) φ').comp Ψ = L'.comp (Cover.map (targetCover j n) φ) :=
    ContinuousMap.ext fun c => by
      change (Φ.symm c).1.2 = (coverShift j hl).symm c.1.2
      have e := hΦfib (Φ.symm c)
      rw [Φ.apply_symm_apply] at e
      rw [e,Homeomorph.symm_apply_apply]
  have e₁ : push ℤ (Cover.map (targetCover j n) φ') (N + 1) (push ℤ Ψ (N + 1) (cosetSum (l := l) (N + 1) ch)) =
      push ℤ L' (N + 1) (cosetSum (l := l) (N + 1) (push ℤ (Cover.map (targetCover j n) φ) (N + 1) ch)) := by
    rw [push_comp,comm,← push_comp]
    refine congrArg _ ?_
    rw [cosetSum_apply,cosetSum_apply,map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : (Cover.map (targetCover j n) φ).comp (LefschetzDuality.translate (FreeAbelian n) (cosetElement u)) =
        (LefschetzDuality.translate (FreeAbelian n) (cosetElement u)).comp (Cover.map (targetCover j n) φ) :=
      ContinuousMap.ext fun _ => rfl
    rw [push_comp,push_comp,e]
  have hsum : ∀ (d : ℕ) (c : Chains ℤ (targetCover j n).space (d + 1)),
      cosetSum (l := l) d (boundary ℤ d c) = boundary ℤ d (cosetSum (l := l) (d + 1) c) := by
    intro d c
    rw [cosetSum_apply,cosetSum_apply,map_sum]
    exact Finset.sum_congr rfl fun u _ => push_boundary ℤ _ _ _
  obtain ⟨b, hb, t, ht, hbt⟩ := Submodule.mem_sup.1 hch
  obtain ⟨b₁, ⟨a, rfl⟩, s, hs, hbs⟩ := Submodule.mem_sup.1 hb
  obtain ⟨c, hc, t', ht', hct⟩ := Submodule.mem_sup.1 htr
  obtain ⟨c₁, ⟨a', rfl⟩, s', hs', hcs⟩ := Submodule.mem_sup.1 hc
  have e₂ : cosetSum (l := l) (N + 1) (push ℤ (Cover.map (targetCover j n) φ) (N + 1) ch) =
      push ℤ L (N + 1) z +
        (boundary ℤ (N + 1) (a' + cosetSum (l := l) (N + 1 + 1) a) +
          (s' + cosetSum (l := l) (N + 1) s) + (t' + cosetSum (l := l) (N + 1) t)) := by
    have hz : push ℤ (Cover.map (targetCover j n) φ) (N + 1) ch = z + (boundary ℤ (N + 1) a + s + t) := by
      rw [hbs,hbt]
      exact (add_sub_cancel _ _).symm
    have hz' : cosetSum (l := l) (N + 1) z = push ℤ L (N + 1) z +
        (boundary ℤ (N + 1) a' + s' + t') := by
      rw [hcs,hct]
      exact (add_sub_cancel _ _).symm
    rw [hz,map_add,map_add,map_add,hsum,map_add,hz']
    abel
  have e₄ : push ℤ L' (N + 1) (push ℤ L (N + 1) z) = z := by
    have e : L'.comp L = ContinuousMap.id _ :=
      ContinuousMap.ext (coverShift j hl).symm_apply_apply
    rw [push_comp,e,push_id]
  rw [e₁,e₂,map_add,e₄,add_sub_cancel_left,map_add,map_add,push_boundary]
  have supp : s' + cosetSum (l := l) (N + 1) s ∈
      supportedIn ℤ ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n))) (N + 1) := by
    refine add_mem hs' ?_
    rw [cosetSum_apply]
    refine Submodule.sum_mem _ fun u _ => ?_
    exact push_supportedIn ℤ (LefschetzDuality.translate (FreeAbelian n) (cosetElement u))
      (fun y hy => deck_boundary _ y hy) _ hs
  refine add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left
    (LinearMap.mem_range_self _ _))) (Submodule.mem_sup_left (Submodule.mem_sup_right
      (push_supportedIn ℤ L' (shift_symm_boundary hl) _ supp)))) (Submodule.mem_sup_right
        (shift_symm_latticeRelations hl _ _
          (add_mem ht' (cosetSum_mem_latticeRelations hl _ t ht))))

end Push

theorem lift_boundaryEquiv {M M' : CompactManifold.{0} (manifoldModel (N + 1))}
    {pr : M'.carrier → M.carrier} {φ : C(M, Target j n)} {φ' : C(M', Target j n)}
    (hl : ∀ i, l i ≠ 0)
    (h : IsCoverLift (manifoldModel (N + 1)) (manifoldModel (N + 1)) l pr φ' φ)
    (hmaps : MapsTo φ' ((manifoldModel (N + 1)).boundary M')
      (targetBoundary j n : Set (Target j n)))
    (g : ContinuousMap.HomotopyEquiv ((manifoldModel (N + 1)).boundary M)
      (targetBoundary j n : Set (Target j n)))
    (hg : ∀ x, (g x : Target j n) = φ x.1) :
    ∃ g' : ContinuousMap.HomotopyEquiv ((manifoldModel (N + 1)).boundary M')
        (targetBoundary j n : Set (Target j n)), ∀ x, (g' x : Target j n) = φ' x.1 := by
  have bpr := h.isLocalDiffeomorph.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
  have bmem : ∀ q, q ∈ (manifoldModel (N + 1)).boundary M' ↔
      pr q ∈ (manifoldModel (N + 1)).boundary M := fun q => by
    rw [← bpr]
    rfl
  set π₀ : C((targetBoundary j n : Set (Target j n)), (targetBoundary j n : Set (Target j n))) :=
    ⟨fun y => ⟨coverMap l y.1, y.2⟩, Continuous.subtype_mk
      ((coverMap l).continuous.comp continuous_subtype_val) _⟩ with hπ
  have hcov : IsCoveringMapOn (coverMap (j := j) l)
      (targetBoundary j n : Set (Target j n)) := fun y _ => isCoveringMap_coverMap l hl y
  have hπc : IsCoveringMap π₀ := hcov.isCoveringMap_restrictPreimage
  obtain ⟨g', hg'⟩ := exists_homotopyEquiv_pullback g π₀ hπc
  set P := {q : (manifoldModel (N + 1)).boundary M ×
    (targetBoundary j n : Set (Target j n)) // g.toFun q.1 = π₀ q.2} with hP
  have hcomm : ∀ q : (manifoldModel (N + 1)).boundary M',
      g.toFun ⟨pr q.1, (bmem _).1 q.2⟩ = π₀ ⟨φ' q.1, hmaps q.2⟩ := fun q => by
    refine Subtype.ext ?_
    rw [show (g.toFun ⟨pr q.1, (bmem _).1 q.2⟩ : Target j n) = φ (pr q.1) from hg _]
    exact h.comm q.1
  set f₀ : (manifoldModel (N + 1)).boundary M' → P := fun q =>
    ⟨(⟨pr q.1, (bmem _).1 q.2⟩, ⟨φ' q.1, hmaps q.2⟩), hcomm q⟩ with hf₀
  have hfc : Continuous f₀ :=
    Continuous.subtype_mk ((Continuous.subtype_mk (h.isLocalDiffeomorph.contMDiff.continuous.comp
      continuous_subtype_val) _).prodMk (Continuous.subtype_mk
        (φ'.continuous.comp continuous_subtype_val) _)) _
  have hfb : Bijective f₀ := by
    constructor
    · intro q q' e
      have h₁ : pr q.1 = pr q'.1 := congrArg (fun p : P => p.1.1.1) e
      have h₂ : φ' q.1 = φ' q'.1 := congrArg (fun p : P => p.1.2.1) e
      exact Subtype.ext (h.ext h₁ h₂)
    · rintro ⟨⟨a, y⟩, hay⟩
      have h₁ : φ a.1 = coverMap l y.1 := by
        have c := congrArg Subtype.val hay
        rwa [show (g.toFun a : Target j n) = φ a.1 from hg a] at c
      obtain ⟨q, hq₁, hq₂⟩ := (h.existsUnique a.1 y.1 h₁).exists
      have hq : q ∈ (manifoldModel (N + 1)).boundary M' := by
        rw [bmem,hq₁]
        exact a.2
      exact ⟨⟨q, hq⟩, Subtype.ext (Prod.ext (Subtype.ext hq₁) (Subtype.ext hq₂))⟩
  have hcl : IsClosed ((manifoldModel (N + 1)).boundary M') :=
    (manifoldModel (N + 1)).isClosed_boundary (M := M'.carrier) (n := ∞) (by simp)
  have : CompactSpace ((manifoldModel (N + 1)).boundary M') :=
    isCompact_iff_compactSpace.1 hcl.isCompact
  set E₀ : (manifoldModel (N + 1)).boundary M' ≃ₜ P :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f₀ hfb) hfc with hE
  exact ⟨E₀.toHomotopyEquiv.trans g', fun p => congrArg Subtype.val (hg' (E₀ p))⟩

theorem exists_degreeOneData_cover {ξ : ProjectionBundle (Target j n)}
    {A : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ)} (hl : ∀ i, l i ≠ 0)
    (hA : 0 < LinearMap.det (A : (Fin (N + 1) → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)))
    {R : NormalMap.{0} ξ (N + 1)} {R' : NormalMap.{0} (ξ.pullback (coverMap l)) (N + 1)}
    {pr : R'.manifold.carrier → R.manifold.carrier} (hR : IsCoverNormalMap l A R R' pr)
    (hchart : ∀ q, ∀ᶠ v in 𝓝 q, chartAt (ManifoldHalfSpace (N + 1)) q v =
      chartAt (ManifoldHalfSpace (N + 1)) (pr q) (pr v))
    {z : Chains ℤ (targetCover j n).space (N + 1)}
    (htr : cosetSum (l := l) (N + 1) z -
        push ℤ (coverShift j hl : C((targetCover j n).space, (targetCover j n).space)) (N + 1) z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ((targetCover j n).proj ⁻¹' (targetBoundary j n : Set (Target j n)))
          (N + 1) ⊔ latticeRelations (E := (targetCover j n).space) l (N + 1))
    (e : DegreeOneData (manifoldModel (N + 1)) w (targetCover j n)
      (targetBoundary j n : Set (Target j n)) R.map N (ContinuousLinearEquiv.refl ℝ _) z)
    (he : IsFramingOrientation (targetCover j n) R.framing e.orientation) :
    ∃ e' : DegreeOneData (manifoldModel (N + 1)) w (targetCover j n)
        (targetBoundary j n : Set (Target j n)) R'.map N (ContinuousLinearEquiv.refl ℝ _) z,
      IsFramingOrientation (targetCover j n) R'.framing e'.orientation ∧
        ∀ c, e'.orientation.sign c =
          e.orientation.sign (coverSpaceEquiv hR.isCoverLift hl c) := by
  set Φ := coverSpaceEquiv hR.isCoverLift hl with hΦ
  have hpr := hR.isCoverLift.isLocalDiffeomorph
  have hΦbase : ∀ c, (Φ c).1.1 = pr c.1.1 := fun _ => rfl
  have hΦfib : ∀ c, (Φ c).1.2 = coverShift j hl c.1.2 := fun _ => rfl
  have hΦsmul : ∀ (g : FreeAbelian n) c, Φ (g • c) = latticeScale l g • Φ c :=
    fun g c => coverSpaceEquiv_smul hR.isCoverLift hl g c
  obtain ⟨o', ho⟩ := lift_orientation Φ hpr hchart hΦbase hΦsmul e.orientation
  have hf : IsFramingOrientation (targetCover j n) R'.framing o' := by
    have key : ∀ (s : ℕ) (hs : s = R.stab), IsFramingOrientation (targetCover j n)
        (hs ▸ coverFraming hR.isCoverLift R.framing A) o' := by
      intro s hs
      subst hs
      exact lift_framingOrientation Φ hl hA hR.isCoverLift hchart hΦbase hΦfib R.framing
        e.orientation o' ho he
    rw [hR.framing_eq]
    exact key _ hR.stab_eq
  have hmaps : MapsTo R'.map ((manifoldModel (N + 1)).boundary R'.manifold)
      (targetBoundary j n : Set (Target j n)) := fun q hq => by
    have bpr := hpr.preimage_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)
    have m := e.maps_boundary (show pr q ∈ (manifoldModel (N + 1)).boundary R.manifold by
      rw [← mem_preimage,bpr]
      exact hq)
    change ‖((R.map (pr q)).1 : EuclideanSpace ℝ (Fin j))‖ = 1 at m
    rw [hR.isCoverLift.comm] at m
    exact m
  obtain ⟨g, hg⟩ := e.boundary_equiv
  exact ⟨{ orientation := o'
           chain := push ℤ (Φ.symm : C(Cover (targetCover j n) R.map,
             Cover (targetCover j n) R'.map)) (N + 1) (cosetSum (l := l) (N + 1) e.chain)
           isOrientationChain := lift_orientationChain Φ hl hpr hchart hΦbase hΦsmul
             e.orientation o' ho e.chain e.isOrientationChain
           boundary_chain := lift_boundaryChain Φ hl hpr hΦbase hΦsmul e.chain e.boundary_chain
           push_chain := lift_pushChain Φ hl hΦfib htr e.chain e.push_chain
           maps_boundary := hmaps
           boundary_equiv := lift_boundaryEquiv hl hR.isCoverLift hmaps g hg }, hf, ho⟩

end Novikov.WallSurgery.Tori
