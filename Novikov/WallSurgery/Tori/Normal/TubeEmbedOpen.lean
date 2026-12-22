module

public import Novikov.WallSurgery.Tori.Normal.TubeEmbedInj

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff Real ComplexConjugate

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

namespace TubeData

variable {k n K : ℕ} {y : StructureRep k n} (d : TubeData y K) {γ : Twist k K}
  {τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K} {ε : ℝ}

def tubeMap (τ : y.manifold → Fibre K →L[ℝ] TubeLift k n K) (ε : ℝ)
    (q : y.manifold × Fibre K) : Target k n × Fibre K :=
  ((discPoint (d.pushR τ ε q).1.1, (d.pushR τ ε q).1.2), (d.pushR τ ε q).2)

theorem continuous_tubeMap (hτ : Continuous τ) : Continuous (d.tubeMap τ ε) := by
  have h := d.continuous_pushR (ε := ε) hτ
  exact ((continuous_discPoint.comp (continuous_fst.comp (continuous_fst.comp h))).prodMk
    (continuous_snd.comp (continuous_fst.comp h))).prodMk (continuous_snd.comp h)

theorem coe_tubeMap (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) (q : y.manifold × Fibre K) :
    ((d.tubeMap τ ε q).1.1 : EuclideanSpace ℝ (Fin k)) = (d.pushR τ ε q).1.1 :=
  discPoint_of_le (d.norm_pushR_le h hγ q)

def ambMap (z : Target k n × Fibre K) : (EuclideanSpace ℝ (Fin k) × Torus n) × Fibre K :=
  (((z.1.1 : EuclideanSpace ℝ (Fin k)), z.1.2), z.2)

theorem isInducing_ambMap : IsInducing (ambMap (k := k) (n := n) (K := K)) :=
  (IsInducing.subtypeVal.prodMap IsInducing.id).prodMap IsInducing.id

theorem injective_ambMap : Injective (ambMap (k := k) (n := n) (K := K)) := by
  intro a b hab
  have h₁ : (a.1.1 : EuclideanSpace ℝ (Fin k)) = b.1.1 := congrArg (fun z => z.1.1) hab
  have h₂ : a.1.2 = b.1.2 := congrArg (fun z => z.1.2) hab
  have h₃ : a.2 = b.2 := congrArg (fun z => z.2) hab
  exact Prod.ext (Prod.ext (Subtype.ext h₁) h₂) h₃

theorem ambMap_tubeMap (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) (q : y.manifold × Fibre K) :
    ambMap (d.tubeMap τ ε q) = d.pushR τ ε q :=
  Prod.ext (Prod.ext (d.coe_tubeMap h hγ q) rfl) rfl

theorem injective_tubeMap (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) :
    Injective (d.tubeMap τ ε) := fun q q' e => by
  refine d.pushR_injective h hγ ?_
  rw [← d.ambMap_tubeMap h hγ, ← d.ambMap_tubeMap h hγ, e]

def stdSet (k n : ℕ) : Set (Target k n) := {z | 5 / 8 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖}

theorem isOpen_stdSet : IsOpen (stdSet k n) :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))

theorem isOpenMap_std (y : StructureRep k n) :
    IsOpenMap ((stdSet k n).restrictPreimage y.map) := by
  have hbij : Bijective ((stdSet k n).restrictPreimage y.map) := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
      have ha' : 5 / 8 < nrm a := ha
      have hb' : 5 / 8 < nrm b := hb
      exact Subtype.ext (injective_of_nrm (lt_trans (by norm_num) ha')
        (lt_trans (by norm_num) hb') (congrArg Subtype.val e))
    · rintro ⟨z, hz⟩
      have hz' : 5 / 8 < ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ := hz
      have h : z ∈ collarImage k n ⊤ := mem_collarImage_of_lt (lt_trans (by norm_num) hz')
      obtain ⟨u, -, r, hr, hu⟩ := h
      choose t ht using fun i => QuotientAddGroup.mk_surjective (z.2 i)
      have h₁ : (0 : ℝ) ≤ 2 * (1 - r) := by linarith [hr.2]
      have h₂ : 2 * (1 - r) < 1 := by linarith [hr.1]
      let a : collarDomain k n ⊤ := ⟨(u, t, ⟨2 * (1 - r), h₁, h₂.le⟩), trivial, h₂⟩
      have ha : (collarPoint a.1 : Target k n) = z := by
        refine Prod.ext (Subtype.ext ?_) (funext ht)
        change (1 - 2 * (1 - r) / 2) • (u : EuclideanSpace ℝ (Fin k)) = z.1
        rw [hu, show 1 - 2 * (1 - r) / 2 = r by ring]
      have e : y.map (y.collar.toFun a) = z := (y.collar.map_toFun a).trans ha
      exact ⟨⟨y.collar.toFun a, show y.map (y.collar.toFun a) ∈ stdSet k n from e.symm ▸ hz⟩,
        Subtype.ext e⟩
  exact ((Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed
    y.map.continuous.restrictPreimage
    (y.map.continuous.isClosedMap.restrictPreimage (stdSet k n))).isOpenMap

theorem nhds_le_map_tubeMap_std (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ)
    (q : y.manifold × Fibre K) (hq : 5 / 8 < nrm q.1) :
    𝓝 (d.tubeMap τ ε q) ≤ Filter.map (d.tubeMap τ ε) (𝓝 q) := by
  set c : stdSet k n → ℝ := fun z => Real.smoothTransition
    ((9 / 16 - ‖(z.1.1 : EuclideanSpace ℝ (Fin k))‖ ^ 2) * (256 / 23)) / ε ^ 2 with hc
  have hpos : ∀ z : stdSet k n, 0 < ‖(z.1.1 : EuclideanSpace ℝ (Fin k))‖ := fun z =>
    lt_trans (by norm_num : (0 : ℝ) < 5 / 8) z.2
  set dir : stdSet k n → HandleSphere k := fun z =>
    ⟨‖(z.1.1 : EuclideanSpace ℝ (Fin k))‖⁻¹ • (z.1.1 : EuclideanSpace ℝ (Fin k)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hpos z).ne']⟩ with hdir
  have hnc : Continuous fun z : stdSet k n => ‖(z.1.1 : EuclideanSpace ℝ (Fin k))‖ :=
    continuous_norm.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))
  have hcc : Continuous c := (Real.smoothTransition.continuous.comp
    ((continuous_const.sub (hnc.pow 2)).mul continuous_const)).div_const _
  have hdc : Continuous dir := Continuous.subtype_mk ((hnc.inv₀ fun z => (hpos z).ne').smul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) _
  have hΘ := isOpenMap_fibrewise (K := K) c hcc
    (fun z => div_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg ε)) (fun z => γ (dir z))
    (γ.continuous.comp hdc)
  set N : Set y.manifold := y.map ⁻¹' stdSet k n with hN
  have hNo : IsOpen N := isOpen_stdSet.preimage y.map.continuous
  set j : N × Fibre K → y.manifold × Fibre K := Prod.map Subtype.val id with hj
  have hjo : IsOpenEmbedding j := hNo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hcomp : d.tubeMap τ ε ∘ j = Prod.map (Subtype.val : stdSet k n → Target k n) id ∘
      (fun p : stdSet k n × Fibre K => (p.1, (γ (dir p.1) : Fibre K →L[ℝ] Fibre K)
        (shrinkRad (c p.1) p.2))) ∘ Prod.map ((stdSet k n).restrictPreimage y.map) id := by
    funext ⟨⟨x, hx⟩, v⟩
    have hx' : 5 / 8 < nrm x := hx
    have hu : ((y.map x).1 : EuclideanSpace ℝ (Fin k)) =
        nrm x • (dir ⟨y.map x, hx⟩ : EuclideanSpace ℝ (Fin k)) :=
      (smul_inv_smul₀ (hpos ⟨y.map x, hx⟩).ne' _).symm
    have hr : d.radius ε (x, v) = shrinkRad (c ⟨y.map x, hx⟩) v := by
      change shrinkRad (d.lam x / ε ^ 2) v = _
      rw [lam, d.norm_disc_of_le hx'.le]
      rfl
    have hp := d.pushR_std (ε := ε) hγ (x, v) hx'.le _ hu
    rw [hr] at hp
    refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
    · exact (d.coe_tubeMap h hγ (x, v)).trans (congrArg (fun z => z.1.1) hp)
    · exact congrArg (fun z => z.1.2) hp
    · exact congrArg (fun z => z.2) hp
  have hF : IsOpenMap (d.tubeMap τ ε ∘ j) := by
    rw [hcomp]
    exact (isOpen_stdSet.isOpenMap_subtype_val.prodMap IsOpenMap.id).comp
      (hΘ.comp ((isOpenMap_std y).prodMap IsOpenMap.id))
  have hq' : q = j (⟨q.1, hq⟩, q.2) := rfl
  rw [hq', ← hjo.map_nhds_eq, Filter.map_map]
  exact hF.nhds_le _

theorem nhds_le_map_tubeMap_core (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ)
    (q : y.manifold × Fibre K) (hq : ‖d.disc q.1‖ < 11 / 16) :
    𝓝 (d.tubeMap τ ε q) ≤ Filter.map (d.tubeMap τ ε) (𝓝 q) := by
  have hε := h.pos
  set m : y.manifold × Fibre K → y.manifold × Fibre K :=
    Prod.map id (shrinkRad (1 / ε ^ 2)) with hm
  have hmo : IsOpenMap m := IsOpenMap.id.prodMap (isOpenMap_shrinkRad (by positivity))
  have hrad : ∀ q' : y.manifold × Fibre K, ‖d.disc q'.1‖ < 11 / 16 →
      d.radius ε q' = shrinkRad (1 / ε ^ 2) q'.2 := fun q' hq' => by
    change shrinkRad (d.lam q'.1 / ε ^ 2) q'.2 = _
    rw [d.lam_eq_one hq'.le]
  have hnear : ∀ᶠ q' : y.manifold × Fibre K in 𝓝 q, ‖d.disc q'.1‖ < 11 / 16 :=
    (d.contMDiff_disc.continuous.norm.comp continuous_fst).continuousAt.eventually_lt_const hq
  have hPm : d.pushR τ ε =ᶠ[𝓝 q] d.push τ ∘ m := by
    filter_upwards [hnear] with q' hq'
    exact congrArg (fun w => d.push τ (q'.1, w)) (hrad q' hq')
  have hmq : m q ∈ {x | ‖d.disc x‖ ≤ 11 / 16} ×ˢ ball (0 : Fibre K) ε := by
    refine ⟨hq.le, mem_ball_zero_iff.2 ?_⟩
    have h₁ := d.norm_radius_lt_of h q hq.le
    rwa [hrad q hq] at h₁
  obtain ⟨e, he, heq⟩ := (h.good _ hmq).1
  have hpush : Filter.map (d.push τ) (𝓝 (m q)) = 𝓝 (d.push τ (m q)) := by
    have h₁ : d.push τ =ᶠ[𝓝 (m q)] e := eventuallyEq_of_mem (e.open_source.mem_nhds he) heq
    rw [Filter.map_congr h₁, h₁.eq_of_nhds]
    exact e.map_nhds_eq he
  have hPq : 𝓝 (d.pushR τ ε q) ≤ Filter.map (d.pushR τ ε) (𝓝 q) := by
    rw [Filter.map_congr hPm, ← Filter.map_map, hPm.eq_of_nhds]
    change 𝓝 (d.push τ (m q)) ≤ _
    rw [← hpush]
    exact Filter.map_mono (hmo.nhds_le q)
  have hcomp : ambMap ∘ d.tubeMap τ ε = d.pushR τ ε := funext (d.ambMap_tubeMap h hγ)
  rw [isInducing_ambMap.nhds_eq_comap, d.ambMap_tubeMap h hγ]
  refine (Filter.comap_mono hPq).trans ?_
  rw [← hcomp, ← Filter.map_map, Filter.comap_map injective_ambMap]

theorem isOpenMap_tubeMap (h : d.IsRadius τ ε) (hγ : IsTwisted τ γ) :
    IsOpenMap (d.tubeMap τ ε) := by
  refine isOpenMap_iff_nhds_le.2 fun q => ?_
  rcases lt_or_ge (5 / 8) (nrm q.1) with hq | hq
  · exact d.nhds_le_map_tubeMap_std h hγ q hq
  · exact d.nhds_le_map_tubeMap_core h hγ q
      ((d.norm_disc_le_of_le le_rfl hq).trans_lt (by norm_num))

end TubeData

end Novikov.WallSurgery.Tori
