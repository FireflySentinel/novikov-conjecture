module

public import Novikov.WallSurgery.Tori.Normal.DegreeTorus

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold

section Torus

variable (n K : ℕ)

def coeTorus : C(Torus n × Fibre K, OnePoint (Torus n × Fibre K)) :=
  ⟨(↑), OnePoint.continuous_coe⟩

theorem bijective_coeTorus (S : Set (Torus n × Fibre K))
    (V : Set (OnePoint (Torus n × Fibre K))) (hV : IsOpen V) (hU : coeTorus n K ⁻¹' V = S)
    (hinf : OnePoint.infty ∈ V) (h : MapsTo (coeTorus n K) S V) (N : ℕ) :
    Bijective (relMap (coeTorus n K) h N) := by
  refine bijective_relMap_of_isOpenEmbedding _ OnePoint.isOpenEmbedding_coe hV hU
    (eq_univ_of_forall fun p => ?_) h N
  induction p using OnePoint.rec with
  | infty => exact Or.inr hinf
  | coe q => exact Or.inl ⟨q, rfl⟩

theorem mapsTo_coe_point (p : Torus n × Fibre K) :
    MapsTo (coeTorus n K) {p}ᶜ {(p : OnePoint (Torus n × Fibre K))}ᶜ :=
  fun _ hq h => hq (OnePoint.coe_injective h)

theorem bijective_coe_point (p : Torus n × Fibre K) (N : ℕ) :
    Bijective (relMap (coeTorus n K) (mapsTo_coe_point n K p) N) := by
  refine bijective_coeTorus n K _ _ isOpen_compl_singleton ?_ (OnePoint.infty_ne_coe p) _ N
  ext q
  exact not_congr OnePoint.coe_injective.eq_iff

def farTorus (R : ℝ) : Set (Torus n × Fibre K) := univ ×ˢ closedBall 0 R

theorem isCompact_farTorus (R : ℝ) : IsCompact (farTorus n K R) :=
  isCompact_univ.prod (isCompact_closedBall _ _)

theorem mapsTo_coe_far (R : ℝ) :
    MapsTo (coeTorus n K) (farTorus n K R)ᶜ (coeTorus n K '' farTorus n K R)ᶜ :=
  fun _ hq h => hq (OnePoint.coe_injective.mem_set_image.1 h)

theorem mapsTo_infty_far (R : ℝ) : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K)))
    {OnePoint.infty} (coeTorus n K '' farTorus n K R)ᶜ := by
  rintro _ rfl ⟨q, _, hq⟩
  exact OnePoint.coe_ne_infty q hq

def radialPush (s : ℝ) (q : Torus n × Fibre K) : OnePoint (Torus n × Fibre K) :=
  if s = 1 then OnePoint.infty else ((q.1, (1 - s)⁻¹ • q.2) : Torus n × Fibre K)

theorem contractibleSpace_far {R : ℝ} (hR : 0 < R) :
    ContractibleSpace ((coeTorus n K '' farTorus n K R)ᶜ : Set (OnePoint (Torus n × Fibre K))) := by
  set V := (coeTorus n K '' farTorus n K R)ᶜ with hV
  have hinf : (OnePoint.infty : OnePoint (Torus n × Fibre K)) ∈ V :=
    mapsTo_infty_far n K R (mem_singleton _)
  have hout (q : Torus n × Fibre K) (hq : (q : OnePoint (Torus n × Fibre K)) ∈ V) :
      R < ‖q.2‖ := by
    by_contra h
    exact hq ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩, rfl⟩
  let F : I × OnePoint (Torus n × Fibre K) → OnePoint (Torus n × Fibre K) := fun z =>
    OnePoint.rec OnePoint.infty (radialPush n K z.1) z.2
  have hpos (s : I) (hs : (s : ℝ) ≠ 1) : 0 < 1 - (s : ℝ) :=
    sub_pos.2 (lt_of_le_of_ne s.2.2 hs)
  have hnorm (s : I) (hs : (s : ℝ) ≠ 1) (w : Fibre K) :
      ‖(1 - (s : ℝ))⁻¹ • w‖ = ‖w‖ / (1 - (s : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos s hs).le), inv_mul_eq_div]
  have hmem (s : I) (p : V) : F (s, p.1) ∈ V := by
    obtain ⟨p, hp⟩ := p
    induction p using OnePoint.rec with
    | infty => exact hinf
    | coe q =>
      change radialPush n K s q ∈ V
      unfold radialPush
      split_ifs with hs
      · exact hinf
      rintro ⟨q', hq', he⟩
      obtain rfl := OnePoint.coe_injective he
      have h₁ := mem_closedBall_zero_iff.1 hq'.2
      change ‖(1 - (s : ℝ))⁻¹ • q.2‖ ≤ R at h₁
      rw [hnorm s hs, div_le_iff₀ (hpos s hs)] at h₁
      have h₂ := hout q hp
      have h₃ : R * (1 - (s : ℝ)) ≤ R :=
        mul_le_of_le_one_right hR.le (by linarith [s.2.1])
      linarith
  have hlarge (M : ℝ) (s₀ : I) (p₀ : OnePoint (Torus n × Fibre K)) (hp₀ : p₀ ∈ V)
      (h₀ : F (s₀, p₀) = OnePoint.infty) : ∀ᶠ z : I × V in 𝓝 (s₀, ⟨p₀, hp₀⟩),
        F (z.1, z.2.1) ∉ coeTorus n K '' farTorus n K M := by
    have hfin (z : I × V) (h : ∀ q : Torus n × Fibre K, z.2.1 = q → (z.1 : ℝ) ≠ 1 →
        M < ‖q.2‖ / (1 - (z.1 : ℝ))) : F (z.1, z.2.1) ∉ coeTorus n K '' farTorus n K M := by
      obtain ⟨s, p, hp⟩ := z
      induction p using OnePoint.rec with
      | infty => exact mapsTo_infty_far n K M (mem_singleton _)
      | coe q =>
        change radialPush n K s q ∉ coeTorus n K '' farTorus n K M
        unfold radialPush
        split_ifs with hs
        · exact mapsTo_infty_far n K M (mem_singleton _)
        rintro ⟨q', hq', he⟩
        obtain rfl := OnePoint.coe_injective he
        have h₁ := mem_closedBall_zero_iff.1 hq'.2
        change ‖(1 - (s : ℝ))⁻¹ • q.2‖ ≤ M at h₁
        rw [hnorm s hs] at h₁
        exact (h q rfl hs).not_ge h₁
    induction p₀ using OnePoint.rec with
    | infty =>
      have hU : IsOpen (coeTorus n K '' farTorus n K (max M 0))ᶜ :=
        ((isCompact_farTorus n K _).image (coeTorus n K).continuous).isClosed.isOpen_compl
      have h₁ : ∀ᶠ z : I × V in 𝓝 (s₀, ⟨OnePoint.infty, hp₀⟩),
          z.2.1 ∈ (coeTorus n K '' farTorus n K (max M 0))ᶜ :=
        (hU.preimage (continuous_subtype_val.comp continuous_snd)).mem_nhds
          (mapsTo_infty_far n K _ (mem_singleton _))
      filter_upwards [h₁] with z hz
      refine hfin z fun q hq hs => ?_
      have h₂ : max M 0 < ‖q.2‖ := by
        by_contra h
        exact hz ⟨q, ⟨mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩, hq.symm⟩
      have h₃ : ‖q.2‖ ≤ ‖q.2‖ / (1 - (z.1 : ℝ)) := by
        rw [le_div_iff₀ (hpos _ hs)]
        exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [z.1.2.1])
      exact ((le_max_left M 0).trans_lt h₂).trans_le h₃
    | coe q₀ =>
      have hs₀ : (s₀ : ℝ) = 1 := by
        by_contra hs
        change radialPush n K s₀ q₀ = OnePoint.infty at h₀
        rw [radialPush, ite_eq_right hs] at h₀
        exact OnePoint.coe_ne_infty _ h₀
      have h₁ : ∀ᶠ z : I × V in 𝓝 (s₀, ⟨(q₀ : OnePoint _), hp₀⟩),
          (1 - (z.1 : ℝ)) * (max M 0 + 1) < R := by
        have hc : Continuous fun z : I × V => (1 - (z.1 : ℝ)) * (max M 0 + 1) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const
        refine hc.continuousAt.eventually_lt_const ?_
        change (1 - (s₀ : ℝ)) * (max M 0 + 1) < R
        rw [hs₀, sub_self, zero_mul]
        exact hR
      filter_upwards [h₁] with z hz
      refine hfin z fun q hq hs => ?_
      have h₂ : R < ‖q.2‖ := hout q (hq ▸ z.2.2)
      rw [lt_div_iff₀ (hpos _ hs)]
      have h₃ := mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg (le_max_left M 0) zero_le_one)
        (hpos _ hs).le
      rw [mul_comm M]
      linarith
  have hcont : Continuous fun z : I × V => F (z.1, z.2.1) := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    obtain ⟨s₀, p₀, hp₀⟩ := z₀
    by_cases h₀ : F (s₀, p₀) = OnePoint.infty
    · change Tendsto (fun z : I × V => F (z.1, z.2.1)) _ (𝓝 (F (s₀, p₀)))
      rw [h₀]
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun L hL => ?_
      obtain ⟨M, hM⟩ := ((hL.2.image continuous_snd).isBounded).subset_closedBall 0
      filter_upwards [hlarge M s₀ p₀ hp₀ h₀] with z hz
      generalize F (z.1, z.2.1) = a at hz ⊢
      induction a using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe q =>
        refine Or.inl ⟨q, fun hq => hz ⟨q, ⟨mem_univ _, hM ⟨q, hq, rfl⟩⟩, rfl⟩, rfl⟩
    · induction p₀ using OnePoint.rec with
      | infty => exact absurd rfl h₀
      | coe q₀ =>
        have hs₀ : (s₀ : ℝ) ≠ 1 := fun hs => h₀ (show radialPush n K s₀ q₀ = OnePoint.infty from
          ite_eq_left hs)
        have hi : IsOpenEmbedding (Prod.map (id : I → I)
            ((↑) : Torus n × Fibre K → OnePoint (Torus n × Fibre K))) :=
          IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
        have hF : ContinuousAt F (s₀, (q₀ : OnePoint (Torus n × Fibre K))) := by
          refine (hi.continuousAt_iff (x := (s₀, q₀))).1 ?_
          have h₁ : ContinuousAt (fun w : I × (Torus n × Fibre K) => (1 - (w.1 : ℝ))⁻¹)
              (s₀, q₀) :=
            (continuous_const.sub (continuous_subtype_val.comp
              continuous_fst)).continuousAt.inv₀ (hpos _ hs₀).ne'
          have h₂ : ContinuousAt (fun w : I × (Torus n × Fibre K) => w.2.2) (s₀, q₀) :=
            (continuous_snd.comp continuous_snd).continuousAt
          have h₃ : ContinuousAt (fun w : I × (Torus n × Fibre K) => w.2.1) (s₀, q₀) :=
            (continuous_fst.comp continuous_snd).continuousAt
          have hg : ContinuousAt (fun w : I × (Torus n × Fibre K) =>
              (((w.2.1, (1 - (w.1 : ℝ))⁻¹ • w.2.2) : Torus n × Fibre K) :
                OnePoint (Torus n × Fibre K))) (s₀, q₀) :=
            OnePoint.continuous_coe.continuousAt.comp (h₃.prodMk (h₁.smul h₂))
          refine hg.congr ?_
          have hne : ∀ᶠ w : I × (Torus n × Fibre K) in 𝓝 (s₀, q₀), (w.1 : ℝ) ≠ 1 :=
            (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne hs₀
          filter_upwards [hne] with w hw
          exact (ite_eq_right hw).symm
        exact ContinuousAt.comp (g := F) (f := fun z : I × V => (z.1, z.2.1))
          (x := (s₀, ⟨(q₀ : OnePoint (Torus n × Fibre K)), hp₀⟩)) hF
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨OnePoint.infty, hinf⟩, ⟨⟨⟨fun z => ⟨F (z.1, z.2.1), hmem z.1 z.2⟩,
    hcont.subtype_mk _⟩, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩⟩
  · obtain ⟨p, hp⟩ := p
    change F (0, p) = p
    induction p using OnePoint.rec with
    | infty => rfl
    | coe q =>
      change radialPush n K ((0 : I) : ℝ) q = (q : OnePoint (Torus n × Fibre K))
      rw [radialPush, ite_eq_right (by norm_num), show ((0 : I) : ℝ) = 0 from rfl, sub_zero,
        inv_one, one_smul]
  · obtain ⟨p, hp⟩ := p
    change F (1, p) = OnePoint.infty
    induction p using OnePoint.rec with
    | infty => rfl
    | coe q => exact ite_eq_left rfl

theorem bijective_res_far {R : ℝ} (hR : 0 < R) (N : ℕ) :
    Bijective (relMap (ContinuousMap.id (OnePoint (Torus n × Fibre K)))
      (mapsTo_infty_far n K R) N) := by
  have := contractibleSpace_far n K hR
  have : Unique ({OnePoint.infty} : Set (OnePoint (Torus n × Fibre K))) :=
    Set.uniqueSingleton _
  exact bijective_relMap_id_of_contractible _ N

theorem bijective_coe_far (R : ℝ) (N : ℕ) :
    Bijective (relMap (coeTorus n K) (mapsTo_coe_far n K R) N) := by
  refine bijective_coeTorus n K _ _
    ((isCompact_farTorus n K R).image (coeTorus n K).continuous).isClosed.isOpen_compl ?_
    (mapsTo_infty_far n K R (mem_singleton _)) _ N
  ext q
  exact not_congr OnePoint.coe_injective.mem_set_image

end Torus

end Novikov.WallSurgery.Tori
