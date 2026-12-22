module

public import Novikov.StableSmoothing.TopModOPoint
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Topology.EMetricSpace.Paracompact

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped unitInterval

namespace Novikov.StableSmoothing

variable {D : ℕ} {B C : Type}

section Basic

variable [TopologicalSpace B] [TopologicalSpace C]

theorem eventually_zeroSection_iff {P : B × (Fin D → ℝ) → Prop} :
    (∀ᶠ z in zeroSectionNeighborhoods B (Fin D → ℝ), P z) ↔
      ∀ b : B, ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), P z := by
  refine eventually_nhdsSet_iff_forall.trans ⟨fun h b => h _ ⟨mem_univ _,rfl⟩,fun h z hz => ?_⟩
  obtain ⟨b,v⟩ := z
  have hv : v = 0 := hz.2
  subst hv
  exact h b

def IsGermMap (Ψ : B × (Fin D → ℝ) → (Fin D → ℝ)) : Prop :=
  ∀ b : B, ∃ U ∈ 𝓝 b, ∃ δ > (0:ℝ), ContinuousOn Ψ (U ×ˢ ball 0 δ) ∧
    (∀ q ∈ U, InjOn (fun u => Ψ (q,u)) (ball 0 δ)) ∧ ∀ q ∈ U, Ψ (q,0) = 0

def Represents (g : FiberGerm B (Fin D → ℝ)) (Ψ : B × (Fin D → ℝ) → (Fin D → ℝ)) : Prop :=
  ∃ e : FiberGermRepresentative B (Fin D → ℝ), FiberGerm.mk e = g ∧
    ∀ b : B, ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), e.coordinates z = (z.1,Ψ z)

theorem Represents.eventuallyEq {g : FiberGerm B (Fin D → ℝ)} {Ψ Ψ'} (h : Represents g Ψ)
    (h' : Represents g Ψ') (b : B) : ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), Ψ z = Ψ' z := by
  obtain ⟨e,he,h1⟩ := h
  obtain ⟨e',he',h2⟩ := h'
  have h3 := eventually_zeroSection_iff.mp ((FiberGerm.mk_eq_iff _ _).mp (he.trans he'.symm)) b
  filter_upwards [h1 b,h2 b,h3] with z a1 a2 a3
  exact congrArg Prod.snd (a1.symm.trans (a3.trans a2))

theorem Represents.congr {g g' : FiberGerm B (Fin D → ℝ)} {Ψ Ψ'} (h : Represents g Ψ)
    (h' : Represents g' Ψ') (hΨ : ∀ b : B, ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), Ψ z = Ψ' z) :
    g = g' := by
  obtain ⟨e,rfl,h1⟩ := h
  obtain ⟨e',rfl,h2⟩ := h'
  refine (FiberGerm.mk_eq_iff _ _).mpr (eventually_zeroSection_iff.mpr fun b => ?_)
  filter_upwards [h1 b,h2 b,hΨ b] with z a1 a2 a3
  rw [a1,a2,a3]

theorem Represents.of_eventuallyEq {g : FiberGerm B (Fin D → ℝ)} {Ψ Ψ'} (h : Represents g Ψ)
    (hΨ : ∀ b : B, ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), Ψ z = Ψ' z) : Represents g Ψ' := by
  obtain ⟨e,he,h1⟩ := h
  refine ⟨e,he,fun b => ?_⟩
  filter_upwards [h1 b,hΨ b] with z a1 a2
  rw [a1,a2]

theorem Represents.tendsto {g : FiberGerm B (Fin D → ℝ)} {Ψ} (h : Represents g Ψ) (b : B) :
    Tendsto (fun z => (z.1,Ψ z)) (𝓝 (b,(0 : Fin D → ℝ))) (𝓝 (b,0)) := by
  obtain ⟨e,-,h1⟩ := h
  have hc : Tendsto e.coordinates (𝓝 (b,(0 : Fin D → ℝ))) (𝓝 (b,0)) := by
    have h := e.coordinates.continuousAt (e.zero_mem b)
    rwa [ContinuousAt,e.zero_apply] at h
  exact hc.congr' (h1 b)

theorem Represents.mul {g g' : FiberGerm B (Fin D → ℝ)} {Ψ Ψ'} (h : Represents g Ψ)
    (h' : Represents g' Ψ') : Represents (g * g') fun z => Ψ (z.1,Ψ' z) := by
  have ht := h'.tendsto
  obtain ⟨e,rfl,he⟩ := h
  obtain ⟨e',rfl,he'⟩ := h'
  refine ⟨e * e',rfl,fun b => ?_⟩
  filter_upwards [he' b,(ht b).eventually (he b)] with z h1 h2
  change e.coordinates (e'.coordinates z) = _
  rw [h1]
  exact h2

theorem represents_one : Represents (1 : FiberGerm B (Fin D → ℝ)) fun z => z.2 :=
  ⟨1,rfl,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem Represents.changeBase {g : FiberGerm B (Fin D → ℝ)} {Ψ} (h : Represents g Ψ) (f : C(C,B)) :
    Represents (FiberGerm.changeBase f g) fun z => Ψ (f z.1,z.2) := by
  obtain ⟨e,rfl,he⟩ := h
  refine ⟨FiberGermRepresentative.changeBase f e,rfl,fun c => ?_⟩
  have hc : Tendsto (fun z : C × (Fin D → ℝ) => (f z.1,z.2)) (𝓝 (c,0)) (𝓝 (f c,0)) :=
    ((f.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (c,0)
  filter_upwards [hc.eventually (he (f c))] with z hz
  change (z.1,(e.coordinates (f z.1,z.2)).2) = _
  rw [hz]

theorem exists_isGermMap_represents (g : FiberGerm B (Fin D → ℝ)) :
    ∃ Ψ, IsGermMap Ψ ∧ Represents g Ψ := by
  induction g using Quotient.inductionOn with | _ e =>
  refine ⟨fun z => (e.coordinates z).2,fun b => ?_,e,rfl,fun b => ?_⟩
  · obtain ⟨U,hU,V,hV,hUV⟩ :=
      mem_nhds_prod_iff.mp (e.coordinates.open_source.mem_nhds (e.zero_mem b))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    have hs : U ×ˢ ball 0 δ ⊆ e.coordinates.source := (prod_mono subset_rfl hball).trans hUV
    refine ⟨U,hU,δ,hδ,continuous_snd.comp_continuousOn (e.coordinates.continuousOn.mono hs),
      fun q hq u hu v hv h => ?_,fun q _ => ?_⟩
    · have h1 : e.coordinates (q,u) = e.coordinates (q,v) := by
        refine Prod.ext ?_ h
        rw [e.projection_eq _ (hs ⟨hq,hu⟩),e.projection_eq _ (hs ⟨hq,hv⟩)]
      exact (Prod.ext_iff.mp (e.coordinates.injOn (hs ⟨hq,hu⟩) (hs ⟨hq,hv⟩) h1)).2
    · change (e.coordinates (q,0)).2 = 0
      rw [e.zero_apply]
  · filter_upwards [e.coordinates.open_source.mem_nhds (e.zero_mem b)] with z hz
    exact Prod.ext (e.projection_eq z hz) rfl

theorem exists_orthGerm (A : C(B, Matrix (Fin D) (Fin D) ℝ))
    (hA : ∀ p, A p ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    ∃ a ∈ orthGerms B D, Represents a fun z => A z.1 *ᵥ z.2 :=
  ⟨_,⟨matrixFiberHomeomorphism A hA,rfl⟩,_,rfl,fun _ => Eventually.of_forall fun _ => rfl⟩

theorem mem_orthGerms_iff_represents (g : FiberGerm B (Fin D → ℝ)) :
    g ∈ orthGerms B D ↔ ∃ A : C(B, Matrix (Fin D) (Fin D) ℝ),
      (∀ p, A p ∈ Matrix.orthogonalGroup (Fin D) ℝ) ∧ Represents g fun z => A z.1 *ᵥ z.2 := by
  refine ⟨fun h => ?_,fun ⟨A,hA,h⟩ => ?_⟩
  · induction g using Quotient.inductionOn with | _ e =>
    obtain ⟨A,hA,h1⟩ := (mem_orthGerms_iff e).mp h
    exact ⟨A,hA,e,rfl,fun b => eventually_zeroSection_iff.mp h1 b⟩
  · obtain ⟨a,ha,h'⟩ := exists_orthGerm A hA
    rwa [h.congr h' fun _ => Eventually.of_forall fun _ => rfl]

theorem eq_of_mulVec_eventually {X Y : Matrix (Fin D) (Fin D) ℝ}
    (h : ∀ᶠ u in 𝓝 (0 : Fin D → ℝ), X *ᵥ u = Y *ᵥ u) : X = Y := by
  refine Matrix.ext fun i j => ?_
  have hc : Tendsto (fun s : ℝ => s • (Pi.single j 1 : Fin D → ℝ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun s : ℝ => s • (Pi.single j 1 : Fin D → ℝ) :=
      continuous_id.smul continuous_const
    exact h.tendsto' 0 0 (zero_smul ℝ _)
  obtain ⟨s,hs,hs0⟩ := (((hc.eventually h).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := ({0}ᶜ : Set ℝ)))).exists
  have h1 := congrFun hs i
  simp only [mulVec_smul,mulVec_single_one,Pi.smul_apply,smul_eq_mul] at h1
  exact mul_left_cancel₀ hs0 h1

theorem IsGermMap.comp_base {Ψ : B × (Fin D → ℝ) → (Fin D → ℝ)} (h : IsGermMap Ψ) (f : C(C,B)) :
    IsGermMap fun z : C × (Fin D → ℝ) => Ψ (f z.1,z.2) := by
  intro c
  obtain ⟨U,hU,δ,hδ,hc,hi,h0⟩ := h (f c)
  refine ⟨f ⁻¹' U,f.continuous.continuousAt.preimage_mem_nhds hU,δ,hδ,?_,
    fun q hq => hi (f q) hq,fun q hq => h0 (f q) hq⟩
  exact hc.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun z hz => ⟨hz.1,hz.2⟩

theorem IsGermMap.glue {Ψ₁ Ψ₂ : B × (Fin D → ℝ) → (Fin D → ℝ)} (h₁ : IsGermMap Ψ₁)
    (h₂ : IsGermMap Ψ₂) (c : C(B,ℝ)) (a : ℝ)
    (h : ∀ b, c b = a → ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), c z.1 = a → Ψ₁ z = Ψ₂ z) :
    IsGermMap fun z => if c z.1 ≤ a then Ψ₁ z else Ψ₂ z := by
  intro b
  rcases lt_trichotomy (c b) a with hb | hb | hb
  · obtain ⟨U,hU,δ,hδ,hc,hi,h0⟩ := h₁ b
    refine ⟨U ∩ {q | c q < a},inter_mem hU ((isOpen_lt c.continuous continuous_const).mem_nhds hb),
      δ,hδ,?_,fun q hq => ?_,fun q hq => ?_⟩
    · exact (hc.mono (prod_mono inter_subset_left subset_rfl)).congr
        fun z hz => ite_eq_left (le_of_lt hz.1.2)
    · have e : (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) = fun u => Ψ₁ (q,u) :=
        funext fun u => ite_eq_left (le_of_lt hq.2)
      change InjOn (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) _
      rw [e]
      exact hi q hq.1
    · change (if c q ≤ a then _ else _) = 0
      rw [ite_eq_left (le_of_lt hq.2)]
      exact h0 q hq.1
  · obtain ⟨U,hU,δ,hδ,hc,hi,h0⟩ := h₁ b
    obtain ⟨U',hU',δ',hδ',hc',hi',h0'⟩ := h₂ b
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (h b hb)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hW
    set r := min δ (min δ' ε) with hr
    have hr0 : 0 < r := lt_min hδ (lt_min hδ' hε)
    have s1 : ball (0 : Fin D → ℝ) r ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
    have s2 : ball (0 : Fin D → ℝ) r ⊆ ball 0 δ' :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
    have s3 : ball (0 : Fin D → ℝ) r ⊆ ball 0 ε :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
    have agree : ∀ q ∈ V, c q = a → ∀ u ∈ ball (0 : Fin D → ℝ) r, Ψ₁ (q,u) = Ψ₂ (q,u) :=
      fun q hq hc u hu => hVW (show (q,u) ∈ V ×ˢ W from ⟨hq,hball (s3 hu)⟩) hc
    refine ⟨U ∩ U' ∩ V,inter_mem (inter_mem hU hU') hV,r,hr0,?_,fun q hq => ?_,fun q hq => ?_⟩
    · refine ContinuousOn.if (fun z hz => ?_) ?_ ?_
      · have hz' : c z.1 = a :=
          frontier_le_subset_eq (c.continuous.comp continuous_fst) continuous_const hz.2
        exact agree z.1 hz.1.1.2 hz' z.2 hz.1.2
      · exact hc.mono fun z hz => ⟨hz.1.1.1.1,s1 hz.1.2⟩
      · exact hc'.mono fun z hz => ⟨hz.1.1.1.2,s2 hz.1.2⟩
    · change InjOn (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) _
      by_cases hq' : c q ≤ a
      · have e : (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) = fun u => Ψ₁ (q,u) :=
          funext fun u => ite_eq_left hq'
        rw [e]
        exact (hi q hq.1.1).mono s1
      · have e : (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) = fun u => Ψ₂ (q,u) :=
          funext fun u => ite_eq_right hq'
        rw [e]
        exact (hi' q hq.1.2).mono s2
    · change (if c q ≤ a then _ else _) = 0
      split_ifs
      exacts [h0 q hq.1.1,h0' q hq.1.2]
  · obtain ⟨U,hU,δ,hδ,hc,hi,h0⟩ := h₂ b
    refine ⟨U ∩ {q | a < c q},inter_mem hU ((isOpen_lt continuous_const c.continuous).mem_nhds hb),
      δ,hδ,?_,fun q hq => ?_,fun q hq => ?_⟩
    · exact (hc.mono (prod_mono inter_subset_left subset_rfl)).congr
        fun z hz => ite_eq_right (not_le.mpr hz.1.2)
    · have e : (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) = fun u => Ψ₂ (q,u) :=
        funext fun u => ite_eq_right (not_le.mpr hq.2)
      change InjOn (fun u => if c q ≤ a then Ψ₁ (q,u) else Ψ₂ (q,u)) _
      rw [e]
      exact hi q hq.1
    · change (if c q ≤ a then _ else _) = 0
      rw [ite_eq_right (not_le.mpr hq.2)]
      exact h0 q hq.1

end Basic

def shrinkProfile (r s : ℝ) : ℝ := min s (r/2) + r/2 - r^2 / (4 * max s (r/2))

theorem shrinkProfile_of_le {r s : ℝ} (hr : 0 < r) (h : s ≤ r/2) : shrinkProfile r s = s := by
  rw [shrinkProfile,min_eq_left h,max_eq_right h]
  have := hr.ne'
  field_simp
  ring

theorem shrinkProfile_lt {r : ℝ} (hr : 0 < r) (s : ℝ) : shrinkProfile r s < r := by
  have h1 : min s (r/2) ≤ r/2 := min_le_right _ _
  have h2 : 0 < r^2 / (4 * max s (r/2)) := by
    have : 0 < max s (r/2) := lt_of_lt_of_le (half_pos hr) (le_max_right _ _)
    positivity
  unfold shrinkProfile
  linarith

theorem strictMono_shrinkProfile {r s s' : ℝ} (hr : 0 < r) (h : s < s') :
    shrinkProfile r s < shrinkProfile r s' := by
  have hm : 0 < max s (r/2) := lt_of_lt_of_le (half_pos hr) (le_max_right _ _)
  have hle : max s (r/2) ≤ max s' (r/2) := max_le_max h.le le_rfl
  have h1 : r^2 / (4 * max s' (r/2)) ≤ r^2 / (4 * max s (r/2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : min s (r/2) ≤ min s' (r/2) := min_le_min h.le le_rfl
  unfold shrinkProfile
  by_cases hs : s < r/2
  · have : min s (r/2) < min s' (r/2) := by
      rw [min_eq_left hs.le]
      exact lt_min h hs
    linarith
  · have hs' : r/2 ≤ s := not_lt.mp hs
    have : max s (r/2) < max s' (r/2) := by
      rw [max_eq_left hs',max_eq_left (hs'.trans h.le)]
      exact h
    have h3 : r^2 / (4 * max s' (r/2)) < r^2 / (4 * max s (r/2)) :=
      div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    linarith

def shrinkBall (r : ℝ) (u : Fin D → ℝ) : Fin D → ℝ := Kister.radial (shrinkProfile r) u

theorem shrinkProfile_zero {r : ℝ} (hr : 0 < r) : shrinkProfile r 0 = 0 :=
  shrinkProfile_of_le hr (half_pos hr).le

theorem shrinkProfile_nonneg {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : 0 ≤ shrinkProfile r s := by
  rcases hs.lt_or_eq with h | rfl
  · exact ((shrinkProfile_zero hr).symm.le.trans_lt (strictMono_shrinkProfile hr h)).le
  · exact (shrinkProfile_zero hr).ge

theorem shrinkBall_of_le {r : ℝ} (hr : 0 < r) {u : Fin D → ℝ} (h : ‖u‖ ≤ r/2) :
    shrinkBall r u = u :=
  Kister.radial_of_eq (shrinkProfile_of_le hr h)

theorem shrinkBall_zero (r : ℝ) : shrinkBall r (0 : Fin D → ℝ) = 0 := by
  simp [shrinkBall,Kister.radial]

theorem shrinkBall_mem {r : ℝ} (hr : 0 < r) (u : Fin D → ℝ) : shrinkBall r u ∈ ball 0 r := by
  rw [mem_ball_zero_iff,shrinkBall,Kister.norm_radial (shrinkProfile_zero hr)
    (fun _ => shrinkProfile_nonneg hr)]
  exact shrinkProfile_lt hr _

theorem injective_shrinkBall {r : ℝ} (hr : 0 < r) : Injective (shrinkBall (D := D) r) :=
  Kister.injective_radial (shrinkProfile_zero hr) fun _ _ _ h => strictMono_shrinkProfile hr h

theorem continuous_shrinkBall {Q : Type*} [TopologicalSpace Q] {r : Q → ℝ} {u : Q → Fin D → ℝ}
    (hr : Continuous r) (h0 : ∀ q, 0 < r q) (hu : Continuous u) :
    Continuous fun q => shrinkBall (r q) (u q) := by
  refine Kister.continuous_radial (ρ := fun q => shrinkProfile (r q)) ?_
    (fun q => shrinkProfile_zero (h0 q)) hu
  have h1 : Continuous fun w : Q × ℝ => r w.1 := hr.comp continuous_fst
  have h2 : Continuous fun w : Q × ℝ => max w.2 (r w.1 / 2) :=
    continuous_snd.max (h1.div_const 2)
  refine ((continuous_snd.min (h1.div_const 2)).add (h1.div_const 2)).sub
    ((h1.pow 2).div (continuous_const.mul h2) fun w => ?_)
  have : 0 < max w.2 (r w.1 / 2) := lt_of_lt_of_le (half_pos (h0 w.1)) (le_max_right _ _)
  positivity

section Metric

variable [MetricSpace B]

theorem exists_germFamily {Ψ : B × (Fin D → ℝ) → (Fin D → ℝ)} (h : IsGermMap Ψ) :
    ∃ F : Kister.Family D B, ∀ b : B, ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), F z.1 z.2 = Ψ z := by
  let Good (b : B) (r : ℝ) : Prop := ∃ U ∈ 𝓝 b, ContinuousOn Ψ (U ×ˢ ball 0 r) ∧
    (∀ q ∈ U, InjOn (fun u => Ψ (q,u)) (ball 0 r)) ∧ ∀ q ∈ U, Ψ (q,0) = 0
  have hmono {b : B} {r r' : ℝ} (hr : Good b r) (h' : r' ≤ r) : Good b r' := by
    obtain ⟨U,hU,hc,hi,h0⟩ := hr
    exact ⟨U,hU,hc.mono (prod_mono subset_rfl (ball_subset_ball h')),
      fun q hq => (hi q hq).mono (ball_subset_ball h'),h0⟩
  let t (b : B) : Set ℝ := {r | 0 < r ∧ Good b r}
  have ht (b : B) : Convex ℝ (t b) := by
    refine Set.OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
    exact ⟨lt_of_lt_of_le hx.1 hz.1,hmono hy.2 hz.2⟩
  have hl (b : B) : ∃ c : ℝ, ∀ᶠ y in 𝓝 b, c ∈ t y := by
    obtain ⟨U,hU,δ,hδ,hc,hi,h0⟩ := h b
    refine ⟨δ,?_⟩
    filter_upwards [interior_mem_nhds.mpr hU] with y hy
    exact ⟨hδ,U,mem_interior_iff_mem_nhds.mp hy,hc,hi,h0⟩
  obtain ⟨r,hr⟩ := exists_continuous_forall_mem_convex_of_local_const ht hl
  have hr0 (b : B) : 0 < r b := (hr b).1
  have hinner : Continuous fun z : B × (Fin D → ℝ) => (z.1,shrinkBall (r z.1) z.2) :=
    continuous_fst.prodMk (continuous_shrinkBall (r.continuous.comp continuous_fst)
      (fun z => hr0 z.1) continuous_snd)
  refine ⟨⟨fun b u => Ψ (b,shrinkBall (r b) u),?_,fun b u v e => ?_,fun b => ?_⟩,fun b => ?_⟩
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    obtain ⟨U,hU,hc,-,-⟩ := (hr z.1).2
    have hat : ContinuousAt Ψ (z.1,shrinkBall (r z.1) z.2) :=
      hc.continuousAt (prod_mem_nhds hU
        (isOpen_ball.mem_nhds (shrinkBall_mem (hr0 _) _)))
    exact hat.comp (f := fun z : B × (Fin D → ℝ) => (z.1,shrinkBall (r z.1) z.2))
      hinner.continuousAt
  · obtain ⟨U,hU,-,hi,-⟩ := (hr b).2
    exact injective_shrinkBall (hr0 b)
      (hi b (mem_of_mem_nhds hU) (shrinkBall_mem (hr0 _) _) (shrinkBall_mem (hr0 _) _) e)
  · obtain ⟨U,hU,-,-,h0⟩ := (hr b).2
    rw [shrinkBall_zero]
    exact h0 b (mem_of_mem_nhds hU)
  · have hc : Continuous fun z : B × (Fin D → ℝ) => r z.1 / 2 - ‖z.2‖ :=
      ((r.continuous.comp continuous_fst).div_const 2).sub continuous_snd.norm
    have h0 : 0 < r b / 2 - ‖(0 : Fin D → ℝ)‖ := by
      rw [norm_zero,sub_zero]
      exact half_pos (hr0 b)
    filter_upwards [hc.continuousAt.eventually (isOpen_Ioi.mem_nhds h0)] with z hz
    rw [shrinkBall_of_le (hr0 _) (sub_pos.mp hz).le]

theorem exists_represents {Ψ : B × (Fin D → ℝ) → (Fin D → ℝ)} (h : IsGermMap Ψ) :
    ∃ g : FiberGerm B (Fin D → ℝ), Represents g Ψ := by
  obtain ⟨F,hF⟩ := exists_germFamily h
  refine ⟨_,familyGerm F,rfl,fun b => ?_⟩
  filter_upwards [hF b] with z hz
  exact Prod.ext rfl hz

end Metric

def atTime [TopologicalSpace B] (t : I) : C(B,I × B) :=
  ⟨fun b => (t,b),continuous_const.prodMk continuous_id⟩

def sideMap [TopologicalSpace B] (S : Set B) : C(I × S,I × B) :=
  ⟨fun z => (z.1,z.2.1),continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩

def GermDeformable [TopologicalSpace B] (S : Set B) (g₀ g₁ : FiberGerm B (Fin D → ℝ)) : Prop :=
  ∃ H : FiberGerm (I × B) (Fin D → ℝ), FiberGerm.changeBase (atTime 0) H = g₀ ∧
    FiberGerm.changeBase (atTime 1) H = g₁ ∧
    FiberGerm.changeBase (sideMap S) H ∈ orthGerms (I × S) D

section Deformation

variable [MetricSpace B] {S : Set B} {g₀ g₁ g₂ : FiberGerm B (Fin D → ℝ)}

theorem germDeformable_of_germMap {Ψ : (I × B) × (Fin D → ℝ) → (Fin D → ℝ)} (hΨ : IsGermMap Ψ)
    (h₀ : Represents g₀ fun z => Ψ ((0,z.1),z.2)) (h₁ : Represents g₁ fun z => Ψ ((1,z.1),z.2))
    (A : C(I × S, Matrix (Fin D) (Fin D) ℝ)) (hA : ∀ p, A p ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (hs : ∀ s : I × S, ∀ᶠ z in 𝓝 (s,(0 : Fin D → ℝ)), Ψ ((z.1.1,z.1.2.1),z.2) = A z.1 *ᵥ z.2) :
    GermDeformable S g₀ g₁ := by
  obtain ⟨H,hH⟩ := exists_represents hΨ
  refine ⟨H,(hH.changeBase (atTime 0)).congr h₀ fun _ => Eventually.of_forall fun _ => rfl,
    (hH.changeBase (atTime 1)).congr h₁ fun _ => Eventually.of_forall fun _ => rfl,?_⟩
  exact (mem_orthGerms_iff_represents _).mpr
    ⟨A,hA,(hH.changeBase (sideMap S)).of_eventuallyEq hs⟩

theorem GermDeformable.refl (g : FiberGerm B (Fin D → ℝ))
    (h : FiberGerm.changeBase (⟨Subtype.val,continuous_subtype_val⟩ : C(S,B)) g ∈ orthGerms S D) :
    GermDeformable S g g := by
  let p : C(I × B,B) := ContinuousMap.snd
  have key (t : I) : FiberGerm.changeBase (atTime t) (FiberGerm.changeBase p g) = g := by
    change ((FiberGerm.changeBase (atTime t)).comp (FiberGerm.changeBase p)) g = g
    rw [←FiberGerm.changeBase_comp,show p.comp (atTime t) = ContinuousMap.id B from rfl,
      FiberGerm.changeBase_id]
    rfl
  refine ⟨FiberGerm.changeBase p g,key 0,key 1,?_⟩
  let q : C(I × S,S) := ContinuousMap.snd
  have e : p.comp (sideMap S) =
      (⟨Subtype.val,continuous_subtype_val⟩ : C(S,B)).comp q := rfl
  change ((FiberGerm.changeBase (sideMap S)).comp (FiberGerm.changeBase p)) g ∈ _
  rw [←FiberGerm.changeBase_comp,e,FiberGerm.changeBase_comp]
  exact changeBase_mem_orthGerms q h

theorem GermDeformable.symm (h : GermDeformable S g₀ g₁) : GermDeformable S g₁ g₀ := by
  obtain ⟨H,h0,h1,hs⟩ := h
  let r : C(I × B,I × B) := ⟨fun z => (unitInterval.symm z.1,z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  let r' : C(I × S,I × S) := ⟨fun z => (unitInterval.symm z.1,z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  have comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(Y,X)) (g : C(Z,Y)) (x : FiberGerm X (Fin D → ℝ)) :
      FiberGerm.changeBase g (FiberGerm.changeBase f x) = FiberGerm.changeBase (f.comp g) x := by
    rw [FiberGerm.changeBase_comp]
    rfl
  refine ⟨FiberGerm.changeBase r H,?_,?_,?_⟩
  · rw [comp,show r.comp (atTime 0) = atTime 1 from ContinuousMap.ext fun b =>
      Prod.ext unitInterval.symm_zero rfl]
    exact h1
  · rw [comp,show r.comp (atTime 1) = atTime 0 from ContinuousMap.ext fun b =>
      Prod.ext unitInterval.symm_one rfl]
    exact h0
  · rw [comp,show r.comp (sideMap S) = (sideMap S).comp r' from rfl,←comp]
    exact changeBase_mem_orthGerms r' hs

theorem GermDeformable.mul_right (h : GermDeformable S g₀ g₁) {a : FiberGerm B (Fin D → ℝ)}
    (ha : a ∈ orthGerms B D) : GermDeformable S (g₀ * a) (g₁ * a) := by
  obtain ⟨H,h0,h1,hs⟩ := h
  let p : C(I × B,B) := ContinuousMap.snd
  have key (t : I) : FiberGerm.changeBase (atTime t) (FiberGerm.changeBase p a) = a := by
    change ((FiberGerm.changeBase (atTime t)).comp (FiberGerm.changeBase p)) a = a
    rw [←FiberGerm.changeBase_comp,show p.comp (atTime t) = ContinuousMap.id B from rfl,
      FiberGerm.changeBase_id]
    rfl
  refine ⟨H * FiberGerm.changeBase p a,by rw [map_mul,h0,key],by rw [map_mul,h1,key],?_⟩
  rw [map_mul]
  refine mul_mem hs ?_
  exact changeBase_mem_orthGerms (sideMap S) (changeBase_mem_orthGerms p ha)

theorem GermDeformable.mul_left (h : GermDeformable S g₀ g₁) {a : FiberGerm B (Fin D → ℝ)}
    (ha : a ∈ orthGerms B D) : GermDeformable S (a * g₀) (a * g₁) := by
  obtain ⟨H,h0,h1,hs⟩ := h
  let p : C(I × B,B) := ContinuousMap.snd
  have key (t : I) : FiberGerm.changeBase (atTime t) (FiberGerm.changeBase p a) = a := by
    change ((FiberGerm.changeBase (atTime t)).comp (FiberGerm.changeBase p)) a = a
    rw [←FiberGerm.changeBase_comp,show p.comp (atTime t) = ContinuousMap.id B from rfl,
      FiberGerm.changeBase_id]
    rfl
  refine ⟨FiberGerm.changeBase p a * H,by rw [map_mul,h0,key],by rw [map_mul,h1,key],?_⟩
  rw [map_mul]
  refine mul_mem ?_ hs
  exact changeBase_mem_orthGerms (sideMap S) (changeBase_mem_orthGerms p ha)

theorem GermDeformable.trans (h : GermDeformable S g₀ g₁) (h' : GermDeformable S g₁ g₂) :
    GermDeformable S g₀ g₂ := by
  obtain ⟨H,h0,h1,hs⟩ := h
  obtain ⟨H',h0',h1',hs'⟩ := h'
  obtain ⟨Ψ,hΨ,hr⟩ := exists_isGermMap_represents H
  obtain ⟨Ψ',hΨ',hr'⟩ := exists_isGermMap_represents H'
  let τ : C(I × B,I × B) := ⟨fun z => (projIcc 0 1 zero_le_one (2 * (z.1:ℝ)),z.2),
    (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd⟩
  let τ' : C(I × B,I × B) := ⟨fun z => (projIcc 0 1 zero_le_one (2 * (z.1:ℝ) - 1),z.2),
    (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd⟩
  let c : C(I × B,ℝ) := ⟨fun z => z.1,continuous_subtype_val.comp continuous_fst⟩
  have hτ (t : I) (b : B) (ht : (t:ℝ) = 1/2) : τ (t,b) = (1,b) := by
    refine Prod.ext ?_ rfl
    change projIcc 0 1 zero_le_one (2 * (t:ℝ)) = 1
    rw [ht]
    norm_num [projIcc_of_right_le]
  have hτ' (t : I) (b : B) (ht : (t:ℝ) = 1/2) : τ' (t,b) = (0,b) := by
    refine Prod.ext ?_ rfl
    change projIcc 0 1 zero_le_one (2 * (t:ℝ) - 1) = 0
    rw [ht]
    norm_num [projIcc_of_le_left]
  have agree (b : B) : ∀ᶠ z in 𝓝 (b,(0 : Fin D → ℝ)), Ψ ((1,z.1),z.2) = Ψ' ((0,z.1),z.2) := by
    have a := hr.changeBase (atTime 1)
    have a' := hr'.changeBase (atTime 0)
    rw [h1] at a
    rw [h0'] at a'
    exact a.eventuallyEq a' b
  let Φ : (I × B) × (Fin D → ℝ) → (Fin D → ℝ) :=
    fun z => if c z.1 ≤ 1/2 then Ψ (τ z.1,z.2) else Ψ' (τ' z.1,z.2)
  have hΦ : IsGermMap Φ := by
    refine IsGermMap.glue (hΨ.comp_base τ) (hΨ'.comp_base τ') c (1/2) fun w hw => ?_
    obtain ⟨t,b⟩ := w
    have hm : Tendsto (fun z : (I × B) × (Fin D → ℝ) => (z.1.2,z.2)) (𝓝 ((t,b),0)) (𝓝 (b,0)) :=
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).tendsto ((t,b),0)
    filter_upwards [hm.eventually (agree b)] with z hz hcz
    rw [hτ z.1.1 z.1.2 hcz,hτ' z.1.1 z.1.2 hcz]
    exact hz
  have A0 : Represents g₀ fun z => Φ ((0,z.1),z.2) := by
    have a := hr.changeBase (atTime 0)
    rw [h0] at a
    refine a.of_eventuallyEq fun b => Eventually.of_forall fun z => ?_
    have e : τ (0,z.1) = (0,z.1) := by
      refine Prod.ext ?_ rfl
      change projIcc 0 1 zero_le_one (2 * (0:ℝ)) = 0
      norm_num [projIcc_of_le_left]
    have hc : c (0,z.1) ≤ 1/2 := by
      change (0:ℝ) ≤ 1/2
      norm_num
    change Ψ ((0,z.1),z.2) = if c (0,z.1) ≤ 1/2 then _ else _
    rw [ite_eq_left hc,e]
  have A1 : Represents g₂ fun z => Φ ((1,z.1),z.2) := by
    have a := hr'.changeBase (atTime 1)
    rw [h1'] at a
    refine a.of_eventuallyEq fun b => Eventually.of_forall fun z => ?_
    have e : τ' (1,z.1) = (1,z.1) := by
      refine Prod.ext ?_ rfl
      change projIcc 0 1 zero_le_one (2 * (1:ℝ) - 1) = 1
      norm_num [projIcc_of_right_le]
    have hc : ¬c (1,z.1) ≤ 1/2 := by
      change ¬(1:ℝ) ≤ 1/2
      norm_num
    change Ψ' ((1,z.1),z.2) = if c (1,z.1) ≤ 1/2 then _ else _
    rw [ite_eq_right hc,e]
  obtain ⟨M,hM,rM⟩ := (mem_orthGerms_iff_represents _).mp hs
  obtain ⟨M',hM',rM'⟩ := (mem_orthGerms_iff_represents _).mp hs'
  have eM : ∀ s : I × S, ∀ᶠ z in 𝓝 (s,(0 : Fin D → ℝ)),
      Ψ ((z.1.1,z.1.2.1),z.2) = M z.1 *ᵥ z.2 :=
    fun s => (hr.changeBase (sideMap S)).eventuallyEq rM s
  have eM' : ∀ s : I × S, ∀ᶠ z in 𝓝 (s,(0 : Fin D → ℝ)),
      Ψ' ((z.1.1,z.1.2.1),z.2) = M' z.1 *ᵥ z.2 :=
    fun s => (hr'.changeBase (sideMap S)).eventuallyEq rM' s
  have junction (s : S) : M (1,s) = M' (0,s) := by
    refine eq_of_mulVec_eventually ?_
    have k0 : Tendsto (fun u : Fin D → ℝ => ((s:B),u)) (𝓝 0) (𝓝 ((s:B),0)) :=
      (Continuous.prodMk_right (s:B)).tendsto 0
    have k1 : Tendsto (fun u : Fin D → ℝ => (((1:I),s),u)) (𝓝 0) (𝓝 (((1:I),s),0)) :=
      (Continuous.prodMk_right ((1:I),s)).tendsto 0
    have k2 : Tendsto (fun u : Fin D → ℝ => (((0:I),s),u)) (𝓝 0) (𝓝 (((0:I),s),0)) :=
      (Continuous.prodMk_right ((0:I),s)).tendsto 0
    filter_upwards [k0.eventually (agree s),k1.eventually (eM (1,s)),k2.eventually (eM' (0,s))]
      with u a b c
    exact b.symm.trans (a.trans c)
  let w1 : C(I × S,I × S) := ⟨fun z => (projIcc 0 1 zero_le_one (2 * (z.1:ℝ)),z.2),
    (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd⟩
  let w2 : C(I × S,I × S) := ⟨fun z => (projIcc 0 1 zero_le_one (2 * (z.1:ℝ) - 1),z.2),
    (continuous_projIcc.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk continuous_snd⟩
  have hc : Continuous fun z : I × S => (z.1:ℝ) := continuous_subtype_val.comp continuous_fst
  let N : C(I × S, Matrix (Fin D) (Fin D) ℝ) :=
    ⟨fun z => if (z.1:ℝ) ≤ 1/2 then M (w1 z) else M' (w2 z),
      Continuous.if_le (M.continuous.comp w1.continuous) (M'.continuous.comp w2.continuous) hc
        continuous_const fun z hz => by
          have e1 : w1 z = (1,z.2) := by
            refine Prod.ext ?_ rfl
            change projIcc 0 1 zero_le_one (2 * (z.1:ℝ)) = 1
            rw [hz]
            norm_num [projIcc_of_right_le]
          have e2 : w2 z = (0,z.2) := by
            refine Prod.ext ?_ rfl
            change projIcc 0 1 zero_le_one (2 * (z.1:ℝ) - 1) = 0
            rw [hz]
            norm_num [projIcc_of_le_left]
          rw [e1,e2,junction]⟩
  have hN (p : I × S) : N p ∈ Matrix.orthogonalGroup (Fin D) ℝ := by
    change (if (p.1:ℝ) ≤ 1/2 then M (w1 p) else M' (w2 p)) ∈ _
    split_ifs
    exacts [hM _,hM' _]
  refine germDeformable_of_germMap hΦ A0 A1 N hN fun s => ?_
  have m1 : Tendsto (fun z : (I × S) × (Fin D → ℝ) => (w1 z.1,z.2)) (𝓝 (s,0)) (𝓝 (w1 s,0)) :=
    ((w1.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (s,0)
  have m2 : Tendsto (fun z : (I × S) × (Fin D → ℝ) => (w2 z.1,z.2)) (𝓝 (s,0)) (𝓝 (w2 s,0)) :=
    ((w2.continuous.comp continuous_fst).prodMk continuous_snd).tendsto (s,0)
  filter_upwards [m1.eventually (eM (w1 s)),m2.eventually (eM' (w2 s))] with z a b
  change (if (z.1.1:ℝ) ≤ 1/2 then Ψ (τ (z.1.1,z.1.2.1),z.2) else Ψ' (τ' (z.1.1,z.1.2.1),z.2)) =
    (if (z.1.1:ℝ) ≤ 1/2 then M (w1 z.1) else M' (w2 z.1)) *ᵥ z.2
  split_ifs
  exacts [a,b]

end Deformation

end Novikov.StableSmoothing
