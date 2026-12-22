module

public import Novikov.WallSurgery.Odd.DualBeltCocore
public import Novikov.WallSurgery.Normal.Glue

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff RealInnerProductSpace unitInterval

namespace Novikov.WallSurgery.Odd

open _root_.Novikov.SmoothCobordism (HandleSphere CompactManifold AttachingTube HandleAttachment
  openUnitBall handleCollar rimPoint cobordismModel)
open _root_.Novikov.WallSurgery.Normal (liftTo contMDiffAt_liftTo eventually_liftTo)

universe u

variable {k n : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)}
  {T : AttachingTube X (k + 1) (k + 1)} (h : HandleAttachment T Y)

local notation "V" => EuclideanSpace ℝ (Fin (k + 1))

theorem injective_mfderivWithin_of_leftInverse {E₀ H₀ M₀ E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {S : Set M₀} {p : M₀} {Q : M₀ → M₁} {G : M₁ → M₂} {ρ : M₁ → M₀}
    (hG : IsLocalDiffeomorphAt I₁ I₂ ∞ G (Q p)) (hQ : MDifferentiableWithinAt I₀ I₁ Q S p)
    (hρ : MDifferentiableAt I₁ I₀ ρ (Q p)) (e : ∀ᶠ z in 𝓝[S] p, ρ (Q z) = z)
    (hp : ρ (Q p) = p) (hS : UniqueMDiffWithinAt I₀ S p) :
    Injective (mfderivWithin I₀ I₂ (G ∘ Q) S p) := by
  have c := mfderiv_comp_mfderivWithin (I' := I₁) p hρ hQ hS
  have i : mfderivWithin I₀ I₀ (ρ ∘ Q) S p = ContinuousLinearMap.id ℝ (TangentSpace I₀ p) := by
    have e' : ρ ∘ Q =ᶠ[𝓝[S] p] id := e
    rw [e'.mfderivWithin_eq (x := p) hp]
    exact mfderivWithin_id hS
  have iQ : Injective (mfderivWithin I₀ I₁ Q S p) := by
    intro a b hab
    have q : ∀ v : TangentSpace I₀ p, (show E₀ from mfderiv I₁ I₀ ρ (Q p)
        (mfderivWithin I₀ I₁ Q S p v)) = v := fun v =>
      (DFunLike.congr_fun c v).symm.trans (DFunLike.congr_fun i v)
    exact (q a).symm.trans ((congrArg (fun t => (show E₀ from mfderiv I₁ I₀ ρ (Q p) t)) hab).trans
      (q b))
  rw [mfderiv_comp_mfderivWithin (I' := I₁) p (hG.mdifferentiableAt (by simp)) hQ hS]
  exact (hG.mfderivToContinuousLinearEquiv (by simp)).injective.comp iQ

open Classical in
def liftBall (x : V) : openUnitBall (k + 1) :=
  liftTo (openUnitBall (k + 1)) ⟨0, mem_ball_self one_pos⟩ id x

theorem liftBall_val {x : V} (hx : x ∈ openUnitBall (k + 1)) : (liftBall x : V) = x := by
  unfold liftBall liftTo
  exact congrArg Subtype.val (dite_eq_left hx)

theorem contMDiffAt_liftBall {x : V} (hx : x ∈ openUnitBall (k + 1)) :
    ContMDiffAt (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (liftBall (k := k)) x := by
  classical
  exact contMDiffAt_liftTo (openUnitBall (k + 1)) ⟨0, mem_ball_self one_pos⟩ (f := id)
    contMDiffAt_id hx

theorem contMDiffAt_liftBall_fst {p : V × V} (hx : p.1 ∈ openUnitBall (k + 1)) :
    ContMDiffAt 𝓘(ℝ, V × V) (𝓡 (k + 1)) ∞ (fun q : V × V => liftBall q.1) p :=
  (contMDiffAt_liftBall hx).comp p (contDiff_fst.contMDiff.contMDiffAt)

theorem contMDiffAt_liftBall_snd {p : V × V} (hy : p.2 ∈ openUnitBall (k + 1)) :
    ContMDiffAt 𝓘(ℝ, V × V) (𝓡 (k + 1)) ∞ (fun q : V × V => liftBall q.2) p :=
  (contMDiffAt_liftBall hy).comp p (contDiff_snd.contMDiff.contMDiffAt)

theorem cocoreMap_eventually_disc {p : V × V} (hx : p.1 ∈ openUnitBall (k + 1))
    (hy : p.2 ∈ openUnitBall (k + 1)) :
    ∀ᶠ q in 𝓝 p, cocoreMap h q = h.disc (liftBall q.1, liftBall q.2) := by
  have o : IsOpen ((openUnitBall (k + 1) : Set V) ×ˢ (openUnitBall (k + 1) : Set V)) :=
    (openUnitBall (k + 1)).isOpen.prod (openUnitBall (k + 1)).isOpen
  filter_upwards [o.mem_nhds ⟨hx, hy⟩] with q hq
  rw [show q = (q.1, q.2) from rfl, cocoreMap_disc h hq.1 hq.2]
  exact congrArg h.disc (Prod.ext (Subtype.ext (liftBall_val hq.1).symm)
    (Subtype.ext (liftBall_val hq.2).symm))

theorem cocoreMap_eventually_rim {p : V × V} (hx : p.1 ∈ openUnitBall (k + 1))
    (hy : 3 / 4 < ‖p.2‖) :
    ∀ᶠ q in 𝓝[cocoreDomain k] p, cocoreMap h q = h.rim (liftBall q.1, cocorePolar q.2) := by
  have o : IsOpen ((openUnitBall (k + 1) : Set V) ×ˢ {y : V | 3 / 4 < ‖y‖}) :=
    (openUnitBall (k + 1)).isOpen.prod (isOpen_lt continuous_const continuous_norm)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (o.mem_nhds ⟨hx, hy⟩),
    self_mem_nhdsWithin] with q hq hs
  have q1 : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hs.2
  rw [show q = (q.1, q.2) from rfl, cocoreMap_rim h hq.1 (le_of_lt hq.2) q1]
  exact congrArg h.rim (Prod.ext (Subtype.ext (liftBall_val hq.1).symm) rfl)

theorem contMDiffWithinAt_cocorePolar {y : V} (hy : 3 / 4 < ‖y‖) (hb : ‖y‖ ≤ 1) :
    ContMDiffWithinAt 𝓘(ℝ, V) ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)) ∞ (cocorePolar (k := k))
      (closedBall 0 1) y := by
  have y0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1 ?_
  have s : ContMDiffWithinAt 𝓘(ℝ, V) (𝓡 (k + 1 - 1)) ∞ (sphereRetract k) (closedBall 0 1) y :=
    (contMDiffAt_sphereRetract y0).contMDiffWithinAt
  have o : ∀ᶠ z in 𝓝[closedBall (0 : V) 1] y, 3 / 4 < ‖z‖ :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
  have d : ContDiffAt ℝ ∞ (fun z : V => 1 - ‖z‖) y :=
    contDiffAt_const.sub (contDiffAt_norm ℝ y0)
  have m : MapsTo (fun z : V => 1 - ‖z‖) (closedBall 0 1 ∩ {z | 3 / 4 < ‖z‖}) (Icc 0 1) := by
    intro z hz
    have h1 := mem_closedBall_zero_iff.1 hz.1
    have h2 : 3 / 4 < ‖z‖ := hz.2
    exact ⟨by linarith, by linarith⟩
  have pi := contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞) (1 - ‖y‖)
    ⟨by linarith, by linarith⟩
  have t : ContMDiffWithinAt 𝓘(ℝ, V) (𝓡∂ 1) ∞
      (fun z : V => projIcc (0 : ℝ) 1 zero_le_one (1 - ‖z‖))
        (closedBall 0 1 ∩ {z | 3 / 4 < ‖z‖}) y :=
    pi.comp y d.contMDiffAt.contMDiffWithinAt m
  have t' := t.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin o)
  have t'' : ContMDiffWithinAt 𝓘(ℝ, V) (𝓡∂ 1) ∞
      (fun z : V => (cocorePolar (k := k) z).1.2) (closedBall 0 1) y := by
    refine t'.congr_of_eventuallyEq_of_mem ?_ (mem_closedBall_zero_iff.2 hb)
    filter_upwards [o, self_mem_nhdsWithin] with z hz hzb
    have h1 := mem_closedBall_zero_iff.1 hzb
    refine Subtype.ext ?_
    change max 0 (min (1 - ‖z‖) (1 / 4)) = (projIcc (0 : ℝ) 1 zero_le_one (1 - ‖z‖)).1
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith [norm_nonneg z]⟩,
      min_eq_left (by linarith), max_eq_right (by linarith)]
  exact s.prodMk t''

def cocoreRimLift (q : V × V) : openUnitBall (k + 1) × handleCollar (k + 1) :=
  (liftBall q.1, cocorePolar q.2)

theorem contMDiffWithinAt_cocoreRimLift {p : V × V} (hx : p.1 ∈ openUnitBall (k + 1))
    (hy : 3 / 4 < ‖p.2‖) (hb : ‖p.2‖ ≤ 1) :
    ContMDiffWithinAt 𝓘(ℝ, V × V) ((𝓡 (k + 1)).prod ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1))) ∞
      (cocoreRimLift (k := k)) (cocoreDomain k) p := by
  have a : ContMDiffWithinAt 𝓘(ℝ, V × V) (𝓡 (k + 1)) ∞ (fun q : V × V => liftBall q.1)
      (cocoreDomain k) p := (contMDiffAt_liftBall_fst hx).contMDiffWithinAt
  have b : ContMDiffWithinAt 𝓘(ℝ, V × V) ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)) ∞
      (fun q : V × V => cocorePolar q.2) (cocoreDomain k) p :=
    (contMDiffWithinAt_cocorePolar hy hb).comp p
      contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun q hq => hq.2
  exact a.prodMk b

theorem contMDiffOn_cocoreMap : ContMDiffOn 𝓘(ℝ, V × V) (cobordismModel n) ∞ (cocoreMap h)
    (cocoreDomain k) := by
  intro p hp
  have hx : p.1 ∈ openUnitBall (k + 1) := hp.1
  have hb : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp.2
  by_cases c : ‖p.2‖ ≤ 7 / 8
  · have hy : p.2 ∈ openUnitBall (k + 1) := mem_ball_zero_iff.2 (c.trans_lt (by norm_num))
    have s : ContMDiffAt 𝓘(ℝ, V × V) (cobordismModel n) ∞
        (fun q : V × V => h.disc (liftBall q.1, liftBall q.2)) p :=
      (h.disc_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _).comp p
        ((contMDiffAt_liftBall_fst hx).prodMk (contMDiffAt_liftBall_snd hy))
    exact (s.congr_of_eventuallyEq (cocoreMap_eventually_disc h hx hy)).contMDiffWithinAt
  · have hy : 3 / 4 < ‖p.2‖ := by linarith [not_le.1 c]
    have s : ContMDiffWithinAt 𝓘(ℝ, V × V) (cobordismModel n) ∞
        (h.rim ∘ cocoreRimLift) (cocoreDomain k) p :=
      (h.rim_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _).comp_contMDiffWithinAt p
        (contMDiffWithinAt_cocoreRimLift hx hy hb)
    exact s.congr_of_eventuallyEq_of_mem (cocoreMap_eventually_rim h hx hy) hp

theorem contMDiff_rimPoint : ContMDiff ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)) (𝓡 (k + 1)) ∞
    (rimPoint (m := k + 1)) := by
  have : Fact (Module.finrank ℝ V = k + 1 - 1 + 1) :=
    ⟨finrank_euclideanSpace_fin.trans (by omega)⟩
  have t : ContMDiff ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun c : handleCollar (k + 1) => (c.1.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_subtype_val)
  have s : ContMDiff ((𝓡 (k + 1 - 1)).prod (𝓡∂ 1)) (𝓡 (k + 1)) ∞
      (fun c : handleCollar (k + 1) => (c.1.1 : V)) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp contMDiff_subtype_val)
  exact (contMDiff_const.sub t).smul s

end Novikov.WallSurgery.Odd
