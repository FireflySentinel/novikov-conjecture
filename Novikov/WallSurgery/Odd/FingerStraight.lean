module

public import Novikov.WallSurgery.Odd.FingerStraightCompat
public import Novikov.WallSurgery.Odd.FingerStraightDrag
public import Novikov.WallSurgery.Odd.FingerStraightMove

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology MulOpposite
open Novikov.SmoothCobordism (HandleSphere CompactManifold)
open Novikov.SmoothCobordism.Slide
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "w" => (1 : π →* ℤˣ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def fingerTransition (m : F₁ ≃L[ℝ] ℝ × F₂) (ℓ : (F₂ × ℝ) ≃L[ℝ] F₁) : (F₂ × F₁) →ₗ[ℝ] F₂ × F₁ :=
  (LinearMap.snd ℝ ℝ F₂ ∘ₗ m.toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ F₂ F₁).prod
    (ℓ.toLinearEquiv.toLinearMap ∘ₗ (LinearMap.fst ℝ F₂ F₁).prod
      (LinearMap.fst ℝ ℝ F₂ ∘ₗ m.toLinearEquiv.toLinearMap ∘ₗ LinearMap.snd ℝ F₂ F₁))

theorem exists_finger_straighten [T2Space Y] [Finite ι] (hk : 2 ≤ k)
    (P : DegreeOneNormalMap.{u} w U A ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (i j : ι) (a : π)
    (m : F₁ ≃L[ℝ] ℝ × F₂) (ℓ : (F₂ × ℝ) ≃L[ℝ] F₁)
    (hm : LinearMap.det (fingerTransition m ℓ) < 0) :
    ∃ (h : I → P.manifold → P.manifold) (Γ : C(I × Cover U P.map, Cover U P.map)) (r : ℝ),
      0 < r ∧
      (∀ t, ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ (h t)) ∧
      (∀ t x, Bijective (mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) (h t) x)) ∧
      Continuous (fun q : I × TangentBundle (manifoldModel (2 * k + 1)) P.manifold =>
        tangentMap (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) (h q.1) q.2) ∧
      (∀ t, Bijective (h t)) ∧ (∀ x, h 0 x = x) ∧
      (∀ t x, (manifoldModel (2 * k + 1)).IsInteriorPoint x →
        (manifoldModel (2 * k + 1)).IsInteriorPoint (h t x)) ∧
      (∀ t y, (Γ (t, y)).1.1 = h t y.1.1) ∧ (∀ y, Γ (0, y) = y) ∧
      (∀ t (g : π) y, Γ (t, g • y) = g • Γ (t, y)) ∧
      (∃ O : Set P.manifold, IsOpen O ∧ (∀ l, l ≠ j → ∀ s, (f l (s, 0)).1.1 ∈ O) ∧
        (∀ x : F₂, ‖x‖ ≤ 1 → (f i (capSphere' false x, 0)).1.1 ∈ O) ∧
        ∀ t, ∀ x ∈ O, h t x = x) ∧
      ∀ (x : F₂) (v : F₁), ‖x‖ < r → ‖v‖ < r →
        Γ (1, f j (capSphere' true x, v)) =
          a⁻¹ • f i (capSphere' false (m v).2, ℓ (x, (m v).1 - 3)) := by
  set t₀ : F₁ := ℓ (0,-3) with ht₀
  have ht₀0 : t₀ ≠ 0 := fun h => by
    have h1 : ((0 : F₂),(-3 : ℝ)) = 0 := ℓ.injective (by rw [← ht₀,h,map_zero])
    have h2 := congrArg Prod.snd h1
    norm_num at h2
  obtain ⟨H₁,Γ₁,hH₁s,hJ₁,hH₁0,⟨O₁,hO₁,hK₁,hfix₁⟩,hH₁i,hΓ₁b,hΓ₁0,hΓ₁g,hΓ₁y⟩ :=
    exists_finger_drag hk P hP f hf i j a ht₀0
  let y₁ : Cover U P.map := a⁻¹ • f i (capSphere' false 0,t₀)
  let t' : FramedTube U P.map k := ⟨fun p => Γ₁ (1,f j p),
    Γ₁.continuous.comp (continuous_const.prodMk (f j).continuous)⟩
  have hframed' : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) t' :=
    isFramedTube_lift_isotopy P (f j) (hf.framed j) H₁ Γ₁ hH₁s hJ₁ hH₁i hΓ₁b hΓ₁0 t'
      fun _ => rfl
  let shift : C(HandleSphere (k+1) × F₁, HandleSphere (k+1) × F₁) :=
    ⟨fun p => (p.1,p.2 + t₀),continuous_fst.prodMk (continuous_snd.add continuous_const)⟩
  let tr : FramedTube U P.map k := (f i).comp shift
  have hframedr : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) tr :=
    isFramedTube_fibreShift P (f i) (hf.framed i) t₀ tr fun _ => rfl
  let T : (F₂ × F₁) →L[ℝ] F₂ × F₁ := LinearMap.toContinuousLinearMap (fingerTransition m ℓ)
  have hy' : t' (capSphere' true 0,0) = y₁ := hΓ₁y
  have hor : P.degreeOne.orientation.sign (tr (capSphere' false 0,0)) =
      P.degreeOne.orientation.sign (t' (capSphere' true 0,0)) := by
    have h : tr (capSphere' false 0,0) = a • y₁ := by
      change f i (capSphere' false 0,0 + t₀) = a • a⁻¹ • f i (capSphere' false 0,t₀)
      rw [zero_add,smul_inv_smul]
    rw [h,P.degreeOne.orientation.equivariant,MonoidHom.one_apply,one_mul,hy']
  obtain ⟨C,hC,hD,hjinj⟩ := exists_framed_compatibility P t' tr hframed' hframedr T hm hor
  let j₂ (v : F₂ × F₁) : P.manifold := (t' (capPar true v)).1.1
  let g₂ (v : F₂ × F₁) : P.manifold := (tr (capPar false (T v))).1.1
  have hg₂ (v : F₂ × F₁) : g₂ v =
      (f i (capSphere' false (m v.2).2,ℓ (v.1,(m v.2).1 - 3))).1.1 := by
    have h : ℓ (v.1,(m v.2).1) + t₀ = ℓ (v.1,(m v.2).1 - 3) := by
      rw [ht₀,← map_add]
      congr 1
      exact Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm
    change (f i (capSphere' false (m v.2).2,ℓ (v.1,(m v.2).1) + t₀)).1.1 = _
    rw [h]
  have hj₂s : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) ∞ j₂ :=
    (hframed'.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff).comp
      (contMDiff_capPar (d := k) (m := k) true)
  have hg₂s : ContMDiff 𝓘(ℝ, F₂ × F₁) (manifoldModel (2*k+1)) ∞ g₂ :=
    (hframedr.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff).comp
      ((contMDiff_capPar (d := k) (m := k) false).comp T.contDiff.contMDiff)
  have hcj : j₂ 0 = y₁.1.1 := congrArg (fun y : Cover U P.map => y.1.1) hy'
  have hcg : g₂ 0 = y₁.1.1 := by
    change (f i (capSphere' false (m (0 : F₁)).2,ℓ ((0 : F₂),(m (0 : F₁)).1) + t₀)).1.1 = _
    rw [map_zero]
    change (f i (capSphere' false 0,ℓ 0 + t₀)).1.1 = _
    rw [map_zero,zero_add]
    rfl
  obtain ⟨H₂,Γ₂,hH₂s,hJ₂,hH₂0,⟨O₂,hO₂,hK₂,hfix₂⟩,hH₂i,hΓ₂b,hΓ₂0,hΓ₂g,hev,hΓ₂y⟩ :=
    exists_finger_move P y₁ j₂ g₂ hj₂s hg₂s (fun _ => hframed'.isInteriorPoint _)
      (fun _ => hframedr.isInteriorPoint _) hcj hcg C hC hD hjinj (fingerAvoid f i j)
      (isCompact_fingerAvoid hf i j).isClosed (notMem_fingerAvoid hf i j ht₀0)
  obtain ⟨Γ,hΓ⟩ : ∃ Γ : C(I × Cover U P.map, Cover U P.map),
      ∀ t y, Γ (t,y) = Γ₂ (t,Γ₁ (t,y)) :=
    ⟨⟨fun q => Γ₂ (q.1,Γ₁ q),Γ₂.continuous.comp (continuous_fst.prodMk Γ₁.continuous)⟩,
      fun _ _ => rfl⟩
  have hJ : ContMDiff ((𝓡∂ 1).prod (manifoldModel (2*k+1))) (manifoldModel (2*k+1)) ∞
      fun q : I × P.manifold => H₂.slice q.1 (H₁.slice q.1 q.2) :=
    hJ₂.comp (contMDiff_fst.prodMk hJ₁)
  let Φ (v : F₂ × F₁) : Cover U P.map := Γ₂ (1,t' (capPar true v))
  let Ψ (v : F₂ × F₁) : Cover U P.map :=
    a⁻¹ • f i (capSphere' false (m v.2).2,ℓ (v.1,(m v.2).1 - 3))
  have hΦc : Continuous Φ := Γ₂.continuous.comp (continuous_const.prodMk
    (t'.continuous.comp (contMDiff_capPar (d := k) (m := k) true).continuous))
  have hΨc : Continuous Ψ := by
    have h : Continuous fun v : F₂ × F₁ =>
        (capSphere' false (m v.2).2,ℓ (v.1,(m v.2).1 - 3)) := by
      have hm' : Continuous fun v : F₂ × F₁ => m v.2 := m.continuous.comp continuous_snd
      exact ((contMDiff_capSphere' (d := k) false).continuous.comp
        (continuous_snd.comp hm')).prodMk (ℓ.continuous.comp
          (continuous_fst.prodMk ((continuous_fst.comp hm').sub continuous_const)))
    exact ((f i).continuous.comp h).const_smul a⁻¹
  have hΦ0 : Φ 0 = y₁ := by
    change Γ₂ (1,t' (capSphere' true 0,0)) = y₁
    rw [hy',hΓ₂y]
  have hΨ0 : Ψ 0 = y₁ := by
    change a⁻¹ • f i (capSphere' false (m (0 : F₁)).2,ℓ ((0 : F₂),(m (0 : F₁)).1 - 3)) =
      a⁻¹ • f i (capSphere' false 0,t₀)
    rw [map_zero,ht₀]
    change a⁻¹ • f i (capSphere' false 0,ℓ (0,0 - 3)) = a⁻¹ • f i (capSphere' false 0,ℓ (0,-3))
    rw [zero_sub]
  have cov : IsCoveringMap (Cover.base U P.map) :=
    (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
  have hΦΨ : ∀ᶠ v in 𝓝 (0 : F₂ × F₁), Φ v = Ψ v := by
    obtain ⟨e,he,hee⟩ := cov.isLocalHomeomorph y₁
    have h1 : ∀ᶠ v in 𝓝 (0 : F₂ × F₁), Φ v ∈ e.source :=
      hΦc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [hΦ0]; exact he))
    have h2 : ∀ᶠ v in 𝓝 (0 : F₂ × F₁), Ψ v ∈ e.source :=
      hΨc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [hΨ0]; exact he))
    filter_upwards [h1,h2,hev] with v hv1 hv2 hv3
    refine e.injOn hv1 hv2 ?_
    rw [← hee]
    change (Γ₂ (1,t' (capPar true v))).1.1 =
      (f i (capSphere' false (m v.2).2,ℓ (v.1,(m v.2).1 - 3))).1.1
    rw [hΓ₂b,← hg₂ v]
    exact hv3
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hΦΨ
  refine ⟨fun t x => H₂.slice t (H₁.slice t x),Γ,r,hr,
    fun t => (hH₂s t).1.comp (hH₁s t).1,fun t x => ?_,continuous_tangentMap_slice hJ,
    fun t => (H₂.slice t).bijective.comp (H₁.slice t).bijective,fun x => ?_,
    fun t x h => hH₂i t _ (hH₁i t x h),fun t y => ?_,fun y => ?_,
    fun t g y => ?_,?_,fun x v hx hv => ?_⟩
  · exact bijective_mfderiv_of_inverse ((hH₂s t).1.comp (hH₁s t).1)
      ((hH₁s t).2.comp (hH₂s t).2)
      (fun x => by
        change (H₁.slice t).symm ((H₂.slice t).symm (H₂.slice t (H₁.slice t x))) = x
        rw [(H₂.slice t).symm_apply_apply,(H₁.slice t).symm_apply_apply])
      (fun x => by
        change H₂.slice t (H₁.slice t ((H₁.slice t).symm ((H₂.slice t).symm x))) = x
        rw [(H₁.slice t).apply_symm_apply,(H₂.slice t).apply_symm_apply]) x
  · change H₂.slice 0 (H₁.slice 0 x) = x
    rw [hH₁0,hH₂0]
  · rw [hΓ,hΓ₂b,hΓ₁b]
  · rw [hΓ,hΓ₁0,hΓ₂0]
  · rw [hΓ,hΓ,hΓ₁g,hΓ₂g]
  · refine ⟨O₁ ∩ O₂,hO₁.inter hO₂,fun l hl s => ?_,fun x hx => ?_,fun t x hx => ?_⟩
    · have h : (f l (s,0)).1.1 ∈ fingerAvoid f i j := Or.inl (mem_iUnion₂.mpr ⟨l,hl,s,rfl⟩)
      exact ⟨hK₁ h,hK₂ h⟩
    · have h : (f i (capSphere' false x,0)).1.1 ∈ fingerAvoid f i j :=
        Or.inr ⟨x,mem_closedBall_zero_iff.mpr hx,rfl⟩
      exact ⟨hK₁ h,hK₂ h⟩
    · change H₂.slice t (H₁.slice t x) = x
      rw [hfix₁ t x hx.1,hfix₂ t x hx.2]
  · have h : dist ((x,v) : F₂ × F₁) 0 < r := by
      rw [dist_zero_right,Prod.norm_def]
      exact max_lt hx hv
    have e1 : Φ (x,v) = Γ₂ (1,Γ₁ (1,f j (capSphere' true x,v))) := rfl
    have e2 : Ψ (x,v) = a⁻¹ • f i (capSphere' false (m v).2,ℓ (x,(m v).1 - 3)) := rfl
    exact (hΓ 1 _).trans (e1.symm.trans ((hball (y := (x,v)) h).trans e2))

end Novikov.WallSurgery.Odd
