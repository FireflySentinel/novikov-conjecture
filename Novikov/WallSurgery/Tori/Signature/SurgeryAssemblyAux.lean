module

public import Novikov.WallSurgery.Tori.Signature.SurgeryPull
public import Novikov.WallSurgery.Tori.Signature.PointClassConstant
public import Novikov.WallSurgery.Tori.Signature.DiscFraming
public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import Novikov.WallSurgery.Normal.Pieces

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open SmoothCobordism (CompactManifold closedModel)

theorem isLocalDiffeomorph_torusMkBase (r : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ (torusMk (n := r)) := by
  intro w
  set t : Torus r := torusMk w with ht
  set c := chartAt (Fin r → ℝ) t with hc
  have cmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin r → ℝ) ∞ (Torus r) :=
    IsManifold.chart_mem_maximalAtlas t
  have htc : t ∈ c.source := mem_chart_source _ t
  have hsymm : ∀ z, c.symm z = torusMk z := fun z => rfl
  have hct : torusMk (c t) = t := by
    rw [← hsymm]
    exact c.left_inv htc
  set v : Fin r → ℝ := w - c t with hv
  have hint : ∀ i, ∃ m : ℤ, (m : ℝ) = v i := by
    intro i
    have h : ((v i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      change (((w i - c t i : ℝ)) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.2 (congrFun hct i).symm
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
    exact ⟨m, by simpa using hm⟩
  have hsh : ∀ z, torusMk z = torusMk (z - v) := by
    intro z
    refine funext fun i => ?_
    change ((z i : ℝ) : AddCircle (1 : ℝ)) = ((z i - v i : ℝ) : AddCircle (1 : ℝ))
    obtain ⟨m, hm⟩ := hint i
    have h : ((v i : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).2 ⟨m, by simpa using hm⟩
    rw [AddCircle.coe_sub, h, sub_zero]
  let L : (Fin r → ℝ) ≃ₘ⟮𝓘(ℝ, Fin r → ℝ), 𝓘(ℝ, Fin r → ℝ)⟯ (Fin r → ℝ) :=
    { toEquiv := Equiv.subRight v
      contMDiff_toFun := (contDiff_id.sub contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin r → ℝ) 𝓘(ℝ, Fin r → ℝ) (Fin r → ℝ) (Torus r) ∞ :=
    { toPartialEquiv := c.toPartialEquiv.symm
      open_source := c.open_target
      open_target := c.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas cmax
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas cmax }
  have hLw : L w = c t := by
    change w - v = c t
    rw [hv, sub_sub_cancel]
  have h₁ := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin r → ℝ)) (P := Torus r)
    (L.isLocalDiffeomorph w) (Φ.isLocalDiffeomorphAt _ _ _ (x := L w)
      (hLw ▸ c.map_source htc))
  exact isLocalDiffeomorphAt_congr h₁ (Eventually.of_forall fun z => hsh z)

def torusLiftBase {r : ℕ} (t : Torus r) : Fin r → ℝ :=
  fun i => (AddCircle.equivIco (1 : ℝ) 0 (t i)).1

theorem torusMk_torusLiftBase {r : ℕ} (t : Torus r) : torusMk (torusLiftBase t) = t :=
  funext fun _ => AddCircle.coe_equivIco

theorem isLocalDiffeomorphAt_descend {r : ℕ} {E H E' H' X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y]
    [ChartedSpace H' Y] [IsManifold J ∞ Y] (f : (Fin r → ℝ) × X → Y) {S : Set X} (hS : IsOpen S)
    (hper : ∀ a b x, x ∈ S → torusMk a = torusMk b → f (a, x) = f (b, x))
    (hf : ∀ a x, x ∈ S → IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod I) J ∞ f (a, x))
    (t : Torus r) {x : X} (hx : x ∈ S) :
    IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod I) J ∞
      (fun q : Torus r × X => f (torusLiftBase q.1, q.2)) (t, x) := by
  have h₀ := isLocalDiffeomorph_torusMkBase r (torusLiftBase t)
  set σ := h₀.localInverse with hσ
  have ht : torusMk (torusLiftBase t) = t := torusMk_torusLiftBase t
  have hσl := h₀.localInverse_isLocalDiffeomorphAt
  rw [ht] at hσl
  have hσt : σ t = torusLiftBase t := by
    have h := h₀.localInverse_left_inv h₀.localInverse_mem_target
    rwa [ht] at h
  have hσr : ∀ᶠ s in 𝓝 t, torusMk (σ s) = s := by
    have h := h₀.localInverse_eventuallyEq_right
    rw [ht] at h
    exact h
  have h₁ : IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod I) (𝓘(ℝ, Fin r → ℝ).prod I) ∞
      (Prod.map σ id) (t, x) :=
    Normal.isLocalDiffeomorphAt_prodMap hσl ((Diffeomorph.refl I X ∞).isLocalDiffeomorph x)
  have h₂ : IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod I) J ∞ f (Prod.map σ id (t, x)) := by
    change IsLocalDiffeomorphAt _ _ _ f (σ t, x)
    exact hf _ _ hx
  have h₃ := IsLocalDiffeomorphAt.comp (K := J) (P := Y) h₁ h₂
  refine isLocalDiffeomorphAt_congr h₃ ?_
  have hS' : ∀ᶠ q : Torus r × X in 𝓝 (t, x), q.2 ∈ S :=
    continuous_snd.continuousAt.preimage_mem_nhds (hS.mem_nhds hx)
  have hσ' : ∀ᶠ q : Torus r × X in 𝓝 (t, x), torusMk (σ q.1) = q.1 :=
    (continuous_fst.tendsto (t, x)).eventually hσr
  filter_upwards [hS', hσ'] with q hq hq'
  exact hper _ _ _ hq ((torusMk_torusLiftBase q.1).trans hq'.symm)

section Core

variable {m : ℕ} {M : CompactManifold.{0} (closedModel (m + 1))} (d : HomotopySphere.EvenSurgery.Closing.Disc M)

theorem isOpen_core : IsOpen d.core :=
  (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).image
    d.continuous).isClosed).isOpen_compl

theorem isPreconnected_core [ConnectedSpace M] (hm : 1 ≤ m) : IsPreconnected d.core := by
  set A : Set M := d.toFun '' {x | 1 < ‖x‖ ∧ ‖x‖ < 3} with hA
  have hann : IsPathConnected {x : EuclideanSpace ℝ (Fin (m + 1)) | 1 < ‖x‖ ∧ ‖x‖ < 3} := by
    have hsph : IsPathConnected (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
      refine isPathConnected_sphere ?_ 0 zero_le_one
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < m + 1)
    have hI : IsPathConnected (Ioo (1 : ℝ) 3) :=
      (convex_Ioo 1 3).isPathConnected ⟨2, by norm_num, by norm_num⟩
    have e : {x : EuclideanSpace ℝ (Fin (m + 1)) | 1 < ‖x‖ ∧ ‖x‖ < 3} =
        (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) => p.1 • p.2) ''
          (Ioo (1 : ℝ) 3 ×ˢ sphere 0 1) := by
      ext x
      constructor
      · rintro ⟨h₁, h₂⟩
        have h0 : 0 < ‖x‖ := lt_trans one_pos h₁
        refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h₁, h₂⟩, ?_⟩, smul_inv_smul₀ h0.ne' x⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
      · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
        have h : ‖s • u‖ = s := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
            Real.norm_of_nonneg (le_of_lt (lt_trans one_pos hs.1))]
        exact ⟨h.symm ▸ hs.1, h.symm ▸ hs.2⟩
    rw [e]
    have hprod : IsPathConnected (Ioo (1 : ℝ) 3 ×ˢ
        sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) := by
      obtain ⟨a, ha, haj⟩ := hI
      obtain ⟨b, hb, hbj⟩ := hsph
      refine ⟨(a, b), ⟨ha, hb⟩, fun q hq => ?_⟩
      obtain ⟨p₁, hp₁⟩ := haj hq.1
      obtain ⟨p₂, hp₂⟩ := hbj hq.2
      exact ⟨p₁.prod p₂, fun t => ⟨hp₁ t, hp₂ t⟩⟩
    exact hprod.image continuous_smul
  have hAc : IsPreconnected A := (hann.image d.continuous).isConnected.isPreconnected
  have hmem : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), d.toFun y ∈ d.core ↔ 1 < ‖y‖ := by
    intro y
    change d.toFun y ∉ d.toFun '' closedBall 0 1 ↔ _
    rw [d.injective.mem_set_image, mem_closedBall_zero_iff, not_le]
  have hAcore : A ⊆ d.core := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hmem y).2 hy.1
  have : LocallyConnectedSpace M := by
    have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (Fin (m + 1) → ℝ) M
    infer_instance
  have hcomp : ∀ x ∈ d.core, A ⊆ connectedComponentIn d.core x := by
    intro x hx
    set W := connectedComponentIn d.core x with hW
    have hWo : IsOpen W := (isOpen_core d).connectedComponentIn
    have hWc : W ⊆ d.core := connectedComponentIn_subset _ _
    have hxW : x ∈ W := mem_connectedComponentIn hx
    have hmeet : (W ∩ A).Nonempty := by
      by_contra hne
      have hWcl : IsClosed W := by
        refine isClosed_of_closure_subset fun z hz => ?_
        by_cases hzc : z ∈ d.core
        · have h : IsPreconnected (insert z W) :=
            isPreconnected_connectedComponentIn.subset_closure (subset_insert z W)
              (insert_subset hz subset_closure)
          exact (h.subset_connectedComponentIn (mem_insert_of_mem z hxW)
            (insert_subset hzc hWc)) (mem_insert z W)
        · have hz3 : z ∈ d.toFun '' ball 0 3 := by
            have h : z ∈ d.toFun '' closedBall 0 1 := not_not.1 hzc
            exact image_mono (closedBall_subset_ball (by norm_num)) h
          have ho : IsOpen (d.toFun '' ball 0 3) :=
            d.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ isOpen_ball
          obtain ⟨u, ⟨y, hy, rfl⟩, huW⟩ := mem_closure_iff.1 hz _ ho hz3
          exact absurd ⟨_, huW, y, ⟨(hmem y).1 (hWc huW), mem_ball_zero_iff.1 hy⟩, rfl⟩ hne
      have h := IsClopen.eq_univ ⟨hWcl, hWo⟩ ⟨x, hxW⟩
      have h0 : d.toFun 0 ∈ W := h ▸ mem_univ _
      have h1 := (hmem 0).1 (hWc h0)
      rw [norm_zero] at h1
      exact absurd h1 (by norm_num)
    obtain ⟨a, haW, haA⟩ := hmeet
    have h := hAc.subset_connectedComponentIn haA hAcore
    rwa [← connectedComponentIn_eq haW] at h
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hne : A.Nonempty := (hann.image d.continuous).nonempty
  obtain ⟨a, ha⟩ := hne
  refine ⟨connectedComponentIn d.core x ∪ connectedComponentIn d.core y,
    union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _),
    Or.inl (mem_connectedComponentIn hx), Or.inr (mem_connectedComponentIn hy), ?_⟩
  exact isPreconnected_connectedComponentIn.union a (hcomp x hx ha) (hcomp y hy ha)
    isPreconnected_connectedComponentIn

theorem continuousAt_discProjection {x : M} (hx : x ∉ d.toFun '' closedBall 0 (1 / 2)) :
    ContinuousAt (discProjection d) x := by
  by_cases h : x ∈ range d.toFun
  · have ho : IsOpen (range d.toFun) := d.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
    set E := d.isSmoothOpenEmbedding.isOpenEmbedding.toOpenPartialHomeomorph d.toFun with hE
    have hinv : ContinuousAt d.inverse x := by
      have h₁ : ContinuousAt E.symm x := E.continuousAt_symm (by
        rw [hE, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact h)
      refine h₁.congr ?_
      filter_upwards [ho.mem_nhds h] with z hz
      obtain ⟨u, rfl⟩ := hz
      rw [d.inverse_apply]
      exact E.left_inv (mem_univ u)
    obtain ⟨u, rfl⟩ := h
    have hu : u ≠ 0 := by
      rintro rfl
      exact hx ⟨0, mem_closedBall_self (by norm_num), rfl⟩
    have h₂ : ContinuousAt (discInversion (m := m)) (d.inverse (d.toFun u)) := by
      rw [d.inverse_apply]
      exact contDiffOn_discInversion.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds hu)
    refine (h₂.comp hinv).congr ?_
    filter_upwards [ho.mem_nhds (mem_range_self u)] with z hz
    exact (ite_eq_left hz).symm
  · have h0 : discProjection d x = 0 := ite_eq_right h
    rw [ContinuousAt, h0, Metric.tendsto_nhds]
    intro ε hε
    have hK : IsClosed (d.toFun '' closedBall 0 (2 / ε)) :=
      ((isCompact_closedBall _ _).image d.continuous).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h')] with z hz
    rw [dist_zero_right]
    by_cases hz' : z ∈ range d.toFun
    · obtain ⟨u, rfl⟩ := hz'
      rw [discProjection_apply, norm_discInversion]
      have hu : 2 / ε < ‖u‖ := by
        refine lt_of_not_ge fun hc => hz ⟨u, mem_closedBall_zero_iff.2 hc, rfl⟩
      have hu0 : 0 < ‖u‖ := lt_trans (div_pos two_pos hε) hu
      rw [div_lt_iff₀ hu0]
      rw [div_lt_iff₀ hε] at hu
      linarith
    · have e : discProjection d z = 0 := ite_eq_right hz'
      rw [e, norm_zero]
      exact hε

def doubleProjection (x : M) : EuclideanSpace ℝ (Fin (m + 1)) :=
  open scoped Classical in
  if x ∈ d.toFun '' closedBall 0 3 then (4 / max 4 (‖d.inverse x‖ ^ 2)) • d.inverse x
  else (2 : ℝ) • discProjection d x

theorem doubleProjection_apply (u : EuclideanSpace ℝ (Fin (m + 1))) :
    doubleProjection d (d.toFun u) = (4 / max 4 (‖u‖ ^ 2)) • u := by
  unfold doubleProjection
  split_ifs with h
  · rw [d.inverse_apply]
  · rw [d.injective.mem_set_image, mem_closedBall_zero_iff, not_le] at h
    have hu : 4 ≤ ‖u‖ ^ 2 := by nlinarith
    rw [discProjection_apply, discInversion, smul_smul, max_eq_right hu]
    congr 1
    ring

theorem doubleProjection_of_notMem {x : M} (h : x ∉ range d.toFun) :
    doubleProjection d x = (2 : ℝ) • discProjection d x :=
  ite_eq_right fun h' => h (image_subset_range _ _ h')

theorem continuous_doubleProjection : Continuous (doubleProjection d) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have ho : IsOpen (range d.toFun) := d.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  by_cases h : x ∈ d.toFun '' closedBall 0 (5 / 2)
  · obtain ⟨u, hu, rfl⟩ := h
    have hn : d.toFun '' ball 0 3 ∈ 𝓝 (d.toFun u) :=
      (d.isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _ isOpen_ball).mem_nhds
        ⟨u, closedBall_subset_ball (by norm_num) hu, rfl⟩
    set E := d.isSmoothOpenEmbedding.isOpenEmbedding.toOpenPartialHomeomorph d.toFun with hE
    have hinv : ContinuousAt d.inverse (d.toFun u) := by
      have h₁ : ContinuousAt E.symm (d.toFun u) := E.continuousAt_symm (by
        rw [hE, IsOpenEmbedding.toOpenPartialHomeomorph_target]
        exact mem_range_self u)
      refine h₁.congr ?_
      filter_upwards [ho.mem_nhds (mem_range_self u)] with z hz
      obtain ⟨v, rfl⟩ := hz
      rw [d.inverse_apply]
      exact E.left_inv (mem_univ v)
    have hκ : Continuous fun v : EuclideanSpace ℝ (Fin (m + 1)) =>
        (4 / max 4 (‖v‖ ^ 2)) • v :=
      (continuous_const.div (continuous_const.max (continuous_norm.pow 2))
        fun v => (lt_of_lt_of_le (by norm_num) (le_max_left _ _)).ne').smul continuous_id
    refine (hκ.continuousAt.comp hinv).congr ?_
    filter_upwards [hn] with z hz
    obtain ⟨v, -, rfl⟩ := hz
    rw [Function.comp_apply, d.inverse_apply, doubleProjection_apply]
  · have hK : IsClosed (d.toFun '' closedBall 0 (5 / 2)) :=
      ((isCompact_closedBall _ _).image d.continuous).isClosed
    have hx : x ∉ d.toFun '' closedBall 0 (1 / 2) := fun h' =>
      h (image_mono (closedBall_subset_closedBall (by norm_num)) h')
    refine ((continuousAt_discProjection d hx).const_smul (2 : ℝ)).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds h] with z hz
    by_cases hz' : z ∈ range d.toFun
    · obtain ⟨v, rfl⟩ := hz'
      have hv : 5 / 2 < ‖v‖ := by
        refine lt_of_not_ge fun hc => hz ⟨v, mem_closedBall_zero_iff.2 hc, rfl⟩
      have hv' : 4 ≤ ‖v‖ ^ 2 := by nlinarith
      rw [doubleProjection_apply]
      change (2 : ℝ) • discProjection d (d.toFun v) = (4 / max 4 (‖v‖ ^ 2)) • v
      rw [discProjection_apply, discInversion, smul_smul, max_eq_right hv']
      congr 1
      ring
    · exact (doubleProjection_of_notMem d hz').symm

end Core

section Orientation

variable {d : ℕ}

abbrev flipManifold (M : ClosedOrientedManifold.{0} d) (η : ℤˣ) :
    ClosedOrientedManifold.{0} d where
  space := M.space
  hausdorff := M.hausdorff
  compact := M.compact
  secondCountable := M.secondCountable
  charts := M.charts
  fundamentalClass := (η : ℤ) • M.fundamentalClass
  localOrientation x := by
    obtain ⟨e, he⟩ := M.localOrientation x
    refine ⟨e.trans (LinearEquiv.smulOfUnit η), ?_⟩
    change (η : ℤ) • e (localIntegralHomologyMap M.space x d
      ((η : ℤ) • M.fundamentalClass)) = 1
    rw [map_zsmul, map_zsmul, he, smul_eq_mul, smul_eq_mul, mul_one]
    exact congrArg Units.val (Int.units_mul_self η)

theorem pointClassOf_flip (M : ClosedOrientedManifold.{0} d) (η : ℤˣ) (x : M.space) :
    pointClassOf (flipManifold M η) x = (η : ℤ) • pointClassOf M x := by
  unfold pointClassOf
  exact (congrArg _ (map_zsmul (integralAbsoluteHomologyEquiv M.space d) (η : ℤ)
    M.fundamentalClass)).trans (map_zsmul _ _ _)

theorem preservesPointClass_flip {M N : ClosedOrientedManifold.{0} d} {U : Set M.space}
    {e : C(U, N.space)} {he : Injective e} {u : U} {η ε : ℤˣ}
    (h : PreservesPointClass M N e he u ε) :
    PreservesPointClass M (flipManifold N η) e he u ((ε * η : ℤˣ) : ℤ) := by
  obtain ⟨κ, h₁, h₂⟩ := h
  have hsq : ((ε * η : ℤˣ) : ℤ) * (η : ℤ) = (ε : ℤ) := by
    rw [← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
  have h : (ε : ℤ) • pointClassOf N (e u) =
      ((ε * η : ℤˣ) : ℤ) • ((η : ℤ) • pointClassOf N (e u)) := by
    rw [smul_smul, hsq]
  exact ⟨κ, h₁, h₂.trans (h.trans (congrArg _ (pointClassOf_flip N η (e u)).symm))⟩

theorem rationalFundamentalClass_flip (M : ClosedOrientedManifold.{0} d) (η : ℤˣ) :
    (flipManifold M η).rationalFundamentalClass = (η : ℤ) • M.rationalFundamentalClass := by
  change integralToRationalHomology M.space d ((η : ℤ) • M.fundamentalClass) = _
  rw [map_zsmul]
  rfl

open PontryaginDef in
theorem isSmoothHirzebruchLClass_flip (M : ClosedOrientedManifold.{0} d) (η : ℤˣ) (i : ℕ)
    (a : rationalCohomology M.space (4 * i)) (h : IsSmoothHirzebruchLClass M i a) :
    IsSmoothHirzebruchLClass (flipManifold M η) i a := by
  obtain ⟨p, hp, e⟩ := h
  refine ⟨p, fun j => ?_, e⟩
  obtain ⟨c, hc, hn, b, hb, C, hC, correction, h⟩ := hp j
  exact ⟨c, hc, hn, b, hb, ⟨C.U, C.open_U, C.covers, C.charts, C.chart_contains⟩, hC, correction,
    fun s g hg ht => h s g hg ht⟩

end Orientation

end Novikov.WallSurgery.Tori
