module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef
public import Novikov.WallSurgery.Tori.Signature.BordismNumber
public import Novikov.WallSurgery.Tori.Signature.FrameSign
public import Novikov.WallSurgery.Tori.Signature.Marking
public import Novikov.WallSurgery.Tori.Signature.PointClassConstant
public import Novikov.WallSurgery.Tori.Signature.SimplexDegree

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (Cover Orientation BundleOrientation IsNormalFrame framingAt
  simplexCoord)

attribute [local instance] ClosedOrientedManifold.charts

variable {k n m : ℕ} {y : StructureRep k n}

theorem exists_surgery_orientation_sign (h : 5 ≤ k + n)
    (c₀ c : Cobordism y y) (U : Set c₀.data.2.manifold) (hU : IsOpen U)
    (L : c₀.data.2.manifold → c.data.2.manifold)
    (hL : ∀ p ∈ U, IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞
      L p)
    (hinj : InjOn L U)
    (hbdry : ∀ p ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold, p ∈ U)
    (hmap : ∀ p ∈ U, c.data.2.map (L p) = shrinkTarget (k + 1) n (c₀.data.2.map p))
    (hs : c.data.2.stab = c₀.data.2.stab)
    (ha : c.data.1.bundle.amb = c₀.data.1.bundle.amb + ((m + 1) + (m + 1)))
    (hr : c.data.1.bundle.rank = c₀.data.1.bundle.rank + (m + 1))
    (hframe : ∀ p ∈ U, ∀ (v : Fin (k + 1 + n) → ℝ) (w₁ : Fin c₀.data.1.bundle.amb → ℝ)
        (w₂ : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) (u : Fin c₀.data.2.stab → ℝ),
      let y₀ := c₀.data.2.framing.toFun p (v, w₁, u)
      let y₁ := c.data.2.framing.toFun (L p)
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p v,
          (doubleEquiv c₀.data.1.bundle.amb (m + 1)).symm (w₁, w₂) ∘ Fin.cast ha,
          u ∘ Fin.cast hs)
      y₁.1 = shrinkOutput (c₀.data.2.map p) y₀.1 ∧
        y₁.2.1 = (splitEquiv c₀.data.1.bundle.rank (m + 1)).symm (y₀.2.1, w₂.2) ∘ Fin.cast hr ∧
        y₁.2.2 = y₀.2.2 ∘ Fin.cast hs)
    (hsign : c₀.FrameSignCompatible c U ha hr)
    (m₀ : c₀.Marking) (C₀ : Cobordism.Closure m₀) (mc : c.Marking) (C : Cobordism.Closure mc)
    (hlower : ∀ q, mc.lower q = L (m₀.lower q)) (hupper : ∀ q, mc.upper q = L (m₀.upper q)) :
    ∃ η : ℤˣ, ∀ (W : Set C₀.manifold.space), IsOpen W →
      ∀ (e : C(W, C.manifold.space)) (einj : Injective e),
      (∀ w : W, ∃ p ∈ U, C₀.glue p = w.1 ∧ e w = C.glue (L p)) →
      ∀ w : W, PreservesPointClass C₀.manifold C.manifold e einj w η := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have := C₀.manifold.hausdorff
  have := C.manifold.hausdorff
  obtain ⟨z₀, w₀, hw₀, ⟨o₀, l₀, hf₀, hl₀, hz₀, hb₀, -⟩, hc₀, hsub₀⟩ := C₀.fundamental
  obtain ⟨z₁, w₁, hw₁, ⟨o₁, l₁, hf₁, hl₁, hz₁, hb₁, -⟩, hc₁, hsub₁⟩ := C.fundamental
  obtain ⟨ε₀, hε₀⟩ := hf₀
  obtain ⟨ε₁, hε₁⟩ := hf₁
  obtain ⟨δ, hδ⟩ := hsign ε₀ ε₁
  let T := targetCover (k + 1) n
  have shrink_ne (u : T.space) :
      LinearMap.det (shrinkOutput (T.proj u)).toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (shrinkOutput (T.proj u)).toLinearMap
      (bijective_shrinkOutput _))).ne_zero
  set d : T.space → SignType := fun u =>
    SignType.sign (LinearMap.det (shrinkOutput (T.proj u)).toLinearMap) with hd
  have dconst : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_continuous d).2 (continuous_iff_continuousAt.2 fun u => ?_)
    have c : Continuous fun u : T.space => (shrinkOutput (T.proj u)).det :=
      ContinuousLinearMap.continuous_det.comp (continuous_shrinkOutput.comp T.proj.continuous)
    exact (continuousAt_sign_of_ne_zero (shrink_ne u)).comp (f := fun u : T.space =>
      (shrinkOutput (T.proj u)).det) c.continuousAt
  obtain ⟨u₁⟩ : Nonempty T.space := PathConnectedSpace.nonempty
  set η : ℤˣ := δ * _root_.Novikov.WallSurgery.Odd.detSign
    (LinearMap.det (shrinkOutput (T.proj u₁)).toLinearMap) with hη
  refine ⟨η, ?_⟩
  have signs : ∀ p ∈ U, ∀ (u : T.space) (hu : c₀.data.2.map p = T.proj u)
      (hu' : c.data.2.map (L p) = T.proj (shrinkLift (k + 1) n u)),
      (o₁.sign ⟨(L p, shrinkLift (k + 1) n u), hu'⟩ : ℤ) *
          (SignType.sign (LinearMap.det (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
            mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p).toLinearMap) : ℤ) =
        (η : ℤ) * (o₀.sign ⟨(p, u), hu⟩ : ℤ) := by
    intro p hp u hu hu'
    set DL : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
      show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
        mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p with hDL
    set β₀ := _root_.Novikov.WallSurgery.Odd.frameAt (ξ := c₀.data.1.bundle) (T.proj u) with hβ₀def
    have hβ₀ : IsNormalFrame c₀.data.1.bundle (T.proj u) β₀ :=
      _root_.Novikov.WallSurgery.Odd.isNormalFrame_frameAt _
    set β₁ := (c.data.1.bundle.proj (T.proj (shrinkLift (k + 1) n u))).comp
      (doubledFrame ha hr β₀) with hβ₁def
    have hβ₀' : IsNormalFrame c₀.data.1.bundle (c₀.data.2.map p) β₀ := hu.symm ▸ hβ₀
    set A₀ := framingAt c₀.data.2.framing p β₀ with hA₀
    set A₁ := framingAt c.data.2.framing (L p) β₁ with hA₁
    let P : (Fin c.data.1.bundle.rank → ℝ) ≃ₗ[ℝ]
        (Fin c₀.data.1.bundle.rank → ℝ) × (Fin (m + 1) → ℝ) :=
      ((reindexEquiv hr).trans (splitEquiv c₀.data.1.bundle.rank (m + 1))).toLinearEquiv
    let Q : (Fin c.data.2.stab → ℝ) ≃ₗ[ℝ] (Fin c₀.data.2.stab → ℝ) :=
      (reindexEquiv hs).toLinearEquiv
    let Φ : (((Fin (k + 1 + n) → ℝ) × (Fin c₀.data.1.bundle.rank → ℝ) ×
          (Fin c₀.data.2.stab → ℝ)) × (Fin (m + 1) → ℝ)) ≃ₗ[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c.data.1.bundle.rank → ℝ) × (Fin c.data.2.stab → ℝ) :=
      { toFun := fun q => (q.1.1, P.symm (q.1.2.1, q.2), Q.symm q.1.2.2)
        invFun := fun z => ((z.1, (P z.2.1).1, Q z.2.2), (P z.2.1).2)
        map_add' := fun a b => by
          refine Prod.ext rfl (Prod.ext ?_ (map_add Q.symm _ _))
          exact map_add P.symm (a.1.2.1, a.2) (b.1.2.1, b.2)
        map_smul' := fun t a => by
          refine Prod.ext rfl (Prod.ext ?_ (map_smul Q.symm _ _))
          exact map_smul P.symm t (a.1.2.1, a.2)
        left_inv := fun q => by
          change ((q.1.1, (P (P.symm (q.1.2.1, q.2))).1, Q (Q.symm q.1.2.2)),
            (P (P.symm (q.1.2.1, q.2))).2) = q
          rw [P.apply_symm_apply, Q.apply_symm_apply]
        right_inv := fun z => by
          change (z.1, P.symm (P z.2.1), Q.symm (Q z.2.2)) = z
          rw [P.symm_apply_apply, Q.symm_apply_apply] }
    set Tm : ((Fin (k + 1 + n) → ℝ) × (Fin c₀.data.1.bundle.rank → ℝ) ×
          (Fin c₀.data.2.stab → ℝ)) →ₗ[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c₀.data.1.bundle.rank → ℝ) × (Fin c₀.data.2.stab → ℝ) :=
      (shrinkOutput (c₀.data.2.map p)).toLinearMap.prodMap LinearMap.id with hTm
    set Dm : ((Fin (k + 1 + n) → ℝ) × (Fin c₀.data.1.bundle.rank → ℝ) ×
          (Fin c₀.data.2.stab → ℝ)) →ₗ[ℝ]
        (Fin (k + 1 + n) → ℝ) × (Fin c₀.data.1.bundle.rank → ℝ) × (Fin c₀.data.2.stab → ℝ) :=
      DL.toLinearMap.prodMap LinearMap.id with hDm
    have hmapc : c.data.2.map (L p) = T.proj (shrinkLift (k + 1) n u) := hu'
    have identity : A₁ ∘ₗ (Φ.toLinearMap ∘ₗ Dm.prodMap LinearMap.id) =
        Φ.toLinearMap ∘ₗ (Tm ∘ₗ A₀).prodMap LinearMap.id := by
      refine LinearMap.ext fun q => ?_
      obtain ⟨⟨v, z, s⟩, b⟩ := q
      set t := P.symm (z, b) with ht
      have split : splitEquiv c₀.data.1.bundle.rank (m + 1) (reindexEquiv hr t) = (z, b) :=
        P.apply_symm_apply (z, b)
      have dbl : doubledFrame ha hr β₀ t =
          (doubleEquiv c₀.data.1.bundle.amb (m + 1)).symm (β₀ z, (0, b)) ∘ Fin.cast ha := by
        change (reindexEquiv ha).symm ((doubleEquiv _ (m + 1)).symm
          (β₀ (splitEquiv _ (m + 1) (reindexEquiv hr t)).1,
            (0, (splitEquiv _ (m + 1) (reindexEquiv hr t)).2))) = _
        rw [split]
        rfl
      have left : A₁ (Φ (Dm (v, z, s), b)) =
          c.data.2.framing.toFun (L p) (DL v, doubledFrame ha hr β₀ t, Q.symm s) := by
        change c.data.2.framing.toFun (L p)
          (DL v, c.data.1.bundle.proj (T.proj (shrinkLift (k + 1) n u))
            (doubledFrame ha hr β₀ t), Q.symm s) = _
        rw [← hmapc]
        exact c.data.2.framing.apply_proj (L p) (DL v) (doubledFrame ha hr β₀ t) (Q.symm s)
      obtain ⟨e₁, e₂, e₃⟩ := hframe p hp v (β₀ z) (0, b) s
      change A₁ (Φ (Dm (v, z, s), b)) = Φ (Tm (A₀ (v, z, s)), b)
      rw [left, dbl]
      exact Prod.ext e₁ (Prod.ext e₂ e₃)
    have A₀ne : LinearMap.det A₀ ≠ 0 :=
      _root_.Novikov.WallSurgery.Odd.det_framingAt_ne_zero c₀.data.2.framing p hβ₀'
    have hβ₁ : IsNormalFrame c.data.1.bundle (c.data.2.map (L p)) β₁ := by
      rw [hmapc]
      refine ⟨?_, fun t => DFunLike.congr_fun (c.data.1.bundle.idem _) _⟩
      refine (injective_iff_map_eq_zero β₁).2 fun t ht => ?_
      set z := (P t).1 with hz
      set b := (P t).2 with hb
      have htz : P.symm (z, b) = t := P.symm_apply_apply t
      have zero : A₁ (Φ (Dm (0, z, 0), b)) = 0 := by
        have e : Φ (Dm (0, z, 0), b) = (0, t, 0) := by
          change (DL 0, P.symm (z, b), Q.symm 0) = (0, t, 0)
          rw [map_zero, map_zero, htz]
        rw [e]
        change c.data.2.framing.toFun (L p) (0, β₁ t, 0) = 0
        rw [ht]
        exact map_zero (c.data.2.framing.toFun (L p))
      have q := (LinearMap.congr_fun identity ((0, z, 0), b)).symm.trans zero
      change Φ (Tm (A₀ (0, z, 0)), b) = 0 at q
      rw [LinearEquiv.map_eq_zero_iff, Prod.mk_eq_zero] at q
      obtain ⟨q₁, q₂⟩ := q
      have Tinj : Injective Tm :=
        (bijective_shrinkOutput (c₀.data.2.map p)).injective.prodMap injective_id
      have A₀inj : Injective A₀ := (LinearMap.equivOfDetNeZero A₀ A₀ne).injective
      have z0 : (0, z, 0) = (0 : (Fin (k + 1 + n) → ℝ) × (Fin c₀.data.1.bundle.rank → ℝ) ×
          (Fin c₀.data.2.stab → ℝ)) :=
        A₀inj ((Tinj (q₁.trans (map_zero Tm).symm)).trans (map_zero A₀).symm)
      have zz : z = 0 := congrArg (fun w => w.2.1) z0
      rw [← htz, zz, q₂]
      exact map_zero P.symm
    have det_eq : LinearMap.det A₁ * LinearMap.det DL.toLinearMap =
        LinearMap.det (shrinkOutput (c₀.data.2.map p)).toLinearMap * LinearMap.det A₀ := by
      have e : (Φ.symm.toLinearMap ∘ₗ A₁ ∘ₗ Φ.symm.symm.toLinearMap) ∘ₗ
          Dm.prodMap LinearMap.id = (Tm ∘ₗ A₀).prodMap LinearMap.id := by
        refine LinearMap.ext fun q => ?_
        change Φ.symm (A₁ (Φ (Dm.prodMap LinearMap.id q))) = _
        have i := LinearMap.congr_fun identity q
        change A₁ (Φ (Dm.prodMap LinearMap.id q)) = Φ ((Tm ∘ₗ A₀).prodMap LinearMap.id q) at i
        rw [i, Φ.symm_apply_apply]
      have d := congrArg LinearMap.det e
      rw [LinearMap.det_comp, LinearMap.det_conj] at d
      simp only [hDm, hTm, LinearMap.det_prodMap, LinearMap.det_comp, LinearMap.det_id,
        mul_one] at d
      exact d
    have s₀ : (o₀.sign ⟨(p, u), hu⟩ : ℤ) =
        (ε₀.sign u β₀ : ℤ) * (SignType.sign (LinearMap.det A₀) : ℤ) :=
      hε₀ ⟨(p, u), hu⟩ β₀ hβ₀'
    have s₁ : (o₁.sign ⟨(L p, shrinkLift (k + 1) n u), hu'⟩ : ℤ) =
        (ε₁.sign (shrinkLift (k + 1) n u) β₁ : ℤ) * (SignType.sign (LinearMap.det A₁) : ℤ) :=
      hε₁ ⟨(L p, shrinkLift (k + 1) n u), hu'⟩ β₁ hβ₁
    have t : ε₁.sign (shrinkLift (k + 1) n u) β₁ = δ * ε₀.sign u β₀ :=
      hδ p hp u hu.symm β₀ hβ₀
    have sS : (SignType.sign (LinearMap.det (shrinkOutput (c₀.data.2.map p)).toLinearMap) : ℤ) =
        (_root_.Novikov.WallSurgery.Odd.detSign
          (LinearMap.det (shrinkOutput (T.proj u₁)).toLinearMap) : ℤ) := by
      rw [_root_.Novikov.WallSurgery.Odd.detSign_coe (shrink_ne u₁), hu]
      exact congrArg (fun s : SignType => (s : ℤ)) (dconst.apply_eq_of_preconnectedSpace u u₁)
    have signs := congrArg (fun r : ℝ => (SignType.sign r : ℤ)) det_eq
    simp only [_root_.Novikov.WallSurgery.Odd.signType_coe_mul] at signs
    rw [s₁, s₀, t, hη, Units.val_mul, Units.val_mul, ← sS]
    linear_combination ((δ : ℤ) * (ε₀.sign u β₀ : ℤ)) * signs
  have bl (q) : m₀.lower q ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold :=
    (show m₀.lower q ∈ lowerFace c₀.data.2 from m₀.range_lower ▸ mem_range_self q).1
  have bu (q) : m₀.upper q ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold :=
    (show m₀.upper q ∈ upperFace c₀.data.2 from m₀.range_upper ▸ mem_range_self q).1
  have pair (q) : C₀.glue (m₀.lower q) = C₀.glue (m₀.upper q) :=
    (C₀.glue_eq_iff _ _).2 (Or.inr ⟨q, Or.inl ⟨rfl, rfl⟩⟩)
  have value (W : Set C₀.manifold.space) (e : C(W, C.manifold.space))
      (hyp : ∀ w : W, ∃ p ∈ U, C₀.glue p = w.1 ∧ e w = C.glue (L p))
      (p : c₀.data.2.manifold) (hp : p ∈ U) (hw : C₀.glue p ∈ W) :
      e ⟨C₀.glue p, hw⟩ = C.glue (L p) := by
    obtain ⟨p', -, h₁, h₂⟩ := hyp ⟨C₀.glue p, hw⟩
    rw [h₂]
    refine (C.glue_eq_iff _ _).2 ?_
    rcases (C₀.glue_eq_iff _ _).1 h₁ with rfl | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨q, Or.inl ⟨(hlower q).symm, (hupper q).symm⟩⟩
    · exact Or.inr ⟨q, Or.inr ⟨(hupper q).symm, (hlower q).symm⟩⟩
  have openE (W : Set C₀.manifold.space) (hW : IsOpen W) (e : C(W, C.manifold.space))
      (einj : Injective e)
      (hyp : ∀ w : W, ∃ p ∈ U, C₀.glue p = w.1 ∧ e w = C.glue (L p)) : IsOpenEmbedding e := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap e.continuous einj fun O hO => ?_
    set V : Set c₀.data.2.manifold := U ∩ C₀.glue ⁻¹' (Subtype.val '' O) with hV
    have Vo : IsOpen V :=
      hU.inter ((hW.isOpenMap_subtype_val O hO).preimage C₀.glue.continuous)
    have image : e '' O = C.glue '' (L '' V) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hwO, rfl⟩
        obtain ⟨p, hp, h₁, h₂⟩ := hyp w
        exact ⟨L p, mem_image_of_mem L ⟨hp, w, hwO, h₁.symm⟩, h₂.symm⟩
      · rintro _ ⟨_, ⟨p, ⟨hp, w, hwO, hwp⟩, rfl⟩, rfl⟩
        have hw : C₀.glue p ∈ W := hwp ▸ w.2
        refine ⟨⟨C₀.glue p, hw⟩, ?_, value W e hyp p hp hw⟩
        have e' : (⟨C₀.glue p, hw⟩ : W) = w := Subtype.ext hwp.symm
        rw [e']
        exact hwO
    have LVo : IsOpen (L '' V) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      have loc : IsLocalDiffeomorphOn (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ L
          U := fun q => hL q.1 q.2
      rw [← loc.isLocalHomeomorphOn.map_nhds_eq hp.1]
      exact image_mem_map (Vo.mem_nhds hp)
    have sat (z z' : c.data.2.manifold) (hz : z ∈ L '' V) (hzz : C.glue z' = C.glue z) :
        z' ∈ L '' V := by
      obtain ⟨p, hp, rfl⟩ := hz
      rcases (C.glue_eq_iff _ _).1 hzz with h | ⟨q, ⟨h, h'⟩ | ⟨h, h'⟩⟩
      · exact h ▸ mem_image_of_mem L hp
      · have pe : p = m₀.upper q :=
          hinj hp.1 (hbdry _ (bu q)) (h'.trans (hupper q))
        have mem : m₀.lower q ∈ V :=
          ⟨hbdry _ (bl q), by rw [mem_preimage, pair q, ← pe]; exact hp.2⟩
        rw [h, hlower]
        exact mem_image_of_mem L mem
      · have pe : p = m₀.lower q :=
          hinj hp.1 (hbdry _ (bl q)) (h'.trans (hlower q))
        have mem : m₀.upper q ∈ V :=
          ⟨hbdry _ (bu q), by rw [mem_preimage, ← pair q, ← pe]; exact hp.2⟩
        rw [h, hupper]
        exact mem_image_of_mem L mem
    have compl : C.glue '' (L '' V) = (C.glue '' (L '' V)ᶜ)ᶜ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
        exact hz' (sat z z' hz h)
      · obtain ⟨z, rfl⟩ := C.surjective x
        by_contra hn
        exact hx ⟨z, fun hz => hn (mem_image_of_mem _ hz), rfl⟩
    rw [image, compl]
    exact (C.glue.continuous.isClosedMap _ LVo.isClosed_compl).isOpen_compl
  have key (W : Set C₀.manifold.space) (hW : IsOpen W) (e : C(W, C.manifold.space))
      (einj : Injective e)
      (hyp : ∀ w : W, ∃ p ∈ U, C₀.glue p = w.1 ∧ e w = C.glue (L p))
      (p : c₀.data.2.manifold) (hpU : p ∈ U)
      (hp : (manifoldModel (k + 1 + n)).IsInteriorPoint p) (hw : C₀.glue p ∈ W) :
      PreservesPointClass C₀.manifold C.manifold e einj ⟨C₀.glue p, hw⟩ η := by
    have hLp : (manifoldModel (k + 1 + n)).IsInteriorPoint (L p) :=
      ((hL p hpU).isInteriorPoint_iff h1).1 hp
    have nb (q : c₀.data.2.manifold) (hq : (manifoldModel (k + 1 + n)).IsInteriorPoint q) :
        q ∉ c₀.boundarySet := fun hb =>
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hq
    have only (q : c₀.data.2.manifold) (h : C₀.glue q = C₀.glue p) : q = p := by
      rcases (C₀.glue_eq_iff _ _).1 h with h | ⟨r, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact absurd (h ▸ bu r) (nb p hp)
      · exact absurd (h ▸ bl r) (nb p hp)
    have only' (z : c.data.2.manifold) (h : C.glue z = C.glue (L p)) : z = L p := by
      have nb' : L p ∉ (manifoldModel (k + 1 + n)).boundary c.data.2.manifold := fun hb =>
        (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hLp
      rcases (C.glue_eq_iff _ _).1 h with h | ⟨r, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · refine absurd ?_ nb'
        rw [h]
        exact (show mc.upper r ∈ upperFace c.data.2 from mc.range_upper ▸ mem_range_self r).1
      · refine absurd ?_ nb'
        rw [h]
        exact (show mc.lower r ∈ lowerFace c.data.2 from mc.range_lower ▸ mem_range_self r).1
    obtain ⟨u, hu⟩ := T.isQuotientCoveringMap.surjective (c₀.data.2.map p)
    have hu₀ : c₀.data.2.map p = T.proj u := hu.symm
    have hu₁ : c.data.2.map (L p) = T.proj (shrinkLift (k + 1) n u) :=
      (hmap p hpU).trans ((congrArg (shrinkTarget (k + 1) n) hu₀).trans (proj_shrinkLift (k + 1) n u).symm)
    have hS : U ∩ C₀.glue ⁻¹' W ∈ 𝓝 p :=
      (hU.inter (hW.preimage C₀.glue.continuous)).mem_nhds ⟨hpU, hw⟩
    obtain ⟨μ, ν, r, hr0, hμS, hμ, hνL, hνz, hrel⟩ := exists_simplex_comp_sub_mem
      (m := k + n) (by omega) (manifoldModel (k + 1 + n)) (dimensionCongr k n) L p hp (hL p hpU)
      _ hS
    obtain ⟨μ₀, r₀, hr₀, hμ₀, h₀⟩ := c₀.exists_local_simplex hl₀ (hz₀ ▸ hb₀)
      ⟨(p, u), hu₀⟩ (nb p hp)
    obtain ⟨μ₁, r₁, hr₁, hμ₁, h₁'⟩ := c.exists_local_simplex hl₁ (hz₁ ▸ hb₁)
      ⟨(L p, shrinkLift (k + 1) n u), hu₁⟩
      (fun hb => (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb hLp)
    have hrel' := hrel μ₁ r₁ hr₁ hμ₁
    have hsig := signs p hpU u hu₀ hu₁
    have hgg := generator_sub_mem_of_chart (manifoldModel (k + 1 + n)) (dimensionCongr k n)
      μ μ₀ hr0 hr₀ hμ hμ₀
    rw [← hz₀] at h₀
    rw [← hz₁] at h₁'
    set s₀ : ℤ := (o₀.sign ⟨(p, u), hu₀⟩ : ℤ) with hs₀
    set s₁ : ℤ := (o₁.sign ⟨(L p, shrinkLift (k + 1) n u), hu₁⟩ : ℤ) with hs₁
    set σ : ℤ := (SignType.sign (LinearMap.det
      (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
        mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p).toLinearMap) : ℤ)
      with hσ
    have coef : s₀ * σ = (η : ℤ) * s₁ := by
      have a : (η : ℤ) * η = 1 := congrArg Units.val (Int.units_mul_self η)
      have b : σ * σ = 1 := by
        have ne : LinearMap.det (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
            mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p).toLinearMap ≠ 0 :=
          (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective
            (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
              mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p).toLinearMap
            ((hL p hpU).mfderivToContinuousLinearEquiv h1).bijective)).ne_zero
        rw [hσ, ← _root_.Novikov.WallSurgery.Odd.signType_coe_mul]
        exact congrArg (fun s : SignType => (s : ℤ)) (sign_pos (mul_self_pos.2 ne))
      linear_combination (-(s₀ * σ)) * a + ((η : ℤ) * σ) * hsig.symm +
        ((η : ℤ) * s₁) * b
    have glue_maps : MapsTo C₀.glue ({p}ᶜ : Set c₀.data.2.manifold)
        ({C₀.glue p}ᶜ : Set C₀.manifold.space) := fun q hq h => hq (only q h)
    have glue_maps' : MapsTo C.glue ({L p}ᶜ : Set c.data.2.manifold)
        ({C.glue (L p)}ᶜ : Set C.manifold.space) := fun q hq h => hq (only' q h)
    have push_mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
        {A : Set X} {B : Set Y} (hf : MapsTo f A B) {N : ℕ} {a : Chains ℤ X N}
        (ha' : a ∈ LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ A N) :
        push ℤ f N a ∈ LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ B N := by
      obtain ⟨_, ⟨b, rfl⟩, s, hs', rfl⟩ := Submodule.mem_sup.1 ha'
      rw [map_add, push_boundary]
      exact Submodule.add_mem_sup ⟨_, rfl⟩ (push_supportedIn ℤ f hf _ hs')
    have A : w₀ - s₀ • push ℤ C₀.glue (k + n + 1) (generator μ) ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ ({C₀.glue p}ᶜ : Set C₀.manifold.space) (k + n + 1) := by
      have a : z₀ - s₀ • generator μ ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ ({p}ᶜ : Set c₀.data.2.manifold) (k + n + 1) := by
        have e : z₀ - s₀ • generator μ =
            (z₀ - s₀ • generator μ₀) - s₀ • (generator μ - generator μ₀) := by
          rw [smul_sub]
          abel
        rw [e]
        exact _root_.sub_mem h₀ (Submodule.smul_mem _ _ hgg)
      have b := push_mem C₀.glue glue_maps a
      rw [map_sub, map_zsmul] at b
      have c' : w₀ - push ℤ C₀.glue (k + n + 1) z₀ ∈
          LinearMap.range (boundary ℤ (k + n + 1)) ⊔
            supportedIn ℤ ({C₀.glue p}ᶜ : Set C₀.manifold.space) (k + n + 1) := by
        obtain ⟨b, hb, s', hs', eq⟩ := Submodule.mem_sup.1 hsub₀
        refine Submodule.mem_sup.2 ⟨b, hb, s', supportedComplex_mono
          (show C₀.glue '' c₀.boundarySet ⊆ ({C₀.glue p}ᶜ : Set C₀.manifold.space) from ?_) _ hs', eq⟩
        rintro _ ⟨q, hq, rfl⟩ h
        exact nb p hp (only q h ▸ hq)
      have s := add_mem c' b
      rwa [sub_add_sub_cancel] at s
    have B : w₁ - s₁ • push ℤ C.glue (k + n + 1) (generator μ₁) ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space) (k + n + 1) := by
      have b := push_mem C.glue glue_maps' h₁'
      rw [map_sub, map_zsmul] at b
      have c' : w₁ - push ℤ C.glue (k + n + 1) z₁ ∈
          LinearMap.range (boundary ℤ (k + n + 1)) ⊔
            supportedIn ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space) (k + n + 1) := by
        obtain ⟨b, hb, s', hs', eq⟩ := Submodule.mem_sup.1 hsub₁
        refine Submodule.mem_sup.2 ⟨b, hb, s', supportedComplex_mono
          (show C.glue '' c.boundarySet ⊆ ({C.glue (L p)}ᶜ : Set C.manifold.space) from ?_) _ hs', eq⟩
        rintro _ ⟨q, hq, rfl⟩ h
        rw [only' q h] at hq
        exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hq hLp
      have s := add_mem c' b
      rwa [sub_add_sub_cancel] at s
    have Cc : s₀ • push ℤ C.glue (k + n + 1) (generator ν) - (η : ℤ) • w₁ ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space) (k + n + 1) := by
      have a := push_mem C.glue glue_maps' hrel'
      rw [map_sub, map_zsmul] at a
      have e : s₀ • push ℤ C.glue (k + n + 1) (generator ν) - (η : ℤ) • w₁ =
          s₀ • (push ℤ C.glue (k + n + 1) (generator ν) -
              σ • push ℤ C.glue (k + n + 1) (generator μ₁)) -
            (η : ℤ) • (w₁ - s₁ • push ℤ C.glue (k + n + 1) (generator μ₁)) := by
        rw [smul_sub s₀, smul_sub (η : ℤ), smul_smul, smul_smul, coef]
        abel
      rw [e]
      exact _root_.sub_mem (Submodule.smul_mem _ _ a) (Submodule.smul_mem _ _ B)
    have hμW : Continuous fun a => (⟨C₀.glue (μ a), (hμS a).2⟩ : W) :=
      (C₀.glue.continuous.comp μ.continuous).subtype_mk _
    set μW : C(Simplex (k + n + 1), W) := ⟨_, hμW⟩ with hμWdef
    set w' : W := ⟨C₀.glue p, hw⟩ with hw'
    let val : C(W, C₀.manifold.space) := ⟨Subtype.val, continuous_subtype_val⟩
    have hbd : boundary ℤ (k + n) (generator μW) ∈ supportedIn ℤ ({w'}ᶜ : Set W) (k + n) := by
      refine boundary_generator_mem_compl μW w' fun a h => ?_
      have q : μ a = p := only _ (congrArg Subtype.val h)
      have r' := (hμ a).2
      rw [q, left_eq_add, smul_eq_zero] at r'
      exact (dimensionCongr k n).map_eq_zero_iff.1 (r'.resolve_left hr0.ne')
    have hcyc : (supportedComplex ℤ ({w'}ᶜ : Set W)).projection.f (k + n + 1)
        (s₀ • generator μW) ∈ (Relative.complex ℤ ({w'}ᶜ : Set W)).cycles (k + n + 1) := by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      change boundary ℤ (k + n) (s₀ • generator μW) ∈ _
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ hbd
    have hv : MapsTo val ({w'}ᶜ : Set W) ({w'.1}ᶜ : Set C₀.manifold.space) :=
      fun _ hy h => hy (Subtype.ext h)
    have hm : MapsTo e ({w'}ᶜ : Set W) ({e w'}ᶜ : Set C.manifold.space) :=
      fun _ hy h => hy (einj h)
    refine ⟨(Relative.complex ℤ ({w'}ᶜ : Set W)).cycleClass _ hcyc, ?_, ?_⟩
    · have c₁ : (supportedComplex ℤ ({w'.1}ᶜ : Set C₀.manifold.space)).projection.f (k + n + 1)
          (push ℤ val (k + n + 1) (s₀ • generator μW)) ∈
            (Relative.complex ℤ ({w'.1}ᶜ : Set C₀.manifold.space)).cycles (k + n + 1) :=
        ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ val hv) hcyc
      have c₂ : (supportedComplex ℤ ({w'.1}ᶜ : Set C₀.manifold.space)).projection.f (k + n + 1)
          w₀ ∈ (Relative.complex ℤ ({w'.1}ᶜ : Set C₀.manifold.space)).cycles (k + n + 1) :=
        ChainMap.maps_cycles _ hw₀
      refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
      change (Relative.complex ℤ ({w'.1}ᶜ : Set C₀.manifold.space)).cycleClass _ c₁ = _
      have pc : pointClassOf C₀.manifold w'.1 =
          (Relative.complex ℤ ({w'.1}ᶜ : Set C₀.manifold.space)).cycleClass _ c₂ := by
        unfold pointClassOf
        rw [hc₀]
        exact ChainMap.homologyMap_cycleClass _ _
      rw [pc]
      refine (relative_cycleClass_eq_zsmul _ _ _ _ 1 c₁ c₂ ?_).trans (one_smul ℤ _)
      have e' : push ℤ val (k + n + 1) (s₀ • generator μW) =
          s₀ • push ℤ C₀.glue (k + n + 1) (generator μ) := by
        rw [map_zsmul, push_generator, push_generator]
        rfl
      rw [one_smul, e', ← neg_sub]
      exact neg_mem A
    · have main : ∀ (z : C.manifold.space) (_ : z = C.glue (L p))
          (hm : MapsTo e ({w'}ᶜ : Set W) ({z}ᶜ : Set C.manifold.space)),
          (Relative.inducedMap ℤ ({w'}ᶜ : Set W) ({z}ᶜ : Set C.manifold.space) e hm).homologyMap
              (k + n + 1) ((Relative.complex ℤ ({w'}ᶜ : Set W)).cycleClass _ hcyc) =
            (η : ℤ) • pointClassOf C.manifold z := by
        rintro z rfl hm
        have c₁ : (supportedComplex ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space)).projection.f
            (k + n + 1) (push ℤ e (k + n + 1) (s₀ • generator μW)) ∈
              (Relative.complex ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space)).cycles (k + n + 1) :=
          ChainMap.maps_cycles (Relative.inducedMap ℤ _ _ e hm) hcyc
        have c₂ : (supportedComplex ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space)).projection.f
            (k + n + 1) w₁ ∈
              (Relative.complex ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space)).cycles (k + n + 1) :=
          ChainMap.maps_cycles _ hw₁
        refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
        change (Relative.complex ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space)).cycleClass _ c₁ = _
        have pc : pointClassOf C.manifold (C.glue (L p)) =
            (Relative.complex ℤ ({C.glue (L p)}ᶜ : Set C.manifold.space)).cycleClass _ c₂ := by
          unfold pointClassOf
          rw [hc₁]
          exact ChainMap.homologyMap_cycleClass _ _
        rw [pc]
        refine relative_cycleClass_eq_zsmul _ _ _ _ (η : ℤ) c₁ c₂ ?_
        have e' : push ℤ e (k + n + 1) (s₀ • generator μW) =
            s₀ • push ℤ C.glue (k + n + 1) (generator ν) := by
          rw [map_zsmul, push_generator, push_generator]
          refine congrArg (fun τ => s₀ • generator τ) (ContinuousMap.ext fun a => ?_)
          change e ⟨C₀.glue (μ a), (hμS a).2⟩ = C.glue (ν a)
          rw [hνL a]
          exact value W e hyp (μ a) (hμS a).1 (hμS a).2
        rw [e']
        exact Cc
      exact main (e w') (value W e hyp p hpU hw) hm
  intro W hW e einj hyp w
  have : LocallyConnectedSpace C₀.manifold.space :=
    ChartedSpace.locallyConnectedSpace (Fin (k + n + 1) → ℝ) _
  set N := connectedComponentIn W w.1 with hN
  have Nsub : N ⊆ W := connectedComponentIn_subset _ _
  have No : IsOpen N := hW.connectedComponentIn
  set eN : C(N, C.manifold.space) := e.comp ⟨inclusion Nsub, continuous_inclusion Nsub⟩ with heN
  have eNinj : Injective eN := einj.comp (inclusion_injective Nsub)
  have hypN : ∀ z : N, ∃ p ∈ U, C₀.glue p = z.1 ∧ eN z = C.glue (L p) := fun z =>
    hyp (inclusion Nsub z)
  obtain ⟨ε, hε⟩ := exists_preservesPointClass_sign C₀.manifold C.manifold N No
    isPreconnected_connectedComponentIn eN (openE N No eN eNinj hypN)
  obtain ⟨p, hpU, hpw, -⟩ := hyp w
  have wN : w.1 ∈ N := mem_connectedComponentIn w.2
  obtain ⟨q, ⟨hqU, hqN⟩, hq⟩ := exists_isInteriorPoint_mem (manifoldModel (k + 1 + n))
    (U ∩ C₀.glue ⁻¹' N) (hU.inter (No.preimage C₀.glue.continuous)) p
    ⟨hpU, by rw [mem_preimage, hpw]; exact wN⟩
  have at_q := key N No eN eNinj hypN q hqU hq hqN
  have same : ε = η := preservesPointClass_unit_unique C₀.manifold C.manifold N No eN eNinj _ _ _
    (hε ⟨C₀.glue q, hqN⟩) at_q
  exact PreservesPointClass.of_restrict Nsub e einj ⟨w.1, wN⟩ η (same ▸ hε ⟨w.1, wN⟩)

end Novikov.WallSurgery.Tori
