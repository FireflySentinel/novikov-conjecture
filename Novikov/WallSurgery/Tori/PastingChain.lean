module

public import Novikov.WallSurgery.Tori.PastingLocal
public import Novikov.WallSurgery.Tori.CobordismPaste
public import Novikov.WallSurgery.Tori.Signature.Chain
public import Novikov.WallSurgery.Tori.DegreeData
public import Novikov.WallSurgery.Normal.Compose
public import Novikov.WallSurgery.Realization.ComposeCobordism
public import Novikov.WallSurgery.Tori.PastingCompatible

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation
  BundleOrientation IsNormalFrame framingAt)
open _root_.Novikov.WallSurgery.Odd (detSign detSign_coe frameAt isNormalFrame_frameAt
  exists_frame_change pointBoundaries signType_coe_mul det_framingAt_ne_zero framingAt_comp)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open scoped Manifold ContDiff

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.exists_isFundamentalChain_any (h : 5 ≤ k + n) (c : Cobordism y y') :
    ∃ z, c.IsFundamentalChain z := by
  have hm : k + 1 + n = k + n + 1 := by omega
  have key : ∀ (m : ℕ) (hm : k + 1 + n = m),
      ∃ g : ContinuousMap.HomotopyEquiv
          ((manifoldModel m).boundary
            (hm ▸ c.normalMap : Normal.NormalMap.{0} c.data.1.bundle m).manifold)
          (targetBoundary (k + 1) n : Set (Target (k + 1) n)),
        ∀ x, (g.toFun x).1 =
          (hm ▸ c.normalMap : Normal.NormalMap.{0} c.data.1.bundle m).map x.1 := by
    intro m hm
    subst hm
    exact c.exists_boundaryEquiv
  obtain ⟨g, hg⟩ := key (k + n + 1) hm
  obtain ⟨d, hf⟩ := exists_degreeOneData_of_boundaryEquiv (N := k + n) hm (by omega) _ _ _ _ _ g hg
  exact c.exists_isFundamentalChain_of_degreeOneData (N := k + n + 1) (M := k + n) hm rfl
    (ContinuousLinearEquiv.refl ℝ (Fin (k + n + 1) → ℝ))
    (fun v _ _ hij => congrArg v (Fin.ext hij.symm)) _ (eqRec_heq _ _) d hf

theorem sign_det_framingAt_of_homotopic {Y M E H : Type*} [TopologicalSpace Y]
    [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
    {ξ : ProjectionBundle Y} {φ : C(M, Y)} {s : ℕ} {F F' : StableFraming J (ξ.pullback φ) s}
    (h : F.Homotopic F') (m : M) (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ))
    (hβ : IsNormalFrame ξ (φ m) β) :
    SignType.sign (LinearMap.det (framingAt F m β)) =
      SignType.sign (LinearMap.det (framingAt F' m β)) :=
  _root_.Novikov.WallSurgery.Odd.sign_det_framingAt_of_stablyHomotopic
    (_root_.Novikov.WallSurgery.Normal.stablyHomotopic_of_homotopic h) m β hβ

theorem Cobordism.PastedSide.det_frame_pos {a b : StructureRep k n} {c : Cobordism a b}
    {d : Cobordism y y''} (S : c.PastedSide d) (w : c.data.2.manifold) (hw : w ∉ c.boundarySet) :
    0 < (S.frame (1, w)).det := by
  have hc : Continuous fun t : unitInterval => (S.frame (t, w)).det :=
    ContinuousLinearMap.continuous_det.comp
      (S.continuousOn_frame.comp_continuous (continuous_id.prodMk continuous_const) fun _ => hw)
  have h0 : (S.frame (0, w)).det = 1 := by
    rw [S.frame_zero w hw]
    exact LinearMap.det_id
  by_contra h
  have h1 : (S.frame (1, w)).det < 0 :=
    lt_of_le_of_ne (not_lt.1 h) (S.det_frame 1 w hw)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0) ⟨1, h1.le⟩
    ⟨0, h0.symm ▸ zero_le_one⟩
  exact S.det_frame t w hw ht

theorem Cobordism.PastedSide.exists_shift_unit {a b : StructureRep k n} {c : Cobordism a b}
    {d : Cobordism y y''} (S : c.PastedSide d)
    (oc : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c.data.2.map)
    (εc : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) c.data.1.bundle)
    (hc : ∀ (x : Cover (targetCover (k + 1) n) c.data.2.map) β,
      IsNormalFrame c.data.1.bundle (c.data.2.map x.1.1) β →
        (oc.sign x : ℤ) = εc.sign x.1.2 β *
          (SignType.sign (LinearMap.det (framingAt c.data.2.framing x.1.1 β)) : ℤ))
    (od : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) d.data.2.map)
    (εd : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) d.data.1.bundle)
    (hd : ∀ (x : Cover (targetCover (k + 1) n) d.data.2.map) β,
      IsNormalFrame d.data.1.bundle (d.data.2.map x.1.1) β →
        (od.sign x : ℤ) = εd.sign x.1.2 β *
          (SignType.sign (LinearMap.det (framingAt d.data.2.framing x.1.1 β)) : ℤ)) :
    ∃ δ : ℤˣ, (∀ w ∉ c.boundarySet, ∀ x : Cover (targetCover (k + 1) n) c.data.2.map,
      x.1.1 = w → ∀ x' : Cover (targetCover (k + 1) n) d.data.2.map, x'.1.1 = S.incl w →
        od.sign x' * detSign (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl w).det =
          δ * oc.sign x) ∧
      IsShiftUnit S.fold S.framingIso.bundleMap S.shift S.framingIso.rank_add S.rank_eq
        εc εd δ := by
  revert oc εc hc od εd hd
  set U := targetCover (k + 1) n with hU
  set ξc := c.data.1.bundle with hξc
  set ξd := d.data.1.bundle with hξd
  set η := S.coefficient.bundle with hη
  intro oc εc hc od εd hd
  have : PreconnectedSpace U.space := inferInstance
  have hΦ : ∀ u : U.space, U.proj ((S.fold (U.proj u)).1, (u : Disc (k + 1) × (Fin n → ℝ)).2) =
      S.fold (U.proj u) := fun u => by
    refine Prod.ext rfl ?_
    change torusMk ((u : Disc (k + 1) × (Fin n → ℝ))).2 = (S.fold (U.proj u)).2
    rw [S.torus_fold]
    rfl
  let Φ : U.space → U.space := fun u =>
    ((S.fold (U.proj u)).1, (u : Disc (k + 1) × (Fin n → ℝ)).2)
  have Φc : Continuous Φ :=
    (continuous_fst.comp (S.fold.continuous.comp U.proj.continuous)).prodMk continuous_snd
  have hrank : ξd.rank = η.rank := S.rank_eq
  let Er : (Fin η.rank → ℝ) ≃L[ℝ] (Fin ξd.rank → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hrank)).toContinuousLinearEquiv
  let Es : (Fin S.stab → ℝ) ≃L[ℝ] (Fin d.data.2.stab → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr S.stab_eq)).toContinuousLinearEquiv
  let sx := c.data.2.stab + S.framingIso.extra
  have hradd : ξc.rank + sx = η.rank + S.stab := S.framingIso.rank_add
  let r : ((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) ≃ₗ[ℝ] ((Fin η.rank → ℝ) × (Fin S.stab → ℝ)) :=
    ((appendStab ξc.rank sx).toLinearEquiv.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hradd.symm))).trans
      (appendStab η.rank S.stab).toLinearEquiv.symm
  let βη : (p : Target (k + 1) n) → ((Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ)) →
      (Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ) := fun p βd =>
    (S.shift p).comp (βd.comp Er.toContinuousLinearMap)
  have nη : ∀ p βd, IsNormalFrame ξd (S.fold p) βd → IsNormalFrame η p (βη p βd) := by
    intro p βd hβ
    have mem : ∀ v, ξd.proj (S.fold p) (βd (Er v)) = βd (Er v) := fun v => hβ.2 _
    refine ⟨fun a b hab => ?_, fun v => ?_⟩
    · exact Er.injective (hβ.1 ((S.bijOn_shift p).injOn (mem a) (mem b) hab))
    · change η.proj p (S.shift p (βd (Er v))) = S.shift p (βd (Er v))
      rw [S.proj_shift, mem]
  have inRange : ∀ (p : Target (k + 1) n) (β : (Fin η.rank → ℝ) →L[ℝ] (Fin η.amb → ℝ)),
      IsNormalFrame η p β → ∀ v, η.proj p v = v → ∃ a, β a = v := by
    intro p β hβ v hv
    have h1 : LinearMap.range β.toLinearMap = LinearMap.range (η.proj p).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨a, rfl⟩
        exact ⟨β a, hβ.2 a⟩
      · rw [LinearMap.finrank_range_of_inj (f := β.toLinearMap) hβ.1, Module.finrank_fin_fun,
          η.finrank_range]
    have h2 : v ∈ LinearMap.range (η.proj p).toLinearMap := ⟨v, hv⟩
    rw [← h1] at h2
    exact h2
  let B := fun p => S.framingIso.bundleMap p
  have Bfib : ∀ p (βc : (Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ)), IsNormalFrame ξc p βc →
      ∀ a : (Fin ξc.rank → ℝ) × (Fin sx → ℝ), η.proj p (B p (βc a.1, a.2)).1 =
        (B p (βc a.1, a.2)).1 := fun p βc hβ a =>
    (S.framingIso.bijOn_bundleMap p).mapsTo (show ξc.proj p (βc a.1) = βc a.1 from hβ.2 _)
  have exMat : ∀ p βc βd, IsNormalFrame ξc p βc → IsNormalFrame ξd (S.fold p) βd →
      ∃ M : ((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) →ₗ[ℝ] ((Fin η.rank → ℝ) × (Fin S.stab → ℝ)),
        ∀ a, βη p βd (M a).1 = (B p (βc a.1, a.2)).1 ∧ (M a).2 = (B p (βc a.1, a.2)).2 := by
    intro p βc βd hc' hd'
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (βη p βd).toLinearMap
      (LinearMap.ker_eq_bot.2 (nη p βd hd').1)
    let Bl : ((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) →ₗ[ℝ]
        ((Fin η.amb → ℝ) × (Fin S.stab → ℝ)) :=
      (B p).toLinearMap ∘ₗ βc.toLinearMap.prodMap LinearMap.id
    refine ⟨L.prodMap LinearMap.id ∘ₗ Bl, fun a => ⟨?_, rfl⟩⟩
    obtain ⟨b, hb⟩ := inRange p _ (nη p βd hd') _ (Bfib p βc hc' a)
    change βη p βd (L (B p (βc a.1, a.2)).1) = (B p (βc a.1, a.2)).1
    rw [← hb, show L (βη p βd b) = b from LinearMap.congr_fun hL b]
  choose! Mat hMat using exMat
  let N : Target (k + 1) n → ((Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ)) →
      ((Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ)) →
      (((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) →ₗ[ℝ] ((Fin ξc.rank → ℝ) × (Fin sx → ℝ))) :=
    fun p βc βd => r.symm.toLinearMap ∘ₗ Mat p βc βd
  have matEq : ∀ p βc βd, IsNormalFrame ξc p βc → IsNormalFrame ξd (S.fold p) βd →
      ∀ (M : ((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) →ₗ[ℝ] ((Fin η.rank → ℝ) × (Fin S.stab → ℝ))),
        (∀ a, βη p βd (M a).1 = (B p (βc a.1, a.2)).1 ∧ (M a).2 = (B p (βc a.1, a.2)).2) →
        Mat p βc βd = M := by
    intro p βc βd hc' hd' M hM
    refine LinearMap.ext fun a => Prod.ext ((nη p βd hd').1 ?_) ?_
    · rw [(hMat p βc βd hc' hd' a).1, (hM a).1]
    · rw [(hMat p βc βd hc' hd' a).2, (hM a).2]
  have Ndet : ∀ p βc βd, IsNormalFrame ξc p βc → IsNormalFrame ξd (S.fold p) βd →
      LinearMap.det (N p βc βd) ≠ 0 := by
    intro p βc βd hc' hd'
    have inj : Injective (Mat p βc βd) := fun a a' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have f1 : (B p (βc a.1, a.2)).1 = (B p (βc a'.1, a'.2)).1 := by
        rw [← (hMat p βc βd hc' hd' a).1, ← (hMat p βc βd hc' hd' a').1, e1]
      have f2 : (B p (βc a.1, a.2)).2 = (B p (βc a'.1, a'.2)).2 := by
        rw [← (hMat p βc βd hc' hd' a).2, ← (hMat p βc βd hc' hd' a').2, e2]
      have f := (S.framingIso.bijOn_bundleMap p).injOn
        (x₁ := (βc a.1, a.2)) (show ξc.proj p (βc a.1) = βc a.1 from hc'.2 _)
        (x₂ := (βc a'.1, a'.2)) (show ξc.proj p (βc a'.1) = βc a'.1 from hc'.2 _) (Prod.ext f1 f2)
      exact Prod.ext (hc'.1 (congrArg (fun q : (Fin ξc.amb → ℝ) × (Fin sx → ℝ) => q.1) f))
        (congrArg (fun q : (Fin ξc.amb → ℝ) × (Fin sx → ℝ) => q.2) f)
    have inj' : Injective (N p βc βd) := r.symm.injective.comp inj
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ inj')).ne_zero
  let bracket : U.space → ((Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ)) →
      ((Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ)) → ℤˣ := fun u βc βd =>
    εc.sign u βc * εd.sign (Φ u) βd * detSign (LinearMap.det (N (U.proj u) βc βd))
  have pΦ : ∀ u : U.space, U.proj (Φ u) = S.fold (U.proj u) := hΦ
  have indep : ∀ u βc βd βc' βd', IsNormalFrame ξc (U.proj u) βc →
      IsNormalFrame ξd (S.fold (U.proj u)) βd → IsNormalFrame ξc (U.proj u) βc' →
      IsNormalFrame ξd (S.fold (U.proj u)) βd' → bracket u βc' βd' = bracket u βc βd := by
    intro u βc βd βc' βd' h1 h2 h3 h4
    obtain ⟨g, hg⟩ := exists_frame_change h1 h3
    obtain ⟨q, hq⟩ := exists_frame_change h2 h4
    have hg0 : LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
    have hq0 : LinearMap.det q.toContinuousLinearMap.toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' q.toLinearEquiv).ne_zero
    set q' : (Fin η.rank → ℝ) ≃L[ℝ] (Fin η.rank → ℝ) := Er.trans (q.trans Er.symm) with hq'
    have dq : LinearMap.det q'.toContinuousLinearMap.toLinearMap =
        LinearMap.det q.toContinuousLinearMap.toLinearMap := by
      have e : q'.toContinuousLinearMap.toLinearMap =
          Er.toLinearEquiv.symm.toLinearMap ∘ₗ q.toContinuousLinearMap.toLinearMap ∘ₗ
            Er.toLinearEquiv.symm.symm.toLinearMap := rfl
      rw [e, LinearMap.det_conj]
    have eη : βη (U.proj u) βd' = (βη (U.proj u) βd).comp q'.toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun v => ?_
      change S.shift (U.proj u) (βd' (Er v)) =
        S.shift (U.proj u) (βd (Er (Er.symm (q (Er v)))))
      rw [hq, Er.apply_symm_apply]
      rfl
    have eM : Mat (U.proj u) βc' βd' =
        (q'.symm.toLinearEquiv.toLinearMap.prodMap LinearMap.id) ∘ₗ
          Mat (U.proj u) βc βd ∘ₗ
            (g.toLinearEquiv.toLinearMap.prodMap LinearMap.id) := by
      refine matEq _ _ _ h3 h4 _ fun a => ?_
      have h := hMat (U.proj u) βc βd h1 h2 (g a.1, a.2)
      have ea : βc' a.1 = βc (g a.1) := by
        rw [hg]
        rfl
      refine ⟨?_, ?_⟩
      · change βη (U.proj u) βd' (q'.symm (Mat (U.proj u) βc βd (g a.1, a.2)).1) = _
        rw [eη, ea]
        change βη (U.proj u) βd (q' (q'.symm _)) = _
        rw [q'.apply_symm_apply]
        exact h.1
      · change (Mat (U.proj u) βc βd (g a.1, a.2)).2 = _
        rw [ea]
        exact h.2
    have dN : LinearMap.det (N (U.proj u) βc' βd') =
        LinearMap.det q'.symm.toContinuousLinearMap.toLinearMap *
          LinearMap.det (N (U.proj u) βc βd) *
          LinearMap.det g.toContinuousLinearMap.toLinearMap := by
      have e : N (U.proj u) βc' βd' =
          (r.symm.toLinearMap ∘ₗ
            (q'.symm.toLinearEquiv.toLinearMap.prodMap LinearMap.id) ∘ₗ
              r.symm.symm.toLinearMap) ∘ₗ N (U.proj u) βc βd ∘ₗ
                (g.toLinearEquiv.toLinearMap.prodMap LinearMap.id) := by
        refine LinearMap.ext fun a => ?_
        change r.symm (Mat (U.proj u) βc' βd' a) = _
        rw [eM]
        change _ = r.symm ((q'.symm.toLinearEquiv.toLinearMap.prodMap LinearMap.id)
          (r (r.symm (Mat (U.proj u) βc βd (g a.1, a.2)))))
        rw [r.apply_symm_apply]
        rfl
      rw [e, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_prodMap,
        LinearMap.det_prodMap]
      simp only [LinearMap.det_id, mul_one, mul_assoc]
      rfl
    have qs : (detSign (LinearMap.det q'.symm.toContinuousLinearMap.toLinearMap) : ℤˣ) =
        detSign (LinearMap.det q.toContinuousLinearMap.toLinearMap) := by
      have h : LinearMap.det q'.symm.toContinuousLinearMap.toLinearMap *
          LinearMap.det q'.toContinuousLinearMap.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have e : q'.symm.toContinuousLinearMap.toLinearMap ∘ₗ
            q'.toContinuousLinearMap.toLinearMap = LinearMap.id :=
          LinearMap.ext fun v => q'.symm_apply_apply v
        rw [e, LinearMap.det_id]
      rw [dq] at h
      have s0 := left_ne_zero_of_mul_eq_one h
      refine Units.ext ?_
      rw [detSign_coe s0, detSign_coe hq0]
      have h' := congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) h
      simp only [signType_coe_mul, sign_one, SignType.coe_one] at h'
      have s2 := _root_.Novikov.WallSurgery.Odd.signType_coe_mul_self hq0
      linear_combination ((SignType.sign (LinearMap.det q.toContinuousLinearMap.toLinearMap) :
        SignType) : ℤ) * h' - ((SignType.sign (LinearMap.det
          q'.symm.toContinuousLinearMap.toLinearMap) : SignType) : ℤ) * s2
    have s1 : εc.sign u βc' = εc.sign u βc *
        detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) := by
      refine Units.ext ?_
      rw [hg, Units.val_mul, detSign_coe hg0]
      exact εc.frame_change u βc g h1
    have s2 : εd.sign (Φ u) βd' = εd.sign (Φ u) βd *
        detSign (LinearMap.det q.toContinuousLinearMap.toLinearMap) := by
      refine Units.ext ?_
      rw [hq, Units.val_mul, detSign_coe hq0]
      exact εd.frame_change (Φ u) βd q (by rw [pΦ]; exact h2)
    have s3 : detSign (LinearMap.det (N (U.proj u) βc' βd')) =
        detSign (LinearMap.det q.toContinuousLinearMap.toLinearMap) *
          detSign (LinearMap.det (N (U.proj u) βc βd)) *
          detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) := by
      have n0 := Ndet (U.proj u) βc βd h1 h2
      have a0 : LinearMap.det q'.symm.toContinuousLinearMap.toLinearMap ≠ 0 :=
        (LinearEquiv.isUnit_det' q'.symm.toLinearEquiv).ne_zero
      rw [dN, detSign_mul (mul_ne_zero a0 n0) hg0, detSign_mul a0 n0, qs]
    change εc.sign u βc' * εd.sign (Φ u) βd' * detSign (LinearMap.det (N (U.proj u) βc' βd')) =
      εc.sign u βc * εd.sign (Φ u) βd * detSign (LinearMap.det (N (U.proj u) βc βd))
    rw [s1, s2, s3]
    have sq : ∀ e : ℤˣ, e * e = 1 := Int.units_mul_self
    generalize detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) = G
    generalize detSign (LinearMap.det q.toContinuousLinearMap.toLinearMap) = Q
    calc εc.sign u βc * G * (εd.sign (Φ u) βd * Q) *
          (Q * detSign (LinearMap.det (N (U.proj u) βc βd)) * G)
        = εc.sign u βc * εd.sign (Φ u) βd * detSign (LinearMap.det (N (U.proj u) βc βd)) *
            ((G * G) * (Q * Q)) := by ac_rfl
      _ = _ := by rw [sq, sq, mul_one, mul_one]
  let fc : U.space → (Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ) := fun u =>
    frameAt (ξ := ξc) (U.proj u)
  let fd : U.space → (Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ) := fun u =>
    frameAt (ξ := ξd) (S.fold (U.proj u))
  let δ : U.space → ℤˣ := fun u => bracket u (fc u) (fd u)
  have δlc : IsLocallyConstant δ := by
    refine (IsLocallyConstant.iff_eventually_eq δ).2 fun u₀ => ?_
    set bc : U.space → (Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ) := fun u =>
      (ξc.proj (U.proj u)).comp (fc u₀) with hbc
    set bd : U.space → (Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ) := fun u =>
      (ξd.proj (S.fold (U.proj u))).comp (fd u₀) with hbd
    have bcc : Continuous bc :=
      (ξc.proj.continuous.comp U.proj.continuous).clm_comp continuous_const
    have bdc : Continuous bd :=
      (ξd.proj.continuous.comp (S.fold.continuous.comp U.proj.continuous)).clm_comp
        continuous_const
    have bc0 : bc u₀ = fc u₀ :=
      ContinuousLinearMap.ext fun v => (isNormalFrame_frameAt (ξ := ξc) (U.proj u₀)).2 v
    have bd0 : bd u₀ = fd u₀ :=
      ContinuousLinearMap.ext fun v => (isNormalFrame_frameAt (ξ := ξd) (S.fold (U.proj u₀))).2 v
    have nc : ∀ᶠ u in 𝓝 u₀, IsNormalFrame ξc (U.proj u) (bc u) := by
      have h : {f : (Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ) | Injective f} ∈ 𝓝 (bc u₀) := by
        rw [bc0]
        exact ContinuousLinearMap.isOpen_injective.mem_nhds (isNormalFrame_frameAt (ξ := ξc) _).1
      filter_upwards [bcc.continuousAt h] with u hu
      exact ⟨hu, fun v => DFunLike.congr_fun (ξc.idem (U.proj u)) (fc u₀ v)⟩
    have nd : ∀ᶠ u in 𝓝 u₀, IsNormalFrame ξd (S.fold (U.proj u)) (bd u) := by
      have h : {f : (Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ) | Injective f} ∈ 𝓝 (bd u₀) := by
        rw [bd0]
        exact ContinuousLinearMap.isOpen_injective.mem_nhds (isNormalFrame_frameAt (ξ := ξd) _).1
      filter_upwards [bdc.continuousAt h] with u hu
      exact ⟨hu, fun v => DFunLike.congr_fun (ξd.idem (S.fold (U.proj u))) (fd u₀ v)⟩
    have signc : ∀ᶠ u in 𝓝 u₀, εc.sign u (bc u) = εc.sign u₀ (bc u₀) := by
      have h := εc.isLocallyConstant.eventually_eq
        (⟨(u₀, bc u₀), bc0 ▸ isNormalFrame_frameAt (ξ := ξc) _⟩ :
          {p : U.space × ((Fin ξc.rank → ℝ) →L[ℝ] (Fin ξc.amb → ℝ)) //
            IsNormalFrame ξc (U.proj p.1) p.2})
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      have ht : Tendsto (fun u => (u, bc u)) (𝓝 u₀) (𝓝 (u₀, bc u₀)) :=
        (continuous_id.prodMk bcc).continuousAt
      filter_upwards [ht.eventually h, nc] with u h1 h2
      exact h1 ⟨(u, bc u), h2⟩ rfl
    have signd : ∀ᶠ u in 𝓝 u₀, εd.sign (Φ u) (bd u) = εd.sign (Φ u₀) (bd u₀) := by
      have h := εd.isLocallyConstant.eventually_eq
        (⟨(Φ u₀, bd u₀), by
          rw [pΦ, bd0]
          exact isNormalFrame_frameAt (ξ := ξd) _⟩ :
          {p : U.space × ((Fin ξd.rank → ℝ) →L[ℝ] (Fin ξd.amb → ℝ)) //
            IsNormalFrame ξd (U.proj p.1) p.2})
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      have ht : Tendsto (fun u => (Φ u, bd u)) (𝓝 u₀) (𝓝 (Φ u₀, bd u₀)) :=
        (Φc.prodMk bdc).continuousAt
      filter_upwards [ht.eventually h, nd] with u h1 h2
      exact h1 ⟨(Φ u, bd u), by rw [pΦ]; exact h2⟩ rfl
    have signN : ∀ᶠ u in 𝓝 u₀, detSign (LinearMap.det (N (U.proj u) (bc u) (bd u))) =
        detSign (LinearMap.det (N (U.proj u₀) (bc u₀) (bd u₀))) := by
      have c0 : IsNormalFrame ξc (U.proj u₀) (bc u₀) := bc0 ▸ isNormalFrame_frameAt (ξ := ξc) _
      have d0 : IsNormalFrame ξd (S.fold (U.proj u₀)) (bd u₀) :=
        bd0 ▸ isNormalFrame_frameAt (ξ := ξd) _
      obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
        (βη (U.proj u₀) (bd u₀)).toLinearMap (LinearMap.ker_eq_bot.2 (nη _ _ d0).1)
      let Lc : (Fin η.amb → ℝ) →L[ℝ] (Fin η.rank → ℝ) := L.toContinuousLinearMap
      let Kf : U.space → (Fin η.rank → ℝ) →L[ℝ] (Fin η.rank → ℝ) := fun u =>
        Lc.comp (βη (U.proj u) (bd u))
      have βc' : Continuous fun u => βη (U.proj u) (bd u) :=
        (S.shift.continuous.comp U.proj.continuous).clm_comp (bdc.clm_comp continuous_const)
      have Kc : Continuous fun u => (Kf u).det :=
        ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp βc')
      have K0 : (Kf u₀).det = 1 := by
        change LinearMap.det (L ∘ₗ (βη (U.proj u₀) (bd u₀)).toLinearMap) = 1
        rw [hL, LinearMap.det_id]
      let Mf : U.space → ((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) →L[ℝ]
          ((Fin η.rank → ℝ) × (Fin S.stab → ℝ)) := fun u =>
        (Lc.prodMap (ContinuousLinearMap.id ℝ (Fin S.stab → ℝ))).comp
          ((B (U.proj u)).comp
            ((bc u).prodMap (ContinuousLinearMap.id ℝ (Fin sx → ℝ))))
      let rc : ((Fin η.rank → ℝ) × (Fin S.stab → ℝ)) →L[ℝ]
          ((Fin ξc.rank → ℝ) × (Fin sx → ℝ)) := r.symm.toLinearMap.toContinuousLinearMap
      have Mc : Continuous fun u => (rc.comp (Mf u)).det := by
        refine ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp ?_)
        refine continuous_const.clm_comp ?_
        refine (S.framingIso.bundleMap.continuous.comp U.proj.continuous).clm_comp ?_
        exact (ContinuousLinearMap.prodMapL ℝ (Fin ξc.rank → ℝ) (Fin ξc.amb → ℝ) (Fin sx → ℝ)
          (Fin sx → ℝ)).continuous.comp (bcc.prodMk continuous_const)
      have rel : ∀ u, IsNormalFrame ξc (U.proj u) (bc u) →
          IsNormalFrame ξd (S.fold (U.proj u)) (bd u) →
          (rc.comp (Mf u)).det = (Kf u).det * LinearMap.det (N (U.proj u) (bc u) (bd u)) := by
        intro u h1 h2
        have e : (rc.comp (Mf u)).toLinearMap =
            (r.symm.toLinearMap ∘ₗ ((Kf u).toLinearMap.prodMap LinearMap.id) ∘ₗ
              r.symm.symm.toLinearMap) ∘ₗ N (U.proj u) (bc u) (bd u) := by
          refine LinearMap.ext fun a => ?_
          change r.symm (L (B (U.proj u) (bc u a.1, a.2)).1, (B (U.proj u) (bc u a.1, a.2)).2) =
            r.symm (((Kf u).toLinearMap.prodMap LinearMap.id)
              (r (r.symm (Mat (U.proj u) (bc u) (bd u) a))))
          rw [r.apply_symm_apply]
          refine congrArg r.symm (Prod.ext ?_ (hMat _ _ _ h1 h2 a).2.symm)
          change L (B (U.proj u) (bc u a.1, a.2)).1 =
            L (βη (U.proj u) (bd u) (Mat (U.proj u) (bc u) (bd u) a).1)
          rw [(hMat _ _ _ h1 h2 a).1]
        change LinearMap.det (rc.comp (Mf u)).toLinearMap = _
        rw [e, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id,
          mul_one]
      have n0 := Ndet _ _ _ c0 d0
      have m0 : (rc.comp (Mf u₀)).det ≠ 0 := by
        rw [rel u₀ c0 d0, K0, one_mul]
        exact n0
      have Kpos : ∀ᶠ u in 𝓝 u₀, 0 < (Kf u).det :=
        Kc.continuousAt.eventually_const_lt
          (show (0 : ℝ) < (Kf u₀).det by rw [K0]; exact one_pos)
      filter_upwards [nc, nd, Kpos, eventually_detSign Mc.continuousAt m0] with u h1 h2 h3 h4
      have s : ∀ v, IsNormalFrame ξc (U.proj v) (bc v) →
          IsNormalFrame ξd (S.fold (U.proj v)) (bd v) → 0 < (Kf v).det →
          detSign (rc.comp (Mf v)).det = detSign (LinearMap.det (N (U.proj v) (bc v) (bd v))) := by
        intro v a1 a2 a3
        rw [rel v a1 a2, detSign_mul a3.ne' (Ndet _ _ _ a1 a2),
          show detSign (Kf v).det = 1 from ite_eq_left a3, one_mul]
      rw [← s u h1 h2 h3, ← s u₀ c0 d0 (by rw [K0]; exact one_pos), h4.2]
    filter_upwards [nc, nd, signc, signd, signN] with u h1 h2 h3 h4 h5
    have c0 : IsNormalFrame ξc (U.proj u₀) (bc u₀) := bc0 ▸ isNormalFrame_frameAt (ξ := ξc) _
    have d0 : IsNormalFrame ξd (S.fold (U.proj u₀)) (bd u₀) :=
      bd0 ▸ isNormalFrame_frameAt (ξ := ξd) _
    have e1 : δ u = bracket u (bc u) (bd u) :=
      indep u _ _ _ _ h1 h2 (isNormalFrame_frameAt _) (isNormalFrame_frameAt _)
    have e2 : δ u₀ = bracket u₀ (bc u₀) (bd u₀) :=
      indep u₀ _ _ _ _ c0 d0 (isNormalFrame_frameAt _) (isNormalFrame_frameAt _)
    rw [e1, e2]
    change εc.sign u (bc u) * εd.sign (Φ u) (bd u) * detSign _ =
      εc.sign u₀ (bc u₀) * εd.sign (Φ u₀) (bd u₀) * detSign _
    rw [h3, h4, h5]
  obtain ⟨u₀⟩ := (inferInstance : Nonempty U.space)
  refine ⟨δ u₀, fun w hw x hx x' hx' => ?_, fun u u' h2 hp βc βd h1 h3 M hM => ?_⟩
  swap
  · have hu : u' = Φ u := by
      refine Prod.ext (Subtype.ext ?_) h2
      exact congrArg (fun p : Target (k + 1) n => (p.1 : EuclideanSpace ℝ (Fin (k + 1)))) hp
    subst hu
    have h4 : IsNormalFrame ξd (S.fold (U.proj u)) βd := pΦ u ▸ h3
    have hMat' : Mat (U.proj u) βc βd = M := matEq _ _ _ h1 h4 M hM
    have e := δlc.apply_eq_of_preconnectedSpace u u₀
    rw [← e]
    change εc.sign u βc * εd.sign (Φ u) βd * detSign (LinearMap.det (r.symm.toLinearMap ∘ₗ M)) =
      bracket u (fc u) (fd u)
    rw [← hMat']
    exact indep u (fc u) (fd u) βc βd (isNormalFrame_frameAt (ξ := ξc) (U.proj u))
      (isNormalFrame_frameAt (ξ := ξd) (S.fold (U.proj u))) h1 h4
  set u := x.1.2 with hu
  set p := c.data.2.map w with hp
  have hup : U.proj u = p := by
    rw [hp, ← hx]
    exact x.2.symm
  have hu' : U.proj x'.1.2 = S.fold p := by
    rw [hp, ← S.map_incl, ← hx']
    exact x'.2.symm
  set βc := fc u with hβc
  set βd := fd u with hβd
  have h1 : IsNormalFrame ξc p βc := hup ▸ isNormalFrame_frameAt (ξ := ξc) (U.proj u)
  have h2 : IsNormalFrame ξd (S.fold p) βd :=
    hup ▸ isNormalFrame_frameAt (ξ := ξd) (S.fold (U.proj u))
  have hβcx : IsNormalFrame ξc (c.data.2.map x.1.1) βc := by
    rw [hx]
    exact h1
  have hβdx : IsNormalFrame ξd (d.data.2.map x'.1.1) βd := by
    rw [hx', S.map_incl]
    exact h2
  have oceq := hc x βc hβcx
  have odeq := hd x' βd hβdx
  rw [hx] at oceq
  rw [hx'] at odeq
  have sheet : εd.sign x'.1.2 βd = εd.sign (Φ u) βd := by
    obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
      (show U.proj x'.1.2 = U.proj (Φ u) by rw [hu', pΦ, hup])
    have hg' : g • Φ u = x'.1.2 := hg
    rw [← hg', εd.equivariant g (Φ u) βd (by rw [pΦ, hup]; exact h2), MonoidHom.one_apply,
      one_mul]
  set Di : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
    mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl w with hDi
  have Di0 : Di.det ≠ 0 := by
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let e := (S.isLocalDiffeomorphAt_incl w hw).mfderivToContinuousLinearEquiv hn
    have h : Di = (show (Fin (k + 1 + n) → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) from
      e).toContinuousLinearMap := rfl
    rw [h]
    exact (LinearEquiv.isUnit_det' (show (Fin (k + 1 + n) → ℝ) ≃L[ℝ] (Fin (k + 1 + n) → ℝ) from
      e).toLinearEquiv).ne_zero
  set F' := S.framing with hF'
  set Md := S.framingIso.middle with hMd
  have hβη : IsNormalFrame η p (βη p βd) := nη p βd h2
  have hGF : LinearMap.det (framingAt F' w (βη p βd)) * LinearMap.det (N p βc βd) =
      LinearMap.det (framingAt Md w βc) := by
    set G := framingAt F' w (βη p βd) with hG
    set A := framingAt Md w βc with hA
    let R : ((Fin (k + 1 + n) → ℝ) × (Fin ξc.rank → ℝ) × (Fin sx → ℝ)) ≃ₗ[ℝ]
        ((Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin S.stab → ℝ)) :=
      (LinearEquiv.refl ℝ (Fin (k + 1 + n) → ℝ)).prodCongr r
    have key : R.symm.toLinearMap ∘ₗ G ∘ₗ R.symm.symm.toLinearMap ∘ₗ
        (LinearMap.id.prodMap (N p βc βd)) = A := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨v, a⟩ := z
      change R.symm (G (R (v, N p βc βd a))) = A (v, a)
      rw [LinearEquiv.symm_apply_eq]
      have e1 : R (v, N p βc βd a) = (v, Mat p βc βd a) := by
        change (v, r (r.symm (Mat p βc βd a))) = _
        rw [r.apply_symm_apply]
      rw [e1]
      have hm := hMat p βc βd h1 h2 a
      have hf := S.framingIso.framing_bundleMap w v (βc a.1) a.2
      set z := Md.toFun w (v, βc a.1, a.2) with hz
      change (let p' := B (c.data.2.map w) (βc a.1, a.2)
        let z' := F'.toFun w (v, p'.1, p'.2)
        z'.1 = z.1 ∧ Fin.append z'.2.1 z'.2.2 = Fin.append z.2.1 z.2.2 ∘
          Fin.cast S.framingIso.rank_add.symm) at hf
      rw [← hp] at hf
      have e2 : G (v, Mat p βc βd a) = F'.toFun w (v, (B p (βc a.1, a.2)).1,
          (B p (βc a.1, a.2)).2) := by
        change F'.toFun w (v, βη p βd (Mat p βc βd a).1, (Mat p βc βd a).2) = _
        rw [hm.1, hm.2]
      rw [e2]
      obtain ⟨f1, f2⟩ := hf
      change _ = (z.1, r (z.2.1, z.2.2))
      refine Prod.ext f1 ?_
      have e3 : r (z.2.1, z.2.2) = (appendStab η.rank S.stab).symm
          (Fin.append z.2.1 z.2.2 ∘ Fin.cast hradd.symm) := by
        have ap : ∀ (s t : ℕ) (q : (Fin s → ℝ) × (Fin t → ℝ)),
            appendStab s t q = Fin.append q.1 q.2 := fun s t q => by
          refine funext fun i => ?_
          induction i using Fin.addCases with
          | left i =>
            change Sum.elim q.1 q.2 (finSumFinEquiv.symm (Fin.castAdd t i)) = _
            rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
            rfl
          | right i =>
            change Sum.elim q.1 q.2 (finSumFinEquiv.symm (Fin.natAdd s i)) = _
            rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
            rfl
        change (appendStab η.rank S.stab).symm
          (appendStab ξc.rank sx (z.2.1, z.2.2) ∘ finCongr hradd.symm) = _
        rw [ap]
        rfl
      rw [e3]
      refine (appendStab η.rank S.stab).injective ?_
      rw [(appendStab η.rank S.stab).apply_symm_apply]
      have ap : ∀ q : (Fin η.rank → ℝ) × (Fin S.stab → ℝ),
          appendStab η.rank S.stab q = Fin.append q.1 q.2 := fun q => by
        refine funext fun i => ?_
        induction i using Fin.addCases with
        | left i =>
          change Sum.elim q.1 q.2 (finSumFinEquiv.symm (Fin.castAdd S.stab i)) = _
          rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]
          rfl
        | right i =>
          change Sum.elim q.1 q.2 (finSumFinEquiv.symm (Fin.natAdd η.rank i)) = _
          rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]
          rfl
      exact (ap _).trans f2
    have h := congrArg LinearMap.det key
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, LinearMap.det_comp] at h
    have c1 : LinearMap.det ((R.symm.toLinearMap ∘ₗ G) ∘ₗ R.symm.symm.toLinearMap) =
        LinearMap.det G := by
      rw [LinearMap.comp_assoc, LinearMap.det_conj]
    rw [c1, LinearMap.det_prodMap, LinearMap.det_id, one_mul] at h
    exact h
  have hfd : LinearMap.det (framingAt d.data.2.framing (S.incl w) βd) * Di.det =
      (S.frame (1, w)).det * LinearMap.det (framingAt F' w (βη p βd)) := by
    set G := framingAt F' w (βη p βd) with hG
    set Fd := framingAt d.data.2.framing (S.incl w) βd with hFd
    let Sg : ((Fin (k + 1 + n) → ℝ) × (Fin η.rank → ℝ) × (Fin S.stab → ℝ)) ≃ₗ[ℝ]
        ((Fin (k + 1 + n) → ℝ) × (Fin ξd.rank → ℝ) × (Fin d.data.2.stab → ℝ)) :=
      (LinearEquiv.refl ℝ (Fin (k + 1 + n) → ℝ)).prodCongr
        (Er.toLinearEquiv.prodCongr Es.toLinearEquiv)
    have key : (Sg.symm.toLinearMap ∘ₗ Fd ∘ₗ Sg.symm.symm.toLinearMap) ∘ₗ
        (Di.toLinearMap.prodMap LinearMap.id) =
          ((S.frame (1, w)).toLinearMap.prodMap LinearMap.id) ∘ₗ G := by
      refine LinearMap.ext fun q => ?_
      obtain ⟨v, a, s⟩ := q
      change Sg.symm (Fd (Sg (Di v, a, s))) = _
      rw [LinearEquiv.symm_apply_eq]
      have hf := S.framing_incl w hw v (βd (Er a)) (Es s)
      change d.data.2.framing.toFun (S.incl w) (Di v, βd (Er a), Es s) = _
      refine hf.trans ?_
      have es : Es s ∘ Fin.cast S.stab_eq.symm = s := funext fun i => by
        change s (finCongr S.stab_eq (Fin.cast S.stab_eq.symm i)) = s i
        exact congrArg s (Fin.ext rfl)
      have eη : S.shift (c.data.2.map w) (βd (Er a)) = βη p βd a := rfl
      rw [es, eη]
      change _ = ((S.frame (1, w)) (G (v, a, s)).1, Er (G (v, a, s)).2.1, Es (G (v, a, s)).2.2)
      rfl
    have h := congrArg LinearMap.det key
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap] at h
    simp only [LinearMap.det_id, mul_one] at h
    have c1 : LinearMap.det (Sg.symm.toLinearMap ∘ₗ Fd ∘ₗ Sg.symm.symm.toLinearMap) =
        LinearMap.det Fd := LinearMap.det_conj _ _
    rw [c1] at h
    exact h
  have hF0 : LinearMap.det (framingAt c.data.2.framing w βc) ≠ 0 :=
    det_framingAt_ne_zero c.data.2.framing w (by rw [← hp]; exact h1)
  have hMdsign : SignType.sign (LinearMap.det (framingAt Md w βc)) =
      SignType.sign (LinearMap.det (framingAt c.data.2.framing w βc)) := by
    have hh := sign_det_framingAt_of_homotopic S.framingIso.homotopic w βc (by rw [← hp]; exact h1)
    rw [← hh, _root_.Novikov.WallSurgery.Odd.det_framingAt_stabilize]
  have n0 := Ndet p βc βd h1 h2
  have G0 : LinearMap.det (framingAt F' w (βη p βd)) ≠ 0 :=
    det_framingAt_ne_zero F' w (by rw [← hp]; exact hβη)
  have fr0 := S.det_frame_pos w hw
  have sG : ((SignType.sign (LinearMap.det (framingAt F' w (βη p βd))) : SignType) : ℤ) =
      (SignType.sign (LinearMap.det (framingAt c.data.2.framing w βc)) : SignType) *
        (SignType.sign (LinearMap.det (N p βc βd)) : SignType) := by
    have h := congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) hGF
    simp only [signType_coe_mul] at h
    rw [hMdsign] at h
    have s2 := _root_.Novikov.WallSurgery.Odd.signType_coe_mul_self n0
    linear_combination ((SignType.sign (LinearMap.det (N p βc βd)) : SignType) : ℤ) * h -
      ((SignType.sign (LinearMap.det (framingAt F' w (βη p βd))) : SignType) : ℤ) * s2
  have sFd : ((SignType.sign (LinearMap.det (framingAt d.data.2.framing (S.incl w) βd)) :
        SignType) : ℤ) * (SignType.sign Di.det : SignType) =
      (SignType.sign (LinearMap.det (framingAt F' w (βη p βd))) : SignType) := by
    have h := congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ)) hfd
    simp only [signType_coe_mul] at h
    rw [sign_pos fr0, SignType.coe_one, one_mul] at h
    exact h
  have δw : δ u₀ = εc.sign u βc * εd.sign (Φ u) βd * detSign (LinearMap.det (N p βc βd)) := by
    have e := δlc.apply_eq_of_preconnectedSpace u₀ u
    rw [e]
    change εc.sign u βc * εd.sign (Φ u) βd * detSign (LinearMap.det (N (U.proj u) βc βd)) = _
    rw [hup]
  refine Units.ext ?_
  rw [δw]
  simp only [Units.val_mul]
  rw [detSign_coe Di0, detSign_coe n0, odeq, oceq, sheet, mul_assoc, sFd, sG]
  have s2 : (εc.sign u βc : ℤ) * (εc.sign u βc : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  linear_combination (-((εd.sign (Φ u) βd : ℤ) *
    ((SignType.sign (LinearMap.det (N p βc βd)) : SignType) : ℤ) *
    ((SignType.sign (LinearMap.det (framingAt c.data.2.framing w βc)) : SignType) : ℤ))) * s2

theorem Cobordism.PastedSide.exists_orientation_unit {a b : StructureRep k n} {c : Cobordism a b}
    {d : Cobordism y y''} (S : c.PastedSide d)
    (oc : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c.data.2.map)
    (hoc : IsFramingOrientation (targetCover (k + 1) n) c.data.2.framing oc)
    (od : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) d.data.2.map)
    (hod : IsFramingOrientation (targetCover (k + 1) n) d.data.2.framing od) :
    ∃ δ : ℤˣ, ∀ w ∉ c.boundarySet, ∀ x : Cover (targetCover (k + 1) n) c.data.2.map,
      x.1.1 = w → ∀ x' : Cover (targetCover (k + 1) n) d.data.2.map, x'.1.1 = S.incl w →
        od.sign x' * detSign (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl w).det =
          δ * oc.sign x := by
  obtain ⟨εc, hc⟩ := hoc
  obtain ⟨εd, hd⟩ := hod
  obtain ⟨δ, h, -⟩ := S.exists_shift_unit oc εc hc od εd hd
  exact ⟨δ, h⟩

section Faces

def capPoint (ε : ℝ) (v : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i => v i) (ε * Real.sqrt (1 - ‖v‖ ^ 2)))

def capBase (u : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => u i.castSucc

theorem capPoint_last (ε : ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    capPoint ε v (Fin.last k) = ε * Real.sqrt (1 - ‖v‖ ^ 2) := by
  unfold capPoint
  rw [PiLp.toLp_apply, Fin.snoc_last]

theorem capPoint_castSucc (ε : ℝ) (v : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    capPoint ε v i.castSucc = v i := by
  unfold capPoint
  rw [PiLp.toLp_apply, Fin.snoc_castSucc]

theorem norm_sq_capBase (u : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖capBase u‖ ^ 2 + u (Fin.last k) ^ 2 = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem norm_capPoint {ε : ℝ} (hε : ε * ε = 1) {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ ≤ 1) :
    ‖capPoint ε v‖ = 1 := by
  have h0 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h := norm_sq_capBase (capPoint ε v)
  have e : capBase (capPoint ε v) = v := PiLp.ext fun i => capPoint_castSucc ε v i
  rw [e, capPoint_last, mul_pow, sq ε, hε, one_mul, Real.sq_sqrt h0, add_sub_cancel] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [← h, one_pow])

theorem continuous_capPoint (ε : ℝ) : Continuous (capPoint (k := k) ε) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun m => ?_)
  induction m using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    fun_prop
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact PiLp.continuous_apply 2 _ i

theorem continuous_capBase : Continuous (capBase (k := k)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)

theorem capPoint_capBase {ε : ℝ} (hε : ε * ε = 1) {u : EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ‖u‖ = 1) (h : 0 ≤ ε * u (Fin.last k)) : capPoint ε (capBase u) = u := by
  refine PiLp.ext fun m => ?_
  induction m using Fin.lastCases with
  | last =>
    rw [capPoint_last]
    have s := norm_sq_capBase u
    rw [hu, one_pow] at s
    have e : 1 - ‖capBase u‖ ^ 2 = (ε * u (Fin.last k)) ^ 2 := by
      rw [mul_pow, sq ε, hε, one_mul]
      linarith
    rw [e, Real.sqrt_sq h, ← mul_assoc, hε, one_mul]
  | cast i =>
    rw [capPoint_castSucc]
    rfl

theorem norm_capBase_le (u : EuclideanSpace ℝ (Fin (k + 1))) (hu : ‖u‖ ≤ 1) : ‖capBase u‖ ≤ 1 := by
  have h := norm_sq_capBase u
  nlinarith [norm_nonneg (capBase u), norm_nonneg u, sq_nonneg (u (Fin.last k))]

theorem exists_glue_closed {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
    (P Q : Set Z) (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ) (a : C(P, Z'))
    (b : C(Q, Z')) (hab : ∀ z (h₁ : z ∈ P) (h₂ : z ∈ Q), a ⟨z, h₁⟩ = b ⟨z, h₂⟩) :
    ∃ c : C(Z, Z'), (∀ z (h : z ∈ P), c z = a ⟨z, h⟩) ∧ ∀ z (h : z ∈ Q), c z = b ⟨z, h⟩ := by
  classical
  have hmem : ∀ z, z ∉ P → z ∈ Q := fun z hz =>
    (hPQ.symm ▸ mem_univ z : z ∈ P ∪ Q).resolve_left hz
  let c : Z → Z' := fun z => if h : z ∈ P then a ⟨z, h⟩ else b ⟨z, hmem z h⟩
  have ca : ∀ z (h : z ∈ P), c z = a ⟨z, h⟩ := fun z h => dite_eq_left h
  have cb : ∀ z (h : z ∈ Q), c z = b ⟨z, h⟩ := fun z h => by
    by_cases h' : z ∈ P
    · rw [ca z h', hab z h' h]
    · exact dite_eq_right h'
  have c₁ : ContinuousOn c P := continuousOn_iff_continuous_domRestrict.2
    (a.continuous.congr fun z => (ca z.1 z.2).symm)
  have c₂ : ContinuousOn c Q := continuousOn_iff_continuous_domRestrict.2
    (b.continuous.congr fun z => (cb z.1 z.2).symm)
  have hc : Continuous c := by
    rw [← continuousOn_univ, ← hPQ]
    exact c₁.union_of_isClosed c₂ hP hQ
  exact ⟨⟨c, hc⟩, ca, cb⟩

theorem exists_capRetraction {ε : ℝ} (hε : ε * ε = 1) {A : Type} [TopologicalSpace A]
    [T2Space A] [CompactSpace A] (F G : Set A) (hF : IsClosed F) (hG : IsClosed G)
    (hFG : F ∪ G = univ) (dmap : C(A, Target (k + 1) n))
    (hFS : ∀ a ∈ F, ‖((dmap a).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1)
    (heq : ∀ a ∈ F, a ∈ G → ((dmap a).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0) :
    ∃ ρ : C(A, (targetBoundary (k + 1) n : Set (Target (k + 1) n))),
      (∀ a ∈ F, (ρ a).1 = dmap a) ∧ (∀ a ∈ G, ρ a ∈ boundaryCap k n ε) ∧
        ∀ a, (ρ a).1.2 = (dmap a).2 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.isCompact
  have base : Continuous fun a : A => capBase ((dmap a).1 : EuclideanSpace ℝ (Fin (k + 1))) :=
    continuous_capBase.comp (continuous_subtype_val.comp (continuous_fst.comp dmap.continuous))
  set FG : Set G := Subtype.val ⁻¹' F with hFG'
  have FGc : IsClosed FG := hF.preimage continuous_subtype_val
  let g₀ : C(FG, Fin k → ℝ) :=
    ⟨fun a => WithLp.ofLp (capBase ((dmap a.1.1).1 : EuclideanSpace ℝ (Fin (k + 1)))),
      (PiLp.continuous_ofLp 2 _).comp
        (base.comp (continuous_subtype_val.comp continuous_subtype_val))⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq FGc g₀
  let v : G → EuclideanSpace ℝ (Fin k) := fun a =>
    (max 1 ‖WithLp.toLp 2 (g a)‖)⁻¹ • WithLp.toLp 2 (g a)
  have gc : Continuous fun a : G => WithLp.toLp 2 (g a) :=
    (PiLp.continuous_toLp 2 _).comp g.continuous
  have vc : Continuous v := ((continuous_const.max gc.norm).inv₀ fun a =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul gc
  have vn : ∀ a, ‖v a‖ ≤ 1 := fun a => by
    have m : (0 : ℝ) < max 1 ‖WithLp.toLp 2 (g a)‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    change ‖(max 1 ‖WithLp.toLp 2 (g a)‖)⁻¹ • WithLp.toLp 2 (g a)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 m.le), inv_mul_le_iff₀ m, mul_one]
    exact le_max_right _ _
  have cn : ∀ a, ‖capPoint ε (v a)‖ = 1 := fun a => norm_capPoint hε (vn a)
  let cF : C(F, Disc (k + 1)) := ⟨fun a => (dmap a.1).1,
    continuous_fst.comp (dmap.continuous.comp continuous_subtype_val)⟩
  let cG : C(G, Disc (k + 1)) := ⟨fun a => ⟨capPoint ε (v a), mem_closedBall_zero_iff.2 (cn a).le⟩,
    ((continuous_capPoint ε).comp vc).subtype_mk _⟩
  have agree : ∀ a (h₁ : a ∈ F) (h₂ : a ∈ G), cF ⟨a, h₁⟩ = cG ⟨a, h₂⟩ := fun a h₁ h₂ => by
    refine Subtype.ext ?_
    change ((dmap a).1 : EuclideanSpace ℝ (Fin (k + 1))) = capPoint ε (v ⟨a, h₂⟩)
    set u : EuclideanSpace ℝ (Fin (k + 1)) := ((dmap a).1 : EuclideanSpace ℝ (Fin (k + 1))) with hu
    have gv : WithLp.toLp 2 (g ⟨a, h₂⟩) = capBase u := by
      have e := DFunLike.congr_fun hg (⟨⟨a, h₂⟩, h₁⟩ : FG)
      change g ⟨a, h₂⟩ = WithLp.ofLp (capBase u) at e
      rw [e]
    have un : ‖u‖ = 1 := hFS a h₁
    have vb : v ⟨a, h₂⟩ = capBase u := by
      change (max 1 ‖WithLp.toLp 2 (g ⟨a, h₂⟩)‖)⁻¹ • WithLp.toLp 2 (g ⟨a, h₂⟩) = _
      rw [gv, max_eq_left (norm_capBase_le u un.le), inv_one, one_smul]
    rw [vb]
    refine (capPoint_capBase hε un ?_).symm
    rw [show u (Fin.last k) = 0 from heq a h₁ h₂, mul_zero]
  obtain ⟨χ, χF, χG⟩ := exists_glue_closed F G hF hG hFG cF cG agree
  have χn : ∀ a, ‖((χ a : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := fun a => by
    rcases (hFG.symm ▸ mem_univ a : a ∈ F ∪ G) with h | h
    · rw [χF a h]
      exact hFS a h
    · rw [χG a h]
      exact cn _
  let ρ : C(A, (targetBoundary (k + 1) n : Set (Target (k + 1) n))) :=
    ⟨fun a => ⟨(χ a, (dmap a).2), χn a⟩,
      (χ.continuous.prodMk (continuous_snd.comp dmap.continuous)).subtype_mk _⟩
  refine ⟨ρ, fun a h => ?_, fun a h => ?_, fun a => rfl⟩
  · refine Prod.ext ?_ rfl
    change χ a = (dmap a).1
    rw [χF a h]
    rfl
  · change 0 ≤ ε * ((χ a : Disc (k + 1)) : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
    rw [χG a h]
    change 0 ≤ ε * capPoint ε (v ⟨a, h⟩) (Fin.last k)
    rw [capPoint_last, ← mul_assoc, hε, one_mul]
    exact Real.sqrt_nonneg _

theorem homotopic_of_cap {ε : ℝ} (hε : ε * ε = 1) {X : Type} [TopologicalSpace X] (P Q : Set X)
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (f g : C(X, (targetBoundary (k + 1) n : Set (Target (k + 1) n))))
    (heq : ∀ x ∈ P, f x = g x) (hf : ∀ x ∈ Q, f x ∈ boundaryCap k n ε)
    (hg : ∀ x ∈ Q, g x ∈ boundaryCap k n ε) (ht : ∀ x, (f x).1.2 = (g x).1.2) :
    f.Homotopic g := by
  let vec : C(X, (targetBoundary (k + 1) n : Set (Target (k + 1) n))) →
      X → EuclideanSpace ℝ (Fin (k + 1)) := fun f x => ((f x).1.1 : EuclideanSpace ℝ (Fin (k + 1)))
  have vc : ∀ f, Continuous (vec f) := fun f =>
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp f.continuous))
  have vn : ∀ f x, ‖vec f x‖ = 1 := fun f x => (f x).2
  let w : unitInterval × X → EuclideanSpace ℝ (Fin k) := fun p =>
    (1 - (p.1 : ℝ)) • capBase (vec f p.2) + (p.1 : ℝ) • capBase (vec g p.2)
  have wc : Continuous w :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_capBase.comp ((vc f).comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_capBase.comp ((vc g).comp continuous_snd)))
  have wn : ∀ p, ‖w p‖ ≤ 1 := fun p => by
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
    have a := norm_capBase_le (vec f p.2) (vn f p.2).le
    have b := norm_capBase_le (vec g p.2) (vn g p.2).le
    nlinarith
  have cn : ∀ p, ‖capPoint ε (w p)‖ = 1 := fun p => norm_capPoint hε (wn p)
  let cP : C((Prod.snd ⁻¹' P : Set (unitInterval × X)),
      (targetBoundary (k + 1) n : Set (Target (k + 1) n))) :=
    ⟨fun p => f p.1.2, f.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩
  let cQ : C((Prod.snd ⁻¹' Q : Set (unitInterval × X)),
      (targetBoundary (k + 1) n : Set (Target (k + 1) n))) :=
    ⟨fun p => ⟨(⟨capPoint ε (w p.1), mem_closedBall_zero_iff.2 (cn _).le⟩, (f p.1.2).1.2), cn _⟩, by
      refine Continuous.subtype_mk ?_ _
      exact (((continuous_capPoint ε).comp (wc.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp
          (f.continuous.comp (continuous_snd.comp continuous_subtype_val))))⟩
  have atQ : ∀ x ∈ Q, ∀ (a : (targetBoundary (k + 1) n : Set (Target (k + 1) n))),
      a ∈ boundaryCap k n ε → capPoint ε (capBase (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) =
        (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) := fun _ _ a ha => capPoint_capBase hε a.2 ha
  have agree : ∀ z (h₁ : z ∈ (Prod.snd ⁻¹' P : Set (unitInterval × X)))
      (h₂ : z ∈ (Prod.snd ⁻¹' Q : Set (unitInterval × X))), cP ⟨z, h₁⟩ = cQ ⟨z, h₂⟩ := by
    intro z h₁ h₂
    have e := heq z.2 h₁
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    change vec f z.2 = capPoint ε (w z)
    have we : w z = capBase (vec f z.2) := by
      change (1 - (z.1 : ℝ)) • capBase (vec f z.2) + (z.1 : ℝ) • capBase (vec g z.2) = _
      have v : vec g z.2 = vec f z.2 := congrArg
        (fun a : (targetBoundary (k + 1) n : Set (Target (k + 1) n)) =>
          (a.1.1 : EuclideanSpace ℝ (Fin (k + 1)))) e.symm
      rw [v, ← add_smul, sub_add_cancel, one_smul]
    rw [we]
    exact (atQ z.2 h₂ _ (hf z.2 h₂)).symm
  obtain ⟨H, HP, HQ⟩ := exists_glue_closed (Prod.snd ⁻¹' P : Set (unitInterval × X))
    (Prod.snd ⁻¹' Q) (hP.preimage continuous_snd) (hQ.preimage continuous_snd)
    (by rw [← preimage_union, hPQ, preimage_univ]) cP cQ agree
  refine ⟨{ toFun := H, continuous_toFun := H.continuous, map_zero_left := fun x => ?_,
            map_one_left := fun x => ?_ }⟩
  · rcases (hPQ.symm ▸ mem_univ x : x ∈ P ∪ Q) with h | h
    · exact HP (0, x) h
    · refine (HQ (0, x) h).trans (Subtype.ext (Prod.ext (Subtype.ext ?_) rfl))
      change capPoint ε (w (0, x)) = vec f x
      have we : w (0, x) = capBase (vec f x) := by
        change (1 - ((0 : unitInterval) : ℝ)) • capBase (vec f x) +
          ((0 : unitInterval) : ℝ) • capBase (vec g x) = _
        rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      rw [we]
      exact atQ x h _ (hf x h)
  · rcases (hPQ.symm ▸ mem_univ x : x ∈ P ∪ Q) with h | h
    · exact (HP (1, x) h).trans (heq x h)
    · refine (HQ (1, x) h).trans (Subtype.ext (Prod.ext (Subtype.ext ?_) (ht x)))
      change capPoint ε (w (1, x)) = vec g x
      have we : w (1, x) = capBase (vec g x) := by
        change (1 - ((1 : unitInterval) : ℝ)) • capBase (vec f x) +
          ((1 : unitInterval) : ℝ) • capBase (vec g x) = _
        rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
      rw [we]
      exact atQ x h _ (hg x h)

theorem push_sub_mem_range_of_homotopic {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f g : C(X, Z)} (h : f.Homotopic g) {m : ℕ} (c : Chains ℤ X (m + 1))
    (hc : boundary ℤ m c = 0) :
    push ℤ f (m + 1) c - push ℤ g (m + 1) c ∈ LinearMap.range (boundary ℤ (m + 1)) := by
  obtain ⟨T⟩ := h
  have p := Novikov.LefschetzDuality.push_sub_mem ℤ T (m + 1) (S := (∅ : Set Z))
    (S₀ := (∅ : Set X)) (fun _ _ hx => hx.elim) c (fun j hj => by
      obtain rfl : j = m := by omega
      change boundary ℤ j c ∈ _
      rw [hc]
      exact zero_mem _)
  have z : supportedIn ℤ (∅ : Set Z) (m + 1) ≤ ⊥ :=
    supported_le fun σ hσ => (hσ (vertex 0)).elim
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 p
  rw [(Submodule.mem_bot ℤ).1 (z hb), add_zero] at e
  exact e ▸ ha

theorem face_sign_eq_one {S A Xd Xc Xr : Type} [TopologicalSpace S] [TopologicalSpace A]
    [TopologicalSpace Xd] [TopologicalSpace Xc] [TopologicalSpace Xr] {m : ℕ} (U : Set S)
    (ρ : C(A, S)) (jd : C(Xd, A)) (lb : C(Xc, A)) (rb : C(Xr, A)) (dS : C(Xd, S)) (cS : C(Xc, S))
    (hj : (ρ.comp jd).Homotopic dS) (hl : (ρ.comp lb).Homotopic cS) (hr : ∀ x, ρ (rb x) ∈ U)
    (ζd : Chains ℤ Xd (m + 1)) (ζ : Chains ℤ Xc (m + 1)) (ζ' : Chains ℤ Xr (m + 1))
    (α : Chains ℤ A (m + 1 + 1)) (hζd : boundary ℤ m ζd = 0) (hζ : boundary ℤ m ζ = 0)
    (δ δ' : ℤ)
    (identity : push ℤ jd (m + 1) ζd - δ • push ℤ lb (m + 1) ζ - δ' • push ℤ rb (m + 1) ζ' =
      boundary ℤ (m + 1) α)
    (β bY : Chains ℤ S (m + 1))
    (hβd : push ℤ dS (m + 1) ζd - β ∈ LinearMap.range (boundary ℤ (m + 1)))
    (hβc : push ℤ cS (m + 1) ζ - β ∈ LinearMap.range (boundary ℤ (m + 1)))
    (e : ℤ) (he : e * e = 1) (hβ : e • bY - β ∈ LinearMap.range (boundary ℤ (m + 1)))
    (q : S) (hq : q ∉ U) (hgen : Novikov.LefschetzDuality.IsLocalGenerator (m + 1) q bY) :
    δ = 1 := by
  have pushed := congrArg (push ℤ ρ (m + 1)) identity
  rw [map_sub, map_sub, map_zsmul, map_zsmul, push_comp, push_comp, push_comp,
    push_boundary] at pushed
  have h₁ := push_sub_mem_range_of_homotopic hj ζd hζd
  have h₂ := push_sub_mem_range_of_homotopic hl ζ hζ
  have h₃ : push ℤ (ρ.comp rb) (m + 1) ζ' ∈ supportedIn ℤ U (m + 1) :=
    push_supportedIn ℤ (ρ.comp rb) (fun x _ => hr x) _ (mem_supportedIn_univ ζ')
  set R := LinearMap.range (boundary ℤ (m + 1) (X := S)) ⊔ supportedIn ℤ U (m + 1) with hR
  have inR : ∀ x ∈ LinearMap.range (boundary ℤ (m + 1) (X := S)), x ∈ R := fun x hx =>
    Submodule.mem_sup_left hx
  have main : β - δ • β ∈ R := by
    have d : push ℤ (ρ.comp jd) (m + 1) ζd - β ∈ R := by
      have s := add_mem h₁ hβd
      rw [sub_add_sub_cancel] at s
      exact inR _ s
    have c : push ℤ (ρ.comp lb) (m + 1) ζ - β ∈ R := by
      have s := add_mem h₂ hβc
      rw [sub_add_sub_cancel] at s
      exact inR _ s
    have eq : β - δ • β = -(push ℤ (ρ.comp jd) (m + 1) ζd - β) +
        δ • (push ℤ (ρ.comp lb) (m + 1) ζ - β) +
        δ' • push ℤ (ρ.comp rb) (m + 1) ζ' +
        boundary ℤ (m + 1) (push ℤ ρ (m + 1 + 1) α) := by
      rw [← pushed, smul_sub]
      abel
    rw [eq]
    exact add_mem (add_mem (add_mem (neg_mem d) (Submodule.smul_mem _ _ c))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ h₃)))
      (inR _ (LinearMap.mem_range_self _ _))
  have final : ((1 - δ) * e) • bY ∈ R := by
    have eq : ((1 - δ) * e) • bY = (1 - δ) • (e • bY - β) + (β - δ • β) := by
      rw [mul_smul, smul_sub, sub_smul 1 δ β, one_smul]
      abel
    rw [eq]
    exact add_mem (Submodule.smul_mem _ _ (inR _ hβ)) main
  obtain ⟨hc, φ, hφ⟩ := hgen
  have zero : (supportedComplex ℤ ({q}ᶜ : Set S)).projection.f (m + 1) (((1 - δ) * e) • bY) ∈
      (Relative.complex ℤ ({q}ᶜ : Set S)).cycles (m + 1) :=
    (map_zsmul ((supportedComplex ℤ ({q}ᶜ : Set S)).projection.f (m + 1)) _ _).symm ▸
      Submodule.smul_mem _ _ hc
  have z : (Relative.complex ℤ ({q}ᶜ : Set S)).cycleClass _ zero = 0 := by
    refine (Complex.cycleClass_eq_zero_iff _ _).2 ((Subcomplex.projection_mem_boundaries _).2 ?_)
    obtain ⟨a, ⟨w, rfl⟩, b, hb, eab⟩ := Submodule.mem_sup.1 final
    refine ⟨w, ?_⟩
    change ((1 - δ) * e) • bY - boundary ℤ (m + 1) w ∈ supportedIn ℤ ({q}ᶜ : Set S) (m + 1)
    rw [← eab, add_sub_cancel_left]
    exact (mem_supportedIn _).2 (((mem_supportedIn _).1 hb).trans fun x hx h => hq (h ▸ hx))
  have smul : (Relative.complex ℤ ({q}ᶜ : Set S)).cycleClass _ zero =
      ((1 - δ) * e) • (Relative.complex ℤ ({q}ᶜ : Set S)).cycleClass _ hc := by
    change (Relative.complex ℤ ({q}ᶜ : Set S)).quotientMap (m + 1) _ =
      ((1 - δ) * e) • (Relative.complex ℤ ({q}ᶜ : Set S)).quotientMap (m + 1) _
    rw [← map_zsmul]
    refine congrArg _ (Subtype.ext ?_)
    exact map_zsmul ((supportedComplex ℤ ({q}ᶜ : Set S)).projection.f (m + 1)) _ _
  rw [smul] at z
  have h := congrArg φ z
  rw [map_zsmul, hφ, map_zero, smul_eq_mul, mul_one] at h
  have e0 : e ≠ 0 := fun h => by
    rw [h, mul_zero] at he
    exact zero_ne_one he
  have := (mul_eq_zero.1 h).resolve_right e0
  omega

end Faces

end Novikov.WallSurgery.Tori
