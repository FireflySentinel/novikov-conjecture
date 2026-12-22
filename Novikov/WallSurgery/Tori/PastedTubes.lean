module

public import Novikov.WallSurgery.Tori.NormalPasting
public import Novikov.WallSurgery.Tori.FramingTransfer
public import Novikov.WallSurgery.Tori.FibrewiseInverse

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open _root_.Novikov.WallSurgery.Normal
open _root_.Novikov.WallSurgery.Even (Cover Orientation FramingExtendsIn sphereSign)
open _root_.Novikov.WallSurgery.Odd

variable {k n : ℕ} {ξ η : ProjectionBundle (Target (k + 1) n)}
  {P : NormalMap.{0} ξ (k + 1 + n)} {R : NormalMap.{0} η (k + 1 + n)}

theorem NormalPastedSide.framed_incl (S : NormalPastedSide P R)
    {j : ℕ} (f : FramedTube (targetCover (k + 1) n) P.map j)
    (hemb : IsSmoothOpenEmbedding (tubeModel (j + 1) j) (manifoldModel (k + 1 + n))
      fun p => (f p).1.1)
    (hint : ∀ p, (manifoldModel (k + 1 + n)).IsInteriorPoint (f p).1.1)
    (hfr : ∃ β : SphereDatum P.map (j + 1), (∀ z, β.sphere z = (f (z, 0)).1.1) ∧
      FramingExtendsIn P.framing (fun p => (f p).1.1) β.disc) :
    ∃ β : SphereDatum R.map (j + 1),
      (∀ z, β.sphere z = S.incl (f (z, 0)).1.1) ∧
        FramingExtendsIn R.framing (fun p => S.incl (f p).1.1) β.disc := by
  obtain ⟨β, hβ, hF⟩ := hfr
  set g : HandleSphere (j + 1) × EuclideanSpace ℝ (Fin (j + 1)) → P.manifold :=
    fun p => (f p).1.1 with hg
  have hgld : IsLocalDiffeomorph (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) ∞ g :=
    hemb.isLocalDiffeomorph
  have hgs : ContMDiff (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) ∞ g := hgld.contMDiff
  have hgb : ∀ p, Bijective (mfderiv (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) g p) :=
    fun p => ((hgld p).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hnb : ∀ p, g p ∉ (manifoldModel (k + 1 + n)).boundary P.manifold := fun p h =>
    (manifoldModel (k + 1 + n)).disjoint_interior_boundary.le_bot ⟨hint p, h⟩
  have stab : FramingExtendsIn (P.framing.stabilize S.framingIso.extra) g β.disc := by
    refine Novikov.WallSurgery.Normal.FramingExtends.transfer (ContinuousLinearEquiv.refl ℝ _)
      (V := P.manifold) (V' := P.manifold) (f := g) (f' := g)
      (fun z u w c₁ c₂ => ?_) hF
    refine (stabilize_apply _ _ _ _ _ _).trans ?_
    have e1 : (appendStab P.stab S.framingIso.extra (c₁, c₂)) ∘
        Fin.castAdd S.framingIso.extra = c₁ := funext fun i => by
      rw [comp_apply, appendStab_apply, Fin.append_left]
    have e2 : (appendStab P.stab S.framingIso.extra (c₁, c₂)) ∘
        Fin.natAdd P.stab = c₂ := funext fun i => by
      rw [comp_apply, appendStab_apply, Fin.append_right]
    rw [e1, e2, appendStab_apply]
    rfl
  obtain ⟨γ, hγ, hG⟩ := framingExtendsIn_of_homotopic S.framingIso.homotopic g hgs hgb β.disc
    (fun z => by rw [β.disc_sphere, hβ]) stab
  set ζ := S.coefficient with hζ
  have hrank : ξ.rank + (P.stab + S.framingIso.extra) = ζ.rank + S.stab :=
    S.framingIso.rank_add
  obtain ⟨A₁, hA₁, hA₁Q, hA₁b, hA₁K⟩ := exists_fibrewise_inverse
    (X := Target (k + 1) n)
    (V := (Fin ξ.amb → ℝ) × (Fin (P.stab + S.framingIso.extra) → ℝ))
    (W := (Fin ζ.amb → ℝ) × (Fin S.stab → ℝ))
    (fun x => (ξ.proj x).prodMap (ContinuousLinearMap.id ℝ _))
    (fun x => (ζ.proj x).prodMap (ContinuousLinearMap.id ℝ _)) S.framingIso.bundleMap
    ((ContinuousLinearMap.prodMapL ℝ (Fin ξ.amb → ℝ) (Fin ξ.amb → ℝ)
      (Fin (P.stab + S.framingIso.extra) → ℝ)
      (Fin (P.stab + S.framingIso.extra) → ℝ)).continuous.comp
        (ξ.proj.continuous.prodMk continuous_const))
    ((ContinuousLinearMap.prodMapL ℝ (Fin ζ.amb → ℝ) (Fin ζ.amb → ℝ) (Fin S.stab → ℝ)
      (Fin S.stab → ℝ)).continuous.comp (ζ.proj.continuous.prodMk continuous_const))
    S.framingIso.bundleMap.continuous
    (fun x w => Prod.ext (DFunLike.congr_fun (ζ.idem x) w.1) rfl)
    (fun x => by
      have e1 : {v : (Fin ξ.amb → ℝ) × (Fin (P.stab + S.framingIso.extra) → ℝ) |
          (ξ.proj x).prodMap (ContinuousLinearMap.id ℝ _) v = v} =
            {p | ξ.proj x p.1 = p.1} :=
        Set.ext fun v => ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
      have e2 : {v : (Fin ζ.amb → ℝ) × (Fin S.stab → ℝ) |
          (ζ.proj x).prodMap (ContinuousLinearMap.id ℝ _) v = v} = {p | ζ.proj x p.1 = p.1} :=
        Set.ext fun v => ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩
      rw [e1, e2]
      exact S.framingIso.bijOn_bundleMap x)
  let e₁ : ((Fin ξ.rank → ℝ) × (Fin (P.stab + S.framingIso.extra) → ℝ)) ≃L[ℝ]
      (Fin ζ.rank → ℝ) × (Fin S.stab → ℝ) :=
    ((appendStab ξ.rank (P.stab + S.framingIso.extra)).trans
      (LinearEquiv.funCongrLeft ℝ ℝ (finCongr hrank.symm)).toContinuousLinearEquiv).trans
      (appendStab ζ.rank S.stab).symm
  let B₁ := (ContinuousLinearEquiv.refl ℝ (Fin (k + 1 + n) → ℝ)).prodCongr e₁
  have mid : FramingExtendsIn S.framing g γ.disc := by
    refine framingExtendsIn_change (F := S.framingIso.middle) (F' := S.framing) (f := g) (f' := g)
      (β := γ.disc) (β' := γ.disc) (fun x => A₁ (γ.disc x))
      (hA₁.comp γ.disc.continuous) (fun x w c' => hA₁Q (γ.disc x) (w, c'))
      (fun x => ?_) (fun _ => B₁.toContinuousLinearMap) continuous_const (fun _ => B₁.bijective)
      (fun z u w c' => ?_) hG
    · have e1 : {p : (Fin ξ.amb → ℝ) × (Fin (P.stab + S.framingIso.extra) → ℝ) |
          ξ.proj (γ.disc x) p.1 = p.1} =
            {v | (ξ.proj (γ.disc x)).prodMap (ContinuousLinearMap.id ℝ _) v = v} :=
        Set.ext fun v => ⟨fun h => Prod.ext h rfl, fun h => congrArg Prod.fst h⟩
      have e2 : {p : (Fin ζ.amb → ℝ) × (Fin S.stab → ℝ) | ζ.proj (γ.disc x) p.1 = p.1} =
          {v | (ζ.proj (γ.disc x)).prodMap (ContinuousLinearMap.id ℝ _) v = v} :=
        Set.ext fun v => ⟨fun h => Prod.ext h rfl, fun h => congrArg Prod.fst h⟩
      rw [e1, e2]
      exact hA₁b (γ.disc x)
    · have hx : γ.disc (sphereToBall z) = P.map (g (z, 0)) := by
        rw [γ.disc_sphere, hγ]
      set a₁ := A₁ (γ.disc (sphereToBall z)) (w, c') with ha
      have hK : S.framingIso.bundleMap (P.map (g (z, 0))) a₁ =
          (ζ.proj (P.map (g (z, 0))) w, c') := by
        rw [ha, ← hx]
        exact hA₁K (γ.disc (sphereToBall z)) (w, c')
      set v := mfderiv (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) g (z, 0) u with hv
      have h := S.framingIso.framing_bundleMap (g (z, 0)) v a₁.1 a₁.2
      dsimp only at h
      rw [Prod.mk.eta, hK] at h
      have e3 : S.framing.toFun (g (z, 0)) (v, ζ.proj (P.map (g (z, 0))) w, c') =
          S.framing.toFun (g (z, 0)) (v, w, c') := S.framing.apply_proj (g (z, 0)) v w c'
      rw [e3] at h
      obtain ⟨h1, h2⟩ := h
      refine Prod.ext h1 ?_
      refine (appendStab ζ.rank S.stab).injective ?_
      change _ = appendStab ζ.rank S.stab ((appendStab ζ.rank S.stab).symm _)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      refine (appendStab_apply ζ.rank S.stab _ _).trans (h2.trans (funext fun i => ?_))
      exact congrArg (fun t => t (Fin.cast hrank.symm i))
        (appendStab_apply ξ.rank (P.stab + S.framingIso.extra) _ _).symm
  set β' : C(closedBall (0 : EuclideanSpace ℝ (Fin (j + 1))) 1, Target (k + 1) n) :=
    S.fold.comp γ.disc with hβ'
  have hβ's : ∀ z, β' (sphereToBall z) = R.map (S.incl (g (z, 0))) := fun z => by
    rw [S.map_incl, hβ', ContinuousMap.comp_apply, γ.disc_sphere, hγ]
  refine ⟨⟨⟨fun z => S.incl (g (z, 0)), S.incl.continuous.comp
    (hgs.continuous.comp (continuous_id.prodMk continuous_const))⟩, β', hβ's⟩, fun z => rfl, ?_⟩
  have hfr₁ : Continuous fun q : unitInterval × HandleSphere (j + 1) =>
      S.frame (q.1, g (q.2, 0)) :=
    S.continuousOn_frame.comp_continuous (continuous_fst.prodMk (hgs.continuous.comp
      (continuous_snd.prodMk continuous_const))) fun q => hnb _
  let Fr := collarGlue (fun _ => ContinuousLinearMap.id ℝ (Fin (k + 1 + n) → ℝ))
    (fun q : unitInterval × HandleSphere (j + 1) => S.frame (q.1, g (q.2, 0)))
  have hFr : Continuous Fr :=
    continuous_collarGlue continuous_const hfr₁ fun z => (S.frame_zero _ (hnb _)).symm
  have hFrb : ∀ x, Bijective (Fr x) := by
    refine collarGlue_rel (fun (_ : Unit) (L : (Fin (k + 1 + n) → ℝ) →L[ℝ]
        (Fin (k + 1 + n) → ℝ)) => Bijective L) (a := fun _ => ())
      (b := fun _ => ()) (c := fun _ => ContinuousLinearMap.id ℝ _)
      (d := fun q => S.frame (q.1, g (q.2, 0))) (fun _ => bijective_id) fun q => ?_
    have hdet := S.det_frame q.1 (g (q.2, 0)) (hnb _)
    exact ((S.frame (q.1, g (q.2, 0))).toContinuousLinearEquivOfDetNeZero hdet).bijective
  have hFr1 : ∀ z, Fr (sphereToBall z) = S.frame (1, g (z, 0)) := fun z =>
    collarGlue_sphereToBall _ _ z
  let er : (Fin ζ.rank → ℝ) ≃L[ℝ] (Fin η.rank → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr S.rank_eq)).toContinuousLinearEquiv
  let es : (Fin S.stab → ℝ) ≃L[ℝ] (Fin R.stab → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr S.stab_eq)).toContinuousLinearEquiv
  let ec : (Fin R.stab → ℝ) ≃L[ℝ] (Fin S.stab → ℝ) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (finCongr S.stab_eq.symm)).toContinuousLinearEquiv
  let A₂ : closedBall (0 : EuclideanSpace ℝ (Fin (j + 1))) 1 →
      ((Fin η.amb → ℝ) × (Fin R.stab → ℝ)) →L[ℝ]
        (Fin ζ.amb → ℝ) × (Fin S.stab → ℝ) := fun x =>
    ((S.shift (γ.disc x)).comp (η.proj (β' x))).prodMap ec.toContinuousLinearMap
  have hA₂ : Continuous A₂ :=
    (ContinuousLinearMap.prodMapL ℝ (Fin η.amb → ℝ) (Fin ζ.amb → ℝ) (Fin R.stab → ℝ)
      (Fin S.stab → ℝ)).continuous.comp
        (((S.shift.continuous.comp γ.disc.continuous).clm_comp
          (η.proj.continuous.comp β'.continuous)).prodMk continuous_const)
  refine framingExtendsIn_change (F := S.framing) (F' := R.framing) (f := g)
    (f' := fun p => S.incl (g p)) (β := γ.disc) (β' := β') A₂ hA₂ (fun x w c' => ?_)
    (fun x => ?_)
    (fun x => (Fr x).prodMap (er.prodCongr es).toContinuousLinearMap)
    ((ContinuousLinearMap.prodMapL ℝ (Fin (k + 1 + n) → ℝ) (Fin (k + 1 + n) → ℝ)
      ((Fin ζ.rank → ℝ) × (Fin S.stab → ℝ))
      ((Fin η.rank → ℝ) × (Fin R.stab → ℝ))).continuous.comp
        (hFr.prodMk continuous_const))
    (fun x => (hFrb x).prodMap (er.prodCongr es).bijective) (fun z u w c' => ?_) mid
  · change (S.shift (γ.disc x) (η.proj (β' x) (η.proj (β' x) w)), ec c') =
      (S.shift (γ.disc x) (η.proj (β' x) w), ec c')
    have e : η.proj (β' x) (η.proj (β' x) w) = η.proj (β' x) w :=
      DFunLike.congr_fun (η.idem (β' x)) w
    rw [e]
  · have hb := S.bijOn_shift (γ.disc x)
    have hfx : β' x = S.fold (γ.disc x) := rfl
    refine ⟨fun p hp => ?_, fun p hp p' hp' e => ?_, fun q hq => ?_⟩
    · change ζ.proj (γ.disc x) (S.shift (γ.disc x) (η.proj (β' x) p.1)) =
        S.shift (γ.disc x) (η.proj (β' x) p.1)
      rw [show η.proj (β' x) p.1 = p.1 from hp]
      exact hb.mapsTo (hfx ▸ hp)
    · obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e
      change S.shift (γ.disc x) (η.proj (β' x) p.1) =
        S.shift (γ.disc x) (η.proj (β' x) p'.1) at e3
      rw [show η.proj (β' x) p.1 = p.1 from hp,
        show η.proj (β' x) p'.1 = p'.1 from hp'] at e3
      exact Prod.ext (hb.injOn (hfx ▸ hp) (hfx ▸ hp') e3) (ec.injective e4)
    · obtain ⟨v, hv, e⟩ := hb.surjOn hq
      refine ⟨(v, ec.symm q.2), hv, Prod.ext ?_ (ec.apply_symm_apply _)⟩
      change S.shift (γ.disc x) (η.proj (β' x) v) = q.1
      rw [hfx, show η.proj (S.fold (γ.disc x)) v = v from hv, e]
  · have hx : γ.disc (sphereToBall z) = P.map (g (z, 0)) := by
      rw [γ.disc_sphere, hγ]
    have hfx : β' (sphereToBall z) = S.fold (P.map (g (z, 0))) := by
      rw [hβ', ContinuousMap.comp_apply, hx]
    have hd : mfderiv (tubeModel (j + 1) j) (manifoldModel (k + 1 + n))
        (fun p => S.incl (g p)) (z, 0) u =
          mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl (g (z, 0))
            (mfderiv (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) g (z, 0) u) := by
      have h := mfderiv_comp (z, (0 : EuclideanSpace ℝ (Fin (j + 1))))
        ((S.isLocalDiffeomorphAt_incl _ (hnb (z, 0))).mdifferentiableAt (by simp))
        (hgs.mdifferentiableAt (by simp))
      exact DFunLike.congr_fun h u
    set v := mfderiv (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) g (z, 0) u with hv
    have h := S.framing_incl (g (z, 0)) (hnb _) v (η.proj (S.fold (P.map (g (z, 0)))) w) c'
    dsimp only at h
    have e1 : R.framing.toFun (S.incl (g (z, 0)))
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl (g (z, 0)) v,
          η.proj (S.fold (P.map (g (z, 0)))) w, c') =
        R.framing.toFun (S.incl (g (z, 0)))
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl (g (z, 0)) v,
            w, c') := by
      have e := R.framing.apply_proj (S.incl (g (z, 0)))
        (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl (g (z, 0)) v) w c'
      have em : (η.pullback R.map).proj (S.incl (g (z, 0))) =
          η.proj (S.fold (P.map (g (z, 0)))) := congrArg η.proj (S.map_incl _)
      rw [em] at e
      exact e
    rw [e1] at h
    change R.framing.toFun (S.incl (g (z, 0)))
      (mfderiv (tubeModel (j + 1) j) (manifoldModel (k + 1 + n)) (fun p => S.incl (g p)) (z, 0) u,
        w, c') = _
    rw [hd]
    refine h.trans ?_
    change _ = (Fr (sphereToBall z) _, er _, es _)
    rw [hFr1]
    have ea : A₂ (sphereToBall z) (w, c') =
        (S.shift (P.map (g (z, 0))) (η.proj (S.fold (P.map (g (z, 0)))) w),
          c' ∘ Fin.cast S.stab_eq.symm) := by
      change (S.shift (γ.disc (sphereToBall z)) (η.proj (β' (sphereToBall z)) w), ec c') = _
      rw [hfx, hx]
      rfl
    rw [ea]
    rfl

end Novikov.WallSurgery.Tori
