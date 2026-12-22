module

public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Even.OrientedChain
public import Novikov.HomotopySphere.Collar
public import Novikov.CollarSign
public import Novikov.WallSurgery.Tori.Normal.Orientation
public import Novikov.CollaredBoundaryClass
public import Novikov.OrientationSign

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open _root_.Novikov.WallSurgery.Even (UniversalCover Cover Orientation BundleOrientation
  IsNormalFrame framingAt)
open _root_.Novikov.WallSurgery.Odd (detSign detSign_coe signType_coe_mul signType_coe_mul_self
  exists_frame_change frameAt isNormalFrame_frameAt framingSign framingSign_compatible)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming)
open _root_.Novikov.SmoothCobordism (closedModel)
open scoped Manifold ContDiff

section Frames

variable {Y : Type} [TopologicalSpace Y] (ξ : ProjectionBundle Y)

theorem detSign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    detSign (a * b) = detSign a * detSign b := by
  refine Units.ext ?_
  rw [Units.val_mul, detSign_coe (mul_ne_zero ha hb), detSign_coe ha, detSign_coe hb,
    signType_coe_mul]

theorem eventually_detSign {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ} {z : Z}
    (hf : ContinuousAt f z) (h : f z ≠ 0) : ∀ᶠ y in 𝓝 z, f y ≠ 0 ∧ detSign (f y) = detSign (f z) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.eventually_lt_const h] with y hy
    exact ⟨hy.ne, by rw [detSign, detSign, ite_eq_right (not_lt.2 hy.le),
      ite_eq_right (not_lt.2 h.le)]⟩
  · filter_upwards [hf.eventually_const_lt h] with y hy
    exact ⟨hy.ne', by rw [detSign, detSign, ite_eq_left hy, ite_eq_left h]⟩

open Classical in
def relSign (β β' : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) : ℤˣ :=
  if h : ∃ g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ), β' = β.comp g.toContinuousLinearMap then
    detSign (LinearMap.det h.choose.toContinuousLinearMap.toLinearMap)
  else 1

theorem det_continuousLinearEquiv_ne_zero (g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ)) :
    LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
  (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero

theorem relSign_comp {β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)} (hβ : Injective β)
    (g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ)) :
    relSign ξ β (β.comp g.toContinuousLinearMap) =
      detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) := by
  have h : ∃ g' : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ),
      β.comp g.toContinuousLinearMap = β.comp g'.toContinuousLinearMap := ⟨g, rfl⟩
  have e : h.choose = g := ContinuousLinearEquiv.ext (funext fun v =>
    hβ (DFunLike.congr_fun h.choose_spec v).symm)
  rw [relSign, dite_eq_left h, e]

theorem relSign_trans {y : Y} {β β' β'' : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    (h : IsNormalFrame ξ y β) (h' : IsNormalFrame ξ y β') (h'' : IsNormalFrame ξ y β'') :
    relSign ξ β' β'' * relSign ξ β β' = relSign ξ β β'' := by
  obtain ⟨g, hg⟩ := exists_frame_change h h'
  obtain ⟨g', hg'⟩ := exists_frame_change h' h''
  have e : β'' = β.comp (g'.trans g).toContinuousLinearMap := by
    rw [hg', hg]
    rfl
  have ed : LinearMap.det (g'.trans g).toContinuousLinearMap.toLinearMap =
      LinearMap.det g.toContinuousLinearMap.toLinearMap *
        LinearMap.det g'.toContinuousLinearMap.toLinearMap :=
    LinearMap.det_comp _ _
  have r₁ : relSign ξ β β' = detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) := by
    rw [hg]
    exact relSign_comp ξ h.1 g
  have r₂ : relSign ξ β' β'' = detSign (LinearMap.det g'.toContinuousLinearMap.toLinearMap) := by
    rw [hg']
    exact relSign_comp ξ h'.1 g'
  have r₃ : relSign ξ β β'' =
      detSign (LinearMap.det (g'.trans g).toContinuousLinearMap.toLinearMap) := by
    rw [e]
    exact relSign_comp ξ h.1 _
  rw [r₁, r₂, r₃, ed, detSign_mul (det_continuousLinearEquiv_ne_zero ξ g)
    (det_continuousLinearEquiv_ne_zero ξ g'), mul_comm]

theorem relSign_self {y : Y} {β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)}
    (h : IsNormalFrame ξ y β) : relSign ξ β β = 1 := by
  have e := relSign_trans ξ h h h
  exact mul_eq_left.1 e

theorem isLocallyConstant_relSign {Z : Type*} [TopologicalSpace Z]
    (b b' : Z → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) (hb : Continuous b)
    (hb' : Continuous b') (hi : ∀ z, Injective (b z))
    (hg : ∀ z, ∃ g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ),
      b' z = (b z).comp g.toContinuousLinearMap) :
    IsLocallyConstant fun z => relSign ξ (b z) (b' z) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z₀ => ?_
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (b z₀).toLinearMap
    (LinearMap.ker_eq_bot.2 (hi z₀))
  let Lc : (Fin ξ.amb → ℝ) →L[ℝ] (Fin ξ.rank → ℝ) := L.toContinuousLinearMap
  let D₁ : Z → ℝ := fun z => (Lc.comp (b z)).det
  let D₂ : Z → ℝ := fun z => (Lc.comp (b' z)).det
  have c₁ : Continuous D₁ := ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp hb)
  have c₂ : Continuous D₂ := ContinuousLinearMap.continuous_det.comp
    (continuous_const.clm_comp hb')
  have h₁ : D₁ z₀ = 1 := by
    change LinearMap.det (L ∘ₗ (b z₀).toLinearMap) = 1
    rw [hL, LinearMap.det_id]
  have prod : ∀ z (g : (Fin ξ.rank → ℝ) ≃L[ℝ] (Fin ξ.rank → ℝ)),
      b' z = (b z).comp g.toContinuousLinearMap →
        D₂ z = D₁ z * LinearMap.det g.toContinuousLinearMap.toLinearMap := fun z g e => by
    change LinearMap.det (L ∘ₗ (b' z).toLinearMap) = _
    rw [e]
    exact LinearMap.det_comp (L ∘ₗ (b z).toLinearMap) g.toContinuousLinearMap.toLinearMap
  have h₂ : D₂ z₀ ≠ 0 := by
    obtain ⟨g, e⟩ := hg z₀
    rw [prod z₀ g e, h₁, one_mul]
    exact det_continuousLinearEquiv_ne_zero ξ g
  have eq : ∀ z, 0 < D₁ z → relSign ξ (b z) (b' z) = detSign (D₂ z) := fun z hz => by
    obtain ⟨g, e⟩ := hg z
    have p := prod z g e
    have r : relSign ξ (b z) (b' z) =
        detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) := by
      rw [e]
      exact relSign_comp ξ (hi z) g
    have pos : detSign (D₁ z) = 1 := by
      rw [detSign, ite_eq_left hz]
    rw [r, p, detSign_mul hz.ne' (det_continuousLinearEquiv_ne_zero ξ g), pos, one_mul]
  have pos₁ : ∀ᶠ z in 𝓝 z₀, 0 < D₁ z :=
    c₁.continuousAt.eventually_const_lt (by rw [h₁]; exact one_pos)
  filter_upwards [pos₁, eventually_detSign c₂.continuousAt h₂] with z hz h
  rw [eq z hz, eq z₀ (by rw [h₁]; exact one_pos), h.2]

end Frames

theorem exists_bundleOrientation {π : Type} [Group π] {Y : Type} [TopologicalSpace Y]
    (U : UniversalCover π Y) [LocallyPathConnectedSpace U.space] (ξ : ProjectionBundle Y) :
    ∃ w : π →* ℤˣ, Nonempty (BundleOrientation w U ξ) := by
  let β₀ : U.space → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) := fun u =>
    frameAt (ξ := ξ) (U.proj u)
  have h₀ : ∀ u, IsNormalFrame ξ (U.proj u) (β₀ u) := fun u => isNormalFrame_frameAt _
  let b : U.space → U.space → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) := fun a u =>
    (ξ.proj (U.proj u)).comp (β₀ a)
  have bc : ∀ a, Continuous (b a) := fun a =>
    (ξ.proj.continuous.comp U.proj.continuous).clm_comp continuous_const
  let V : U.space → Set U.space := fun a => {u | Injective (b a u)}
  have Vo : ∀ a, IsOpen (V a) := fun a => ContinuousLinearMap.isOpen_injective.preimage (bc a)
  have baa : ∀ a, b a a = β₀ a := fun a => ContinuousLinearMap.ext fun v => (h₀ a).2 v
  have mem : ∀ a, a ∈ V a := fun a => by
    change Injective (b a a)
    rw [baa]
    exact (h₀ a).1
  have hn : ∀ a u, u ∈ V a → IsNormalFrame ξ (U.proj u) (b a u) := fun a u h =>
    ⟨h, fun v => DFunLike.congr_fun (ξ.idem (U.proj u)) (β₀ a v)⟩
  have lc : ∀ {Z : Type} [TopologicalSpace Z] (a c : U.space) (u : Z → U.space), Continuous u →
      (∀ z, u z ∈ V a) → (∀ z, u z ∈ V c) →
      IsLocallyConstant fun z => relSign ξ (b a (u z)) (b c (u z)) := by
    intro Z _ a c u hu ha hc
    exact isLocallyConstant_relSign ξ _ _ ((bc a).comp hu) ((bc c).comp hu) ha
      fun z => exists_frame_change (hn a _ (ha z)) (hn c _ (hc z))
  let core : FiberBundleCore U.space U.space ℤˣ :=
    { baseSet := V
      isOpen_baseSet := Vo
      indexAt := id
      mem_baseSet_at := mem
      coordChange := fun a c u v => relSign ξ (b a u) (b c u) * v
      coordChange_self := fun a u hu v => by rw [relSign_self ξ (hn a u hu), one_mul]
      continuousOn_coordChange := fun a c => by
        rw [continuousOn_iff_continuous_domRestrict]
        have h := lc (Z := ↥((V a ∩ V c) ×ˢ (univ : Set ℤˣ))) a c (fun p => p.1.1)
          (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1.1) (fun p => p.2.1.2)
        exact h.continuous.mul (continuous_snd.comp continuous_subtype_val)
      coordChange_comp := fun a c d u hu v => by
        rw [← mul_assoc, relSign_trans ξ (hn a u hu.1.1) (hn c u hu.1.2) (hn d u hu.2)] }
  have hcov : IsCoveringMap core.proj := FiberBundle.isCoveringMap (F := ℤˣ) (E := core.Fiber)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty U.space)
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id U.space) x₀
    (⟨x₀, (1 : ℤˣ)⟩ : core.TotalSpace) rfl
  have hproj : ∀ u, (s u).1 = u := fun u => congrFun hs u
  let σ₀ : U.space → ℤˣ := fun u => show ℤˣ from (s u).2
  let τ : U.space → U.space → ℤˣ := fun a u => show ℤˣ from (core.localTriv a (s u)).2
  have hτ : ∀ a u, τ a u = relSign ξ (b (s u).1 (s u).1) (b a (s u).1) * σ₀ u :=
    fun _ _ => rfl
  have τc : ∀ a, ContinuousOn (τ a) (V a) := fun a => by
    refine continuous_snd.comp_continuousOn ((core.localTriv a).continuousOn.comp
      s.continuous.continuousOn fun u hu => ?_)
    change (s u) ∈ core.proj ⁻¹' V a
    change (s u).1 ∈ V a
    rwa [hproj]
  let sg : U.space → ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) → ℤˣ := fun u β =>
    σ₀ u * relSign ξ (β₀ u) β
  have rep : ∀ a u β, u ∈ V a → IsNormalFrame ξ (U.proj u) β →
      sg u β = τ a u * relSign ξ (b a u) β := by
    intro a u β hu hβ
    rw [hτ, hproj, baa]
    change σ₀ u * relSign ξ (β₀ u) β = relSign ξ (β₀ u) (b a u) * σ₀ u * relSign ξ (b a u) β
    rw [← relSign_trans ξ (h₀ u) (hn a u hu) hβ]
    ac_rfl
  have sglc : IsLocallyConstant fun p : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
      IsNormalFrame ξ (U.proj p.1) p.2} => sg p.1.1 p.1.2 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ => ?_
    set a := p₀.1.1 with ha
    let Z := {p : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
      IsNormalFrame ξ (U.proj p.1) p.2} // p.1.1 ∈ V a}
    have c₁ : Continuous fun z : Z => z.1.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have c₂ : Continuous fun z : Z => z.1.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have r : IsLocallyConstant fun z : Z => relSign ξ (b a z.1.1.1) z.1.1.2 :=
      isLocallyConstant_relSign ξ (fun z : Z => b a z.1.1.1) (fun z : Z => z.1.1.2)
        ((bc a).comp c₁) c₂ (fun z => z.2)
        fun z => exists_frame_change (hn a _ z.2) z.1.2
    have τl : IsLocallyConstant fun z : Z => τ a z.1.1.1 :=
      (IsLocallyConstant.iff_continuous _).2 ((τc a).comp_continuous c₁ fun z => z.2)
    have both : IsLocallyConstant fun z : Z => sg z.1.1.1 z.1.1.2 := by
      have e : (fun z : Z => sg z.1.1.1 z.1.1.2) =
          fun z : Z => τ a z.1.1.1 * relSign ξ (b a z.1.1.1) z.1.1.2 :=
        funext fun z => rep a _ _ z.2 z.1.2
      rw [e]
      exact τl.comp₂ r (· * ·)
    have hz₀ : p₀.1.1 ∈ V a := mem a
    have h := (IsLocallyConstant.iff_eventually_eq _).1 both ⟨p₀, hz₀⟩
    have o : IsOpen {p : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
        IsNormalFrame ξ (U.proj p.1) p.2} | p.1.1 ∈ V a} :=
      (Vo a).preimage (continuous_fst.comp continuous_subtype_val)
    have m := o.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p₀, hz₀⟩
    change ∀ᶠ p in 𝓝 p₀, _
    rw [show p₀ = (⟨p₀, hz₀⟩ : Z).1 from rfl, ← m, eventually_map]
    exact h
  have moved : ∀ (g : π) (u : U.space), IsNormalFrame ξ (U.proj (g • u)) (β₀ u) := fun g u => by
    rw [U.proj_smul]
    exact h₀ u
  have shift : ∀ (g : π) (u : U.space) (β : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)),
      sg (g • u) β = σ₀ (g • u) * σ₀ u * sg u β := fun g u β => by
    have e : β₀ (g • u) = β₀ u := by
      change frameAt (ξ := ξ) (U.proj (g • u)) = frameAt (ξ := ξ) (U.proj u)
      rw [U.proj_smul]
    change σ₀ (g • u) * relSign ξ (β₀ (g • u)) β =
      σ₀ (g • u) * σ₀ u * (σ₀ u * relSign ξ (β₀ u) β)
    rw [e, mul_assoc, ← mul_assoc (σ₀ u), Int.units_mul_self, one_mul]
  have const : ∀ g : π, IsLocallyConstant fun u => σ₀ (g • u) * σ₀ u := by
    intro g
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have cont : ∀ h : π, ∀ᶠ u in 𝓝 a, ∀ hu : u ∈ V a,
        IsNormalFrame ξ (U.proj (h • u)) (b a u) := fun h =>
      Eventually.of_forall fun u hu => by
        rw [U.proj_smul]
        exact hn a u hu
    have lcs : ∀ h : π, IsLocallyConstant fun u : V a => sg (h • u.1) (b a u.1) := fun h => by
      have c : Continuous fun u : V a =>
          (⟨(h • u.1, b a u.1), by
            change IsNormalFrame ξ (U.proj (h • u.1)) (b a u.1)
            rw [U.proj_smul]
            exact hn a _ u.2⟩ : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
              IsNormalFrame ξ (U.proj p.1) p.2}) :=
        (((continuous_const_smul h).comp continuous_subtype_val).prodMk
          ((bc a).comp continuous_subtype_val)).subtype_mk _
      exact sglc.comp_continuous c
    have key : IsLocallyConstant fun u : V a => σ₀ (g • u.1) * σ₀ u.1 := by
      have e : (fun u : V a => σ₀ (g • u.1) * σ₀ u.1) =
          fun u : V a => sg (g • u.1) (b a u.1) * sg ((1 : π) • u.1) (b a u.1) := by
        funext u
        rw [one_smul, shift g u.1, mul_assoc,
          show sg u.1 (b a u.1) * sg u.1 (b a u.1) = 1 from Int.units_mul_self _, mul_one]
      rw [e]
      exact (lcs g).comp₂ (lcs 1) (· * ·)
    have h := (IsLocallyConstant.iff_eventually_eq _).1 key ⟨a, mem a⟩
    have m := (Vo a).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨a, mem a⟩
    change ∀ᶠ u in 𝓝 a, σ₀ (g • u) * σ₀ u = σ₀ (g • a) * σ₀ a
    rw [show a = (⟨a, mem a⟩ : V a).1 from rfl, ← m, eventually_map]
    exact h
  let χ : π → ℤˣ := fun g => σ₀ (g • x₀) * σ₀ x₀
  have hχ : ∀ g u, σ₀ (g • u) * σ₀ u = χ g := fun g u =>
    (const g).apply_eq_of_preconnectedSpace u x₀
  have equiv : ∀ (g : π) u β, sg (g • u) β = χ g * sg u β := fun g u β => by
    rw [shift, hχ]
  have mulχ : ∀ g h : π, χ (g * h) = χ g * χ h := fun g h => by
    have e := equiv (g * h) x₀ (β₀ x₀)
    rw [mul_smul, equiv g, equiv h, ← mul_assoc] at e
    exact (mul_right_cancel e).symm
  refine ⟨MonoidHom.mk' χ mulχ, ⟨{ sign := sg
                                   frame_change := fun e β g hβ => ?_
                                   isLocallyConstant := sglc
                                   equivariant := fun g e β _ => equiv g e β }⟩⟩
  have hβ' : IsNormalFrame ξ (U.proj e) (β.comp g.toContinuousLinearMap) :=
    ⟨hβ.1.comp g.injective, fun v => hβ.2 (g v)⟩
  have r : sg e (β.comp g.toContinuousLinearMap) =
      sg e β * detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap) := by
    change σ₀ e * relSign ξ (β₀ e) (β.comp g.toContinuousLinearMap) =
      σ₀ e * relSign ξ (β₀ e) β * detSign (LinearMap.det g.toContinuousLinearMap.toLinearMap)
    rw [← relSign_trans ξ (h₀ e) hβ hβ', relSign_comp ξ hβ.1 g]
    ac_rfl
  rw [r, Units.val_mul, detSign_coe (det_continuousLinearEquiv_ne_zero ξ g)]

section Boundary

open _root_.Novikov.SmoothCobordism (CompactManifold BoundaryParametrization)

theorem nonempty_boundaryOrientation {N : ℕ} {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type}
    [TopologicalSpace Y] {U : UniversalCover π Y} {ξ : ProjectionBundle Y}
    {M : CompactManifold.{0} (manifoldModel (N + 1))} {φ : C(M, Y)} {s : ℕ}
    (F : StableFraming (manifoldModel (N + 1)) (ξ.pullback φ) s) (ε : BundleOrientation w U ξ)
    {B : CompactManifold.{0} (closedModel N)} (β : BoundaryParametrization B M) (ψ : C(B, Y))
    (hψ : ∀ q, ψ q = φ (β.toFun q)) : Nonempty (Orientation (closedModel N) w U ψ) := by
  classical
  cases isEmpty_or_nonempty B with
  | inl h =>
    exact ⟨{ sign := fun _ => 1
             compatible := fun x => isEmptyElim (α := B) x.1.1
             equivariant := fun _ x => isEmptyElim (α := B) x.1.1 }⟩
  | inr h =>
    obtain ⟨c, hc, hc0⟩ := Novikov.HomotopySphere.exists_collar (n := N) (M := B) (W := M)
      (i := β.toFun) β.isSmoothEmbedding β.range_eq.le
    set t₀ : EuclideanHalfSpace 1 := Novikov.HomotopySphere.halfLine 0 le_rfl with ht₀
    let J := manifoldModel (N + 1)
    let I := (closedModel N).prod (𝓡∂ 1)
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    let L : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin N → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
          finrank_euclideanSpace_fin])
    let Dc : B → ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (N + 1) → ℝ) := fun q =>
      mfderiv I J c (q, t₀)
    let D : B → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) := fun q =>
      (Dc q).comp L.toContinuousLinearMap
    have hD0 : ∀ q, (D q).det ≠ 0 := fun q => by
      let e := (hc.isLocalDiffeomorph (q, t₀)).mfderivToContinuousLinearEquiv hn
      let e' : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ) :=
        L.trans (show ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] (Fin (N + 1) → ℝ) from e)
      have h : D q = e'.toContinuousLinearMap := rfl
      rw [h]
      exact (LinearEquiv.isUnit_det' e'.toLinearEquiv).ne_zero
    have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
    have lift : ∀ x : Cover U ψ, φ (β.toFun x.1.1) = U.proj x.1.2 := fun x =>
      (hψ x.1.1).symm.trans x.2
    let ι : Cover U ψ → Cover U φ := fun x => ⟨(β.toFun x.1.1, x.1.2), lift x⟩
    have hι : Continuous ι := by
      refine Continuous.subtype_mk ?_ _
      exact (hβ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    refine ⟨{ sign := fun x => framingSign F ε (ι x) * detSign (D x.1.1).det
              compatible := fun x => ?_
              equivariant := fun g x => ?_ }⟩
    swap
    · have h : ι (g • x) = g • ι x := rfl
      have e := (Novikov.WallSurgery.Odd.framingOrientation F ε).equivariant g (ι x)
      change framingSign F ε (ι (g • x)) * detSign (D x.1.1).det =
        w g * (framingSign F ε (ι x) * detSign (D x.1.1).det)
      rw [h]
      exact (congrArg (· * detSign (D x.1.1).det) e).trans (mul_assoc _ _ _)
    set q₀ := x.1.1 with hq₀
    set p₀ := β.toFun q₀ with hp₀
    set e := chartAt (Fin N → ℝ) q₀ with he
    set f : B × EuclideanHalfSpace 1 → ManifoldHalfSpace (N + 1) :=
      fun z => chartAt (ManifoldHalfSpace (N + 1)) p₀ (c z) with hf
    have hc0' : ∀ q, c (q, t₀) = β.toFun q := hc0
    have hsrc : ∀ᶠ q in 𝓝 q₀, β.toFun q ∈ (chartAt (ManifoldHalfSpace (N + 1)) p₀).source :=
      hβ.continuousAt.preimage_mem_nhds
        ((chartAt (ManifoldHalfSpace (N + 1)) p₀).open_source.mem_nhds (mem_chart_source _ p₀))
    have hcs : ContMDiff I J ∞ c := hc.isLocalDiffeomorph.contMDiff
    have hfs : ∀ q, β.toFun q ∈ (chartAt (ManifoldHalfSpace (N + 1)) p₀).source →
        ContMDiffAt I J ∞ f (q, t₀) := fun q hq => by
      have h₁ : ContMDiffAt J J ∞ (chartAt (ManifoldHalfSpace (N + 1)) p₀) (c (q, t₀)) := by
        refine contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀) ?_
        rw [hc0']
        exact hq
      exact h₁.comp (q, t₀) hcs.contMDiffAt
    set x₀ : B × EuclideanHalfSpace 1 := (q₀, t₀) with hx₀
    let Φ : B × EuclideanHalfSpace 1 →
        ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (N + 1) → ℝ) :=
      inTangentCoordinates I J id f (mfderiv I J f) x₀
    have Φc : ContinuousAt Φ x₀ := by
      have h := ContMDiffAt.mfderiv_const (m := 0) (hfs q₀ (mem_chart_source _ p₀))
        (by
          rw [zero_add]
          exact_mod_cast le_top)
      exact h.continuousAt
    have Φq : ContinuousAt (fun q => ((Φ (q, t₀)).comp L.toContinuousLinearMap).det) q₀ := by
      refine ContinuousLinearMap.continuous_det.continuousAt.comp ?_
      refine ContinuousAt.clm_comp ?_ continuousAt_const
      exact Φc.comp (f := fun q : B => (q, t₀)) (continuous_id.prodMk continuous_const).continuousAt
    let A : B → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) := fun q =>
      mfderiv J J (chartAt (ManifoldHalfSpace (N + 1)) p₀) (β.toFun q)
    have hfA : ∀ q, β.toFun q ∈ (chartAt (ManifoldHalfSpace (N + 1)) p₀).source →
        (show ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (N + 1) → ℝ) from
          mfderiv I J f (q, t₀)) = (A q).comp (Dc q) := fun q hq => by
      have h₁ : ContMDiffAt J J ∞ (chartAt (ManifoldHalfSpace (N + 1)) p₀) (c (q, t₀)) := by
        refine contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p₀) ?_
        rw [hc0']
        exact hq
      have h := mfderiv_comp (q, t₀) (h₁.mdifferentiableAt hn) (hcs.contMDiffAt.mdifferentiableAt hn)
      refine h.trans ?_
      change (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from
        mfderiv J J (chartAt (ManifoldHalfSpace (N + 1)) p₀) (c (q, t₀))).comp (Dc q) =
          (A q).comp (Dc q)
      rw [hc0']
    have hfT : ∀ q, q ∈ e.source →
        β.toFun q ∈ (chartAt (ManifoldHalfSpace (N + 1)) p₀).source →
        ∃ T : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
            ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)),
          (show ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (N + 1) → ℝ) from
            mfderiv I J f (q, t₀)) = (Φ (q, t₀)).comp T ∧
          T.det = (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
            mfderiv (closedModel N) (closedModel N) e q).det := by
      intro q hq hq'
      set x : B × EuclideanHalfSpace 1 := (q, t₀) with hx
      have hxs : x ∈ (chartAt (ModelProd (Fin N → ℝ) (EuclideanHalfSpace 1)) x₀).source := by
        change x ∈ (e.prod (chartAt (EuclideanHalfSpace 1) t₀)).source
        exact ⟨hq, mem_chart_source _ t₀⟩
      have hxx : x ∈ (chartAt (ModelProd (Fin N → ℝ) (EuclideanHalfSpace 1)) x).source :=
        mem_chart_source _ x
      set core := tangentBundleCore I (B × EuclideanHalfSpace 1) with hcore
      set a₀ := achart (ModelProd (Fin N → ℝ) (EuclideanHalfSpace 1)) x₀ with ha₀
      set a := achart (ModelProd (Fin N → ℝ) (EuclideanHalfSpace 1)) x with ha
      let S : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) := core.coordChange a₀ a x
      let T : ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) := core.coordChange a a₀ x
      have ST : ∀ v, S (T v) = v := fun v => by
        have h₁ := core.coordChange_comp a a₀ a x ⟨⟨hxx, hxs⟩, hxx⟩ v
        exact h₁.trans (core.coordChange_self a x hxx v)
      have Φe : Φ x = (show ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (Fin (N + 1) → ℝ) from mfderiv I J f x).comp S := by
        have h := inTangentCoordinates_eq (I := I) (I' := J) (f := id) (g := f)
          (ϕ := mfderiv I J f) (x₀ := x₀) (x := x) hxs
          (by
            rw [chartAt_self_eq]
            exact mem_univ _)
        refine h.trans ?_
        refine ContinuousLinearMap.ext fun v => ?_
        have self : achart (ManifoldHalfSpace (N + 1)) (f x) =
            achart (ManifoldHalfSpace (N + 1)) (f x₀) := by
          refine Subtype.ext ?_
          change chartAt (ManifoldHalfSpace (N + 1)) (f x) =
            chartAt (ManifoldHalfSpace (N + 1)) (f x₀)
          rw [chartAt_self_eq, chartAt_self_eq]
        rw [self]
        exact (tangentBundleCore J (ManifoldHalfSpace (N + 1))).coordChange_self
          (achart (ManifoldHalfSpace (N + 1)) (f x₀)) (f x) (by
            change f x ∈ (chartAt (ManifoldHalfSpace (N + 1)) (f x₀)).source
            rw [chartAt_self_eq]
            exact mem_univ _) _
      refine ⟨T, ?_, ?_⟩
      · refine ContinuousLinearMap.ext fun v => ?_
        change (show ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin (N + 1) → ℝ) from
          mfderiv I J f x) v = Φ x (T v)
        rw [Φe, ContinuousLinearMap.comp_apply, ST]
      · have h₁ := TangentBundle.continuousLinearMapAt_trivializationAt (I := I) (x₀ := x₀)
          (x := x) hxs
        have h₂ := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I)
          (b₀ := x₀) (b := x) hxs
        have hT : T = (show ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
            ((Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) from
              mfderiv I 𝓘(ℝ, (Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) (extChartAt I x₀) x) :=
          h₂.symm.trans h₁
        have d₁ : MDifferentiableAt (closedModel N) 𝓘(ℝ, Fin N → ℝ) (extChartAt (closedModel N) q₀)
            q := mdifferentiableAt_extChartAt hq
        have d₂ : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
            (extChartAt (𝓡∂ 1) t₀) t₀ := mdifferentiableAt_extChartAt (mem_chart_source _ t₀)
        have hprod := mfderiv_prodMap (p := (q, t₀)) d₁ d₂
        have hid : ∀ v, (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) from
            mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡∂ 1) t₀) t₀) v = v := by
          intro v
          have g₁ := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡∂ 1) (x₀ := t₀)
            (x := t₀) (mem_chart_source _ t₀)
          have g₂ := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := 𝓡∂ 1)
            (b₀ := t₀) (b := t₀) (mem_chart_source _ t₀)
          have g := g₁.symm.trans g₂
          exact (DFunLike.congr_fun g v).trans
            ((tangentBundleCore (𝓡∂ 1) (EuclideanHalfSpace 1)).coordChange_self
              (achart (EuclideanHalfSpace 1) t₀) t₀ (mem_chart_source _ t₀) v)
        have d₃ : (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
            mfderiv (closedModel N) 𝓘(ℝ, Fin N → ℝ) (extChartAt (closedModel N) q₀) q) =
            (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
              mfderiv (closedModel N) (closedModel N) e q) := rfl
        have hT' : T = (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
            mfderiv (closedModel N) (closedModel N) e q).prodMap
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
          rw [hT]
          have hfun : (extChartAt I x₀ : B × EuclideanHalfSpace 1 →
              (Fin N → ℝ) × EuclideanSpace ℝ (Fin 1)) =
              Prod.map (extChartAt (closedModel N) q₀) (extChartAt (𝓡∂ 1) t₀) := by
            rw [extChartAt_prod]
            rfl
          rw [hfun, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
          refine ContinuousLinearMap.ext fun v => ?_
          refine (DFunLike.congr_fun hprod v).trans ?_
          exact Prod.ext (DFunLike.congr_fun d₃ v.1) (hid v.2)
        rw [hT']
        exact (LinearMap.det_prodMap _ _).trans
          ((congrArg _ LinearMap.det_id).trans (mul_one _))
    have key : ∀ q, q ∈ e.source →
        β.toFun q ∈ (chartAt (ManifoldHalfSpace (N + 1)) p₀).source →
        (A q).det * (D q).det = ((Φ (q, t₀)).comp L.toContinuousLinearMap).det *
          (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
            mfderiv (closedModel N) (closedModel N) e q).det := by
      intro q hq hq'
      obtain ⟨T, hT, hdT⟩ := hfT q hq hq'
      have h₁ : (A q).comp (D q) = (((Φ (q, t₀)).comp L.toContinuousLinearMap)).comp
          (L.symm.toContinuousLinearMap.comp (T.comp L.toContinuousLinearMap)) := by
        refine ContinuousLinearMap.ext fun v => ?_
        have h := DFunLike.congr_fun ((hfA q hq').symm.trans hT) (L v)
        change A q (Dc q (L v)) = Φ (q, t₀) (L (L.symm (T (L v))))
        rw [L.apply_symm_apply]
        exact h
      have h₂ := congrArg (fun m : (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) => m.det) h₁
      have h₃ : (L.symm.toContinuousLinearMap.comp (T.comp L.toContinuousLinearMap)).det =
          T.det := by
        change LinearMap.det (L.symm.toLinearEquiv.toLinearMap ∘ₗ T.toLinearMap ∘ₗ
          (L.symm.toLinearEquiv.symm).toLinearMap) = _
        exact LinearMap.det_conj _ _
      refine (LinearMap.det_comp _ _).symm.trans (h₂.trans ?_)
      refine (LinearMap.det_comp _ _).trans ?_
      exact congrArg _ (h₃.trans hdT)
    have hcomp := framingSign_compatible F ε (ι x)
    have hA0 : ((SignType.sign (A q₀).det : SignType) : ℤ) = 1 := by
      have h : (framingSign F ε (ι x) : ℤ) = framingSign F ε (ι x) *
          ((SignType.sign (A q₀).det : SignType) : ℤ) := hcomp.self_of_nhds
      have u : (framingSign F ε (ι x) : ℤ) ≠ 0 := Units.ne_zero _
      exact mul_left_cancel₀ u (h.symm.trans (mul_one _).symm)
    have hΦ0 : ((Φ (q₀, t₀)).comp L.toContinuousLinearMap).det ≠ 0 ∧
        ((SignType.sign ((Φ (q₀, t₀)).comp L.toContinuousLinearMap).det : SignType) : ℤ) =
          (SignType.sign (D q₀).det : SignType) := by
      have h := key q₀ (mem_chart_source _ q₀) (mem_chart_source _ p₀)
      have hA : (A q₀).det ≠ 0 := fun h0 => by
        rw [h0, sign_zero] at hA0
        exact zero_ne_one hA0
      have hne : ((Φ (q₀, t₀)).comp L.toContinuousLinearMap).det ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at h
        exact mul_ne_zero hA (hD0 q₀) h
      have he1 : (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
          mfderiv (closedModel N) (closedModel N) e q₀).det = 1 := by
        have g₁ := TangentBundle.continuousLinearMapAt_trivializationAt (I := closedModel N)
          (x₀ := q₀) (x := q₀) (mem_chart_source _ q₀)
        have g₂ := TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
          (I := closedModel N) (b₀ := q₀) (b := q₀) (mem_chart_source _ q₀)
        have g := g₁.symm.trans g₂
        have hid : (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
            mfderiv (closedModel N) (closedModel N) e q₀) = ContinuousLinearMap.id ℝ _ :=
          ContinuousLinearMap.ext fun v => (DFunLike.congr_fun g v).trans
            ((tangentBundleCore (closedModel N) B).coordChange_self
              (achart (Fin N → ℝ) q₀) q₀ (mem_chart_source _ q₀) v)
        rw [hid]
        exact LinearMap.det_id
      refine ⟨hne, ?_⟩
      rw [he1, mul_one] at h
      rw [← h, signType_coe_mul, hA0, one_mul]
    have ev₁ : ∀ᶠ q in 𝓝 q₀, q ∈ e.source := e.open_source.mem_nhds (mem_chart_source _ q₀)
    have ev₃ := eventually_detSign Φq hΦ0.1
    have hbase : Tendsto (fun y : Cover U ψ => y.1.1) (𝓝 x) (𝓝 q₀) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have hcomp' := (hι.continuousAt (x := x)).eventually hcomp
    filter_upwards [hcomp', hbase.eventually ev₁, hbase.eventually hsrc,
      hbase.eventually ev₃] with y h₁ h₂ h₃ h₄
    set q := y.1.1 with hq
    have h₅ : (framingSign F ε (ι y) : ℤ) = framingSign F ε (ι x) *
        ((SignType.sign (A q).det : SignType) : ℤ) := h₁
    have k := key q h₂ h₃
    have sD : ∀ z, (detSign (D z).det : ℤ) = ((SignType.sign (D z).det : SignType) : ℤ) :=
      fun z => detSign_coe (hD0 z)
    have s₄ : ((SignType.sign ((Φ (q, t₀)).comp L.toContinuousLinearMap).det : SignType) : ℤ) =
        ((SignType.sign ((Φ (q₀, t₀)).comp L.toContinuousLinearMap).det : SignType) : ℤ) := by
      rw [← detSign_coe h₄.1, ← detSign_coe hΦ0.1, h₄.2]
    have k' := congrArg (fun r : ℝ => ((SignType.sign r : SignType) : ℤ)) k
    simp only [signType_coe_mul] at k'
    rw [s₄, hΦ0.2] at k'
    change ((framingSign F ε (ι y) * detSign (D q).det : ℤˣ) : ℤ) =
      ((framingSign F ε (ι x) * detSign (D q₀).det : ℤˣ) : ℤ) * _
    rw [Units.val_mul, Units.val_mul, sD, sD, h₅, mul_assoc, k', ← mul_assoc]

end Boundary

section Character

open CategoryTheory

theorem exists_coordinate_constant {N : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin N → ℝ) M] (u : Chains ℤ M N)
    (hu : u ∈ (singularComplex ℤ M).cycles N) (q₀ : M) :
    ∃ (e : OpenPartialHomeomorph M (Fin N → ℝ)) (c : Fin N → ℝ),
      e = (chartAt (Fin N → ℝ) q₀).transHomeomorph (Homeomorph.subRight c) ∧
      ∃ V ∈ 𝓝 q₀, V ⊆ e.source ∧ ∃ k : ℤ,
        ∀ y ∈ V, ∀ hy : y ∈ e.source, chartCoordinate N e y hy
          ((relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) N).symm (pointClass N u hu y)) = k := by
  set c := chartAt (Fin N → ℝ) q₀ with hc
  set e : OpenPartialHomeomorph M (Fin N → ℝ) := c.transHomeomorph (Homeomorph.subRight (c q₀))
    with he
  have hes : e.source = c.source := rfl
  have hap : ∀ y, e y = c y - c q₀ := fun _ => rfl
  have h0 : e q₀ = 0 := by rw [hap, sub_self]
  have hq₀ : q₀ ∈ e.source := mem_chart_source _ q₀
  have h0t : (0 : Fin N → ℝ) ∈ e.target := h0 ▸ e.map_source hq₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp e.open_target _ h0t
  set r := ρ / 2 with hr
  have hr0 : 0 < r := by positivity
  have sub : closedBall (0 : Fin N → ℝ) r ⊆ e.target :=
    (closedBall_subset_ball (by rw [hr]; linarith)).trans hball
  set K : Set M := e.symm '' closedBall (0 : Fin N → ℝ) r with hK
  have Kc : IsCompact K :=
    (isCompact_closedBall (0 : Fin N → ℝ) r).image_of_continuousOn (e.continuousOn_symm.mono sub)
  have Ks : K ⊆ e.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact e.map_target (sub hv)
  have image : (e '' K : Set (Fin N → ℝ)) = closedBall 0 r := by
    rw [hK, image_image]
    exact Eq.trans (image_congr fun v hv => e.right_inv (sub hv)) (image_id' _)
  have VK : e.source ∩ e ⁻¹' ball (0 : Fin N → ℝ) r ⊆ K := fun y hy =>
    ⟨e y, ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  have Vn : e.source ∩ e ⁻¹' ball (0 : Fin N → ℝ) r ∈ 𝓝 q₀ := by
    refine Filter.inter_mem (e.open_source.mem_nhds hq₀) ?_
    refine (e.continuousAt hq₀).preimage_mem_nhds ?_
    rw [h0]
    exact ball_mem_nhds _ hr0
  let X := TopCat.of M
  obtain ⟨i⟩ := nonempty_chart_supportIso (d := N) (N := X) e K Kc Ks r hr0.le image
  let β := OAI.AlgebraicGeometry.CycleClass.Geometric.ManifoldCompactSupport.Cycles.realChartCompactSupportClass
    N (X := X) e K Kc Ks
  set lK : Relative.Homology ℤ Kᶜ N := (Chains.supportedComplex ℤ (Kᶜ : Set M)).projection.homologyMap N
    ((singularComplex ℤ M).cycleClass u hu) with hlK
  set a := (relativeEquivChains X (Kᶜ : Set M) N).symm lK with ha
  have pt : ∀ y (hy : y ∈ K), pointClass N u hu y =
      relativeEquivChains X ({y}ᶜ : Set M) N
        (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomologyPresheaf.Cycles.localHomologyToPoint
          X K y hy N a) := by
    intro y hy
    rw [← relativeEquivChains_toPoint (M := M) N K y hy a]
    erw [ha, (relativeEquivChains X (Kᶜ : Set M) N).apply_symm_apply]
    rw [hlK]
    unfold pointClass
    erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
    refine congrArg ((Relative.complex ℤ ({y}ᶜ : Set M)).quotientMap N) (Subtype.ext ?_)
    change (Chains.supportedComplex ℤ ({y}ᶜ : Set M)).projection.f N u =
      (Chains.supportedComplex ℤ ({y}ᶜ : Set M)).projection.f N
        (Chains.push ℤ (ContinuousMap.id M) N u)
    rw [push_id]
  have atβ : ∀ y (hy : y ∈ K),
      OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomologyPresheaf.Cycles.localHomologyToPoint
        X K y hy N β = chartLocalClass N (M := X) e y (Ks hy) := by
    intro y hy
    have h₁ := OAI.AlgebraicGeometry.CycleClass.Geometric.ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint
      N (X := X) e K Kc Ks y hy
    have h₂ := chartLocalClass_eq_coordinate N (M := X) e y (Ks hy)
    exact h₁.trans h₂.symm
  let p₀ := (OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomologyPresheaf.Cycles.localHomologyToPoint
    X K q₀ (VK (mem_of_mem_nhds Vn)) N).hom
  let t : ℤ := i.hom β
  let gen := i.inv (1 : ℤ)
  have smul : ∀ z, z = (show ℤ from i.hom z) • gen := by
    intro z
    have h₁ : i.inv (i.hom z) = z := ConcreteCategory.congr_hom i.hom_inv_id z
    have h₂ : (show ℤ from i.hom z) = (show ℤ from i.hom z) • (1 : ℤ) := by
      rw [smul_eq_mul, mul_one]
    calc z = i.inv (i.hom z) := h₁.symm
      _ = i.inv ((show ℤ from i.hom z) • (1 : ℤ)) := by
          exact congrArg _ h₂
      _ = (show ℤ from i.hom z) • gen := map_zsmul i.inv.hom _ _
  have tt : t * t = 1 := by
    have hq := VK (mem_of_mem_nhds Vn)
    have g : chartCoordinate N (M := X) e q₀ (Ks hq) (p₀ β) = 1 := by
      have e₁ : p₀ β = chartLocalClass N (M := X) e q₀ (Ks hq) := atβ q₀ hq
      rw [e₁]
      exact chartCoordinate_class N (M := X) e q₀ (Ks hq)
    have h : chartCoordinate N (M := X) e q₀ (Ks hq) (p₀ β) =
        t * chartCoordinate N (M := X) e q₀ (Ks hq) (p₀ gen) := by
      conv_lhs => rw [smul β]
      rw [map_zsmul, map_zsmul, smul_eq_mul]
    rw [g] at h
    exact Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ h.symm)
  set k : ℤ := (show ℤ from i.hom a) * t with hk
  have ak : a = k • β := by
    conv_lhs => rw [smul a]
    conv_rhs => rw [smul β]
    rw [smul_smul, hk, mul_assoc]
    change _ = ((show ℤ from i.hom a) * (t * t)) • gen
    rw [tt, mul_one]
  refine ⟨e, c q₀, he, _, Vn, inter_subset_left, k, fun y hy hys => ?_⟩
  have hyK := VK hy
  rw [pt y hyK, LinearEquiv.symm_apply_apply, ak, map_zsmul, map_zsmul]
  erw [atβ y hyK]
  rw [chartCoordinate_class, smul_eq_mul, mul_one]

theorem character_eq_one_of_orientation {N : ℕ} {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type}
    [TopologicalSpace Y] {U : UniversalCover π Y} {B : Type} [TopologicalSpace B] [T2Space B]
    [ChartedSpace (Fin N → ℝ) B] [IsManifold (closedModel N) ∞ B] {ψ : C(B, Y)}
    (o : Orientation (closedModel N) w U ψ) (u : Chains ℤ B N)
    (hu : u ∈ (singularComplex ℤ B).cycles N) (g : π) (x₀ : Cover U ψ)
    (hp : Joined x₀ (g • x₀)) (h0 : pointClass N u hu x₀.1.1 ≠ 0) : w g = 1 := by
  let m : Cover U ψ → ℤ := fun x => (o.sign x : ℤ) *
    chartCoordinate N (M := B) (chartAt (Fin N → ℝ) x.1.1) x.1.1 (mem_chart_source _ x.1.1)
      ((relativeEquivChains (TopCat.of B) ({x.1.1}ᶜ : Set B) N).symm (pointClass N u hu x.1.1))
  have lc : IsLocallyConstant m := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    set q₀ := x.1.1 with hq₀
    obtain ⟨e, c, he, V, hV, hVs, k, hk⟩ := exists_coordinate_constant u hu q₀
    have base : Tendsto (fun y : Cover U ψ => y.1.1) (𝓝 x) (𝓝 q₀) :=
      (continuous_fst.comp continuous_subtype_val).continuousAt
    have near : ∀ᶠ y in 𝓝 x, m y = (o.sign x : ℤ) * k := by
      filter_upwards [base.eventually (show ∀ᶠ q in 𝓝 q₀, q ∈ V from hV), o.compatible x]
        with x' hxV hcomp
      set y := x'.1.1 with hy
      set c₀ := chartAt (Fin N → ℝ) q₀ with hc₀
      have hap : ∀ z, e z = c₀ z - c := fun z => by
        rw [he]
        rfl
      have hes : e.source = c₀.source := by
        rw [he]
        rfl
      set cy := chartAt (Fin N → ℝ) y with hcy
      have hye : y ∈ e.source := hVs hxV
      have hyc₀ : y ∈ c₀.source := hes ▸ hye
      have hycy : y ∈ cy.source := mem_chart_source _ y
      set A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := fderiv ℝ (cy.symm.trans e) (cy y) with hA
      set B' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := fderiv ℝ (e.symm.trans cy) (e y) with hB
      have m₁ : cy ∈ IsManifold.maximalAtlas (closedModel N) ∞ B :=
        IsManifold.chart_mem_maximalAtlas y
      have m₂ : c₀ ∈ IsManifold.maximalAtlas (closedModel N) ∞ B :=
        IsManifold.chart_mem_maximalAtlas q₀
      have t₁ : ContDiffOn ℝ ∞ (cy.symm.trans c₀) (cy.symm.trans c₀).source := by
        have h := (contDiffGroupoid ∞ (closedModel N)).compatible_of_mem_maximalAtlas m₁ m₂
        have h' := h.1
        simpa [contDiffPregroupoid, closedModel] using h'
      have t₂ : ContDiffOn ℝ ∞ (c₀.symm.trans cy) (c₀.symm.trans cy).source := by
        have h := (contDiffGroupoid ∞ (closedModel N)).compatible_of_mem_maximalAtlas m₂ m₁
        have h' := h.1
        simpa [contDiffPregroupoid, closedModel] using h'
      have s₁ : cy y ∈ (cy.symm.trans c₀).source := by
        refine ⟨cy.map_source hycy, ?_⟩
        change cy.symm (cy y) ∈ c₀.source
        rw [cy.left_inv hycy]
        exact hyc₀
      have s₂ : c₀ y ∈ (c₀.symm.trans cy).source := by
        refine ⟨c₀.map_source hyc₀, ?_⟩
        change c₀.symm (c₀ y) ∈ cy.source
        rw [c₀.left_inv hyc₀]
        exact hycy
      have d₁ : HasFDerivAt (cy.symm.trans c₀) (fderiv ℝ (cy.symm.trans c₀) (cy y)) (cy y) :=
        ((t₁.contDiffAt ((cy.symm.trans c₀).open_source.mem_nhds s₁)).differentiableAt
          (by simp)).hasFDerivAt
      have d₂ : HasFDerivAt (c₀.symm.trans cy) (fderiv ℝ (c₀.symm.trans cy) (c₀ y)) (c₀ y) :=
        ((t₂.contDiffAt ((c₀.symm.trans cy).open_source.mem_nhds s₂)).differentiableAt
          (by simp)).hasFDerivAt
      have eA : A = fderiv ℝ (cy.symm.trans c₀) (cy y) := by
        have h : (cy.symm.trans e : (Fin N → ℝ) → (Fin N → ℝ)) =
            fun v => (cy.symm.trans c₀) v - c := funext fun v => hap _
        rw [hA, h, fderiv_sub_const]
      have dB : HasFDerivAt (e.symm.trans cy) (fderiv ℝ (c₀.symm.trans cy) (c₀ y)) (e y) := by
        have h : (e.symm.trans cy : (Fin N → ℝ) → (Fin N → ℝ)) =
            fun v => (c₀.symm.trans cy) (v + c) := by
          rw [he]
          rfl
        rw [h]
        have d₂' : HasFDerivAt (c₀.symm.trans cy) (fderiv ℝ (c₀.symm.trans cy) (c₀ y))
            (e y + c) := by
          rw [hap, sub_add_cancel]
          exact d₂
        have h' := d₂'.comp (e y) ((hasFDerivAt_id (e y)).add_const c)
        rwa [ContinuousLinearMap.comp_id] at h'
      have eB : B' = fderiv ℝ (c₀.symm.trans cy) (c₀ y) := by rw [hB, dB.fderiv]
      have inv : (c₀.symm.trans cy) ∘ (cy.symm.trans c₀) =ᶠ[𝓝 (cy y)] id := by
        filter_upwards [(cy.symm.trans c₀).open_source.mem_nhds s₁] with v hv
        change cy (c₀.symm (c₀ (cy.symm v))) = v
        rw [c₀.left_inv (show cy.symm v ∈ c₀.source from hv.2),
          cy.right_inv (show v ∈ cy.target from hv.1)]
      have comp : (fderiv ℝ (c₀.symm.trans cy) (c₀ y)).comp
          (fderiv ℝ (cy.symm.trans c₀) (cy y)) = ContinuousLinearMap.id ℝ _ := by
        have d₂' : HasFDerivAt (c₀.symm.trans cy) (fderiv ℝ (c₀.symm.trans cy) (c₀ y))
            ((cy.symm.trans c₀) (cy y)) := by
          change HasFDerivAt _ _ (c₀ (cy.symm (cy y)))
          rw [cy.left_inv hycy]
          exact d₂
        have h₁ : HasFDerivAt ((c₀.symm.trans cy) ∘ (cy.symm.trans c₀))
            ((fderiv ℝ (c₀.symm.trans cy) (c₀ y)).comp (fderiv ℝ (cy.symm.trans c₀) (cy y)))
            (cy y) := d₂'.comp (cy y) d₁
        have h₂ : HasFDerivAt ((c₀.symm.trans cy) ∘ (cy.symm.trans c₀))
            (ContinuousLinearMap.id ℝ (Fin N → ℝ)) (cy y) :=
          (hasFDerivAt_id (cy y)).congr_of_eventuallyEq inv
        exact h₁.unique h₂
      have prod : B'.det * A.det = 1 := by
        rw [eA, eB]
        refine (LinearMap.det_comp _ _).symm.trans ?_
        change ((fderiv ℝ (c₀.symm.trans cy) (c₀ y)).comp
          (fderiv ℝ (cy.symm.trans c₀) (cy y))).det = 1
        rw [comp]
        exact LinearMap.det_id
      have hB0 : B'.det ≠ 0 := left_ne_zero_of_mul_eq_one prod
      have hA0 : A.det ≠ 0 := right_ne_zero_of_mul_eq_one prod
      have hco := chartCoordinate_transition N (M := B) e cy y hye hycy hB0
        ((relativeEquivChains (TopCat.of B) ({y}ᶜ : Set B) N).symm (pointClass N u hu y))
      rw [hk y hxV hye] at hco
      have hm : (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
          mfderiv (closedModel N) (closedModel N) c₀ y) =
            fderiv ℝ (cy.symm.trans c₀) (cy y) := by
        have md : MDifferentiableAt (closedModel N) (closedModel N) c₀ y :=
          mdifferentiableAt_atlas (chart_mem_atlas _ q₀) hyc₀
        have h := md.mfderiv
        refine h.trans ?_
        change fderivWithin ℝ (writtenInExtChartAt (closedModel N) (closedModel N) y c₀)
          (range (closedModel N)) (extChartAt (closedModel N) y y) =
            fderiv ℝ (cy.symm.trans c₀) (cy y)
        rw [show range (closedModel N) = univ from (closedModel N).range_eq_univ, fderivWithin_univ]
        rfl
      have hcomp' : (o.sign x' : ℤ) = o.sign x * ((SignType.sign A.det : SignType) : ℤ) := by
        rw [eA, ← hm]
        exact hcomp
      have sig : ((SignType.sign B'.det : SignType) : ℤ) * (SignType.sign A.det : SignType) = 1 := by
        rw [← signType_coe_mul, prod, sign_one]
        rfl
      change (o.sign x' : ℤ) * chartCoordinate N (M := B) cy y hycy
        ((relativeEquivChains (TopCat.of B) ({y}ᶜ : Set B) N).symm (pointClass N u hu y)) = _
      rw [hco, hcomp']
      linear_combination ((o.sign x : ℤ) * k) * sig
    filter_upwards [near] with y hy
    rw [hy, near.self_of_nhds]
  have hm : m (g • x₀) = (w g : ℤ) * m x₀ := by
    have e := o.equivariant g x₀
    change (o.sign (g • x₀) : ℤ) * _ = (w g : ℤ) * ((o.sign x₀ : ℤ) * _)
    rw [e, Units.val_mul, mul_assoc]
    rfl
  have same : m (g • x₀) = m x₀ := by
    obtain ⟨p⟩ := hp
    have h := lc.apply_eq_of_isPreconnected (isPreconnected_range p.continuous)
      (mem_range_self (1 : unitInterval)) (mem_range_self (0 : unitInterval))
    rwa [p.target, p.source] at h
  have ne : m x₀ ≠ 0 := by
    refine mul_ne_zero (Units.ne_zero _) fun h => h0 ?_
    have h' := (LinearEquiv.map_eq_zero_iff _).1 h
    exact (LinearEquiv.map_eq_zero_iff _).1 h'
  rw [same] at hm
  refine Units.ext ?_
  exact mul_right_cancel₀ ne (hm.symm.trans (one_mul _).symm)

end Character

end Novikov.WallSurgery.Tori
