module

public import Novikov.WallSurgery.Tori.TargetDegree
public import Novikov.WallSurgery.Tori.BoundaryOrientation
public import Novikov.WallSurgery.Tori.PoincarePair
public import Novikov.WallSurgery.Even.SimplexGenerator

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open _root_.Novikov.WallSurgery.Even (UniversalCover Cover Orientation BundleOrientation
  IsNormalFrame DegreeOneData IsFramingOrientation IsOrientationChain IsPoincarePair twistRelations
  simplexCoord exists_chain_of_charts simplexCoord_injective continuous_simplexCoord)
open _root_.Novikov.WallSurgery.Odd (framingOrientation framingSign framingSign_eq baseSign
  eventually_baseSign framingSign_eq_baseSign exists_liftChains eventually_sum_push_mem)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming)
open _root_.Novikov.SmoothCobordism (CompactManifold BoundaryParametrization closedModel)
open scoped Manifold ContDiff

instance locPathConnectedSpace_disc (j : ℕ) : LocallyPathConnectedSpace (Disc j) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin j)) 1).locallyPathConnectedSpace

theorem exists_deck_path {k n : ℕ} {B : Type} [TopologicalSpace B]
    (h : ContinuousMap.HomotopyEquiv B (targetBoundary (k + 1) n : Set (Target (k + 1) n)))
    (ψ : C(B, Target (k + 1) n)) (hψ : ∀ q, ψ q = (h.toFun q).1) (g : FreeAbelian n)
    (x₀ : Cover (targetCover (k + 1) n) ψ) : Joined x₀ (g • x₀) := by
  let U := targetCover (k + 1) n
  have hb : IsQuotientCoveringMap (Even.Cover.base U ψ) (FreeAbelian n) :=
    Even.Cover.isQuotientCoveringMap_base U ψ
  set q₀ := x₀.1.1 with hq₀
  set a₀ := h.toFun q₀ with ha₀
  set q₁ := h.invFun a₀ with hq₁
  set m : Fin n → ℤ := Multiplicative.toAdd g with hm
  let δt : unitInterval → Torus n := fun t => a₀.1.2 + torusMk fun i => (t : ℝ) * m i
  have δtc : Continuous δt := continuous_const.add ((continuous_torusMk n).comp
    (continuous_pi fun i => continuous_subtype_val.mul continuous_const))
  let δ : C(unitInterval, (targetBoundary (k + 1) n : Set (Target (k + 1) n))) :=
    ⟨fun t => ⟨(a₀.1.1, δt t), a₀.2⟩, (continuous_const.prodMk δtc).subtype_mk _⟩
  have δ0 : δ 0 = a₀ := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change a₀.1.2 + torusMk (fun i => ((0 : unitInterval) : ℝ) * m i) = a₀.1.2
    have e : (fun i => ((0 : unitInterval) : ℝ) * m i) = 0 :=
      funext fun i => by rw [Set.Icc.coe_zero, zero_mul, Pi.zero_apply]
    rw [e, show torusMk (0 : Fin n → ℝ) = 0 from funext fun _ => AddCircle.coe_zero _, add_zero]
  have δ1 : δ 1 = a₀ := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change a₀.1.2 + torusMk (fun i => ((1 : unitInterval) : ℝ) * m i) = a₀.1.2
    have e : (fun i => ((1 : unitInterval) : ℝ) * m i) = 0 + fun i => (m i : ℝ) :=
      funext fun i => by rw [Set.Icc.coe_one, one_mul, zero_add]
    rw [e, torusMk_add_intCast,
      show torusMk (0 : Fin n → ℝ) = 0 from funext fun _ => AddCircle.coe_zero _, add_zero]
  obtain ⟨L⟩ := h.left_inv
  let σ : Path q₀ q₁ :=
    { toFun := fun t => L (unitInterval.symm t, q₀)
      continuous_toFun := by fun_prop
      source' := by
        rw [unitInterval.symm_zero, L.apply_one]
        rfl
      target' := by
        rw [unitInterval.symm_one, L.apply_zero]
        rfl }
  let γ : Path q₁ q₁ :=
    { toFun := fun t => h.invFun (δ t)
      continuous_toFun := h.invFun.continuous.comp δ.continuous
      source' := by rw [δ0]
      target' := by rw [δ1] }
  have σ0 : σ.toContinuousMap 0 = Even.Cover.base U ψ x₀ := σ.source
  set σ' := hb.isCoveringMap.liftPath σ.toContinuousMap x₀ σ0 with hσ'
  set x₁ := σ' 1 with hx₁
  have σl : ∀ t, (σ' t).1.1 = σ t := fun t =>
    congrFun (hb.isCoveringMap.liftPath_lifts σ.toContinuousMap x₀ σ0) t
  have σ'0 : σ' 0 = x₀ := hb.isCoveringMap.liftPath_zero σ.toContinuousMap x₀ σ0
  have hx₁q : x₁.1.1 = q₁ := (σl 1).trans σ.target
  have γ0 : γ.toContinuousMap 0 = Even.Cover.base U ψ x₁ := γ.source.trans hx₁q.symm
  set γ' := hb.isCoveringMap.liftPath γ.toContinuousMap x₁ γ0 with hγ'
  set x₂ := γ' 1 with hx₂
  have γl : ∀ t, (γ' t).1.1 = γ t := fun t =>
    congrFun (hb.isCoveringMap.liftPath_lifts γ.toContinuousMap x₁ γ0) t
  have γ'0 : γ' 0 = x₁ := hb.isCoveringMap.liftPath_zero γ.toContinuousMap x₁ γ0
  have hx₂q : x₂.1.1 = q₁ := (γl 1).trans γ.target
  have key : x₂ = g • x₁ := by
    obtain ⟨g', hg'⟩ := hb.apply_eq_iff_mem_orbit.1
      (show Even.Cover.base U ψ x₂ = Even.Cover.base U ψ x₁ from hx₂q.trans hx₁q.symm)
    obtain ⟨K⟩ := h.right_inv
    have hc : IsCoveringMap (torusMk (n := n)) :=
      (torusCover n).isQuotientCoveringMap.isCoveringMap
    let H : C(unitInterval × unitInterval, Torus n) :=
      ⟨fun p => (K (p.1, δ p.2)).1.2, continuous_snd.comp (continuous_subtype_val.comp
        (K.continuous.comp (continuous_fst.prodMk (δ.continuous.comp continuous_snd))))⟩
    let f₀ : C(unitInterval, Fin n → ℝ) := ⟨fun t => ((γ' t).1.2 : Disc (k + 1) × (Fin n → ℝ)).2,
      continuous_snd.comp ((Even.Cover.map U ψ).continuous.comp γ'.continuous)⟩
    have H0 : ∀ t, H (0, t) = torusMk (f₀ t) := fun t => by
      change (K (0, δ t)).1.2 = torusMk (f₀ t)
      rw [K.apply_zero]
      have e₁ : ψ (γ' t).1.1 = U.proj (γ' t).1.2 := (γ' t).2
      rw [γl] at e₁
      have e₂ := congrArg Prod.snd ((hψ (γ t)).symm.trans e₁)
      exact e₂
    set T := hc.liftHomotopy H f₀ H0 with hT
    have Tl : ∀ p, torusMk (T p) = H p := fun p => congrFun (hc.liftHomotopy_lifts H f₀ H0) p
    have T0 : ∀ t, T (0, t) = f₀ t := fun t => hc.liftHomotopy_zero H f₀ H0 t
    have Tc : ∀ s, torusMk (T (s, 1)) = torusMk (T (s, 0)) := fun s => by
      rw [Tl, Tl]
      change (K (s, δ 1)).1.2 = (K (s, δ 0)).1.2
      rw [δ0, δ1]
    have const : ∀ i, T (1, 1) i - T (1, 0) i = T (0, 1) i - T (0, 0) i := by
      intro i
      let d : unitInterval → ℝ := fun s => T (s, 1) i - T (s, 0) i
      have dc : Continuous d := by
        refine ((continuous_apply i).comp (T.continuous.comp ?_)).sub
          ((continuous_apply i).comp (T.continuous.comp ?_))
        · exact continuous_id.prodMk continuous_const
        · exact continuous_id.prodMk continuous_const
      have di : ∀ s, ∃ z : ℤ, (z : ℝ) = d s := fun s => by
        obtain ⟨z, hz⟩ := (torusMk_eq_iff _ _).1 (Tc s) i
        exact ⟨z, by
          change (z : ℝ) = T (s, 1) i - T (s, 0) i
          rw [hz, add_sub_cancel_left]⟩
      choose z hz using di
      have zc : Continuous z := by
        refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
        rw [show ((↑) : ℤ → ℝ) ∘ z = d from funext hz]
        exact dc
      have e := (IsLocallyConstant.iff_continuous z).2 zc
      have h01 : z 1 = z 0 := e.apply_eq_of_preconnectedSpace 1 0
      change d 1 = d 0
      rw [← hz, ← hz, h01]
    have T1 : ∀ i, T (1, 1) i - T (1, 0) i = m i := by
      intro i
      let l₁ : unitInterval → Fin n → ℝ := fun t => T (1, t)
      let l₂ : unitInterval → Fin n → ℝ := fun t => T (1, 0) + fun i => (t : ℝ) * m i
      have l : l₁ = l₂ := by
        refine hc.eq_of_comp_eq (T.continuous.comp (continuous_const.prodMk continuous_id))
          (continuous_const.add (continuous_pi fun i =>
            continuous_subtype_val.mul continuous_const)) ?_ 0 ?_
        · funext t
          change torusMk (T (1, t)) = torusMk (T (1, 0) + fun i => (t : ℝ) * m i)
          have e₀ : torusMk (T (1, 0)) = a₀.1.2 := by
            rw [Tl]
            change (K (1, δ 0)).1.2 = a₀.1.2
            rw [K.apply_one, δ0]
            rfl
          have et : torusMk (T (1, t)) = δt t := by
            rw [Tl]
            change (K (1, δ t)).1.2 = δt t
            rw [K.apply_one]
            rfl
          have add : torusMk (T (1, 0) + fun i => (t : ℝ) * m i) =
              torusMk (T (1, 0)) + torusMk fun i => (t : ℝ) * m i :=
            funext fun i => AddCircle.coe_add _ _ _
          rw [et, add, e₀]
        · change T (1, 0) = T (1, 0) + fun i => ((0 : unitInterval) : ℝ) * m i
          refine funext fun i => ?_
          rw [Pi.add_apply, Set.Icc.coe_zero, zero_mul, add_zero]
      have e := congrFun (congrFun l 1) i
      change T (1, 1) i = T (1, 0) i + ((1 : unitInterval) : ℝ) * m i at e
      rw [e, Set.Icc.coe_one, one_mul, add_sub_cancel_left]
    have second : ((x₂.1.2 : Disc (k + 1) × (Fin n → ℝ))).2 =
        ((x₁.1.2 : Disc (k + 1) × (Fin n → ℝ))).2 + fun i => (m i : ℝ) := by
      have a : f₀ 1 = (x₂.1.2 : Disc (k + 1) × (Fin n → ℝ)).2 := rfl
      have b : f₀ 0 = (x₁.1.2 : Disc (k + 1) × (Fin n → ℝ)).2 := by
        change (γ' 0).1.2.2 = x₁.1.2.2
        rw [γ'0]
      refine funext fun i => ?_
      rw [Pi.add_apply, ← a, ← b, ← T0, ← T0, ← T1 i, const i]
      ring
    have act : ((x₂.1.2 : Disc (k + 1) × (Fin n → ℝ))).2 =
        ((x₁.1.2 : Disc (k + 1) × (Fin n → ℝ))).2 +
          fun i => (Multiplicative.toAdd g' i : ℝ) := by
      rw [← hg']
      rfl
    have gg : g' = g := by
      refine Multiplicative.toAdd.injective (funext fun i => ?_)
      have e := congrFun (act.symm.trans second) i
      rw [Pi.add_apply, Pi.add_apply] at e
      exact_mod_cast add_left_cancel e
    rw [← hg', gg]
  have p₁ : Joined x₀ x₁ := ⟨⟨σ', σ'0, rfl⟩⟩
  have p₂ : Joined x₁ (g • x₁) := ⟨⟨γ', γ'0, key⟩⟩
  have p₃ : Joined (g • x₁) (g • x₀) := by
    obtain ⟨p⟩ := p₁
    exact ⟨p.symm.map (continuous_const_smul g)⟩
  exact (p₁.trans p₂).trans p₃

theorem exists_orientation_character_eq_one {k n N : ℕ} (h : k + 1 + n = N + 1) (hN : 1 ≤ N)
    (M : CompactManifold.{0} (manifoldModel (N + 1))) (ξ : ProjectionBundle (Target (k + 1) n))
    (f : C(M, Target (k + 1) n)) (s : ℕ)
    (F : StableFraming (manifoldModel (N + 1)) (ξ.pullback f) s)
    (g : ContinuousMap.HomotopyEquiv ((manifoldModel (N + 1)).boundary M)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)))
    (hg : ∀ x, (g.toFun x).1 = f x.1) :
    Nonempty (BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ) := by
  let U := targetCover (k + 1) n
  have : LocallyPathConnectedSpace U.space :=
    inferInstanceAs (LocallyPathConnectedSpace (Disc (k + 1) × (Fin n → ℝ)))
  obtain ⟨w, ⟨ε⟩⟩ := exists_bundleOrientation U ξ
  suffices hw : w = 1 by
    subst hw
    exact ⟨ε⟩
  obtain ⟨B, ⟨β⟩⟩ := Normal.exists_boundaryManifold M
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let eB : B ≃ₜ (manifoldModel (N + 1)).boundary M :=
    β.isSmoothEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr β.range_eq)
  let h' : ContinuousMap.HomotopyEquiv B (targetBoundary (k + 1) n : Set (Target (k + 1) n)) :=
    eB.toHomotopyEquiv.trans g
  let ψ : C(B, Target (k + 1) n) := f.comp ⟨β.toFun, hβ⟩
  have hψ : ∀ q, ψ q = (h'.toFun q).1 := fun q => (hg (eB q)).symm
  obtain ⟨o⟩ := nonempty_boundaryOrientation F ε β ψ fun _ => rfl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let A : Set (Target (k + 1) n) := (targetBoundary (k + 1) n : Set (Target (k + 1) n))
  have hcol : IsCollaredManifold (m + 1) A := isCollaredManifold_targetBoundary h
  obtain ⟨z₀, hz₀⟩ := exists_isFundamentalChain_target h hN
  obtain ⟨bY, hbY, hgen⟩ := exists_boundary_fundamentalChain hcol hz₀
  have hbY0 : boundary ℤ m bY = 0 := by
    refine injective_push ℤ (Chains.inclusion A) Subtype.val_injective m ?_
    rw [push_boundary, ← hbY, map_zero]
    exact (singularComplex ℤ (Target (k + 1) n)).d_sq m z₀
  set u : Chains ℤ B (m + 1) := push ℤ h'.invFun (m + 1) bY with hu
  have hu0 : u ∈ (singularComplex ℤ B).cycles (m + 1) := by
    change boundary ℤ m u = 0
    rw [hu, ← push_boundary, hbY0, map_zero]
  have hne : ∃ q, pointClass (m + 1) u hu0 q ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (0 : Chains ℤ B (m + 1)) ∈ (singularComplex ℤ B).cycles (m + 1) :=
      Submodule.zero_mem _
    obtain ⟨e, he⟩ := exists_boundary_of_pointClass_eq (m + 1) u 0 hu0 h0 fun x => by
      rw [hall x]
      have z : (singularComplex ℤ B).cycleClass 0 h0 = 0 :=
        map_zero ((singularComplex ℤ B).quotientMap (m + 1))
      exact ((congrArg _ z).trans (map_zero _)).symm
    rw [zero_add] at he
    have hbc : bY ∈ (singularComplex ℤ A).cycles (m + 1) := hbY0
    have hbc' : push ℤ (h'.toFun.comp h'.invFun) (m + 1) bY ∈
        (singularComplex ℤ A).cycles (m + 1) := by
      change boundary ℤ m (push ℤ (h'.toFun.comp h'.invFun) (m + 1) bY) = 0
      rw [← push_boundary, hbY0, map_zero]
    have hid : (singularComplex ℤ A).cycleClass _ hbc' =
        (singularComplex ℤ A).cycleClass _ hbc := by
      have h1 := Homology.map_eq_of_homotopic ℤ (n := m + 1) h'.right_inv
      have h2 := DFunLike.congr_fun h1 ((singularComplex ℤ A).cycleClass _ hbc)
      rw [Homology.map_id] at h2
      refine Eq.trans ?_ h2
      exact congrArg ((singularComplex ℤ A).quotientMap (m + 1)) (Subtype.ext rfl)
    have hzero : (singularComplex ℤ A).cycleClass _ hbc' = 0 := by
      refine (Complex.cycleClass_eq_zero_iff _ _).2 ⟨push ℤ h'.toFun (m + 1 + 1) e, ?_⟩
      change boundary ℤ (m + 1) (push ℤ h'.toFun (m + 1 + 1) e) =
        push ℤ (h'.toFun.comp h'.invFun) (m + 1) bY
      rw [← push_boundary, ← he, hu, push_comp]
    obtain ⟨v₀⟩ : Nonempty A := by
      obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (k + 1))) zero_le_one
      exact ⟨⟨(⟨v, mem_closedBall_zero_iff.2 hv.le⟩, 0), hv⟩⟩
    obtain ⟨hc, el, hel⟩ := hgen v₀
    have hz : (supportedComplex ℤ ({v₀}ᶜ : Set A)).projection.homologyMap (m + 1)
        ((singularComplex ℤ A).cycleClass _ hbc) = 0 := by
      rw [← hid, hzero, map_zero]
    erw [ChainMap.homologyMap_cycleClass] at hz
    have hz' : (Relative.complex ℤ ({v₀}ᶜ : Set A)).cycleClass _ hc = 0 := hz
    rw [hz', map_zero] at hel
    exact zero_ne_one hel
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨u₀, hu₀⟩ := U.isQuotientCoveringMap.surjective (ψ q₀)
  let x₀ : Cover U ψ := ⟨(q₀, u₀), hu₀.symm⟩
  refine MonoidHom.ext fun a => ?_
  exact character_eq_one_of_orientation o u hu0 a x₀ (exists_deck_path h' ψ hψ a x₀) hq₀

theorem exists_degreeOneData_of_boundaryEquiv {k n N : ℕ} (h : k + 1 + n = N + 1) (hN : 1 ≤ N)
    (M : CompactManifold.{0} (manifoldModel (N + 1))) (ξ : ProjectionBundle (Target (k + 1) n))
    (f : C(M, Target (k + 1) n)) (s : ℕ)
    (F : StableFraming (manifoldModel (N + 1)) (ξ.pullback f) s)
    (g : ContinuousMap.HomotopyEquiv ((manifoldModel (N + 1)).boundary M)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)))
    (hg : ∀ x, (g.toFun x).1 = f x.1) :
    ∃ e : DegreeOneData (manifoldModel (N + 1)) (1 : FreeAbelian n →* ℤˣ)
        (targetCover (k + 1) n) (targetBoundary (k + 1) n : Set (Target (k + 1) n)) f N
        (ContinuousLinearEquiv.refl ℝ (Fin (N + 1) → ℝ)) (targetChain (k + 1) n N),
      IsFramingOrientation (targetCover (k + 1) n) F e.orientation := by
  let U := targetCover (k + 1) n
  let A : Set (Target (k + 1) n) := (targetBoundary (k + 1) n : Set (Target (k + 1) n))
  let J := manifoldModel (N + 1)
  let Ab := J.boundary M
  obtain ⟨ε⟩ := exists_orientation_character_eq_one h hN M ξ f s F g hg
  have hcol : IsCollaredManifold N Ab := isCollaredManifold_boundary rfl M
  have hAc : IsClosed Ab := hcol.exists_collar.2
  obtain ⟨K⟩ := nonempty_manifoldCollar hcol
  obtain ⟨cI⟩ := hcol.interiorCharts
  have : Nonempty Ab := by
    obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (k + 1))) zero_le_one
    exact ⟨g.invFun ⟨(⟨v, mem_closedBall_zero_iff.2 hv.le⟩, 0), hv⟩⟩
  have hint : ∀ x : M, x ∉ Ab → 0 < (chartAt (ManifoldHalfSpace (N + 1)) x x).1 0 := by
    intro x hx
    have h₁ : J.IsInteriorPoint x :=
      (J.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
    have h₂ : extChartAt J x x ∈ interior (range J) := h₁
    rw [Novikov.HomotopySphere.range_manifoldModel,
      Novikov.HomotopySphere.interior_closedHalfSpace] at h₂
    exact h₂
  have val_symm : ∀ v : Fin (N + 1) → ℝ, 0 < v 0 → (J.symm v).1 = v := fun v hv =>
    J.right_inv (by
      rw [Novikov.HomotopySphere.range_manifoldModel]
      exact le_of_lt hv)
  let half : OpenPartialHomeomorph (ManifoldHalfSpace (N + 1)) (Fin (N + 1) → ℝ) :=
    { toFun := Subtype.val
      invFun := J.symm
      source := {v | 0 < v.1 0}
      target := {w | 0 < w 0}
      map_source' := fun _ h => h
      map_target' := fun w (hw : 0 < w 0) => by
        change 0 < (J.symm w).1 0
        rw [val_symm w hw]
        exact hw
      left_inv' := fun v _ => J.left_inv v
      right_inv' := fun w (hw : 0 < w 0) => val_symm w hw
      open_source := isOpen_lt continuous_const
        ((continuous_apply 0).comp continuous_subtype_val)
      open_target := isOpen_lt continuous_const (continuous_apply 0)
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := J.continuous_symm.continuousOn }
  have hval : IsOpenEmbedding (Subtype.val : (Abᶜ : Set M) → M) :=
    hAc.isOpen_compl.isOpenEmbedding_subtypeVal
  let ch : (Abᶜ : Set M) → OpenPartialHomeomorph (Abᶜ : Set M) (Fin (N + 1) → ℝ) := fun x =>
    haveI : Nonempty (Abᶜ : Set M) := ⟨x⟩
    (hval.toOpenPartialHomeomorph Subtype.val).trans
      ((chartAt (ManifoldHalfSpace (N + 1)) x.1).trans half)
  have hsource : ∀ x y : (Abᶜ : Set M), y ∈ (ch x).source ↔
      y.1 ∈ (chartAt (ManifoldHalfSpace (N + 1)) x.1).source ∧
        0 < (chartAt (ManifoldHalfSpace (N + 1)) x.1 y.1).1 0 := fun x y => by
    change y ∈ univ ∧ (y.1 ∈ (chartAt (ManifoldHalfSpace (N + 1)) x.1).source ∧
      0 < (chartAt (ManifoldHalfSpace (N + 1)) x.1 y.1).1 0) ↔ _
    simp
  have hf : ∀ x, x ∈ (ch x).source := fun x =>
    (hsource x x).2 ⟨mem_chart_source _ x.1, hint x.1 x.2⟩
  set sM : (Abᶜ : Set M) → ℤˣ := fun x => baseSign F ε x.1 with hsM
  have hs : ∀ x, ∀ᶠ y in 𝓝 x, (fderiv ℝ ((ch y).symm.trans (ch x)) (ch y y)).det ≠ 0 ∧
      (sM y : ℤ) = sM x * SignType.sign (fderiv ℝ ((ch y).symm.trans (ch x)) (ch y y)).det := by
    intro x
    have h₁ := (continuous_subtype_val.continuousAt (x := x)).eventually
      (eventually_baseSign F ε x.1)
    filter_upwards [h₁, (ch x).open_source.mem_nhds (hf x)] with y h₁ h₂
    set cx := chartAt (ManifoldHalfSpace (N + 1)) x.1 with hcx
    set cy := chartAt (ManifoldHalfSpace (N + 1)) y.1 with hcy
    have hy := (hsource y y).1 (hf y)
    have hyx := (hsource x y).1 h₂
    have hw : (ch y y) = (cy y.1).1 := rfl
    have e : (ch y).symm.trans (ch x) =ᶠ[𝓝 (ch y y)]
        fun v => (cx (cy.symm (J.symm v))).1 := by
      have o₁ : ∀ᶠ v in 𝓝 (ch y y), v ∈ (ch y).target :=
        (ch y).open_target.mem_nhds ((ch y).map_source (hf y))
      filter_upwards [o₁] with v hv
      have : Nonempty (Abᶜ : Set M) := ⟨y⟩
      have hv' : (hval.toOpenPartialHomeomorph Subtype.val).symm
          (cy.symm (J.symm v)) = (ch y).symm v := rfl
      have mem : cy.symm (J.symm v) ∈
          (hval.toOpenPartialHomeomorph Subtype.val).target := hv.2
      have back : ((ch y).symm v).1 = cy.symm (J.symm v) :=
        (hval.toOpenPartialHomeomorph Subtype.val).right_inv mem
      change (cx ((ch y).symm v).1).1 = (cx (cy.symm (J.symm v))).1
      rw [back]
    have mf : (show (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) from mfderiv J J cx y.1) =
        fderiv ℝ (fun v => (cx (cy.symm (J.symm v))).1) (cy y.1).1 := by
      have md : MDifferentiableAt J J cx y.1 :=
        mdifferentiableAt_atlas (chart_mem_atlas _ x.1) hyx.1
      refine md.mfderiv.trans ?_
      have nb : range J ∈ 𝓝 (extChartAt J y.1 y.1) := by
        refine mem_interior_iff_mem_nhds.1 ?_
        exact (J.isInteriorPoint_or_isBoundaryPoint y.1).resolve_right y.2
      rw [fderivWithin_of_mem_nhds nb]
      rfl
    have rel : (sM y : ℤ) = sM x * SignType.sign (fderiv ℝ ((ch y).symm.trans (ch x))
        (ch y y)).det := by
      rw [e.fderiv_eq, hw, ← mf]
      exact h₁
    refine ⟨fun h0 => ?_, rel⟩
    rw [h0, sign_zero] at rel
    exact Units.ne_zero (sM y) (rel.trans (mul_zero _))
  obtain ⟨cM, hcM, hloc⟩ := exists_chain_of_charts K hAc hN ch hf sM hs
  obtain ⟨e, he1, he⟩ := exists_sign_sub_push_target h hN
    (isPoincarePair_targetChain (j := k + 1) (n := n) (N := N) (by omega) (by omega)) hcol hcM f g
    hg
  obtain ⟨eu, heu⟩ : ∃ eu : ℤˣ, (eu : ℤ) = e :=
    ⟨Units.mkOfMulEqOne e e he1, rfl⟩
  let ε' : BundleOrientation (1 : FreeAbelian n →* ℤˣ) U ξ :=
    { sign := fun x β => eu * ε.sign x β
      frame_change := fun x β a hβ => by
        rw [Units.val_mul, Units.val_mul, ε.frame_change x β a hβ, mul_assoc]
      isLocallyConstant := ε.isLocallyConstant.comp (eu * ·)
      equivariant := fun a x β hβ => by
        rw [ε.equivariant a x β hβ, MonoidHom.one_apply, one_mul, one_mul] }
  have hsign : ∀ x : Cover U f, framingSign F ε' x = eu * framingSign F ε x := fun x =>
    mul_assoc _ _ _
  have hbase : ∀ m : M, (baseSign F ε' m : ℤ) = e * baseSign F ε m := fun m => by
    change ((framingSign F ε' _ : ℤˣ) : ℤ) = e * ((framingSign F ε _ : ℤˣ) : ℤ)
    rw [hsign, Units.val_mul, heu]
  set cM' : Chains ℤ M (N + 1) := e • cM with hcM'
  have hbQ : IsQuotientCoveringMap (Even.Cover.base U f) (FreeAbelian n) :=
    Even.Cover.isQuotientCoveringMap_base U f
  obtain ⟨LQ, hLp, hLt, hLs⟩ := exists_liftChains hbQ (N + 1)
  obtain ⟨LQ₂, hLp₂, hLt₂, -⟩ := exists_liftChains hbQ (N + 2)
  have hLbd₂ : ∀ y : Chains ℤ M (N + 2), LQ (boundary ℤ (N + 1) y) -
      boundary ℤ (N + 1) (LQ₂ y) ∈
        twistRelations (E := Cover U f) (1 : FreeAbelian n →* ℤˣ) (N + 1) := by
    intro y
    have h := hLt (boundary ℤ (N + 1) (LQ₂ y))
    rw [push_boundary, hLp₂] at h
    rw [← neg_sub]
    exact neg_mem h
  refine ⟨{ orientation := framingOrientation F ε'
            chain := LQ cM'
            isOrientationChain := ?_
            boundary_chain := ?_
            push_chain := ?_
            maps_boundary := fun x hx => by
              have h' := (g.toFun ⟨x, hx⟩).2
              rwa [hg] at h'
            boundary_equiv := ⟨g, hg⟩ },
    ε', fun x β hβ => framingSign_eq F ε' x β hβ⟩
  · classical
    intro x hx
    set m := x.1.1 with hmx
    have hm : m ∉ Ab := fun h => J.disjoint_interior_boundary.le_bot ⟨hx, h⟩
    set cm := chartAt (ManifoldHalfSpace (N + 1)) m with hcm
    set w₀ : Fin (N + 1) → ℝ := (cm m).1 with hw₀
    have h0 : 0 < w₀ 0 := hint m hm
    set W : Set (Fin (N + 1) → ℝ) := {w | 0 < w 0} ∩ J.symm ⁻¹' cm.target with hW
    have Wo : IsOpen W := (isOpen_lt continuous_const (continuous_apply 0)).inter
      (cm.open_target.preimage J.continuous_symm)
    have w₀W : w₀ ∈ W := by
      refine ⟨h0, ?_⟩
      change J.symm (J (cm m)) ∈ cm.target
      rw [J.left_inv]
      exact cm.map_source (mem_chart_source _ m)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 Wo w₀ w₀W
    set r := ρ / 2 with hr
    have hr0 : 0 < r := by positivity
    have small : ∀ q : Simplex (N + 1), w₀ + r • simplexCoord (N + 1) q ∈ W := by
      intro q
      refine hball ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
      have le : ‖simplexCoord (N + 1) q‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
        have h0 : 0 ≤ q.1 i.succ := q.2.1 _
        have h1 : q.1 i.succ ≤ 1 :=
          (OAI.Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex q.2 _).2
        have h2 : (0 : ℝ) ≤ (((N + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
        have h3 : (((N + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
        change |q.1 i.succ - (((N + 1 : ℕ) : ℝ) + 1)⁻¹| ≤ 1
        rw [abs_le]
        constructor <;> linarith
      calc r * ‖simplexCoord (N + 1) q‖ ≤ r * 1 := mul_le_mul_of_nonneg_left le hr0.le
        _ < ρ := by
          rw [mul_one, hr]
          linarith
    let τ : C(Simplex (N + 1), M) :=
      ⟨fun q => cm.symm (J.symm (w₀ + r • simplexCoord (N + 1) q)),
        cm.continuousOn_symm.comp_continuous (J.continuous_symm.comp
          (continuous_const.add (continuous_simplexCoord.const_smul r)))
          fun q => (small q).2⟩
    have τs : ∀ q, τ q ∈ cm.source := fun q => cm.map_target (small q).2
    have τc : ∀ q, (cm (τ q)).1 = w₀ + r • simplexCoord (N + 1) q := fun q => by
      change (cm (cm.symm _)).1 = _
      rw [cm.right_inv (small q).2]
      exact val_symm _ (small q).1
    have τi : ∀ q, τ q ∈ Abᶜ := fun q hb => by
      have hb' := (Novikov.WallSurgery.Tori.mem_boundary_iff_atlas (M := N + 1) (V := M)
        (by omega) (e := cm) (chart_mem_atlas _ m) (τs q)).1 hb
      have p : 0 < (cm (τ q)).1 0 := by
        rw [τc]
        exact (small q).1
      exact p.ne' hb'
    have : ContractibleSpace (Simplex (N + 1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (N + 2))).contractibleSpace
        ⟨_, (vertex (0 : Fin (N + 2))).2⟩
    have : LocallyPathConnectedSpace (Simplex (N + 1)) :=
      (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (N + 2))).locallyPathConnectedSpace
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Simplex (N + 1), simplexCoord (N + 1) q₀ = 0 := by
      refine Even.exists_simplexCoord_eq fun k => ?_
      have h : Even.coordShift (0 : Fin (N + 1) → ℝ) k = 0 := by
        have h := Even.coordShift_smul 0 (0 : Fin (N + 1) → ℝ) k
        rwa [zero_smul, zero_mul] at h
      rw [h, add_zero]
      positivity
    have τ0 : τ q₀ = m := by
      change cm.symm (J.symm (w₀ + r • simplexCoord (N + 1) q₀)) = m
      rw [hq₀, smul_zero, add_zero, show J.symm w₀ = cm m from J.left_inv _]
      exact cm.left_inv (mem_chart_source _ m)
    obtain ⟨σ, ⟨σ0, σl'⟩, -⟩ := hbQ.isCoveringMap.existsUnique_continuousMap_lifts τ q₀ x
      (by rw [τ0]; rfl)
    have στ : ∀ q, (σ q).1.1 = τ q := fun q => congrFun σl' q
    refine ⟨σ, ⟨r, hr0, fun q => ?_⟩, fun q hq => ?_, ?_⟩
    · rw [στ]
      exact ⟨τs q, τc q⟩
    · rw [show q = q₀ from simplexCoord_injective (hq.trans hq₀.symm), σ0]
    have base := hloc ⟨m, hm⟩ r hr0 τ fun q => ⟨τi q, (hsource ⟨m, hm⟩ ⟨τ q, τi q⟩).2
      ⟨τs q, by
        change 0 < (cm (τ q)).1 0
        rw [τc]
        exact (small q).1⟩, τc q⟩
    set sQ : ℤ := (baseSign F ε' m : ℤ) with hsQ
    have hd0 : cM' - sQ • generator τ ∈ LinearMap.range (boundary ℤ (N + 1)) ⊔
        supportedIn ℤ ({m}ᶜ : Set M) (N + 1) := by
      have e' : cM' - sQ • generator τ = e • (cM - (sM ⟨m, hm⟩ : ℤ) • generator τ) := by
        rw [hcM', smul_sub, smul_smul, hsQ, hbase]
      rw [e']
      exact Submodule.smul_mem _ _ base
    obtain ⟨_, ⟨w, rfl⟩, s₀, hs₀, hdec⟩ := Submodule.mem_sup.1 hd0
    have hgs : generator σ - LQ (generator τ) ∈
        twistRelations (E := Cover U f) (1 : FreeAbelian n →* ℤˣ) (N + 1) := by
      have h := hLt (generator σ)
      rw [push_generator] at h
      have e : (Even.Cover.base U f).comp σ = τ := ContinuousMap.ext στ
      rwa [e] at h
    set tw := (LQ (boundary ℤ (N + 1) w) - boundary ℤ (N + 1) (LQ₂ w)) -
      sQ • (generator σ - LQ (generator τ)) with htw
    have htwm : tw ∈ twistRelations (E := Cover U f) (1 : FreeAbelian n →* ℤˣ) (N + 1) :=
      sub_mem (hLbd₂ w) (Submodule.smul_mem _ _ hgs)
    have hdecomp : LQ cM' - sQ • generator σ =
        boundary ℤ (N + 1) (LQ₂ w) + LQ s₀ + tw := by
      have h := congrArg LQ hdec
      simp only [map_add, map_sub, map_zsmul] at h
      rw [htw, smul_sub]
      linear_combination (norm := abel) -h
    filter_upwards [eventually_sum_push_mem hbQ x (N + 1) htwm,
      eventually_ge_atTop ({1} : Finset (FreeAbelian n))] with S hS h1S
    have hsg : (((framingOrientation F ε').sign x : ℤˣ) : ℤ) = sQ := by
      change (framingSign F ε' x : ℤ) = _
      rw [framingSign_eq_baseSign]
    simp only [MonoidHom.one_apply, Units.val_one, one_smul]
    rw [hsg]
    have h1 : (1 : FreeAbelian n) ∈ S := h1S (Finset.mem_singleton_self 1)
    have htr1 : push ℤ (translate (FreeAbelian n) (1 : FreeAbelian n)) (N + 1) (generator σ) =
        generator σ := by
      rw [push_generator]
      exact congrArg _ (ContinuousMap.ext fun q => one_smul (FreeAbelian n) (σ q))
    have htotal : ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) (LQ cM') -
          sQ • generator σ =
        boundary ℤ (N + 1) (∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 2) (LQ₂ w)) +
          (∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) (LQ s₀) +
            ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) tw +
            sQ • ∑ g ∈ S.erase 1,
              push ℤ (translate (FreeAbelian n) g) (N + 1) (generator σ)) := by
      have h2 : ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1)
            (LQ cM' - sQ • generator σ) =
          ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) (LQ cM') -
            sQ • ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) (generator σ) := by
        simp only [map_sub, map_zsmul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      have h3 : ∑ g ∈ S, push ℤ (translate (FreeAbelian n) g) (N + 1) (generator σ) =
          generator σ + ∑ g ∈ S.erase 1,
            push ℤ (translate (FreeAbelian n) g) (N + 1) (generator σ) := by
        rw [← Finset.add_sum_erase S _ h1, htr1]
      rw [hdecomp] at h2
      simp only [map_add, Finset.sum_add_distrib, push_boundary, ← map_sum] at h2
      rw [h3, smul_add] at h2
      simp only [map_sum] at h2 ⊢
      linear_combination (norm := abel) -h2
    rw [htotal]
    refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (add_mem (add_mem (Submodule.sum_mem _ fun g _ => ?_) hS)
        (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g hg => ?_)))
    · refine push_supportedIn ℤ (translate (FreeAbelian n) g)
        (A := Even.Cover.base U f ⁻¹' {m}ᶜ) (U := {x}ᶜ)
        (fun y hy (e : g • y = x) => hy ?_) _ (hLs _ _ hs₀)
      change y.1.1 = m
      rw [hmx, ← e]
      rfl
    · rw [push_generator]
      refine generator_mem_supported fun q e => (Finset.mem_erase.1 hg).1 ?_
      change g • σ q = x at e
      have h1 : τ q = m := by
        rw [← στ, hmx, ← e]
        rfl
      have h2 : simplexCoord (N + 1) q = 0 := by
        have h := τc q
        rw [h1, ← hw₀, left_eq_add, smul_eq_zero] at h
        exact h.resolve_left hr0.ne'
      have h3 : σ q = x := by
        rw [show q = q₀ from simplexCoord_injective (h2.trans hq₀.symm), σ0]
      rw [h3] at e
      obtain ⟨V, hV, hdis⟩ := hbQ.disjoint x
      exact hdis g ⟨x, ⟨x, mem_of_mem_nhds hV, e⟩, mem_of_mem_nhds hV⟩
  · refine Even.mem_supportedIn_sup_twistRelations hbQ ?_
    rw [push_boundary, hLp, hcM', map_zsmul]
    exact Submodule.smul_mem _ _ hcM.boundary_mem
  · refine Even.mem_range_sup_supportedIn_sup_twistRelations U.isQuotientCoveringMap ?_
    have e₁ : (U.proj).comp (Even.Cover.map U f) = f.comp (Even.Cover.base U f) :=
      ContinuousMap.ext fun y => y.2.symm
    rw [map_sub, push_comp, e₁, ← push_comp, hLp, hcM', map_zsmul]
    exact he

end Novikov.WallSurgery.Tori
