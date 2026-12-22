module

public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Odd.Defs
public import Novikov.WallSurgery.Odd.DegreeSurjective
public import Novikov.WallSurgery.Even.AugmentedCocycle
public import Novikov.CollaredLocalBoundary

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation IsNormalFrame BundleOrientation
  framingAt IsFramingOrientation IsOrientationChain twistRelations IsPoincarePair simplexCoord
  simplexCoord_ne_zero_of_mem_boundary)
open Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism
  SurgeryTube Surgery HandleSphere)

universe u v

theorem exists_bundleOrientation_ratio {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y]
    {ξ : ProjectionBundle Y} {U : UniversalCover π Y} (ε ε' : BundleOrientation 1 U ξ) :
    ∃ η : ℤˣ, ∀ e β, IsNormalFrame ξ (U.proj e) β → ε'.sign e β = η * ε.sign e β := by
  set d : U.space → ℤˣ := fun u =>
    ε.sign u (frameAt (ξ := ξ) (U.proj u)) * ε'.sign u (frameAt (ξ := ξ) (U.proj u)) with hd
  have hind : ∀ u β, IsNormalFrame ξ (U.proj u) β → d u = ε.sign u β * ε'.sign u β := by
    intro u β hβ
    have h₀ := isNormalFrame_frameAt (ξ := ξ) (U.proj u)
    obtain ⟨g, hg⟩ := exists_frame_change h₀ hβ
    have hg0 : LinearMap.det g.toContinuousLinearMap.toLinearMap ≠ 0 :=
      (LinearEquiv.isUnit_det' g.toLinearEquiv).ne_zero
    refine Units.ext ?_
    rw [hd, Units.val_mul, Units.val_mul, hg, ε.frame_change _ _ g h₀, ε'.frame_change _ _ g h₀]
    have h := signType_coe_mul_self hg0
    linear_combination (-(((ε.sign u (frameAt (ξ := ξ) (U.proj u))) : ℤ) *
      (ε'.sign u (frameAt (ξ := ξ) (U.proj u)) : ℤ))) * h
  have hloc : IsLocallyConstant d := by
    refine (IsLocallyConstant.iff_eventually_eq d).2 fun u₀ => ?_
    set β₀ := frameAt (ξ := ξ) (U.proj u₀) with hβ₀
    have h₀ : IsNormalFrame ξ (U.proj u₀) β₀ := isNormalFrame_frameAt _
    let β : U.space → (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) :=
      fun u => (ξ.proj (U.proj u)).comp β₀
    have hβc : Continuous β :=
      (ξ.proj.continuous.comp U.proj.continuous).clm_comp continuous_const
    have hβ₀' : β u₀ = β₀ := ContinuousLinearMap.ext fun v => h₀.2 v
    have hframe : ∀ᶠ u in 𝓝 u₀, IsNormalFrame ξ (U.proj u) (β u) := by
      have h : {f : (Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ) | Injective f} ∈ 𝓝 (β u₀) := by
        rw [hβ₀']
        exact ContinuousLinearMap.isOpen_injective.mem_nhds h₀.1
      filter_upwards [hβc.continuousAt h] with u hu
      exact ⟨hu, fun v => DFunLike.congr_fun (ξ.idem (U.proj u)) (β₀ v)⟩
    have hsign : ∀ η : BundleOrientation 1 U ξ, ∀ᶠ u in 𝓝 u₀, η.sign u (β u) = η.sign u₀ β₀ := by
      intro η
      let S := {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
        IsNormalFrame ξ (U.proj p.1) p.2}
      have h := η.isLocallyConstant.eventually_eq (⟨(u₀, β₀), h₀⟩ : S)
      rw [nhds_subtype_eq_comap, eventually_comap] at h
      have ht : Tendsto (fun u => (u, β u)) (𝓝 u₀) (𝓝 (u₀, β₀)) := by
        have h₂ := (continuous_id.prodMk hβc).continuousAt (x := u₀)
        rwa [ContinuousAt, id_eq, hβ₀'] at h₂
      filter_upwards [ht.eventually h, hframe] with u hu hu'
      exact hu ⟨(u, β u), hu'⟩ rfl
    filter_upwards [hframe, hsign ε, hsign ε'] with u hu h₁ h₂
    rw [hind u (β u) hu, h₁, h₂]
  obtain ⟨u₀⟩ : Nonempty U.space := PathConnectedSpace.nonempty
  refine ⟨d u₀, fun e β hβ => ?_⟩
  rw [hloc.apply_eq_of_preconnectedSpace u₀ e, hind e β hβ, mul_comm (ε.sign e β), mul_assoc,
    Int.units_mul_self, mul_one]

section Local

variable {Y : Type v} [TopologicalSpace Y] {π : Type} [Group π] {U : UniversalCover π Y} {n : ℕ}
  {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ManifoldHalfSpace (n + 1)) M] [IsManifold (manifoldModel (n + 1)) ∞ M]
  {φ : C(M, Y)}

omit [IsManifold (manifoldModel (n + 1)) ∞ M] in
theorem push_base_sub_germ_mem (o : Orientation (manifoldModel (n + 1)) 1 U φ)
    (lift : Chains ℤ (Cover U φ) (n + 1))
    (hl : IsOrientationChain (manifoldModel (n + 1)) o (ContinuousLinearEquiv.refl ℝ _) lift)
    (hbd : boundary ℤ n (push ℤ (Even.Cover.base U φ) (n + 1) lift) ∈
      supportedIn ℤ ((manifoldModel (n + 1)).boundary M) n)
    (m : M) (hm : (manifoldModel (n + 1)).IsInteriorPoint m)
    (h : C(Fin (n + 1) → ℝ, M)) {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ u, h u ∈ (chartAt (ManifoldHalfSpace (n + 1)) m).source ∧
      extChartAt (manifoldModel (n + 1)) m (h u) = extChartAt (manifoldModel (n + 1)) m m +
        δ • (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) (squashChart (n + 1) u)) :
    push ℤ (Even.Cover.base U φ) (n + 1) lift -
      ((o.sign (liftPoint U φ m) : ℤ) * simplexSign n) • germChain h ∈ pointBoundaries m n := by
  set cM : Chains ℤ M (n + 1) := push ℤ (Even.Cover.base U φ) (n + 1) lift with hcM
  set κ := simplexSign n with hκ
  have hbP := Even.Cover.isQuotientCoveringMap_base U φ
  have hmb : m ∉ (manifoldModel (n + 1)).boundary M :=
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hm
  set xh := liftPoint U φ m with hxh
  obtain ⟨s, ⟨r, hr, hs⟩, hcen, hsum⟩ := hl xh hm
  have hfib : ∀ a, Even.Cover.base U φ (s a) = Even.Cover.base U φ xh → s a = xh := by
    intro a ha
    refine hcen a ?_
    have h := (hs a).2
    rw [show (s a).1.1 = xh.1.1 from ha, left_eq_add, smul_eq_zero] at h
    exact (ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h.resolve_left hr.ne')
  have hz : (supportedComplex ℤ ({Even.Cover.base U φ xh}ᶜ : Set M)).projection.f
      (n + 1) cM ∈ (Relative.complex ℤ
        ({Even.Cover.base U φ xh}ᶜ : Set M)).cycles (n + 1) :=
    (supportedComplex ℤ _).projection_mem_cycles.2
      (supportedComplex_mono (subset_compl_singleton_iff.2 hmb) _ hbd)
  have hμ : (supportedComplex ℤ ({Even.Cover.base U φ xh}ᶜ : Set M)).projection.f
      (n + 1) (generator ((Even.Cover.base U φ).comp s)) ∈ (Relative.complex ℤ
        ({Even.Cover.base U φ xh}ᶜ : Set M)).cycles (n + 1) := by
    refine (supportedComplex ℤ _).projection_mem_cycles.2 ?_
    change boundary ℤ n (generator ((Even.Cover.base U φ).comp s)) ∈
      supportedIn ℤ ({Even.Cover.base U φ xh}ᶜ : Set M) n
    rw [boundary_generator]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (generator_mem_supported fun q h => ?_)
    have h1 := hfib _ h
    have h2 := (hs (facet i q)).2
    rw [h1, left_eq_add, smul_eq_zero] at h2
    exact simplexCoord_ne_zero_of_mem_boundary (SimplexBoundary.facet_mem_boundary i q)
      ((ContinuousLinearEquiv.refl ℝ _).map_eq_zero_iff.1 (h2.resolve_left hr.ne'))
  have h1 := Even.push_sub_mem_of_sum hbP lift s xh (o.sign xh) hz hfib hμ (by
    filter_upwards [hsum] with S hS
    simpa only [MonoidHom.one_apply, Units.val_one, one_smul] using hS)
  have h2 := simplex_sub_germ_mem (manifoldModel (n + 1)) m
    (ContinuousLinearEquiv.refl ℝ (Fin (n + 1) → ℝ)) ((Even.Cover.base U φ).comp s) hr
    hs h hδ hh
  have e : cM - ((o.sign xh : ℤ) * κ) • germChain h =
      (cM - (o.sign xh : ℤ) • generator ((Even.Cover.base U φ).comp s)) +
        (o.sign xh : ℤ) •
          (generator ((Even.Cover.base U φ).comp s) - (κ : ℤ) • germChain h) := by
    rw [smul_sub, smul_smul]
    abel
  rw [e]
  exact add_mem h1 (Submodule.smul_mem _ _ h2)

theorem mem_boundary_sup_of_forall_local_compact [CompactSpace M] [SecondCountableTopology M] {k : ℕ}
    {A : Set M} (hA : IsCollaredManifold k A) (c : Chains ℤ M (k + 1))
    (hc : boundary ℤ k c ∈ supportedIn ℤ A k)
    (h : ∀ x ∉ A, c ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔
      supportedIn ℤ ({x}ᶜ : Set M) (k + 1)) :
    c ∈ LinearMap.range (boundary ℤ (k + 1)) ⊔ supportedIn ℤ A (k + 1) := by
  have := Novikov.HomotopySphere.small_of_secondCountable M
  let W := Shrink.{0} M
  let : TopologicalSpace W := TopologicalSpace.induced (equivShrink M).symm inferInstance
  let e : W ≃ₜ M := (equivShrink M).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  have : T2Space W := e.symm.t2Space
  have : CompactSpace W := e.symm.compactSpace
  let A' : Set W := e ⁻¹' A
  let f : C(M, W) := ⟨e.symm, e.symm.continuous⟩
  let g : C(W, M) := ⟨e, e.continuous⟩
  have gf : g.comp f = ContinuousMap.id M := ContinuousMap.ext e.apply_symm_apply
  have hW : IsCollaredManifold k A' := by
    obtain ⟨col, hcol, h0, ho⟩ := hA.collar
    obtain ⟨_⟩ := hA.interiorCharts
    obtain ⟨_⟩ := hA.boundaryCharts
    let eA : A' ≃ₜ A := e.sets rfl
    let eC : (A'ᶜ : Set W) ≃ₜ (Aᶜ : Set M) := e.sets rfl
    refine ⟨⟨fun p => e.symm (col (eA p.1, p.2)), ?_, fun a => ?_, ?_⟩, ?_, ?_⟩
    · exact e.symm.isClosedEmbedding.comp (hcol.comp
        (eA.prodCongr (Homeomorph.refl unitInterval)).isClosedEmbedding)
    · change e.symm (col (eA a, 0)) = a.1
      rw [h0]
      exact e.symm_apply_apply _
    · have : (fun p : A' × unitInterval => e.symm (col (eA p.1, p.2))) '' {p | (p.2 : ℝ) < 1} =
          e.symm '' (col '' {p | (p.2 : ℝ) < 1}) := by
        ext w
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact ⟨_, ⟨(eA p.1, p.2), hp, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
          refine ⟨(eA.symm p.1, p.2), hp, ?_⟩
          change e.symm (col (eA (eA.symm p.1), p.2)) = _
          rw [eA.apply_symm_apply]
      rw [this]
      exact e.symm.isOpenMap _ ho
    · let : ChartedSpace (Aᶜ : Set M) (A'ᶜ : Set W) :=
        eC.toOpenPartialHomeomorph.singletonChartedSpace rfl
      exact ⟨ChartedSpace.comp (Fin (k + 1) → ℝ) (Aᶜ : Set M) (A'ᶜ : Set W)⟩
    · let : ChartedSpace A A' := eA.toOpenPartialHomeomorph.singletonChartedSpace rfl
      exact ⟨ChartedSpace.comp (Fin k → ℝ) A A'⟩
  have fA : MapsTo f A A' := fun x hx => by
    change e (e.symm x) ∈ A
    rwa [e.apply_symm_apply]
  have h₀ := Novikov.WallSurgery.Tori.mem_boundary_sup_of_forall_local hW (push ℤ f (k + 1) c)
    (by
      rw [← push_boundary]
      exact push_supportedIn ℤ f fA _ hc)
    (fun x hx => by
      obtain ⟨_, ⟨b, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.1 (h (e x) hx)
      rw [← he, map_add, push_boundary]
      refine Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
        (push_supportedIn ℤ f (A := {e x}ᶜ) (U := {x}ᶜ) (fun y hy hy' => hy ?_) _ hs)
      change e.symm y = x at hy'
      exact hy'.symm ▸ (e.apply_symm_apply y).symm)
  obtain ⟨_, ⟨b, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.1 h₀
  have back : push ℤ g (k + 1) (push ℤ f (k + 1) c) = c := by
    rw [push_comp, gf, push_id]
  rw [← back, ← he, map_add, push_boundary]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (push_supportedIn ℤ g (fun _ hx => hx) _ hs)

end Local

section Degree

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem orientation_ratio_eq_one (hk : 1 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (o' : Orientation (manifoldModel (2 * k + 1)) w U Q.map)
    (c' : Chains ℤ (Cover U Q.map) (2 * k + 1))
    (hc' : IsOrientationChain (manifoldModel (2 * k + 1)) o' (ContinuousLinearEquiv.refl ℝ _) c')
    (hbd' : boundary ℤ (2 * k) (push ℤ (Even.Cover.base U Q.map) (2 * k + 1) c') ∈
      supportedIn ℤ ((manifoldModel (2 * k + 1)).boundary Q.manifold) (2 * k))
    (hpush' : push ℤ (Cover.map U Q.map) (2 * k + 1) c' - z ∈
      LinearMap.range (boundary ℤ (2 * k + 1)) ⊔ supportedIn ℤ (U.proj ⁻¹' (A : Set Y)) (2 * k + 1)
        ⊔ twistRelations w (2 * k + 1))
    (η : ℤˣ) (hη : ∀ x, Q.degreeOne.orientation.sign x = η * o'.sign x) : η = 1 := by
  rcases Int.units_eq_one_or η with h | h
  · exact h
  exfalso
  set cQ := push ℤ (Even.Cover.base U Q.map) (2 * k + 1) Q.degreeOne.chain with hcQ
  set c₁ := push ℤ (Even.Cover.base U Q.map) (2 * k + 1) c' with hc₁
  have hfQ := isFundamentalChain_push_chain_odd hk Q
  have hbdQ : boundary ℤ (2 * k) cQ ∈
      supportedIn ℤ ((manifoldModel (2 * k + 1)).boundary Q.manifold) (2 * k) := hfQ.boundary_mem
  obtain ⟨B₀, ⟨β⟩⟩ := Normal.exists_boundaryManifold Q.manifold
  have hcol : IsCollaredManifold (2 * k)
      ((manifoldModel (2 * k + 1)).boundary Q.manifold) := by
    rw [← β.range_eq]
    exact isCollaredManifold_range_boundaryParametrization β
  have hmem : cQ + c₁ ∈ LinearMap.range (boundary ℤ (2 * k + 1)) ⊔
      supportedIn ℤ ((manifoldModel (2 * k + 1)).boundary Q.manifold) (2 * k + 1) := by
    refine mem_boundary_sup_of_forall_local_compact hcol (cQ + c₁)
      (by rw [map_add]; exact add_mem hbdQ hbd') fun x hx => ?_
    have hxi : (manifoldModel (2 * k + 1)).IsInteriorPoint x :=
      ((manifoldModel (2 * k + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right hx
    obtain ⟨δ, hδ, g, -, hg⟩ := exists_germ (manifoldModel (2 * k + 1)) hxi
      (ContinuousLinearEquiv.refl ℝ (Fin (2 * k + 1) → ℝ))
    have h₁ := push_base_sub_germ_mem Q.degreeOne.orientation Q.degreeOne.chain
      Q.degreeOne.isOrientationChain hbdQ x hxi g hδ fun u => ⟨(hg u).1, (hg u).2.2⟩
    have h₂ := push_base_sub_germ_mem o' c' hc' hbd' x hxi g hδ fun u => ⟨(hg u).1, (hg u).2.2⟩
    have e : ((Q.degreeOne.orientation.sign (liftPoint U Q.map x) : ℤ) * simplexSign (2 * k)) =
        -((o'.sign (liftPoint U Q.map x) : ℤ) * simplexSign (2 * k)) := by
      rw [hη, h, Units.val_mul, Units.val_neg, Units.val_one]
      ring
    rw [e, neg_smul, sub_neg_eq_add] at h₁
    have s := add_mem h₁ h₂
    have e' : cQ + ((o'.sign (liftPoint U Q.map x) : ℤ) * simplexSign (2 * k)) • germChain g +
        (c₁ - ((o'.sign (liftPoint U Q.map x) : ℤ) * simplexSign (2 * k)) • germChain g) =
        cQ + c₁ := by abel
    rwa [e'] at s
  obtain ⟨ψ, hψA, hψb, hψz⟩ := Novikov.WallSurgery.Tori.exists_augmented_cocycle hX
  have htw : ∀ r ∈ twistRelations (E := U.space) w (2 * k + 1),
      ψ (push ℤ U.proj (2 * k + 1) r) = 0 := by
    intro r hr
    refine Submodule.span_induction (p := fun y _ => ψ (push ℤ U.proj (2 * k + 1) y) = 0) ?_
      (by rw [map_zero, map_zero]) (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy, add_zero])
      (fun a x _ hx => by rw [map_smul, map_smul, hx, smul_zero]) hr
    rintro _ ⟨⟨g, c₀⟩, rfl⟩
    have e : U.proj.comp (translate (Multiplicative (Fin d → ℤ)) g) = U.proj :=
      ContinuousMap.ext fun x => U.proj_smul g x
    rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul, sub_self,
      map_zero]
  have value : ∀ l : Chains ℤ (Cover U Q.map) (2 * k + 1),
      push ℤ (Cover.map U Q.map) (2 * k + 1) l - z ∈
        LinearMap.range (boundary ℤ (2 * k + 1)) ⊔
          supportedIn ℤ (U.proj ⁻¹' (A : Set Y)) (2 * k + 1) ⊔ twistRelations w (2 * k + 1) →
      ψ (push ℤ Q.map (2 * k + 1) (push ℤ (Even.Cover.base U Q.map) (2 * k + 1) l)) = 1 := by
    intro l hl
    have e : push ℤ Q.map (2 * k + 1) (push ℤ (Even.Cover.base U Q.map) (2 * k + 1) l) =
        push ℤ U.proj (2 * k + 1) (push ℤ (Cover.map U Q.map) (2 * k + 1) l) := by
      have c : Q.map.comp (Even.Cover.base U Q.map) = U.proj.comp (Cover.map U Q.map) :=
        ContinuousMap.ext fun x => x.2
      rw [push_comp, push_comp, c]
    obtain ⟨y, hy, t, ht, hsum⟩ := Submodule.mem_sup.1 hl
    obtain ⟨_, ⟨b, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
    have e' : push ℤ (Cover.map U Q.map) (2 * k + 1) l =
        z + (boundary ℤ (2 * k + 1) b + s + t) := by
      rw [hsum, add_sub_cancel]
    have hsA : ψ (push ℤ U.proj (2 * k + 1) s) = 0 :=
      hψA _ (push_supportedIn ℤ U.proj (mapsTo_preimage _ _) _ hs)
    have hbb : ψ (push ℤ U.proj (2 * k + 1) (boundary ℤ (2 * k + 1) b)) = 0 := by
      rw [push_boundary]
      exact hψb _
    rw [e, e', map_add, map_add, map_add, map_add, map_add, map_add, hψz, hbb, hsA, htw t ht]
    rfl
  have v₁ := value Q.degreeOne.chain Q.degreeOne.push_chain
  have v₂ := value c' hpush'
  have zero : ψ (push ℤ Q.map (2 * k + 1) (cQ + c₁)) = 0 := by
    obtain ⟨_, ⟨b, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.1 hmem
    have hsA : ψ (push ℤ Q.map (2 * k + 1) s) = 0 :=
      hψA _ (push_supportedIn ℤ Q.map Q.degreeOne.maps_boundary _ hs)
    rw [← he, map_add, map_add, push_boundary, hψb, hsA, add_zero]
  rw [map_add, map_add, v₁, v₂] at zero
  exact absurd zero (by norm_num)

end Degree

end Novikov.WallSurgery.Odd
