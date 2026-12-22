module

public import Novikov.WallSurgery.Tori.Signature.SurgeryAssemblyData
public import Novikov.WallSurgery.Tori.Signature.SurgeryOrientation
public import Novikov.HomotopySphere.Framed.Obstruction.Pontryagin

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts
attribute [local instance 2000] torusChartedSpace

open SmoothCobordism (CompactManifold closedModel)

theorem exists_number_of_box {k n m : ℕ} (h : 5 ≤ k + n) (he : Even (k + n))
    {y : StructureRep k n} (s : SignatureIndex k n) (hm : m + 1 = 4 * s.degree)
    (c₀ : Cobordism y y) (m₀ : c₀.Marking) (Cz : Cobordism.Closure m₀)
    (hz : ∀ (C₀ : Cobordism.Closure m₀) (s' : SignatureIndex k n), C₀.number s' = 0)
    (B : NormalBox (shrinkRep c₀.data.2) s.complement.length m)
    (outer : ∀ p : c₀.data.2.manifold,
      15 / 16 ≤ ‖((c₀.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ → p ∈ B.outside)
    (τ : C(Torus s.complement.length × EuclideanSpace ℝ (Fin (m + 1)), Torus n))
    (hτ : ∀ a w, (c₀.data.2.map (B.box (a, w))).2 = τ (torusMk a, w))
    (hτ0 : ∀ t, τ (t, 0) = subTorus s.complement t)
    (N : ClosedOrientedManifold.{0} (4 * s.degree)) (hN : PontryaginDef.IsSmoothAtlas N)
    [ConnectedSpace N.space] (hsig : ordinarySignature N ≠ 0)
    (e : B.manifold.carrier ≃ₘ⟮closedModel (m + 1), 𝓘(ℝ, Fin (4 * s.degree) → ℝ)⟯ N.space) :
    ∃ (c : Cobordism y y) (mc : c.Marking) (C : Cobordism.Closure mc) (κ : ℚ), κ ≠ 0 ∧
      ∀ s' : SignatureIndex k n, C.number s' = if s' = s then κ else 0 := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hm0 : 0 < m := by
    have h₁ := s.2
    have h₂ : 0 < s.degree := by
      unfold SignatureIndex.degree
      omega
    omega
  have hbnd : ∀ p ∈ (manifoldModel (k + 1 + n)).boundary c₀.data.2.manifold, p ∈ B.outside := by
    intro p hp
    refine outer p ?_
    rw [c₀.data.2.norm_map p hp]
    norm_num
  obtain ⟨c, mc, L, R, hs, ha, hr, hL, hR, hcov, hinj, hReq, hLR, hRint, hcol, hmapL, hmapR,
    hframe, hlow, hup, hlowU, hupU, hsign⟩ :=
    exists_surgeryCobordism_of_normalBox m₀ B fun p hp => outer p (by rw [hp]; norm_num)
  obtain ⟨C₁⟩ := Cobordism.nonempty_closure h he mc
  have hU : IsOpen B.outside :=
    ((exists_boxSurgery B.dimension c₀.data.2.manifold B.box B.isLocalDiffeomorph_box B.box_eq_iff
      B.manifold B.disc).1).isOpen_compl
  have hD : s.complement.length + (m + 1) = k + 1 + n := B.dimension
  have hrank : Module.finrank ℝ ((Fin s.complement.length → ℝ) ×
      EuclideanSpace ℝ (Fin (m + 1))) = k + n + 1 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
    omega
  have hint : ∀ a, (manifoldModel (k + 1 + n)).IsInteriorPoint (B.box a) := fun a =>
    ((B.isLocalDiffeomorph_box a).isInteriorPoint_iff h1).1
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Fin s.complement.length → ℝ).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))))
  have hcover : ∀ p, p ∈ B.outside ∨ p ∈ range B.box := fun p => by
    by_cases hp : p ∈ B.box '' (univ ×ˢ closedBall 0 1)
    · exact Or.inr (image_subset_range _ _ hp)
    · exact Or.inl hp
  have hcollar : ∀ a : collarDomain (k + 1) n (equatorBand k), (a.1.2.2 : ℝ) ≤ 1 / 8 →
      c₀.data.2.collar.toFun a ∈ B.outside ∧
        c.data.2.collar.toFun a = L (c₀.data.2.collar.toFun a) := by
    intro a ha'
    refine ⟨outer _ ?_, ?_⟩
    · rw [c₀.data.2.collar.map_toFun, norm_collarPoint]
      linarith
    · have e₁ : halveCollar a = a := by
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
        change (halfInterval a.1.2.2 : ℝ) = a.1.2.2
        rw [coe_halfInterval, squeeze_of_le ha']
      rw [hcol a, e₁]
  obtain ⟨C₀', eX₀, heX₀, hVo, hglue, hloc, hjd, htor⟩ :=
    exists_pulled_closure Cz C₁ L B.outside hU hL hinj
      (𝓘(ℝ, Fin s.complement.length → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) hrank B.box
      B.isLocalDiffeomorph_box hint hcover hlow hup hlowU hupU hcollar
  let X := C₀'.manifold
  let Y := C₁.manifold
  have : T2Space X.space := X.hausdorff
  have : T2Space Y.space := Y.hausdorff
  have Xsm : IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ X.space := C₀'.smooth
  have Ysm : IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Y.space := C₁.smooth
  have hjl := isLocalDiffeomorph_boxDescend B.box B.box_eq_iff (fun p => C₀'.glue p) hjd
  set j : C(Torus s.complement.length × EuclideanSpace ℝ (Fin (m + 1)), X.space) :=
    ⟨boxDescend B.box fun p => C₀'.glue p, hjl.contMDiff.continuous⟩ with hj
  have hjbox : ∀ a w, j (torusMk a, w) = C₀'.glue (B.box (a, w)) := fun a w =>
    boxDescend_torusMk B.box B.box_eq_iff (fun p => C₀'.glue p) a w
  have hjinj : Injective j := by
    rintro ⟨t, w⟩ ⟨t', w'⟩ e₁
    have e₂ := closure_glue_eq_of_interior C₀' e₁ (hint _)
    obtain ⟨e₃, e₄⟩ := (B.box_eq_iff _ _).1 e₂
    rw [torusMk_torusLiftBase, torusMk_torusLiftBase] at e₃
    exact Prod.ext e₃ e₄
  have hjo : IsOpenEmbedding j :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous hjinj hjl.isOpenMap
  have hjs : IsLocalDiffeomorph (𝓘(ℝ, Fin s.complement.length → ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      fun t : (Fin s.complement.length → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
        j (torusMk t.1, t.2) := by
    have e₁ : (fun t : (Fin s.complement.length → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
        j (torusMk t.1, t.2)) = fun a => C₀'.glue (B.box a) := funext fun a => hjbox a.1 a.2
    rw [e₁]
    exact hjd
  have hjsur : ∀ t : Torus s.complement.length, ∃ a, torusMk a = t := fun t =>
    ⟨torusLiftBase t, torusMk_torusLiftBase t⟩
  have hcompl : boxComplement X j = C₀'.glue '' B.outside := by
    refine Subset.antisymm (fun u hu => ?_) ?_
    · obtain ⟨p, rfl⟩ := C₀'.surjective u
      refine ⟨p, ?_, rfl⟩
      rintro ⟨a, ⟨-, ha'⟩, e₁⟩
      refine hu ⟨(torusMk a.1, a.2), ⟨mem_univ _, ha'⟩, ?_⟩
      rw [hjbox, ← e₁]
    · rintro _ ⟨p, hp, rfl⟩ ⟨⟨t, w⟩, ⟨-, hw⟩, e₁⟩
      obtain ⟨a, rfl⟩ := hjsur t
      rw [hjbox] at e₁
      have e₂ := closure_glue_eq_of_interior C₀' e₁.symm (hint _)
      exact hp ⟨(a, w), ⟨mem_univ _, hw⟩, e₂.symm⟩
  have haj : ∀ t w, C₀'.torus (j (t, w)) = τ (t, w) := by
    intro t w
    obtain ⟨a, rfl⟩ := hjsur t
    rw [hjbox, htor, hτ]
  obtain ⟨P, Φ, hP, Φs, Φi, κ, hκ, hnum⟩ := exists_torusProduct_number s N hN hsig
  have : T2Space P.space := P.hausdorff
  have Psm : IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ P.space := hP
  have Nsm : IsManifold 𝓘(ℝ, Fin (4 * s.degree) → ℝ) ∞ N.space := hN
  let Φd : P.space ≃ₘ⟮𝓘(ℝ, Fin (k + n + 1) → ℝ),
      𝓘(ℝ, Fin (4 * s.degree) → ℝ).prod 𝓘(ℝ, Fin s.complement.length → ℝ)⟯
      (N.space × Torus s.complement.length) :=
    { toEquiv := Φ.toEquiv
      contMDiff_toFun := Φs
      contMDiff_invFun := Φi }
  have hdd := B.disc.isSmoothOpenEmbedding
  set p : C(Torus s.complement.length × EuclideanSpace ℝ (Fin (m + 1)), P.space) :=
    ⟨fun q => Φ.symm (e (B.disc.toFun q.2), q.1), Φ.symm.continuous.comp
      ((e.continuous.comp (B.disc.continuous.comp continuous_snd)).prodMk continuous_fst)⟩ with hp
  have hΦp : ∀ t w, Φ (p (t, w)) = (e (B.disc.toFun w), t) := fun t w => Φ.apply_symm_apply _
  have hpo : IsOpenEmbedding p := by
    have h₁ : IsOpenEmbedding (Prod.map (e ∘ B.disc.toFun)
        (id : Torus s.complement.length → Torus s.complement.length)) :=
      (e.toHomeomorph.isOpenEmbedding.comp hdd.isOpenEmbedding).prodMap IsOpenEmbedding.id
    exact Φ.symm.isOpenEmbedding.comp (h₁.comp (Homeomorph.prodComm _ _).isOpenEmbedding)
  have hps : IsLocalDiffeomorph (𝓘(ℝ, Fin s.complement.length → ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      fun t : (Fin s.complement.length → ℝ) × EuclideanSpace ℝ (Fin (m + 1)) =>
        p (torusMk t.1, t.2) := by
    intro t
    have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
        𝓘(ℝ, Fin (4 * s.degree) → ℝ) ∞ (e ∘ B.disc.toFun) t.2 :=
      IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (4 * s.degree) → ℝ)) (P := N.space)
        (hdd.isLocalDiffeomorph t.2) (e.isLocalDiffeomorph _)
    have h₂ := Normal.isLocalDiffeomorphAt_prodMap
      (isLocalDiffeomorph_torusMkBase s.complement.length t.1) h₁
    have h₃ := IsLocalDiffeomorphAt.comp
      (K := 𝓘(ℝ, Fin (4 * s.degree) → ℝ).prod 𝓘(ℝ, Fin s.complement.length → ℝ))
      (P := N.space × Torus s.complement.length) h₂
      ((Diffeomorph.prodComm 𝓘(ℝ, Fin s.complement.length → ℝ) 𝓘(ℝ, Fin (4 * s.degree) → ℝ)
        (Torus s.complement.length) N.space ∞).isLocalDiffeomorph _)
    have h₄ := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (k + n + 1) → ℝ)) (P := P.space) h₃
      (Φd.symm.isLocalDiffeomorph _)
    exact isLocalDiffeomorphAt_congr h₄ (Eventually.of_forall fun _ => rfl)
  set x : P.space → B.manifold := fun v => e.symm (Φ v).1 with hx
  have hxc : Continuous x := e.symm.continuous.comp (continuous_fst.comp Φ.continuous)
  have hxp : ∀ t w, x (p (t, w)) = B.disc.toFun w := fun t w => by
    rw [hx]
    dsimp only
    rw [hΦp]
    exact e.symm_apply_apply _
  have hvp : ∀ v w, x v = B.disc.toFun w → p ((Φ v).2, w) = v := by
    intro v w e₁
    have e₂ : e (B.disc.toFun w) = (Φ v).1 := by
      rw [← e₁]
      exact e.apply_symm_apply _
    change Φ.symm (e (B.disc.toFun w), (Φ v).2) = v
    rw [e₂]
    exact Φ.symm_apply_apply v
  have hPcompl : boxComplement P p = x ⁻¹' B.disc.core := by
    ext v
    constructor
    · rintro hv ⟨w, hw, e₁⟩
      exact hv ⟨((Φ v).2, w), ⟨mem_univ _, hw⟩, hvp v w e₁.symm⟩
    · rintro hv ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact hv ⟨w, hw, (hxp t w).symm⟩
  have hPm : ∀ v ∈ boxComplement P p, x v ∈ B.disc.core := fun v hv => hPcompl.subset hv
  have hgR : ∀ (t : Torus s.complement.length) (z : B.manifold), z ∈ B.disc.core →
      IsLocalDiffeomorphAt (𝓘(ℝ, Fin s.complement.length → ℝ).prod (closedModel (m + 1)))
        𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
        (fun q : Torus s.complement.length × B.manifold => C₁.glue (R (torusLiftBase q.1, q.2)))
        (t, z) := by
    intro t z hz'
    refine isLocalDiffeomorphAt_descend (fun a => C₁.glue (R a)) (isOpen_core B.disc)
      (fun a b w hw e₁ => congrArg C₁.glue ((hReq (a, w) (b, w) hw hw).2 ⟨e₁, rfl⟩))
      (fun a w hw => ?_) t hz'
    set O : Set ((Fin s.complement.length → ℝ) × B.manifold) := Prod.snd ⁻¹' B.disc.core with hO
    have hOo : IsOpen O := (isOpen_core B.disc).preimage continuous_snd
    have hsm : ContMDiffOn (𝓘(ℝ, Fin s.complement.length → ℝ).prod (closedModel (m + 1)))
        𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (fun q => C₁.glue (R q)) O := fun q hq =>
      (C₁.glue_smooth.contMDiffAt.comp q (hR q hq).contMDiffAt).contMDiffWithinAt
    have hrank' : Module.finrank ℝ ((Fin s.complement.length → ℝ) × (Fin (m + 1) → ℝ)) =
        Module.finrank ℝ (Fin (k + n + 1) → ℝ) := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      omega
    refine isLocalDiffeomorphAt_of_injective_mfderiv hrank' hOo hsm
      (show (a, w) ∈ O from hw) ?_
    have dR := hR (a, w) hw
    have dg : MDifferentiableAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        (fun p => C₁.glue p) (R (a, w)) := (C₁.glue_smooth _).mdifferentiableAt h1
    have chain := mfderiv_comp (a, w) (f := R) dg (dR.contMDiffAt.mdifferentiableAt h1)
    change Injective (mfderiv _ 𝓘(ℝ, Fin (k + n + 1) → ℝ) ((fun p => C₁.glue p) ∘ R) (a, w))
    rw [chain]
    refine (C₁.glue_immersion (R (a, w)) fun ⟨q, e₁, _⟩ => ?_).comp
      (injective_mfderiv_of_localDiffeo dR)
    have hb : (manifoldModel (k + 1 + n)).IsBoundaryPoint (R (a, w)) := by
      have hm' : mc.lower q ∈ lowerFace c.data.2 := mc.range_lower ▸ mem_range_self q
      exact e₁ ▸ hm'.1
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (hRint (a, w) hw _ rfl)
  set gP : P.space → Y.space := fun v => C₁.glue (R (torusLiftBase (Φ v).2, x v)) with hgP
  have hgPl : ∀ v, x v ∈ B.disc.core → IsLocalDiffeomorphAt 𝓘(ℝ, Fin (k + n + 1) → ℝ)
      𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ gP v := by
    intro v hv
    have h₁ := Φd.isLocalDiffeomorph v
    have h₂ := IsLocalDiffeomorphAt.comp
      (K := 𝓘(ℝ, Fin s.complement.length → ℝ).prod 𝓘(ℝ, Fin (4 * s.degree) → ℝ))
      (P := Torus s.complement.length × N.space) h₁
      ((Diffeomorph.prodComm 𝓘(ℝ, Fin (4 * s.degree) → ℝ) 𝓘(ℝ, Fin s.complement.length → ℝ)
        N.space (Torus s.complement.length) ∞).isLocalDiffeomorph _)
    have h₃ : IsLocalDiffeomorphAt
        (𝓘(ℝ, Fin s.complement.length → ℝ).prod 𝓘(ℝ, Fin (4 * s.degree) → ℝ))
        (𝓘(ℝ, Fin s.complement.length → ℝ).prod (closedModel (m + 1))) ∞
        (Prod.map (id : Torus s.complement.length → Torus s.complement.length) e.symm)
        ((Φ v).2, (Φ v).1) :=
      Normal.isLocalDiffeomorphAt_prodMap
        ((Diffeomorph.refl 𝓘(ℝ, Fin s.complement.length → ℝ) (Torus s.complement.length)
          ∞).isLocalDiffeomorph _) (e.symm.isLocalDiffeomorph _)
    have h₄ := IsLocalDiffeomorphAt.comp
      (K := 𝓘(ℝ, Fin s.complement.length → ℝ).prod (closedModel (m + 1)))
      (P := Torus s.complement.length × B.manifold) h₂ h₃
    have h₅ := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (k + n + 1) → ℝ)) (P := Y.space) h₄
      (hgR (Φ v).2 (x v) hv)
    exact isLocalDiffeomorphAt_congr h₅ (Eventually.of_forall fun _ => rfl)
  have hPo : IsOpen (boxComplement P p) := by
    rw [hPcompl]
    exact (isOpen_core B.disc).preimage hxc
  have hgPinj : InjOn gP (boxComplement P p) := by
    intro u hu v hv e₁
    replace hu := hPm u hu
    replace hv := hPm v hv
    have e₂ := closure_glue_eq_of_interior C₁ e₁ (hRint (torusLiftBase (Φ v).2, x v) hv _ rfl)
    obtain ⟨e₃, e₄⟩ := (hReq (_, x u) (_, x v) hu hv).1 e₂
    rw [torusMk_torusLiftBase, torusMk_torusLiftBase] at e₃
    refine Φ.injective (Prod.ext (e.symm.injective e₄) e₃)
  set eP : C(boxComplement P p, Y.space) := ⟨fun v => gP v.1, by
    refine continuous_iff_continuousAt.2 fun v => ?_
    exact ContinuousAt.comp (f := Subtype.val) (hgPl v.1 (hPm v.1 v.2)).contMDiffAt.continuousAt
      continuous_subtype_val.continuousAt⟩ with heP
  have hePo : IsOpenEmbedding eP := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap eP.continuous
      (fun u v e₁ => Subtype.ext (hgPinj u.2 v.2 e₁)) ?_
    refine isOpenMap_iff_nhds_le.2 fun v => ?_
    have h₁ := hgPl v.1 (hPm v.1 v.2)
    have h₂ : 𝓝 (gP v.1) ≤ Filter.map gP (𝓝 v.1) := by
      obtain ⟨Ψ, hv', hΨ⟩ := Normal.exists_partialDiffeomorph h₁
      have h₃ : Filter.map gP (𝓝 v.1) = 𝓝 (gP v.1) := by
        have h₄ : gP =ᶠ[𝓝 v.1] Ψ.toOpenPartialHomeomorph :=
          eventuallyEq_of_mem (Ψ.open_source.mem_nhds hv') hΨ
        rw [Filter.map_congr h₄, h₄.eq_of_nhds]
        exact Ψ.toOpenPartialHomeomorph.map_nhds_eq hv'
      exact h₃.ge
    refine h₂.trans ?_
    rw [← hPo.isOpenEmbedding_subtypeVal.map_nhds_eq v, Filter.map_map]
    exact le_rfl
  have hXc : ∀ u ∈ boxComplement X j, u ∈ C₀'.glue '' B.outside := fun u hu => hcompl.subset hu
  set eX : C(boxComplement X j, Y.space) := ⟨fun u => eX₀ ⟨u.1, hXc u.1 u.2⟩,
    eX₀.continuous.comp (continuous_subtype_val.subtype_mk _)⟩ with heX
  have heXo : IsOpenEmbedding eX :=
    heX₀.comp (Homeomorph.setCongr hcompl).isOpenEmbedding
  have heXg : ∀ (p' : c₀.data.2.manifold) (hp' : p' ∈ B.outside)
      (hu : C₀'.glue p' ∈ boxComplement X j), eX ⟨C₀'.glue p', hu⟩ = C₁.glue (L p') :=
    fun p' hp' _ => hglue p' hp'
  have hcov' : range eX ∪ range eP = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨z', rfl⟩ := C₁.surjective z
    rcases hcov z' with ⟨p', hp', rfl⟩ | ⟨a, ha', rfl⟩
    · have hu : C₀'.glue p' ∈ boxComplement X j := hcompl.symm.subset (mem_image_of_mem _ hp')
      exact Or.inl ⟨⟨_, hu⟩, heXg p' hp' hu⟩
    · set v := Φ.symm (e a.2, torusMk a.1) with hv
      have hΦv : Φ v = (e a.2, torusMk a.1) := Φ.apply_symm_apply _
      have hxv : x v = a.2 := by
        rw [hx]
        dsimp only
        rw [hΦv]
        exact e.symm_apply_apply _
      have hv' : v ∈ boxComplement P p := by
        rw [hPcompl]
        change x v ∈ B.disc.core
        rw [hxv]
        exact ha'
      refine Or.inr ⟨⟨v, hv'⟩, ?_⟩
      change C₁.glue (R (torusLiftBase (Φ v).2, x v)) = C₁.glue (R a)
      rw [hxv, hΦv]
      exact congrArg C₁.glue ((hReq (torusLiftBase (torusMk a.1), a.2) a ha' ha').2
        ⟨torusMk_torusLiftBase (torusMk a.1), rfl⟩)
  set g : B.manifold → EuclideanSpace ℝ (Fin (m + 1)) := discProjection B.disc with hg
  have hmemc : ∀ w, B.disc.toFun w ∈ B.disc.core ↔ 1 < ‖w‖ := by
    intro w
    change B.disc.toFun w ∉ B.disc.toFun '' closedBall 0 1 ↔ _
    rw [B.disc.injective.mem_set_image, mem_closedBall_zero_iff, not_le]
  have hgd : ∀ w, g (B.disc.toFun w) = discInversion w := fun w => discProjection_apply B.disc w
  have hoverlap : ∀ (u : boxComplement X j) (v : boxComplement P p), eX u = eP v ↔
      ∃ t w, 1 < ‖w‖ ∧ ‖w‖ < 2 ∧ u.1 = j (t, w) ∧ v.1 = p (t, (2 / ‖w‖ ^ 2) • w) := by
    intro u v
    constructor
    · intro e₁
      obtain ⟨p', hp', hu⟩ := hXc u.1 u.2
      have hv : x v.1 ∈ B.disc.core := hPm v.1 v.2
      have hue : u = ⟨C₀'.glue p', hu ▸ u.2⟩ := Subtype.ext hu.symm
      rw [hue, heXg p' hp'] at e₁
      set a := (torusLiftBase (Φ v.1).2, x v.1) with ha'
      have e₂ : L p' = R a := closure_glue_eq_of_interior C₁ e₁ (hRint a hv _ rfl)
      have e₃ := (hLR p' hp' a hv).1 e₂
      set w := g (x v.1) with hw
      have hw1 : 1 < ‖w‖ := by
        refine lt_of_not_ge fun hc => hp' ⟨(a.1, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hc⟩,
          e₃.symm⟩
      have hxr : x v.1 ∈ range B.disc.toFun := by
        by_contra hc
        have h0 : w = 0 := ite_eq_right hc
        rw [h0, norm_zero] at hw1
        exact absurd hw1 (by norm_num)
      obtain ⟨z, hz'⟩ := hxr
      have hz1 : 1 < ‖z‖ := by
        rw [← hz'] at hv
        exact (hmemc z).1 hv
      have hwz : w = discInversion z := by
        rw [hw, ← hz', hgd]
      have hw2 : ‖w‖ < 2 := by
        rw [hwz, norm_discInversion, div_lt_iff₀ (lt_trans one_pos hz1)]
        linarith
      have hzw : z = (2 / ‖w‖ ^ 2) • w := by
        change z = discInversion w
        rw [hwz, discInversion_discInversion]
      refine ⟨(Φ v.1).2, w, hw1, hw2, ?_, ?_⟩
      · have e₄ : j ((Φ v.1).2, w) = C₀'.glue (B.box (a.1, w)) := by
          have h := hjbox a.1 w
          rwa [torusMk_torusLiftBase] at h
        have e₅ : p' = B.box (a.1, w) := e₃
        rw [e₄, ← e₅]
        exact hu.symm
      · rw [← hzw]
        exact (hvp v.1 z hz'.symm).symm
    · rintro ⟨t, w, hw1, hw2, hu, hv⟩
      set z := (2 / ‖w‖ ^ 2) • w with hz'
      have hzw : z = discInversion w := rfl
      have hz1 : 1 < ‖z‖ := by
        rw [hzw, norm_discInversion, lt_div_iff₀ (lt_trans one_pos hw1)]
        linarith
      have hxv : x v.1 = B.disc.toFun z := by rw [hv, hxp]
      have hxm : B.disc.toFun z ∈ B.disc.core := (hmemc z).2 hz1
      have hgx : g (B.disc.toFun z) = w := by rw [hgd, hzw, discInversion_discInversion]
      set p' := B.box (torusLiftBase t, w) with hp''
      have hp' : p' ∈ B.outside := by
        rintro ⟨b, ⟨-, hb⟩, e₁⟩
        have h₁ := ((B.box_eq_iff _ _).1 e₁).2
        rw [mem_closedBall_zero_iff, h₁] at hb
        exact absurd hb (not_le.2 hw1)
      set a := (torusLiftBase t, B.disc.toFun z) with ha'
      have e₂ : L p' = R a := by
        refine (hLR p' hp' a hxm).2 ?_
        change p' = B.box (torusLiftBase t, g (B.disc.toFun z))
        rw [hgx]
      have hue : u = ⟨C₀'.glue p', hcompl.symm.subset (mem_image_of_mem _ hp')⟩ := Subtype.ext hu
      rw [hue, heXg p' hp', e₂]
      change _ = C₁.glue (R (torusLiftBase (Φ v.1).2, x v.1))
      have e₃ : (Φ v.1).2 = t := by rw [hv, hΦp]
      rw [e₃, hxv]
  obtain ⟨S, hSj, hSfix⟩ := exists_stretch X j hjo
  have hS1 : ∀ u, S (1, u) = u := by
    intro u
    by_cases hu : u ∈ j '' (univ ×ˢ ball 0 2)
    · obtain ⟨⟨t, w⟩, -, rfl⟩ := hu
      rw [hSj]
      change j (t, stretchRate 1 w • w) = j (t, w)
      rw [stretchRate_one, one_smul]
    · exact hSfix 1 u hu
  set lam : B.manifold → ℝ := fun z => 2 / max 1 ‖g z‖ with hlam
  have hgc : Continuous fun v : boxComplement P p => g (x v.1) := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    have hv : x v.1 ∈ B.disc.core := hPm v.1 v.2
    have h₁ : x v.1 ∉ B.disc.toFun '' closedBall 0 (1 / 2) := fun h =>
      hv (image_mono (closedBall_subset_closedBall (by norm_num)) h)
    exact ContinuousAt.comp (f := fun v : boxComplement P p => x v.1)
      (continuousAt_discProjection B.disc h₁) (hxc.comp continuous_subtype_val).continuousAt
  set fX : C(unitInterval × boxComplement X j, Torus n) :=
    ⟨fun q => C₀'.torus (S (q.1, q.2.1)), C₀'.torus.continuous.comp (S.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))⟩ with hfX
  set fP : C(unitInterval × boxComplement P p, Torus n) :=
    ⟨fun q => τ ((Φ q.2.1).2, ((1 - (q.1 : ℝ)) * lam (x q.2.1) + q.1) • g (x q.2.1)), by
      have hgc' := hgc.comp (continuous_snd (X := unitInterval))
      have hl : Continuous fun q : unitInterval × boxComplement P p => lam (x q.2.1) :=
        continuous_const.div (continuous_const.max hgc'.norm) fun q =>
          (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
      have hc : Continuous fun q : unitInterval × boxComplement P p =>
          (1 - (q.1 : ℝ)) * lam (x q.2.1) + q.1 :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hl).add
          (continuous_subtype_val.comp continuous_fst)
      exact τ.continuous.comp ((continuous_snd.comp (Φ.continuous.comp
        (continuous_subtype_val.comp continuous_snd))).prodMk (hc.smul hgc'))⟩ with hfP
  have hagree : ∀ s' u v, eX u = eP v → fX (s', u) = fP (s', v) := by
    intro s' u v e₁
    obtain ⟨t, w, hw1, hw2, hu, hv⟩ := (hoverlap u v).1 e₁
    change C₀'.torus (S (s', u.1)) =
      τ ((Φ v.1).2, ((1 - (s' : ℝ)) * lam (x v.1) + s') • g (x v.1))
    have e₂ : (Φ v.1).2 = t := by rw [hv, hΦp]
    have e₃ : x v.1 = B.disc.toFun (discInversion w) := by
      rw [hv, hxp]
      rfl
    have e₄ : g (x v.1) = w := by rw [e₃, hgd, discInversion_discInversion]
    have e₅ : (1 - (s' : ℝ)) * lam (x v.1) + s' = stretchRate (s' : ℝ) w := by
      have h₁ : max 1 ‖w‖ = ‖w‖ := max_eq_right hw1.le
      have h₂ : max 1 (2 / ‖w‖) = 2 / ‖w‖ :=
        max_eq_right ((one_le_div (lt_trans one_pos hw1)).2 hw2.le)
      change (1 - (s' : ℝ)) * (2 / max 1 ‖g (x v.1)‖) + s' = _
      rw [e₄, stretchRate, h₁, h₂]
    rw [e₅, e₂, e₄, hu, hSj, haj]
  obtain ⟨F, hFX, hFP⟩ := exists_gluedHomotopy eX heXo eP hePo hcov' fX fP hagree
  set cm : C(Y.space, Torus n) := F.comp ⟨fun z => (0, z), by fun_prop⟩ with hcm
  have htorus : cm.Homotopic C₁.torus := by
    refine ⟨{ toContinuousMap := F, map_zero_left := fun _ => rfl, map_one_left := fun z => ?_ }⟩
    rcases hcov'.symm ▸ mem_univ z with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · change F (1, eX u) = C₁.torus (eX u)
      rw [hFX]
      change C₀'.torus (S (1, u.1)) = _
      obtain ⟨p', hp', hu⟩ := hXc u.1 u.2
      have hue : u = ⟨C₀'.glue p', hu ▸ u.2⟩ := Subtype.ext hu.symm
      rw [hS1, hue, heXg p' hp', C₁.torus_glue, hmapL p' hp']
      change C₀'.torus (C₀'.glue p') = (c₀.data.2.map p').2
      exact htor p'
    · have hv : x v.1 ∈ B.disc.core := hPm v.1 v.2
      change F (1, eP v) = C₁.torus (C₁.glue (R (torusLiftBase (Φ v.1).2, x v.1)))
      rw [hFP, C₁.torus_glue, hmapR _ hv]
      change τ ((Φ v.1).2, ((1 - (1 : ℝ)) * lam (x v.1) + 1) • g (x v.1)) =
        (c₀.data.2.map (B.box (torusLiftBase (Φ v.1).2, g (x v.1)))).2
      rw [hτ, torusMk_torusLiftBase, sub_self, zero_mul, zero_add, one_smul]
  set b : C(P.space, Torus n) := ⟨fun v => τ ((Φ v).2, doubleProjection B.disc (x v)),
    τ.continuous.comp ((continuous_snd.comp Φ.continuous).prodMk
      ((continuous_doubleProjection B.disc).comp hxc))⟩ with hb
  have hbh : b.Homotopic ((subTorus s.complement).comp
      ⟨fun v => (Φ v).2, continuous_snd.comp Φ.continuous⟩) := by
    refine ⟨{ toFun := fun q => τ ((Φ q.2).2,
                (1 - (q.1 : ℝ)) • doubleProjection B.disc (x q.2))
              continuous_toFun := τ.continuous.comp
                ((continuous_snd.comp (Φ.continuous.comp continuous_snd)).prodMk
                  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
                    ((continuous_doubleProjection B.disc).comp (hxc.comp continuous_snd))))
              map_zero_left := fun v => ?_
              map_one_left := fun v => ?_ }⟩
    · change τ ((Φ v).2, (1 - (0 : ℝ)) • doubleProjection B.disc (x v)) =
        τ ((Φ v).2, doubleProjection B.disc (x v))
      rw [sub_zero, one_smul]
    · change τ ((Φ v).2, (1 - (1 : ℝ)) • doubleProjection B.disc (x v)) =
        subTorus s.complement (Φ v).2
      rw [sub_self, zero_smul, hτ0]
  have hbglue : ∀ t w, ‖w‖ ≤ 2 → C₀'.torus (j (t, w)) = b (p (t, w)) := by
    intro t w hw
    rw [haj]
    change _ = τ ((Φ (p (t, w))).2, doubleProjection B.disc (x (p (t, w))))
    have h₁ : ‖w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg w]
    rw [hΦp, hxp, doubleProjection_apply, max_eq_left h₁, div_self (by norm_num), one_smul]
  have hcX : ∀ u : boxComplement X j, u.1 ∉ openBox X j 2 → cm (eX u) = C₀'.torus u.1 := by
    intro u hu
    change F (0, eX u) = _
    rw [hFX]
    exact congrArg C₀'.torus (hSfix 0 u.1 hu)
  have hcXn : ∀ (u : boxComplement X j) t w, u.1 = j (t, w) → ‖w‖ < 2 →
      cm (eX u) = C₀'.torus (j (t, (2 / ‖w‖) • w)) := by
    intro u t w hu hw
    have hw1 : 1 < ‖w‖ := by
      refine lt_of_not_ge fun hc => u.2 ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hc⟩,
        hu.symm⟩
    change F (0, eX u) = _
    rw [hFX]
    change C₀'.torus (S (0, u.1)) = _
    rw [hu, hSj]
    change C₀'.torus (j (t, stretchRate 0 w • w)) = _
    rw [stretchRate_zero hw1.le hw.le]
  have hcP : ∀ v : boxComplement P p, v.1 ∉ openBox P p 2 → cm (eP v) = b v.1 := by
    intro v hv
    change F (0, eP v) = _
    rw [hFP]
    change τ ((Φ v.1).2, ((1 - (0 : ℝ)) * lam (x v.1) + 0) • g (x v.1)) =
      τ ((Φ v.1).2, doubleProjection B.disc (x v.1))
    rw [sub_zero, one_mul, add_zero]
    refine congrArg (fun w => τ ((Φ v.1).2, w)) ?_
    by_cases hr' : x v.1 ∈ range B.disc.toFun
    · obtain ⟨z, hz'⟩ := hr'
      have hz2 : 2 ≤ ‖z‖ := by
        refine le_of_not_gt fun hc => hv ⟨((Φ v.1).2, z), ⟨mem_univ _, mem_ball_zero_iff.2 hc⟩,
          hvp v.1 z hz'.symm⟩
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le two_pos hz2
      have h₁ : ‖discInversion z‖ ≤ 1 := by
        rw [norm_discInversion, div_le_one hz0]
        exact hz2
      have h₂ : 4 ≤ ‖z‖ ^ 2 := by nlinarith
      change (2 / max 1 ‖g (x v.1)‖) • g (x v.1) = _
      rw [← hz', hgd, max_eq_left h₁, div_one, doubleProjection_apply, max_eq_right h₂,
        discInversion, smul_smul]
      congr 1
      ring
    · have h₁ : g (x v.1) = 0 := ite_eq_right hr'
      rw [doubleProjection_of_notMem B.disc hr']
      change _ = (2 : ℝ) • g (x v.1)
      rw [h₁, smul_zero, smul_zero]
  have hcPn : ∀ (v : boxComplement P p) t w, v.1 = p (t, w) → ‖w‖ < 2 →
      cm (eP v) = b (p (t, (2 / ‖w‖) • w)) := by
    intro v t w hv hw
    have hw1 : 1 < ‖w‖ := by
      refine lt_of_not_ge fun hc => v.2 ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hc⟩,
        hv.symm⟩
    have hw0 : 0 < ‖w‖ := lt_trans one_pos hw1
    have hn : ‖(2 / ‖w‖) • w‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg two_pos.le hw0.le),
        div_mul_cancel₀ _ hw0.ne']
    change F (0, eP v) = _
    rw [hFP]
    change τ ((Φ v.1).2, ((1 - (0 : ℝ)) * lam (x v.1) + 0) • g (x v.1)) =
      τ ((Φ (p (t, (2 / ‖w‖) • w))).2, doubleProjection B.disc (x (p (t, (2 / ‖w‖) • w))))
    have e₁ : (Φ v.1).2 = t := by rw [hv, hΦp]
    have e₂ : x v.1 = B.disc.toFun w := by rw [hv, hxp]
    rw [sub_zero, one_mul, add_zero, e₁, e₂, hΦp, hxp, doubleProjection_apply, hn]
    refine congrArg (fun z => τ (t, z)) ?_
    have h₁ : max 1 ‖discInversion w‖ = 2 / ‖w‖ := by
      rw [norm_discInversion]
      exact max_eq_right ((one_le_div hw0).2 hw.le)
    change (2 / max 1 ‖g (B.disc.toFun w)‖) • g (B.disc.toFun w) = _
    rw [hgd, h₁, discInversion, smul_smul, show max (4 : ℝ) (2 ^ 2) = 4 by norm_num,
      div_self (by norm_num : (4 : ℝ) ≠ 0), one_smul]
    congr 1
    field_simp
  obtain ⟨η, hη⟩ := exists_surgery_orientation_sign h c₀ c B.outside hU L hL hinj hbnd hmapL hs
    ha hr hframe (hsign hm0) m₀ C₀' mc C₁ hlow hup
  have hXo : IsOpen (boxComplement X j) := hcompl ▸ hVo
  have hηX := hη (boxComplement X j) hXo eX heXo.injective fun u => by
    obtain ⟨p', hp', hu⟩ := hXc u.1 u.2
    have hue : u = ⟨C₀'.glue p', hu ▸ u.2⟩ := Subtype.ext hu.symm
    exact ⟨p', hp', hu, by rw [hue]; exact heXg p' hp' _⟩
  have hPc : IsPreconnected (boxComplement P p) := by
    have : ConnectedSpace B.manifold.carrier :=
      e.symm.surjective.connectedSpace e.symm.continuous
    have e₁ : boxComplement P p = Φ.symm '' ((e '' B.disc.core) ×ˢ univ) := by
      rw [hPcompl]
      ext v
      constructor
      · intro hv
        refine ⟨Φ v, ⟨⟨x v, hv, e.apply_symm_apply _⟩, mem_univ _⟩, Φ.symm_apply_apply v⟩
      · rintro ⟨q, ⟨⟨z, hz', e₂⟩, -⟩, rfl⟩
        change e.symm (Φ (Φ.symm q)).1 ∈ B.disc.core
        rw [Φ.apply_symm_apply, ← e₂, e.symm_apply_apply]
        exact hz'
    rw [e₁]
    exact (((isPreconnected_core B.disc (by omega)).image e e.continuous.continuousOn).prod
      isPreconnected_univ).image _ Φ.symm.continuous.continuousOn
  obtain ⟨ε, hε⟩ := exists_preservesPointClass_sign P Y (boxComplement P p) hPo hPc eP hePo
  have hoX : ∀ u : boxComplement X j, u.1 ∉ openBox X j 2 →
      PreservesPointClass X (flipManifold Y η) eX heXo.injective u 1 := by
    intro u _
    have h₁ := preservesPointClass_flip (η := η) (hηX u)
    rwa [Int.units_mul_self] at h₁
  have hoP : ∀ v : boxComplement P p, v.1 ∉ openBox P p 2 →
      PreservesPointClass P (flipManifold Y η) eP hePo.injective v ((ε * η : ℤˣ) : ℤ) :=
    fun v _ => preservesPointClass_flip (η := η) (hε v)
  have hfinal : ∀ s' : SignatureIndex k n, C₁.number s' = if s' = s then ((ε : ℤ) : ℚ) * κ else 0 := by
    intro s'
    obtain ⟨LP, hLP, -⟩ := PontryaginDef.isSmoothHirzebruchLClass_existsUnique P hP s'.degree
    have hLX : PontryaginDef.IsSmoothHirzebruchLClass X s'.degree (C₀'.lClass s'.degree) :=
      (PontryaginDef.isSmoothHirzebruchLClass_existsUnique X C₀'.smooth
        s'.degree).choose_spec.1
    have hLY : PontryaginDef.IsSmoothHirzebruchLClass (flipManifold Y η) s'.degree
        (C₁.lClass s'.degree) :=
      isSmoothHirzebruchLClass_flip Y η _ _ (PontryaginDef.isSmoothHirzebruchLClass_existsUnique
        Y C₁.smooth s'.degree).choose_spec.1
    have hsum := cupNumber_eq_add_of_surgery (d := k + n + 1) (r := s.complement.length)
      (q := m + 1) (by omega) (Nat.succ_pos m) X P (flipManifold Y η) C₀'.smooth hP C₁.smooth
      (V := TopCat.of (Torus n)) (TopCat.ofHom C₀'.torus) (TopCat.ofHom b) (TopCat.ofHom cm)
      j hjo p hpo hjs hps eX heXo eP hePo
      (fun f hf u hu => by
        refine hloc f (fun w => ?_) u (hXc u hu)
        have hw : w.1 ∈ boxComplement X j := hcompl.symm.subset w.2
        exact hf ⟨w.1, hw⟩)
      (fun f hf v hv => by
        refine isLocalDiffeomorphAt_congr (hgPl v (hPm v hv)) ?_
        filter_upwards [hPo.mem_nhds hv] with w hw
        exact hf ⟨w, hw⟩)
      hcov' hoverlap hbglue hcX hcXn hcP hcPn (ε * η) hoX hoP s'.complement.length s'.degree
      s'.length_add (torusClass s'.complement) (C₀'.lClass s'.degree) hLX LP hLP
      (C₁.lClass s'.degree) hLY
    rw [rationalFundamentalClass_flip] at hsum
    have hc₁ : rationalCohomologyMap (TopCat.ofHom cm) s'.complement.length
        (torusClass s'.complement) = rationalCohomologyMap C₁.torusMap s'.complement.length
          (torusClass s'.complement) :=
      HomotopySphere.rationalCohomologyMap_homotopic htorus _ _
    have hb₁ : rationalCohomologyMap (TopCat.ofHom b) s'.complement.length
        (torusClass s'.complement) = rationalCohomologyMap (TopCat.ofHom
          ((subTorus s.complement).comp ⟨fun v => (Φ v).2, continuous_snd.comp Φ.continuous⟩))
          s'.complement.length (torusClass s'.complement) :=
      HomotopySphere.rationalCohomologyMap_homotopic hbh _ _
    rw [hc₁, hb₁] at hsum
    have h₀ : C₀'.number s' = 0 := hz C₀' s'
    have h₂ := hnum s' LP hLP
    have h₃ : ((η : ℤ) : ℚ) * C₁.number s' =
        C₀'.number s' + (((ε * η : ℤˣ) : ℤ) : ℚ) * (if s' = s then κ else 0) := by
      rw [← h₂]
      refine Eq.trans ?_ hsum
      exact (zsmul_eq_mul _ _).symm.trans (map_zsmul _ _ _).symm
    rw [h₀, zero_add, Units.val_mul, Int.cast_mul] at h₃
    have h₄ : ((η : ℤ) : ℚ) * ((η : ℤ) : ℚ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have h₅ : C₁.number s' = ((ε : ℤ) : ℚ) * (if s' = s then κ else 0) := by
      linear_combination ((η : ℤ) : ℚ) * h₃ -
        (C₁.number s' - ((ε : ℤ) : ℚ) * (if s' = s then κ else 0)) * h₄
    rw [h₅, mul_ite, mul_zero]
  refine ⟨c, mc, C₁, ((ε : ℤ) : ℚ) * κ, mul_ne_zero ?_ hκ, hfinal⟩
  exact_mod_cast ε.ne_zero

end Novikov.WallSurgery.Tori
