module

public import Novikov.WallSurgery.Tori.Signature.NullFillingFundamental
public import Novikov.WallSurgery.Tori.Signature.SphereTorus
public import Novikov.WallSurgery.Tori.Signature.TorusBordism

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric Novikov.LefschetzDuality Novikov.CollarPinch
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.WallSurgery.Tori

open PontryaginDef
open SmoothCobordism (CompactManifold closedModel cobordismModel RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant NormalBordism)
open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation)
open _root_.Novikov.WallSurgery.Odd (pointBoundaries germChain baseSign liftPoint collarFrame
  simplexSign)

attribute [local instance] ClosedOrientedManifold.charts

variable {k n : ℕ} {y : StructureRep k n} {c : Cobordism y y} {m : c.Marking}

theorem Cobordism.Closure.exists_fillings (C : Cobordism.Closure m) [Nonempty C.manifold.space]
    (w : Chains ℤ C.manifold.space (k + n + 1))
    (hw : w ∈ (singularComplex ℤ C.manifold.space).cycles (k + n + 1))
    (hfund : integralAbsoluteHomologyEquiv C.manifold.space (k + n + 1)
      C.manifold.fundamentalClass = (singularComplex ℤ C.manifold.space).cycleClass w hw)
    (h5 : 5 ≤ k + n)
    (P Q : NormalMap.{0} c.data.1.bundle (k + n + 1)) (hbord : NormalBordant P Q)
    (heq : ∃ h : ContinuousMap.HomotopyEquiv Q.manifold (Target (k + 1) n), ⇑h.toFun = Q.map)
    (hdata : C.Presentation w (k + n + 1) P) :
    ∃ (M : ClosedOrientedManifold.{0} (k + n + 1))
      (hS : ContinuousMap.HomotopyEquiv M.space (SphereModel k × Torus n)),
      ∀ u : ℤˣ, ∃ (N : Fin 2 → ClosedOrientedManifold.{0} (k + n + 1))
        (f : ∀ i, (N i).space ⟶ TopCat.of (Torus n)),
        Nonempty (TopologicalFilling (Y := TopCat.of (Torus n)) N ![-(u : ℤ), (u : ℤ)] f) ∧
        (⟨N 0, f 0⟩ : Σ N : ClosedOrientedManifold.{0} (k + n + 1), N.space ⟶ TopCat.of (Torus n)) =
          ⟨C.manifold, TopCat.ofHom C.torus⟩ ∧
        (⟨N 1, f 1⟩ : Σ N : ClosedOrientedManifold.{0} (k + n + 1), N.space ⟶ TopCat.of (Torus n)) =
          ⟨M, TopCat.ofHom (ContinuousMap.snd.comp hS.toFun)⟩ := by
  obtain ⟨glue, o, lift, E, hE, hsurj, hglue, htorus, ⟨ε, hε⟩, hlift, hbd, hwz, hfold⟩ := hdata
  have hE' : E = ContinuousLinearEquiv.refl ℝ _ :=
    ContinuousLinearEquiv.ext (funext fun v => funext fun i => hE v i i rfl)
  subst hE'
  obtain ⟨B, rc, ⟨G⟩⟩ := hbord
  have : Nonempty P.manifold := by
    obtain ⟨v, -⟩ := hsurj (Classical.arbitrary C.manifold.space)
    exact ⟨v⟩
  obtain ⟨κ₀, hκ₀, h0₀⟩ := exists_endCollarOpen B P.manifold rc.boundary₀
  obtain ⟨κ₁, hκ₁, h0₁⟩ := exists_endCollarOpen B Q.manifold rc.boundary₁
  obtain ⟨coll, -⟩ : ∃ _ : LefschetzDuality.Collar (range rc.lower ∪ range rc.side ∪ range rc.upper), True := by
    rw [← rc.boundary_total]
    obtain ⟨coll⟩ := HomotopySphere.EvenSurgery.Closing.exists_boundaryCollar
      (n := k + n) (W := rc.total)
    exact ⟨coll, trivial⟩
  have : LocallyConnectedSpace rc.total := locallyConnectedSpace_of_cobordismChart rc.total (k + n)
  let D : FoldData :=
    { X := rc.total
      V := P.manifold
      V' := Q.manifold
      B := B
      W := C.manifold.space
      hausdorffW := C.manifold.hausdorff
      compactW := C.manifold.compact
      lower := ⟨rc.lower, rc.lower_isSmoothEmbedding.isEmbedding.continuous⟩
      upper := ⟨rc.upper, rc.upper_isSmoothEmbedding.isEmbedding.continuous⟩
      side := ⟨rc.side, rc.side_isSmoothEmbedding.isEmbedding.continuous⟩
      base := ⟨rc.boundary₀.toFun, rc.boundary₀.isSmoothEmbedding.isEmbedding.continuous⟩
      base' := ⟨rc.boundary₁.toFun, rc.boundary₁.isSmoothEmbedding.isEmbedding.continuous⟩
      glue := glue
      injective_lower := rc.lower_isSmoothEmbedding.isEmbedding.injective
      injective_upper := rc.upper_isSmoothEmbedding.isEmbedding.injective
      injective_side := rc.side_isSmoothEmbedding.isEmbedding.injective
      injective_base := rc.boundary₀.isSmoothEmbedding.isEmbedding.injective
      injective_base' := rc.boundary₁.isSmoothEmbedding.isEmbedding.injective
      side_zero := rc.side_zero
      side_one := rc.side_one
      of_side_mem_lower := rc.eq_zero_of_side_mem_lower
      of_side_mem_upper := rc.eq_one_of_side_mem_upper
      disjoint := rc.disjoint_lower_upper
      collar := coll
      end₀ := κ₀
      isOpenEmbedding_end₀ := hκ₀
      end₀_zero := h0₀
      end₁ := κ₁
      isOpenEmbedding_end₁ := hκ₁
      end₁_zero := h0₁
      surjective_glue := hsurj
      of_glue_eq := fun p p' h => by
        rcases hglue p p' h with h | ⟨h, h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨rc.boundary₀.range_eq.symm ▸ h, rc.boundary₀.range_eq.symm ▸ h'⟩ }
  have : Nonempty D.V := ‹Nonempty P.manifold›
  let : ChartedSpace (Fin (k + n + 1) → ℝ) D.W := C.manifold.charts
  have interior₀ (M : CompactManifold.{0} (manifoldModel (k + n + 1)))
      (A : Set M) (hA : A = (manifoldModel (k + n + 1)).boundary M) (x : M) :
      x ∈ Aᶜ ↔ (manifoldModel (k + n + 1)).IsInteriorPoint x := by
    rw [hA]
    exact ((manifoldModel (k + n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).symm
  obtain ⟨cs₀⟩ := nonempty_chartedSpace_of_interior (manifoldModel (k + n + 1))
    (ContinuousLinearEquiv.refl ℝ (Fin (k + n + 1) → ℝ)) (range rc.boundary₀.toFun)ᶜ
    (interior₀ P.manifold _ rc.boundary₀.range_eq)
  obtain ⟨cs₁⟩ := nonempty_chartedSpace_of_interior (manifoldModel (k + n + 1))
    (ContinuousLinearEquiv.refl ℝ (Fin (k + n + 1) → ℝ)) (range rc.boundary₁.toFun)ᶜ
    (interior₀ Q.manifold _ rc.boundary₁.range_eq)
  let : ChartedSpace (Fin (k + n + 1) → ℝ) D.Lower := cs₀
  let : ChartedSpace (Fin (k + n + 1) → ℝ) D.Higher := cs₁
  obtain ⟨cs₂⟩ := nonempty_chartedSpace_of_interior (cobordismModel (k + n + 1))
    (collarFrame (k + n))
    (range rc.lower ∪ range rc.side ∪ range rc.upper)ᶜ (fun x => by
      rw [← rc.boundary_total]
      exact ((cobordismModel (k + n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).symm)
  let : ChartedSpace (Fin (k + n + 2) → ℝ) {x : D.X // x ∉ D.bdry} := cs₂
  have : SecondCountableTopology D.Glued :=
    (fun E : FoldData => (inferInstance : SecondCountableTopology E.Glued)) D
  obtain ⟨a, b, ha, hb, hpush, hQloc, hPloc⟩ :=
    _root_.Novikov.WallSurgery.Odd.exists_bordismChains_of_normalBordism G ε
  set z := push ℤ (Novikov.WallSurgery.Even.Cover.base (targetCover (k + 1) n) P.map) (k + n + 1)
    lift with hz
  set κ : ℤ := (simplexSign (k + n) : ℤ) with hκ
  have hκκ : κ * κ = 1 := by
    rw [hκ, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hrange₀ : range rc.boundary₀.toFun = (manifoldModel (k + n + 1)).boundary P.manifold :=
    rc.boundary₀.range_eq
  have hzb : z - κ • b ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
      supportedIn ℤ (range rc.boundary₀.toFun) (k + n + 1) := by
    refine mem_boundary_sup_of_forall_local
      (isCollaredManifold_range_boundaryParametrization rc.boundary₀) _ ?_ fun x hx => ?_
    · rw [map_sub, map_zsmul]
      exact sub_mem (hrange₀ ▸ hbd) (Submodule.smul_mem _ _ hb)
    have hm : (manifoldModel (k + n + 1)).IsInteriorPoint x :=
      (interior₀ P.manifold _ hrange₀ x).1 hx
    obtain ⟨δ, hδ, h, hho, hh, h₁⟩ :=
      _root_.Novikov.WallSurgery.Odd.exists_germ_sub_mem_of_isOrientationChain o lift hlift
        hbd x hm
    obtain ⟨g, cst, hcst, hgo, hg0, hgd, h₂⟩ := hPloc x hm
    have h₃ := _root_.Novikov.WallSurgery.Odd.germChain_sub_mem_of_hasFDerivAt
      (Homeomorph.refl P.manifold) x hδ h hho (fun u => ⟨(hh u).1, (hh u).2.2⟩) g hgo x hg0
      hcst hgd rfl
    have e : (⟨(Homeomorph.refl P.manifold).symm, (Homeomorph.refl P.manifold).symm.continuous⟩ :
        C(P.manifold, P.manifold)).comp h = h := ContinuousMap.ext fun _ => rfl
    rw [e] at h₃
    set s : ℤ := (baseSign P.framing ε x : ℤ) with hs
    have hsign : (o.sign (liftPoint (targetCover (k + 1) n) P.map x) : ℤ) = s := by
      have hβ := _root_.Novikov.WallSurgery.Odd.isNormalFrame_frameAt
        (ξ := c.data.1.bundle) (P.map x)
      exact (hε (liftPoint (targetCover (k + 1) n) P.map x) _ hβ).trans
        (_root_.Novikov.WallSurgery.Odd.baseSign_eq_det P.framing ε
          (liftPoint (targetCover (k + 1) n) P.map x) _ hβ).symm
    rw [hsign] at h₁
    change z - (s * κ) • germChain h ∈ pointBoundaries x (k + n) at h₁
    change z - κ • b ∈ pointBoundaries x (k + n)
    have e' : z - κ • b = (z - (s * κ) • germChain h) - (s * κ) • (germChain g - germChain h) -
        κ • (b - s • germChain g) := by
      simp only [smul_sub, smul_smul]
      rw [mul_comm s κ]
      abel
    rw [e']
    exact sub_mem (sub_mem h₁ (Submodule.smul_mem _ _ h₃)) (Submodule.smul_mem _ _ h₂)
  have hwb : w - κ • push ℤ glue (k + n + 1) b ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
      supportedIn ℤ (range D.seam) (k + n + 1) := by
    have hseam : glue '' (manifoldModel (k + n + 1)).boundary P.manifold = range D.seam := by
      rw [← hrange₀, ← range_comp]
      rfl
    rw [hseam] at hwz
    obtain ⟨_, ⟨e₁, rfl⟩, s₁, hs₁, h₁⟩ := Submodule.mem_sup.1 hwz
    obtain ⟨_, ⟨e₂, rfl⟩, s₂, hs₂, h₂⟩ := Submodule.mem_sup.1 hzb
    refine Submodule.mem_sup.2 ⟨boundary ℤ (k + n + 1) (e₁ + push ℤ glue (k + n + 2) e₂),
      LinearMap.mem_range_self _ _, s₁ + push ℤ glue (k + n + 1) s₂,
      add_mem hs₁ (push_supportedIn ℤ glue (fun v hv => ?_) _ hs₂), ?_⟩
    · obtain ⟨q, rfl⟩ := hv
      exact ⟨q, rfl⟩
    have h₃ := congrArg (push ℤ glue (k + n + 1)) h₂
    rw [map_add, push_boundary, map_sub, map_zsmul] at h₃
    have h₄ : w = boundary ℤ (k + n + 1) e₁ + s₁ + push ℤ glue (k + n + 1) z := by
      rw [h₁, sub_add_cancel]
    have h₅ : push ℤ glue (k + n + 1) z = boundary ℤ (k + n + 1) (push ℤ glue (k + n + 2) e₂) +
        push ℤ glue (k + n + 1) s₂ + κ • push ℤ glue (k + n + 1) b := by
      rw [h₃, sub_add_cancel]
    rw [map_add, h₄, h₅]
    abel
  obtain ⟨_, ⟨f₀, rfl⟩, s, hs, hfs⟩ := Submodule.mem_sup.1 hwb
  let S : Set D.W := range D.seam
  let incl : C(S, D.W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : IsInducing incl := IsInducing.subtypeVal
  have hri : range incl = range D.seam := Subtype.range_coe
  obtain ⟨sS, hsS⟩ := exists_lift_supportedIn incl hincl (k + n + 1) s (hri.symm ▸ hs)
  have hbase (i : C(B, P.manifold)) (hi : IsInducing i) (u : Chains ℤ P.manifold (k + n))
      (hu : u ∈ supportedIn ℤ (range i) (k + n)) : ∃ v, push ℤ i (k + n) v = u :=
    exists_lift_supportedIn i hi (k + n) u hu
  obtain ⟨β₀, hβ₀⟩ := hbase D.base rc.boundary₀.isSmoothEmbedding.isEmbedding.isInducing
    (boundary ℤ (k + n) b) (hrange₀ ▸ hb)
  obtain ⟨α, hα⟩ := exists_lift_supportedIn D.base'
    rc.boundary₁.isSmoothEmbedding.isEmbedding.isInducing (k + n) (boundary ℤ (k + n) a)
    (show boundary ℤ (k + n) a ∈ supportedIn ℤ (range rc.boundary₁.toFun) (k + n) from ha)
  obtain ⟨ρ, H, hρl, hρs, hρu, hH0, hH1⟩ := D.exists_push
  let H₁ : C(D.Upper, D.Glued) := ⟨fun z => H (1, z),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let low : C(D.V, D.Glued) := D.lowerMap.comp D.glue
  have hrel : push ℤ (H₁.comp D.mkUpper) (k + n + 1) a - push ℤ low (k + n + 1) b ∈
      LinearMap.range (boundary ℤ (k + n + 1)) :=
    hpush D.Glued ρ low (H₁.comp D.mkUpper) (fun v => hρl v) (fun v => hρu v)
      (fun q t => hρs q t)
  obtain ⟨ψ, hψ, hψu, hψn⟩ := D.exists_neckUpper
  have hSneck (z : S) : z.1 ∈ D.neck := by
    obtain ⟨q, hq⟩ := z.2
    refine ⟨(q, 0), ?_⟩
    change D.glue (D.end₀ (q, 0)) = z.1
    rw [D.end₀_zero]
    exact hq
  let ψS : C(S, D.Upper) := ψ.comp ⟨fun z => ⟨z.1, hSneck z⟩, continuous_subtype_val.subtype_mk _⟩
  let seamS : C(B, S) := ⟨fun q => ⟨D.seam q, mem_range_self q⟩, D.continuous_seam.subtype_mk _⟩
  have hψS (q : B) : ψS (seamS q) = D.mkUpper (D.base' q) := by
    have e : (⟨D.seam q, hSneck (seamS q)⟩ : D.neck) = D.neckPoint (q, 0) := by
      refine Subtype.ext ?_
      change D.seam q = D.glue (D.end₀ (q, 0))
      rw [D.end₀_zero]
      rfl
    change ψ ⟨D.seam q, _⟩ = _
    rw [e, hψn, D.end₁_zero]
  have hH₁S : H₁.comp ψS = D.lowerMap.comp incl := by
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨q, hq⟩ := z.2
    have e : z = seamS q := Subtype.ext hq.symm
    rw [e]
    change H₁ (ψS (seamS q)) = D.lowerMap (D.seam q)
    rw [hψS]
    exact hH1 q
  have hinj : Injective (D.lowerMap.comp incl) := fun x y h =>
    Subtype.ext (D.injective_lowerMap h)
  have hαβ : push ℤ seamS (k + n) α = push ℤ seamS (k + n) β₀ := by
    refine Chains.injective_push ℤ (D.lowerMap.comp incl) hinj (k + n) ?_
    have h₀ : boundary ℤ (k + n) (push ℤ (H₁.comp D.mkUpper) (k + n + 1) a -
        push ℤ low (k + n + 1) b) = 0 := by
      obtain ⟨u, hu⟩ := hrel
      rw [← hu]
      exact (singularComplex ℤ D.Glued).d_sq (k + n) u
    rw [map_sub, ← push_boundary, ← push_boundary, sub_eq_zero, ← hα, ← hβ₀, push_comp,
      push_comp] at h₀
    have e₁ : (H₁.comp D.mkUpper).comp D.base' = (D.lowerMap.comp incl).comp seamS :=
      ContinuousMap.ext fun q => hH1 q
    have e₂ : low.comp D.base = (D.lowerMap.comp incl).comp seamS :=
      ContinuousMap.ext fun _ => rfl
    rw [e₁, e₂] at h₀
    exact (push_comp ℤ _ _ _ _).trans (h₀.trans (push_comp ℤ _ _ _ _).symm)
  set u' : Chains ℤ D.Upper (k + n + 1) :=
    κ • push ℤ D.mkUpper (k + n + 1) a + push ℤ ψS (k + n + 1) sS with hu'
  have hds : boundary ℤ (k + n) sS = -(κ • push ℤ seamS (k + n) β₀) := by
    refine Chains.injective_push ℤ incl Subtype.val_injective (k + n) ?_
    rw [push_boundary, hsS, map_neg, map_zsmul, push_comp]
    have e : incl.comp seamS = D.glue.comp D.base := ContinuousMap.ext fun _ => rfl
    rw [e, ← push_comp, hβ₀, push_boundary]
    have h₀ : boundary ℤ (k + n) w = 0 := ((singularComplex ℤ C.manifold.space).mem_cycles_succ
      (k + n) w).1 hw
    have h₁ : boundary ℤ (k + n) (boundary ℤ (k + n + 1) f₀) = 0 :=
      (singularComplex ℤ D.W).d_sq (k + n) f₀
    have h₂ := congrArg (boundary ℤ (k + n)) hfs
    rw [map_add, h₁, zero_add, map_sub, map_zsmul] at h₂
    exact h₂.trans (by
      rw [show boundary ℤ (k + n) w = 0 from h₀]
      exact zero_sub _)
  have hu'0 : boundary ℤ (k + n) u' = 0 := by
    rw [hu', map_add, map_zsmul, ← push_boundary, ← push_boundary, ← hα, hds, push_comp]
    have e : D.mkUpper.comp D.base' = ψS.comp seamS := ContinuousMap.ext fun q => (hψS q).symm
    rw [e, ← push_comp, hαβ, map_neg, map_zsmul]
    exact add_neg_cancel _
  have hu'c : u' ∈ (singularComplex ℤ D.Upper).cycles (k + n + 1) :=
    ((singularComplex ℤ D.Upper).mem_cycles_succ (k + n) u').2 hu'0
  have hsum : push ℤ D.upperMap (k + n + 1) u' - push ℤ D.lowerMap (k + n + 1) w ∈
      LinearMap.range (boundary ℤ (k + n + 1)) := by
    have h₁ : push ℤ H₁ (k + n + 1) u' - push ℤ D.lowerMap (k + n + 1) w ∈
        LinearMap.range (boundary ℤ (k + n + 1)) := by
      have e : push ℤ H₁ (k + n + 1) u' - push ℤ D.lowerMap (k + n + 1) w =
          κ • (push ℤ (H₁.comp D.mkUpper) (k + n + 1) a - push ℤ low (k + n + 1) b) -
            boundary ℤ (k + n + 1) (push ℤ D.lowerMap (k + n + 2) f₀) := by
        have h₂ : push ℤ H₁ (k + n + 1) (push ℤ ψS (k + n + 1) sS) =
            push ℤ D.lowerMap (k + n + 1) s := by
          rw [push_comp, hH₁S, ← push_comp, hsS]
        have h₃ : w = boundary ℤ (k + n + 1) f₀ + s + κ • push ℤ glue (k + n + 1) b := by
          rw [hfs, sub_add_cancel]
        have h₄ : push ℤ low (k + n + 1) b =
            push ℤ D.lowerMap (k + n + 1) (push ℤ glue (k + n + 1) b) := (push_comp ℤ _ _ _ _).symm
        rw [hu', map_add, map_zsmul, h₂, push_comp, h₄, h₃, map_add, map_add, map_zsmul,
          push_boundary, smul_sub]
        abel
      rw [e]
      exact sub_mem (Submodule.smul_mem _ _ hrel) (LinearMap.mem_range_self _ _)
    have h₂ : push ℤ D.upperMap (k + n + 1) u' - push ℤ H₁ (k + n + 1) u' ∈
        LinearMap.range (boundary ℤ (k + n + 1)) := by
      refine push_sub_push_mem_range ?_ (k + n + 1) u' hu'c
      exact ⟨{ toContinuousMap := H
               map_zero_left := hH0
               map_one_left := fun _ => rfl }⟩
    have h₃ := add_mem h₂ h₁
    rwa [sub_add_sub_cancel] at h₃
  have : T2Space C.manifold.space := C.manifold.hausdorff
  have : T2Space D.Upper := (fun E : FoldData => (inferInstance : T2Space E.Upper)) D
  have : CompactSpace D.Upper := (fun E : FoldData => (inferInstance : CompactSpace E.Upper)) D
  have : SecondCountableTopology D.Upper :=
    (fun E : FoldData => (inferInstance : SecondCountableTopology E.Upper)) D
  obtain ⟨cs₃⟩ := D.nonempty_chartedSpace_upper (m := k + n)
  have hgen (x : D.Upper) : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set D.Upper) (k + n + 1) ≃ₗ[ℤ] ℤ,
      e (pointClass (k + n + 1) u' hu'c x) = 1 := by
    obtain ⟨p, hp⟩ : ∃ p, k + n = p + 1 := ⟨k + n - 1, by omega⟩
    have key : ∀ (N : ℕ), N = p + 2 → ∀ (cs : ChartedSpace (Fin N → ℝ) D.Upper)
        (v : Chains ℤ D.Upper N) (hv : v ∈ (singularComplex ℤ D.Upper).cycles N),
        (∀ x ∈ D.mkUpper '' (range D.base')ᶜ,
          ∃ e : Relative.Homology ℤ ({x}ᶜ : Set D.Upper) N ≃ₗ[ℤ] ℤ,
            e (pointClass N v hv x) = 1) →
        ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set D.Upper) N ≃ₗ[ℤ] ℤ,
          e (pointClass N v hv x) = 1 := by
      rintro N rfl cs v hv h x
      exact exists_generator_of_dense_closed v hv _
        (D.isQuotientMap_mkUpper.surjective.denseRange.dense_image D.mkUpper.continuous
          D.dense_compl_range_base') h x
    refine key (k + n + 1) (by omega) cs₃ u' hu'c ?_ x
    rintro _ ⟨v, hv, rfl⟩
    have hm : (manifoldModel (k + n + 1)).IsInteriorPoint v :=
      (interior₀ Q.manifold _ rc.boundary₁.range_eq v).1 hv
    obtain ⟨g, cst, hcst, hgo, hg0, hgd, h₂⟩ := hQloc v hm
    have hac : boundary ℤ (k + n) a ∈ supportedIn ℤ ({v}ᶜ : Set D.V') (k + n) :=
      Finsupp.supported_mono (show simplicesIn (range rc.boundary₁.toFun) (k + n) ⊆
        simplicesIn ({v}ᶜ : Set Q.manifold) (k + n) from fun _ h t e =>
          hv (by
            have e' := h t
            rwa [show _ = v from e] at e')) ha
    have hfib (q : D.V') (h : D.mkUpper q = D.mkUpper v) : q = v :=
      (D.eq_of_mkUpper_eq hv h.symm).symm
    set t : ℤ := (baseSign Q.framing ε v : ℤ) with ht
    have htu : IsUnit t := (baseSign Q.framing ε v).isUnit
    have hav : (supportedComplex ℤ ({v}ᶜ : Set D.V')).projection.f (k + n + 1) a ∈
        (Relative.complex ℤ ({v}ᶜ : Set D.V')).cycles (k + n + 1) :=
      (supportedComplex ℤ _).projection_mem_cycles.2 hac
    have hgenV : ∃ e : Relative.Homology ℤ ({v}ᶜ : Set D.V') (k + n + 1) ≃ₗ[ℤ] ℤ,
        e ((Relative.complex ℤ ({v}ᶜ : Set D.V')).cycleClass _ hav) = 1 := by
      have key : ∀ (q : D.V') (hq : g 0 = q) (h : a - t • germChain g ∈ pointBoundaries q (k + n))
          (hc : (supportedComplex ℤ ({q}ᶜ : Set D.V')).projection.f (k + n + 1) a ∈
            (Relative.complex ℤ ({q}ᶜ : Set D.V')).cycles (k + n + 1)),
          ∃ e : Relative.Homology ℤ ({q}ᶜ : Set D.V') (k + n + 1) ≃ₗ[ℤ] ℤ,
            e ((Relative.complex ℤ ({q}ᶜ : Set D.V')).cycleClass _ hc) = 1 := by
        rintro q rfl h hc
        exact exists_generator_of_sub_mem a g hgo t htu h hc
      exact key v hg0 h₂ hav
    have hemb : IsOpenEmbedding fun q : ((range D.base')ᶜ : Set D.V') => D.mkUpper q.1 :=
      D.isOpenEmbedding_mkUpper_free
    let F := LinearEquiv.ofBijective _
      (quasiIso_of_open_nhds D.mkUpper v (range D.base')ᶜ
        (isCompact_range D.base'.continuous).isClosed.isOpen_compl hv hemb hfib (k + n + 1))
    have hnot : ψS ⁻¹' ({D.mkUpper v}ᶜ) = univ := by
      refine eq_univ_of_forall fun z h => ?_
      obtain ⟨q, hq⟩ := z.2
      have e : z = seamS q := Subtype.ext hq.symm
      have h' : ψS (seamS q) = D.mkUpper v := e ▸ h
      rw [hψS] at h'
      exact hv ⟨q, (D.eq_of_mkUpper_eq hv h'.symm).symm⟩
    have hav' : (supportedComplex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).projection.f (k + n + 1)
        (push ℤ D.mkUpper (k + n + 1) a) ∈
          (Relative.complex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).cycles (k + n + 1) :=
      (supportedComplex ℤ _).projection_mem_cycles.2 (by
        change boundary ℤ (k + n) (push ℤ D.mkUpper (k + n + 1) a) ∈ _
        rw [← push_boundary]
        exact push_supportedIn ℤ D.mkUpper (A := ({v}ᶜ : Set D.V')) (U := ({D.mkUpper v}ᶜ : Set D.Upper))
          (fun q hq e => hq (hfib q e)) _ hac)
    have hF : F ((Relative.complex ℤ ({v}ᶜ : Set D.V')).cycleClass _ hav) =
        (Relative.complex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).cycleClass _ hav' := by
      change (Relative.inducedMap ℤ ({v}ᶜ : Set D.V') ({D.mkUpper v}ᶜ : Set D.Upper) D.mkUpper
        _).homologyMap (k + n + 1) _ = _
      erw [ChainMap.homologyMap_cycleClass]
      rfl
    have hcls : pointClass (k + n + 1) u' hu'c (D.mkUpper v) =
        κ • F ((Relative.complex ℤ ({v}ᶜ : Set D.V')).cycleClass _ hav) := by
      rw [hF]
      unfold pointClass
      refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
      refine (?_ : _ = (Relative.complex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).quotientMap (k + n + 1)
        (κ • ⟨_, hav'⟩)).trans (map_zsmul _ κ _)
      refine congrArg _ (Subtype.ext ?_)
      change (supportedComplex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).projection.f (k + n + 1) u' =
        κ • (supportedComplex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).projection.f (k + n + 1)
          (push ℤ D.mkUpper (k + n + 1) a)
      have hz : (supportedComplex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).projection.f (k + n + 1)
          (push ℤ ψS (k + n + 1) sS) = 0 := by
        refine (supportedComplex ℤ _).projection_eq_zero_iff.2
          (push_supportedIn ℤ ψS (A := univ) (fun z _ => ?_) _ ((Finsupp.mem_supported ℤ sS).2 fun _ _ _ => mem_univ _))
        exact (hnot.symm ▸ mem_univ z : z ∈ ψS ⁻¹' ({D.mkUpper v}ᶜ))
      refine (congrArg _ hu').trans ((LinearMap.map_add _ _ _).trans
        ((congrArg₂ (· + ·) rfl hz).trans ((add_zero _).trans ?_)))
      exact map_zsmul ((supportedComplex ℤ ({D.mkUpper v}ᶜ : Set D.Upper)).projection.f
        (k + n + 1)) κ _
    obtain ⟨e₁, he₁⟩ := hgenV
    refine ⟨(F.symm.trans e₁).trans (LinearEquiv.smulOfUnit (simplexSign (k + n))), ?_⟩
    have h₁ : F.symm (pointClass (k + n + 1) u' hu'c (D.mkUpper v)) =
        κ • (Relative.complex ℤ ({v}ᶜ : Set D.V')).cycleClass _ hav :=
      (congrArg F.symm hcls).trans ((map_zsmul F.symm κ _).trans
        (congrArg (κ • ·) (F.symm_apply_apply _)))
    have h₂ : e₁ (F.symm (pointClass (k + n + 1) u' hu'c (D.mkUpper v))) = κ • (1 : ℤ) :=
      (congrArg e₁ h₁).trans ((map_zsmul e₁ κ _).trans (congrArg (κ • ·) he₁))
    refine (congrArg (LinearEquiv.smulOfUnit (simplexSign (k + n))) h₂).trans ?_
    change simplexSign (k + n) • (κ • (1 : ℤ)) = 1
    rw [Units.smul_def, smul_eq_mul, smul_eq_mul, mul_one]
    exact hκκ
  let M₁ : ClosedOrientedManifold.{0} (k + n + 1) :=
    closedOrientedManifoldOfCycle (k + n + 1) D.Upper u' hu'c hgen
  let e₀ : (manifoldModel (k + n + 1)).boundary P.manifold ≃ₜ
      (manifoldModel (k + n + 1)).boundary Q.manifold :=
    (Homeomorph.setCongr hrange₀.symm).trans
      (rc.boundary₀.isSmoothEmbedding.isEmbedding.toHomeomorph.symm.trans
        (rc.boundary₁.isSmoothEmbedding.isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr rc.boundary₁.range_eq)))
  have hβ (q : B) (hq : rc.boundary₀.toFun q ∈ (manifoldModel (k + n + 1)).boundary P.manifold) :
      (e₀ ⟨rc.boundary₀.toFun q, hq⟩).1 = rc.boundary₁.toFun q := by
    have e : rc.boundary₀.isSmoothEmbedding.isEmbedding.toHomeomorph.symm
        (Homeomorph.setCongr hrange₀.symm ⟨rc.boundary₀.toFun q, hq⟩) = q := by
      refine rc.boundary₀.isSmoothEmbedding.isEmbedding.toHomeomorph.symm_apply_eq.2 ?_
      exact Subtype.ext rfl
    exact congrArg (fun q => rc.boundary₁.toFun q) e
  have hsurj₀ (p : (manifoldModel (k + n + 1)).boundary P.manifold) :
      ∃ (q : B) (hq : rc.boundary₀.toFun q ∈ (manifoldModel (k + n + 1)).boundary P.manifold),
        p = ⟨rc.boundary₀.toFun q, hq⟩ := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨q, rfl⟩ := hrange₀.symm ▸ hp
    exact ⟨q, hp, rfl⟩
  have hside (q : B) : Q.map (rc.boundary₁.toFun q) = P.map (rc.boundary₀.toFun q) := by
    exact (G.map_upper _).symm.trans
      ((congrArg G.map (D.side_one q).symm).trans (G.map_side q 1))
  obtain ⟨hS, hS'⟩ := hfold Q.manifold Q.map heq e₀ (fun p => by
      obtain ⟨q, hq, rfl⟩ := hsurj₀ p
      rw [hβ q hq]
      exact hside q) D.Upper D.mkUpper D.isQuotientMap_mkUpper.surjective fun x x' => by
    refine D.mkUpper_eq_mkUpper.trans (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨q, q', rfl, rfl, h⟩
      have hq : rc.boundary₀.toFun q ∈ (manifoldModel (k + n + 1)).boundary P.manifold :=
        hrange₀ ▸ mem_range_self q
      have hq' : rc.boundary₀.toFun q' ∈ (manifoldModel (k + n + 1)).boundary P.manifold :=
        hrange₀ ▸ mem_range_self q'
      exact ⟨⟨_, hq⟩, ⟨_, hq'⟩, (hβ q hq).symm, (hβ q' hq').symm, h⟩
    · rintro ⟨p, p', rfl, rfl, h⟩
      obtain ⟨q, hq, rfl⟩ := hsurj₀ p
      obtain ⟨q', hq', rfl⟩ := hsurj₀ p'
      exact ⟨q, q', hβ q hq, hβ q' hq', h⟩
  refine ⟨M₁, hS, fun u => ?_⟩
  have hFc : Continuous fun x : D.Total => (G.map x.1).2 :=
    continuous_snd.comp (G.map.continuous.comp continuous_subtype_val)
  have hFf : FactorsThrough (⟨_, hFc⟩ : C(D.Total, Torus n)) D.proj := by
    intro x x' h
    rcases D.mk_eq_mk.1 h with rfl | ⟨q, q', t, h₁, h₂, h₃⟩
    · rfl
    change (G.map x.1).2 = (G.map x'.1).2
    rw [h₁, h₂]
    refine (congrArg Prod.snd (G.map_side q t)).trans
      (Eq.trans ?_ (congrArg Prod.snd (G.map_side q' t)).symm)
    exact (htorus _).symm.trans ((congrArg C.torus h₃).trans (htorus _))
  let F : C(D.Glued, Torus n) := D.isQuotientMap_mk.lift ⟨_, hFc⟩ hFf
  have hF (x : D.Total) : F (D.proj x) = (G.map x.1).2 :=
    DFunLike.congr_fun (D.isQuotientMap_mk.lift_comp ⟨_, hFc⟩ hFf) x
  let N : Fin 2 → ClosedOrientedManifold.{0} (k + n + 1) := fun i =>
    match i with
    | 0 => C.manifold
    | 1 => M₁
  let f : ∀ i, (N i).space ⟶ TopCat.of (Torus n) := fun i =>
    match i with
    | 0 => TopCat.ofHom C.torus
    | 1 => TopCat.ofHom (ContinuousMap.snd.comp hS.toFun)
  refine ⟨N, f, ?_, rfl, rfl⟩
  let ce : Fin 2 → ℤ := ![-(u : ℤ), (u : ℤ)]
  have hce : ∀ i, IsUnit (ce i) := Fin.forall_fin_two.2 ⟨u.isUnit.neg, u.isUnit⟩
  let cw : ∀ i, Chains ℤ (N i).space (k + n + 1) := fun i =>
    match i with
    | 0 => w
    | 1 => u'
  have hcw : ∀ i, boundary ℤ (k + n) (cw i) = 0 := fun i =>
    match i with
    | 0 => ((singularComplex ℤ C.manifold.space).mem_cycles_succ (k + n) w).1 hw
    | 1 => hu'0
  refine D.nonempty_topologicalFilling (m := k + n) (Y := TopCat.of (Torus n)) N
    (Homeomorph.refl _) (Homeomorph.refl _) ce hce cw hcw (fun i => ?_) ?_
    F f (fun x => ?_) fun x => ?_
  · match i with
    | 0 => exact hfund
    | 1 => exact LinearEquiv.apply_symm_apply _ _
  · change (-(u : ℤ)) • push ℤ D.lowerMap (k + n + 1) w +
      (u : ℤ) • push ℤ D.upperMap (k + n + 1) u' ∈ LinearMap.range (boundary ℤ (k + n + 1))
    rw [neg_smul, neg_add_eq_sub, ← smul_sub]
    exact Submodule.smul_mem _ _ hsum
  · change F (D.lowerMap x) = C.torus x
    obtain ⟨v, rfl⟩ := D.surjective_glue x
    rw [D.lowerMap_glue, hF]
    exact (congrArg Prod.snd (G.map_lower v)).trans (htorus v).symm
  · change F (D.upperMap x) = (hS.toFun x).2
    obtain ⟨v, rfl⟩ := D.isQuotientMap_mkUpper.surjective x
    rw [D.upperMap_mkUpper, hF, hS' v]
    exact congrArg Prod.snd (G.map_upper v)

end Novikov.WallSurgery.Tori
