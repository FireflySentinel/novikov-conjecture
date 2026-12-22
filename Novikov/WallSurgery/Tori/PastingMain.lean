module

public import Novikov.WallSurgery.Tori.PastingChain

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open _root_.Novikov.WallSurgery.Even (Cover Orientation IsOrientationChain IsFramingOrientation
  simplexCoord push_sub_mem_of_sum)
open _root_.Novikov.WallSurgery.Odd (detSign detSign_coe pointBoundaries)
open _root_.Novikov.LefschetzDuality (Collar intoParameter intoParameter_apply_zero
  intoParameter_one_of_lt intoParameter_zero intoParameter_one IsCollaredManifold)
open scoped Manifold ContDiff

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.boundarySet_eq_faces (c : Cobordism y y') (m : c.Marking)
    (p : c.data.2.manifold) (hp : p ∈ c.boundarySet) :
    p ∈ range m.lower ∨ p ∈ range m.upper := by
  have h1 := c.data.2.norm_map p hp
  rcases le_total (((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 0 with h | h
  · rw [m.range_lower]
    exact Or.inl ⟨hp, h1, h⟩
  · rw [m.range_upper]
    exact Or.inr ⟨hp, h1, h⟩

theorem Cobordism.Marking.lower_mem_boundary {c : Cobordism y y'} (m : c.Marking)
    (q : y.manifold) : m.lower q ∈ c.boundarySet :=
  (show m.lower q ∈ lowerFace c.data.2 from m.range_lower ▸ mem_range_self q).1

theorem Cobordism.Marking.upper_mem_boundary {c : Cobordism y y'} (m : c.Marking)
    (q : y'.manifold) : m.upper q ∈ c.boundarySet :=
  (show m.upper q ∈ upperFace c.data.2 from m.range_upper ▸ mem_range_self q).1

theorem Cobordism.PastedSide.incl_notMem_boundary {a b : StructureRep k n} {c : Cobordism a b}
    {d : Cobordism y y''} (S : c.PastedSide d) (w : c.data.2.manifold) (hw : w ∉ c.boundarySet) :
    S.incl w ∉ d.boundarySet := fun h =>
  hw ((_root_.Novikov.WallSurgery.Realization.mem_boundary_iff_of_isLocalDiffeomorphAt
    (S.isLocalDiffeomorphAt_incl w hw)).1 h)

theorem Cobordism.PastedSide.local_degree {a b : StructureRep k n} {c : Cobordism a b}
    {d : Cobordism y y''} (S : c.PastedSide d) (hi : Injective S.incl)
    (oc : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) c.data.2.map)
    (lc : Chains ℤ (Cover (targetCover (k + 1) n) c.data.2.map) (k + n + 1))
    (hlc : IsOrientationChain (manifoldModel (k + 1 + n)) oc (dimensionCongr k n) lc)
    (hbc : boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map)
      (k + n + 1) lc) ∈ supportedIn ℤ c.boundarySet (k + n))
    (od : Orientation (manifoldModel (k + 1 + n)) (1 : FreeAbelian n →* ℤˣ)
      (targetCover (k + 1) n) d.data.2.map)
    (ld : Chains ℤ (Cover (targetCover (k + 1) n) d.data.2.map) (k + n + 1))
    (hld : IsOrientationChain (manifoldModel (k + 1 + n)) od (dimensionCongr k n) ld)
    (hbd : boundary ℤ (k + n) (push ℤ (Cover.base (targetCover (k + 1) n) d.data.2.map)
      (k + n + 1) ld) ∈ supportedIn ℤ d.boundarySet (k + n))
    (δ : ℤˣ) (hδ : ∀ w ∉ c.boundarySet, ∀ x : Cover (targetCover (k + 1) n) c.data.2.map,
      x.1.1 = w → ∀ x' : Cover (targetCover (k + 1) n) d.data.2.map, x'.1.1 = S.incl w →
        od.sign x' * detSign (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
          mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl w).det =
          δ * oc.sign x)
    (w : c.data.2.manifold) (hw : w ∉ c.boundarySet) :
    push ℤ (Cover.base (targetCover (k + 1) n) d.data.2.map) (k + n + 1) ld -
        (δ : ℤ) • push ℤ S.incl (k + n + 1)
          (push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) lc) ∈
      pointBoundaries (S.incl w) (k + n) := by
  have hw' : S.incl w ∉ d.boundarySet := S.incl_notMem_boundary w hw
  obtain ⟨x, hx⟩ := (_root_.Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base
    (targetCover (k + 1) n) c.data.2.map).surjective w
  obtain ⟨x', hx'⟩ := (_root_.Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base
    (targetCover (k + 1) n) d.data.2.map).surjective (S.incl w)
  have ex : x.1.1 = w := hx
  have ex' : x'.1.1 = S.incl w := hx'
  obtain ⟨μ, r, hr, hμ, hsub⟩ := c.exists_local_simplex hlc hbc x (ex.symm ▸ hw)
  obtain ⟨μ', r', hr', hμ', hsub'⟩ := d.exists_local_simplex hld hbd x' (ex'.symm ▸ hw')
  rw [ex] at hμ hsub
  rw [ex'] at hμ' hsub'
  have hint : (manifoldModel (k + 1 + n)).IsInteriorPoint w :=
    ((manifoldModel (k + 1 + n)).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
  have germ := generator_comp_sub_mem (m := k + n) (N := k + 1 + n) S.incl hi w hint
    (S.isLocalDiffeomorphAt_incl w hw) (dimensionCongr k n) μ hr hμ μ' hr' hμ'
  have pushed := _root_.Novikov.WallSurgery.Odd.push_mem_pointBoundaries S.incl
    (x := w) (y := S.incl w) (fun z hz => hi hz) hsub
  rw [map_sub, map_zsmul, push_generator] at pushed
  set σ := detSign (show (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) from
    mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) S.incl w).det with hσ
  have rel := hδ w hw x ex x' ex'
  have key : (od.sign x' : ℤ) = δ * oc.sign x * σ := by
    have h := congrArg (fun u : ℤˣ => ((u * σ : ℤˣ) : ℤ)) rel
    simp only [← hσ] at h
    rw [mul_assoc, Int.units_mul_self, mul_one] at h
    rw [h, Units.val_mul, Units.val_mul]
  set zc := push ℤ (Cover.base (targetCover (k + 1) n) c.data.2.map) (k + n + 1) lc with hzc
  set zd := push ℤ (Cover.base (targetCover (k + 1) n) d.data.2.map) (k + n + 1) ld with hzd
  have split : zd - (δ : ℤ) • push ℤ S.incl (k + n + 1) zc =
      (zd - (od.sign x' : ℤ) • generator μ') -
        (δ : ℤ) • (push ℤ S.incl (k + n + 1) zc -
          (oc.sign x : ℤ) • generator (S.incl.comp μ)) -
        ((δ : ℤ) * oc.sign x) • (generator (S.incl.comp μ) - (σ : ℤ) • generator μ') := by
    rw [key, smul_sub, smul_sub, smul_smul, smul_smul]
    abel
  rw [split]
  exact _root_.sub_mem (_root_.sub_mem hsub' (Submodule.smul_mem _ _ pushed))
    (Submodule.smul_mem _ _ germ)

theorem Cobordism.Pasting.exists_fundamentalChain_sum (h : 5 ≤ k + n) {c : Cobordism y y'}
    {c' : Cobordism y' y''} {d : Cobordism y y''} {m : c.Marking} {m' : c'.Marking}
    {md : d.Marking} (P : Cobordism.Pasting m m' md) :
    ∃ z z' zd, c.IsFundamentalChain z ∧ c'.IsFundamentalChain z' ∧ d.IsFundamentalChain zd ∧
      zd - (push ℤ P.left.incl (k + n + 1) z + push ℤ P.right.incl (k + n + 1) z') ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ (d.boundarySet ∪ P.left.incl '' c.boundarySet) (k + n + 1) := by
  obtain ⟨z, hz⟩ := c.exists_isFundamentalChain_any h
  obtain ⟨z', hz'⟩ := c'.exists_isFundamentalChain_any h
  obtain ⟨zd, hzd⟩ := d.exists_isFundamentalChain_any h
  refine ⟨z, z', zd, hz, hz', hzd, ?_⟩
  obtain ⟨o, l, hfo, hl, hzl, hzb, hzp⟩ := hz
  obtain ⟨o', l', hfo', hl', hzl', hzb', hzp'⟩ := hz'
  obtain ⟨od, ld, hfod, hld, hzld, hzdb, hzdp⟩ := hzd
  obtain ⟨δL, hδL⟩ := P.left.exists_orientation_unit o hfo od hfod
  obtain ⟨δR, hδR⟩ := P.right.exists_orientation_unit o' hfo' od hfod
  set L := P.left.incl with hL
  set R := P.right.incl with hR
  set A : Set d.data.2.manifold := d.boundarySet ∪ L '' c.boundarySet with hA
  have dclosed : IsClosed d.boundarySet :=
    (manifoldModel (k + 1 + n)).isClosed_boundary (M := d.data.2.manifold) (n := ∞) (by simp)
  have cclosed : IsClosed c.boundarySet :=
    (manifoldModel (k + 1 + n)).isClosed_boundary (M := c.data.2.manifold) (n := ∞) (by simp)
  have c'closed : IsClosed c'.boundarySet :=
    (manifoldModel (k + 1 + n)).isClosed_boundary (M := c'.data.2.manifold) (n := ∞) (by simp)
  have Aclosed : IsClosed A := dclosed.union (cclosed.isCompact.image L.continuous).isClosed
  have RB : ∀ p ∈ c'.boundarySet, R p ∈ A := by
    intro p hp
    rcases c'.boundarySet_eq_faces m' p hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine Or.inr ⟨m.upper q, m.upper_mem_boundary q, ?_⟩
      exact (P.eq_iff _ _).2 ⟨q, rfl, rfl⟩
    · refine Or.inl ?_
      change P.right.incl (m'.upper q) ∈ d.boundarySet
      rw [← P.upper_eq]
      exact md.upper_mem_boundary q
  have LA : ∀ w ∉ c.boundarySet, L w ∉ A := by
    intro w hw ha
    rcases ha with ha | ⟨p, hp, e⟩
    · exact P.left.incl_notMem_boundary w hw ha
    · exact hw (P.injective_left e ▸ hp)
  have LR : ∀ w p, L w = R p → w ∈ c.boundarySet ∧ p ∈ c'.boundarySet := by
    intro w p e
    obtain ⟨q, rfl, rfl⟩ := (P.eq_iff _ _).1 e
    exact ⟨m.upper_mem_boundary q, m'.lower_mem_boundary q⟩
  have RA : ∀ w ∉ c'.boundarySet, R w ∉ A := by
    intro w hw ha
    rcases ha with ha | ⟨p, -, e⟩
    · exact P.right.incl_notMem_boundary w hw ha
    · exact hw (LR p w e).2
  set e := zd - ((δL : ℤ) • push ℤ L (k + n + 1) z + (δR : ℤ) • push ℤ R (k + n + 1) z') with he
  have suppL : ∀ (B : Set d.data.2.manifold) (N : ℕ) (a : Chains ℤ c.data.2.manifold N)
      (S : Set c.data.2.manifold), a ∈ supportedIn ℤ S N → MapsTo L S B →
      push ℤ L N a ∈ supportedIn ℤ B N := fun B N a S ha m => push_supportedIn ℤ L m N ha
  have suppR : ∀ (B : Set d.data.2.manifold) (N : ℕ) (a : Chains ℤ c'.data.2.manifold N)
      (S : Set c'.data.2.manifold), a ∈ supportedIn ℤ S N → MapsTo R S B →
      push ℤ R N a ∈ supportedIn ℤ B N := fun B N a S ha m => push_supportedIn ℤ R m N ha
  have be : boundary ℤ (k + n) e ∈ supportedIn ℤ A (k + n) := by
    rw [he, map_sub, map_add, map_zsmul, map_zsmul, ← push_boundary, ← push_boundary]
    refine _root_.sub_mem ((mem_supportedIn _).2
      (((mem_supportedIn _).1 hzdb).trans subset_union_left))
      (add_mem (Submodule.smul_mem _ _ (suppL A _ _ _ hzb fun p hp => Or.inr ⟨p, hp, rfl⟩))
        (Submodule.smul_mem _ _ (suppR A _ _ _ hzb' fun p hp => RB p hp)))
  have loc : ∀ x ∉ A, e ∈ pointBoundaries x (k + n) := by
    intro x hx
    rcases (P.range_union.symm ▸ mem_univ x : x ∈ range L ∪ range R) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · have hw : w ∉ c.boundarySet := fun h => hx (Or.inr ⟨w, h, rfl⟩)
      have main := P.left.local_degree P.injective_left o l hl (hzl ▸ hzb) od ld hld
        (hzld ▸ hzdb) δL hδL w hw
      rw [← hzl, ← hzld] at main
      have other : push ℤ R (k + n + 1) z' ∈
          supportedIn ℤ ({L w}ᶜ : Set d.data.2.manifold) (k + n + 1) :=
        suppR _ _ _ univ (mem_supportedIn_univ z') fun p _ h => hw (LR w p (h : R p = L w).symm).1
      have split : e = (zd - (δL : ℤ) • push ℤ L (k + n + 1) z) -
          (δR : ℤ) • push ℤ R (k + n + 1) z' := by
        rw [he]
        abel
      rw [split]
      exact _root_.sub_mem main (Submodule.smul_mem _ _ (Submodule.mem_sup_right other))
    · have hw : w ∉ c'.boundarySet := fun h => hx (RB w h)
      have main := P.right.local_degree P.injective_right o' l' hl' (hzl' ▸ hzb') od
        ld hld (hzld ▸ hzdb) δR hδR w hw
      rw [← hzl', ← hzld] at main
      have other : push ℤ L (k + n + 1) z ∈
          supportedIn ℤ ({R w}ᶜ : Set d.data.2.manifold) (k + n + 1) :=
        suppL _ _ _ univ (mem_supportedIn_univ z) fun p _ h => hw (LR p w h).2
      have split : e = (zd - (δR : ℤ) • push ℤ R (k + n + 1) z') -
          (δL : ℤ) • push ℤ L (k + n + 1) z := by
        rw [he]
        abel
      rw [split]
      exact _root_.sub_mem main (Submodule.smul_mem _ _ (Submodule.mem_sup_right other))
  have eA : e ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔ supportedIn ℤ A (k + n + 1) := by
    obtain ⟨⟨Cc⟩, -⟩ := (isCollaredManifold_boundary_of_eq
      (by omega : k + 1 + n = k + n + 1) c.data.2.manifold).exists_collar
    obtain ⟨⟨Cc'⟩, -⟩ := (isCollaredManifold_boundary_of_eq
      (by omega : k + 1 + n = k + n + 1) c'.data.2.manifold).exists_collar
    set φ := intoParameter with hφ
    have Dc := Cc.continuous_deform φ intoParameter_one
    have Dc' := Cc'.continuous_deform φ intoParameter_one
    have fix : ∀ t, ∀ p ∈ c.boundarySet, Cc.deform φ (t, p) = p := by
      intro t p hp
      have e1 : p = Cc.map (⟨p, hp⟩, 0) := (Cc.zero ⟨p, hp⟩).symm
      conv_lhs => rw [e1, Cc.deform_map, intoParameter_apply_zero]
      exact Cc.zero ⟨p, hp⟩
    have fix' : ∀ t, ∀ p ∈ c'.boundarySet, Cc'.deform φ (t, p) = p := by
      intro t p hp
      have e1 : p = Cc'.map (⟨p, hp⟩, 0) := (Cc'.zero ⟨p, hp⟩).symm
      conv_lhs => rw [e1, Cc'.deform_map, intoParameter_apply_zero]
      exact Cc'.zero ⟨p, hp⟩
    have zero_of : ∀ {X : Type} [TopologicalSpace X] {B : Set X}
        (C : _root_.Novikov.LefschetzDuality.Collar B) (p : X), C.deform φ (0, p) = p := by
      intro X _ B C p
      by_cases hp : p ∈ range C.map
      · obtain ⟨q, rfl⟩ := hp
        rw [C.deform_map, hφ, intoParameter_zero]
      · exact C.deform_of_not φ 0 hp
    let eL : c.data.2.manifold ≃ₜ range L :=
      (L.continuous.isClosedEmbedding P.injective_left).isEmbedding.toHomeomorph
    let eR : c'.data.2.manifold ≃ₜ range R :=
      (R.continuous.isClosedEmbedding P.injective_right).isEmbedding.toHomeomorph
    have Lc : IsClosed (range L) := (isCompact_range L.continuous).isClosed
    have Rc : IsClosed (range R) := (isCompact_range R.continuous).isClosed
    let a₁ : C((Prod.snd ⁻¹' range L : Set (unitInterval × d.data.2.manifold)),
        d.data.2.manifold) :=
      ⟨fun p => L (Cc.deform φ (p.1.1, eL.symm ⟨p.1.2, p.2⟩)),
        L.continuous.comp (Dc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (eL.symm.continuous.comp ((continuous_snd.comp
            continuous_subtype_val).subtype_mk _))))⟩
    let a₂ : C((Prod.snd ⁻¹' range R : Set (unitInterval × d.data.2.manifold)),
        d.data.2.manifold) :=
      ⟨fun p => R (Cc'.deform φ (p.1.1, eR.symm ⟨p.1.2, p.2⟩)),
        R.continuous.comp (Dc'.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (eR.symm.continuous.comp ((continuous_snd.comp
            continuous_subtype_val).subtype_mk _))))⟩
    have eLs : ∀ p (h : L p ∈ range L), eL.symm ⟨L p, h⟩ = p := fun p _ =>
      eL.symm_apply_apply p
    have eRs : ∀ p (h : R p ∈ range R), eR.symm ⟨R p, h⟩ = p := fun p _ =>
      eR.symm_apply_apply p
    have agree : ∀ q (h₁ : q ∈ (Prod.snd ⁻¹' range L : Set (unitInterval × d.data.2.manifold)))
        (h₂ : q ∈ (Prod.snd ⁻¹' range R : Set (unitInterval × d.data.2.manifold))),
        a₁ ⟨q, h₁⟩ = a₂ ⟨q, h₂⟩ := by
      rintro ⟨t, x⟩ ⟨p, hp⟩ ⟨p', hp'⟩
      change L p = x at hp
      change R p' = x at hp'
      subst hp
      obtain ⟨hb, hb'⟩ := LR p p' hp'.symm
      change L (Cc.deform φ (t, eL.symm ⟨L p, _⟩)) = R (Cc'.deform φ (t, eR.symm ⟨L p, _⟩))
      have e2 : eR.symm ⟨L p, ⟨p', hp'⟩⟩ = p' := by
        have : (⟨L p, ⟨p', hp'⟩⟩ : range R) = ⟨R p', mem_range_self _⟩ := Subtype.ext hp'.symm
        rw [this]
        exact eR.symm_apply_apply p'
      rw [eLs, e2, fix t p hb, fix' t p' hb', hp']
    obtain ⟨D, D₁, D₂⟩ := exists_glue_closed
      (Prod.snd ⁻¹' range L : Set (unitInterval × d.data.2.manifold)) (Prod.snd ⁻¹' range R)
      (Lc.preimage continuous_snd) (Rc.preimage continuous_snd)
      (by rw [← preimage_union, P.range_union, preimage_univ]) a₁ a₂ agree
    have DL : ∀ t p, D (t, L p) = L (Cc.deform φ (t, p)) := fun t p => by
      rw [D₁ (t, L p) (mem_range_self p)]
      change L (Cc.deform φ (t, eL.symm ⟨L p, _⟩)) = _
      rw [eLs]
    have DR : ∀ t p, D (t, R p) = R (Cc'.deform φ (t, p)) := fun t p => by
      rw [D₂ (t, R p) (mem_range_self p)]
      change R (Cc'.deform φ (t, eR.symm ⟨R p, _⟩)) = _
      rw [eRs]
    have D0 : ∀ x, D (0, x) = x := fun x => by
      rcases (P.range_union.symm ▸ mem_univ x : x ∈ range L ∪ range R) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [DL, zero_of]
      · rw [DR, zero_of]
    have AL : ∀ p, L p ∈ A → p ∈ c.boundarySet := fun p hp => by
      by_contra h
      exact LA p h hp
    have AR : ∀ p, R p ∈ A → p ∈ c'.boundarySet := fun p hp => by
      by_contra h
      exact RA p h hp
    have DA : ∀ t, ∀ a ∈ A, D (t, a) ∈ A := fun t a ha => by
      rcases (P.range_union.symm ▸ mem_univ a : a ∈ range L ∪ range R) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rwa [DL, fix t p (AL p ha)]
      · rwa [DR, fix' t p (AR p ha)]
    set N : Set d.data.2.manifold :=
      (L '' (Cc.below (1 / 4))ᶜ ∪ R '' (Cc'.below (1 / 4))ᶜ)ᶜ with hN
    have No : IsOpen N := by
      refine (IsClosed.union ?_ ?_).isOpen_compl
      · exact ((Cc.isOpen_below (by norm_num)).isClosed_compl.isCompact.image L.continuous).isClosed
      · exact ((Cc'.isOpen_below (by norm_num)).isClosed_compl.isCompact.image
          R.continuous).isClosed
    have AN : A ⊆ N := by
      intro a ha h
      rcases h with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact hp (Cc.subset_below (by norm_num) (AL p ha))
      · exact hp (Cc'.subset_below (by norm_num) (AR p ha))
    have D1 : ∀ x ∈ N, D (1, x) ∈ A := fun x hx => by
      rcases (P.range_union.symm ▸ mem_univ x : x ∈ range L ∪ range R) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · have hp : p ∈ Cc.below (1 / 4) := by
          by_contra h
          exact hx (Or.inl ⟨p, h, rfl⟩)
        obtain ⟨⟨b, s⟩, hs, rfl⟩ := hp
        rw [DL, Cc.deform_map, hφ, intoParameter_one_of_lt hs, Cc.zero]
        exact Or.inr ⟨b.1, b.2, rfl⟩
      · have hp : p ∈ Cc'.below (1 / 4) := by
          by_contra h
          exact hx (Or.inr ⟨p, h, rfl⟩)
        obtain ⟨⟨b, s⟩, hs, rfl⟩ := hp
        rw [DR, Cc'.deform_map, hφ, intoParameter_one_of_lt hs, Cc'.zero]
        exact RB b.1 b.2
    have charts : Nonempty (ChartedSpace (Fin (k + n + 1) → ℝ) (Aᶜ : Set d.data.2.manifold)) := by
      obtain ⟨cI⟩ := (isCollaredManifold_boundary_of_eq
        (by omega : k + 1 + n = k + n + 1) d.data.2.manifold).interiorCharts
      let W : Opens (d.boundarySetᶜ : Set d.data.2.manifold) :=
        ⟨{x | x.1 ∉ A}, Aclosed.isOpen_compl.preimage continuous_subtype_val⟩
      let eW : (Aᶜ : Set d.data.2.manifold) ≃ₜ W :=
        { toFun := fun x => ⟨⟨x.1, fun h => x.2 (Or.inl h)⟩, x.2⟩
          invFun := fun x => ⟨x.1.1, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
          continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
      let : ChartedSpace W (Aᶜ : Set d.data.2.manifold) :=
        eW.toOpenPartialHomeomorph.singletonChartedSpace rfl
      exact ⟨ChartedSpace.comp (Fin (k + n + 1) → ℝ) W (Aᶜ : Set d.data.2.manifold)⟩
    obtain ⟨charts⟩ := charts
    exact mem_range_sup_of_local (m := k + n) A N Aclosed No AN D D0 DA D1 e be loc
  have htopology : CompactSpace A := isCompact_iff_compactSpace.1 Aclosed.isCompact
  obtain ⟨m0, hm0⟩ : ∃ m0, k + n = m0 + 1 := ⟨k + n - 1, by omega⟩
  have face : (δL : ℤ) = 1 ∧ (δR : ℤ) = 1 := by
    set bT : Set (Target (k + 1) n) := (targetBoundary (k + 1) n : Set (Target (k + 1) n)) with hbT
    have htm : k + 1 + n = k + n + 1 := by omega
    have htN : 1 ≤ k + n := by omega
    have hcol : IsCollaredManifold (k + n) bT := isCollaredManifold_targetBoundary htm
    obtain ⟨z₀, hz₀⟩ := exists_isFundamentalChain_target htm htN
    obtain ⟨bY, hbY, hgen⟩ := exists_boundary_fundamentalChain hcol hz₀
    have : CompactSpace bT :=
      isCompact_iff_compactSpace.1 (targetBoundary (k + 1) n).closed.isCompact
    have nbT : Nonempty bT := by
      obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (k + 1))) zero_le_one
      exact ⟨⟨(⟨v, mem_closedBall_zero_iff.2 hv.le⟩, 0), hv⟩⟩
    obtain ⟨ε, hε1, hε⟩ := exists_sign_sub_push_target htm htN
      (isPoincarePair_targetChain (j := k + 1) (n := n) (N := k + n) (by omega) (by omega)) hcol hz₀
      (ContinuousMap.id _) (ContinuousMap.HomotopyEquiv.refl bT) fun _ => rfl
    rw [push_id] at hε
    set T := push ℤ (targetCover (k + 1) n).proj (k + n + 1) (targetChain (k + 1) n (k + n))
      with hT
    set incl : C(bT, Target (k + 1) n) := Chains.inclusion bT with hincl
    have inj : ∀ i, Injective (push ℤ incl i) := fun i =>
      injective_push ℤ incl Subtype.val_injective i
    have lift : ∀ (i : ℕ) (a : Chains ℤ (Target (k + 1) n) i), a ∈ supportedIn ℤ bT i →
        ∃ a' : Chains ℤ bT i, push ℤ incl i a' = a := by
      intro i a ha
      obtain ⟨a', -, e1⟩ : a ∈ (supportedIn ℤ (univ : Set bT) i).map (push ℤ incl i) := by
        rw [map_supportedIn ℤ incl _root_.Topology.IsInducing.subtypeVal, image_univ,
          show range incl = bT from Subtype.range_val]
        exact ha
      exact ⟨a', e1⟩
    have bnd : ∀ (w : Chains ℤ (Target (k + 1) n) (k + n + 1)),
        w - T ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔ supportedIn ℤ bT (k + n + 1) →
        ∃ s : Chains ℤ (Target (k + 1) n) (k + n + 1), s ∈ supportedIn ℤ bT (k + n + 1) ∧
          boundary ℤ (k + n) w - boundary ℤ (k + n) T = boundary ℤ (k + n) s := by
      intro w hw
      obtain ⟨_, ⟨a, rfl⟩, s, hs, es⟩ := Submodule.mem_sup.1 hw
      refine ⟨s, hs, ?_⟩
      have h := congrArg (boundary ℤ (k + n)) es
      rw [map_add, map_sub, show boundary ℤ (k + n) (boundary ℤ (k + n + 1) a) = 0 from
        (singularComplex ℤ (Target (k + 1) n)).d_sq (k + n) a, zero_add] at h
      exact h.symm
    have Tsupp : boundary ℤ (k + n) T ∈ supportedIn ℤ bT (k + n) := by
      obtain ⟨s, hs, es⟩ := bnd _ hzdp
      have h1 : boundary ℤ (k + n) (push ℤ d.data.2.map (k + n + 1) zd) ∈
          supportedIn ℤ bT (k + n) := by
        rw [← push_boundary]
        exact push_supportedIn ℤ d.data.2.map (fun p hp => d.data.2.norm_map p hp) _ hzdb
      have h2 : boundary ℤ (k + n) s ∈ supportedIn ℤ bT (k + n) :=
        (supportedComplex ℤ bT).d_mem hs
      have e1 : boundary ℤ (k + n) T =
          boundary ℤ (k + n) (push ℤ d.data.2.map (k + n + 1) zd) - boundary ℤ (k + n) s := by
        rw [← es]
        abel
      rw [e1]
      exact _root_.sub_mem h1 h2
    obtain ⟨β, hβ⟩ := lift _ _ Tsupp
    have side : ∀ {a b : StructureRep k n} (c₀ : Cobordism a b)
        (z₁ : Chains ℤ c₀.data.2.manifold (k + n + 1)),
        boundary ℤ (k + n) z₁ ∈ supportedIn ℤ c₀.boundarySet (k + n) →
        push ℤ c₀.data.2.map (k + n + 1) z₁ - T ∈
          LinearMap.range (boundary ℤ (k + n + 1)) ⊔ supportedIn ℤ bT (k + n + 1) →
        ∀ (cS : C(c₀.boundarySet, bT)), (∀ p, (cS p).1 = c₀.data.2.map p.1) →
        ∃ ζ : Chains ℤ c₀.boundarySet (k + n),
          push ℤ (Chains.inclusion c₀.boundarySet) (k + n) ζ = boundary ℤ (k + n) z₁ ∧
            push ℤ cS (k + n) ζ - β ∈ LinearMap.range (boundary ℤ (k + n) (X := bT)) := by
      intro a b c₀ z₁ hb hp cS hcS
      obtain ⟨ζ, -, hζ⟩ : boundary ℤ (k + n) z₁ ∈
          (supportedIn ℤ (univ : Set c₀.boundarySet) (k + n)).map
            (push ℤ (Chains.inclusion c₀.boundarySet) (k + n)) := by
        rw [map_supportedIn ℤ (Chains.inclusion c₀.boundarySet)
          _root_.Topology.IsInducing.subtypeVal, image_univ,
          show range (Chains.inclusion c₀.boundarySet) = c₀.boundarySet from Subtype.range_val]
        exact hb
      refine ⟨ζ, hζ, ?_⟩
      obtain ⟨s, hs, es⟩ := bnd _ hp
      obtain ⟨s', hs'⟩ := lift _ s hs
      refine ⟨s', inj (k + n) ?_⟩
      have comm : incl.comp cS = c₀.data.2.map.comp (Chains.inclusion c₀.boundarySet) :=
        ContinuousMap.ext fun p => hcS p
      rw [push_boundary, hs', map_sub, push_comp, comm, ← push_comp, hζ, hβ, push_boundary, ← es]
    have bdd : IsCompact (univ : Set bT) := isCompact_univ
    have εbY : ε • bY - β ∈ LinearMap.range (boundary ℤ (k + n) (X := bT)) := by
      obtain ⟨_, ⟨a, rfl⟩, s, hs, es⟩ := Submodule.mem_sup.1 hε
      obtain ⟨s', hs'⟩ := lift _ s hs
      refine ⟨s', inj (k + n) ?_⟩
      have h := congrArg (boundary ℤ (k + n)) es
      rw [map_add, map_sub, map_zsmul, show boundary ℤ (k + n)
        (boundary ℤ (k + n + 1) a) = 0 from
          (singularComplex ℤ (Target (k + 1) n)).d_sq (k + n) a, zero_add, hbY] at h
      rw [push_boundary, hs', h, map_sub, map_zsmul, hβ]
    have Adb : ∀ p ∈ d.boundarySet, p ∈ A := fun p hp => Or.inl hp
    let jd : C(d.boundarySet, A) :=
      ⟨fun p => ⟨p.1, Adb p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩
    let lb : C(c.boundarySet, A) :=
      ⟨fun p => ⟨L p.1, Or.inr ⟨p.1, p.2, rfl⟩⟩,
        (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let rb : C(c'.boundarySet, A) :=
      ⟨fun p => ⟨R p.1, RB p.1 p.2⟩, (R.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let dS : C(d.boundarySet, bT) :=
      ⟨fun p => ⟨d.data.2.map p.1, d.data.2.norm_map p.1 p.2⟩,
        (d.data.2.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let cS : C(c.boundarySet, bT) :=
      ⟨fun p => ⟨c.data.2.map p.1, c.data.2.norm_map p.1 p.2⟩,
        (c.data.2.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let c'S : C(c'.boundarySet, bT) :=
      ⟨fun p => ⟨c'.data.2.map p.1, c'.data.2.norm_map p.1 p.2⟩,
        (c'.data.2.map.continuous.comp continuous_subtype_val).subtype_mk _⟩
    obtain ⟨ζd, hζd, hβd⟩ := side d zd hzdb hzdp dS fun _ => rfl
    obtain ⟨ζ, hζ, hβc⟩ := side c z hzb hzp cS fun _ => rfl
    obtain ⟨ζ', hζ', hβc'⟩ := side c' z' hzb' hzp' c'S fun _ => rfl
    have cyc : ∀ {a b : StructureRep k n} (c₀ : Cobordism a b)
        (z₁ : Chains ℤ c₀.data.2.manifold (k + n + 1))
        (ζ₁ : Chains ℤ c₀.boundarySet (k + n)),
        push ℤ (Chains.inclusion c₀.boundarySet) (k + n) ζ₁ = boundary ℤ (k + n) z₁ →
        ∀ (j : ℕ) (hj : k + n = j + 1), boundary ℤ j (hj ▸ ζ₁) = 0 := by
      intro a b c₀ z₁ ζ₁ h j hj
      have key : ∀ (N : ℕ) (hN : N = j + 1) (w : Chains ℤ c₀.data.2.manifold (N + 1))
          (ζ₂ : Chains ℤ c₀.boundarySet N),
          push ℤ (Chains.inclusion c₀.boundarySet) N ζ₂ = boundary ℤ N w →
          boundary ℤ j (hN ▸ ζ₂) = 0 := by
        intro N hN w ζ₂ e2
        subst hN
        refine injective_push ℤ (Chains.inclusion c₀.boundarySet) Subtype.val_injective j ?_
        rw [push_boundary, e2, map_zero]
        exact (singularComplex ℤ c₀.data.2.manifold).d_sq j w
      exact key (k + n) hj z₁ ζ₁ h
    obtain ⟨α₀, hα₀⟩ : ∃ α : Chains ℤ A (k + n + 1),
        boundary ℤ (k + n) e = boundary ℤ (k + n)
          (push ℤ (Chains.inclusion A) (k + n + 1) α) := by
      obtain ⟨_, ⟨w, rfl⟩, a, ha, ea⟩ := Submodule.mem_sup.1 eA
      obtain ⟨α, -, hα⟩ : a ∈ (supportedIn ℤ (univ : Set A) (k + n + 1)).map
          (push ℤ (Chains.inclusion A) (k + n + 1)) := by
        rw [map_supportedIn ℤ (Chains.inclusion A) _root_.Topology.IsInducing.subtypeVal,
          image_univ, show range (Chains.inclusion A) = A from Subtype.range_val]
        exact ha
      refine ⟨α, ?_⟩
      rw [hα, ← ea, map_add, show boundary ℤ (k + n) (boundary ℤ (k + n + 1) w) = 0 from
        (singularComplex ℤ d.data.2.manifold).d_sq (k + n) w, zero_add]
    have identity : push ℤ jd (k + n) ζd - (δL : ℤ) • push ℤ lb (k + n) ζ -
        (δR : ℤ) • push ℤ rb (k + n) ζ' = boundary ℤ (k + n) α₀ := by
      refine injective_push ℤ (Chains.inclusion A) Subtype.val_injective (k + n) ?_
      have e₁ : (Chains.inclusion A).comp jd = Chains.inclusion d.boundarySet :=
        ContinuousMap.ext fun _ => rfl
      have e₂ : (Chains.inclusion A).comp lb = L.comp (Chains.inclusion c.boundarySet) :=
        ContinuousMap.ext fun _ => rfl
      have e₃ : (Chains.inclusion A).comp rb = R.comp (Chains.inclusion c'.boundarySet) :=
        ContinuousMap.ext fun _ => rfl
      rw [map_sub, map_sub, map_zsmul, map_zsmul, push_comp, push_comp, push_comp, e₁, e₂, e₃,
        ← push_comp ℤ (Chains.inclusion c.boundarySet) L,
        ← push_comp ℤ (Chains.inclusion c'.boundarySet) R, hζd, hζ, hζ', push_boundary,
        push_boundary, push_boundary, ← hα₀, he, map_sub, map_add, map_zsmul, map_zsmul]
      abel
    have lowerD : ∀ q, d.data.2.map (L (m.lower q)) = c.data.2.map (m.lower q) := fun q => by
      have h1 := md.map_lower q
      have h2 := m.map_lower q
      rw [show L (m.lower q) = md.lower q from (P.lower_eq q).symm]
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)
    have upperD : ∀ q, d.data.2.map (R (m'.upper q)) = c'.data.2.map (m'.upper q) := fun q => by
      have h1 := md.map_upper q
      have h2 := m'.map_upper q
      rw [show R (m'.upper q) = md.upper q from (P.upper_eq q).symm]
      exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (h1.2.trans h2.2.symm)
    set Fl : Set d.data.2.manifold := lowerFace d.data.2 with hFl
    set Fu : Set d.data.2.manifold := upperFace d.data.2 with hFu
    have Flc : IsClosed Fl := by
      rw [hFl, ← md.range_lower]
      exact (isCompact_range md.isSmoothEmbedding_lower.isEmbedding.continuous).isClosed
    have Fuc : IsClosed Fu := by
      rw [hFu, ← md.range_upper]
      exact (isCompact_range md.isSmoothEmbedding_upper.isEmbedding.continuous).isClosed
    have Ic : IsClosed (L '' range m.upper) :=
      ((isCompact_range m.isSmoothEmbedding_upper.isEmbedding.continuous).image
        L.continuous).isClosed
    have Jc : IsClosed (R '' range m'.lower) :=
      ((isCompact_range m'.isSmoothEmbedding_lower.isEmbedding.continuous).image
        R.continuous).isClosed
    have faces : ∀ p ∈ d.boundarySet, p ∈ Fl ∨ p ∈ Fu := fun p hp => by
      rcases d.boundarySet_eq_faces md p hp with h | h
      · exact Or.inl (md.range_lower.subset h)
      · exact Or.inr (md.range_upper.subset h)
    have Asplit : ∀ a ∈ A, a ∈ d.boundarySet ∨ a ∈ L '' range m.upper ∨ a ∈ Fl := by
      rintro a (ha | ⟨p, hp, rfl⟩)
      · exact Or.inl ha
      · rcases c.boundarySet_eq_faces m p hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · refine Or.inr (Or.inr ?_)
          rw [hFl, ← md.range_lower]
          exact ⟨q, P.lower_eq q⟩
        · exact Or.inr (Or.inl ⟨_, mem_range_self q, rfl⟩)
    have Asplit' : ∀ a ∈ A, a ∈ d.boundarySet ∨ a ∈ R '' range m'.lower := by
      rintro a (ha | ⟨p, hp, rfl⟩)
      · exact Or.inl ha
      · rcases c.boundarySet_eq_faces m p hp with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · refine Or.inl ?_
          rw [show L (m.lower q) = md.lower q from (P.lower_eq q).symm]
          exact md.lower_mem_boundary q
        · refine Or.inr ⟨_, mem_range_self q, ?_⟩
          exact ((P.eq_iff _ _).2 ⟨q, rfl, rfl⟩).symm
    have corner : ∀ a, a ∈ Fl → a ∈ Fu →
        ((d.data.2.map a).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0 :=
      fun a h₁ h₂ => le_antisymm h₁.2.2 h₂.2.2
    have finish : ∀ (εc : ℝ) (hεc : εc * εc = 1) (F G : Set d.data.2.manifold),
        IsClosed F → IsClosed G → (∀ a ∈ A, a ∈ F ∨ a ∈ G) → F ⊆ A → G ⊆ A →
        (∀ a ∈ F, a ∈ d.boundarySet) →
        (∀ a ∈ F, a ∈ G →
          ((d.data.2.map a).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k) = 0) →
        ∀ {a b a' b' : StructureRep k n} (c₁ : Cobordism a b) (c₂ : Cobordism a' b')
          (l₁ : C(c₁.boundarySet, A)) (l₂ : C(c₂.boundarySet, A))
          (S₁ : C(c₁.boundarySet, bT)) (ζ₁ : Chains ℤ c₁.boundarySet (k + n))
          (ζ₂ : Chains ℤ c₂.boundarySet (k + n)) (δ₁ δ₂ : ℤ)
          (P₁ Q₁ : Set c₁.boundarySet), IsClosed P₁ → IsClosed Q₁ → P₁ ∪ Q₁ = univ →
          (∀ p ∈ P₁, (l₁ p).1 ∈ F ∧ d.data.2.map (l₁ p).1 = c₁.data.2.map p.1) →
          (∀ p ∈ Q₁, (l₁ p).1 ∈ G ∧ S₁ p ∈ boundaryCap k n εc) →
          (∀ p, (S₁ p).1 = c₁.data.2.map p.1) →
          (∀ p : c₁.boundarySet, (d.data.2.map (l₁ p).1).2 = (c₁.data.2.map p.1).2) →
          (∀ p, (l₂ p).1 ∈ G) →
          (∀ p : d.boundarySet, p.1 ∈ F ∨ (p.1 ∈ G ∧ dS p ∈ boundaryCap k n εc)) →
          (∀ (j : ℕ) (hj : k + n = j + 1), boundary ℤ j (hj ▸ ζd) = 0) →
          (∀ (j : ℕ) (hj : k + n = j + 1), boundary ℤ j (hj ▸ ζ₁) = 0) →
          push ℤ jd (k + n) ζd - δ₁ • push ℤ l₁ (k + n) ζ₁ - δ₂ • push ℤ l₂ (k + n) ζ₂ =
            boundary ℤ (k + n) α₀ →
          push ℤ S₁ (k + n) ζ₁ - β ∈ LinearMap.range (boundary ℤ (k + n) (X := bT)) →
          δ₁ = 1 := by
      intro εc hεc F G hF hG cover hFA hGA hFd hcorner a b a' b' c₁ c₂ l₁ l₂ S₁ ζ₁ ζ₂ δ₁ δ₂ P₁ Q₁
        hP hQ hPQ onP onQ hS₁ htor on₂ ond cycd cyc₁ ident hβ₁
      set F' : Set A := Subtype.val ⁻¹' F with hF'
      set G' : Set A := Subtype.val ⁻¹' G with hG'
      let dA : C(A, Target (k + 1) n) :=
        ⟨fun a => d.data.2.map a.1, d.data.2.map.continuous.comp continuous_subtype_val⟩
      obtain ⟨ρ, ρF, ρG, ρt⟩ := exists_capRetraction (n := n) hεc F' G'
        (hF.preimage continuous_subtype_val) (hG.preimage continuous_subtype_val)
        (eq_univ_of_forall fun a => cover a.1 a.2) dA
        (fun a ha => d.data.2.norm_map a.1 (hFd a.1 ha)) fun a h₁ h₂ => hcorner a.1 h₁ h₂
      have hj : (ρ.comp jd).Homotopic dS := by
        set Pd : Set d.boundarySet := Subtype.val ⁻¹' F with hPd
        set Qd : Set d.boundarySet := Subtype.val ⁻¹' G ∩ dS ⁻¹' boundaryCap k n εc with hQd
        refine homotopic_of_cap hεc Pd Qd (hF.preimage continuous_subtype_val)
          ((hG.preimage continuous_subtype_val).inter
            ((isClosed_boundaryCap εc).preimage dS.continuous))
          (eq_univ_of_forall fun p => ?_) (ρ.comp jd) dS (fun p hp => ?_) (fun p hp => ?_)
          (fun p hp => hp.2) fun p => ?_
        · rcases ond p with h | h
          · exact Or.inl h
          · exact Or.inr h
        · exact Subtype.ext (ρF (jd p) hp)
        · exact ρG (jd p) hp.1
        · exact ρt (jd p)
      have hl : (ρ.comp l₁).Homotopic S₁ := by
        refine homotopic_of_cap hεc P₁ Q₁ hP hQ hPQ (ρ.comp l₁) S₁ (fun p hp => ?_)
          (fun p hp => ρG (l₁ p) (onQ p hp).1) (fun p hp => (onQ p hp).2) fun p => ?_
        · refine Subtype.ext ?_
          change (ρ (l₁ p)).1 = (S₁ p).1
          rw [ρF (l₁ p) (onP p hp).1, hS₁]
          exact (onP p hp).2
        · change (ρ (l₁ p)).1.2 = (S₁ p).1.2
          rw [ρt, hS₁]
          exact htor p
      have run : ∀ (N : ℕ) (hN : N = m0 + 1) (ζd' : Chains ℤ d.boundarySet N)
          (ζ₁' : Chains ℤ c₁.boundarySet N) (ζ₂' : Chains ℤ c₂.boundarySet N)
          (α' : Chains ℤ A (N + 1)) (β' bY' : Chains ℤ bT N),
          (∀ (j : ℕ) (hj : N = j + 1), boundary ℤ j (hj ▸ ζd') = 0) →
          (∀ (j : ℕ) (hj : N = j + 1), boundary ℤ j (hj ▸ ζ₁') = 0) →
          push ℤ jd N ζd' - δ₁ • push ℤ l₁ N ζ₁' - δ₂ • push ℤ l₂ N ζ₂' = boundary ℤ N α' →
          push ℤ dS N ζd' - β' ∈ LinearMap.range (boundary ℤ N (X := bT)) →
          push ℤ S₁ N ζ₁' - β' ∈ LinearMap.range (boundary ℤ N (X := bT)) →
          ε • bY' - β' ∈ LinearMap.range (boundary ℤ N (X := bT)) →
          (∀ x : bT, _root_.Novikov.LefschetzDuality.IsLocalGenerator N x bY') → δ₁ = 1 := by
        intro N hN ζd' ζ₁' ζ₂' α' β' bY' c_d c_1 idn bd b1 bb gen
        subst hN
        obtain ⟨q, hq⟩ : ∃ q : bT, q ∉ boundaryCap k n εc := by
          have l1 : ‖EuclideanSpace.single (Fin.last k) (-εc)‖ = 1 := by
            rw [PiLp.norm_single, norm_neg]
            rcases mul_self_eq_one_iff.1 hεc with h | h
            · rw [h, norm_one]
            · rw [h, norm_neg, norm_one]
          refine ⟨⟨(⟨EuclideanSpace.single (Fin.last k) (-εc),
            mem_closedBall_zero_iff.2 l1.le⟩, 0), l1⟩, fun h => ?_⟩
          change 0 ≤ εc * (EuclideanSpace.single (Fin.last k) (-εc)) (Fin.last k) at h
          rw [show (EuclideanSpace.single (Fin.last k) (-εc)) (Fin.last k) = -εc from
            ite_eq_left rfl, mul_neg, hεc] at h
          linarith
        exact face_sign_eq_one (boundaryCap k n εc) ρ jd l₁ l₂ dS S₁ hj hl
          (fun x => ρG (l₂ x) (on₂ x)) ζd' ζ₁' ζ₂' α' (c_d m0 rfl) (c_1 m0 rfl) δ₁ δ₂ idn β' bY' bd
          b1 ε hε1 bb q hq (gen q)
      exact run (k + n) hm0 ζd ζ₁ ζ₂ α₀ β bY cycd cyc₁ ident hβd hβ₁ εbY hgen
    have cycd := cyc d zd ζd hζd
    have cyc1 := cyc c z ζ hζ
    have cyc2 := cyc c' z' ζ' hζ'
    have lowerFl : ∀ q, L (m.lower q) ∈ Fl := fun q => by
      rw [hFl, ← md.range_lower]
      exact ⟨q, P.lower_eq q⟩
    have upperFu : ∀ q, R (m'.upper q) ∈ Fu := fun q => by
      rw [hFu, ← md.range_upper]
      exact ⟨q, P.upper_eq q⟩
    have mid : ∀ q, L (m.upper q) = R (m'.lower q) := fun q => (P.eq_iff _ _).2 ⟨q, rfl, rfl⟩
    have lowc : ∀ q, m.lower q ∈ lowerFace c.data.2 := fun q => m.range_lower ▸ mem_range_self q
    have upc : ∀ q, m.upper q ∈ upperFace c.data.2 := fun q => m.range_upper ▸ mem_range_self q
    have lowc' : ∀ q, m'.lower q ∈ lowerFace c'.data.2 := fun q =>
      m'.range_lower ▸ mem_range_self q
    have upc' : ∀ q, m'.upper q ∈ upperFace c'.data.2 := fun q =>
      m'.range_upper ▸ mem_range_self q
    have Lclosed : ∀ {a b : StructureRep k n} {c₀ : Cobordism a b} {X : Type}
        [TopologicalSpace X] [CompactSpace X] (f : X → c₀.data.2.manifold), Continuous f →
        IsClosed (Subtype.val ⁻¹' range f : Set c₀.boundarySet) := fun f hf =>
      (isCompact_range hf).isClosed.preimage continuous_subtype_val
    constructor
    · refine finish 1 (by norm_num) Fl (Fu ∪ L '' range m.upper) Flc (Fuc.union Ic) ?_ ?_ ?_
        (fun a ha => ha.1) ?_ c c' lb rb cS ζ ζ' δL δR (Subtype.val ⁻¹' range m.lower)
        (Subtype.val ⁻¹' range m.upper)
        (Lclosed _ m.isSmoothEmbedding_lower.isEmbedding.continuous)
        (Lclosed _ m.isSmoothEmbedding_upper.isEmbedding.continuous)
        (eq_univ_of_forall fun p => c.boundarySet_eq_faces m p.1 p.2) ?_ ?_ (fun _ => rfl) ?_ ?_ ?_
        cycd cyc1 identity hβc
      · intro a ha
        rcases Asplit a ha with h | h | h
        · rcases faces a h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · exact fun a ha => Or.inl ha.1
      · rintro a (ha | ⟨p, ⟨q, rfl⟩, rfl⟩)
        · exact Or.inl ha.1
        · exact Or.inr ⟨_, m.upper_mem_boundary q, rfl⟩
      · rintro a h₁ (h₂ | ⟨p, ⟨q, rfl⟩, rfl⟩)
        · exact corner a h₁ h₂
        · have h₁' := h₁
          rw [hFl, ← md.range_lower] at h₁'
          obtain ⟨q', hq'⟩ := h₁'
          have e1 : m.lower q' = m.upper q :=
            P.injective_left ((P.lower_eq q').symm.trans hq')
          have h3 : ((c.data.2.map (m.upper q)).1 : EuclideanSpace ℝ (Fin (k + 1)))
              (Fin.last k) ≤ 0 := by
            rw [← e1]
            exact (lowc q').2.2
          have h5 : d.data.2.map (L (m.upper q)) = c.data.2.map (m.upper q) := by
            rw [← e1]
            exact lowerD q'
          rw [h5]
          exact le_antisymm h3 (upc q).2.2
      · rintro p ⟨q, hq⟩
        change L p.1 ∈ Fl ∧ d.data.2.map (L p.1) = c.data.2.map p.1
        rw [← hq]
        exact ⟨lowerFl q, lowerD q⟩
      · intro p hp
        refine ⟨Or.inr ⟨p.1, hp, rfl⟩, ?_⟩
        obtain ⟨q, hq⟩ := hp
        change 0 ≤ (1 : ℝ) * ((c.data.2.map p.1).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)
        rw [one_mul, ← hq]
        exact (upc q).2.2
      · intro p
        change (d.data.2.map (L p.1)).2 = (c.data.2.map p.1).2
        rw [P.left.map_incl, P.left.torus_fold]
      · intro p
        change R p.1 ∈ Fu ∪ L '' range m.upper
        rcases c'.boundarySet_eq_faces m' p.1 p.2 with ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [← hq, ← mid]
          exact Or.inr ⟨_, mem_range_self q, rfl⟩
        · rw [← hq]
          exact Or.inl (upperFu q)
      · intro p
        rcases faces p.1 p.2 with h | h
        · exact Or.inl h
        · refine Or.inr ⟨Or.inl h, ?_⟩
          change 0 ≤ (1 : ℝ) * ((d.data.2.map p.1).1 : EuclideanSpace ℝ (Fin (k + 1)))
            (Fin.last k)
          rw [one_mul]
          exact h.2.2
    · have identity' : push ℤ jd (k + n) ζd - (δR : ℤ) • push ℤ rb (k + n) ζ' -
          (δL : ℤ) • push ℤ lb (k + n) ζ = boundary ℤ (k + n) α₀ := by
        rw [sub_right_comm]
        exact identity
      refine finish (-1) (by norm_num) Fu (Fl ∪ R '' range m'.lower) Fuc (Flc.union Jc) ?_ ?_ ?_
        (fun a ha => ha.1) ?_ c' c rb lb c'S ζ' ζ δR δL (Subtype.val ⁻¹' range m'.upper)
        (Subtype.val ⁻¹' range m'.lower)
        (Lclosed _ m'.isSmoothEmbedding_upper.isEmbedding.continuous)
        (Lclosed _ m'.isSmoothEmbedding_lower.isEmbedding.continuous)
        (eq_univ_of_forall fun p => (c'.boundarySet_eq_faces m' p.1 p.2).symm) ?_ ?_
        (fun _ => rfl) ?_ ?_ ?_ cycd cyc2 identity' hβc'
      · intro a ha
        rcases Asplit' a ha with h | h
        · rcases faces a h with h' | h'
          · exact Or.inr (Or.inl h')
          · exact Or.inl h'
        · exact Or.inr (Or.inr h)
      · exact fun a ha => Or.inl ha.1
      · rintro a (ha | ⟨p, ⟨q, rfl⟩, rfl⟩)
        · exact Or.inl ha.1
        · exact RB _ (m'.lower_mem_boundary q)
      · rintro a h₁ (h₂ | ⟨p, ⟨q, rfl⟩, rfl⟩)
        · exact corner a h₂ h₁
        · have h₁' := h₁
          rw [hFu, ← md.range_upper] at h₁'
          obtain ⟨q', hq'⟩ := h₁'
          have e1 : m'.upper q' = m'.lower q :=
            P.injective_right ((P.upper_eq q').symm.trans hq')
          have h3 : 0 ≤ ((c'.data.2.map (m'.lower q)).1 : EuclideanSpace ℝ (Fin (k + 1)))
              (Fin.last k) := by
            rw [← e1]
            exact (upc' q').2.2
          have h5 : d.data.2.map (R (m'.lower q)) = c'.data.2.map (m'.lower q) := by
            rw [← e1]
            exact upperD q'
          rw [h5]
          exact le_antisymm (lowc' q).2.2 h3
      · rintro p ⟨q, hq⟩
        change R p.1 ∈ Fu ∧ d.data.2.map (R p.1) = c'.data.2.map p.1
        rw [← hq]
        exact ⟨upperFu q, upperD q⟩
      · intro p hp
        refine ⟨Or.inr ⟨p.1, hp, rfl⟩, ?_⟩
        obtain ⟨q, hq⟩ := hp
        change 0 ≤ (-1 : ℝ) * ((c'.data.2.map p.1).1 : EuclideanSpace ℝ (Fin (k + 1)))
          (Fin.last k)
        rw [← hq]
        have := (lowc' q).2.2
        linarith
      · intro p
        change (d.data.2.map (R p.1)).2 = (c'.data.2.map p.1).2
        rw [P.right.map_incl, P.right.torus_fold]
      · intro p
        change L p.1 ∈ Fl ∪ R '' range m'.lower
        rcases c.boundarySet_eq_faces m p.1 p.2 with ⟨q, hq⟩ | ⟨q, hq⟩
        · rw [← hq]
          exact Or.inl (lowerFl q)
        · rw [← hq, mid]
          exact Or.inr ⟨_, mem_range_self q, rfl⟩
      · intro p
        rcases faces p.1 p.2 with h | h
        · refine Or.inr ⟨Or.inl h, ?_⟩
          change 0 ≤ (-1 : ℝ) * ((d.data.2.map p.1).1 : EuclideanSpace ℝ (Fin (k + 1)))
            (Fin.last k)
          have := h.2.2
          linarith
        · exact Or.inl h
  obtain ⟨eL, eR⟩ := face
  have e1 : e = zd - (push ℤ L (k + n + 1) z + push ℤ R (k + n + 1) z') := by
    rw [he, eL, eR, one_smul, one_smul]
  exact e1 ▸ eA

end Novikov.WallSurgery.Tori
