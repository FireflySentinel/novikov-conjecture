module

public import Novikov.HomotopySphere.ArcHomology
public import Novikov.HomotopySphere.ArcSumBoundary
public import Novikov.HomotopySphere.ContractibleBound
public import Novikov.HomotopySphere.DiscTheorem

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace CategoryTheory
open scoped Manifold ContDiff unitInterval
open OAI.Topology.SingularHomology
open Novikov.HomotopySphere.OddSurgery (homologyEquiv homologyEquiv_natural)

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem subsingleton_homology_puncture (hn : 3 ≤ n) (P : OrientedHomotopySphere.{u} n)
    (q : Model P) (k : ℕ) :
    Subsingleton (OAI.Topology.SingularHomology.Homology ℤ ({q}ᶜ : Set (Model P)) (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have : SimplyConnectedSpace (Model P) := simplyConnectedSpace_model P (by omega)
  have : SecondCountableTopology (Model P) :=
    (modelHomeomorph P).symm.isInducing.secondCountableTopology
  have : LocallyPathConnectedSpace (Model P) :=
    ChartedSpace.locallyPathConnectedSpace (Fin (m + 3) → ℝ) (Model P)
  obtain ⟨f, hf, hf0⟩ := exists_ballChart (n := m + 3) q
  set s : OAI.Topology.HomologySphere.EuclideanChart m (Model P) :=
    ⟨f ∘ (OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm,
      hf.comp (OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm.isOpenEmbedding⟩ with hs
  have hcenter : s.center = q := by
    change f ((OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm 0) = q
    have e : (OAI.Topology.LocalHomology.DimensionShift.splitCoordinate (m + 2)).symm 0 = 0 := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    rw [e, hf0]
  have charts : OAI.Topology.LocalHomology.HasCharts (Model P) (m + 2 + 1) :=
    hasCharts_of_chartedSpace (n := m + 3) (Homeomorph.refl (Model P))
  have t : ∀ i, i + 1 ≠ m + 2 + 1 →
      Subsingleton (OAI.Topology.SingularHomology.Homology ℤ (Model P) (i + 1)) :=
    fun i hi => subsingleton_homology_model P (by omega) i hi
  have hac := s.acyclic_punctured charts t
  have hpd : s.puncturedDomain = ({q}ᶜ : Set (Model P)) := by
    change ({s.center}ᶜ : Set (Model P)) = {q}ᶜ
    rw [hcenter]
  rw [hpd] at hac
  exact hac k

theorem eq_fundamentalClass_of_local (hn : 5 ≤ n) (P : OrientedHomotopySphere.{u} n)
    (x : P.space) (z : integralHomology P.space n)
    (hz : localIntegralHomologyMap P.space x n z =
      localIntegralHomologyMap P.space x n P.fundamentalClass) : z = P.fundamentalClass := by
  refine (homologyEquiv P.space n).injective ?_
  have k := congrArg (localRelativeEquiv P.space x n) hz
  rw [localRelativeEquiv_projection, localRelativeEquiv_projection] at k
  have hs : Subsingleton ((Chains.supportedComplex ℤ ({x}ᶜ : Set P.space)).complex.Homology n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h₀ := subsingleton_homology_puncture (by omega) P (modelHomeomorph P x) m
    set e : ({x}ᶜ : Set P.space) ≃ₜ ({modelHomeomorph P x}ᶜ : Set (Model P)) :=
      (modelHomeomorph P).subtype (p := fun y => y ∈ ({x}ᶜ : Set P.space))
        (q := fun y => y ∈ ({modelHomeomorph P x}ᶜ : Set (Model P))) fun y =>
        not_congr (modelHomeomorph P).injective.eq_iff.symm with he
    have h₁ : Subsingleton (OAI.Topology.SingularHomology.Homology ℤ
        ({x}ᶜ : Set P.space) (m + 1)) :=
      (LinearEquiv.ofBijective _ (bijective_map_of_homotopyEquiv e.toHomotopyEquiv
        (m + 1))).toEquiv.subsingleton
    exact (Relative.subspaceEquiv ℤ ({x}ᶜ : Set P.space) (m + 1)).symm.toEquiv.subsingleton
  refine sub_eq_zero.1 ?_
  have hz' : (Chains.supportedComplex ℤ ({x}ᶜ : Set P.space)).projection.homologyMap n
      (homologyEquiv P.space n z - homologyEquiv P.space n P.fundamentalClass) = 0 := by
    rw [map_sub, k, sub_self]
  obtain ⟨w, hw⟩ := ((Chains.supportedComplex ℤ ({x}ᶜ : Set P.space)).shortExact.exact_middle n
    _).1 hz'
  rw [← hw, Subsingleton.elim w 0, map_zero]

theorem exists_old₂_class {N M₂ Q : OrientedHomotopySphere.{u} n} (h : ConnectedSum N M₂ Q)
    (d₂ : openUnitBall n → M₂.space) (hd₂ : h.disc₂ = d₂)
    (old : C(({d₂ (ballCenter n)}ᶜ : Set M₂.space), Q.space))
    (hold : ∀ (b : ({d₂ (ballCenter n)}ᶜ : Set M₂.space))
      (hb : b.1 ∈ puncture M₂ (h.disc₂ (ballCenter n))), old b = h.old₂ ⟨b.1, hb⟩)
    (b₀ : ({d₂ (ballCenter n)}ᶜ : Set M₂.space))
    (hv : MapsTo (ContinuousMap.mk (Subtype.val : ({d₂ (ballCenter n)}ᶜ : Set M₂.space) →
      M₂.space) continuous_subtype_val) ({b₀}ᶜ : Set _) ({b₀.1}ᶜ : Set M₂.space))
    (ho : MapsTo old ({b₀}ᶜ : Set _) ({old b₀}ᶜ : Set Q.space)) :
    ∃ g : Relative.Homology ℤ ({b₀}ᶜ : Set ({d₂ (ballCenter n)}ᶜ : Set M₂.space)) n,
      (Relative.inducedMap ℤ _ _ (ContinuousMap.mk Subtype.val continuous_subtype_val)
          hv).homologyMap n g =
        (Chains.supportedComplex ℤ ({b₀.1}ᶜ : Set M₂.space)).projection.homologyMap n
          (homologyEquiv M₂.space n M₂.fundamentalClass) ∧
      (Relative.inducedMap ℤ _ _ old ho).homologyMap n g =
        (Chains.supportedComplex ℤ ({old b₀}ᶜ : Set Q.space)).projection.homologyMap n
          (homologyEquiv Q.space n Q.fundamentalClass) := by
  subst hd₂
  have hb₀ : b₀.1 ∈ puncture M₂ (h.disc₂ (ballCenter n)) := b₀.2
  set x : puncture M₂ (h.disc₂ (ballCenter n)) := ⟨b₀.1, hb₀⟩ with hx
  obtain ⟨c, hc₁, hc₂⟩ := h.old₂_preservesOrientation x
  set U : TopCat.{u} := TopCat.of (puncture M₂ (h.disc₂ (ballCenter n))) with hU
  set vU : U ⟶ M₂.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hvU
  set oU : U ⟶ Q.space := TopCat.ofHom
    ⟨h.old₂, h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.continuous⟩ with hoU
  have hvi : Injective vU := Subtype.val_injective
  have hoi : Injective oU := h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective
  have m₁ : MapsTo vU.hom ({x}ᶜ : Set U) ({vU x}ᶜ : Set M₂.space) := fun y hy e => hy (hvi e)
  have m₂ : MapsTo oU.hom ({x}ᶜ : Set U) ({oU x}ᶜ : Set Q.space) := fun y hy e => hy (hoi e)
  set a := localRelativeEquiv U x n c with ha
  set κ : C(puncture M₂ (h.disc₂ (ballCenter n)),
      ({h.disc₂ (ballCenter n)}ᶜ : Set M₂.space)) := ⟨fun y => ⟨y.1, y.2⟩,
    continuous_subtype_val.subtype_mk _⟩ with hκ
  have m₃ : MapsTo κ ({x}ᶜ : Set (puncture M₂ (h.disc₂ (ballCenter n))))
      ({b₀}ᶜ : Set ({h.disc₂ (ballCenter n)}ᶜ : Set M₂.space)) := fun y hy e =>
    hy (Subtype.ext (congrArg Subtype.val e))
  refine ⟨(Relative.inducedMap ℤ _ _ κ m₃).homologyMap n a, ?_, ?_⟩
  · rw [relativeMap_comp]
    have k := (localRelativeEquiv_map U M₂.space vU hvi x n m₁ c).symm.trans
      ((congrArg (localRelativeEquiv M₂.space (vU x) n) hc₁).trans
        (localRelativeEquiv_projection M₂.space _ n M₂.fundamentalClass))
    exact k
  · rw [relativeMap_comp]
    have e : old.comp κ = oU.hom := ContinuousMap.ext fun y => hold _ y.2
    have key : ∀ (f : C(puncture M₂ (h.disc₂ (ballCenter n)), Q.space))
        (hf : MapsTo f ({x}ᶜ : Set _) ({old b₀}ᶜ : Set Q.space)), f = oU.hom →
        (Relative.inducedMap ℤ _ _ f hf).homologyMap n a =
          (Chains.supportedComplex ℤ ({old b₀}ᶜ : Set Q.space)).projection.homologyMap n
            (homologyEquiv Q.space n Q.fundamentalClass) := by
      rintro f hf rfl
      have hpt : old b₀ = oU x := hold _ hb₀
      revert hf
      rw [hpt]
      intro hf
      exact (localRelativeEquiv_map U Q.space oU hoi x n m₂ c).symm.trans
        ((congrArg (localRelativeEquiv Q.space (oU x) n) hc₂).trans
          (localRelativeEquiv_projection Q.space _ n Q.fundamentalClass))
    exact key _ _ e

theorem map_fundamentalClass_arcSum (hn : 5 ≤ n) {N N' M₂ P P' : OrientedHomotopySphere.{u} n}
    (h : ConnectedSum N M₂ P) (h' : ConnectedSum N' M₂ P') (d₂ : openUnitBall n → M₂.space)
    (hd₂ : h.disc₂ = d₂) (hd₂' : h'.disc₂ = d₂)
    (G : CompactManifold.{u} (manifoldModel (n + 1)))
    (A₂ : Opens (productCompactManifold (n := n) M₂.space).carrier)
    (o₂ : A₂ → G) (ho₂ : IsOpenEmbedding o₂)
    (hA₂ : ∀ (b : M₂.space) (t : I), productPoint (n := n) M₂.space (b, t) ∈ A₂ ↔
      b ≠ d₂ (ballCenter n))
    (β : C(P.space, G)) (β' : C(P'.space, G)) (hβ : (inducedMap ℤ β).QuasiIso)
    (hβ₂ : ∀ (b : puncture M₂ (h.disc₂ (ballCenter n))) (y : A₂),
      (y.1 : M₂.space × I) = (b.1, 0) → β (h.old₂ b) = o₂ y)
    (hβ₂' : ∀ (b : puncture M₂ (h'.disc₂ (ballCenter n))) (y : A₂),
      (y.1 : M₂.space × I) = (b.1, 1) → β' (h'.old₂ b) = o₂ y)
    (hfib : ∀ (x : P.space) (y : A₂), β x = o₂ y →
      ∀ b : puncture M₂ (h.disc₂ (ballCenter n)), b.1 = (y.1 : M₂.space × I).1 → x = h.old₂ b)
    (hfib' : ∀ (x : P'.space) (y : A₂), β' x = o₂ y →
      ∀ b : puncture M₂ (h'.disc₂ (ballCenter n)), b.1 = (y.1 : M₂.space × I).1 →
        x = h'.old₂ b) :
    integralHomologyMap (TopCat.ofHom β) n P.fundamentalClass =
      integralHomologyMap (TopCat.ofHom β') n P'.fundamentalClass := by
  set Bs : Set M₂.space := ({d₂ (ballCenter n)}ᶜ : Set M₂.space) with hBs
  have hm : ∀ (b : Bs) (t : I), productPoint (n := n) M₂.space (b.1, t) ∈ A₂ := fun b t =>
    (hA₂ b.1 t).2 b.2
  have hmem : ∀ b : Bs, b.1 ∈ puncture M₂ (h.disc₂ (ballCenter n)) := fun b => by
    rw [hd₂]
    exact b.2
  have hmem' : ∀ b : Bs, b.1 ∈ puncture M₂ (h'.disc₂ (ballCenter n)) := fun b => by
    rw [hd₂']
    exact b.2
  set old : C(Bs, P.space) := ⟨fun b => h.old₂ ⟨b.1, hmem b⟩,
    h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩ with hold
  set old' : C(Bs, P'.space) := ⟨fun b => h'.old₂ ⟨b.1, hmem' b⟩,
    h'.old₂_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩ with hold'
  have hBo : IsOpen Bs := isOpen_compl_singleton
  have holdo : IsOpenEmbedding old := by
    refine h.old₂_isSmoothOpenEmbedding.isOpenEmbedding.comp
      (IsOpenEmbedding.of_comp _ (puncture M₂ (h.disc₂ (ballCenter n))).isOpen.isOpenEmbedding_subtypeVal
        hBo.isOpenEmbedding_subtypeVal)
  have hinj' : Injective old' := fun a b e => Subtype.ext
    (congrArg Subtype.val (h'.old₂_isSmoothOpenEmbedding.isOpenEmbedding.injective e) :)
  obtain ⟨b₀⟩ : Nonempty Bs := by
    have : NeZero n := ⟨by omega⟩
    obtain ⟨b⟩ := nonempty_puncture (M := M₂) (n := n)
      h.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
    exact ⟨⟨b.1, hd₂ ▸ b.2⟩⟩
  set vB : C(Bs, M₂.space) := ⟨Subtype.val, continuous_subtype_val⟩ with hvB
  have hv : MapsTo vB ({b₀}ᶜ : Set Bs) ({b₀.1}ᶜ : Set M₂.space) := fun y hy e =>
    hy (Subtype.ext e)
  have ho : MapsTo old ({b₀}ᶜ : Set Bs) ({old b₀}ᶜ : Set P.space) := fun y hy e =>
    hy (holdo.injective e)
  have ho' : MapsTo old' ({b₀}ᶜ : Set Bs) ({old' b₀}ᶜ : Set P'.space) := fun y hy e =>
    hy (hinj' e)
  obtain ⟨g, hg₁, hg₂⟩ := exists_old₂_class h d₂ hd₂ old (fun _ _ => rfl) b₀ hv ho
  obtain ⟨g', hg₁', hg₂'⟩ := exists_old₂_class h' d₂ hd₂' old' (fun _ _ => rfl) b₀ hv ho'
  have vex : (Relative.inducedMap ℤ ({b₀}ᶜ : Set Bs) ({b₀.1}ᶜ : Set M₂.space) vB
      hv).QuasiIso := by
    have k := Relative.excision ℤ vB (V := ({b₀.1}ᶜ : Set M₂.space)) isOpen_compl_singleton
      hBo.isOpenEmbedding_subtypeVal (by
        refine eq_univ_of_forall fun y => ?_
        by_cases hy : y = b₀.1
        · exact Or.inl ⟨b₀, hy.symm⟩
        · exact Or.inr hy)
    have key : ∀ (D : Set Bs), D = vB ⁻¹' {b₀.1}ᶜ → ∀ hD : MapsTo vB D {b₀.1}ᶜ,
        (Relative.inducedMap ℤ D ({b₀.1}ᶜ : Set M₂.space) vB hD).QuasiIso := by
      rintro D rfl hD
      exact k
    refine key _ ?_ hv
    ext y
    exact not_congr Subtype.val_injective.eq_iff.symm
  have hgg : g = g' := (vex n).1 (hg₁.trans hg₁'.symm)
  set τ₂ : C(Bs × I, G) := ⟨fun z => o₂ ⟨productPoint (n := n) M₂.space (z.1.1, z.2), hm _ _⟩,
    ho₂.continuous.comp ((show Continuous fun z : Bs × I => (z.1.1, z.2) from
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _)⟩ with hτ₂
  have hτ₂o : IsOpenEmbedding τ₂ := by
    refine ho₂.comp (IsOpenEmbedding.of_comp _ A₂.isOpen.isOpenEmbedding_subtypeVal ?_)
    exact hBo.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  set A : Set G := τ₂ '' (({b₀} : Set Bs) ×ˢ (univ : Set I)) with hA
  have harc : ∀ s : I, MapsTo (τ₂.comp ⟨fun b => (b, s), by fun_prop⟩) ({b₀}ᶜ : Set Bs) Aᶜ := by
    rintro s b hb ⟨⟨c, t⟩, ⟨hc, -⟩, e⟩
    obtain rfl : c = b₀ := hc
    exact hb (congrArg Prod.fst (hτ₂o.injective e)).symm
  have hβm : MapsTo β ({old b₀}ᶜ : Set P.space) Aᶜ := by
    rintro x hx ⟨⟨c, t⟩, ⟨hc, -⟩, e⟩
    obtain rfl : c = b₀ := hc
    exact hx (hfib x _ e.symm ⟨c.1, hmem c⟩ rfl)
  have hβm' : MapsTo β' ({old' b₀}ᶜ : Set P'.space) Aᶜ := by
    rintro x hx ⟨⟨c, t⟩, ⟨hc, -⟩, e⟩
    obtain rfl : c = b₀ := hc
    exact hx (hfib' x _ e.symm ⟨c.1, hmem' c⟩ rfl)
  obtain ⟨harcq, hind⟩ := exists_arcRelativeMaps τ₂ hτ₂o b₀ harc 0
  have e₀ : β.comp old = τ₂.comp ⟨fun b => (b, 0), by fun_prop⟩ :=
    ContinuousMap.ext fun b => hβ₂ ⟨b.1, hmem b⟩ _ rfl
  have e₁ : β'.comp old' = τ₂.comp ⟨fun b => (b, 1), by fun_prop⟩ :=
    ContinuousMap.ext fun b => hβ₂' ⟨b.1, hmem' b⟩ _ rfl
  have push : ∀ {Q : OrientedHomotopySphere.{u} n} (γ : C(Q.space, G)) (o : C(Bs, Q.space))
      (s : I) (ho : MapsTo o ({b₀}ᶜ : Set Bs) ({o b₀}ᶜ : Set Q.space))
      (hγ : MapsTo γ ({o b₀}ᶜ : Set Q.space) Aᶜ) (_ : γ.comp o = τ₂.comp ⟨fun b => (b, s),
        by fun_prop⟩) (c : Relative.Homology ℤ ({b₀}ᶜ : Set Bs) n),
      (Relative.inducedMap ℤ _ _ γ hγ).homologyMap n
          ((Relative.inducedMap ℤ _ _ o ho).homologyMap n c) =
        (Relative.inducedMap ℤ _ _ (τ₂.comp ⟨fun b => (b, s), by fun_prop⟩)
          (harc s)).homologyMap n c := by
    intro Q γ o s ho hγ e c
    rw [relativeMap_comp]
    have key : ∀ (f f' : C(Bs, G)) (hf : MapsTo f ({b₀}ᶜ : Set Bs) Aᶜ)
        (hf' : MapsTo f' ({b₀}ᶜ : Set Bs) Aᶜ), f = f' →
        (Relative.inducedMap ℤ _ _ f hf).homologyMap n c =
          (Relative.inducedMap ℤ _ _ f' hf').homologyMap n c := by
      rintro f f' hf hf' rfl
      rfl
    exact key _ _ _ _ e
  have hbij : Bijective (integralHomologyMap (TopCat.ofHom β) n) := by
    have e : ⇑(integralHomologyMap (TopCat.ofHom β) n) =
        (homologyEquiv G n).symm ∘ Homology.map ℤ β n ∘ homologyEquiv P.space n := by
      funext a
      exact ((homologyEquiv G n).eq_symm_apply).2 (homologyEquiv_natural β n a)
    rw [e]
    exact (homologyEquiv G n).symm.bijective.comp ((hβ n).comp (homologyEquiv _ n).bijective)
  obtain ⟨z, hz⟩ := hbij.2 (integralHomologyMap (TopCat.ofHom β') n P'.fundamentalClass)
  have key : (Chains.supportedComplex ℤ Aᶜ).projection.homologyMap n
        (Homology.map ℤ β n (homologyEquiv P.space n P.fundamentalClass)) =
      (Chains.supportedComplex ℤ Aᶜ).projection.homologyMap n
        (Homology.map ℤ β' n (homologyEquiv P'.space n P'.fundamentalClass)) := by
    rw [← relativeMap_projection β _ _ hβm, ← relativeMap_projection β' _ _ hβm', ← hg₂, ← hg₂',
      push β old 0 ho hβm e₀, push β' old' 1 ho' hβm' e₁, ← hgg]
    exact hind 1 n g
  have hloc : (Chains.supportedComplex ℤ ({old b₀}ᶜ : Set P.space)).projection.homologyMap n
        (homologyEquiv P.space n z) =
      (Chains.supportedComplex ℤ ({old b₀}ᶜ : Set P.space)).projection.homologyMap n
        (homologyEquiv P.space n P.fundamentalClass) := by
    have oex : (Relative.inducedMap ℤ ({b₀}ᶜ : Set Bs) ({old b₀}ᶜ : Set P.space) old
        ho).QuasiIso := by
      have k := Relative.excision ℤ old (V := ({old b₀}ᶜ : Set P.space)) isOpen_compl_singleton
        holdo (by
          refine eq_univ_of_forall fun y => ?_
          by_cases hy : y = old b₀
          · exact Or.inl ⟨b₀, hy.symm⟩
          · exact Or.inr hy)
      have key' : ∀ (D : Set Bs), D = old ⁻¹' {old b₀}ᶜ → ∀ hD : MapsTo old D {old b₀}ᶜ,
          (Relative.inducedMap ℤ D ({old b₀}ᶜ : Set P.space) old hD).QuasiIso := by
        rintro D rfl hD
        exact k
      refine key' _ ?_ ho
      ext y
      exact not_congr holdo.injective.eq_iff.symm
    have hβinj : Injective ((Relative.inducedMap ℤ ({old b₀}ᶜ : Set P.space) Aᶜ β
        hβm).homologyMap n) := by
      intro x y e
      obtain ⟨x, rfl⟩ := (oex n).2 x
      obtain ⟨y, rfl⟩ := (oex n).2 y
      rw [push β old 0 ho hβm e₀, push β old 0 ho hβm e₀] at e
      rw [(harcq n).1 e]
    refine hβinj ?_
    rw [relativeMap_projection β _ _ hβm, relativeMap_projection β _ _ hβm, key,
      ← homologyEquiv_natural, ← homologyEquiv_natural, hz]
  have hz' : z = P.fundamentalClass := by
    refine eq_fundamentalClass_of_local hn P (old b₀) z ?_
    refine (localRelativeEquiv P.space (old b₀) n).injective ?_
    rw [localRelativeEquiv_projection, localRelativeEquiv_projection]
    exact hloc
  rw [← hz, hz']

theorem isPositiveDisc_of_arc (W : CompactManifold.{u} (manifoldModel (n + 1)))
    (τ : openUnitBall n × I → W) (hτ : IsOpenEmbedding τ)
    (M₀ M₁ : OrientedHomotopySphere.{u} n) (j₀ : C(M₀.space, W)) (j₁ : C(M₁.space, W))
    (d₀ : openUnitBall n → M₀.space) (d₁ : openUnitBall n → M₁.space)
    (hd₀ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₀)
    (hd₁ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁)
    (h₀τ : ∀ a v t, j₀ a = τ (v, t) ↔ t = 0 ∧ a = d₀ v)
    (h₁τ : ∀ a v t, j₁ a = τ (v, t) ↔ t = 1 ∧ a = d₁ v)
    (hfund : integralHomologyMap (TopCat.ofHom j₀) n M₀.fundamentalClass =
      integralHomologyMap (TopCat.ofHom j₁) n M₁.fundamentalClass)
    (pd₀ : IsPositiveDisc hd₀) : IsPositiveDisc hd₁ := by
  set B : TopCat.{u} := TopCat.of (ULift.{u} (openUnitBall n)) with hB
  set e₀ : B ⟶ M₀.space := TopCat.ofHom ⟨fun v => d₀ v.down,
    hd₀.isOpenEmbedding.continuous.comp continuous_uliftDown⟩ with he₀
  set e₁ : B ⟶ M₁.space := TopCat.ofHom ⟨fun v => d₁ v.down,
    hd₁.isOpenEmbedding.continuous.comp continuous_uliftDown⟩ with he₁
  have hei₀ : Injective e₀ := fun a b h =>
    ULift.down_injective (hd₀.isOpenEmbedding.injective h)
  have hei₁ : Injective e₁ := fun a b h =>
    ULift.down_injective (hd₁.isOpenEmbedding.injective h)
  have heo₀ : IsOpenEmbedding e₀.hom := hd₀.isOpenEmbedding.comp Homeomorph.ulift.isOpenEmbedding
  have heo₁ : IsOpenEmbedding e₁.hom := hd₁.isOpenEmbedding.comp Homeomorph.ulift.isOpenEmbedding
  set τ' : C(ULift.{u} (openUnitBall n) × I, W) := ⟨fun p => τ (p.1.down, p.2),
    hτ.continuous.comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)⟩
    with hτ'
  have hτ'o : IsOpenEmbedding τ' :=
    hτ.comp (Homeomorph.ulift.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  have local' : ∀ (z : ULift.{u} (openUnitBall n)) (g : localIntegralHomology B z n),
      injectiveLocalHomologyMap e₀ hei₀ z n g =
        localIntegralHomologyMap M₀.space (e₀ z) n M₀.fundamentalClass →
      injectiveLocalHomologyMap e₁ hei₁ z n g =
        localIntegralHomologyMap M₁.space (e₁ z) n M₁.fundamentalClass := by
    intro z g hg
    set A : Set W := τ' '' (({z} : Set (ULift.{u} (openUnitBall n))) ×ˢ (univ : Set I)) with hA
    have harc : ∀ s : I, MapsTo (τ'.comp ⟨fun x => (x, s), by fun_prop⟩)
        ({z}ᶜ : Set (ULift.{u} (openUnitBall n))) Aᶜ := by
      rintro s x hx ⟨⟨c, t⟩, ⟨hc, -⟩, e⟩
      obtain rfl : c = z := hc
      exact hx (congrArg Prod.fst (hτ'o.injective e)).symm
    have mm₀ : MapsTo e₀.hom ({z}ᶜ : Set B) ({e₀ z}ᶜ : Set M₀.space) := fun x hx c => hx (hei₀ c)
    have mm₁ : MapsTo e₁.hom ({z}ᶜ : Set B) ({e₁ z}ᶜ : Set M₁.space) := fun x hx c => hx (hei₁ c)
    have mj₀ : MapsTo j₀ ({e₀ z}ᶜ : Set M₀.space) Aᶜ := by
      rintro a ha ⟨⟨c, t⟩, ⟨hc, -⟩, e⟩
      obtain rfl : c = z := hc
      exact ha ((h₀τ a _ t).1 e.symm).2
    have mj₁ : MapsTo j₁ ({e₁ z}ᶜ : Set M₁.space) Aᶜ := by
      rintro a ha ⟨⟨c, t⟩, ⟨hc, -⟩, e⟩
      obtain rfl : c = z := hc
      exact ha ((h₁τ a _ t).1 e.symm).2
    obtain ⟨harcq, hind⟩ := exists_arcRelativeMaps τ' hτ'o z harc 1
    set a := localRelativeEquiv B z n g with ha
    have k₀ : (Relative.inducedMap ℤ _ _ e₀.hom mm₀).homologyMap n a =
        (Chains.supportedComplex ℤ ({e₀ z}ᶜ : Set M₀.space)).projection.homologyMap n
          (homologyEquiv M₀.space n M₀.fundamentalClass) :=
      (localRelativeEquiv_map B M₀.space e₀ hei₀ z n mm₀ g).symm.trans
        ((congrArg (localRelativeEquiv M₀.space (e₀ z) n) hg).trans
          (localRelativeEquiv_projection M₀.space _ n M₀.fundamentalClass))
    set q₁ := localRelativeEquiv M₁.space (e₁ z) n
      (localIntegralHomologyMap M₁.space (e₁ z) n M₁.fundamentalClass) with hq₁
    have comp : ∀ {Y : Type u} [TopologicalSpace Y] (e : C(B, Y)) (U : Set Y)
        (me : MapsTo e ({z}ᶜ : Set B) U) (j : C(Y, W)) (mj : MapsTo j U Aᶜ) (s : I),
        (∀ x : B, j (e x) = τ' (x, s)) →
        ∀ c : Relative.Homology ℤ ({z}ᶜ : Set (ULift.{u} (openUnitBall n))) n,
        (Relative.inducedMap ℤ U Aᶜ j mj).homologyMap n
            ((Relative.inducedMap ℤ _ U e me).homologyMap n c) =
          (Relative.inducedMap ℤ _ _ (τ'.comp ⟨fun x => (x, s), by fun_prop⟩)
            (harc s)).homologyMap n c := by
      intro Y _ e U me j mj s hje c
      rw [relativeMap_comp]
      have key : ∀ (f f' : C(ULift.{u} (openUnitBall n), W))
          (hf : MapsTo f ({z}ᶜ : Set (ULift.{u} (openUnitBall n))) Aᶜ)
          (hf' : MapsTo f' ({z}ᶜ : Set (ULift.{u} (openUnitBall n))) Aᶜ), f = f' →
          (Relative.inducedMap ℤ _ _ f hf).homologyMap n c =
            (Relative.inducedMap ℤ _ _ f' hf').homologyMap n c := by
        rintro f f' hf hf' rfl
        rfl
      exact key _ _ _ _ (ContinuousMap.ext hje)
    have c₀ : ∀ x : B, j₀ (e₀ x) = τ' (x, 0) := fun x => (h₀τ _ x.down 0).2 ⟨rfl, rfl⟩
    have c₁ : ∀ x : B, j₁ (e₁ x) = τ' (x, 1) := fun x => (h₁τ _ x.down 1).2 ⟨rfl, rfl⟩
    have big : (Relative.inducedMap ℤ _ _ j₁ mj₁).homologyMap n
          ((Relative.inducedMap ℤ _ _ e₁.hom mm₁).homologyMap n a) =
        (Relative.inducedMap ℤ _ _ j₁ mj₁).homologyMap n q₁ := by
      rw [comp e₁.hom _ mm₁ j₁ mj₁ 1 c₁, hind 0, ← comp e₀.hom _ mm₀ j₀ mj₀ 0 c₀, k₀, hq₁,
        localRelativeEquiv_projection, relativeMap_projection, relativeMap_projection,
        ← homologyEquiv_natural, ← homologyEquiv_natural]
      exact congrArg (fun w => (Chains.supportedComplex ℤ Aᶜ).projection.homologyMap n
        (homologyEquiv W n w)) hfund
    have ex₁ : (Relative.inducedMap ℤ ({z}ᶜ : Set B) ({e₁ z}ᶜ : Set M₁.space) e₁.hom
        mm₁).QuasiIso := by
      have k := Relative.excision ℤ e₁.hom (V := ({e₁ z}ᶜ : Set M₁.space)) isOpen_compl_singleton
        heo₁ (by
          refine eq_univ_of_forall fun y => ?_
          by_cases hy : y = e₁ z
          · exact Or.inl ⟨z, hy.symm⟩
          · exact Or.inr hy)
      have key : ∀ (D : Set B), D = e₁.hom ⁻¹' {e₁ z}ᶜ → ∀ hD : MapsTo e₁.hom D {e₁ z}ᶜ,
          (Relative.inducedMap ℤ D ({e₁ z}ᶜ : Set M₁.space) e₁.hom hD).QuasiIso := by
        rintro D rfl hD
        exact k
      refine key _ ?_ mm₁
      ext y
      exact not_congr hei₁.eq_iff.symm
    have jinj : Injective ((Relative.inducedMap ℤ ({e₁ z}ᶜ : Set M₁.space) Aᶜ j₁
        mj₁).homologyMap n) := by
      intro x y e
      obtain ⟨x, rfl⟩ := (ex₁ n).2 x
      obtain ⟨y, rfl⟩ := (ex₁ n).2 y
      rw [comp e₁.hom _ mm₁ j₁ mj₁ 1 c₁, comp e₁.hom _ mm₁ j₁ mj₁ 1 c₁] at e
      rw [(harcq n).1 e]
    refine (localRelativeEquiv M₁.space (e₁ z) n).injective ?_
    rw [← hq₁, localRelativeEquiv_map B M₁.space e₁ hei₁ z n mm₁ g]
    exact jinj big
  change IsPositiveChart M₁ (discChart hd₁).symm
  rintro ⟨x, hx⟩
  have hx' : x ∈ range d₁ := by
    rw [← discChart_target hd₁]
    exact hx
  obtain ⟨w, rfl⟩ := hx'
  have hφ : ∀ {M : OrientedHomotopySphere.{u} n} (d : openUnitBall n → M.space)
      (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) (v : openUnitBall n),
      (discChart hd).symm (d v) = (discCoords n).symm v.1 := by
    intro M d hd v
    have k := (discChart hd).left_inv (mem_discChart_source hd v)
    rwa [discChart_coords] at k
  have hsrc : ∀ {M : OrientedHomotopySphere.{u} n} (d : openUnitBall n → M.space)
      (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d) (v : openUnitBall n),
      d v ∈ (discChart hd).symm.source := by
    intro M d hd v
    change d v ∈ (discChart hd).target
    rw [discChart_target]
    exact mem_range_self v
  obtain ⟨c, hc₁, hc₂⟩ := pd₀ ⟨d₀ w, hsrc d₀ hd₀ w⟩
  set U₀ : Opens M₀.space := ⟨(discChart hd₀).symm.source, (discChart hd₀).symm.open_source⟩
    with hU₀
  set U₁ : Opens M₁.space := ⟨(discChart hd₁).symm.source, (discChart hd₁).symm.open_source⟩
    with hU₁
  set f₀ : B ⟶ TopCat.of U₀ := TopCat.ofHom ⟨fun v => ⟨d₀ v.down, hsrc d₀ hd₀ v.down⟩,
    heo₀.continuous.subtype_mk _⟩ with hf₀
  set f₁ : B ⟶ TopCat.of U₁ := TopCat.ofHom ⟨fun v => ⟨d₁ v.down, hsrc d₁ hd₁ v.down⟩,
    heo₁.continuous.subtype_mk _⟩ with hf₁
  have hfi₀ : Injective f₀ := fun a b h => hei₀ (congrArg Subtype.val h :)
  have hfi₁ : Injective f₁ := fun a b h => hei₁ (congrArg Subtype.val h :)
  have hfo₀ : IsOpenEmbedding f₀.hom :=
    IsOpenEmbedding.of_comp _ U₀.isOpen.isOpenEmbedding_subtypeVal heo₀
  have mf : MapsTo f₀.hom ({ULift.up w}ᶜ : Set B) ({f₀ (ULift.up w)}ᶜ : Set (TopCat.of U₀)) :=
    fun x hx c => hx (hfi₀ c)
  have fex : (Relative.inducedMap ℤ ({ULift.up w}ᶜ : Set B)
      ({f₀ (ULift.up w)}ᶜ : Set (TopCat.of U₀)) f₀.hom mf).QuasiIso := by
    have k := Relative.excision ℤ f₀.hom (V := ({f₀ (ULift.up w)}ᶜ : Set (TopCat.of U₀)))
      isOpen_compl_singleton hfo₀ (by
        refine eq_univ_of_forall fun y => ?_
        by_cases hy : y = f₀ (ULift.up w)
        · exact Or.inl ⟨ULift.up w, hy.symm⟩
        · exact Or.inr hy)
    have key : ∀ (D : Set B), D = f₀.hom ⁻¹' {f₀ (ULift.up w)}ᶜ →
        ∀ hD : MapsTo f₀.hom D {f₀ (ULift.up w)}ᶜ,
        (Relative.inducedMap ℤ D ({f₀ (ULift.up w)}ᶜ : Set (TopCat.of U₀)) f₀.hom
          hD).QuasiIso := by
      rintro D rfl hD
      exact k
    refine key _ ?_ mf
    ext y
    exact not_congr hfi₀.eq_iff.symm
  obtain ⟨g, hg⟩ : ∃ g : localIntegralHomology B (ULift.up w) n,
      injectiveLocalHomologyMap f₀ hfi₀ (ULift.up w) n g = c := by
    obtain ⟨b, hb⟩ := (fex n).2 (localRelativeEquiv (TopCat.of U₀) (f₀ (ULift.up w)) n c)
    refine ⟨(localRelativeEquiv B (ULift.up w) n).symm b, ?_⟩
    refine (localRelativeEquiv (TopCat.of U₀) (f₀ (ULift.up w)) n).injective ?_
    rw [localRelativeEquiv_map B (TopCat.of U₀) f₀ hfi₀ (ULift.up w) n mf,
      LinearEquiv.apply_symm_apply]
    exact hb
  set ι₀ : TopCat.of U₀ ⟶ M₀.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hι₀
  set ι₁ : TopCat.of U₁ ⟶ M₁.space := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ with hι₁
  have hιi₀ : Injective ι₀ := Subtype.val_injective
  have hιi₁ : Injective ι₁ := Subtype.val_injective
  have comp₀ := injectiveLocalHomologyMap_comp f₀ ι₀ hfi₀ hιi₀
    (show Injective (f₀ ≫ ι₀) from hιi₀.comp hfi₀) (ULift.up w) n g
  have comp₁ := injectiveLocalHomologyMap_comp f₁ ι₁ hfi₁ hιi₁
    (show Injective (f₁ ≫ ι₁) from hιi₁.comp hfi₁) (ULift.up w) n g
  have k := local' (ULift.up w) g (by
    refine Eq.trans ?_ hc₁
    rw [← hg]
    exact comp₀.symm)
  refine ⟨injectiveLocalHomologyMap f₁ hfi₁ (ULift.up w) n g, comp₁.trans k, ?_⟩
  set φ₀ := (discChart hd₀).symm with hφ₀
  set φ₁ := (discChart hd₁).symm with hφ₁
  set m₀ : TopCat.of U₀ ⟶ TopCat.of (ULift.{u} (Fin n → ℝ)) := TopCat.ofHom
    ⟨fun v => ULift.up (φ₀ v.1 - φ₀ (d₀ w)), continuous_uliftUp.comp
      ((φ₀.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
        continuous_const)⟩ with hm₀
  set m₁ : TopCat.of U₁ ⟶ TopCat.of (ULift.{u} (Fin n → ℝ)) := TopCat.ofHom
    ⟨fun v => ULift.up (φ₁ v.1 - φ₁ (d₁ w)), continuous_uliftUp.comp
      ((φ₁.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub
        continuous_const)⟩ with hm₁
  have hmi₀ : Injective m₀ := fun a b h => Subtype.ext
    (φ₀.injOn a.2 b.2 (sub_left_injective (congrArg ULift.down h)))
  have hmi₁ : Injective m₁ := fun a b h => Subtype.ext
    (φ₁.injOn a.2 b.2 (sub_left_injective (congrArg ULift.down h)))
  have emaps : f₁ ≫ m₁ = f₀ ≫ m₀ := by
    refine TopCat.hom_ext (ContinuousMap.ext fun v => ?_)
    change ULift.up (φ₁ (d₁ v.down) - φ₁ (d₁ w)) = ULift.up (φ₀ (d₀ v.down) - φ₀ (d₀ w))
    rw [hφ d₁ hd₁, hφ d₁ hd₁, hφ d₀ hd₀, hφ d₀ hd₀]
  have a₁ := injectiveLocalHomologyMap_comp f₁ m₁ hfi₁ hmi₁
    (show Injective (f₁ ≫ m₁) from hmi₁.comp hfi₁) (ULift.up w) n g
  have a₀ := injectiveLocalHomologyMap_comp f₀ m₀ hfi₀ hmi₀
    (show Injective (f₀ ≫ m₀) from hmi₀.comp hfi₀) (ULift.up w) n g
  have a₂ := injectiveLocalHomologyMap_heq emaps (hmi₁.comp hfi₁) (hmi₀.comp hfi₀)
    (ULift.up w) n g
  have a₃ : HEq (injectiveLocalHomologyMap m₀ hmi₀ (f₀ (ULift.up w)) n
      (injectiveLocalHomologyMap f₀ hfi₀ (ULift.up w) n g)) (localGenerator.{u} n) := by
    rw [hg]
    exact hc₂
  exact (heq_of_eq a₁).trans (a₂.trans ((heq_of_eq a₀).symm.trans a₃))

end Novikov.HomotopySphere
