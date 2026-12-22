module

public import Novikov.TopologicalBordism.ManifoldCollapse

@[expose] public section

noncomputable section

open Set Topology Filter

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

theorem exists_orientedUniversalBundleIso (k d : ℕ) {M E : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] [TopologicalSpace E]
    (γ : TopologicalMicrobundle M E (Fin k → ℝ)) (Uγ : γ.EuclideanBundleNeighborhood)
    (hUγ : Uγ.total = univ) (O : MicrobundleOrientation γ)
    (hM : IsEuclideanNeighborhoodRetract M) :
    ∃ (g : C(M, OrientedBase k))
      (h : E ≃ₜ PullbackTotal (orientedUniversalTwist k).universalMicrobundle g),
      (∀ z, (h z).1.1 = γ.projection z) ∧
      (∀ x, (h (γ.sectionMap x)).1 =
        (x, (orientedUniversalTwist k).universalMicrobundle.sectionMap (g x))) ∧
      ∀ (x : M) (s : (Fin k → ℝ) → E), IsFiberFrame γ x s → O.Positive x s →
        FiberPositive (g x) (fun v => (h (s v)).1.2) := by
  let ξ := (orientedUniversalTwist k).universalMicrobundle
  let φ₀ : C((∅ : Set M), OrientedBase k) := ⟨fun x => x.2.elim, continuous_of_discreteTopology⟩
  have hE (z : γ.projection ⁻¹' (∅ : Set M)) : False := z.2
  let f₀ : MicrobundleMap (γ.restrict ∅) ξ φ₀ :=
    { domain := ∅
      isOpen_domain := isOpen_empty
      section_mem := fun x => x.2.elim
      toFun := fun z => (hE z).elim
      continuousOn := continuousOn_empty _
      section_eq := fun x => x.2.elim
      projection_eq := fun z hz => hz.elim
      isOpenEmbedding_fiber := fun x => x.2.elim }
  obtain ⟨g, F, -, -, hF⟩ := exists_classifyingMap_orientedUniversalTopologicalMicrobundle k γ O hM
    ∅ ∅ isClosed_empty isOpen_empty (empty_subset _) φ₀ f₀ fun x => x.2.elim
  obtain ⟨U, -, hUF, h₁, h₁p, h₁s, h₁d⟩ := exists_straightening (d := d) γ ξ
    (orientedUniversalNeighborhood k) rfl hM g F isOpen_univ fun _ => mem_univ _
  obtain ⟨h₂, h₂p, h₂s, h₂d⟩ := kisterMazur_unique_germ γ hM Uγ U
  let h₀ : E ≃ₜ Uγ.total := (Homeomorph.Set.univ E).symm.trans (Homeomorph.setCongr hUγ.symm)
  have h₀v (z : E) : (h₀ z).1 = z := rfl
  let h : E ≃ₜ PullbackTotal ξ g := (h₀.trans h₂).trans h₁
  have hhp (z : E) : (h z).1.1 = γ.projection z :=
    (h₁p _).trans (h₂p (h₀ z))
  have h₂σ (x : M) : h₂ (h₀ (γ.sectionMap x)) = ⟨γ.sectionMap x, U.section_mem x⟩ := by
    refine Subtype.ext ?_
    have e : h₀ (γ.sectionMap x) = ⟨γ.sectionMap x, Uγ.section_mem x⟩ := Subtype.ext rfl
    rw [e]
    exact h₂s x
  refine ⟨g, h, hhp, fun x => ?_, fun x s hs hpos => ?_⟩
  · change (h₁ (h₂ (h₀ (γ.sectionMap x)))).1 = _
    rw [h₂σ]
    exact h₁s x
  let s₀ : (Fin k → ℝ) → Uγ.total := fun v => h₀ (s v)
  have hs₀c : Continuous s₀ := h₀.continuous.comp hs.continuous
  have hs₀i : Function.Injective s₀ := h₀.injective.comp hs.injective
  have hs₀0 : (s₀ 0).1 = γ.sectionMap x := hs.zero
  let t : (Fin k → ℝ) → U.total := fun v => h₂ (s₀ v)
  have htc : Continuous t := h₂.continuous.comp hs₀c
  have hti : Function.Injective t := h₂.injective.comp hs₀i
  have htp (v) : γ.projection (t v).1 = x := (h₂p (s₀ v)).trans (hs.projection v)
  have ht0 : (t 0).1 = γ.sectionMap x := by
    have e : s₀ 0 = h₀ (γ.sectionMap x) := congrArg h₀ hs.zero
    change (h₂ (s₀ 0)).1 = _
    rw [e, h₂σ]
  have htf : IsFiberFrame γ x (fun v => (t v).1) :=
    ⟨continuous_subtype_val.comp htc, htp, ht0, Subtype.val_injective.comp hti⟩
  have htpos : O.Positive x (fun v => (t v).1) := by
    intro i hi
    have e := h₂d x s₀ hs₀c hs₀i hs.projection hs₀0 (fun z => (O.chart i z).2) (O.chart i).source
      (O.chart i).open_source hi (continuous_snd.comp_continuousOn (O.chart i).continuousOn)
      (fun a ha b hb e => (O.chart i).injOn ha.1 hb.1 (Prod.ext
        (by rw [O.projection i a ha.1, O.projection i b hb.1, ha.2, hb.2]) e))
      (congrArg Prod.snd (O.zero i x hi))
    exact e.trans (hpos i hi)
  have htF (v) : (t v).1 ∈ F.domain := hUF (t v).2
  have hFpos := hF x (fun v => (t v).1) htF htf htpos
  obtain ⟨c, hb, hc⟩ := exists_orientedChart (g x)
  have hFz : IsZeroFrame (g x) (fun v => F.toFun (t v).1) := by
    refine ⟨F.continuousOn.comp_continuous (continuous_subtype_val.comp htc) htF,
      fun v => ?_, ?_, fun v w e => ?_⟩
    · exact (F.projection_eq _ (htF v)).trans (congrArg g (htp v))
    · change F.toFun (t 0).1 = _
      rw [ht0]
      exact F.section_eq x
    · have hinj := (F.isOpenEmbedding_fiber x).injective
      have := @hinj ⟨⟨(t v).1, htF v⟩, htp v⟩ ⟨⟨(t w).1, htF w⟩, htp w⟩ (Subtype.ext e)
      exact hti (Subtype.ext (congrArg (fun a => a.1.1) this))
  have hhz : IsZeroFrame (g x) (fun v => (h (s v)).1.2) := by
    have hfib (v) : ξ.projection (h (s v)).1.2 = g x := by
      rw [← (h (s v)).2, hhp, hs.projection]
    refine ⟨(continuous_snd.comp continuous_subtype_val).comp (h.continuous.comp hs.continuous),
      hfib, ?_, fun v w e => ?_⟩
    · change (h (s 0)).1.2 = _
      have e : h (s 0) = h (γ.sectionMap x) := congrArg h hs.zero
      rw [e]
      change (h₁ (h₂ (h₀ (γ.sectionMap x)))).1.2 = _
      rw [h₂σ]
      exact congrArg Prod.snd (h₁s x)
    · refine hs.injective (h.injective (Subtype.ext (Prod.ext ?_ e)))
      rw [hhp, hhp, hs.projection, hs.projection]
  have hzero : c.coord (ξ.sectionMap (g x)) = (g x, 0) := by
    obtain ⟨y, hy⟩ : ∃ y, y = g x := ⟨_, rfl⟩
    rw [← hy] at hb ⊢
    obtain ⟨⟨n, z, u⟩, rfl⟩ := Quot.mk_surjective y
    change c.coord ((orientedUniversalTwist k).point n z u 0) =
      (realizationModelMk (orientedBundleClassifyingSimplicialSet k) n z u, 0)
    rw [c.coord_point n z u 0 hb, c.F_zero]
  have htot : ξ.sectionMap (g x) ∈ c.totalSet := by
    change (orientedUniversalTwist k).projection
      ((orientedUniversalTwist k).zeroSection (g x)) ∈ c.baseSet
    rwa [(orientedUniversalTwist k).projection_zeroSection]
  have hcoord : ContinuousOn (fun z => (c.coord z).2) c.totalSet :=
    continuous_snd.comp_continuousOn c.continuousOn_coord
  have hinj : InjOn (fun z => (c.coord z).2) (c.totalSet ∩ ξ.projection ⁻¹' {g x}) := by
    intro a ha b hb' e
    have e' : c.coord a = c.coord b := by
      refine Prod.ext ?_ e
      rw [c.coord_fst, c.coord_fst]
      exact ha.2.trans hb'.2.symm
    rw [← c.inverse_coord a ha.1, ← c.inverse_coord b hb'.1, e']
  have e := h₁d x t htc hti htp ht0 (fun z => (c.coord z).2) c.totalSet c.isOpen_totalSet htot
    hcoord hinj (congrArg Prod.snd hzero)
  exact (fiberPositive_iff c hc hb hhz).mpr (e.trans ((fiberPositive_iff c hc hb hFz).mp hFpos))

def thomTotalMap {B E E' X : Type} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] {H : Type} [TopologicalSpace H] [Zero H]
    (ξ : TopologicalMicrobundle B E H) (ξ' : TopologicalMicrobundle B E' H) (a : E → E') :
    MicrobundleThomSpace (ξ.prodSpace X) → MicrobundleThomSpace (ξ'.prodSpace X) :=
  Option.map (Prod.map a id)

theorem continuous_thomTotalMap {B E E' X : Type} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] {H : Type} [TopologicalSpace H] [Zero H]
    (ξ : TopologicalMicrobundle B E H) (ξ' : TopologicalMicrobundle B E' H) (a : E ≃ₜ E')
    (ha : ∀ z, ξ'.projection (a z) = ξ.projection z) :
    Continuous (thomTotalMap (X := X) ξ ξ' a) := by
  refine continuous_def.mpr fun U hU => ?_
  refine ⟨hU.1.preimage (a.prodCongr (Homeomorph.refl X)).continuous, fun hinf => ?_⟩
  have hD : IsProperMap ((of (ξ'.prodSpace X) ⁻¹' U)ᶜ.domRestrict (ξ'.prodSpace X).projection) :=
    hU.2 hinf
  let A := (of (ξ'.prodSpace X) ⁻¹' U)ᶜ
  let A' := (a.prodCongr (Homeomorph.refl X)) ⁻¹' A
  let m : A' ≃ₜ A := (a.prodCongr (Homeomorph.refl X)).subtype fun _ => Iff.rfl
  have e : A'.domRestrict (ξ.prodSpace X).projection =
      A.domRestrict (ξ'.prodSpace X).projection ∘ m := by
    funext q
    exact Prod.ext (ha q.1.1).symm rfl
  change IsProperMap (A'.domRestrict (ξ.prodSpace X).projection)
  rw [e]
  exact hD.comp m.isProperMap

def thomFiberwiseHomeomorph {B E E' X : Type} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] {H : Type} [TopologicalSpace H] [Zero H]
    (ξ : TopologicalMicrobundle B E H) (ξ' : TopologicalMicrobundle B E' H) (h : E ≃ₜ E')
    (hp : ∀ z, ξ'.projection (h z) = ξ.projection z) :
    MicrobundleThomSpace (ξ.prodSpace X) ≃ₜ MicrobundleThomSpace (ξ'.prodSpace X) where
  toFun := thomTotalMap ξ ξ' h
  invFun := thomTotalMap ξ' ξ h.symm
  left_inv w := by
    change Option.map (Prod.map h.symm id) (Option.map (Prod.map h id) w) = w
    refine (Option.map_map _ _ _).trans ?_
    have e : Prod.map h.symm (id : X → X) ∘ Prod.map h id = id :=
      funext fun q => Prod.ext (h.symm_apply_apply q.1) rfl
    rw [e]
    exact congrFun Option.map_id w
  right_inv w := by
    change Option.map (Prod.map h id) (Option.map (Prod.map h.symm id) w) = w
    refine (Option.map_map _ _ _).trans ?_
    have e : Prod.map h (id : X → X) ∘ Prod.map h.symm id = id :=
      funext fun q => Prod.ext (h.apply_symm_apply q.1) rfl
    rw [e]
    exact congrFun Option.map_id w
  continuous_toFun := continuous_thomTotalMap ξ ξ' h hp
  continuous_invFun := continuous_thomTotalMap ξ' ξ h.symm fun z => by
    rw [← hp, h.apply_symm_apply]

end Novikov
