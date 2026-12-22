module

public import Novikov.TopologicalBordism.Thom.Connectivity
public import Novikov.TopologicalBordism.Thom.Surjectivity
public import Novikov.TopologicalBordism.Thom.RationalSurjectivity
public import Novikov.TopologicalBordism.RationalOrientation
public import Novikov.SymmetricSignatureAssemblyPreimage
public import Novikov.Microbundle.Basic

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set Topology Convexity
open OAI.Topology.SingularHomology OAI.Topology.HomotopyGroup Novikov.Serre
open scoped Simplicial Classical unitInterval

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

theorem rationalSingularOAIEquiv_commutes_boundary (X : TopCat.{0}) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) (n + 1)) :
    rationalSingularOAIEquiv X n (freeSimplicialBoundary (TopCat.toSSet.obj X) n c) =
      Chains.boundary ℚ n (rationalSingularOAIEquiv X (n + 1) c) := by
  have h := ConcreteCategory.congr_hom ((rationalSingularOAI_iso X).hom.comm (n + 1) n) c
  rw [oaiIntegralChain_d, freeSimplicialComplex_d] at h
  exact h.symm

theorem rationalSingularOAIEquiv_commutes_push {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    rationalSingularOAIEquiv Y n (freeSimplicialMap (TopCat.toSSet.map f) n c) =
      Chains.push ℚ f.hom n (rationalSingularOAIEquiv X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    have hs (Z : TopCat.{0}) (t : (TopCat.toSSet.obj Z) _⦋n⦌) :
        rationalSingularOAIEquiv Z n (Finsupp.single t a) =
          a • Chains.generator (integralSingularSimplexEquiv Z n t) := by
      change Finsupp.domLCongr (integralSingularSimplexEquiv Z n) (Finsupp.single t a) = _
      rw [Finsupp.domLCongr_single]
      simp [Chains.generator, Finsupp.smul_single]
    rw [freeSimplicialMap_single, hs, hs, map_smul, Chains.push_generator,
      integralSingularSimplexEquiv_natural]

theorem ThomChart.baseChange {E E' B B' : TopCat.{0}} {π : E ⟶ B} {π' : E' ⟶ B'} {A : Set E}
    {A' : Set E'} {k : ℕ} {ι : B → (euclideanSpace k ⟶ E)} {ι' : B' → (euclideanSpace k ⟶ E')}
    (Φ : E' ⟶ E) (g : B' ⟶ B) (hΦ : ∀ z, π (Φ z) = g (π' z)) (hA : ∀ z, z ∈ A' ↔ Φ z ∈ A)
    (hι : ∀ b v, Φ (ι' b v) = ι (g b) v) (hπι : ∀ b v, π' (ι' b v) = b)
    (lift : C({p : B' × E // g p.1 = π p.2}, E'))
    (hlift₁ : ∀ p, π' (lift p) = p.1.1) (hlift₂ : ∀ p, Φ (lift p) = p.1.2)
    (hlift : ∀ z, lift ⟨(π' z, Φ z), (hΦ z).symm⟩ = z) {W : Set B} (c : ThomChart π A k ι W) :
    Nonempty (ThomChart π' A' k ι' (g ⁻¹' W)) := by
  let base : (g ⁻¹' W) × (Fin k → ℝ) → W × (Fin k → ℝ) := fun p => (⟨g p.1.1, p.1.2⟩, p.2)
  have hbase : Continuous base :=
    ((g.hom.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  have hcomp (p : (g ⁻¹' W) × (Fin k → ℝ)) : g p.1.1 = π (c.map (base p)) :=
    (c.projection (base p).1 (base p).2).symm
  let m : (g ⁻¹' W) × (Fin k → ℝ) → E' := fun p =>
    lift ⟨(p.1.1, c.map (base p)), hcomp p⟩
  have hm : Continuous m := lift.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk
      (c.map.hom.continuous.comp hbase)).subtype_mk _)
  have hmπ (p) : π' (m p) = p.1.1 := hlift₁ _
  have hmΦ (p) : Φ (m p) = c.map (base p) := hlift₂ _
  have hemb : IsEmbedding m := by
    let r : E' → B' × E := fun z => (π' z, Φ z)
    have hr : Continuous r := π'.hom.continuous.prodMk Φ.hom.continuous
    refine IsEmbedding.of_comp hm hr ?_
    have hgraph : IsEmbedding fun p : (g ⁻¹' W) × (Fin k → ℝ) => (p.1, base p) := by
      refine IsEmbedding.of_comp (continuous_fst.prodMk hbase)
        (g := fun q : (g ⁻¹' W) × (W × (Fin k → ℝ)) => (q.1, q.2.2))
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) ?_
      exact IsEmbedding.id
    have h : r ∘ m = Prod.map (Subtype.val : (g ⁻¹' W) → B') c.map ∘ fun p => (p.1, base p) :=
      funext fun p => Prod.ext (hmπ p) (hmΦ p)
    rw [h]
    exact (IsEmbedding.subtypeVal.prodMap c.isEmbedding).comp hgraph
  refine ⟨{ map := TopCat.ofHom ⟨m, hm⟩
            isEmbedding := hemb
            range_map := ?_
            projection := fun w v => hmπ (w, v)
            mem_iff := fun w v => ?_
            fiberClass := c.fiberClass
            fiberClass_ne := c.fiberClass_ne
            fiber := fun w => ?_ }⟩
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      change g (π' (m p)) ∈ W
      rw [hmπ]
      exact p.1.2
    · intro hz
      have h : Φ z ∈ range c.map := by
        rw [c.range_map]
        change π (Φ z) ∈ W
        rw [hΦ]
        exact hz
      obtain ⟨⟨u, v⟩, hu⟩ := h
      have hu1 : (u : B) = g (π' z) := by
        rw [← hΦ, ← hu]
        exact (c.projection u v).symm
      refine ⟨(⟨π' z, hz⟩, v), ?_⟩
      have e : c.map (base (⟨π' z, hz⟩, v)) = Φ z :=
        (congrArg (fun w => c.map (w, v)) (Subtype.ext hu1.symm)).trans hu
      refine Eq.trans ?_ (hlift z)
      exact congrArg lift (Subtype.ext (Prod.ext rfl e))
  · change m (w, v) ∈ A' ↔ v ≠ 0
    rw [hA, hmΦ]
    exact c.mem_iff _ v
  · obtain ⟨F, hF, hFm, hFc⟩ := c.fiber ⟨g w.1, w.2⟩
    refine ⟨F, fun v => ?_, hFm, hFc⟩
    change lift ⟨(w.1, c.map (base (w, F v))), hcomp (w, F v)⟩ = ι' w.1 v
    refine Eq.trans ?_ (hlift (ι' w.1 v))
    refine congrArg lift (Subtype.ext (Prod.ext (hπι _ _).symm ?_))
    change c.map (⟨g w.1, w.2⟩, F v) = Φ (ι' w.1 v)
    rw [hF, hι]

section Pullback

variable {T : SSet.{0}} {E B' X : Type} [TopologicalSpace E] [TopologicalSpace B']
  [TopologicalSpace X] {k : ℕ} {ξ : TopologicalMicrobundle (RealizationModel T) E (Fin k → ℝ)}

theorem isClosed_fibreProduct_realization [CompactSpace B'] (g : C(B', RealizationModel T))
    (q : C(E, RealizationModel T)) : IsClosed (Set.ofPred fun p : B' × E => g p.1 = q p.2) := by
  obtain ⟨A, hAfin, hA⟩ :=
    realizationModel_compact_finite_subcomplex T (isCompact_range g.continuous)
  have hι := realizationModel_subcomplex_closedEmbedding A
  have : CompactSpace (RealizationModel (A : SSet.{0})) :=
    realizationModel_compactSpace_of_finite (A : SSet.{0})
  have : T2Space (SSet.toTop.obj (A : SSet.{0})) :=
    OAI.Thomason.Construction.RealizationPrism.finite_realization_t2Space _
  have : T2Space (RealizationModel (A : SSet.{0})) :=
    (TopCat.homeoOfIso (realizationModelIso (A : SSet.{0}))).t2Space
  let K : Set (RealizationModel T) := range (realizationModelMap A.ι)
  have : T2Space K := hι.isEmbedding.toHomeomorph.t2Space
  let S : Set (B' × E) := (fun p => q p.2) ⁻¹' K
  have hS : IsClosed S := hι.isClosed_range.preimage (q.continuous.comp continuous_snd)
  let a : S → K := fun p => ⟨g p.1.1, hA (mem_range_self _)⟩
  let b : S → K := fun p => ⟨q p.1.2, p.2⟩
  have ha : Continuous a :=
    (g.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  have hb : Continuous b :=
    (q.continuous.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have h : (Set.ofPred fun p : B' × E => g p.1 = q p.2) =
      Subtype.val '' (Set.ofPred fun p : S => a p = b p) := by
    ext p
    constructor
    · intro hp
      have hpS : p ∈ S := by
        change q p.2 ∈ K
        rw [← show g p.1 = q p.2 from hp]
        exact hA (mem_range_self _)
      exact ⟨⟨p, hpS⟩, Subtype.ext hp, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact congrArg Subtype.val hw
  rw [h]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq ha hb)

variable (ξ) in
def thomPullbackMap (g : C(B', RealizationModel T)) (X : Type) [TopologicalSpace X] :
    MicrobundleThomSpace ((ξ.comap g).prodSpace X) → MicrobundleThomSpace (ξ.prodSpace X) :=
  Option.map fun q => (q.1.1.2, q.2)

theorem continuous_thomPullbackMap [CompactSpace B'] [T2Space B'] [CompactSpace X] [T2Space X]
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    (g : C(B', RealizationModel T)) : Continuous (thomPullbackMap ξ g X) := by
  have := realizationModel_t1Space T
  have := t1Space_total_of_radialChart hξ
  refine continuous_def.mpr fun U hU => ?_
  let Φ : {z : B' × E // g z.1 = ξ.projection z.2} × X → E × X := fun q => (q.1.1.2, q.2)
  have hΦ : Continuous Φ := ((continuous_snd.comp continuous_subtype_val).comp
    continuous_fst).prodMk continuous_snd
  refine ⟨hU.1.preimage hΦ, fun h => ?_⟩
  have hinf : infinity (ξ.prodSpace X) ∈ U := h
  let D : Set (E × X) := (of (ξ.prodSpace X) ⁻¹' U)ᶜ
  have hD : IsProperMap (D.domRestrict (ξ.prodSpace X).projection) := hU.2 hinf
  change ProperOver ((ξ.comap g).prodSpace X) (Φ ⁻¹' D)
  let g' : B' × X → RealizationModel T × X := Prod.map g id
  have hg' : Continuous g' := g.continuous.prodMap continuous_id
  let D' : Set (E × X) := D ∩ (ξ.prodSpace X).projection ⁻¹' range g'
  have hD' : IsCompact D' := by
    have h1 := (hD.isCompact_preimage (isCompact_range hg')).image continuous_subtype_val
    have e : Subtype.val '' (D.domRestrict (ξ.prodSpace X).projection ⁻¹' range g') = D' := by
      ext d
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      · rintro ⟨hd, hx⟩
        exact ⟨⟨d, hd⟩, hx, rfl⟩
    rwa [e] at h1
  let em : {z : B' × E // g z.1 = ξ.projection z.2} × X → B' × (E × X) :=
    fun q => (q.1.1.1, Φ q)
  have hem : IsEmbedding em := by
    have h : IsEmbedding fun q : {z : B' × E // g z.1 = ξ.projection z.2} × X =>
        ((q.1.1.1, q.1.1.2), q.2) := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
    exact (Homeomorph.prodAssoc B' E X).isEmbedding.comp h
  have himage : em '' (Φ ⁻¹' D) =
      (univ ×ˢ D') ∩ (fun p : B' × (E × X) => (p.1, p.2.1)) ⁻¹'
        (Set.ofPred fun p : B' × E => g p.1 = ξ.projection p.2) := by
    ext ⟨b, d⟩
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      refine ⟨⟨mem_univ _, hq, ⟨(q.1.1.1, q.2), ?_⟩⟩, q.1.2⟩
      exact Prod.ext q.1.2 rfl
    · rintro ⟨⟨-, hd, -⟩, hb⟩
      exact ⟨(⟨(b, d.1), hb⟩, d.2), hd, rfl⟩
  have hcpt : IsCompact (Φ ⁻¹' D) := by
    refine hem.isCompact_iff.mpr ?_
    rw [himage]
    refine (isCompact_univ.prod hD').inter_right ?_
    exact (isClosed_fibreProduct_realization g ξ.projection).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have : CompactSpace (Φ ⁻¹' D) := isCompact_iff_compactSpace.mp hcpt
  exact (continuous_restrict_projection ((ξ.comap g).prodSpace X) (Φ ⁻¹' D)).isProperMap

def RadialChart.comap (g : C(B', RealizationModel T))
    (j : RadialChart ξ.projection ξ.sectionMap k) :
    RadialChart (ξ.comap g).projection (ξ.comap g).sectionMap k where
  base := g ⁻¹' j.base
  isOpen_base := j.isOpen_base.preimage g.continuous
  equiv :=
    { toFun := fun z => (⟨z.1.1.1, z.2⟩, j.coordinate z.1.1.2 (by
          have h : g z.1.1.1 ∈ j.base := z.2
          rwa [z.1.2] at h))
      invFun := fun p =>
        ⟨⟨(p.1.1, (j.equiv.symm (⟨g p.1.1, p.1.2⟩, p.2)).1),
          (j.projection_symm ⟨g p.1.1, p.1.2⟩ p.2).symm⟩, p.1.2⟩
      left_inv := fun z => by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        have h : g z.1.1.1 ∈ j.base := z.2
        have hz : ξ.projection z.1.1.2 ∈ j.base := by rwa [z.1.2] at h
        change (j.equiv.symm (⟨g z.1.1.1, h⟩, j.coordinate z.1.1.2 hz)).1 = z.1.1.2
        refine Eq.trans ?_ (j.symm_coordinate z.1.1.2 hz)
        exact congrArg (fun b => (j.equiv.symm (b, j.coordinate z.1.1.2 hz)).1) (Subtype.ext z.1.2)
      right_inv := fun p => Prod.ext rfl (j.coordinate_symm _ _ _)
      continuous_toFun := by
        refine Continuous.prodMk (((continuous_fst.comp continuous_subtype_val).comp
          continuous_subtype_val).subtype_mk _) ?_
        have h : Continuous fun z : (ξ.comap g).projection ⁻¹' (g ⁻¹' j.base) =>
            j.equiv ⟨z.1.1.2, by
              have h : g z.1.1.1 ∈ j.base := z.2
              rwa [z.1.2] at h⟩ :=
          j.equiv.continuous.comp (((continuous_snd.comp continuous_subtype_val).comp
            continuous_subtype_val).subtype_mk _)
        exact continuous_snd.comp h
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
          (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp
            (j.equiv.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd)))) _) _
        exact (g.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _ }
  projection _ := rfl
  zero b := by
    refine ⟨b.2, ?_⟩
    obtain ⟨h', e⟩ := j.zero ⟨g b.1, b.2⟩
    refine Prod.ext rfl ?_
    have h₂ := congrArg Prod.snd e
    exact h₂

theorem exists_radialChart_comap
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    (g : C(B', RealizationModel T)) (b : B') :
    ∃ j : RadialChart (ξ.comap g).projection (ξ.comap g).sectionMap k, b ∈ j.base := by
  obtain ⟨j, hj⟩ := hξ (g b)
  exact ⟨RadialChart.comap g j, hj⟩

theorem range_section_comap (g : C(B', RealizationModel T)) :
    range (ξ.comap g).sectionMap = (fun z => z.1.2) ⁻¹' range ξ.sectionMap := by
  ext z
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨g b, rfl⟩
  · rintro ⟨b, hb⟩
    refine ⟨z.1.1, Subtype.ext (Prod.ext rfl ?_)⟩
    have h : b = g z.1.1 := by
      exact (z.2.trans ((congrArg ξ.projection hb).symm.trans (ξ.projection_section b))).symm
    change ξ.sectionMap (g z.1.1) = z.1.2
    rw [← h, hb]

end Pullback

theorem exists_boundary_in_complement_zeroSection {B E X : Type} [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace X] {k : ℕ}
    {ξ : TopologicalMicrobundle B E (Fin k → ℝ)} (hc : ThomContractible ξ X) (n : ℕ)
    (z : freeSimplicialChain (TopCat.toSSet.obj
      (TopCat.of (MicrobundleThomSpace (ξ.prodSpace X)))) (n + 1))
    (hz : z ∈ insideChainDegree (X := TopCat.of (MicrobundleThomSpace (ξ.prodSpace X)))
      (zeroSection (ξ.prodSpace X))ᶜ (n + 1))
    (hzc : freeSimplicialBoundary (TopCat.toSSet.obj
      (TopCat.of (MicrobundleThomSpace (ξ.prodSpace X)))) n z = 0) :
    ∃ v ∈ insideChainDegree (X := TopCat.of (MicrobundleThomSpace (ξ.prodSpace X)))
        (zeroSection (ξ.prodSpace X))ᶜ (n + 2),
      freeSimplicialBoundary (TopCat.toSSet.obj
        (TopCat.of (MicrobundleThomSpace (ξ.prodSpace X)))) (n + 1) v = z := by
  refine exists_boundary_of_compact_nullhomotopy
    (Y := TopCat.of (MicrobundleThomSpace (ξ.prodSpace X))) (zeroSection (ξ.prodSpace X))ᶜ
    (zeroSection (ξ.prodSpace X))ᶜ (fun C hC hCW => ?_) n z hz hzc
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨H, h0, h1, -, hav⟩ := hc C ⟨Subtype.val, continuous_subtype_val⟩ fun s => hCW s.2
  refine ⟨hCW, ⟨infinity (ξ.prodSpace X), infinity_notMem_zeroSection _⟩, ⟨?_⟩⟩
  exact
    { toFun := fun p => ⟨H p, hav p.1 p.2⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left := fun s => Subtype.ext (h0 s)
      map_one_left := fun s => Subtype.ext (h1 s) }

section Surjectivity

variable {T : SSet.{0}} {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {k : ℕ}
  {ξ : TopologicalMicrobundle (RealizationModel T) E (Fin k → ℝ)}

theorem thomChart_pullback_prod {B' : Type} [TopologicalSpace B']
    (ι : RealizationModel T → (euclideanSpace k ⟶ TopCat.of E))
    (hcharts : ∀ b : RealizationModel T, ∃ W : Set (RealizationModel T), IsOpen W ∧ b ∈ W ∧
      Nonempty (ThomChart (TopCat.ofHom ξ.projection : TopCat.of E ⟶ TopCat.of (RealizationModel T))
        ((range ξ.sectionMap)ᶜ : Set (TopCat.of E)) k ι (B := TopCat.of (RealizationModel T)) W))
    (g : C(B', RealizationModel T))
    (A₂ : Set (TopCat.of ({z : B' × E // g z.1 = ξ.projection z.2} × X)))
    (hA₂ : ∀ q, q ∈ A₂ ↔ q.1.1.2 ∉ range ξ.sectionMap)
    (ι₂ : TopCat.of (B' × X) →
      (euclideanSpace k ⟶ TopCat.of ({z : B' × E // g z.1 = ξ.projection z.2} × X)))
    (hι₂ : ∀ b v, (ι₂ b v).1.1 = (b.1, ι (g b.1) v) ∧ (ι₂ b v).2 = b.2)
    (b : TopCat.of (B' × X)) :
    ∃ W : Set (TopCat.of (B' × X)), IsOpen W ∧ b ∈ W ∧ Nonempty (ThomChart
      (TopCat.ofHom ((ξ.comap g).prodSpace X).projection :
        TopCat.of ({z : B' × E // g z.1 = ξ.projection z.2} × X) ⟶ TopCat.of (B' × X))
      A₂ k ι₂ (B := TopCat.of (B' × X)) W) := by
  obtain ⟨W, hW, hb, ⟨c⟩⟩ := hcharts (g b.1)
  let Φ : TopCat.of ({z : B' × E // g z.1 = ξ.projection z.2} × X) ⟶ TopCat.of E :=
    TopCat.ofHom ⟨fun q => q.1.1.2,
      (continuous_snd.comp continuous_subtype_val).comp continuous_fst⟩
  let γ : TopCat.of (B' × X) ⟶ TopCat.of (RealizationModel T) :=
    TopCat.ofHom ⟨fun p => g p.1, g.continuous.comp continuous_fst⟩
  refine ⟨γ ⁻¹' W, hW.preimage γ.hom.continuous, hb, ?_⟩
  refine ThomChart.baseChange (E := TopCat.of E) (B := TopCat.of (RealizationModel T))
    (π := TopCat.ofHom ξ.projection) (A := (range ξ.sectionMap)ᶜ) (ι := ι)
    (π' := TopCat.ofHom ((ξ.comap g).prodSpace X).projection) (A' := A₂) (ι' := ι₂) Φ γ
    (fun q => q.1.2.symm) (fun q => hA₂ q) (fun b v => congrArg Prod.snd (hι₂ b v).1)
    (fun b v => by
      have h : (((ι₂ b v).1.1.1, (ι₂ b v).2) : B' × X) = (show B' × X from b) :=
        Prod.ext (by
          change (ι₂ b v).1.1.1 = b.1
          rw [(hι₂ b v).1]) (hι₂ b v).2
      exact h)
    ⟨fun p => (⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2), ?_⟩ (fun p => rfl) (fun p => rfl)
    (fun _ => rfl) c
  exact ((((continuous_fst.comp continuous_fst).comp continuous_subtype_val).prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_fst).comp continuous_subtype_val)

variable [CompactSpace X] [T2Space X]

theorem exists_zsmul_thomSphere (hr : IsClosed (range ξ.sectionMap))
    (hξ : ∀ b, ∃ j : RadialChart ξ.projection ξ.sectionMap k, b ∈ j.base)
    (ι : RealizationModel T → (euclideanSpace k ⟶ TopCat.of E))
    (hπ : ∀ b v, ξ.projection (ι b v) = b)
    (hA : ∀ b v, v ≠ 0 → ι b v ∉ range ξ.sectionMap)
    (hcharts : ∀ b : RealizationModel T, ∃ W : Set (RealizationModel T), IsOpen W ∧ b ∈ W ∧
      Nonempty (ThomChart (TopCat.ofHom ξ.projection : TopCat.of E ⟶ TopCat.of (RealizationModel T))
        ((range ξ.sectionMap)ᶜ : Set (TopCat.of E)) k ι (B := TopCat.of (RealizationModel T)) W))
    {B₀ : Type} [TopologicalSpace B₀] [CompactSpace B₀] [T2Space B₀]
    (g₀ : C(B₀, RealizationModel T)) (n m : ℕ) (hkm : k + m = n + 2) (hm : m + 1 < k)
    (α₀ : BasedSimplex (infinity ((ξ.comap g₀).prodSpace X)) (n + 2)) :
    ∃ x₀ : relativeSingularDegree (∅ : Set (TopCat.of (B₀ × X))) m,
      chainD (relativeSingularComplex (∅ : Set (TopCat.of (B₀ × X)))) m (m - 1) x₀ = 0 ∧
      ∀ (B' : Type) [TopologicalSpace B'] [CompactSpace B'] [T2Space B']
        (g : C(B', RealizationModel T))
        (x' : relativeSingularDegree (∅ : Set (TopCat.of (B' × X))) m),
        chainD (relativeSingularComplex (∅ : Set (TopCat.of (B' × X)))) m (m - 1) x' = 0 →
        (∃ w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of (RealizationModel T × X))) (m + 1),
          freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of (RealizationModel T × X))) m w =
            freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom
              ⟨Prod.map g id, g.continuous.prodMap continuous_id⟩ :
                TopCat.of (B' × X) ⟶ TopCat.of (RealizationModel T × X))) m x'.1 -
            freeSimplicialMap (TopCat.toSSet.map (TopCat.ofHom
              ⟨Prod.map g₀ id, g₀.continuous.prodMap continuous_id⟩ :
                TopCat.of (B₀ × X) ⟶ TopCat.of (RealizationModel T × X))) m x₀.1) →
        ∃ M : ℤ, M ≠ 0 ∧ ∃ β : BasedSimplex.HomotopyClasses
            (infinity ((ξ.comap g).prodSpace X)) (n + 2),
          basedClassMap ⟨thomPullbackMap ξ g X, continuous_thomPullbackMap hξ g⟩
              (infinity ((ξ.comap g).prodSpace X)) n β =
            M • (basedMap ⟨thomPullbackMap ξ g₀ X, continuous_thomPullbackMap hξ g₀⟩
              (infinity ((ξ.comap g₀).prodSpace X)) α₀).homotopyClass := by
  let η := ξ.prodSpace X
  let η₀ := (ξ.comap g₀).prodSpace X
  let E₁ : TopCat.{0} := TopCat.of (E × X)
  let B₁ : TopCat.{0} := TopCat.of (RealizationModel T × X)
  let E₀ : TopCat.{0} := TopCat.of ({z : B₀ × E // g₀ z.1 = ξ.projection z.2} × X)
  let Y : TopCat.{0} := TopCat.of (MicrobundleThomSpace η)
  let Y₀ : TopCat.{0} := TopCat.of (MicrobundleThomSpace η₀)
  let π₁ : E₁ ⟶ B₁ := TopCat.ofHom η.projection
  let π₀ : E₀ ⟶ TopCat.of (B₀ × X) := TopCat.ofHom η₀.projection
  let o : E₁ ⟶ Y := TopCat.ofHom ⟨of η, (isOpenEmbedding_of η).continuous⟩
  let o₀ : E₀ ⟶ Y₀ := TopCat.ofHom ⟨of η₀, (isOpenEmbedding_of η₀).continuous⟩
  let T₀ : Y₀ ⟶ Y := TopCat.ofHom ⟨thomPullbackMap ξ g₀ X, continuous_thomPullbackMap hξ g₀⟩
  let f₀ : E₀ ⟶ E₁ := TopCat.ofHom ⟨fun q => (q.1.1.2, q.2),
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd⟩
  let h₀ : TopCat.of (B₀ × X) ⟶ B₁ :=
    TopCat.ofHom ⟨Prod.map g₀ id, g₀.continuous.prodMap continuous_id⟩
  let V : Set Y := (zeroSection η)ᶜ
  let V₀ : Set Y₀ := (zeroSection η₀)ᶜ
  have hr₀ : IsClosed (range (ξ.comap g₀).sectionMap) := by
    rw [range_section_comap]
    exact hr.preimage (continuous_snd.comp continuous_subtype_val)
  have hξ₀ := exists_radialChart_comap hξ g₀
  have hcontr : ThomContractible ξ X := thomContractible_of_radialChart hξ
  have hcontr₀ : ThomContractible (ξ.comap g₀) X := thomContractible_of_compact hξ₀
  have hVopen : IsOpen V := (isClosed_zeroSection_prodSpace hr).isOpen_compl
  have hoV (q : E × X) : of η q ∈ V ↔ q.1 ∉ range ξ.sectionMap := by
    refine not_congr ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨(b, q.2), ?_⟩⟩
    · exact ⟨b.1, congrArg Prod.fst ((isOpenEmbedding_of η).injective hb)⟩
    · exact congrArg (of η) (Prod.ext hb rfl)
  have hoV₀ (q : {z : B₀ × E // g₀ z.1 = ξ.projection z.2} × X) :
      of η₀ q ∈ V₀ ↔ q.1.1.2 ∉ range ξ.sectionMap := by
    have h : q.1 ∈ range (ξ.comap g₀).sectionMap ↔ q.1.1.2 ∈ range ξ.sectionMap := by
      rw [range_section_comap]
      rfl
    rw [← h]
    refine not_congr ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨(b, q.2), ?_⟩⟩
    · exact ⟨b.1, congrArg Prod.fst ((isOpenEmbedding_of η₀).injective hb)⟩
    · exact congrArg (of η₀) (Prod.ext hb rfl)
  let ι₁ : B₁ → (euclideanSpace k ⟶ E₁) := fun b => TopCat.ofHom
    ⟨fun v => (ι b.1 v, b.2), (ι b.1).hom.continuous.prodMk continuous_const⟩
  have hπ₁ (b : B₁) (v : euclideanSpace k) : π₁ (ι₁ b v) = b := Prod.ext (hπ _ _) rfl
  have hA₁ (b : B₁) : MapsTo (ι₁ b) (euclideanPuncture k) (o ⁻¹' V) := fun v hv =>
    (hoV _).mpr (hA _ _ hv)
  have hc₁ (b : B₁) : ∃ W : Set B₁, IsOpen W ∧ b ∈ W ∧
      Nonempty (ThomChart π₁ (o ⁻¹' V) k ι₁ W) := by
    obtain ⟨W, hW, hb, ⟨c⟩⟩ := hcharts b.1
    let Φ : E₁ ⟶ TopCat.of E := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
    let γ : B₁ ⟶ TopCat.of (RealizationModel T) := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
    refine ⟨γ ⁻¹' W, hW.preimage continuous_fst, hb, ?_⟩
    refine ThomChart.baseChange (E := TopCat.of E) (B := TopCat.of (RealizationModel T))
      (π := TopCat.ofHom ξ.projection) (A := (range ξ.sectionMap)ᶜ) (ι := ι)
      (π' := π₁) (A' := o ⁻¹' V) (ι' := ι₁) Φ γ (fun _ => rfl)
      (fun q => hoV q) (fun _ _ => rfl) hπ₁
      ⟨fun p => (p.1.2, p.1.1.2), ?_⟩ (fun p => Prod.ext p.2.symm rfl) (fun _ => rfl)
      (fun _ => rfl) c
    exact (continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_fst).comp continuous_subtype_val)
  obtain ⟨φ, hφc, hφf, -⟩ := exists_thomCochain (π := π₁) (A := o ⁻¹' V) (ι := ι₁) hπ₁ hA₁ hc₁
  have hTV₀ : MapsTo T₀ V₀ V := by
    have h (p : Option ({z : B₀ × E // g₀ z.1 = ξ.projection z.2} × X))
        (hp : (show Y₀ from p) ∈ V₀) : T₀ (show Y₀ from p) ∈ V := by
      cases p with
      | none => exact infinity_notMem_zeroSection η
      | some q => exact (hoV (f₀ q)).mpr ((hoV₀ q).mp hp)
    exact fun p hp => h p hp
  have hfA₀ : MapsTo f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) := fun q hq => (hoV (f₀ q)).mpr ((hoV₀ q).mp hq)
  let z₀ := (rationalSingularOAIEquiv Y₀ (n + 2)).symm
    (sphereChain (infinity η₀) (n + 2) α₀)
  have hzθ₀ : rationalSingularOAIEquiv Y₀ (n + 2) z₀ = sphereChain (infinity η₀) (n + 2) α₀ :=
    LinearEquiv.apply_symm_apply _ _
  have hzc₀ : freeSimplicialBoundary (TopCat.toSSet.obj Y₀) (n + 1) z₀ = 0 := by
    refine (rationalSingularOAIEquiv Y₀ (n + 1)).injective ?_
    rw [rationalSingularOAIEquiv_commutes_boundary, hzθ₀, map_zero]
    exact boundary_sphereChain (infinity η₀) (n + 1) α₀
  have hcovO₀ (y : Option ({z : B₀ × E // g₀ z.1 = ξ.projection z.2} × X)) :
      (show Y₀ from y) ∈ range o₀ ∪ V₀ := by
    cases y with
    | none => exact Or.inr (infinity_notMem_zeroSection η₀)
    | some q => exact Or.inl ⟨q, rfl⟩
  have hcov₀ : (univ : Set Y₀) ⊆ range o₀ ∪ V₀ := fun y _ => hcovO₀ y
  obtain ⟨e₀, he₀, zV₀, hzV₀, w₀, hzw₀⟩ := exists_thomExcision (Y := Y₀) (E := E₀) o₀
    (isOpenEmbedding_of η₀) V₀ (isClosed_zeroSection_prodSpace hr₀).isOpen_compl hcov₀ (n + 1)
    z₀ hzc₀
  let y₀ : relativeSingularDegree (o₀ ⁻¹' V₀) (n + 2) :=
    relativeSingularProject (o₀ ⁻¹' V₀) (n + 2) e₀
  have hy₀ : chainD (relativeSingularComplex (o₀ ⁻¹' V₀)) (n + 2) (n + 1) y₀ = 0 := by
    refine (relativeSingularComplex_chainD (o₀ ⁻¹' V₀) (n + 1) y₀).trans ?_
    refine (relativeSingularBoundary_project (o₀ ⁻¹' V₀) (n + 1) e₀).trans ?_
    exact (basisProjection_eq_zero_iff _ _).mpr he₀
  let e : freeSimplicialChain (TopCat.toSSet.obj E₁) (n + 2) :=
    freeSimplicialMap (TopCat.toSSet.map f₀) (n + 2) e₀
  let y : relativeSingularDegree (o ⁻¹' V) (n + 2) :=
    relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) (n + 2) y₀
  have hye : y = relativeSingularProject (o ⁻¹' V) (n + 2) e :=
    relativePairDegreeMap_project f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) hfA₀ (n + 2) e₀
  have hy : chainD (relativeSingularComplex (o ⁻¹' V)) (n + 2) (n + 1) y = 0 := by
    have h := ConcreteCategory.congr_hom
      ((relativePairComplexMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) hfA₀).comm (n + 2) (n + 1)) y₀
    exact h.trans ((congrArg (relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) (n + 1)) hy₀).trans
      (map_zero (relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) (n + 1))))
  have key (N : ℕ) (hN : k + m = N) (y₀ : relativeSingularDegree (o₀ ⁻¹' V₀) N)
      (hy₀ : chainD (relativeSingularComplex (o₀ ⁻¹' V₀)) N (N - 1) y₀ = 0) :
      ∃ x₀ : relativeSingularDegree (∅ : Set (TopCat.of (B₀ × X))) m,
        chainD (relativeSingularComplex (∅ : Set (TopCat.of (B₀ × X)))) m (m - 1) x₀ = 0 ∧
        freeSimplicialMap (TopCat.toSSet.map h₀) m x₀.1 =
          (thomCap π₁ (o ⁻¹' V) k φ m
            (show relativeSingularDegree (o ⁻¹' V) (k + m) from
              hN ▸ relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) N y₀) :
                relativeSingularDegree (∅ : Set B₁) m).1 := by
    subst hN
    refine ⟨thomCap π₀ (o₀ ⁻¹' V₀) k
      (φ.comp (relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) k)) m y₀, ?_,
      (thomCap_natural π₁ π₀ f₀ h₀ hfA₀
        (TopCat.ext fun q => Prod.ext q.1.2.symm rfl) φ m y₀).symm⟩
    cases m with
    | zero => exact chainD_zero (relativeSingularComplex (∅ : Set (TopCat.of (B₀ × X)))) _
    | succ m =>
      have htop : y₀ ∈ (relativeInside (o₀ ⁻¹' V₀) univ).degree (k + (m + 1)) := by
        change y₀.1 ∈ Finsupp.supported ℚ ℚ (singularInside (univ : Set E₀) (k + (m + 1)))
        exact (Finsupp.mem_supported ℚ _).mpr fun s _ => subset_univ _
      have hψ (c : relativeSingularDegree (o₀ ⁻¹' V₀) (k + 1)) :
          (φ.comp (relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) k))
            (relativeSingularBoundary (o₀ ⁻¹' V₀) k c) = 0 := by
        change φ (relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) k
          (relativeSingularBoundary (o₀ ⁻¹' V₀) k c)) = 0
        rw [← relativePairDegreeMap_boundary f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) hfA₀]
        exact hφc _
      refine (thomCap_comm π₀ (o₀ ⁻¹' V₀) univ k _ (fun c _ => hψ c) m y₀ htop).trans ?_
      have h0 : chainD (relativeSingularComplex (o₀ ⁻¹' V₀)) (k + m + 1) (k + m) y₀ = 0 := hy₀
      exact (congrArg (thomCap π₀ (o₀ ⁻¹' V₀) k
        (φ.comp (relativePairDegreeMap f₀ (o₀ ⁻¹' V₀) (o ⁻¹' V) k)) m) h0).trans (map_zero _)
  obtain ⟨x₀, hx₀, hxy⟩ := key (n + 2) hkm y₀ hy₀
  refine ⟨x₀, hx₀, fun B' _ _ _ g x' hx' hw => ?_⟩
  let η' := (ξ.comap g).prodSpace X
  let E₂ : TopCat.{0} := TopCat.of ({z : B' × E // g z.1 = ξ.projection z.2} × X)
  let B₂ : TopCat.{0} := TopCat.of (B' × X)
  let Y' : TopCat.{0} := TopCat.of (MicrobundleThomSpace η')
  let π₂ : E₂ ⟶ B₂ := TopCat.ofHom η'.projection
  let o' : E₂ ⟶ Y' := TopCat.ofHom ⟨of η', (isOpenEmbedding_of η').continuous⟩
  let Tm : Y' ⟶ Y := TopCat.ofHom ⟨thomPullbackMap ξ g X, continuous_thomPullbackMap hξ g⟩
  let f : E₂ ⟶ E₁ := TopCat.ofHom ⟨fun q => (q.1.1.2, q.2),
    ((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd⟩
  let g₁ : B₂ ⟶ B₁ := TopCat.ofHom ⟨Prod.map g id, g.continuous.prodMap continuous_id⟩
  let V' : Set Y' := (zeroSection η')ᶜ
  have hr' : IsClosed (range (ξ.comap g).sectionMap) := by
    rw [range_section_comap]
    exact hr.preimage (continuous_snd.comp continuous_subtype_val)
  have hξ' := exists_radialChart_comap hξ g
  have hcontr' : ThomContractible (ξ.comap g) X := thomContractible_of_compact hξ'
  have hoV' (q : {z : B' × E // g z.1 = ξ.projection z.2} × X) :
      of η' q ∈ V' ↔ q.1.1.2 ∉ range ξ.sectionMap := by
    have h : q.1 ∈ range (ξ.comap g).sectionMap ↔ q.1.1.2 ∈ range ξ.sectionMap := by
      rw [range_section_comap]
      rfl
    rw [← h]
    refine not_congr ⟨fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ⟨(b, q.2), ?_⟩⟩
    · exact ⟨b.1, congrArg Prod.fst ((isOpenEmbedding_of η').injective hb)⟩
    · exact congrArg (of η') (Prod.ext hb rfl)
  have hgι (b : B') (v : Fin k → ℝ) : g b = ξ.projection (ι (g b) v) := (hπ (g b) v).symm
  let ι₂ : B₂ → (euclideanSpace k ⟶ E₂) := fun b => TopCat.ofHom
    ⟨fun v => (⟨(b.1, ι (g b.1) v), hgι b.1 v⟩, b.2),
      ((continuous_const.prodMk (ι (g b.1)).hom.continuous).subtype_mk _).prodMk continuous_const⟩
  have hπ₂ (b : B₂) (v : euclideanSpace k) : π₂ (ι₂ b v) = b := rfl
  have hA₂ (b : B₂) : MapsTo (ι₂ b) (euclideanPuncture k) (o' ⁻¹' V') := fun v hv =>
    (hoV' _).mpr (hA _ _ hv)
  have hfib : f ≫ π₁ = π₂ ≫ g₁ :=
    TopCat.ext fun q => Prod.ext q.1.2.symm rfl
  have hc₂ := thomChart_pullback_prod (X := X) ι hcharts g (o' ⁻¹' V') (fun q => hoV' q) ι₂
    (fun _ _ => ⟨rfl, rfl⟩)
  have hfA : MapsTo f (o' ⁻¹' V') (o ⁻¹' V) := fun q hq => (hoV (f q)).mpr ((hoV' q).mp hq)
  have hlift := exists_thomPair_lift (A := o ⁻¹' V) (A' := o' ⁻¹' V') π₁ ι₁ π₂ ι₂ f g₁ hfA hfib
    (fun _ => rfl) hπ₁ hA₁ hc₁ hπ₂ hA₂ hc₂ φ hφc hφf
  have key' (N : ℕ) (hN : k + m = N) (y : relativeSingularDegree (o ⁻¹' V) N)
      (hy : chainD (relativeSingularComplex (o ⁻¹' V)) N (N - 1) y = 0)
      (hw : ∃ w : freeSimplicialChain (TopCat.toSSet.obj B₁) (m + 1),
        freeSimplicialBoundary (TopCat.toSSet.obj B₁) m w =
          freeSimplicialMap (TopCat.toSSet.map g₁) m x'.1 -
            (thomCap π₁ (o ⁻¹' V) k φ m
              (show relativeSingularDegree (o ⁻¹' V) (k + m) from hN ▸ y) :
                relativeSingularDegree (∅ : Set B₁) m).1) :
      ∃ z' : relativeSingularDegree (o' ⁻¹' V') N,
        chainD (relativeSingularComplex (o' ⁻¹' V')) N (N - 1) z' = 0 ∧
        ∃ u : relativeSingularDegree (o ⁻¹' V) (N + 1),
          chainD (relativeSingularComplex (o ⁻¹' V)) (N + 1) N u =
            relativePairDegreeMap f (o' ⁻¹' V') (o ⁻¹' V) N z' - y := by
    subst hN
    exact hlift m y hy x' hx' hw
  obtain ⟨z', hz', u, hu⟩ := key' (n + 2) hkm y hy (by
    obtain ⟨w, hw⟩ := hw
    exact ⟨w, hw.trans (congrArg _ hxy)⟩)
  have hcovO (y : Option (E × X)) : (show Y from y) ∈ range o ∪ V := by
    cases y with
    | none => exact Or.inr (infinity_notMem_zeroSection η)
    | some q => exact Or.inl ⟨q, rfl⟩
  have hTV : MapsTo Tm V' V := by
    have h (p : Option ({z : B' × E // g z.1 = ξ.projection z.2} × X))
        (hp : (show Y' from p) ∈ V') : Tm (show Y' from p) ∈ V := by
      cases p with
      | none => exact infinity_notMem_zeroSection η
      | some q => exact (hoV (f q)).mpr ((hoV' q).mp hp)
    exact fun p hp => h p hp
  let z := freeSimplicialMap (TopCat.toSSet.map T₀) (n + 2) z₀
  let zV := freeSimplicialMap (TopCat.toSSet.map T₀) (n + 2) zV₀
  let w := freeSimplicialMap (TopCat.toSSet.map T₀) (n + 3) w₀
  have hbd (a b : SSet.{0}) (φ : a ⟶ b) (j : ℕ) (c : freeSimplicialChain a (j + 1)) :
      freeSimplicialBoundary b j (freeSimplicialMap φ (j + 1) c) =
        freeSimplicialMap φ j (freeSimplicialBoundary a j c) := by
    have h := ConcreteCategory.congr_hom ((freeSimplicialComplexMap φ).comm (j + 1) j) c
    change (freeSimplicialComplex b).d (j + 1) j (freeSimplicialMap φ (j + 1) c) =
      freeSimplicialMap φ j ((freeSimplicialComplex a).d (j + 1) j c) at h
    rwa [freeSimplicialComplex_d, freeSimplicialComplex_d] at h
  have hzθ : rationalSingularOAIEquiv Y (n + 2) z =
      sphereChain (infinity η) (n + 2) (basedMap T₀.hom (infinity η₀) α₀) := by
    refine (rationalSingularOAIEquiv_commutes_push T₀ (n + 2) z₀).trans ?_
    rw [hzθ₀]
    exact push_sphereChain T₀.hom (infinity η₀) (n + 2) α₀
  have hzc : freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) z = 0 := by
    change freeSimplicialBoundary _ (n + 1) (freeSimplicialMap _ (n + 2) z₀) = 0
    rw [hbd, hzc₀, map_zero]
  have hzV : zV ∈ insideChainDegree V (n + 2) := by
    refine linearMap_preserves_supported _ _ _ (fun s hs a => ?_) zV₀ hzV₀
    rw [freeSimplicialMap_single]
    refine Finsupp.single_mem_supported ℚ a ?_
    rintro _ ⟨t, rfl⟩
    exact hTV₀ (hs ⟨t, rfl⟩)
  have hzw : z = freeSimplicialMap (TopCat.toSSet.map o) (n + 2) e + zV +
      freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2) w := by
    change freeSimplicialMap (TopCat.toSSet.map T₀) (n + 2) z₀ = _
    have hsq (c : freeSimplicialChain (TopCat.toSSet.obj E₀) (n + 2)) :
        freeSimplicialMap (TopCat.toSSet.map T₀) (n + 2)
            (freeSimplicialMap (TopCat.toSSet.map o₀) (n + 2) c) =
          freeSimplicialMap (TopCat.toSSet.map o) (n + 2)
            (freeSimplicialMap (TopCat.toSSet.map f₀) (n + 2) c) := by
      have hTo : o₀ ≫ T₀ = f₀ ≫ o := by rfl
      rw [← freeSimplicialMap_comp, ← freeSimplicialMap_comp, ← Functor.map_comp,
        ← Functor.map_comp, hTo]
    rw [hzw₀, map_add, map_add, hsq, ← hbd]
  obtain ⟨c, hc, v, hv⟩ := exists_thomSpace_lift (Y := Y) (Y' := Y') (E := E₁) (E' := E₂) o o'
    (isOpenEmbedding_of η').injective Tm f (by rfl) V V' hTV hfA n
    (fun u hu hc => by
      obtain ⟨v, -, hv⟩ := exists_boundary_in_complement_zeroSection hcontr (n + 1) u hu hc
      exact ⟨v, hv⟩)
    (fun u hu hc => exists_boundary_in_complement_zeroSection hcontr' n u hu hc)
    z hzc e zV hzV w hzw z' hz' u (by rw [← hye]; exact hu)
  have hk : 2 ≤ k := by omega
  exact exists_zsmul_eq_of_surjective_rationalHomology
    (X := MicrobundleThomSpace η') (Y := MicrobundleThomSpace η) Tm.hom (infinity η') k n hk
    (by omega)
    (fun i hi => vanishes_thomSpace hr' hξ' hcontr' i hi)
    (fun i hi => vanishes_thomSpace hr hξ hcontr i hi) (basedMap T₀.hom (infinity η₀) α₀) (by
      refine ⟨rationalSingularOAIEquiv Y' (n + 2) c, ?_, ?_⟩
      · rw [← rationalSingularOAIEquiv_commutes_boundary Y' (n + 1) c, hc, map_zero]
      · refine ⟨rationalSingularOAIEquiv Y (n + 3) v, ?_⟩
        rw [← rationalSingularOAIEquiv_commutes_boundary Y (n + 2) v, hv, map_sub,
          rationalSingularOAIEquiv_commutes_push, hzθ]
        rfl)

end Surjectivity

end Novikov
