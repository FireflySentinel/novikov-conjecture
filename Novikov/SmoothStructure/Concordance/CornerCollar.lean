module

public import Novikov.SmoothStructure.Concordance.CornerFace
public import Novikov.SmoothStructure.Concordance.CornerLocal
public import Novikov.SmoothStructure.Concordance.FaceStructure
public import Novikov.SmoothStructure.Collar.Boundary

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Concordance

open DiffStructure
open SmoothCobordism (closedModel)

variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]

def tailCLM (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ

def consCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i => Fin.cases (motive := fun _ => (Fin n → ℝ) →L[ℝ] ℝ) 0
    (fun j => ContinuousLinearMap.proj j) i

theorem tail_consCLM (u : Fin n → ℝ) : tailCLM n (consCLM n u) = u :=
  funext fun _ => rfl

theorem cons_tailCLM {v : Fin (n + 1) → ℝ} (h : v 0 = 0) : consCLM n (tailCLM n v) = v := by
  funext i
  induction i using Fin.cases with
  | zero => exact h.symm
  | succ j => rfl

theorem mem_range_manifoldModel {v : Fin (n + 1) → ℝ} :
    v ∈ range (manifoldModel (n + 1)) ↔ 0 ≤ v 0 := by
  rw [SmoothCobordism.MorseExistence.range_manifoldModel]
  rfl

def boundaryFaceData (σ : DiffStructure (manifoldModel (n + 1)) M) :
    FaceData (manifoldModel (n + 1)) (closedModel n) σ
      (Subtype.val : (manifoldModel (n + 1)).boundary M → M) where
  embedding := IsEmbedding.subtypeVal
  lam := consCLM n
  mu := tailCLM n
  κ := ContinuousLinearMap.proj 0
  left := tail_consCLM
  into _ _ := mem_range_manifoldModel.2 le_rfl
  κlam _ := rfl
  onto _ _ h := cons_tailCLM h
  proj _ _ := by simp
  adapted y := by
    obtain ⟨e, he, hy⟩ := σ.cover y.1
    refine ⟨e, he, hy, fun p hp => ?_⟩
    rw [Subtype.range_coe]
    exact mem_boundary_iff_coord hp

def faceIncl (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) M] :
    (manifoldModel (n + 1)).boundary M × unitInterval → M × unitInterval :=
  Prod.map Subtype.val id

theorem range_faceIncl : range (faceIncl n M) = {p | p.1 ∈ (manifoldModel (n + 1)).boundary M} := by
  ext p
  refine ⟨?_, fun h => ⟨(⟨p.1, h⟩, p.2), rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact y.1.2

theorem isClosedEmbedding_faceIncl : IsClosedEmbedding (faceIncl n M) :=
  (isClosed_halfSpaceBoundary.isClosedEmbedding_subtypeVal).prodMap IsClosedEmbedding.id

def cornerData (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary) :
    FaceData (slabModel n) ((closedModel n).prod (𝓡∂ 1)) Θ (faceIncl n M) where
  embedding := isClosedEmbedding_faceIncl.isEmbedding
  lam := ((consCLM n).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  mu := ((tailCLM n).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  κ := spaceCoord n
  left v := Prod.ext (tail_consCLM v.1) rfl
  into v hv := by
    rw [range_slabModel]
    obtain ⟨x, rfl⟩ := hv
    exact ⟨le_rfl, x.2.2⟩
  κlam _ := rfl
  onto w _ h := Prod.ext (cons_tailCLM h) rfl
  proj w hw := by
    rw [range_slabModel] at hw
    rw [ModelWithCorners.range_prod]
    refine ⟨by simp, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hw.2
  adapted z := by
    obtain ⟨e, he, ze, props⟩ := exists_corner_chart Θ hc z.1.2 z.2
    refine ⟨e, he, ze, fun p hp => ?_⟩
    rw [range_faceIncl]
    exact (props p hp).1.symm

theorem cornerData_time (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (w : SlabSpace n) :
    timeCoord n ((cornerData Θ hc).lam ((cornerData Θ hc).mu w)) = timeCoord n w :=
  rfl

def shiftBase (n : ℕ) :
    ModelProd (ModelProd (Fin n → ℝ) (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1) ≃ₜ
      ModelProd (ManifoldHalfSpace (n + 1)) (EuclideanHalfSpace 1) where
  toFun p := (⟨Fin.cons (p.2.1 0) p.1.1, fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact p.2.2⟩, p.1.2)
  invFun q := ((Fin.tail q.1.1, q.2), ⟨EuclideanSpace.single 0 (q.1.1 0), by
    simpa using q.1.2 0 rfl⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (EuclideanSpace.single (0 : Fin 1) (p.2.1 0)) 0 = p.2.1 0
    simp
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change Fin.cons ((EuclideanSpace.single (0 : Fin 1) (q.1.1 0)) 0) (Fin.tail q.1.1) = q.1.1
    have e : (EuclideanSpace.single (0 : Fin 1) (q.1.1 0)) 0 = q.1.1 0 := by simp
    rw [e, Fin.cons_self_tail]
  continuous_toFun := by
    have h : Continuous fun p : (((Fin n → ℝ) × EuclideanHalfSpace 1) × EuclideanHalfSpace 1) =>
        (Fin.cons (p.2.1 0) p.1.1 : Fin (n + 1) → ℝ) := by
      refine continuous_pi fun i => ?_
      induction i using Fin.cases with
      | zero =>
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)
      | succ j => exact (continuous_apply j).comp (continuous_fst.comp continuous_fst)
    exact (h.subtype_mk _).prodMk (continuous_snd.comp continuous_fst)
  continuous_invFun := by
    have a : Continuous fun q : ManifoldHalfSpace (n + 1) × EuclideanHalfSpace 1 => q.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have t : Continuous fun q : ManifoldHalfSpace (n + 1) × EuclideanHalfSpace 1 =>
        Fin.tail q.1.1 := continuous_pi fun i => (continuous_apply i.succ).comp a
    have s : Continuous fun q : ManifoldHalfSpace (n + 1) × EuclideanHalfSpace 1 =>
        EuclideanSpace.single (0 : Fin 1) (q.1.1 0) := by
      have e : (fun q : ManifoldHalfSpace (n + 1) × EuclideanHalfSpace 1 =>
          EuclideanSpace.single (0 : Fin 1) (q.1.1 0))
          = fun q => q.1.1 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        funext q
        ext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp
      rw [e]
      exact ((continuous_apply 0).comp a).smul continuous_const
    exact (t.prodMk continuous_snd).prodMk (s.subtype_mk _)

def shiftLinear (n : ℕ) :
    (((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ] SlabSpace n where
  toFun p := (Fin.cons (p.2 0) p.1.1, p.1.2)
  invFun q := ((Fin.tail q.1, q.2), EuclideanSpace.single 0 (q.1 0))
  map_add' a b := by
    refine Prod.ext (funext fun i => ?_) rfl
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  map_smul' c a := by
    refine Prod.ext (funext fun i => ?_) rfl
    induction i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  left_inv p := by
    refine Prod.ext rfl ?_
    ext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    change (EuclideanSpace.single (0 : Fin 1) (p.2 0)) 0 = p.2 0
    simp
  right_inv q := by
    refine Prod.ext ?_ rfl
    change Fin.cons ((EuclideanSpace.single (0 : Fin 1) (q.1 0)) 0) (Fin.tail q.1) = q.1
    have e : (EuclideanSpace.single (0 : Fin 1) (q.1 0)) 0 = q.1 0 := by simp
    rw [e, Fin.cons_self_tail]

def shiftEquiv (n : ℕ) :
    ModelEquiv (((closedModel n).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (slabModel n) where
  base := shiftBase n
  linear := (shiftLinear n).toContinuousLinearEquiv
  comm _ := rfl

def collarStructure (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary) :
    DiffStructure (slabModel n)
      (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time) :=
  (((cornerData Θ hc).structure').prod halfline).changeModel (shiftEquiv n)

theorem smoothOn_vector {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Θ : DiffStructure I X) (f : X → F) (W : Opens X)
    (h : letI := Θ.chartedSpace; ContMDiffOn I 𝓘(ℝ, F) ∞ f W) :
    Θ.SmoothOn (ofChartedSpace 𝓘(ℝ, F) F) f W := by
  refine (smoothOn_iff_restrict Θ _ f W).2 ((smooth_vector_iff (Θ.restrict W) _).2 ?_)
  have v : (Θ.restrict W).Smooth Θ Subtype.val := Θ.smooth_comap W.isOpen.isOpenEmbedding_subtypeVal
  let _ := (Θ.restrict W).chartedSpace
  let _ := Θ.chartedSpace
  exact h.comp_contMDiff v fun y => y.2

theorem exists_corner_collar [SigmaCompactSpace M]
    (Θ : DiffStructure (slabModel n) (M × unitInterval))
    (hc : Θ.HasProductCorners ((manifoldModel (n + 1)).boundary M) interval.boundary)
    (β : DiffStructure (closedModel n) ((manifoldModel (n + 1)).boundary M))
    (G : (manifoldModel (n + 1)).boundary M × unitInterval
      ≃ₜ (manifoldModel (n + 1)).boundary M × unitInterval)
    (hG : ((cornerData Θ hc).structure').comap G G.isOpenEmbedding = β.prod interval)
    (G0 : ∀ z, (G z).2 = 0 ↔ z.2 = 0) (G1 : ∀ z, (G z).2 = 1 ↔ z.2 = 1)
    (j : ((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time → M × unitInterval)
    (jo : IsOpenEmbedding j) (j0 : ∀ z, j (z, 0) = faceIncl n M z)
    (jt : ∀ q, (j q).2 = q.1.2) (P : Opens (M × unitInterval))
    (Pj : (P : Set (M × unitInterval)) ⊆ range j)
    (Pe : (Θ.comap j jo).restrict ⟨j ⁻¹' P, P.isOpen.preimage jo.continuous⟩
      = (collarStructure Θ hc).restrict ⟨j ⁻¹' P, P.isOpen.preimage jo.continuous⟩)
    {C : Set ((manifoldModel (n + 1)).boundary M × unitInterval)} (hC : IsClosed C)
    (CP : ∀ z ∈ C, faceIncl n M z ∈ P) :
    ∃ (f : ((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time →
        M × unitInterval)
      (U : Set (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time))
      (Uo : IsOpen U),
      (∀ z, (z, 0) ∈ U) ∧ (∀ z, f (z, 0) = faceIncl n M z) ∧
      ((collarStructure Θ hc).restrict ⟨U, Uo⟩).IsImbedding Θ (f ∘ Subtype.val) ∧
      (∀ p ∈ U, ((f p).2 = 0 ↔ p.1.2 = 0) ∧ ((f p).2 = 1 ↔ p.1.2 = 1)) ∧
      (∀ z ∈ C, ∀ᶠ p in 𝓝 (z, 0), f p = j p) := by
  classical
  cases isEmpty_or_nonempty ((manifoldModel (n + 1)).boundary M) with
  | inl hB =>
    have e : IsEmpty (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time) :=
      ⟨fun q => hB.false q.1.1⟩
    refine ⟨fun q => (e.false q).elim, ∅, isOpen_empty, fun z => (hB.false z.1).elim,
      fun z => (hB.false z.1).elim, ?_, fun p hp => hp.elim, fun z _ => (hB.false z.1).elim⟩
    have : IsEmpty (⟨∅, isOpen_empty⟩ : Opens (((manifoldModel (n + 1)).boundary M
        × unitInterval) × Collaring.Time)) := ⟨fun w => w.2⟩
    refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_of_const fun a => (this.false a).elim) (fun a => (this.false a).elim)
      (fun s _ => ?_), DiffStructure.ext (Set.ext fun c => ?_)⟩
    · have : s = ∅ := eq_empty_of_forall_notMem fun a _ => this.false a
      rw [this, image_empty]
      exact isOpen_empty
    · exact iff_of_eq (by
        congr 1
        exact congrArg DiffStructure.atlas (Subsingleton.elim
          (α := DiffStructure (slabModel n) (⟨∅, isOpen_empty⟩ : Opens
            (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time))) _ _))
  | inr hB =>
  have : LocallyCompactSpace (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n + 1)) M
  have : SecondCountableTopology (ManifoldHalfSpace (n + 1)) :=
    (manifoldModel (n + 1)).secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (n + 1)) M
  let F := cornerData Θ hc
  let γ := F.structure'
  let η := collarStructure Θ hc
  let ι := faceIncl n M
  have ιc : Continuous ι := isClosedEmbedding_faceIncl.continuous
  have tcont : Continuous fun p : M × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have bc : IsClosed ((manifoldModel (n + 1)).boundary M) := isClosed_halfSpaceBoundary
  obtain ⟨q, emb, Wρ, ρr, es, Wo, eW, ρs, ρe⟩ :
      ∃ (q : ℕ) (emb : (manifoldModel (n + 1)).boundary M → EuclideanSpace ℝ (Fin q))
        (Wρ : Set (EuclideanSpace ℝ (Fin q)))
        (ρr : EuclideanSpace ℝ (Fin q) → (manifoldModel (n + 1)).boundary M),
        β.Smooth (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))) emb ∧
        IsOpen Wρ ∧ range emb ⊆ Wρ ∧
        (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))).SmoothOn β ρr Wρ
        ∧ ∀ x, ρr (emb x) = x := by
    let _ : ChartedSpace (Fin n → ℝ) ((manifoldModel (n + 1)).boundary M) := β.chartedSpace
    have : IsManifold (closedModel n) ∞ ((manifoldModel (n + 1)).boundary M) := β.isManifold
    obtain ⟨q, emb, es, inv⟩ := Collaring.exists_embedding_with_local_inverses (n := n)
      (B := (manifoldModel (n + 1)).boundary M)
    obtain ⟨Wρ, ρr, Wo, eW, ρs, ρe⟩ := Collaring.exists_retraction_of_local_inverses es inv
    let τ := ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))
    have a : β.Smooth τ emb := (smooth_vector_iff β emb).2 es
    have b : τ.SmoothOn β ρr Wρ := by
      refine (smoothOn_iff_restrict τ β ρr ⟨Wρ, Wo⟩).2 ?_
      have v : (τ.restrict ⟨Wρ, Wo⟩).Smooth τ Subtype.val :=
        τ.smooth_comap Wo.isOpenEmbedding_subtypeVal
      have v' := (smooth_vector_iff (τ.restrict ⟨Wρ, Wo⟩) _).1 v
      let _ := (τ.restrict ⟨Wρ, Wo⟩).chartedSpace
      change ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (closedModel n) ∞
        (ρr ∘ (Subtype.val : (⟨Wρ, Wo⟩ : Opens _) → _))
      exact ρs.comp_contMDiff v' fun y => y.2
    exact ⟨q, emb, Wρ, ρr, a, Wo, eW, b, ρe⟩
  have Gs : (β.prod interval).Smooth γ G := hG ▸ γ.smooth_comap G.isOpenEmbedding
  have Gi : γ.Smooth (β.prod interval) G.symm := by
    have a := γ.smoothOn_invFun_comap G.isOpenEmbedding
    rw [hG, G.surjective.range_eq] at a
    have e : invFun G = G.symm := by
      funext z
      refine G.injective ?_
      rw [G.apply_symm_apply]
      exact invFun_eq (G.surjective z)
    rw [e] at a
    exact smooth_of_smoothOn_nhds fun x => ⟨univ, isOpen_univ, mem_univ _, a⟩
  have G0' : ∀ w, (G.symm w).2 = 0 ↔ w.2 = 0 := fun w => by
    have k := G0 (G.symm w)
    rw [G.apply_symm_apply] at k
    exact k.symm
  have G1' : ∀ w, (G.symm w).2 = 1 ↔ w.2 = 1 := fun w => by
    have k := G1 (G.symm w)
    rw [G.apply_symm_apply] at k
    exact k.symm
  choose E Eat Ez Ep using fun z : (manifoldModel (n + 1)).boundary M × unitInterval =>
    exists_corner_chart Θ hc z.1.2 z.2
  have Ead : ∀ z, F.Adapted (E z) := fun z p hp => by
    rw [range_faceIncl]
    change p.1 ∈ (manifoldModel (n + 1)).boundary M ↔ spaceCoord n (slabModel n (E z p)) = 0
    exact (Ep z p hp).1.symm
  have : Nonempty ((manifoldModel (n + 1)).boundary M × unitInterval) :=
    ⟨(Classical.arbitrary _, 0)⟩
  choose r rs rι rz using fun z => F.exists_retract (Eat z) (Ead z)
  have : Nonempty (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time) :=
    ⟨(Classical.arbitrary _, 0)⟩
  let ji := invFun j
  have jij : ∀ w, ji (j w) = w := fun w => leftInverse_invFun jo.injective w
  have jji : ∀ p ∈ P, j (ji p) = p := fun p hp => invFun_eq (Pj hp)
  have jiη : Θ.SmoothOn η ji P := by
    have a := (Θ.smoothOn_invFun_comap jo).restrictSet Pj
    have b := smoothOn_id_of_restrict_eq Pe
    have m : MapsTo ji P (j ⁻¹' P) := fun p hp => by
      change j (ji p) ∈ P
      rw [jji p hp]
      exact hp
    exact SmoothOn.trans (f := ji) (g := id) a b m
  have jiγ : Θ.SmoothOn (γ.prod halfline) ji P := by
    have b : η.SmoothOn (γ.prod halfline) id univ :=
      Smooth.smoothOn (smooth_id_changeModel (γ.prod halfline) (shiftEquiv n)).2 univ
    exact SmoothOn.trans (f := ji) (g := id) jiη b (mapsTo_univ _ _)
  have cl : IsClosed (ι '' C) := isClosedEmbedding_faceIncl.isClosedMap C hC
  obtain ⟨O, Oo, CO, OP⟩ := normal_exists_closure_subset cl P.isOpen (by
    rintro _ ⟨z, hz, rfl⟩
    exact CP z hz)
  let Ob : ((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool → Set (M × unitInterval) :=
    Sum.elim (fun z => (E z).source ∩ (closure O)ᶜ)
      (fun b => cond b ({p | p.1 ∉ (manifoldModel (n + 1)).boundary M} ∩ (closure O)ᶜ) P)
  let k : ((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool → M × unitInterval → ℝ :=
    Sum.elim (fun z p => spaceCoord n ((E z).extend (slabModel n) p))
      (fun b p => cond b 1 (Collaring.time (ji p).2))
  let Sm : ((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool → Set (M × unitInterval) :=
    Sum.elim (fun z => F.retractDomain (E z)) (fun b => cond b ∅ P)
  let av : ((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool → M × unitInterval →
      (manifoldModel (n + 1)).boundary M × unitInterval :=
    Sum.elim (fun z p => G.symm (r z p)) (fun _ p => G.symm (ji p).1)
  have Obo : ∀ i, IsOpen (Ob i) := by
    rintro (z | b)
    · exact (E z).open_source.inter isClosed_closure.isOpen_compl
    cases b
    · exact P.isOpen
    · exact (bc.isOpen_compl.preimage continuous_fst).inter isClosed_closure.isOpen_compl
  have Obc : univ ⊆ ⋃ i, Ob i := by
    intro p _
    by_cases hp : p ∈ closure O
    · exact mem_iUnion.2 ⟨.inr false, OP hp⟩
    by_cases h1 : p.1 ∈ (manifoldModel (n + 1)).boundary M
    · exact mem_iUnion.2 ⟨.inl (⟨p.1, h1⟩, p.2), Ez (⟨p.1, h1⟩, p.2), hp⟩
    exact mem_iUnion.2 ⟨.inr true, h1, hp⟩
  have face : ∀ p : M × unitInterval, p.1 ∈ (manifoldModel (n + 1)).boundary M →
      ∃ y, ι y = p := fun p h => ⟨(⟨p.1, h⟩, p.2), rfl⟩
  have onface : ∀ y, (ι y).1 ∈ (manifoldModel (n + 1)).boundary M := fun y => y.1.2
  have jiface : ∀ y, ji (ι y) = (y, 0) := fun y => by
    change ji (faceIncl n M y) = (y, 0)
    rw [← j0 y, jij]
  have kpos : ∀ i p, p ∈ Ob i →
      0 ≤ k i p ∧ (k i p = 0 ↔ p.1 ∈ (manifoldModel (n + 1)).boundary M) := by
    rintro (z | b) p hp
    · have m := mem_range_self (f := slabModel n) (E z p)
      rw [range_slabModel] at m
      exact ⟨m.1, (Ep z p hp.1).1⟩
    cases b
    · change 0 ≤ Collaring.time (ji p).2 ∧ (Collaring.time (ji p).2 = 0 ↔ _)
      refine ⟨Collaring.time_nonneg _, fun h => ?_, fun h => ?_⟩
      · have e : (ji p).2 = 0 := by
          rw [← Collaring.atTime_time (ji p).2, h]
          exact Collaring.atTime_time (0 : Collaring.Time)
        have q : ji p = ((ji p).1, 0) := Prod.ext rfl e
        have u := jji p hp
        rw [q, j0] at u
        rw [← u]
        exact onface _
      · obtain ⟨y, rfl⟩ := face p h
        rw [jiface]
        rfl
    · change 0 ≤ (1 : ℝ) ∧ ((1 : ℝ) = 0 ↔ _)
      exact ⟨zero_le_one, fun h => (one_ne_zero h).elim, fun h => (hp.1 h).elim⟩
  have ends : ∀ i p, p ∈ Ob i → p ∈ Sm i →
      ((av i p).2 = 0 ↔ p.2 = 0) ∧ ((av i p).2 = 1 ↔ p.2 = 1) := by
    rintro (z | b) p hp hs
    · change ((G.symm (r z p)).2 = 0 ↔ _) ∧ ((G.symm (r z p)).2 = 1 ↔ _)
      rw [G0', G1']
      let e := E z
      let w := slabModel n (e p)
      have wr : w ∈ range (slabModel n) := mem_range_self _
      have lr : F.lam (F.mu w) ∈ range (slabModel n) := F.into _ (F.proj w wr)
      have eq := rι z p hs
      have tar : (slabModel n).symm (F.lam (F.mu w)) ∈ e.target := hs.2
      have src : ι (r z p) ∈ e.source := by
        change faceIncl n M (r z p) ∈ e.source
        rw [eq]
        exact e.map_target tar
      have val : slabModel n (e (ι (r z p))) = F.lam (F.mu w) := by
        change slabModel n (e (faceIncl n M (r z p))) = _
        rw [eq]
        change slabModel n (e (e.symm ((slabModel n).symm (F.lam (F.mu w))))) = _
        rw [e.right_inv tar, (slabModel n).right_inv lr]
      have tc : timeCoord n (e.extend (slabModel n) (ι (r z p)))
          = timeCoord n (e.extend (slabModel n) p) := by
        change timeCoord n (slabModel n (e (ι (r z p)))) = timeCoord n w
        rw [val]
        exact cornerData_time Θ hc w
      have a := (Ep z _ src).2.1
      have b := (Ep z p hp.1).2.1
      rw [tc, b] at a
      have two : (r z p).2 = (ι (r z p)).2 := rfl
      rw [two]
      have s0 := (Ep z _ src).2.2
      have s1 := (Ep z p hp.1).2.2
      have ne : (0 : unitInterval) ≠ 1 := zero_ne_one
      by_cases h0 : z.2 = 0
      · have n1 : z.2 ≠ 1 := h0 ▸ ne
        have x := s0.2 n1
        have y := s1.2 n1
        exact ⟨⟨fun h => (a.2 (Or.inl h)).resolve_right y, fun h => (a.1 (Or.inl h)).resolve_right x⟩,
          fun h => (x h).elim, fun h => (y h).elim⟩
      by_cases h1 : z.2 = 1
      · have x := s0.1 h0
        have y := s1.1 h0
        exact ⟨⟨fun h => (x h).elim, fun h => (y h).elim⟩,
          fun h => (a.2 (Or.inr h)).resolve_left y, fun h => (a.1 (Or.inr h)).resolve_left x⟩
      exact ⟨⟨fun h => (s0.1 h0 h).elim, fun h => (s1.1 h0 h).elim⟩,
        fun h => (s0.2 h1 h).elim, fun h => (s1.2 h1 h).elim⟩
    cases b
    · change ((G.symm (ji p).1).2 = 0 ↔ _) ∧ ((G.symm (ji p).1).2 = 1 ↔ _)
      have e : (ji p).1.2 = p.2 := by
        have u := jt (ji p)
        rw [jji p hp] at u
        exact u.symm
      rw [G0', G1', e]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · exact hs.elim
  obtain ⟨σρ, hsub⟩ : ∃ σρ : letI := Θ.chartedSpace
      SmoothPartitionOfUnity (((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool)
        (slabModel n) (M × unitInterval) univ,
      ∀ i, tsupport (σρ i) ⊆ Ob i := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    exact SmoothPartitionOfUnity.exists_isSubordinate (slabModel n)
      (M := M × unitInterval) isClosed_univ Ob Obo Obc
  have nonneg : ∀ i p, 0 ≤ σρ i p := fun i p => by
    let _ := Θ.chartedSpace
    exact σρ.nonneg i p
  have one : ∀ p, ∑ᶠ i, σρ i p = 1 := fun p => by
    let _ := Θ.chartedSpace
    exact σρ.sum_eq_one (mem_univ p)
  have lf : LocallyFinite fun i => tsupport (σρ i) := by
    let _ := Θ.chartedSpace
    exact σρ.locallyFinite.closure
  have fin : ∀ p, (support fun i => σρ i p).Finite := fun p => by
    let _ := Θ.chartedSpace
    exact σρ.locallyFinite.point_finite p
  have inOb : ∀ i p, σρ i p ≠ 0 → p ∈ Ob i := fun i p h => by
    let _ := Θ.chartedSpace
    exact hsub i (subset_tsupport _ h)
  have some : ∀ p, ∃ i, σρ i p ≠ 0 := by
    intro p
    by_contra c
    push Not at c
    have u := one p
    rw [finsum_eq_zero_of_forall_eq_zero c] at u
    exact zero_ne_one u
  let W0 : Set (M × unitInterval) := (⋃ i, tsupport (σρ i) \ Sm i)ᶜ
  have Smo : ∀ i, IsOpen (Sm i) := by
    rintro (z | b)
    · exact F.isOpen_retractDomain (E z)
    cases b
    · exact P.isOpen
    · exact isOpen_empty
  have W0o : IsOpen W0 := by
    refine (LocallyFinite.isClosed_iUnion (lf.subset fun i => sdiff_subset) fun i => ?_).isOpen_compl
    let _ := Θ.chartedSpace
    exact (isClosed_tsupport _).sdiff (Smo i)
  have inSm : ∀ i p, p ∈ W0 → p ∈ tsupport (σρ i) → p ∈ Sm i := fun i p hp h => by
    by_contra c
    exact hp (mem_iUnion.2 ⟨i, h, c⟩)
  have faceW : ∀ y, ι y ∈ W0 := by
    intro y hy
    obtain ⟨i, hi, ni⟩ := mem_iUnion.1 hy
    let _ := Θ.chartedSpace
    have m := hsub i hi
    rcases i with z | b
    · exact ni (F.mem_retractDomain (Ead z) m.1)
    cases b
    · exact ni m
    · exact m.1 (onface y)
  let v : M × unitInterval → EuclideanSpace ℝ (Fin q) :=
    fun p => ∑ᶠ i, σρ i p • emb (av i p).1
  let τ : M × unitInterval → ℝ := fun p => ∑ᶠ i, σρ i p • ((av i p).2 : ℝ)
  let hf : M × unitInterval → ℝ := fun p => ∑ᶠ i, σρ i p • k i p
  have avs : ∀ i, Θ.SmoothOn (β.prod interval) (av i) (Sm i) := by
    rintro (z | b)
    · exact SmoothOn.trans (f := r z) (g := G.symm) (rs z) (Smooth.smoothOn Gi univ)
        (mapsTo_univ _ _)
    cases b
    · exact SmoothOn.trans (f := ji) (g := G.symm ∘ Prod.fst) jiγ
        (Smooth.smoothOn (Gi.comp (smooth_fst γ halfline)) univ) (mapsTo_univ _ _)
    · let _ := Θ.chartedSpace
      let _ := (β.prod interval).chartedSpace
      exact fun x hx => hx.elim
  have ms : ∀ i, ∀ p ∈ Sm i, letI := Θ.chartedSpace
      ContMDiffAt (slabModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ (fun p => emb (av i p).1) p ∧
      ContMDiffAt (slabModel n) 𝓘(ℝ, ℝ) ∞ (fun p => ((av i p).2 : ℝ)) p := by
    intro i p hp
    have a : Θ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)))
        (fun p => emb (av i p).1) (Sm i) :=
      SmoothOn.trans (f := av i) (g := fun w => emb w.1) (avs i)
        (Smooth.smoothOn (es.comp (smooth_fst β interval)) univ) (mapsTo_univ _ _)
    have b : Θ.SmoothOn Windowblind.lineStructure (fun p => ((av i p).2 : ℝ)) (Sm i) :=
      SmoothOn.trans (f := av i) (g := fun w => (w.2 : ℝ)) (avs i)
        (Smooth.smoothOn (smooth_interval_val.comp (smooth_snd β interval)) univ) (mapsTo_univ _ _)
    have a' := contMDiffOn_vector_of_smoothOn Θ _ _ (Smo i) a
    have b' := contMDiffOn_vector_of_smoothOn Θ _ _ (Smo i) b
    let _ := Θ.chartedSpace
    exact ⟨a'.contMDiffAt ((Smo i).mem_nhds hp), b'.contMDiffAt ((Smo i).mem_nhds hp)⟩
  have ks : ∀ i, ∀ p ∈ Ob i, letI := Θ.chartedSpace
      ContMDiffAt (slabModel n) 𝓘(ℝ, ℝ) ∞ (k i) p := by
    rintro (z | b) p hp
    · let _ := Θ.chartedSpace
      have := Θ.isManifold
      have me : E z ∈ IsManifold.maximalAtlas (slabModel n) ∞ (M × unitInterval) :=
        IsManifold.subset_maximalAtlas (Eat z)
      have a : ContMDiffAt (slabModel n) 𝓘(ℝ, SlabSpace n) ∞
          ((E z).extend (slabModel n)) p :=
        (slabModel n).contMDiff.contMDiffAt.comp p (contMDiffAt_of_mem_maximalAtlas me hp.1)
      exact ((spaceCoord n).contDiff.contMDiff.contMDiffAt).comp p a
    cases b
    · have t : halfline.Smooth Windowblind.lineStructure Collaring.time :=
        smooth_ofChartedSpace Collaring.contMDiff_time
      have a : Θ.SmoothOn Windowblind.lineStructure (fun p => Collaring.time (ji p).2) P :=
        SmoothOn.trans (f := ji) (g := fun w => Collaring.time w.2) jiγ
          (Smooth.smoothOn (t.comp (smooth_snd γ halfline)) univ) (mapsTo_univ _ _)
      have b := contMDiffOn_vector_of_smoothOn Θ _ _ P.isOpen a
      let _ := Θ.chartedSpace
      exact b.contMDiffAt (P.isOpen.mem_nhds hp)
    · let _ := Θ.chartedSpace
      exact contMDiffAt_const
  have hfs : Θ.Smooth Windowblind.lineStructure hf := by
    refine (smooth_vector_iff Θ _).2 ?_
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    exact σρ.contMDiff_finsum_smul fun i x hx => ks i x (hsub i hx)
  have vs : letI := Θ.chartedSpace
      ContMDiffOn (slabModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin q)) ∞ v W0 ∧
      ContMDiffOn (slabModel n) 𝓘(ℝ, ℝ) ∞ τ W0 := by
    let _ := Θ.chartedSpace
    have := Θ.isManifold
    exact ⟨fun p hp => (σρ.contMDiffAt_finsum fun i hi =>
        (ms i p (inSm i p hp hi)).1).contMDiffWithinAt,
      fun p hp => (σρ.contMDiffAt_finsum fun i hi =>
        (ms i p (inSm i p hp hi)).2).contMDiffWithinAt⟩
  have supp : ∀ (g : ((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool → ℝ) p,
      (support fun i => σρ i p * g i).Finite := fun g p =>
    (fin p).subset fun i hi => left_ne_zero_of_mul hi
  have sum0 : ∀ (g : ((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool → ℝ) p,
      (∀ i, σρ i p ≠ 0 → 0 ≤ g i) →
      ((∑ᶠ i, σρ i p * g i = 0) ↔ ∀ i, σρ i p ≠ 0 → g i = 0) := by
    intro g p hg
    have nn : ∀ i, 0 ≤ σρ i p * g i := fun i => by
      by_cases h : σρ i p = 0
      · rw [h, zero_mul]
      · exact mul_nonneg (nonneg i p) (hg i h)
    constructor
    · intro h i hi
      have le := single_le_finsum i (supp g p) nn
      rw [h] at le
      have z : σρ i p * g i = 0 := le_antisymm le (nn i)
      exact (mul_eq_zero.1 z).resolve_left hi
    · intro h
      refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
      by_cases c : σρ i p = 0
      · rw [c, zero_mul]
      · rw [h i c, mul_zero]
  have hfnn : ∀ p, 0 ≤ hf p := fun p => finsum_nonneg fun i => by
    change 0 ≤ σρ i p * k i p
    by_cases h : σρ i p = 0
    · rw [h, zero_mul]
    · exact mul_nonneg (nonneg i p) (kpos i p (inOb i p h)).1
  have hfz : ∀ p : M × unitInterval, hf p = 0 ↔ p.1 ∈ (manifoldModel (n + 1)).boundary M := by
    intro p
    refine (sum0 (fun i => k i p) p fun i h => (kpos i p (inOb i p h)).1).trans
      ⟨fun h => ?_, fun h i hi => ((kpos i p (inOb i p hi)).2).2 h⟩
    obtain ⟨i, hi⟩ := some p
    exact (kpos i p (inOb i p hi)).2.1 (h i hi)
  have act : ∀ i p, p ∈ W0 → σρ i p ≠ 0 →
      ((av i p).2 = 0 ↔ p.2 = 0) ∧ ((av i p).2 = 1 ↔ p.2 = 1) := fun i p hp h => by
    let _ := Θ.chartedSpace
    exact ends i p (inOb i p h) (inSm i p hp (subset_tsupport _ h))
  have τnn : ∀ p, 0 ≤ τ p := fun p => finsum_nonneg fun i =>
    mul_nonneg (nonneg i p) (av i p).2.2.1
  have τc : ∀ p, ∑ᶠ i, σρ i p * (1 - ((av i p).2 : ℝ)) = 1 - τ p := by
    intro p
    have e : (fun i => σρ i p * (1 - ((av i p).2 : ℝ)))
        = fun i => σρ i p - σρ i p * ((av i p).2 : ℝ) := by
      funext i
      ring
    rw [e, finsum_sub_distrib (fin p) (supp _ p), one]
    rfl
  have τ1 : ∀ p, τ p ≤ 1 := by
    intro p
    have a : 0 ≤ ∑ᶠ i, σρ i p * (1 - ((av i p).2 : ℝ)) := finsum_nonneg fun i =>
      mul_nonneg (nonneg i p) (sub_nonneg.2 (av i p).2.2.2)
    rw [τc] at a
    linarith
  have τ0 : ∀ p ∈ W0, (τ p = 0 ↔ p.2 = 0) ∧ (τ p = 1 ↔ p.2 = 1) := by
    intro p hp
    obtain ⟨i, hi⟩ := some p
    constructor
    · refine (sum0 (fun i => ((av i p).2 : ℝ)) p fun i _ => (av i p).2.2.1).trans
        ⟨fun h => ?_, fun h l hl => ?_⟩
      · exact (act i p hp hi).1.1 (Subtype.ext (h i hi))
      · rw [(act l p hp hl).1.2 h]
        rfl
    · have key : τ p = 1 ↔ ∑ᶠ i, σρ i p * (1 - ((av i p).2 : ℝ)) = 0 := by
        rw [τc, sub_eq_zero]
        exact eq_comm
      rw [key]
      refine (sum0 (fun i => 1 - ((av i p).2 : ℝ)) p fun i _ =>
        sub_nonneg.2 (av i p).2.2.2).trans ⟨fun h => ?_, fun h l hl => ?_⟩
      · refine (act i p hp hi).2.1 (Subtype.ext ?_)
        have := h i hi
        change ((av i p).2 : ℝ) = 1
        linarith
      · rw [(act l p hp hl).2.2 h]
        exact sub_self _
  let W : Set (M × unitInterval) := W0 ∩ v ⁻¹' Wρ
  have vc : ContinuousOn v W0 := by
    let _ := Θ.chartedSpace
    exact vs.1.continuousOn
  have Wopen : IsOpen W := vc.isOpen_inter_preimage W0o Wo
  let Φ : M × unitInterval → ((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time :=
    fun p => (G (ρr (v p), projIcc 0 1 zero_le_one (τ p)), Collaring.atTime (hf p))
  have Φsγ : Θ.SmoothOn (γ.prod halfline) Φ W := by
    refine (smoothOn_iff_restrict Θ _ Φ ⟨W, Wopen⟩).2 ?_
    let ΘW := Θ.restrict ⟨W, Wopen⟩
    have val : ΘW.Smooth Θ Subtype.val := Θ.smooth_comap Wopen.isOpenEmbedding_subtypeVal
    have a : Θ.SmoothOn (ofChartedSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin q))
        (EuclideanSpace ℝ (Fin q))) v W := by
      refine smoothOn_vector Θ v ⟨W, Wopen⟩ ?_
      let _ := Θ.chartedSpace
      exact vs.1.mono inter_subset_left
    have b : Θ.SmoothOn β (fun p => ρr (v p)) W :=
      SmoothOn.trans (f := v) (g := ρr) a ρs fun p hp => hp.2
    have b' := (smoothOn_iff_restrict Θ β _ ⟨W, Wopen⟩).1 b
    have c : ΘW.Smooth interval fun y => projIcc (0 : ℝ) 1 zero_le_one (τ y.1) := by
      refine smooth_into_interval ((smooth_vector_iff ΘW _).2 ?_)
      have e : (fun y : (⟨W, Wopen⟩ : Opens (M × unitInterval)) =>
          (projIcc (0 : ℝ) 1 zero_le_one (τ y.1) : ℝ)) = τ ∘ Subtype.val := by
        funext y
        rw [projIcc_of_mem _ ⟨τnn _, τ1 _⟩]
        rfl
      rw [e]
      have val' := val
      let _ := ΘW.chartedSpace
      let _ := Θ.chartedSpace
      exact vs.2.comp_contMDiff val' fun y => y.2.1
    have d : ΘW.Smooth halfline fun y => Collaring.atTime (hf y.1) := by
      refine smooth_into_charted ?_
      have a := (smooth_vector_iff ΘW _).1 (hfs.comp val)
      let _ := ΘW.chartedSpace
      exact Collaring.contMDiffOn_atTime.comp_contMDiff a fun y => hfnn _
    exact (Gs.comp (b'.prodMk c)).prodMk d
  have Φs : Θ.SmoothOn η Φ W := by
    have a : (γ.prod halfline).SmoothOn η id univ :=
      Smooth.smoothOn (smooth_id_changeModel (γ.prod halfline) (shiftEquiv n)).1 univ
    exact SmoothOn.trans (f := Φ) (g := id) Φsγ a (mapsTo_univ _ _)
  have only : ∀ p, (∀ i, σρ i p ≠ 0 → (av i p, k i p) = (G.symm (ji p).1, Collaring.time (ji p).2))
      → v p = emb (G.symm (ji p).1).1 ∧ τ p = ((G.symm (ji p).1).2 : ℝ)
        ∧ hf p = Collaring.time (ji p).2 := by
    intro p h
    have key : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (g : _ → V) (c : V),
        (∀ i, σρ i p ≠ 0 → g i = c) → ∑ᶠ i, σρ i p • g i = c := by
      intro V _ _ g c hg
      have e : (fun i => σρ i p • g i) = fun i => σρ i p • c := by
        funext i
        by_cases z : σρ i p = 0
        · rw [z, zero_smul, zero_smul]
        · rw [hg i z]
      rw [e, ← finsum_smul' (fin p), one, one_smul]
    exact ⟨key _ _ fun i hi => congrArg (fun a => emb a.1.1) (h i hi),
      key _ _ fun i hi => congrArg (fun a => (a.1.2 : ℝ)) (h i hi),
      key _ _ fun i hi => congrArg Prod.snd (h i hi)⟩
  have good : ∀ p, v p = emb (G.symm (ji p).1).1 → τ p = ((G.symm (ji p).1).2 : ℝ) →
      hf p = Collaring.time (ji p).2 → p ∈ W0 → p ∈ W ∧ Φ p = ji p := by
    intro p h1 h2 h3 h4
    refine ⟨⟨h4, ?_⟩, ?_⟩
    · change v p ∈ Wρ
      rw [h1]
      exact eW (mem_range_self _)
    · refine Prod.ext ?_ ?_
      · change G (ρr (v p), projIcc 0 1 zero_le_one (τ p)) = (ji p).1
        rw [h1, h2, ρe, projIcc_val]
        exact G.apply_symm_apply _
      · change Collaring.atTime (hf p) = (ji p).2
        rw [h3, Collaring.atTime_time]
  have atface : ∀ y, ι y ∈ W ∧ Φ (ι y) = (y, 0) := by
    intro y
    have h : ∀ i, σρ i (ι y) ≠ 0 →
        (av i (ι y), k i (ι y)) = (G.symm (ji (ι y)).1, Collaring.time (ji (ι y)).2) := by
      intro i hi
      have m := inOb i _ hi
      have kz : k i (ι y) = 0 := (kpos i _ m).2.2 (onface y)
      rw [kz, jiface]
      refine Prod.ext ?_ rfl
      rcases i with z | b
      · change G.symm (r z (ι y)) = G.symm y
        rw [rz z y m.1]
      cases b
      · change G.symm (ji (ι y)).1 = G.symm y
        rw [jiface]
      · exact (m.1 (onface y)).elim
    obtain ⟨a, b, c⟩ := only _ h
    have g := good _ a b c (faceW y)
    rwa [jiface] at g
  have nearC : ∀ p ∈ O, p ∈ W ∧ Φ p = ji p := by
    intro p hp
    have pc : p ∈ closure O := subset_closure hp
    have h : ∀ i, σρ i p ≠ 0 → (av i p, k i p) = (G.symm (ji p).1, Collaring.time (ji p).2) := by
      intro i hi
      have m := inOb i _ hi
      rcases i with z | b
      · exact (m.2 pc).elim
      cases b
      · rfl
      · exact (m.2 pc).elim
    obtain ⟨a, b, c⟩ := only _ h
    refine good _ a b c fun hw => ?_
    obtain ⟨i, hi, ni⟩ := mem_iUnion.1 hw
    let _ := Θ.chartedSpace
    have m := hsub i hi
    rcases i with z | b
    · exact m.2 pc
    cases b
    · exact ni m
    · exact m.2 pc
  have loc : ∀ y, ∃ V : Set (M × unitInterval), IsOpen V ∧ ι y ∈ V ∧ Θ.SmoothOn η Φ V ∧
      InjOn Φ V ∧ (∀ O' ⊆ V, IsOpen O' → IsOpen (Φ '' O')) ∧
      ∀ z ∈ V, letI := Θ.chartedSpace; letI := η.chartedSpace
        Injective (mfderiv (slabModel n) (slabModel n) Φ z) := by
    intro y
    let e := E y
    let K := slabModel n
    let z₀ := ι y
    have ze : z₀ ∈ e.source := Ez y
    let c := F.chart e (Ead y)
    have cm : c ∈ γ.atlas := F.chart_mem_atlas (Eat y) (Ead y)
    have rm : OpenPartialHomeomorph.refl Collaring.Time ∈ halfline.atlas := by
      change _ ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ Collaring.Time
      exact IsManifold.subset_maximalAtlas (by simp)
    let d := (c.prod (OpenPartialHomeomorph.refl Collaring.Time)).transHomeomorph
      (shiftBase n)
    have dm : d ∈ η.atlas := ⟨_, prod_mem_atlas γ halfline cm rm, rfl⟩
    have yc : y ∈ c.source := ze
    have zd : Φ z₀ ∈ d.source := by
      rw [(atface y).2]
      exact ⟨yc, mem_univ _⟩
    have dv1 : ∀ w, w.1 ∈ c.source → d.extend K w
        = (Fin.cons (Collaring.time w.2) (F.mu (K (e (ι w.1)))).1,
          (F.mu (K (e (ι w.1)))).2) := by
      intro w hw
      have a : ((closedModel n).prod (𝓡∂ 1)) (c w.1) = F.mu (K (e (ι w.1))) := (F.J_value (Ead y) hw).1
      change ((Fin.cons (α := fun _ => ℝ) (Collaring.time w.2) (c w.1).1 : Fin (n + 1) → ℝ),
        (𝓡∂ 1) (c w.1).2) = _
      rw [← a]
      rfl
    have faces : ∀ p ∈ e.source, p ∈ W → Φ p ∈ d.source →
        (spaceCoord n (d.extend K (Φ p)) = 0 ↔ spaceCoord n (e.extend K p) = 0) ∧
        (timeCoord n (d.extend K (Φ p)) = 0 ↔ timeCoord n (e.extend K p) = 0) := by
      intro p pe pW pd
      have pc : (Φ p).1 ∈ c.source := pd.1
      rw [dv1 _ pc]
      constructor
      · change Collaring.time (Collaring.atTime (hf p)) = 0 ↔ _
        rw [Collaring.time_atTime_of_nonneg (hfnn p), hfz]
        exact (Ep y p pe).1.symm
      · change timeCoord n (K (e (ι (Φ p).1))) = 0 ↔ timeCoord n (e.extend K p) = 0
        have a := (Ep y _ pc).2.1
        have b := (Ep y p pe).2.1
        refine a.trans (Iff.trans ?_ b.symm)
        have t : (Φ p).1.2 = (ι (Φ p).1).2 := rfl
        have s : ((projIcc (0 : ℝ) 1 zero_le_one (τ p) : unitInterval) : ℝ) = τ p := by
          rw [projIcc_of_mem _ ⟨τnn _, τ1 _⟩]
        have s0 : projIcc (0 : ℝ) 1 zero_le_one (τ p) = 0 ↔ τ p = 0 := by
          rw [Subtype.ext_iff, s]
          rfl
        have s1 : projIcc (0 : ℝ) 1 zero_le_one (τ p) = 1 ↔ τ p = 1 := by
          rw [Subtype.ext_iff, s]
          rfl
        have q0 : (Φ p).1.2 = 0 ↔ p.2 = 0 := by
          change (G (ρr (v p), projIcc 0 1 zero_le_one (τ p))).2 = 0 ↔ _
          rw [G0]
          exact s0.trans (τ0 p pW.1).1
        have q1 : (Φ p).1.2 = 1 ↔ p.2 = 1 := by
          change (G (ρr (v p), projIcc 0 1 zero_le_one (τ p))).2 = 1 ↔ _
          rw [G1]
          exact s1.trans (τ0 p pW.1).2
        rw [← t]
        exact or_congr q0 q1
    let v₀ := e.extend K z₀
    let Ψ : SlabSpace n → SlabSpace n := fun w => d.extend K (Φ ((e.extend K).symm w))
    have Φc : ContinuousOn Φ W := by
      let _ := Θ.chartedSpace
      let _ := η.chartedSpace
      exact ContMDiffOn.continuousOn (I := K) (I' := K) (n := ∞) Φs
    have zW : z₀ ∈ W := (atface y).1
    let N : Set (M × unitInterval) := e.source ∩ (W ∩ Φ ⁻¹' d.source)
    have No : IsOpen N := e.open_source.inter (Φc.isOpen_inter_preimage Wopen d.open_source)
    have zN : z₀ ∈ N := ⟨ze, zW, zd⟩
    have vz : (e.extend K).symm v₀ = z₀ := e.extend_left_inv ze
    have v0r : v₀ ∈ range K := mem_range_self _
    have v0s : spaceCoord n v₀ = 0 := (Ep y z₀ ze).1.2 (onface y)
    have pre : (e.extend K).target ∩ (e.extend K).symm ⁻¹' N ∈ 𝓝[range K] v₀ := by
      refine inter_mem (e.extend_target_mem_nhdsWithin ze) ?_
      exact mem_nhdsWithin_of_mem_nhds (e.extend_preimage_mem_nhds (I := K) ze (No.mem_nhds zN))
    obtain ⟨r0, r00, sub0⟩ := Metric.mem_nhdsWithin_iff.1 pre
    let B0 : Set (SlabSpace n) := ball v₀ r0 ∩ range K
    have B0c : Convex ℝ B0 := (convex_ball _ _).inter convex_range_slabModel
    have B0u : UniqueDiffOn ℝ B0 := by
      have := K.uniqueDiffOn.inter (isOpen_ball (x := v₀) (ε := r0))
      rwa [inter_comm] at this
    have v0B : v₀ ∈ B0 := ⟨mem_ball_self r00, v0r⟩
    have data : ∀ w ∈ B0, w ∈ (e.extend K).target ∧ (e.extend K).symm w ∈ N ∧
        e.extend K ((e.extend K).symm w) = w := by
      intro w hw
      have m := sub0 hw
      exact ⟨m.1, m.2, (e.extend K).right_inv m.1⟩
    have keys : (let _ := Θ.chartedSpace; e ∈ IsManifold.maximalAtlas K ∞ (M × unitInterval)) ∧
        (let _ := η.chartedSpace; d ∈ IsManifold.maximalAtlas K ∞
          (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time)) := by
      refine ⟨?_, ?_⟩
      · let _ := Θ.chartedSpace
        have := Θ.isManifold
        exact IsManifold.subset_maximalAtlas (Eat y)
      · let _ := η.chartedSpace
        have := η.isManifold
        exact IsManifold.subset_maximalAtlas dm
    have Ψs : ContDiffOn ℝ ∞ Ψ B0 := by
      let _ := Θ.chartedSpace
      have := Θ.isManifold
      let _ := η.chartedSpace
      have := η.isManifold
      refine contMDiffOn_iff_contDiffOn.1 ?_
      have a : ContMDiffOn 𝓘(ℝ, SlabSpace n) K ∞ (e.extend K).symm B0 := by
        refine (contMDiffOn_extend_symm keys.1).mono fun w hw => ?_
        have m := (data w hw).1
        rwa [e.extend_target'] at m
      have b : ContMDiffOn K K ∞ Φ N := by
        have k : ContMDiffOn K K ∞ Φ W := Φs
        exact k.mono fun p hp => hp.2.1
      have c' : ContMDiffOn K 𝓘(ℝ, SlabSpace n) ∞ (d.extend K) d.source :=
        (K.contMDiff (n := ∞)).comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas keys.2)
      exact c'.comp (b.comp a fun w hw => (data w hw).2.1) fun w hw => (data w hw).2.1.2.2
    let D := fderivWithin ℝ Ψ B0 v₀
    have B0n : B0 ∈ 𝓝[range K] v₀ := by
      change ball v₀ r0 ∩ range K ∈ _
      rw [inter_comm]
      exact inter_mem_nhdsWithin _ (ball_mem_nhds _ r00)
    have Dd : HasFDerivWithinAt Ψ D (range K) v₀ :=
      (((Ψs v₀ v0B).differentiableWithinAt (by simp)).hasFDerivWithinAt).mono_of_mem_nhdsWithin B0n
    have tangent : ∀ w, D (F.lam w) = F.lam w := by
      let J := (closedModel n).prod (𝓡∂ 1)
      let u₀ := F.mu v₀
      have lu : F.lam u₀ = v₀ := F.onto _ v0r v0s
      have u0r : u₀ ∈ range J := F.proj _ v0r
      have A : F.lam ⁻¹' B0 ∩ range J ∈ 𝓝[range J] u₀ := by
        refine inter_mem ?_ self_mem_nhdsWithin
        have c1 : Tendsto F.lam (𝓝[range J] u₀) (𝓝[range K] v₀) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have := F.lam.continuous.tendsto u₀
            rw [lu] at this
            exact this.mono_left nhdsWithin_le_nhds
          · exact eventually_nhdsWithin_of_forall fun u hu => F.into u hu
        exact c1 B0n
      have val : ∀ u ∈ F.lam ⁻¹' B0 ∩ range J, Ψ (F.lam u) = F.lam u := by
        rintro u ⟨hu, ur⟩
        have dat := data _ hu
        let p := (e.extend K).symm (F.lam u)
        have pe : p ∈ e.source := dat.2.1.1
        have ev : e.extend K p = F.lam u := dat.2.2
        have pf : p.1 ∈ (manifoldModel (n + 1)).boundary M := by
          refine (Ep y p pe).1.1 ?_
          rw [ev]
          exact F.κlam u
        obtain ⟨y', hy'⟩ := face p pf
        have y'c : y' ∈ c.source := by
          change ι y' ∈ e.source
          rw [hy']
          exact pe
        have cy : F.mu (K (e (ι y'))) = u := by
          rw [hy']
          change F.mu (e.extend K p) = u
          rw [ev, F.left]
        change d.extend K (Φ p) = F.lam u
        rw [← hy', (atface y').2, dv1 (y', 0) y'c]
        change ((Fin.cons (α := fun _ => ℝ) (Collaring.time (0 : Collaring.Time))
          (F.mu (K (e (ι y')))).1 : Fin (n + 1) → ℝ), (F.mu (K (e (ι y')))).2) = F.lam u
        rw [cy]
        refine Prod.ext (funext fun i => ?_) rfl
        induction i using Fin.cases with
        | zero => rfl
        | succ l => rfl
      have uu : UniqueDiffWithinAt ℝ (range J) u₀ := J.uniqueDiffOn u₀ u0r
      have d1 : HasFDerivWithinAt (Ψ ∘ F.lam) (D.comp F.lam) (range J) u₀ := by
        have Dd' : HasFDerivWithinAt Ψ D (range K) (F.lam u₀) := by rwa [lu]
        exact Dd'.comp u₀ F.lam.hasFDerivWithinAt fun u hu => F.into u hu
      have d2 : HasFDerivWithinAt (Ψ ∘ F.lam) F.lam (range J) u₀ := by
        refine F.lam.hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [A] with u hu
          exact val u hu
        · refine val u₀ ⟨?_, u0r⟩
          change F.lam u₀ ∈ B0
          rw [lu]
          exact v0B
      have eq := uu.eq d1 d2
      exact fun w => congrArg (fun L => L w) eq
    have zero : ∀ w, spaceCoord n (Ψ w) = hf ((e.extend K).symm w) := by
      intro w
      change Collaring.time (Collaring.atTime (hf ((e.extend K).symm w))) = _
      exact Collaring.time_atTime_of_nonneg (hfnn _)
    obtain ⟨L, Ld, Lt, La⟩ : ∃ L : SlabSpace n →L[ℝ] ℝ,
        HasFDerivWithinAt (fun w => hf ((e.extend K).symm w)) L (range K) v₀ ∧
        (∀ w, spaceCoord n w = 0 → L w = 0) ∧ 0 < L ((spaceFace n).axis ()) := by
      let s : Finset (((manifoldModel (n + 1)).boundary M × unitInterval) ⊕ Bool) :=
        (lf.point_finite z₀).toFinset
      have mems : ∀ i, i ∈ s ↔ z₀ ∈ tsupport (σρ i) := fun i =>
        (lf.point_finite z₀).mem_toFinset
      have near : ∀ᶠ p in 𝓝 z₀, ∀ i ∉ s, σρ i p = 0 := by
        have c : IsClosed (⋃ i : {i // i ∉ s}, tsupport (σρ i.1)) := by
          let _ := Θ.chartedSpace
          exact (lf.comp_injective Subtype.val_injective).isClosed_iUnion fun _ => isClosed_tsupport _
        have out : z₀ ∈ (⋃ i : {i // i ∉ s}, tsupport (σρ i.1))ᶜ := by
          intro h
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact i.2 ((mems i.1).2 hi)
        filter_upwards [c.isOpen_compl.mem_nhds out] with p hp i hi
        by_contra h
        let _ := Θ.chartedSpace
        exact hp (mem_iUnion.2 ⟨⟨i, hi⟩, subset_tsupport _ h⟩)
      have symmc : ContinuousWithinAt (e.extend K).symm (range K) v₀ :=
        (e.continuousAt_extend_symm (I := K) ze).continuousWithinAt
      have tn : Tendsto (e.extend K).symm (𝓝[range K] v₀) (𝓝 z₀) := by
        have a := symmc.tendsto
        rwa [vz] at a
      have rd : ∀ i ∈ s, DifferentiableWithinAt ℝ (fun w => σρ i ((e.extend K).symm w))
          (range K) v₀ := by
        intro i _
        let _ := Θ.chartedSpace
        have := Θ.isManifold
        have a : ContMDiffWithinAt 𝓘(ℝ, SlabSpace n) K ∞ (e.extend K).symm (range K) v₀ := by
          have b := contMDiffOn_extend_symm (I := K) (n := ∞) keys.1
          have m : v₀ ∈ K '' e.target := ⟨e z₀, e.map_source ze, rfl⟩
          have o : K '' e.target ∈ 𝓝[range K] v₀ := by
            rw [← e.extend_target']
            exact e.extend_target_mem_nhdsWithin ze
          exact (b v₀ m).mono_of_mem_nhdsWithin o
        have c' : ContMDiffAt K 𝓘(ℝ, ℝ) ∞ (σρ i) ((e.extend K).symm v₀) :=
          ((σρ i).contMDiff.of_le le_rfl).contMDiffAt
        have d' := c'.comp_contMDiffWithinAt v₀ a
        exact (contMDiffWithinAt_iff_contDiffWithinAt.1 d').differentiableWithinAt (by simp)
      have each : ∀ i ∈ s, ∃ L : SlabSpace n →L[ℝ] ℝ,
          HasFDerivWithinAt (fun w => k i ((e.extend K).symm w)) L (range K) v₀ ∧
          (∀ w, spaceCoord n w = 0 → L w = 0) ∧ 0 < L ((spaceFace n).axis ()) := by
        intro i hi
        have zi : z₀ ∈ Ob i := by
          let _ := Θ.chartedSpace
          exact hsub i ((mems i).1 hi)
        obtain ⟨a, aA, za, fc, keq⟩ : ∃ a ∈ Θ.atlas, z₀ ∈ a.source ∧
            (∀ p ∈ e.source, p ∈ a.source → spaceCoord n (e.extend K p) = 0 →
              spaceCoord n (a.extend K p) = 0) ∧
            ∀ᶠ p in 𝓝 z₀, k i p = spaceCoord n (a.extend K p) := by
          rcases i with y' | b
          · refine ⟨E y', Eat y', zi.1, fun p hp hp' h => ?_,
              Eventually.of_forall fun _ => rfl⟩
            exact (Ep y' p hp').1.2 ((Ep y p hp).1.1 h)
          cases b
          · have : Nonempty (((manifoldModel (n + 1)).boundary M × unitInterval)
                × Collaring.Time) := inferInstance
            let So : Set (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time) :=
              j ⁻¹' P
            have Soo : IsOpen So := P.isOpen.preimage jo.continuous
            have rm' : d.restr So ∈ η.atlas := restr_mem_atlas _ dm Soo
            have m : d.restr So ∈ (Θ.comap j jo).atlas :=
              mem_atlas_of_restrict_eq Pe rm' (by
                rw [OpenPartialHomeomorph.restr_source' _ _ Soo]
                exact inter_subset_right)
            rw [mem_atlas_comap_iff] at m
            let a := (jo.toOpenPartialHomeomorph j).symm.trans (d.restr So)
            have asrc : ∀ p, p ∈ range j → ji p ∈ d.source → p ∈ P → p ∈ a.source ∧
                a p = d (ji p) := by
              intro p pr pd pP
              have q : (jo.toOpenPartialHomeomorph j).symm p = ji p := by
                obtain ⟨w, rfl⟩ := pr
                rw [jij]
                exact jo.toOpenPartialHomeomorph_left_inv j
              refine ⟨?_, by
                change d ((jo.toOpenPartialHomeomorph j).symm p) = _
                rw [q]⟩
              refine ⟨by
                change p ∈ (jo.toOpenPartialHomeomorph j).target
                rw [jo.toOpenPartialHomeomorph_target]
                exact pr, ?_⟩
              change (jo.toOpenPartialHomeomorph j).symm p ∈ (d.restr So).source
              rw [q, OpenPartialHomeomorph.restr_source' _ _ Soo]
              refine ⟨pd, ?_⟩
              change j (ji p) ∈ P
              rw [jji p pP]
              exact pP
            have zP : z₀ ∈ P := zi
            have jz : ji z₀ = (y, 0) := jiface y
            have zd' : ji z₀ ∈ d.source := by
              rw [jz]
              exact ⟨yc, mem_univ _⟩
            have dk : ∀ p, p ∈ P → ji p ∈ d.source → spaceCoord n (a.extend K p)
                = Collaring.time (ji p).2 := by
              intro p pP pd
              have u := asrc p (Pj pP) pd pP
              change spaceCoord n (K (a p)) = _
              rw [u.2]
              change spaceCoord n (d.extend K (ji p)) = _
              rw [dv1 _ pd.1]
              rfl
            refine ⟨a, m, (asrc z₀ (Pj zP) zd' zP).1, fun p hp hp' h => ?_, ?_⟩
            · have pf := (Ep y p hp).1.1 h
              obtain ⟨y', hy'⟩ := face p pf
              have pP : p ∈ P := by
                have h1 : p ∈ (jo.toOpenPartialHomeomorph j).target := hp'.1
                have h2 : (jo.toOpenPartialHomeomorph j).symm p ∈ (d.restr So).source := hp'.2
                rw [jo.toOpenPartialHomeomorph_target] at h1
                have q : (jo.toOpenPartialHomeomorph j).symm p = ji p := by
                  obtain ⟨w, rfl⟩ := h1
                  rw [jij]
                  exact jo.toOpenPartialHomeomorph_left_inv j
                rw [q, OpenPartialHomeomorph.restr_source' _ _ Soo] at h2
                have h3 : j (ji p) ∈ P := h2.2
                have u : j (ji p) = p := invFun_eq h1
                rwa [u] at h3
              have pd : ji p ∈ d.source := by
                have h2 : (jo.toOpenPartialHomeomorph j).symm p ∈ (d.restr So).source := hp'.2
                have q : (jo.toOpenPartialHomeomorph j).symm p = ji p := by
                  obtain ⟨w, hw⟩ := Pj pP
                  rw [← hw, jij]
                  exact jo.toOpenPartialHomeomorph_left_inv j
                rw [q, OpenPartialHomeomorph.restr_source' _ _ Soo] at h2
                exact h2.1
              rw [dk p pP pd, ← hy', jiface]
              rfl
            · have c1 : ContinuousAt ji z₀ := by
                have q : ContinuousOn ji P := by
                  let _ := Θ.chartedSpace
                  let _ := (γ.prod halfline).chartedSpace
                  exact ContMDiffOn.continuousOn (I := slabModel n)
                    (I' := ((closedModel n).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (n := ∞) jiγ
                exact q.continuousAt (P.isOpen.mem_nhds zP)
              filter_upwards [P.isOpen.mem_nhds zP,
                c1.preimage_mem_nhds (d.open_source.mem_nhds zd')] with p pP pd
              exact (dk p pP pd).symm
          · exact (zi.1 (onface y)).elim
        have κ0 : spaceCoord n ≠ 0 := fun c' => by
          have a1 : spaceCoord n ((spaceFace n).axis ()) = 1 := (spaceFace n).self ()
          rw [c'] at a1
          exact zero_ne_one a1
        have κp : ∀ w ∈ range (slabModel n), 0 ≤ spaceCoord n w := fun w hw => by
          rw [range_slabModel] at hw
          exact hw.1
        obtain ⟨L, Ld, Lt, La⟩ := derivative_pos Θ (Eat y) aA ze za (spaceCoord n) κ0 κp fc v0s
        refine ⟨L, Ld.congr_of_eventuallyEq ?_ ?_, Lt, La⟩
        · exact tn.eventually keq
        · change k i ((e.extend K).symm v₀) = spaceCoord n (a.extend K ((e.extend K).symm v₀))
          rw [vz]
          exact keq.self_of_nhds
      choose! Li Lid Lit Lia using each
      have ki0 : ∀ i ∈ s, k i z₀ = 0 := fun i hi => by
        let _ := Θ.chartedSpace
        exact (kpos i z₀ (hsub i ((mems i).1 hi))).2.2 (onface y)
      have sumd : HasFDerivWithinAt
          (fun w => ∑ i ∈ s, σρ i ((e.extend K).symm w) * k i ((e.extend K).symm w))
          (∑ i ∈ s, σρ i z₀ • Li i) (range K) v₀ := by
        refine HasFDerivWithinAt.fun_sum fun i hi => ?_
        have a := (rd i hi).hasFDerivWithinAt
        have b := a.mul (Lid i hi)
        have c' : σρ i ((e.extend K).symm v₀) • Li i + k i ((e.extend K).symm v₀) •
            fderivWithin ℝ (fun w => σρ i ((e.extend K).symm w)) (range K) v₀
              = σρ i z₀ • Li i := by
          rw [vz, ki0 i hi, zero_smul, add_zero]
        exact c' ▸ b
      have total : ∑ i ∈ s, σρ i z₀ = 1 := by
        have a := one z₀
        rwa [finsum_eq_sum_of_support_subset _ (show support (fun i => σρ i z₀) ⊆ ↑s from
          fun i hi => by
            by_contra c'
            exact hi (near.self_of_nhds i c'))] at a
      have expand : ∀ p, (∀ i ∉ s, σρ i p = 0) → hf p = ∑ i ∈ s, σρ i p * k i p := by
        intro p hp
        refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
        by_contra c'
        exact hi (by
          change σρ i p * k i p = 0
          rw [hp i c', zero_mul])
      refine ⟨∑ i ∈ s, σρ i z₀ • Li i, sumd.congr_of_eventuallyEq ?_ ?_, fun w hw => ?_, ?_⟩
      · filter_upwards [tn.eventually near] with w hw
        exact expand _ hw
      · rw [vz]
        exact expand _ near.self_of_nhds
      · rw [sum_apply]
        exact Finset.sum_eq_zero fun i hi => by
          rw [smul_apply, Lit i hi w hw, smul_zero]
      · rw [sum_apply]
        obtain ⟨i, hi, pos⟩ : ∃ i ∈ s, 0 < σρ i z₀ := by
          by_contra c'
          push Not at c'
          have : ∑ i ∈ s, σρ i z₀ ≤ 0 := Finset.sum_nonpos c'
          linarith
        refine Finset.sum_pos' (fun l hl => ?_) ⟨i, hi, ?_⟩
        · rw [smul_apply, smul_eq_mul]
          exact mul_nonneg (nonneg _ _) (Lia l hl).le
        · rw [smul_apply, smul_eq_mul]
          exact mul_pos pos (Lia i hi)
    have eqL : L = (spaceCoord n).comp D := by
      have a : HasFDerivWithinAt (fun w => hf ((e.extend K).symm w))
          ((spaceCoord n).comp D) (range K) v₀ := by
        have b := (spaceCoord n).hasFDerivAt.comp_hasFDerivWithinAt v₀ Dd
        exact b.congr_of_eventuallyEq (Eventually.of_forall fun w => (zero w).symm) (zero v₀).symm
      exact (K.uniqueDiffOn v₀ v0r).eq Ld a
    have Dinj : Injective D := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have Lw : L w = 0 := by
        rw [eqL]
        change spaceCoord n (D w) = 0
        rw [hw, map_zero]
      have a1 : spaceCoord n ((spaceFace n).axis ()) = 1 := (spaceFace n).self ()
      have w0 : spaceCoord n w = 0 := by
        have a := Lt (w - spaceCoord n w • (spaceFace n).axis ()) (by
          rw [map_sub, map_smul, a1, smul_eq_mul, mul_one, sub_self])
        rw [map_sub, map_smul, Lw, zero_sub, neg_eq_zero, smul_eq_mul] at a
        exact (mul_eq_zero.1 a).resolve_right La.ne'
      have back : F.lam (F.mu w) = w := Prod.ext (cons_tailCLM w0) rfl
      have t := tangent (F.mu w)
      rw [back] at t
      rw [← t, hw]
    have eq : (d.extend K ∘ Φ) =ᶠ[𝓝 z₀] (Ψ ∘ e.extend K) := by
      filter_upwards [e.open_source.mem_nhds ze] with w hw
      have l : (e.extend K).symm (e.extend K w) = w := e.extend_left_inv hw
      exact (congrArg (d.extend K ∘ Φ) l).symm
    have inj := injective_mfderiv_of_charts Θ η Φ (Eat y) dm ze zd Wopen Φs zW Ψ Dd Dinj eq
    obtain ⟨V, Vo, zV, -, Vs, Vi, Vop, Vd⟩ :=
      exists_corner_nhds Θ η Φ Wopen zW Φs (Eat y) ze dm zd faces inj
    exact ⟨V, Vo, zV, Vs, Vi, Vop, Vd⟩
  obtain ⟨f, U, Uo, U0, femb, f0, fs, gs, gf, fU⟩ :=
    exists_collaring_of_retraction Θ η Φ ι ιc (fun y => (atface y).2) loc
  have fc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 femb.continuous
  let U₁ : Set (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time) :=
    U ∩ f ⁻¹' W
  have U₁o : IsOpen U₁ := fc.isOpen_inter_preimage Uo Wopen
  have U₁0 : ∀ z, (z, 0) ∈ U₁ := fun z => ⟨U0 z, by
    change f (z, 0) ∈ W
    rw [f0]
    exact (atface z).1⟩
  refine ⟨f, U₁, U₁o, U₁0, f0, ?_, fun p hp => ?_, fun z hz => ?_⟩
  · have emb1 : IsOpenEmbedding (f ∘ (Subtype.val : (⟨U₁, U₁o⟩ : Opens
        (((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time)) → _)) := by
      have e : f ∘ (Subtype.val : (⟨U₁, U₁o⟩ : Opens (((manifoldModel (n + 1)).boundary M
            × unitInterval) × Collaring.Time)) → _)
          = U.domRestrict f ∘ Set.inclusion (inter_subset_left : U₁ ⊆ U) := rfl
      rw [e]
      exact femb.comp (Topology.IsOpenEmbedding.inclusion inter_subset_left
        (U₁o.preimage continuous_subtype_val))
    refine ⟨emb1, ?_⟩
    have : Nonempty (⟨U₁, U₁o⟩ : Opens (((manifoldModel (n + 1)).boundary M × unitInterval)
        × Collaring.Time)) := ⟨⟨_, U₁0 (Classical.arbitrary _)⟩⟩
    let g : M × unitInterval → (⟨U₁, U₁o⟩ : Opens (((manifoldModel (n + 1)).boundary M
        × unitInterval) × Collaring.Time)) :=
      fun x => if h : Φ x ∈ U₁ then ⟨Φ x, h⟩ else Classical.arbitrary _
    have gval : ∀ w : (⟨U₁, U₁o⟩ : Opens (((manifoldModel (n + 1)).boundary M × unitInterval)
        × Collaring.Time)), Φ (f w.1) = w.1 := fun w => gf _ w.2.1
    have left : LeftInverse g (f ∘ Subtype.val) := fun w => by
      have h : Φ (f w.1) ∈ U₁ := by
        rw [gval]
        exact w.2
      change (if h : Φ (f w.1) ∈ U₁ then (⟨Φ (f w.1), h⟩ : (⟨U₁, U₁o⟩ : Opens _))
        else Classical.arbitrary _) = w
      rw [dite_eq_left h]
      exact Subtype.ext (gval w)
    refine comap_eq_of_smooth emb1 ?_ left ?_
    · have a := (smoothOn_iff_restrict η Θ f ⟨U₁, U₁o⟩).1 fun x hx => by
        let _ := η.chartedSpace
        let _ := Θ.chartedSpace
        exact (fs x hx.1).mono inter_subset_left
      exact a
    · have R : range (f ∘ (Subtype.val : (⟨U₁, U₁o⟩ : Opens _) → _)) ⊆ f '' U := by
        rintro _ ⟨w, rfl⟩
        exact ⟨w.1, w.2.1, rfl⟩
      let Rg : Opens (M × unitInterval) :=
        ⟨range (f ∘ (Subtype.val : (⟨U₁, U₁o⟩ : Opens _) → _)), emb1.isOpen_range⟩
      refine (smoothOn_iff_restrict Θ _ g Rg).2 (smooth_into_restrict ?_)
      have a := (smoothOn_iff_restrict Θ η Φ Rg).1 (gs.restrictSet R)
      have e : (fun x : Rg => ((g x.1).1 :
            ((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time))
          = Φ ∘ Subtype.val := by
        funext x
        obtain ⟨w, hw⟩ := x.2
        have h : Φ x.1 ∈ U₁ := by
          rw [← hw]
          change Φ (f w.1) ∈ U₁
          rw [gval]
          exact w.2
        change ((dite _ _ _ : (⟨U₁, U₁o⟩ : Opens _)) : _) = Φ x.1
        rw [dite_eq_left h]
      change (Θ.restrict Rg).Smooth η (fun x : Rg => ((g x.1).1 :
        ((manifoldModel (n + 1)).boundary M × unitInterval) × Collaring.Time))
      rw [e]
      exact a
  · have h : Φ (f p) = p := gf p hp.1
    have m : f p ∈ W := hp.2
    have s : ((projIcc (0 : ℝ) 1 zero_le_one (τ (f p)) : unitInterval) : ℝ) = τ (f p) := by
      rw [projIcc_of_mem _ ⟨τnn _, τ1 _⟩]
    have s0 : projIcc (0 : ℝ) 1 zero_le_one (τ (f p)) = 0 ↔ τ (f p) = 0 := by
      rw [Subtype.ext_iff, s]
      rfl
    have s1 : projIcc (0 : ℝ) 1 zero_le_one (τ (f p)) = 1 ↔ τ (f p) = 1 := by
      rw [Subtype.ext_iff, s]
      rfl
    have q0 : (Φ (f p)).1.2 = 0 ↔ (f p).2 = 0 := by
      change (G (ρr (v (f p)), projIcc 0 1 zero_le_one (τ (f p)))).2 = 0 ↔ _
      rw [G0]
      exact s0.trans (τ0 _ m.1).1
    have q1 : (Φ (f p)).1.2 = 1 ↔ (f p).2 = 1 := by
      change (G (ρr (v (f p)), projIcc 0 1 zero_le_one (τ (f p)))).2 = 1 ↔ _
      rw [G1]
      exact s1.trans (τ0 _ m.1).2
    rw [h] at q0 q1
    exact ⟨q0.symm, q1.symm⟩
  · have zO : ι z ∈ O := CO ⟨z, hz, rfl⟩
    have jz : j (z, 0) = ι z := j0 z
    have e1 : ∀ᶠ p in 𝓝 (z, (0 : Collaring.Time)), j p ∈ O ∧ j p ∈ f '' U₁ := by
      have t : Tendsto j (𝓝 (z, 0)) (𝓝 (ι z)) := jz ▸ jo.continuous.tendsto (z, 0)
      have img : IsOpen (f '' U₁) := by
        have e : f '' U₁ = f '' U ∩ W := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨p, hp, rfl⟩
            exact ⟨⟨p, hp.1, rfl⟩, hp.2⟩
          · rintro _ ⟨⟨p, hp, rfl⟩, hw⟩
            exact ⟨p, ⟨hp, hw⟩, rfl⟩
        rw [e]
        exact fU.inter Wopen
      refine (t.eventually (Oo.mem_nhds zO)).and (t.eventually (img.mem_nhds ?_))
      exact ⟨(z, 0), U₁0 z, f0 z⟩
    filter_upwards [e1] with p hp
    obtain ⟨w, hw, e⟩ := hp.2
    have a : Φ (j p) = p := by
      rw [(nearC _ hp.1).2, jij]
    have : w = p := by rw [← gf w hw.1, e, a]
    rw [this] at e
    exact e

end Novikov.Concordance
