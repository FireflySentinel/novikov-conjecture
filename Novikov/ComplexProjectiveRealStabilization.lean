module

public import Novikov.ComplexProjectiveEulerMicrobundle
public import Novikov.ComplexTorusRealification

@[expose] public section

noncomputable section

open CategoryTheory Set Filter Topology HomologicalComplex
open scoped Classical

namespace Novikov

open FiberHomeomorphism

lemma realFiberSplit_symm_zero (d : ℕ) : (realFiberSplit d).symm (0,0) = 0 := by
  exact Fin.snoc_init_self (0 : Fin (d+1) → ℝ)

def realStabilizedMicrobundle {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {d : ℕ}
    (b : TopologicalMicrobundle X E (Fin d → ℝ)) :
    TopologicalMicrobundle X (E × ℝ) (Fin (d+1)→ℝ) :=
  (b.stabilize ℝ).mapFiber (realFiberSplit d).symm (realFiberSplit_symm_zero d)

section RealStabilization

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {d : ℕ}
    {b : TopologicalMicrobundle X E (Fin d → ℝ)}

def TopologicalMicrobundle.Trivialization.realStabilize (t : b.Trivialization) :
    (realStabilizedMicrobundle b).Trivialization where
  base := t.base
  open_base := t.open_base
  coordinates := (t.coordinates.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph
    (realFiberCoordinates X d).symm
  target_eq := by
    ext z
    change ((z.1,Fin.init z.2),z.2 (Fin.last d)) ∈ t.coordinates.target ×ˢ univ ↔ z ∈ t.base ×ˢ univ
    rw [t.target_eq]
    simp
  projection_eq z hz := t.projection_eq z.1 hz.1
  section_mem x hx := ⟨t.section_mem x hx,mem_univ _⟩
  section_eq x hx := by
    change ((t.coordinates (b.sectionMap x)).1,
      Fin.snoc (α:=fun _ => ℝ) (t.coordinates (b.sectionMap x)).2 0) = (x,0)
    rw [t.section_eq x hx]
    exact Prod.ext rfl (realFiberSplit_symm_zero d)

theorem TopologicalMicrobundle.Trivialization.realStabilize_transitionGerm
    {Y : Type} [TopologicalSpace Y] (s t : b.Trivialization) (f : C(Y,X))
    (hf : ∀ y, f y ∈ s.base ∩ t.base) :
    s.realStabilize.transitionGerm t.realStabilize f hf =
      FiberGerm.realStabilize d (s.transitionGerm t f hf) := by
  apply (FiberGerm.mk_eq_iff _ _).mpr
  exact Eventually.of_forall fun _ => rfl

def microbundleChartNerve_realStabilize (b : TopologicalMicrobundle X E (Fin d → ℝ)) :
    microbundleChartNerve b ⟶ microbundleChartNerve (realStabilizedMicrobundle b) where
  app _ := TypeCat.ofHom (fun p => ⟨p.baseMap,fun i => (p.charts i).realStabilize,p.image_mem⟩)
  naturality _ _ _ := rfl

theorem microbundleChartNerve_realStabilize_forget (b : TopologicalMicrobundle X E (Fin d → ℝ)) :
    microbundleChartNerve_realStabilize b ≫ microbundleChartNerve_forget (realStabilizedMicrobundle b) =
      microbundleChartNerve_forget b := rfl

theorem microbundleChartNerve_realStabilize_classifying (b : TopologicalMicrobundle X E (Fin d → ℝ)) :
    microbundleChartNerve_realStabilize b ≫ microbundleChartNerve_classifying (realStabilizedMicrobundle b) =
      microbundleChartNerve_classifying b ≫ SSet.uliftFunctor.map (germClassifying_stabilize d) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply ULift.ext
  let q : MicrobundleChartSimplex (realStabilizedMicrobundle b) n.unop :=
    ⟨p.baseMap,fun i => (p.charts i).realStabilize,p.image_mem⟩
  let G : ComposableArrows (SingleObj (FiberGerm (SimplexWeight n.unop) (Fin (d+1)→ℝ))) n.unop.len :=
    (germClassifying_stabilize d).app n p.germArrows
  change q.germArrows = G
  refine ComposableArrows.ext (F:=q.germArrows) (G:=G) (fun _ => rfl) ?_
  intro i hi
  change i < n.unop.len at hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  exact (p.charts ⟨i,by omega⟩).realStabilize_transitionGerm (p.charts ⟨i+1,by omega⟩)
    p.baseMap (fun z => ⟨p.image_mem _ z,p.image_mem _ z⟩)

theorem germClassifying_realStabilize_toStable (d : ℕ) :
    germClassifying_stabilize d ≫ germClassifying_toStable (d+1) = germClassifying_toStable d := by
  have h := Limits.colimit.w (Functor.ofSequence germClassifying_stabilize) (homOfLE (Nat.le_succ d))
  rwa [Functor.ofSequence_map_homOfLE_succ] at h

theorem microbundleChartNerve_realStabilize_stableClassifying
    (b : TopologicalMicrobundle X E (Fin d → ℝ)) :
    microbundleChartNerve_realStabilize b ≫ microbundleChartNerve_classifying (realStabilizedMicrobundle b) ≫
      SSet.uliftFunctor.map (germClassifying_toStable (d+1)) =
      microbundleChartNerve_classifying b ≫ SSet.uliftFunctor.map (germClassifying_toStable d) := by
  rw [← Category.assoc, microbundleChartNerve_realStabilize_classifying, Category.assoc,
    ← SSet.uliftFunctor.map_comp, germClassifying_realStabilize_toStable]

end RealStabilization

section StableComparison

variable {X E E' E'' : Type} [MetricSpace X] [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace E''] {d d' d'' : ℕ}
    {b : TopologicalMicrobundle X E (Fin d → ℝ)} {b' : TopologicalMicrobundle X E' (Fin d' → ℝ)}
    {c : TopologicalMicrobundle X E'' (Fin d'' → ℝ)}

def MicrobundleMetricCover.stableSimplicialClassifyingHomology (C : MicrobundleMetricCover b) (q : ℕ) :
    rationalHomology (TopCat.of X) q →ₗ[ℚ]
      (freeSimplicialComplex (SSet.uliftFunctor.obj stableGermClassifyingSimplicialSet)).homology q :=
  (homologyMap (freeSimplicialComplexMap (C.stableClassifying b)) q).hom.comp
    (C.homologyIso b q).inv.hom

lemma MicrobundleMetricCover.stableClassifyingHomology_factor (C : MicrobundleMetricCover b) (q : ℕ) :
    C.stableClassifyingHomology b q =
      ((homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) q).mapIso
        (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace))).symm.hom.hom.comp
      ((homologyMap (freeSimplicialComplexMap (sSetTopAdj.unit.app
        (SSet.uliftFunctor.obj stableGermClassifyingSimplicialSet))) q).hom.comp
        (C.stableSimplicialClassifyingHomology q)) := by
  simp only [MicrobundleMetricCover.stableClassifyingHomology,MicrobundleMetricCover.stableClassifyingSingular,
    MicrobundleMetricCover.stableSimplicialClassifyingHomology,freeSimplicialComplexMap_comp_exact,
    homologyMap_comp,ModuleCat.hom_comp,LinearMap.comp_assoc]
  rfl

lemma microbundleFreeSimplicialHomology_comp {S T V : SSet.{0}} (f : S ⟶ T) (g : T ⟶ V) (q : ℕ) :
    homologyMap (freeSimplicialComplexMap (f ≫ g)) q =
      homologyMap (freeSimplicialComplexMap f) q ≫ homologyMap (freeSimplicialComplexMap g) q := by
  rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp]

lemma MicrobundleMetricCover.stableSimplicialClassifyingHomology_refine
    (C D : MicrobundleMetricCover b) (h : C.radius ≤ D.radius) (q : ℕ) :
    C.stableSimplicialClassifyingHomology q = D.stableSimplicialClassifyingHomology q := by
  let i := SSet.Subcomplex.homOfLE (C.small_mono b D h)
  have hi : homologyMap (freeSimplicialComplexMap i) q ≫ (D.homologyIso b q).hom = (C.homologyIso b q).hom :=
    C.homologyIso_refine b D h q
  have hinv : (C.homologyIso b q).hom ≫ (D.homologyIso b q).inv = homologyMap (freeSimplicialComplexMap i) q := by
    rw [← hi, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let j := i ≫ D.chartSection b
  have hbase : j ≫ microbundleChartNerve_forget b = C.chartSection b ≫ microbundleChartNerve_forget b := by
    rw [Category.assoc,D.chartSection_forget,C.chartSection_forget]
    rfl
  have hh := freeSimplicialHomologyMap_homotopy (microbundleChartNerve_homotopy j (C.chartSection b) hbase) q
  let post := microbundleChartNerve_classifying b ≫ SSet.uliftFunctor.map (germClassifying_toStable d)
  have hD : i ≫ D.stableClassifying b = j ≫ post := by
    simp only [j,post,MicrobundleMetricCover.stableClassifying,MicrobundleMetricCover.classifying,Category.assoc]
  have hC : C.stableClassifying b = C.chartSection b ≫ post := by
    simp only [post,MicrobundleMetricCover.stableClassifying,MicrobundleMetricCover.classifying,Category.assoc]
  suffices hEq : ModuleCat.ofHom (C.stableSimplicialClassifyingHomology q) = ModuleCat.ofHom (D.stableSimplicialClassifyingHomology q) from
    congrArg ModuleCat.Hom.hom hEq
  apply (cancel_epi (C.homologyIso b q).hom).mp
  change (C.homologyIso b q).hom ≫ (C.homologyIso b q).inv ≫ homologyMap (freeSimplicialComplexMap (C.stableClassifying b)) q =
    (C.homologyIso b q).hom ≫ (D.homologyIso b q).inv ≫ homologyMap (freeSimplicialComplexMap (D.stableClassifying b)) q
  rw [Iso.hom_inv_id_assoc,← Category.assoc,hinv,← homologyMap_comp,
    ← freeSimplicialComplexMap_comp_exact,hC,hD,
    microbundleFreeSimplicialHomology_comp (C.chartSection b) post q,
    microbundleFreeSimplicialHomology_comp j post q,hh]

theorem MicrobundleMetricCover.stableSimplicialClassifyingHomology_compare
    (C : MicrobundleMetricCover b) (D : MicrobundleMetricCover b')
    (f : microbundleChartNerve b ⟶ microbundleChartNerve c)
    (g : microbundleChartNerve b' ⟶ microbundleChartNerve c)
    (hf : f ≫ microbundleChartNerve_forget c = microbundleChartNerve_forget b)
    (hg : g ≫ microbundleChartNerve_forget c = microbundleChartNerve_forget b')
    (hf' : f ≫ microbundleChartNerve_classifying c ≫ SSet.uliftFunctor.map (germClassifying_toStable d'') =
      microbundleChartNerve_classifying b ≫ SSet.uliftFunctor.map (germClassifying_toStable d))
    (hg' : g ≫ microbundleChartNerve_classifying c ≫ SSet.uliftFunctor.map (germClassifying_toStable d'') =
      microbundleChartNerve_classifying b' ≫ SSet.uliftFunctor.map (germClassifying_toStable d'))
    (q : ℕ) : C.stableSimplicialClassifyingHomology q = D.stableSimplicialClassifyingHomology q := by
  let r := min C.radius D.radius
  have hr₁ : r ≤ C.radius := min_le_left _ _
  have hr₂ : r ≤ D.radius := min_le_right _ _
  let C₀ : MicrobundleMetricCover b := ⟨r,lt_min C.radius_pos D.radius_pos,C.chart,
    fun x => (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hr₁ (by norm_num))).trans (C.ball_mem x)⟩
  let D₀ : MicrobundleMetricCover b' := ⟨r,lt_min C.radius_pos D.radius_pos,D.chart,
    fun x => (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hr₂ (by norm_num))).trans (D.ball_mem x)⟩
  rw [← C₀.stableSimplicialClassifyingHomology_refine C hr₁ q, ← D₀.stableSimplicialClassifyingHomology_refine D hr₂ q]
  let j : (C₀.small b : SSet) ⟶ microbundleChartNerve c := C₀.chartSection b ≫ f
  let k : (C₀.small b : SSet) ⟶ microbundleChartNerve c := D₀.chartSection b' ≫ g
  have hbase : j ≫ microbundleChartNerve_forget c = k ≫ microbundleChartNerve_forget c := by
    change (C₀.chartSection b ≫ f) ≫ microbundleChartNerve_forget c =
      (D₀.chartSection b' ≫ g) ≫ microbundleChartNerve_forget c
    rw [Category.assoc,Category.assoc,hf,hg,C₀.chartSection_forget,D₀.chartSection_forget]
    rfl
  have hh := freeSimplicialHomologyMap_homotopy (microbundleChartNerve_homotopy j k hbase) q
  let post := microbundleChartNerve_classifying c ≫ SSet.uliftFunctor.map (germClassifying_toStable d'')
  have hC : C₀.stableClassifying b = j ≫ post := by
    unfold MicrobundleMetricCover.stableClassifying MicrobundleMetricCover.classifying
    rw [Category.assoc,← hf']
    exact (Category.assoc _ _ _).symm
  have hD : D₀.stableClassifying b' = k ≫ post := by
    unfold MicrobundleMetricCover.stableClassifying MicrobundleMetricCover.classifying
    rw [Category.assoc,← hg']
    exact (Category.assoc _ _ _).symm
  have h : homologyMap (freeSimplicialComplexMap (C₀.stableClassifying b)) q =
      homologyMap (freeSimplicialComplexMap (D₀.stableClassifying b')) q := by
    rw [hC,hD]
    exact (microbundleFreeSimplicialHomology_comp j post q).trans
      ((congrArg (fun a => a ≫ homologyMap (freeSimplicialComplexMap post) q) hh).trans
        (microbundleFreeSimplicialHomology_comp k post q).symm)
  have hlinear := congrArg ModuleCat.Hom.hom h
  unfold MicrobundleMetricCover.stableSimplicialClassifyingHomology
  rw [hlinear]
  rfl

end StableComparison

open PontryaginDef

def projectiveRealTangentMicrobundle (n : ℕ) :
    TopologicalMicrobundle (ComplexProjectiveSpace (n+1))
      (ComplexProjectiveSpace (n+1) × ComplexProjectiveSpace (n+1)) (Fin (2*n)→ℝ) := by
  let : ChartedSpace (Fin (2*n)→ℝ) (Fin n→ℂ) := (complexTorusRealHomeomorph n).symm.chartedSpace
  let : ChartedSpace (Fin (2*n)→ℝ) (ComplexProjectiveSpace (n+1)) :=
    ChartedSpace.comp (Fin (2*n)→ℝ) (Fin n→ℂ) (ComplexProjectiveSpace (n+1))
  exact tangentMicrobundle (ComplexProjectiveSpace (n+1)) (Fin (2*n)→ℝ)

def projectiveRealTangentMicrobundle_isomorphism (n : ℕ)
    (M : ClosedOrientedManifold.{0} (2*n)) (e : M.space ≃ₜ ComplexProjectiveSpace (n+1)) :
    TopologicalMicrobundle.Isomorphism M.topologicalTangentMicrobundle (projectiveRealTangentMicrobundle n) where
  base := e
  total := e.prodCongr e
  section_eq _ := rfl
  projection_eq _ := rfl

def projectiveRealEulerMicrobundle (n : ℕ) :
    TopologicalMicrobundle (ComplexProjectiveSpace (n+1)) (projectiveEulerBundle (n+1)) (Fin (2*(n+1))→ℝ) :=
  (projectiveEulerMicrobundle (n+1)).mapFiber (complexTorusRealHomeomorph (n+1)) (complexTorusRealHomeomorph_zero (n+1))

def projectiveRealGraphMicrobundle (n : ℕ) :
    TopologicalMicrobundle (ComplexProjectiveSpace (n+1)) (projectiveGraphDomain (n+1)) (Fin (2*(n+1))→ℝ) :=
  (projectiveGraphMicrobundle (n+1)).mapFiber (complexTorusRealHomeomorph (n+1)) (complexTorusRealHomeomorph_zero (n+1))

def projectiveRealGraphToEulerIso (n : ℕ) :
    TopologicalMicrobundle.Isomorphism (projectiveRealGraphMicrobundle n) (projectiveRealEulerMicrobundle n) where
  base := Homeomorph.refl _
  total := projectiveStableTangentHomeomorph (n+1)
  section_eq p := (projectiveStableTangent_isomorphism (n+1)).section_eq p
  projection_eq z := (projectiveStableTangent_isomorphism (n+1)).projection_eq z

def projectiveGraphRealInclusion (n : ℕ) : projectiveGraphDomain (n+1) →
    (((ComplexProjectiveSpace (n+1) × ComplexProjectiveSpace (n+1)) × ℝ) × ℝ) :=
  fun x => ((x.val.1,x.val.2.re),x.val.2.im)

lemma projectiveGraphRealInclusion_isOpenEmbedding (n : ℕ) :
    IsOpenEmbedding (projectiveGraphRealInclusion n) := by
  let X := ComplexProjectiveSpace (n+1)
  let h : ((X × X) × ℂ) ≃ₜ (((X × X) × ℝ) × ℝ) :=
    ((Homeomorph.refl (X × X)).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans (Homeomorph.prodAssoc _ ℝ ℝ).symm
  exact h.isOpenEmbedding.comp (projectiveGraphDomain_isOpen (n+1)).isOpenEmbedding_subtypeVal

abbrev projectiveDoubleStabilizedRealTangent (n : ℕ) :=
  realStabilizedMicrobundle (realStabilizedMicrobundle (projectiveRealTangentMicrobundle n))

def projectiveRealGraphNerveToStabilizedTangent (n : ℕ) :
    microbundleChartNerve (projectiveRealGraphMicrobundle n) ⟶
      microbundleChartNerve (projectiveDoubleStabilizedRealTangent n) := by
  let : Nonempty (ComplexProjectiveSpace (n+1)) :=
    ⟨(complexProjectiveAffineInverse (Fin.last n) 0).val⟩
  exact microbundleChartNerve_extendTotal (projectiveGraphRealInclusion_isOpenEmbedding n)
    (fun _ => rfl) (fun _ => rfl)

theorem projectiveRealGraphNerveToStabilizedTangent_classifying (n : ℕ) :
    projectiveRealGraphNerveToStabilizedTangent n ≫
      microbundleChartNerve_classifying (projectiveDoubleStabilizedRealTangent n) =
        microbundleChartNerve_classifying (projectiveRealGraphMicrobundle n) := by
  let : Nonempty (ComplexProjectiveSpace (n+1)) :=
    ⟨(complexProjectiveAffineInverse (Fin.last n) 0).val⟩
  exact microbundleChartNerve_extendTotal_classifying (projectiveGraphRealInclusion_isOpenEmbedding n)
    (fun _ => rfl) (fun _ => rfl)

def projectiveRealEulerNerveToStabilizedTangent (n : ℕ) :
    microbundleChartNerve (projectiveRealEulerMicrobundle n) ⟶
      microbundleChartNerve (projectiveDoubleStabilizedRealTangent n) :=
  microbundleChartNerve_pullback (projectiveRealGraphToEulerIso n) ≫ projectiveRealGraphNerveToStabilizedTangent n

theorem projectiveRealEulerNerveToStabilizedTangent_classifying (n : ℕ) :
    projectiveRealEulerNerveToStabilizedTangent n ≫
      microbundleChartNerve_classifying (projectiveDoubleStabilizedRealTangent n) =
        microbundleChartNerve_classifying (projectiveRealEulerMicrobundle n) := by
  rw [projectiveRealEulerNerveToStabilizedTangent,Category.assoc,
    projectiveRealGraphNerveToStabilizedTangent_classifying,microbundleChartNerve_pullback_classifying]

theorem projectiveRealEulerNerveToStabilizedTangent_forget (n : ℕ) :
    projectiveRealEulerNerveToStabilizedTangent n ≫ microbundleChartNerve_forget (projectiveDoubleStabilizedRealTangent n) =
      microbundleChartNerve_forget (projectiveRealEulerMicrobundle n) := by
  let : Nonempty (ComplexProjectiveSpace (n+1)) :=
    ⟨(complexProjectiveAffineInverse (Fin.last n) 0).val⟩
  have hgraph : projectiveRealGraphNerveToStabilizedTangent n ≫
      microbundleChartNerve_forget (projectiveDoubleStabilizedRealTangent n) =
        microbundleChartNerve_forget (projectiveRealGraphMicrobundle n) :=
    microbundleChartNerve_extendTotal_forget (b':=projectiveRealGraphMicrobundle n)
      (b:=projectiveDoubleStabilizedRealTangent n) (projectiveGraphRealInclusion_isOpenEmbedding n)
      (fun _ => rfl) (fun _ => rfl)
  rw [projectiveRealEulerNerveToStabilizedTangent,Category.assoc,hgraph]
  let j := microbundleChartNerve_pullback (projectiveRealGraphToEulerIso n) ≫
    microbundleChartNerve_forget (projectiveRealGraphMicrobundle n)
  have h : j ≫ TopCat.toSSet.map (𝟙 (TopCat.of (ComplexProjectiveSpace (n+1)))) =
      microbundleChartNerve_forget (projectiveRealEulerMicrobundle n) :=
    microbundleChartNerve_pullback_forget (projectiveRealGraphToEulerIso n)
  exact (Category.comp_id j).symm.trans
    ((congrArg (fun f => j ≫ f) (TopCat.toSSet.map_id (TopCat.of (ComplexProjectiveSpace (n+1))))).symm.trans h)

theorem projectiveRealEuler_stableSimplicialClassifyingHomology (n : ℕ) :
    letI : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
    ∀ (C : MicrobundleMetricCover (projectiveRealEulerMicrobundle n))
      (D : MicrobundleMetricCover (projectiveRealTangentMicrobundle n)) (q : ℕ),
      C.stableSimplicialClassifyingHomology q = D.stableSimplicialClassifyingHomology q := by
  intro C D q
  let : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
  let b := projectiveRealTangentMicrobundle n
  let g := microbundleChartNerve_realStabilize b ≫ microbundleChartNerve_realStabilize (realStabilizedMicrobundle b)
  apply C.stableSimplicialClassifyingHomology_compare D (projectiveRealEulerNerveToStabilizedTangent n) g
  · exact projectiveRealEulerNerveToStabilizedTangent_forget n
  · rw [Category.assoc,microbundleChartNerve_realStabilize_forget,microbundleChartNerve_realStabilize_forget]
  · rw [← Category.assoc,projectiveRealEulerNerveToStabilizedTangent_classifying]
    rfl
  · rw [Category.assoc,microbundleChartNerve_realStabilize_stableClassifying,
      microbundleChartNerve_realStabilize_stableClassifying]

theorem projectiveRealEuler_stableClassifyingHomology (n : ℕ) :
    letI : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
    ∀ (C : MicrobundleMetricCover (projectiveRealEulerMicrobundle n))
      (D : MicrobundleMetricCover (projectiveRealTangentMicrobundle n)) (q : ℕ),
      C.stableClassifyingHomology (projectiveRealEulerMicrobundle n) q =
        D.stableClassifyingHomology (projectiveRealTangentMicrobundle n) q := by
  intro C D q
  let : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
  rw [C.stableClassifyingHomology_factor,D.stableClassifyingHomology_factor,
    projectiveRealEuler_stableSimplicialClassifyingHomology n C D]

end Novikov
