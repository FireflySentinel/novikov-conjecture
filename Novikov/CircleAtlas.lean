module

public import Novikov.UniversalChern

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite Convexity Set HomologicalComplex
open scoped Simplicial MonoidalCategory

structure CircleAtlas (X ι : Type) [TopologicalSpace X] where
  base : ι → Set X
  open_base : ∀ i, IsOpen (base i)
  cover : (Set.univ : Set X) ⊆ ⋃ i,base i
  transition : ∀ i j, C(↥(base i∩base j),RealCircle)
  transition_self : ∀ i (x : base i), transition i i ⟨x.val,x.property,x.property⟩=0
  transition_trans : ∀ i j k (x : X) (hi : x∈base i) (hj : x∈base j) (hk : x∈base k),
    transition i k ⟨x,hi,hk⟩=transition j k ⟨x,hj,hk⟩+transition i j ⟨x,hi,hj⟩

namespace CircleAtlas

section Topological

variable {X ι : Type} [TopologicalSpace X] (A : CircleAtlas X ι)

structure ChartSimplex (n : SimplexCategory) where
  baseMap : C(SimplexWeight n,X)
  charts : Fin (n.len+1) → ι
  image_mem : ∀ i x, baseMap x∈A.base (charts i)

namespace ChartSimplex

variable {A} {n m k : SimplexCategory}

theorem extensionality (p q : A.ChartSimplex n) (hb : p.baseMap=q.baseMap) (hc : p.charts=q.charts) : p=q := by
  cases p
  cases q
  cases hb
  cases hc
  rfl

def restrict (f : m ⟶ n) (p : A.ChartSimplex n) : A.ChartSimplex m where
  baseMap := p.baseMap.comp (simplexWeightsMap f)
  charts i := p.charts (f i)
  image_mem i x := p.image_mem (f i) (simplexWeightsMap f x)

theorem restrict_id (p : A.ChartSimplex n) : restrict (𝟙 n) p=p := by
  apply extensionality
  · change p.baseMap.comp (simplexWeightsMap (𝟙 n))=p.baseMap
    rw [simplexWeightsMap_id,ContinuousMap.comp_id]
  · rfl

theorem restrict_comp (f : k ⟶ m) (g : m ⟶ n) (p : A.ChartSimplex n) : restrict (f≫g) p=restrict f (restrict g p) := by
  apply extensionality
  · change p.baseMap.comp (simplexWeightsMap (f≫g))=(p.baseMap.comp (simplexWeightsMap g)).comp (simplexWeightsMap f)
    rw [simplexWeightsMap_comp,ContinuousMap.comp_assoc]
  · rfl

def transitionFamily (p : A.ChartSimplex n) (i j : Fin (n.len+1)) : C(SimplexWeight n,RealCircle) :=
  (A.transition (p.charts i) (p.charts j)).comp
    ⟨fun x => ⟨p.baseMap x,p.image_mem i x,p.image_mem j x⟩,p.baseMap.continuous.subtype_mk _⟩

theorem transitionFamily_self (p : A.ChartSimplex n) (i : Fin (n.len+1)) : p.transitionFamily i i=0 :=
  ContinuousMap.ext fun x => A.transition_self (p.charts i) ⟨p.baseMap x,p.image_mem i x⟩

theorem transitionFamily_trans (p : A.ChartSimplex n) (i j k : Fin (n.len+1)) :
    p.transitionFamily i k=p.transitionFamily j k+p.transitionFamily i j :=
  ContinuousMap.ext fun x => A.transition_trans (p.charts i) (p.charts j) (p.charts k) (p.baseMap x) (p.image_mem i x) (p.image_mem j x) (p.image_mem k x)

def classify (p : A.ChartSimplex n) : AdditiveBarSimplex RealCircle n where
  vertices i := p.transitionFamily 0 i
  zero_vertex := p.transitionFamily_self 0

theorem classify_restrict (f : m ⟶ n) (p : A.ChartSimplex n) :
    (restrict f p).classify=AdditiveBarSimplex.restrict f p.classify := by
  apply AdditiveBarSimplex.extensionality
  funext i
  apply ContinuousMap.ext
  intro x
  let y := simplexWeightsMap f x
  have h := ContinuousMap.congr_fun (p.transitionFamily_trans 0 (f 0) (f i)) y
  change p.transitionFamily (f 0) (f i) y=p.transitionFamily 0 (f i) y-p.transitionFamily 0 (f 0) y
  exact (eq_sub_iff_add_eq).mpr h.symm

end ChartSimplex

def chartNerve : SSet.{0} where
  obj n := A.ChartSimplex n.unop
  map f := TypeCat.ofHom (ChartSimplex.restrict f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ ChartSimplex.restrict_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (ChartSimplex.restrict_comp g.unop f.unop)

def chartNerve_forget : A.chartNerve ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app n := TypeCat.ofHom fun p => (TopCat.toSSetObjEquiv (TopCat.of X) n).symm p.baseMap
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun p =>
    (TopCat.toSSetObjEquiv_symm_naturality (X:=TopCat.of X) f.unop p.baseMap).symm

def chartNerve_classify : A.chartNerve ⟶ additiveBarSimplicialSet RealCircle where
  app _ := TypeCat.ofHom ChartSimplex.classify
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (ChartSimplex.classify_restrict f.unop)

def ChartSimplex.mix {n : SimplexCategory} (p q : A.ChartSimplex n) (h : p.baseMap=q.baseMap)
    (η : Fin (n.len+1) → Fin 2) : A.ChartSimplex n where
  baseMap := p.baseMap
  charts i := if η i=0 then p.charts i else q.charts i
  image_mem i x := by
    split_ifs
    · exact p.image_mem i x
    · rw [h]
      exact q.image_mem i x

theorem chartNerve_sameBase {S : SSet.{0}} (f g : S ⟶ A.chartNerve)
    (h : f≫A.chartNerve_forget=g≫A.chartNerve_forget) (n : SimplexCategoryᵒᵖ) (s : S.obj n) :
    (f.app n s).baseMap=(g.app n s).baseMap := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) n).symm.injective
  exact ConcreteCategory.congr_hom (congrArg (fun φ : S ⟶ TopCat.toSSet.obj (TopCat.of X) => φ.app n) h) s

def chartNerve_mix {S : SSet.{0}} (f g : S ⟶ A.chartNerve)
    (h : f≫A.chartNerve_forget=g≫A.chartNerve_forget) : S⊗Δ[1] ⟶ A.chartNerve where
  app n := TypeCat.ofHom fun z => ChartSimplex.mix A (f.app n z.1) (g.app n z.1)
    (A.chartNerve_sameBase f g h n z.1) (SSet.stdSimplex.asOrderHom z.2)
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro z
    have hf : f.app m (S.map a z.1)=ChartSimplex.restrict a.unop (f.app n z.1) := ConcreteCategory.congr_hom (f.naturality a) z.1
    have hg : g.app m (S.map a z.1)=ChartSimplex.restrict a.unop (g.app n z.1) := ConcreteCategory.congr_hom (g.naturality a) z.1
    change ChartSimplex.mix A (f.app m (S.map a z.1)) (g.app m (S.map a z.1)) (A.chartNerve_sameBase f g h m (S.map a z.1))
      (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.obj ⦋1⦌).map a z.2)) =
      ChartSimplex.restrict a.unop (ChartSimplex.mix A (f.app n z.1) (g.app n z.1) (A.chartNerve_sameBase f g h n z.1) (SSet.stdSimplex.asOrderHom z.2))
    apply ChartSimplex.extensionality
    · change (f.app m (S.map a z.1)).baseMap=(f.app n z.1).baseMap.comp (simplexWeightsMap a.unop)
      exact congrArg (fun p : A.ChartSimplex m.unop => p.baseMap) hf
    · funext i
      change (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then (f.app m (S.map a z.1)).charts i else (g.app m (S.map a z.1)).charts i)=
        (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then (f.app n z.1).charts (a.unop i) else (g.app n z.1).charts (a.unop i))
      rw [hf,hg]
      rfl

def chartNerve_homotopy {S : SSet.{0}} (f g : S ⟶ A.chartNerve)
    (h : f≫A.chartNerve_forget=g≫A.chartNerve_forget) : SSet.Homotopy f g where
  h := A.chartNerve_mix f g h
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply ChartSimplex.extensionality
    · rfl
    · funext i
      change (if (0:Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(f.app n x).charts i
      rw [ite_eq_left rfl]
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply ChartSimplex.extensionality
    · exact A.chartNerve_sameBase f g h n x
    · funext i
      change (if (1:Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(g.app n x).charts i
      rw [ite_eq_right (by decide)]
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

end Topological

section OpenCover

variable {X ι : Type} [TopologicalSpace X] (A : CircleAtlas X ι)

structure OpenCover (κ : Type) where
  sets : κ→Set X
  open_sets : ∀ i, IsOpen (sets i)
  cover : (Set.univ : Set X)⊆⋃ i,sets i
  chart : X→ι
  chart_mem : ∀ i x, x∈sets i → sets i⊆A.base (chart x)

namespace OpenCover

variable {A} {κ κ' : Type}

def small (C : A.OpenCover κ) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  smallSingularSubcomplex (TopCat.of X) C.sets

def chartSimplex (C : A.OpenCover κ) {n : SimplexCategoryᵒᵖ} (s : C.small |>.obj n) : A.ChartSimplex n.unop where
  baseMap := (TopCat.of X).toSSetObjEquiv n s.val
  charts i := C.chart ((TopCat.of X).toSSetObjEquiv n s.val (StdSimplex.single i))
  image_mem i z := by
    obtain ⟨j,hj⟩ := s.property
    apply C.chart_mem j _ (hj (Set.mem_range_self (f:=(TopCat.of X).toSSetObjEquiv n s.val) (StdSimplex.single i)))
    exact hj (Set.mem_range_self (f:=(TopCat.of X).toSSetObjEquiv n s.val) z)

def chartSection (C : A.OpenCover κ) : (C.small : SSet.{0}) ⟶ A.chartNerve where
  app _ := TypeCat.ofHom C.chartSimplex
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ChartSimplex.extensionality
    · apply ContinuousMap.ext
      intro z
      exact TopCat.toSSetObjEquiv_naturality_apply f.unop s.val z
    · funext i
      change C.chart ((TopCat.of X).toSSetObjEquiv m ((TopCat.toSSet.obj (TopCat.of X)).map f s.val)
        (StdSimplex.single i))=C.chart ((TopCat.of X).toSSetObjEquiv n s.val (StdSimplex.single (f.unop i)))
      apply congrArg C.chart
      exact (TopCat.toSSetObjEquiv_naturality_apply f.unop s.val (StdSimplex.single i)).trans
        (congrArg ((TopCat.of X).toSSetObjEquiv n s.val) (StdSimplex.map_single i f.unop))

theorem chartSection_forget (C : A.OpenCover κ) : C.chartSection≫A.chartNerve_forget=C.small.ι := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact (TopCat.toSSetObjEquiv (TopCat.of X) n).symm_apply_apply s.val

def classifying (C : A.OpenCover κ) : (C.small : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle := C.chartSection≫A.chartNerve_classify

def homologyIso (C : A.OpenCover κ) (n : ℕ) : (freeSimplicialComplex C.small).homology n ≅ rationalHomology (TopCat.of X) n :=
  smallSingularSubcomplexHomologyIso (T:=TopCat.of X) C.sets C.open_sets C.cover n

def classifyingHomology (C : A.OpenCover κ) (n : ℕ) : rationalHomology (TopCat.of X) n →ₗ[ℚ]
    ((additiveBarSimplicialSet RealCircle).chainComplex rationalCoefficient).homology n :=
  ((homologyFunctor _ (ComplexShape.down ℕ) n).mapIso
    (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).symm).hom.hom.comp
      ((homologyMap (freeSimplicialComplexMap C.classifying) n).hom.comp (C.homologyIso n).inv.hom)

def firstChern (C : A.OpenCover κ) : rationalCohomology (TopCat.of X) 2 := (C.classifyingHomology 2).dualMap firstChernSimplicialClass

def commonRefinement (C : A.OpenCover κ) (D : A.OpenCover κ') : A.OpenCover (κ×κ') where
  sets p := C.sets p.1∩D.sets p.2
  open_sets p := (C.open_sets p.1).inter (D.open_sets p.2)
  cover x hx := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (C.cover hx)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (D.cover hx)
    exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  chart := C.chart
  chart_mem p x hx := fun z hz => C.chart_mem p.1 x hx.1 hz.1

theorem commonRefinement_small_left (C : A.OpenCover κ) (D : A.OpenCover κ') : (C.commonRefinement D).small≤C.small := by
  intro n s hs
  obtain ⟨p,hp⟩ := hs
  exact ⟨p.1,fun x hx => (hp hx).1⟩

theorem commonRefinement_small_right (C : A.OpenCover κ) (D : A.OpenCover κ') : (C.commonRefinement D).small≤D.small := by
  intro n s hs
  obtain ⟨p,hp⟩ := hs
  exact ⟨p.2,fun x hx => (hp hx).2⟩

theorem homologyIso_refine (C : A.OpenCover κ) (D : A.OpenCover κ') (h : C.small≤D.small) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap (SSet.Subcomplex.homOfLE h)) n≫(D.homologyIso n).hom=(C.homologyIso n).hom :=
  smallSingularSubcomplexHomologyIso_natural _ _ _ _ _ _ h n

theorem classifyingHomology_independent (C : A.OpenCover κ) (D : A.OpenCover κ') (n : ℕ) : C.classifyingHomology n=D.classifyingHomology n := by
  let R := C.commonRefinement D
  let iC := SSet.Subcomplex.homOfLE (C.commonRefinement_small_left D)
  let iD := SSet.Subcomplex.homOfLE (C.commonRefinement_small_right D)
  have hc : (R.homologyIso n).hom=homologyMap (freeSimplicialComplexMap iC) n≫(C.homologyIso n).hom :=
    (R.homologyIso_refine C (C.commonRefinement_small_left D) n).symm
  have hd : (R.homologyIso n).hom=homologyMap (freeSimplicialComplexMap iD) n≫(D.homologyIso n).hom :=
    (R.homologyIso_refine D (C.commonRefinement_small_right D) n).symm
  have hC' : (R.homologyIso n).hom≫(C.homologyIso n).inv=homologyMap (freeSimplicialComplexMap iC) n := by
    rw [hc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hD' : (R.homologyIso n).hom≫(D.homologyIso n).inv=homologyMap (freeSimplicialComplexMap iD) n := by
    rw [hd,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hf : (iC≫C.chartSection)≫A.chartNerve_forget=(iD≫D.chartSection)≫A.chartNerve_forget := by
    rw [Category.assoc,Category.assoc,C.chartSection_forget,D.chartSection_forget]
    rfl
  have hh := freeSimplicialHomologyMap_homotopy (A.chartNerve_homotopy (iC≫C.chartSection) (iD≫D.chartSection) hf) n
  suffices he : ModuleCat.ofHom (C.classifyingHomology n)=ModuleCat.ofHom (D.classifyingHomology n) from congrArg ModuleCat.Hom.hom he
  apply (cancel_epi (R.homologyIso n).hom).mp
  change (R.homologyIso n).hom≫(C.homologyIso n).inv≫homologyMap (freeSimplicialComplexMap C.classifying) n≫
    homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n=
    (R.homologyIso n).hom≫(D.homologyIso n).inv≫homologyMap (freeSimplicialComplexMap D.classifying) n≫
      homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n
  simp only [reassoc_of% hC',reassoc_of% hD']
  simp only [←Category.assoc]
  rw [←homologyMap_comp (freeSimplicialComplexMap iC) (freeSimplicialComplexMap C.classifying),
    ←homologyMap_comp (freeSimplicialComplexMap iD) (freeSimplicialComplexMap D.classifying),
    ←freeSimplicialComplexMap_comp_exact,←freeSimplicialComplexMap_comp_exact]
  have hmap {μ : Type} (C' : A.OpenCover μ) (i : (R.small : SSet.{0})⟶C'.small) :
      homologyMap (freeSimplicialComplexMap (i≫C'.classifying)) n =
        homologyMap (freeSimplicialComplexMap (i≫C'.chartSection)) n≫homologyMap (freeSimplicialComplexMap A.chartNerve_classify) n := by
    unfold classifying
    rw [←Category.assoc,freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  rw [hmap,hmap,hh]

theorem firstChern_independent (C : A.OpenCover κ) (D : A.OpenCover κ') : C.firstChern=D.firstChern := by
  unfold firstChern
  rw [C.classifyingHomology_independent D 2]

end OpenCover

end OpenCover

section Metric

variable {X ι : Type} [MetricSpace X] (A : CircleAtlas X ι)

structure MetricCover where
  radius : ℝ
  radius_pos : 0<radius
  chart : X→ι
  ball_mem : ∀ x, Metric.ball x (3*radius)⊆A.base (chart x)

def metricCover [CompactSpace X] : A.MetricCover := by
  let h := lebesgue_number_lemma_of_metric isCompact_univ A.open_base A.cover
  let δ := h.choose
  have hd : 0<δ := h.choose_spec.1
  let t (x : X) := (h.choose_spec.2 x (Set.mem_univ x)).choose
  refine ⟨δ/3,by positivity,t,?_⟩
  intro x
  rw [show 3*(δ/3)=δ by ring]
  exact (h.choose_spec.2 x (Set.mem_univ x)).choose_spec

namespace MetricCover

variable {A}

def small (C : A.MetricCover) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  smallSingularSubcomplex (TopCat.of X) (fun x => Metric.ball x C.radius)

def chartSimplex (C : A.MetricCover) {n : SimplexCategoryᵒᵖ} (s : C.small |>.obj n) : A.ChartSimplex n.unop where
  baseMap := (TopCat.of X).toSSetObjEquiv n s.val
  charts i := C.chart ((TopCat.of X).toSSetObjEquiv n s.val (StdSimplex.single i))
  image_mem i z := by
    obtain ⟨x,hx⟩ := s.property
    have h₁ := hx (Set.mem_range_self (f:=(TopCat.of X).toSSetObjEquiv n s.val) z)
    have h₂ := hx (Set.mem_range_self (f:=(TopCat.of X).toSSetObjEquiv n s.val) (StdSimplex.single i))
    apply C.ball_mem _
    rw [Metric.mem_ball] at h₁ h₂ ⊢
    have ht := dist_triangle ((TopCat.of X).toSSetObjEquiv n s.val z) x
      ((TopCat.of X).toSSetObjEquiv n s.val (StdSimplex.single i))
    rw [dist_comm x] at ht
    linarith [C.radius_pos]

def chartSection (C : A.MetricCover) : (C.small : SSet.{0}) ⟶ A.chartNerve where
  app _ := TypeCat.ofHom C.chartSimplex
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply ChartSimplex.extensionality
    · apply ContinuousMap.ext
      intro z
      exact TopCat.toSSetObjEquiv_naturality_apply f.unop s.val z
    · funext i
      change C.chart ((TopCat.of X).toSSetObjEquiv m ((TopCat.toSSet.obj (TopCat.of X)).map f s.val)
        (StdSimplex.single i))=C.chart ((TopCat.of X).toSSetObjEquiv n s.val (StdSimplex.single (f.unop i)))
      apply congrArg C.chart
      exact (TopCat.toSSetObjEquiv_naturality_apply f.unop s.val (StdSimplex.single i)).trans
        (congrArg ((TopCat.of X).toSSetObjEquiv n s.val) (StdSimplex.map_single i f.unop))

theorem chartSection_forget (C : A.MetricCover) : C.chartSection≫A.chartNerve_forget=C.small.ι := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact (TopCat.toSSetObjEquiv (TopCat.of X) n).symm_apply_apply s.val

def classifying (C : A.MetricCover) : (C.small : SSet.{0}) ⟶ additiveBarSimplicialSet RealCircle :=
  C.chartSection ≫ A.chartNerve_classify

def homologyIso (C : A.MetricCover) (n : ℕ) : (freeSimplicialComplex C.small).homology n ≅ rationalHomology (TopCat.of X) n :=
  smallSingularSubcomplexHomologyIso (fun x => Metric.ball x C.radius) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩) n

def classifyingHomology (C : A.MetricCover) (n : ℕ) : rationalHomology (TopCat.of X) n →ₗ[ℚ]
    ((additiveBarSimplicialSet RealCircle).chainComplex rationalCoefficient).homology n :=
  ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).mapIso
    (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).symm).hom.hom.comp
      ((HomologicalComplex.homologyMap (freeSimplicialComplexMap C.classifying) n).hom.comp (C.homologyIso n).inv.hom)

def firstChern (C : A.MetricCover) : rationalCohomology (TopCat.of X) 2 :=
  (C.classifyingHomology 2).dualMap firstChernSimplicialClass

def commonRefinement (C D : A.MetricCover) : A.MetricCover where
  radius := min C.radius D.radius
  radius_pos := lt_min C.radius_pos D.radius_pos
  chart := C.chart
  ball_mem x := (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))).trans (C.ball_mem x)

theorem small_mono (C D : A.MetricCover) (h : C.radius≤D.radius) : C.small≤D.small := by
  intro n s hs
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,hx.trans (Metric.ball_subset_ball h)⟩

theorem homologyIso_refine (C D : A.MetricCover) (h : C.radius≤D.radius) (n : ℕ) :
    HomologicalComplex.homologyMap (freeSimplicialComplexMap (SSet.Subcomplex.homOfLE (C.small_mono D h))) n ≫
      (D.homologyIso n).hom=(C.homologyIso n).hom :=
  smallSingularSubcomplexHomologyIso_natural _ _ _ _ _ _ (C.small_mono D h) n

theorem classifyingHomology_independent (C D : A.MetricCover) (n : ℕ) : C.classifyingHomology n=D.classifyingHomology n := by
  let R := C.commonRefinement D
  let iC := SSet.Subcomplex.homOfLE (R.small_mono C (min_le_left _ _))
  let iD := SSet.Subcomplex.homOfLE (R.small_mono D (min_le_right _ _))
  have hc : (R.homologyIso n).hom=homologyMap (freeSimplicialComplexMap iC) n ≫ (C.homologyIso n).hom :=
    (R.homologyIso_refine C (min_le_left _ _) n).symm
  have hd : (R.homologyIso n).hom=homologyMap (freeSimplicialComplexMap iD) n ≫ (D.homologyIso n).hom :=
    (R.homologyIso_refine D (min_le_right _ _) n).symm
  have hC' : (R.homologyIso n).hom ≫ (C.homologyIso n).inv=homologyMap (freeSimplicialComplexMap iC) n := by
    rw [hc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hD' : (R.homologyIso n).hom ≫ (D.homologyIso n).inv=homologyMap (freeSimplicialComplexMap iD) n := by
    rw [hd,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hf : (iC≫C.chartSection)≫A.chartNerve_forget=(iD≫D.chartSection)≫A.chartNerve_forget := by
    rw [Category.assoc,Category.assoc,C.chartSection_forget,D.chartSection_forget]
    rfl
  have hh := freeSimplicialHomologyMap_homotopy (A.chartNerve_homotopy (iC≫C.chartSection) (iD≫D.chartSection) hf) n
  suffices he : ModuleCat.ofHom (C.classifyingHomology n)=ModuleCat.ofHom (D.classifyingHomology n) from congrArg ModuleCat.Hom.hom he
  apply (cancel_epi (R.homologyIso n).hom).mp
  change (R.homologyIso n).hom≫(C.homologyIso n).inv≫homologyMap (freeSimplicialComplexMap C.classifying) n≫
    homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n=
    (R.homologyIso n).hom≫(D.homologyIso n).inv≫homologyMap (freeSimplicialComplexMap D.classifying) n≫
      homologyMap (simpChainFreeComplexIso (additiveBarSimplicialSet RealCircle)).inv n
  simp only [reassoc_of% hC',reassoc_of% hD']
  simp only [←Category.assoc]
  rw [←homologyMap_comp (freeSimplicialComplexMap iC) (freeSimplicialComplexMap C.classifying),
    ←homologyMap_comp (freeSimplicialComplexMap iD) (freeSimplicialComplexMap D.classifying),
    ←freeSimplicialComplexMap_comp_exact,←freeSimplicialComplexMap_comp_exact]
  have hmap (C' : A.MetricCover) (i : (R.small : SSet.{0})⟶C'.small) :
      homologyMap (freeSimplicialComplexMap (i≫C'.classifying)) n =
        homologyMap (freeSimplicialComplexMap (i≫C'.chartSection)) n≫homologyMap (freeSimplicialComplexMap A.chartNerve_classify) n := by
    unfold classifying
    rw [←Category.assoc,freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  rw [hmap,hmap,hh]

theorem firstChern_independent (C D : A.MetricCover) : C.firstChern=D.firstChern := by
  unfold firstChern
  rw [C.classifyingHomology_independent D 2]

def toOpenCover (C : A.MetricCover) : A.OpenCover X where
  sets x := Metric.ball x C.radius
  open_sets _ := Metric.isOpen_ball
  cover x _ := Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩
  chart := C.chart
  chart_mem y x hx z hz := by
    apply C.ball_mem x
    rw [Metric.mem_ball] at hx hz ⊢
    have ht := dist_triangle z y x
    rw [dist_comm y] at ht
    linarith [C.radius_pos]

theorem firstChern_toOpenCover (C : A.MetricCover) : C.firstChern=C.toOpenCover.firstChern := rfl

end MetricCover

end Metric

end CircleAtlas

end Novikov
