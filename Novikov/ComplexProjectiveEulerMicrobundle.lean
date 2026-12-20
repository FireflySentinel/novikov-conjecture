module

public import Novikov.ComplexProjectiveTangentGraph
public import Novikov.TopologicalPontryagin

@[expose] public section

noncomputable section

open Set TopologicalSpace Topology CategoryTheory Filter
open scoped Classical Matrix

namespace Novikov

def projectiveEulerZero {n : ℕ} (p : ComplexProjectiveSpace n) : projectiveEulerBundle n :=
  ⟨(p,0),zero_mul _⟩

lemma projectiveEulerZero_continuous (n : ℕ) : Continuous (projectiveEulerZero (n:=n)) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

def projectiveEulerChartCoordinates {n : ℕ} (i : Fin n)
    (p : complexProjectiveChartDomain n i) :
    OpenPartialHomeomorph (projectiveEulerBundle n) (ComplexProjectiveSpace n × (Fin n → ℂ)) := by
  let U : Opens (projectiveEulerBundle n) := ⟨projectiveEulerChartSet i, projectiveEulerChartSet_isOpen i⟩
  let V : Opens (ComplexProjectiveSpace n) := ⟨complexProjectiveChartDomain n i,complexProjectiveChartDomain_open n i⟩
  let a := U.openPartialHomeomorphSubtypeCoe ⟨⟨projectiveEulerZero p.val,p.property⟩⟩
  let b := (V.openPartialHomeomorphSubtypeCoe ⟨p⟩).prod
    (OpenPartialHomeomorph.refl (Fin n → ℂ))
  exact (a.symm.transHomeomorph (projectiveEulerChartHomeomorph i)).trans b

lemma projectiveEulerChartCoordinates_source {n : ℕ} (i : Fin n)
    (p : complexProjectiveChartDomain n i) :
    (projectiveEulerChartCoordinates i p).source = projectiveEulerChartSet i := by
  rw [projectiveEulerChartCoordinates, OpenPartialHomeomorph.trans_source]
  change _ ∩ _ ⁻¹' (univ ×ˢ univ) = _
  rw [univ_prod_univ, preimage_univ, inter_univ]
  let U : Opens (projectiveEulerBundle n) := ⟨projectiveEulerChartSet i, projectiveEulerChartSet_isOpen i⟩
  exact Opens.openPartialHomeomorphSubtypeCoe_target U ⟨⟨projectiveEulerZero p.val,p.property⟩⟩

lemma projectiveEulerChartCoordinates_target {n : ℕ} (i : Fin n)
    (p : complexProjectiveChartDomain n i) :
    (projectiveEulerChartCoordinates i p).target = complexProjectiveChartDomain n i ×ˢ univ := by
  rw [projectiveEulerChartCoordinates, OpenPartialHomeomorph.trans_target]
  change _ ∩ _ ⁻¹' (_ ⁻¹' univ) = _
  rw [preimage_univ, preimage_univ, inter_univ]
  change _ ×ˢ univ = _
  rw [Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

lemma projectiveEulerChartCoordinates_apply {n : ℕ} (i : Fin n)
    (p : complexProjectiveChartDomain n i) (x : projectiveEulerBundle n)
    (h : x ∈ projectiveEulerChartSet i) :
    projectiveEulerChartCoordinates i p x =
      (x.val.1,
        projectiveEulerFiberCoordinates x.val.1 (complexProjectiveChartLift i ⟨x.val.1,h⟩)
          (complexProjectiveChartLift_section i _) ⟨x.val.2,x.property⟩) := by
  let U : Opens (projectiveEulerBundle n) := ⟨projectiveEulerChartSet i, projectiveEulerChartSet_isOpen i⟩
  let a := U.openPartialHomeomorphSubtypeCoe ⟨⟨projectiveEulerZero p.val,p.property⟩⟩
  have he : a.symm x = (⟨x,h⟩ : U) := a.left_inv (Set.mem_univ _ : (⟨x,h⟩ : U) ∈ a.source)
  change (((projectiveEulerChartHomeomorph i) (a.symm x)).1.val,
    ((projectiveEulerChartHomeomorph i) (a.symm x)).2) = _
  rw [he]
  rfl

def projectiveEulerMicrobundle (n : ℕ) :
    TopologicalMicrobundle (ComplexProjectiveSpace n) (projectiveEulerBundle n) (Fin n → ℂ) where
  sectionMap := ⟨projectiveEulerZero,projectiveEulerZero_continuous n⟩
  projection := ⟨fun x => x.val.1,continuous_fst.comp continuous_subtype_val⟩
  projection_section _ := rfl
  localCoordinates p := by
    obtain ⟨i,h⟩ := complexProjectiveChartDomain_cover n p
    let e := projectiveEulerChartCoordinates i ⟨p,h⟩
    have he := projectiveEulerChartCoordinates_source i ⟨p,h⟩
    refine ⟨e,?_,?_,?_⟩
    · change projectiveEulerZero p ∈ e.source
      rw [he]
      exact h
    · intro x hx
      change x ∈ e.source at hx
      rw [he] at hx
      change (e x).1 = x.val.1
      rw [projectiveEulerChartCoordinates_apply _ _ _ hx]
    · intro p' hp'
      change projectiveEulerZero p' ∈ e.source at hp'
      rw [he] at hp'
      change e (projectiveEulerZero p') = (p',0)
      rw [projectiveEulerChartCoordinates_apply _ _ _ hp']
      change (p', (0 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _) = (p',0)
      rw [Matrix.zero_mulVec]

def projectiveGraphMicrobundle (n : ℕ) :
    TopologicalMicrobundle (ComplexProjectiveSpace n) (projectiveGraphDomain n) (Fin n → ℂ) where
  sectionMap := ⟨projectiveGraphDiagonal,
    ((continuous_id.prodMk continuous_id).prodMk continuous_const).subtype_mk _⟩
  projection := ⟨fun x => x.val.1.1,continuous_fst.comp (continuous_fst.comp continuous_subtype_val)⟩
  projection_section _ := rfl
  localCoordinates p := by
    let h := projectiveStableTangentHomeomorph n
    obtain ⟨e,he,hπ,hs⟩ := (projectiveEulerMicrobundle n).localCoordinates p
    have hh (x : ComplexProjectiveSpace n) : h (projectiveGraphDiagonal x) = projectiveEulerZero x := by
      apply Subtype.ext
      exact Prod.ext rfl (projectiveStableTangentHomeomorph_zero x)
    refine ⟨h.transOpenPartialHomeomorph e,?_,?_,?_⟩
    · change h (projectiveGraphDiagonal p) ∈ e.source
      rw [hh]
      exact he
    · intro z hz
      exact hπ (h z) hz
    · intro y hy
      change h (projectiveGraphDiagonal y) ∈ e.source at hy
      rw [hh] at hy
      change e (h (projectiveGraphDiagonal y)) = (y,0)
      rw [hh]
      exact hs y hy

def projectiveStableTangent_isomorphism (n : ℕ) :
    TopologicalMicrobundle.Isomorphism (projectiveGraphMicrobundle n) (projectiveEulerMicrobundle n) where
  base := Homeomorph.refl _
  total := projectiveStableTangentHomeomorph n
  section_eq p := Subtype.ext (Prod.ext rfl (projectiveStableTangentHomeomorph_zero p))
  projection_eq _ := rfl

section OpenTotal

variable {X E E' : Type} {H : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace E']
    [NormedAddCommGroup H] [Nonempty X]
    {b' : TopologicalMicrobundle X E' H} {b : TopologicalMicrobundle X E H}

def TopologicalMicrobundle.Trivialization.extendTotal (t : b'.Trivialization) {j : E' → E}
    (hj : IsOpenEmbedding j) (hσ : ∀ x, j (b'.sectionMap x) = b.sectionMap x)
    (hπ : ∀ z, b.projection (j z) = b'.projection z) : b.Trivialization := by
  let : Nonempty (X×H) := Nonempty.map (fun x : X => (x,0)) inferInstance
  refine ⟨t.base,t.open_base,t.coordinates.lift_openEmbedding hj,?_,?_,?_,?_⟩
  · exact t.target_eq
  · rintro z ⟨y,hy,rfl⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply, hπ]
    exact t.projection_eq y hy
  · intro x hx
    exact ⟨b'.sectionMap x,t.section_mem x hx,hσ x⟩
  · intro x hx
    rw [← hσ x, OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact t.section_eq x hx

theorem TopologicalMicrobundle.Trivialization.extendTotal_transitionGerm {Y : Type} [TopologicalSpace Y]
    (s t : b'.Trivialization) {j : E' → E} (hj : IsOpenEmbedding j)
    (hσ : ∀ x, j (b'.sectionMap x) = b.sectionMap x)
    (hπ : ∀ z, b.projection (j z) = b'.projection z)
    (f : C(Y,X)) (hf : ∀ y, f y ∈ s.base ∩ t.base) :
    (s.extendTotal hj hσ hπ).transitionGerm (t.extendTotal hj hσ hπ) f hf =
      s.transitionGerm t f hf := by
  apply (FiberGerm.mk_eq_iff _ _).mpr
  apply Eventually.of_forall
  intro z
  change (z.1,((s.coordinates.lift_openEmbedding hj).symm.trans
    (t.coordinates.lift_openEmbedding hj) (f z.1,z.2)).2) =
      (z.1,(s.coordinates.symm.trans t.coordinates (f z.1,z.2)).2)
  rw [OpenPartialHomeomorph.lift_openEmbedding_trans]

def microbundleChartNerve_extendTotal {j : E' → E} (hj : IsOpenEmbedding j)
    (hσ : ∀ x, j (b'.sectionMap x) = b.sectionMap x)
    (hπ : ∀ z, b.projection (j z) = b'.projection z) :
    microbundleChartNerve b' ⟶ microbundleChartNerve b where
  app _ := TypeCat.ofHom (fun p =>
    ⟨p.baseMap,fun i => (p.charts i).extendTotal hj hσ hπ,p.image_mem⟩)
  naturality _ _ _ := rfl

theorem microbundleChartNerve_extendTotal_forget {j : E' → E} (hj : IsOpenEmbedding j)
    (hσ : ∀ x, j (b'.sectionMap x) = b.sectionMap x)
    (hπ : ∀ z, b.projection (j z) = b'.projection z) :
    microbundleChartNerve_extendTotal hj hσ hπ ≫ microbundleChartNerve_forget b =
      microbundleChartNerve_forget b' := rfl

theorem microbundleChartNerve_extendTotal_classifying {j : E' → E} (hj : IsOpenEmbedding j)
    (hσ : ∀ x, j (b'.sectionMap x) = b.sectionMap x)
    (hπ : ∀ z, b.projection (j z) = b'.projection z) :
    microbundleChartNerve_extendTotal hj hσ hπ ≫ microbundleChartNerve_classifying b =
      microbundleChartNerve_classifying b' := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply ULift.ext
  let q : MicrobundleChartSimplex b n.unop := ⟨p.baseMap,fun i => (p.charts i).extendTotal hj hσ hπ,p.image_mem⟩
  change q.germArrows = p.germArrows
  refine ComposableArrows.ext (F:=q.germArrows) (G:=p.germArrows) (fun _ => rfl) ?_
  intro i hi
  change i < n.unop.len at hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  exact (p.charts ⟨i,by omega⟩).extendTotal_transitionGerm (p.charts ⟨i+1,by omega⟩)
    hj hσ hπ p.baseMap (fun z => ⟨p.image_mem _ z,p.image_mem _ z⟩)

end OpenTotal

def TopologicalMicrobundle.mapFiber {X E H H' : Type} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace H] [TopologicalSpace H'] [Zero H] [Zero H']
    (b : TopologicalMicrobundle X E H) (h : H ≃ₜ H') (hzero : h 0 = 0) :
    TopologicalMicrobundle X E H' where
  sectionMap := b.sectionMap
  projection := b.projection
  projection_section := b.projection_section
  localCoordinates x := by
    obtain ⟨e,he,hep,hes⟩ := b.localCoordinates x
    refine ⟨e.transHomeomorph ((Homeomorph.refl X).prodCongr h),he,hep,?_⟩
    intro y hy
    change ((e (b.sectionMap y)).1,h (e (b.sectionMap y)).2) = (y,0)
    rw [hes y hy,hzero]

end Novikov
