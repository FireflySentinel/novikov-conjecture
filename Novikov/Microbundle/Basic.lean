module

public import Novikov.TopologicalPontryagin
public import Novikov.SmoothStructure.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Novikov

universe u v w

namespace TopologicalMicrobundle

variable {X : Type u} {E : Type v} {H : Type w}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace H] [Zero H]

def congr {X' E' H' : Type*} [TopologicalSpace X'] [TopologicalSpace E'] [TopologicalSpace H']
    [Zero H'] (b : TopologicalMicrobundle X E H) (eX : X ≃ₜ X') (eE : E ≃ₜ E') (eH : H ≃ₜ H')
    (h0 : eH 0 = 0) : TopologicalMicrobundle X' E' H' where
  sectionMap := ⟨fun x => eE (b.sectionMap (eX.symm x)),
    eE.continuous.comp (b.sectionMap.continuous.comp eX.symm.continuous)⟩
  projection := ⟨fun z => eX (b.projection (eE.symm z)),
    eX.continuous.comp (b.projection.continuous.comp eE.symm.continuous)⟩
  projection_section x := by simp [b.projection_section]
  localCoordinates x := by
    obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates (eX.symm x)
    refine ⟨eE.symm.transOpenPartialHomeomorph (e.transHomeomorph (eX.prodCongr eH)), ?_, ?_, ?_⟩
    · change eE.symm (eE (b.sectionMap (eX.symm x))) ∈ e.source
      simpa using hx
    · intro z hz
      exact congrArg eX (hp _ hz)
    · intro y hy
      change eE.symm (eE (b.sectionMap (eX.symm y))) ∈ e.source at hy
      rw [eE.symm_apply_apply] at hy
      change (eX.prodCongr eH) (e (eE.symm (eE (b.sectionMap (eX.symm y))))) = (y, 0)
      rw [eE.symm_apply_apply, hs _ hy]
      exact Prod.ext (eX.apply_symm_apply y) h0

def restrict (b : TopologicalMicrobundle X E H) (A : Set X) :
    TopologicalMicrobundle A (b.projection ⁻¹' A) H where
  sectionMap := ⟨fun x : A => (⟨b.sectionMap x.1,
      show b.projection (b.sectionMap x.1) ∈ A from (b.projection_section x.1).symm ▸ x.2⟩ :
        b.projection ⁻¹' A),
    (b.sectionMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
  projection := ⟨fun z : b.projection ⁻¹' A => (⟨b.projection z.1, z.2⟩ : A),
    (b.projection.continuous.comp continuous_subtype_val).subtype_mk _⟩
  projection_section x := Subtype.ext (b.projection_section x.1)
  localCoordinates x := by
    classical
    obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates x.1
    have hback : ∀ y : A × H, (y.1.1, y.2) ∈ e.target →
        b.projection (e.symm (y.1.1, y.2)) = y.1.1 := fun y hy => by
      rw [← hp _ (e.map_target hy), e.right_inv hy]
    have hforth : ∀ z ∈ e.source, (b.projection z, (e z).2) = e z := fun z hz =>
      Prod.ext (hp z hz).symm rfl
    let f : OpenPartialHomeomorph (b.projection ⁻¹' A) (A × H) :=
      { toFun := fun z => (⟨b.projection z, z.2⟩, (e z).2)
        invFun := fun y => if h : b.projection (e.symm (y.1.1, y.2)) ∈ A then
          ⟨e.symm (y.1.1, y.2), h⟩ else ⟨b.sectionMap y.1.1,
            show b.projection (b.sectionMap y.1.1) ∈ A from
              (b.projection_section y.1.1).symm ▸ y.1.2⟩
        source := Subtype.val ⁻¹' e.source
        target := (fun y : A × H => (y.1.1, y.2)) ⁻¹' e.target
        map_source' := fun z hz => by
          change (b.projection z, (e z).2) ∈ e.target
          rw [hforth z hz]
          exact e.map_source hz
        map_target' := fun y hy => by
          have h : b.projection (e.symm (y.1.1, y.2)) ∈ A := (hback y hy).symm ▸ y.1.2
          simp only [dite_eq_left h]
          exact e.map_target hy
        left_inv' := fun z hz => by
          have h : e.symm (b.projection z, (e z).2) = z := by rw [hforth z hz, e.left_inv hz]
          have h' : b.projection (e.symm (b.projection z, (e z).2)) ∈ A := h.symm ▸ z.2
          simp only [dite_eq_left h']
          exact Subtype.ext h
        right_inv' := fun y hy => by
          have h : b.projection (e.symm (y.1.1, y.2)) ∈ A := (hback y hy).symm ▸ y.1.2
          simp only [dite_eq_left h]
          refine Prod.ext (Subtype.ext (hback y hy)) ?_
          change (e (e.symm (y.1.1, y.2))).2 = y.2
          rw [e.right_inv hy]
        open_source := e.open_source.preimage continuous_subtype_val
        open_target := e.open_target.preimage
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        continuousOn_toFun := by
          refine ContinuousOn.prodMk ?_ ?_
          · exact ((b.projection.continuous.comp continuous_subtype_val).subtype_mk _).continuousOn
          · exact continuous_snd.comp_continuousOn
              (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
        continuousOn_invFun := by
          rw [IsInducing.subtypeVal.continuousOn_iff]
          refine (e.continuousOn_symm.comp (g := e.symm)
            (f := fun y : A × H => (y.1.1, y.2))
            (((continuous_subtype_val.comp continuous_fst).prodMk
              continuous_snd).continuousOn) fun _ h => h).congr fun y hy => ?_
          have h : b.projection (e.symm (y.1.1, y.2)) ∈ A := (hback y hy).symm ▸ y.1.2
          simp only [Function.comp_apply, dite_eq_left h] }
    refine ⟨f, hx, fun z _ => rfl, fun y hy =>
      Prod.ext (Subtype.ext (b.projection_section y.1)) ?_⟩
    change (e (b.sectionMap y.1)).2 = 0
    rw [hs _ hy]

def comap {Y : Type*} [TopologicalSpace Y] (b : TopologicalMicrobundle X E H) (g : C(Y, X)) :
    TopologicalMicrobundle Y {z : Y × E // g z.1 = b.projection z.2} H where
  sectionMap := ⟨fun y => ⟨(y, b.sectionMap (g y)), (b.projection_section _).symm⟩,
    (continuous_id.prodMk (b.sectionMap.continuous.comp g.continuous)).subtype_mk _⟩
  projection := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  projection_section _ := rfl
  localCoordinates y₀ := by
    classical
    obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates (g y₀)
    have hback : ∀ y : Y × H, (g y.1, y.2) ∈ e.target →
        g y.1 = b.projection (e.symm (g y.1, y.2)) := fun y hy => by
      rw [← hp _ (e.map_target hy), e.right_inv hy]
    have hforth : ∀ z : {z : Y × E // g z.1 = b.projection z.2}, z.1.2 ∈ e.source →
        (g z.1.1, (e z.1.2).2) = e z.1.2 := fun z hz =>
      Prod.ext (z.2.trans (hp _ hz).symm) rfl
    let f : OpenPartialHomeomorph {z : Y × E // g z.1 = b.projection z.2} (Y × H) :=
      { toFun := fun z => (z.1.1, (e z.1.2).2)
        invFun := fun y => if h : g y.1 = b.projection (e.symm (g y.1, y.2)) then
          ⟨(y.1, e.symm (g y.1, y.2)), h⟩ else
          ⟨(y.1, b.sectionMap (g y.1)), (b.projection_section _).symm⟩
        source := (fun z => z.1.2) ⁻¹' e.source
        target := (fun y : Y × H => (g y.1, y.2)) ⁻¹' e.target
        map_source' := fun z hz => by
          change (g z.1.1, (e z.1.2).2) ∈ e.target
          rw [hforth z hz]
          exact e.map_source hz
        map_target' := fun y hy => by
          simp only [dite_eq_left (hback y hy)]
          exact e.map_target hy
        left_inv' := fun z hz => by
          have h : e.symm (g z.1.1, (e z.1.2).2) = z.1.2 := by rw [hforth z hz, e.left_inv hz]
          have h' : g z.1.1 = b.projection (e.symm (g z.1.1, (e z.1.2).2)) := h.symm ▸ z.2
          simp only [dite_eq_left h']
          exact Subtype.ext (Prod.ext rfl h)
        right_inv' := fun y hy => by
          simp only [dite_eq_left (hback y hy)]
          refine Prod.ext rfl ?_
          change (e (e.symm (g y.1, y.2))).2 = y.2
          rw [e.right_inv hy]
        open_source := e.open_source.preimage (continuous_snd.comp continuous_subtype_val)
        open_target := e.open_target.preimage
          ((g.continuous.comp continuous_fst).prodMk continuous_snd)
        continuousOn_toFun := by
          refine ContinuousOn.prodMk ?_ ?_
          · exact (continuous_fst.comp continuous_subtype_val).continuousOn
          · exact continuous_snd.comp_continuousOn (e.continuousOn.comp
              (continuous_snd.comp continuous_subtype_val).continuousOn fun _ h => h)
        continuousOn_invFun := by
          apply IsInducing.subtypeVal.continuousOn_iff.mpr
          refine (continuous_fst.continuousOn.prodMk (e.continuousOn_symm.comp (g := e.symm)
            (f := fun y : Y × H => (g y.1, y.2))
            (((g.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn)
            fun _ h => h)).congr fun y hy => ?_
          simp only [Function.comp_apply, dite_eq_left (hback y hy)] }
    refine ⟨f, hx, fun z _ => rfl, fun y hy => Prod.ext rfl ?_⟩
    change (e (b.sectionMap (g y))).2 = 0
    rw [hs _ hy]

def zeroSlice (X : Type u) [TopologicalSpace X] : C(X, unitInterval × X) :=
  ⟨fun x => (0, x), continuous_const.prodMk continuous_id⟩

def cylinder (b : TopologicalMicrobundle X E H) :
    TopologicalMicrobundle (unitInterval × X) (unitInterval × E) H where
  sectionMap := ⟨fun z => (z.1, b.sectionMap z.2),
    continuous_fst.prodMk (b.sectionMap.continuous.comp continuous_snd)⟩
  projection := ⟨fun z => (z.1, b.projection z.2),
    continuous_fst.prodMk (b.projection.continuous.comp continuous_snd)⟩
  projection_section z := Prod.ext rfl (b.projection_section z.2)
  localCoordinates x := by
    obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates x.2
    let f := ((OpenPartialHomeomorph.refl unitInterval).prod e).transHomeomorph
      (Homeomorph.prodAssoc unitInterval X H).symm
    refine ⟨f, ⟨mem_univ _, hx⟩, fun z hz => Prod.ext rfl (hp _ hz.2), fun y hy => ?_⟩
    change ((y.1, (e (b.sectionMap y.2)).1), (e (b.sectionMap y.2)).2) = (y, 0)
    rw [hs _ hy.2]

structure MicroIsomorphism {E' : Type*} [TopologicalSpace E']
    (b : TopologicalMicrobundle X E H) (b' : TopologicalMicrobundle X E' H) where
  map : OpenPartialHomeomorph E E'
  section_mem : ∀ x, b.sectionMap x ∈ map.source
  section_eq : ∀ x, map (b.sectionMap x) = b'.sectionMap x
  projection_eq : ∀ z ∈ map.source, b'.projection (map z) = b.projection z

structure MicrobundleMap {Y E' : Type*} [TopologicalSpace Y] [TopologicalSpace E']
    (b : TopologicalMicrobundle X E H) (b' : TopologicalMicrobundle Y E' H) (f : C(X, Y)) where
  domain : Set E
  isOpen_domain : IsOpen domain
  section_mem : ∀ x, b.sectionMap x ∈ domain
  toFun : E → E'
  continuousOn : ContinuousOn toFun domain
  section_eq : ∀ x, toFun (b.sectionMap x) = b'.sectionMap (f x)
  projection_eq : ∀ z ∈ domain, b'.projection (toFun z) = f (b.projection z)
  isOpenEmbedding_fiber : ∀ x : X, IsOpenEmbedding
    (fun z : {z : domain // b.projection z = x} =>
      (⟨toFun z.1, (projection_eq _ z.1.2).trans (congrArg f z.2)⟩ :
        {w : E' // b'.projection w = f x}))

structure EuclideanBundleNeighborhood (b : TopologicalMicrobundle X E H) where
  total : Set E
  isOpen_total : IsOpen total
  section_mem : ∀ x, b.sectionMap x ∈ total
  locallyTrivial : ∀ x : X, ∃ (V : Set X) (φ : OpenPartialHomeomorph (X × H) E),
    x ∈ V ∧ IsOpen V ∧ φ.source = V ×ˢ univ ∧ φ.target = total ∩ b.projection ⁻¹' V ∧
    (∀ z ∈ φ.source, b.projection (φ z) = z.1) ∧ ∀ y ∈ V, φ (y, 0) = b.sectionMap y

end TopologicalMicrobundle

def IsEuclideanNeighborhoodRetract (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (N : ℕ) (V : Set (Fin N → ℝ)), IsOpen V ∧
    ∃ (i : C(X, V)) (r : C(V, X)), ∀ x, r (i x) = x

structure NormalMicrobundle {Y : Type u} [TopologicalSpace Y] (X : Set Y) (n : ℕ) where
  total : Set Y
  isOpen_total : IsOpen total
  bundle : TopologicalMicrobundle X total (Fin n → ℝ)
  section_eq : ∀ x : X, (bundle.sectionMap x : Y) = x

namespace NormalMicrobundle

theorem subset_total {Y : Type u} [TopologicalSpace Y] {X : Set Y} {k : ℕ}
    (ν : NormalMicrobundle X k) : X ⊆ ν.total := fun x hx => by
  have h := (ν.bundle.sectionMap ⟨x, hx⟩).2
  rwa [ν.section_eq] at h

def AgreeNear {M : Type u} [TopologicalSpace M] {n : ℕ} {L L' : Set M}
    (ν : NormalMicrobundle L n) (ν' : NormalMicrobundle L' n) (A : Set M) : Prop :=
  ∃ G : Set M, IsOpen G ∧ A ⊆ G ∧ ∃ h : G ⊆ ν.total, ∃ h' : G ⊆ ν'.total,
    ∀ z : G, (ν.bundle.projection ⟨z.val, h z.property⟩).val =
      (ν'.bundle.projection ⟨z.val, h' z.property⟩).val

def appendHomeomorph (k s : ℕ) : ((Fin k → ℝ) × (Fin s → ℝ)) ≃ₜ (Fin (k + s) → ℝ) :=
  (Homeomorph.sumArrowHomeomorphProdArrow (X := ℝ) (ι := Fin k) (ι' := Fin s)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)

theorem appendHomeomorph_zero (k s : ℕ) : appendHomeomorph k s 0 = 0 := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  refine (Equiv.piCongrLeft_apply_apply (fun _ => ℝ) finSumFinEquiv
    (Sum.elim (0 : Fin k → ℝ) (0 : Fin s → ℝ)) j).trans ?_
  cases j <;> rfl

def zeroSliceHomeomorph {Y : Type u} [TopologicalSpace Y] (X : Set Y) (s : ℕ) :
    X ≃ₜ (X ×ˢ ({0} : Set (Fin s → ℝ)) : Set (Y × (Fin s → ℝ))) where
  toFun x := ⟨(x.1, 0), x.2, rfl⟩
  invFun y := ⟨y.1.1, y.2.1⟩
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext rfl (Set.mem_singleton_iff.mp y.2.2).symm)
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

def stabilize {Y : Type u} [TopologicalSpace Y] {X : Set Y} {k : ℕ} (ν : NormalMicrobundle X k)
    (s : ℕ) : NormalMicrobundle (X ×ˢ ({0} : Set (Fin s → ℝ))) (k + s) where
  total := ν.total ×ˢ univ
  isOpen_total := ν.isOpen_total.prod isOpen_univ
  bundle := (ν.bundle.stabilize (Fin s → ℝ)).congr (zeroSliceHomeomorph X s)
    ((Homeomorph.Set.prod ν.total (univ : Set (Fin s → ℝ))).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))).symm
    (appendHomeomorph k s) (appendHomeomorph_zero k s)
  section_eq x :=
    Prod.ext (ν.section_eq ⟨x.1.1, x.2.1⟩) (Set.mem_singleton_iff.mp x.2.2).symm

end NormalMicrobundle

def IsIsotopyOfOpenEmbeddings {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    (f : unitInterval × A → Y) : Prop :=
  IsOpenEmbedding fun z => (z.1, f z)

structure IsDiffMicrobundle {n : ℕ} {F H M E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace E] [ChartedSpace (ModelProd H (Fin n → ℝ)) E]
    (b : TopologicalMicrobundle M E (Fin n → ℝ)) : Prop where
  contMDiff_section : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ b.sectionMap
  contMDiff_projection : ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) I ∞ b.projection
  localCoordinates : ∀ x : M, ∃ e : OpenPartialHomeomorph E (M × (Fin n → ℝ)),
    b.sectionMap x ∈ e.source ∧
    (∀ z ∈ e.source, (e z).1 = b.projection z) ∧
    (∀ y, b.sectionMap y ∈ e.source → e (b.sectionMap y) = (y, 0)) ∧
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ e e.source ∧
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ e.symm e.target

structure VectorBundleNeighborhood {n : ℕ} {F H M E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace E] [ChartedSpace (ModelProd H (Fin n → ℝ)) E]
    (b : TopologicalMicrobundle M E (Fin n → ℝ)) (B : Set M) where
  total : Set E
  isOpen_total : IsOpen total
  total_subset : total ⊆ b.projection ⁻¹' B
  section_mem : ∀ x ∈ B, b.sectionMap x ∈ total
  atlas : Set (OpenPartialHomeomorph (M × (Fin n → ℝ)) E)
  cover : ∀ x ∈ B, ∃ φ ∈ atlas, (x, 0) ∈ φ.source
  trivialization : ∀ φ ∈ atlas, ∃ V : Set M, IsOpen V ∧ V ⊆ B ∧ φ.source = V ×ˢ univ ∧
    φ.target = total ∩ b.projection ⁻¹' V ∧
    (∀ z ∈ φ.source, b.projection (φ z) = z.1) ∧ (∀ y ∈ V, φ (y, 0) = b.sectionMap y) ∧
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ φ φ.source ∧
    ContMDiffOn (I.prod 𝓘(ℝ, Fin n → ℝ)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ φ.symm φ.target
  linear : ∀ φ ∈ atlas, ∀ ψ ∈ atlas, ∀ x : M, (x, 0) ∈ φ.source → (x, 0) ∈ ψ.source →
    ∃ L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ v, ψ.symm (φ (x, v)) = (x, L v)

end Novikov
