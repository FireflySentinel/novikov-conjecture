module

public import Novikov.HirzebruchClass
public import Novikov.SimplexSupport
public import Novikov.SmallChainComparison
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

noncomputable section

namespace Novikov

open Set

universe u v w

structure TopologicalMicrobundle (X : Type u) (E : Type v) (H : Type w)
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace H] [Zero H] where
  sectionMap : C(X,E)
  projection : C(E,X)
  projection_section : ∀ x, projection (sectionMap x)=x
  localCoordinates : ∀ x : X, ∃ e : OpenPartialHomeomorph E (X × H),
    sectionMap x∈e.source ∧
    (∀ z∈e.source, (e z).1=projection z) ∧
    ∀ y, sectionMap y∈e.source → e (sectionMap y)=(y,0)

namespace TopologicalMicrobundle

variable {X : Type u} {E : Type v} {H : Type w}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace H] [Zero H]

theorem sectionMap_isEmbedding (b : TopologicalMicrobundle X E H) :
    Topology.IsEmbedding b.sectionMap :=
  Function.LeftInverse.isEmbedding b.projection_section b.projection.continuous b.sectionMap.continuous

theorem localCoordinates_open_base (b : TopologicalMicrobundle X E H) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x∈U ∧ ∃ e : OpenPartialHomeomorph E (X × H),
      (∀ z∈e.source, (e z).1=b.projection z) ∧
      (∀ y∈U, b.sectionMap y∈e.source ∧ e (b.sectionMap y)=(y,0)) := by
  obtain ⟨e,hx,hp,hs⟩ := b.localCoordinates x
  refine ⟨b.sectionMap ⁻¹' e.source,e.open_source.preimage b.sectionMap.continuous,hx,e,hp,?_⟩
  exact fun y hy => ⟨hy,hs y hy⟩

def stabilize (b : TopologicalMicrobundle X E H) (V : Type*) [TopologicalSpace V] [Zero V] :
    TopologicalMicrobundle X (E × V) (H × V) where
  sectionMap := ⟨fun x => (b.sectionMap x,0),b.sectionMap.continuous.prodMk continuous_const⟩
  projection := b.projection.comp ⟨Prod.fst,continuous_fst⟩
  projection_section := b.projection_section
  localCoordinates x := by
    obtain ⟨e,hx,hp,hs⟩ := b.localCoordinates x
    let f := (e.prod (OpenPartialHomeomorph.refl V)).transHomeomorph (Homeomorph.prodAssoc X H V)
    refine ⟨f,⟨hx,mem_univ _⟩,?_,?_⟩
    · intro z hz
      exact hp z.1 hz.1
    · intro y hy
      change ((e (b.sectionMap y)).1,(e (b.sectionMap y)).2,0)=(y,0,0)
      rw [hs y hy.1]

end TopologicalMicrobundle

section MicrobundleTrivializations

variable {X : Type u} {E : Type v} {H : Type w}
    [TopologicalSpace X] [TopologicalSpace E] [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace TopologicalMicrobundle

structure Trivialization (b : TopologicalMicrobundle X E H) where
  base : Set X
  open_base : IsOpen base
  coordinates : OpenPartialHomeomorph E (X × H)
  target_eq : coordinates.target = base ×ˢ Set.univ
  projection_eq : ∀ z∈coordinates.source, (coordinates z).1=b.projection z
  section_mem : ∀ x∈base, b.sectionMap x∈coordinates.source
  section_eq : ∀ x∈base, coordinates (b.sectionMap x)=(x,0)

theorem exists_trivialization (b : TopologicalMicrobundle X E H) (x : X) :
    ∃ t : b.Trivialization, x∈t.base := by
  obtain ⟨e,hx,hp,hs⟩ := b.localCoordinates x
  have he : (x,0) ∈ e.target := hs x hx ▸ e.map_source hx
  obtain ⟨U,V,hU,hV,hxU,hzeroV,hUV⟩ := isOpen_prod_iff.mp e.open_target x 0 he
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hzeroV)
  let U' := U ∩ b.sectionMap ⁻¹' e.source
  have hU' : IsOpen U' := hU.inter (e.open_source.preimage b.sectionMap.continuous)
  let p := (OpenPartialHomeomorph.ofSet U' hU').prod (OpenPartialHomeomorph.univBall (0:H) r).symm
  have hpSource : p.source=U' ×ˢ Metric.ball (0:H) r := by
    change U' ×ˢ (OpenPartialHomeomorph.univBall (0:H) r).target = _
    rw [OpenPartialHomeomorph.univBall_target _ hr]
  have hpTarget : p.target=U' ×ˢ Set.univ := by
    change U' ×ˢ (OpenPartialHomeomorph.univBall (0:H) r).source = _
    rw [OpenPartialHomeomorph.univBall_source]
  have hpSubset : p.source⊆e.target := by
    rw [hpSource]
    exact (Set.prod_mono inter_subset_left hrV).trans hUV
  have hTarget : (e.trans p).target=U' ×ˢ Set.univ := by
    rw [OpenPartialHomeomorph.trans_target,← hpTarget]
    exact Set.inter_eq_left.mpr (fun z hz => hpSubset (p.map_target hz))
  have hSection (y : X) (hy : y∈U') : b.sectionMap y ∈ (e.trans p).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hy.2,?_⟩
    change e (b.sectionMap y)∈p.source
    rw [hs y hy.2,hpSource]
    exact ⟨hy,Metric.mem_ball_self hr⟩
  refine ⟨⟨U',hU',e.trans p,hTarget,?_,hSection,?_⟩,hxU,hx⟩
  · intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    exact hp z hz.1
  · intro y hy
    rw [OpenPartialHomeomorph.trans_apply,hs y hy.2]
    change (y,(OpenPartialHomeomorph.univBall (0:H) r).symm 0)=(y,0)
    rw [OpenPartialHomeomorph.univBall_symm_apply_center]

omit [NormedSpace ℝ H] in
theorem Trivialization.section_iff {b : TopologicalMicrobundle X E H}
    (t : b.Trivialization) (x : X) : b.sectionMap x∈t.coordinates.source ↔ x∈t.base := by
  constructor
  · intro hx
    have h := t.coordinates.map_source hx
    rw [t.target_eq] at h
    exact (t.projection_eq _ hx).trans (b.projection_section x) ▸ h.1
  · exact t.section_mem x

namespace Trivialization

variable {b : TopologicalMicrobundle X E H}

def transition (s t : b.Trivialization) : OpenPartialHomeomorph (X × H) (X × H) :=
  s.coordinates.symm.trans t.coordinates

omit [NormedSpace ℝ H] in
theorem transition_source (s t : b.Trivialization) : (transition s t).source =
    s.coordinates '' (s.coordinates.source ∩ t.coordinates.source) := by
  rw [transition,OpenPartialHomeomorph.trans_source'']
  rfl

omit [NormedSpace ℝ H] in
theorem transition_zero (s t : b.Trivialization) (x : X) (hx : x∈s.base∩t.base) :
    (x,0)∈(transition s t).source ∧ transition s t (x,0)=(x,0) := by
  have hs := s.section_mem x hx.1
  have ht := t.section_mem x hx.2
  have he := s.section_eq x hx.1
  constructor
  · rw [transition_source]
    exact ⟨b.sectionMap x,⟨hs,ht⟩,he⟩
  · rw [← he,transition,OpenPartialHomeomorph.trans_apply,s.coordinates.left_inv hs]
    exact (t.section_eq x hx.2).trans he.symm

omit [NormedSpace ℝ H] in
theorem transition_projection (s t : b.Trivialization) (z : X×H) (hz : z∈(transition s t).source) :
    (transition s t z).1=z.1 := by
  rw [transition_source] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [transition,OpenPartialHomeomorph.trans_apply,s.coordinates.left_inv hy.1,
    s.projection_eq y hy.1,t.projection_eq y hy.2]

omit [NormedSpace ℝ H] in
theorem transition_cocycle (s t r : b.Trivialization) (z : X×H)
    (hz : z∈(transition s t).source) (hz' : transition s t z∈(transition t r).source) :
    z∈(transition s r).source ∧ transition t r (transition s t z)=transition s r z := by
  rw [transition_source] at hz hz' ⊢
  obtain ⟨y,hy,rfl⟩ := hz
  have he : transition s t (s.coordinates y)=t.coordinates y := by
    rw [transition,OpenPartialHomeomorph.trans_apply,s.coordinates.left_inv hy.1]
  rw [he] at hz'
  obtain ⟨v,hv,heq⟩ := hz'
  have hvy : v=y := t.coordinates.injOn hv.1 hy.2 heq
  subst v
  refine ⟨⟨y,⟨hy.1,hv.2⟩,rfl⟩,?_⟩
  rw [he]
  unfold transition
  rw [OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.trans_apply,
    s.coordinates.left_inv hy.1,t.coordinates.left_inv hv.1]

end Trivialization

end TopologicalMicrobundle

namespace TopologicalMicrobundle

variable {X' E' : Type*} [TopologicalSpace X'] [TopologicalSpace E']

structure Isomorphism (b' : TopologicalMicrobundle X' E' H) (b : TopologicalMicrobundle X E H) where
  base : X' ≃ₜ X
  total : E' ≃ₜ E
  section_eq : ∀ x, total (b'.sectionMap x)=b.sectionMap (base x)
  projection_eq : ∀ y, b.projection (total y)=base (b'.projection y)

def Trivialization.pullback {b' : TopologicalMicrobundle X' E' H} {b : TopologicalMicrobundle X E H}
    (t : b.Trivialization) (e : Isomorphism b' b) : b'.Trivialization where
  base := e.base ⁻¹' t.base
  open_base := t.open_base.preimage e.base.continuous
  coordinates := e.total.transOpenPartialHomeomorph
    (t.coordinates.transHomeomorph (e.base.symm.prodCongr (Homeomorph.refl H)))
  target_eq := by
    ext z
    change (e.base z.1,z.2) ∈ t.coordinates.target ↔ _
    rw [t.target_eq]
    rfl
  projection_eq y hy := by
    change e.total y∈t.coordinates.source at hy
    change e.base.symm (t.coordinates (e.total y)).1=b'.projection y
    rw [t.projection_eq _ hy,e.projection_eq,e.base.symm_apply_apply]
  section_mem y hy := by
    change e.total (b'.sectionMap y) ∈ t.coordinates.source
    rw [e.section_eq]
    exact t.section_mem (e.base y) hy
  section_eq y hy := by
    change (e.base.symm (t.coordinates (e.total (b'.sectionMap y))).1,
      (t.coordinates (e.total (b'.sectionMap y))).2)=(y,0)
    rw [e.section_eq,t.section_eq _ hy,e.base.symm_apply_apply]

end TopologicalMicrobundle

end MicrobundleTrivializations

section DiagonalCoordinates

variable {X : Type u} {H : Type v} [TopologicalSpace X] [TopologicalSpace H]
    [AddGroup H] [IsTopologicalAddGroup H]

def tangentMicrobundleCoordinates (e : OpenPartialHomeomorph X H) :
    OpenPartialHomeomorph (X × X) (X × H) :=
  ((e.prod e).transHomeomorph (Homeomorph.shearAddRight H).symm).trans
    (e.symm.prod (OpenPartialHomeomorph.refl H))

theorem tangentMicrobundleCoordinates_source (e : OpenPartialHomeomorph X H) :
    (tangentMicrobundleCoordinates e).source=e.source ×ˢ e.source := by
  ext z
  rw [tangentMicrobundleCoordinates,OpenPartialHomeomorph.trans_source]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    exact ⟨e.map_source h.1,mem_univ _⟩

theorem tangentMicrobundleCoordinates_apply (e : OpenPartialHomeomorph X H)
    (z : X × X) (hz : z∈e.source ×ˢ e.source) :
    tangentMicrobundleCoordinates e z=(z.1,-e z.1+e z.2) := by
  change (e.symm (e z.1),-e z.1+e z.2)=_
  rw [e.left_inv hz.1]

theorem tangentMicrobundleCoordinates_symm_apply (e : OpenPartialHomeomorph X H)
    (z : X × H) : (tangentMicrobundleCoordinates e).symm z=(e.symm (e z.1),e.symm (e z.1+z.2)) :=
  rfl

theorem tangentMicrobundleCoordinates_zero (e : OpenPartialHomeomorph X H) (x : X)
    (hx : x∈e.source) : tangentMicrobundleCoordinates e (x,x)=(x,0) := by
  rw [tangentMicrobundleCoordinates_apply e (x,x) ⟨hx,hx⟩,neg_add_cancel]

theorem tangentMicrobundleCoordinates_target (e : OpenPartialHomeomorph X H) :
    (tangentMicrobundleCoordinates e).target={z | z.1∈e.source ∧ e z.1+z.2∈e.target} := by
  ext z
  rw [tangentMicrobundleCoordinates,OpenPartialHomeomorph.trans_target]
  change (z.1∈e.source ∧ z.2∈univ) ∧
    (e z.1∈e.target ∧ e z.1+z.2∈e.target) ↔ _
  exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,mem_univ _⟩, e.map_source h.1,h.2⟩⟩

theorem tangentMicrobundleCoordinates_transition (e f : OpenPartialHomeomorph X H)
    (z : X × H) (hz : z.1∈e.source) (hf : z.1∈f.source)
    (hf' : e.symm (e z.1+z.2)∈f.source) :
    ((tangentMicrobundleCoordinates e).symm.trans (tangentMicrobundleCoordinates f)) z =
      (z.1,-f z.1+f (e.symm (e z.1+z.2))) := by
  rw [OpenPartialHomeomorph.trans_apply,tangentMicrobundleCoordinates_symm_apply,e.left_inv hz]
  exact tangentMicrobundleCoordinates_apply f _ ⟨hf,hf'⟩

end DiagonalCoordinates

section Tangent

variable (X : Type u) (H : Type v) [TopologicalSpace X] [TopologicalSpace H]
    [AddGroup H] [IsTopologicalAddGroup H] [ChartedSpace H X]

def tangentMicrobundle : TopologicalMicrobundle X (X × X) H where
  sectionMap := ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩
  projection := ⟨Prod.fst,continuous_fst⟩
  projection_section := fun _ => rfl
  localCoordinates x := by
    let e := chartAt H x
    have hx : x∈e.source := mem_chart_source H x
    refine ⟨tangentMicrobundleCoordinates e,?_,?_,?_⟩
    · exact (tangentMicrobundleCoordinates_source e).symm ▸ ⟨hx,hx⟩
    · intro z hz
      rw [tangentMicrobundleCoordinates_source] at hz
      exact congrArg Prod.fst (tangentMicrobundleCoordinates_apply e z hz)
    · intro y hy
      rw [tangentMicrobundleCoordinates_source] at hy
      exact tangentMicrobundleCoordinates_zero e y hy.1

end Tangent

namespace ClosedOrientedManifold

def topologicalTangentMicrobundle {d : ℕ} (M : ClosedOrientedManifold.{u} d) :
    TopologicalMicrobundle M.space (M.space × M.space) (Fin d→ℝ) := by
  let : ChartedSpace (Fin d → ℝ) M.space := M.charts
  exact tangentMicrobundle M.space (Fin d→ℝ)

theorem topologicalTangentMicrobundle_homeomorph {d : ℕ} (M M' : ClosedOrientedManifold.{u} d)
    (e : M.space ≃ₜ M'.space) :
    (∀ x, e.prodCongr e (M.topologicalTangentMicrobundle.sectionMap x) =
      M'.topologicalTangentMicrobundle.sectionMap (e x)) ∧
    ∀ z, M'.topologicalTangentMicrobundle.projection (e.prodCongr e z) =
      e (M.topologicalTangentMicrobundle.projection z) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

def topologicalTangentMicrobundle_isomorphism {d : ℕ} (M M' : ClosedOrientedManifold.{u} d)
    (e : M'.space ≃ₜ M.space) : TopologicalMicrobundle.Isomorphism M'.topologicalTangentMicrobundle
      M.topologicalTangentMicrobundle where
  base := e
  total := e.prodCongr e
  section_eq _ := rfl
  projection_eq _ := rfl

end ClosedOrientedManifold

section TopologicalStructureGroup

variable (X : Type u) (E : Type v) [TopologicalSpace X] [TopologicalSpace E] [Zero E]

def fiberHomeomorphismGroup : Subgroup ((X × E) ≃ₜ (X × E)) where
  carrier := {f | (∀ z, (f z).1=z.1) ∧ ∀ x, f (x,0)=(x,0)}
  one_mem' := ⟨fun _ => rfl,fun _ => rfl⟩
  mul_mem' {f g} hf hg := by
    refine ⟨fun z => (hf.1 (g z)).trans (hg.1 z),fun x => ?_⟩
    change f (g (x,0))=(x,0)
    rw [hg.2 x,hf.2 x]
  inv_mem' {f} hf := by
    refine ⟨fun z => ?_,fun x => f.symm_apply_eq.mpr (hf.2 x).symm⟩
    exact (hf.1 (f.symm z)).symm.trans (congrArg Prod.fst (f.apply_symm_apply z))

abbrev FiberHomeomorphism (X : Type u) (E : Type v) [TopologicalSpace X] [TopologicalSpace E] [Zero E] :=
  fiberHomeomorphismGroup X E

namespace FiberHomeomorphism

variable {X E}
variable {Y : Type w} [TopologicalSpace Y]

theorem fst_apply (e : FiberHomeomorphism X E) (z : X × E) : (e.val z).1=z.1 := e.property.1 z

theorem zero_apply (e : FiberHomeomorphism X E) (x : X) : e.val (x,0)=(x,0) := e.property.2 x

private theorem reconstruct (e : FiberHomeomorphism X E) (z : X × E) :
    (z.1,(e.val z).2)=e.val z := Prod.ext (fst_apply e z).symm rfl

def changeBaseHomeomorphism (f : C(Y,X)) (e : FiberHomeomorphism X E) :
    (Y × E) ≃ₜ (Y × E) where
  toFun z := (z.1,(e.val (f z.1,z.2)).2)
  invFun z := (z.1,(e.val.symm (f z.1,z.2)).2)
  left_inv z := by
    refine Prod.ext (by rfl) ?_
    change (e.val.symm (f z.1,(e.val (f z.1,z.2)).2)).2=z.2
    rw [reconstruct e (f z.1,z.2),e.val.symm_apply_apply]
  right_inv z := by
    refine Prod.ext (by rfl) ?_
    change (e.val (f z.1,(e.val.symm (f z.1,z.2)).2)).2=z.2
    have h := reconstruct (e⁻¹) (f z.1,z.2)
    change (f z.1,(e.val.symm (f z.1,z.2)).2)=e.val.symm (f z.1,z.2) at h
    rw [h,e.val.apply_symm_apply]
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.comp (e.val.continuous.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.comp (e.val.symm.continuous.comp ((f.continuous.comp continuous_fst).prodMk continuous_snd)))

def changeBase (f : C(Y,X)) : FiberHomeomorphism X E →* FiberHomeomorphism Y E where
  toFun e := ⟨changeBaseHomeomorphism f e,fun _ => rfl,by
    intro x
    change (x,(e.val (f x,0)).2)=(x,0)
    rw [zero_apply e]⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    rfl
  map_mul' e b := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    refine Prod.ext (by rfl) ?_
    change (e.val (b.val (f z.1,z.2))).2=(e.val (f z.1,(b.val (f z.1,z.2)).2)).2
    rw [reconstruct b (f z.1,z.2)]

theorem changeBase_apply (f : C(Y,X)) (e : FiberHomeomorphism X E) (z : Y × E) :
    (changeBase f e).val z=(z.1,(e.val (f z.1,z.2)).2) := rfl

theorem changeBase_id :
    changeBase (E:=E) (ContinuousMap.id X)=MonoidHom.id (FiberHomeomorphism X E) := by
  apply MonoidHom.ext
  intro e
  apply Subtype.ext
  apply Homeomorph.ext
  exact reconstruct e

variable {Z : Type*} [TopologicalSpace Z]

theorem changeBase_comp (f : C(Y,X)) (g : C(Z,Y)) :
    changeBase (E:=E) (f.comp g)=(changeBase g).comp (changeBase f) := by
  apply MonoidHom.ext
  intro e
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  rfl

variable {d : ℕ}

def realFiberSplit (d : ℕ) : (Fin (d+1)→ℝ) ≃ₜ (Fin d→ℝ) × ℝ :=
  { toFun v := (Fin.init v,v (Fin.last d))
    invFun z := Fin.snoc z.1 z.2
    left_inv v := Fin.snoc_init_self (q:=v)
    right_inv z := by
      refine Prod.ext ?_ ?_
      · change Fin.init (Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) z.1 z.2)=z.1
        exact Fin.init_snoc (α:=fun _ : Fin (d+1) => ℝ) z.2 z.1
      · change Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) z.1 z.2 (Fin.last d)=z.2
        exact Fin.snoc_last (α:=fun _ : Fin (d+1) => ℝ) z.2 z.1
    continuous_toFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
      (continuous_apply (Fin.last d))
    continuous_invFun := continuous_pi fun i => Fin.lastCases
      (by simpa only [Fin.snoc_last] using (continuous_snd : Continuous fun z : (Fin d→ℝ) × ℝ => z.2))
      (fun j => by
        have hj : Continuous (fun z : (Fin d→ℝ) × ℝ => z.1 j) :=
          (continuous_apply j).comp continuous_fst
        simpa only [Fin.snoc_castSucc] using hj) i }

def realFiberCoordinates (X : Type u) [TopologicalSpace X] (d : ℕ) :
    (X × (Fin (d+1)→ℝ)) ≃ₜ ((X × (Fin d→ℝ)) × ℝ) :=
  ((Homeomorph.refl X).prodCongr (realFiberSplit d)).trans (Homeomorph.prodAssoc X (Fin d→ℝ) ℝ).symm

def realFiberStabilization (e : FiberHomeomorphism X (Fin d→ℝ)) :
    (X × (Fin (d+1)→ℝ)) ≃ₜ (X × (Fin (d+1)→ℝ)) :=
  (realFiberCoordinates X d).trans ((e.val.prodCongr (Homeomorph.refl ℝ)).trans
    (realFiberCoordinates X d).symm)

theorem realFiberStabilization_apply (e : FiberHomeomorphism X (Fin d→ℝ))
    (z : X × (Fin (d+1)→ℝ)) :
    realFiberStabilization e z =
      ((e.val (z.1,Fin.init z.2)).1,Fin.snoc (e.val (z.1,Fin.init z.2)).2 (z.2 (Fin.last d))) := rfl

def realStabilize (d : ℕ) : FiberHomeomorphism X (Fin d→ℝ) →* FiberHomeomorphism X (Fin (d+1)→ℝ) where
  toFun e := ⟨realFiberStabilization e,fun z => by
    rw [realFiberStabilization_apply]
    exact fst_apply e (z.1,Fin.init z.2),by
    intro x
    rw [realFiberStabilization_apply]
    change ((e.val (x,0)).1, Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) (e.val (x,0)).2 0)=(x,0)
    rw [zero_apply e]
    refine Prod.ext rfl (funext fun i => ?_)
    change Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) 0 0 i=0
    refine Fin.lastCases (motive:=fun i => Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) 0 0 i=0) ?_ ?_ i
    · exact Fin.snoc_last (α:=fun _ : Fin (d+1) => ℝ) 0 0
    · exact Fin.snoc_castSucc (α:=fun _ : Fin (d+1) => ℝ) 0 0⟩
  map_one' := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro z
    refine Prod.ext rfl ?_
    change Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) (Fin.init z.2) (z.2 (Fin.last d))=z.2
    exact Fin.snoc_init_self z.2
  map_mul' e b := by
    refine Subtype.ext (Homeomorph.ext fun z => ?_)
    change realFiberStabilization (e*b) z=realFiberStabilization e (realFiberStabilization b z)
    simp only [realFiberStabilization_apply,Fin.init_snoc,Fin.snoc_last]
    rfl

theorem realStabilize_changeBase (d : ℕ) (f : C(Y,X)) :
    (changeBase f).comp (realStabilize (X:=X) d) =
      (realStabilize (X:=Y) d).comp (changeBase f) := by
  apply MonoidHom.ext
  intro e
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  simp only [MonoidHom.comp_apply]
  change (changeBase f (realStabilize d e)).val z=realFiberStabilization (changeBase f e) z
  rw [changeBase_apply,realFiberStabilization_apply]
  change (z.1,(realFiberStabilization e (f z.1,z.2)).2)=
    (((changeBase f e).val (z.1,Fin.init z.2)).1,
      Fin.snoc ((changeBase f e).val (z.1,Fin.init z.2)).2 (z.2 (Fin.last d)))
  rw [realFiberStabilization_apply,changeBase_apply]

def fiberMap (e : FiberHomeomorphism X E) (x : X) (v : E) : E :=
  (e.val (x,v)).2

theorem fiberMap_one (x : X) (v : E) : fiberMap (1 : FiberHomeomorphism X E) x v=v := rfl

theorem fiberMap_mul (a b : FiberHomeomorphism X E) (x : X) (v : E) :
    fiberMap (a*b) x v=fiberMap a x (fiberMap b x v) := by
  change (a.val (b.val (x,v))).2=(a.val (x,(b.val (x,v)).2)).2
  rw [reconstruct b (x,v)]

theorem fiberMap_inv_left (a : FiberHomeomorphism X E) (x : X) (v : E) :
    fiberMap a⁻¹ x (fiberMap a x v)=v := by
  rw [← fiberMap_mul,inv_mul_cancel,fiberMap_one]

theorem fiberMap_inv_right (a : FiberHomeomorphism X E) (x : X) (v : E) :
    fiberMap a x (fiberMap a⁻¹ x v)=v := by
  rw [← fiberMap_mul,mul_inv_cancel,fiberMap_one]

theorem fiberMap_changeBase (f : C(Y,X)) (e : FiberHomeomorphism X E) (x : Y) (v : E) :
    fiberMap (changeBase f e) x v=fiberMap e (f x) v := rfl

theorem fiberMap_realStabilize (d : ℕ) (e : FiberHomeomorphism X (Fin d→ℝ))
    (x : X) (v : Fin (d+1)→ℝ) :
    fiberMap (realStabilize d e) x v=Fin.snoc (fiberMap e x (Fin.init v)) (v (Fin.last d)) :=
  congrArg Prod.snd (realFiberStabilization_apply e (x,v))

end FiberHomeomorphism

open FiberHomeomorphism
open scoped Matrix

def orthogonalFiberHomeomorphismGroup (d : ℕ) : Subgroup (FiberHomeomorphism X (Fin d→ℝ)) where
  carrier := {e | ∀ x u v, fiberMap e x u ⬝ᵥ fiberMap e x v=u ⬝ᵥ v}
  one_mem' := fun _ _ _ => rfl
  mul_mem' ha hb := fun x u v => by
    rw [fiberMap_mul,fiberMap_mul,ha,hb]
  inv_mem' {a} ha := fun x u v => by
    have h := ha x (fiberMap a⁻¹ x u) (fiberMap a⁻¹ x v)
    rw [fiberMap_inv_right,fiberMap_inv_right] at h
    exact h.symm

abbrev OrthogonalFiberHomeomorphism (X : Type u) [TopologicalSpace X] (d : ℕ) :=
  orthogonalFiberHomeomorphismGroup X d

namespace OrthogonalFiberHomeomorphism

variable {X} {d : ℕ}

lemma dotProduct_map (e : OrthogonalFiberHomeomorphism X d) (x : X) (u v : Fin d→ℝ) :
    fiberMap e.val x u ⬝ᵥ fiberMap e.val x v=u ⬝ᵥ v := e.property x u v

def fiberLinearEquiv (e : OrthogonalFiberHomeomorphism X d) (x : X) : (Fin d→ℝ) ≃ₗ[ℝ] (Fin d→ℝ) where
  toFun := fiberMap e.val x
  invFun := fiberMap e.val⁻¹ x
  left_inv := fiberMap_inv_left e.val x
  right_inv := fiberMap_inv_right e.val x
  map_add' u v := by
    funext i
    let w : Fin d → ℝ := fiberMap e.val⁻¹ x (Pi.single i 1)
    have hw : fiberMap e.val x w=Pi.single i 1 := fiberMap_inv_right e.val x _
    have h (z : Fin d→ℝ) : fiberMap e.val x z i = z ⬝ᵥ w := by
      have h := dotProduct_map e x z w
      rwa [hw,dotProduct_single_one] at h
    rw [Pi.add_apply,h (u+v),h u,h v,add_dotProduct]
  map_smul' a v := by
    funext i
    let w : Fin d → ℝ := fiberMap e.val⁻¹ x (Pi.single i 1)
    have hw : fiberMap e.val x w=Pi.single i 1 := fiberMap_inv_right e.val x _
    have h (z : Fin d→ℝ) : fiberMap e.val x z i = z ⬝ᵥ w := by
      have h := dotProduct_map e x z w
      rwa [hw,dotProduct_single_one] at h
    change fiberMap e.val x (a • v) i=a • fiberMap e.val x v i
    rw [h (a • v),h v,smul_dotProduct]

variable {Y : Type w} [TopologicalSpace Y]

def changeBase (f : C(Y,X)) : OrthogonalFiberHomeomorphism X d →* OrthogonalFiberHomeomorphism Y d :=
  ((FiberHomeomorphism.changeBase f).comp (orthogonalFiberHomeomorphismGroup X d).subtype).codRestrict
    (orthogonalFiberHomeomorphismGroup Y d) fun e x u v => dotProduct_map e (f x) u v

def stabilize (d : ℕ) : OrthogonalFiberHomeomorphism X d →* OrthogonalFiberHomeomorphism X (d+1) :=
  ((FiberHomeomorphism.realStabilize d).comp (orthogonalFiberHomeomorphismGroup X d).subtype).codRestrict
    (orthogonalFiberHomeomorphismGroup X (d+1)) fun e x u v => by
      change fiberMap (FiberHomeomorphism.realStabilize d e.val) x u ⬝ᵥ
        fiberMap (FiberHomeomorphism.realStabilize d e.val) x v=u ⬝ᵥ v
      rw [fiberMap_realStabilize,fiberMap_realStabilize]
      unfold dotProduct
      simp only [Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
      have h := dotProduct_map e x (Fin.init u) (Fin.init v)
      exact congrArg (fun a : ℝ => a + u (Fin.last d) * v (Fin.last d)) h

def fiberMatrix (e : OrthogonalFiberHomeomorphism X d) (x : X) : Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix' (fiberLinearEquiv e x).toLinearMap

theorem fiberMatrix_mem_orthogonalGroup (e : OrthogonalFiberHomeomorphism X d) (x : X) :
    fiberMatrix e x ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mpr
  ext i j
  change (fiberMap e.val x (Pi.single i 1) ⬝ᵥ fiberMap e.val x (Pi.single j 1)) =
    (1 : Matrix (Fin d) (Fin d) ℝ) i j
  rw [dotProduct_map,dotProduct_single_one,Pi.single_apply,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp
  · simp [h,Ne.symm h]

theorem fiberMatrix_continuous (e : OrthogonalFiberHomeomorphism X d) : Continuous (fiberMatrix e) := by
  apply continuous_matrix
  intro i j
  change Continuous fun x : X => fiberMap e.val x (Pi.single j 1) i
  have h : Continuous (fun x : X => (x,(Pi.single j (1:ℝ) : Fin d→ℝ))) :=
    continuous_id.prodMk continuous_const
  exact (continuous_apply i).comp (continuous_snd.comp (e.val.val.continuous.comp h))

def matrixFamily (e : OrthogonalFiberHomeomorphism X d) : C(X,Matrix.orthogonalGroup (Fin d) ℝ) :=
  ⟨fun x => ⟨fiberMatrix e x,fiberMatrix_mem_orthogonalGroup e x⟩,
    (fiberMatrix_continuous e).subtype_mk (fiberMatrix_mem_orthogonalGroup e)⟩

def fromMatrixFamilyHomeomorphism (f : C(X,Matrix.orthogonalGroup (Fin d) ℝ)) :
    (X × (Fin d→ℝ)) ≃ₜ (X × (Fin d→ℝ)) where
  toFun z := (z.1,(f z.1).val *ᵥ z.2)
  invFun z := (z.1,(f z.1).valᵀ *ᵥ z.2)
  left_inv z := by
    refine Prod.ext rfl ?_
    change (f z.1).valᵀ *ᵥ ((f z.1).val *ᵥ z.2)=z.2
    rw [Matrix.mulVec_mulVec,(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (f z.1).property,
      Matrix.one_mulVec]
  right_inv z := by
    refine Prod.ext rfl ?_
    change (f z.1).val *ᵥ ((f z.1).valᵀ *ᵥ z.2)=z.2
    rw [Matrix.mulVec_mulVec,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (f z.1).property,
      Matrix.one_mulVec]
  continuous_toFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).matrix_mulVec continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    ((continuous_subtype_val.comp (f.continuous.comp continuous_fst)).matrix_transpose.matrix_mulVec
      continuous_snd)

def fromMatrixFamily (f : C(X,Matrix.orthogonalGroup (Fin d) ℝ)) : OrthogonalFiberHomeomorphism X d :=
  ⟨⟨fromMatrixFamilyHomeomorphism f,fun _ => rfl,fun x => Prod.ext rfl (Matrix.mulVec_zero (f x).val)⟩,
    fun x u v => by
      change ((f x).val *ᵥ u) ⬝ᵥ ((f x).val *ᵥ v)=u ⬝ᵥ v
      rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec,(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (f x).property,
        Matrix.one_mulVec,dotProduct_comm]⟩

theorem fromMatrixFamily_matrixFamily (e : OrthogonalFiberHomeomorphism X d) :
    fromMatrixFamily (matrixFamily e)=e := by
  refine Subtype.ext (Subtype.ext (Homeomorph.ext fun z => ?_))
  change (z.1,LinearMap.toMatrix' (fiberLinearEquiv e z.1).toLinearMap *ᵥ z.2)=e.val.val z
  rw [LinearMap.toMatrix'_mulVec]
  exact reconstruct e.val z

theorem matrixFamily_fromMatrixFamily (f : C(X,Matrix.orthogonalGroup (Fin d) ℝ)) :
    matrixFamily (fromMatrixFamily f)=f := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change LinearMap.toMatrix' (Matrix.toLin' (f x).val)=(f x).val
  exact LinearMap.toMatrix'_toLin' _

def matrixFamilyEquiv : OrthogonalFiberHomeomorphism X d ≃ C(X,Matrix.orthogonalGroup (Fin d) ℝ) where
  toFun := matrixFamily
  invFun := fromMatrixFamily
  left_inv := fromMatrixFamily_matrixFamily
  right_inv := matrixFamily_fromMatrixFamily

theorem matrixFamily_changeBase (f : C(Y,X)) (e : OrthogonalFiberHomeomorphism X d) :
    matrixFamily (changeBase f e)=(matrixFamily e).comp f := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

def matrixFamilyMulEquiv : OrthogonalFiberHomeomorphism X d ≃* C(X,Matrix.orthogonalGroup (Fin d) ℝ) where
  __ := matrixFamilyEquiv
  map_mul' e b := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change fiberMatrix (e*b) x=fiberMatrix e x * fiberMatrix b x
    unfold fiberMatrix
    rw [← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro v
    exact fiberMap_mul e.val b.val x v

end OrthogonalFiberHomeomorphism

end TopologicalStructureGroup

section GermStructureGroup

open Filter Topology

variable {X : Type u} {H : Type v} [TopologicalSpace X] [TopologicalSpace H] [Zero H]

def zeroSectionNeighborhoods (X : Type u) (H : Type v) [TopologicalSpace X] [TopologicalSpace H] [Zero H] :
    Filter (X × H) := 𝓝ˢ (Set.univ ×ˢ ({0}:Set H))

structure FiberGermRepresentative (X : Type u) (H : Type v)
    [TopologicalSpace X] [TopologicalSpace H] [Zero H] where
  coordinates : OpenPartialHomeomorph (X × H) (X × H)
  zero_mem : ∀ x : X, (x,0) ∈ coordinates.source
  zero_apply : ∀ x : X, coordinates (x,0)=(x,0)
  projection_eq : ∀ z∈coordinates.source, (coordinates z).1=z.1

namespace FiberGermRepresentative

instance : One (FiberGermRepresentative X H) :=
  ⟨⟨OpenPartialHomeomorph.refl _,fun _ => mem_univ _,fun _ => rfl,fun _ _ => rfl⟩⟩

instance : Mul (FiberGermRepresentative X H) := ⟨fun e f =>
  ⟨f.coordinates.trans e.coordinates,fun x => by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨f.zero_mem x,by change f.coordinates (x,0)∈e.coordinates.source; rw [f.zero_apply]; exact e.zero_mem x⟩,
    fun x => by rw [OpenPartialHomeomorph.trans_apply,f.zero_apply,e.zero_apply],fun z hz => by
      rw [OpenPartialHomeomorph.trans_source] at hz
      exact (e.projection_eq _ hz.2).trans (f.projection_eq z hz.1)⟩⟩

instance : Inv (FiberGermRepresentative X H) := ⟨fun e =>
  ⟨e.coordinates.symm,fun x => e.zero_apply x ▸ e.coordinates.map_source (e.zero_mem x),fun x => by
    rw [← e.zero_apply x,e.coordinates.left_inv (e.zero_mem x)]
    exact (e.zero_apply x).symm,
    fun z hz => by
      have h := e.projection_eq (e.coordinates.symm z) (e.coordinates.map_target hz)
      rw [e.coordinates.right_inv hz] at h
      exact h.symm⟩⟩

theorem source_eventually (e : FiberGermRepresentative X H) :
    ∀ᶠ z in zeroSectionNeighborhoods X H, z∈e.coordinates.source := by
  apply e.coordinates.open_source.mem_nhdsSet.mpr
  intro z hz
  have hz' : z.2=0 := hz.2
  obtain ⟨x,y⟩ := z
  change y=0 at hz'
  subst y
  exact e.zero_mem x

theorem coordinates_tendsto (e : FiberGermRepresentative X H) :
    Tendsto e.coordinates (zeroSectionNeighborhoods X H) (zeroSectionNeighborhoods X H) := by
  rw [tendsto_iff_eventually]
  intro p hp
  rw [zeroSectionNeighborhoods,eventually_nhdsSet_iff_forall] at hp ⊢
  rintro ⟨x,v⟩ hv
  have hv0 : v=0 := hv.2
  subst v
  have hc := e.coordinates.continuousOn.continuousAt
    (e.coordinates.open_source.mem_nhds (e.zero_mem x))
  change Tendsto e.coordinates (𝓝 (x,0)) (𝓝 (e.coordinates (x,0))) at hc
  rw [e.zero_apply] at hc
  exact hc.eventually (hp (x,0) ⟨mem_univ _,rfl⟩)

def germSetoid (X : Type u) (H : Type v) [TopologicalSpace X] [TopologicalSpace H] [Zero H] :
    Setoid (FiberGermRepresentative X H) where
  r e f := e.coordinates =ᶠ[zeroSectionNeighborhoods X H] f.coordinates
  iseqv := ⟨fun _ => EventuallyEq.rfl,fun h => h.symm,fun h k => h.trans k⟩

theorem mul_congr (e e' f f' : FiberGermRepresentative X H)
    (he : e.coordinates =ᶠ[zeroSectionNeighborhoods X H] e'.coordinates)
    (hf : f.coordinates =ᶠ[zeroSectionNeighborhoods X H] f'.coordinates) :
    (e*f).coordinates =ᶠ[zeroSectionNeighborhoods X H] (e'*f').coordinates := by
  filter_upwards [f.coordinates_tendsto.eventually he,hf] with z hz hz'
  change e.coordinates (f.coordinates z)=e'.coordinates (f'.coordinates z)
  rw [hz,hz']

theorem inv_congr (e f : FiberGermRepresentative X H)
    (h : e.coordinates =ᶠ[zeroSectionNeighborhoods X H] f.coordinates) :
    e⁻¹.coordinates =ᶠ[zeroSectionNeighborhoods X H] f⁻¹.coordinates := by
  filter_upwards [(f⁻¹).coordinates_tendsto.eventually h,(f⁻¹).source_eventually,
    (f⁻¹).coordinates_tendsto.eventually e.source_eventually] with z hz hf hg
  change e.coordinates.symm z=f.coordinates.symm z
  change e.coordinates (f.coordinates.symm z)=f.coordinates (f.coordinates.symm z) at hz
  rw [f.coordinates.right_inv hf] at hz
  change f.coordinates.symm z∈e.coordinates.source at hg
  calc
    e.coordinates.symm z = e.coordinates.symm (e.coordinates (f.coordinates.symm z)) := congrArg e.coordinates.symm hz.symm
    _ = f.coordinates.symm z := e.coordinates.left_inv hg

variable {Y : Type w} [TopologicalSpace Y]

def baseProduct (f : C(Y,X)) : C(Y × H,X × H) :=
  ⟨fun z => (f z.1,z.2),(f.continuous.comp continuous_fst).prodMk continuous_snd⟩

theorem baseProduct_tendsto (f : C(Y,X)) : Tendsto (baseProduct (H:=H) f)
    (zeroSectionNeighborhoods Y H) (zeroSectionNeighborhoods X H) := by
  rw [tendsto_iff_eventually]
  intro p hp
  rw [zeroSectionNeighborhoods,eventually_nhdsSet_iff_forall] at hp ⊢
  rintro ⟨y,v⟩ hv
  have hv0 : v=0 := hv.2
  subst v
  exact ((baseProduct f).continuous.continuousAt (x:=(y,0))).tendsto.eventually
    (hp (f y,0) ⟨mem_univ _,rfl⟩)

def pullbackCoordinates (f : C(Y,X)) (e : OpenPartialHomeomorph (X × H) (X × H))
    (he : ∀ z∈e.source, (e z).1=z.1) :
    OpenPartialHomeomorph (Y × H) (Y × H) where
  toFun z := (z.1,(e (baseProduct f z)).2)
  invFun z := (z.1,(e.symm (baseProduct f z)).2)
  source := baseProduct f ⁻¹' e.source
  target := baseProduct f ⁻¹' e.target
  map_source' z hz := by
    change (f z.1,(e (baseProduct f z)).2) ∈ e.target
    rw [show (f z.1,(e (baseProduct f z)).2)=e (baseProduct f z) from
      Prod.ext (he _ hz).symm rfl]
    exact e.map_source hz
  map_target' z hz := by
    have he : (e.symm (baseProduct f z)).1=f z.1 := by
      have h := he (e.symm (baseProduct f z)) (e.map_target hz)
      rw [e.right_inv hz] at h
      exact h.symm
    change (f z.1,(e.symm (baseProduct f z)).2) ∈ e.source
    rw [show (f z.1,(e.symm (baseProduct f z)).2)=e.symm (baseProduct f z) from
      Prod.ext he.symm rfl]
    exact e.map_target hz
  left_inv' z hz := by
    refine Prod.ext rfl ?_
    change (e.symm (f z.1,(e (baseProduct f z)).2)).2=z.2
    rw [show (f z.1,(e (baseProduct f z)).2)=e (baseProduct f z) from
      Prod.ext (he _ hz).symm rfl,e.left_inv hz]
    rfl
  right_inv' z hz := by
    have he : (e.symm (baseProduct f z)).1=f z.1 := by
      have h := he (e.symm (baseProduct f z)) (e.map_target hz)
      rw [e.right_inv hz] at h
      exact h.symm
    refine Prod.ext rfl ?_
    change (e (f z.1,(e.symm (baseProduct f z)).2)).2=z.2
    rw [show (f z.1,(e.symm (baseProduct f z)).2)=e.symm (baseProduct f z) from
      Prod.ext he.symm rfl,e.right_inv hz]
    rfl
  open_source := e.open_source.preimage (baseProduct f).continuous
  open_target := e.open_target.preimage (baseProduct f).continuous
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.comp (e.continuousOn.comp (baseProduct f).continuous.continuousOn
      (fun _ hz => hz)) (fun _ _ => mem_univ _))
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (continuous_snd.continuousOn.comp (e.continuousOn_symm.comp (baseProduct f).continuous.continuousOn
      (fun _ hz => hz)) (fun _ _ => mem_univ _))

def changeBaseCoordinates (f : C(Y,X)) (e : FiberGermRepresentative X H) :
    OpenPartialHomeomorph (Y × H) (Y × H) := pullbackCoordinates f e.coordinates e.projection_eq

def changeBase (f : C(Y,X)) (e : FiberGermRepresentative X H) : FiberGermRepresentative Y H where
  coordinates := changeBaseCoordinates f e
  zero_mem y := e.zero_mem (f y)
  zero_apply y := by
    change (y,(e.coordinates (f y,0)).2)=(y,0)
    rw [e.zero_apply]
  projection_eq _ _ := rfl

theorem changeBase_congr (f : C(Y,X)) (e e' : FiberGermRepresentative X H)
    (h : e.coordinates =ᶠ[zeroSectionNeighborhoods X H] e'.coordinates) :
    (changeBase f e).coordinates =ᶠ[zeroSectionNeighborhoods Y H] (changeBase f e').coordinates := by
  filter_upwards [baseProduct_tendsto f |>.eventually h] with z hz
  exact congrArg (fun a : X × H => (z.1,a.2)) hz

theorem changeBase_mul (f : C(Y,X)) (e g : FiberGermRepresentative X H) :
    (changeBase f (e*g)).coordinates =ᶠ[zeroSectionNeighborhoods Y H] ((changeBase f e)*(changeBase f g)).coordinates := by
  filter_upwards [baseProduct_tendsto f |>.eventually g.source_eventually] with z hz
  change (z.1,(e.coordinates (g.coordinates (baseProduct f z))).2)=
    (z.1,(e.coordinates (f z.1,(g.coordinates (baseProduct f z)).2)).2)
  rw [show (f z.1,(g.coordinates (baseProduct f z)).2)=g.coordinates (baseProduct f z) from
      Prod.ext (g.projection_eq _ hz).symm rfl]

theorem changeBase_id (e : FiberGermRepresentative X H) :
    (changeBase (ContinuousMap.id X) e).coordinates =ᶠ[zeroSectionNeighborhoods X H] e.coordinates := by
  filter_upwards [e.source_eventually] with z hz
  exact Prod.ext (e.projection_eq z hz).symm rfl

def realStabilize {d : ℕ} (e : FiberGermRepresentative X (Fin d→ℝ)) :
    FiberGermRepresentative X (Fin (d+1)→ℝ) where
  coordinates := (FiberHomeomorphism.realFiberCoordinates X d).transOpenPartialHomeomorph
    ((e.coordinates.prod (OpenPartialHomeomorph.refl ℝ)).transHomeomorph
      (FiberHomeomorphism.realFiberCoordinates X d).symm)
  zero_mem x := ⟨e.zero_mem x,mem_univ _⟩
  zero_apply x := by
    change ((e.coordinates (x,0)).1,Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) (e.coordinates (x,0)).2 0)=(x,0)
    rw [e.zero_apply]
    exact Prod.ext rfl (Fin.snoc_init_self (0:Fin (d+1)→ℝ))
  projection_eq z hz := e.projection_eq _ hz.1

theorem realStabilize_apply {d : ℕ} (e : FiberGermRepresentative X (Fin d→ℝ))
    (z : X × (Fin (d+1)→ℝ)) :
    (realStabilize e).coordinates z =
      ((e.coordinates (z.1,Fin.init z.2)).1,Fin.snoc (e.coordinates (z.1,Fin.init z.2)).2 (z.2 (Fin.last d))) := rfl

def realProjection (X : Type u) [TopologicalSpace X] (d : ℕ) : C(X × (Fin (d+1)→ℝ),X × (Fin d→ℝ)) :=
  ⟨fun z => (z.1,Fin.init z.2),continuous_fst.prodMk
    (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd)⟩

theorem realProjection_tendsto (d : ℕ) : Tendsto (realProjection X d)
    (zeroSectionNeighborhoods X (Fin (d+1)→ℝ)) (zeroSectionNeighborhoods X (Fin d→ℝ)) := by
  rw [tendsto_iff_eventually]
  intro p hp
  rw [zeroSectionNeighborhoods,eventually_nhdsSet_iff_forall] at hp ⊢
  rintro ⟨x,v⟩ hv
  have hv0 : v=0 := hv.2
  subst v
  exact ((realProjection X d).continuous.continuousAt (x:=(x,0))).tendsto.eventually
    (hp (x,0) ⟨mem_univ _,rfl⟩)

theorem realStabilize_congr {d : ℕ} (e f : FiberGermRepresentative X (Fin d→ℝ))
    (h : e.coordinates =ᶠ[zeroSectionNeighborhoods X (Fin d→ℝ)] f.coordinates) :
    (realStabilize e).coordinates =ᶠ[zeroSectionNeighborhoods X (Fin (d+1)→ℝ)] (realStabilize f).coordinates := by
  filter_upwards [realProjection_tendsto (X:=X) d |>.eventually h] with z hz
  exact congrArg (fun w : X × (Fin d→ℝ) => (w.1,Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) w.2 (z.2 (Fin.last d)))) hz

theorem realStabilize_mul {d : ℕ} (e f : FiberGermRepresentative X (Fin d→ℝ)) :
    (realStabilize (e*f)).coordinates =ᶠ[zeroSectionNeighborhoods X (Fin (d+1)→ℝ)]
      (realStabilize e*realStabilize f).coordinates := by
  apply Eventually.of_forall
  intro z
  change (realStabilize (e*f)).coordinates z=(realStabilize e).coordinates ((realStabilize f).coordinates z)
  simp only [realStabilize_apply,Fin.init_snoc,Fin.snoc_last]
  rfl

end FiberGermRepresentative

def FiberGerm (X : Type u) (H : Type v) [TopologicalSpace X] [TopologicalSpace H] [Zero H] :=
  Quotient (FiberGermRepresentative.germSetoid X H)

namespace FiberGerm

open FiberGermRepresentative

def mk (e : FiberGermRepresentative X H) : FiberGerm X H := Quotient.mk _ e

theorem mk_eq_iff (e f : FiberGermRepresentative X H) : mk e=mk f ↔
    e.coordinates =ᶠ[zeroSectionNeighborhoods X H] f.coordinates :=
  @Quotient.eq' _ (FiberGermRepresentative.germSetoid X H) e f

instance : One (FiberGerm X H) := ⟨mk 1⟩
instance : Mul (FiberGerm X H) := ⟨fun e f => Quotient.liftOn₂ e f (fun a b => mk (a*b))
  (fun a b a' b' ha hb => (mk_eq_iff _ _).mpr (mul_congr a a' b b' ha hb))⟩
instance : Inv (FiberGerm X H) := ⟨fun e => Quotient.liftOn e (fun a => mk a⁻¹)
  (fun a b h => (mk_eq_iff _ _).mpr (inv_congr a b h))⟩

theorem mk_mul (e f : FiberGermRepresentative X H) : mk (e*f)=mk e*mk f := rfl

theorem mk_inv (e : FiberGermRepresentative X H) : mk e⁻¹=(mk e)⁻¹ := rfl

instance : Group (FiberGerm X H) := Group.ofLeftAxioms
  (fun e f g => by
    induction e using Quotient.inductionOn with | _ e =>
    induction f using Quotient.inductionOn with | _ f =>
    induction g using Quotient.inductionOn with | _ g =>
    change mk ((e*f)*g)=mk (e*(f*g))
    apply (mk_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => rfl)
  (fun e => by
    induction e using Quotient.inductionOn with | _ e =>
    change mk (1*e)=mk e
    apply (mk_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => rfl)
  (fun e => by
    induction e using Quotient.inductionOn with | _ e =>
    change mk (e⁻¹*e)=mk 1
    apply (mk_eq_iff _ _).mpr
    exact e.source_eventually.mono fun z hz => e.coordinates.left_inv hz)

variable {Y : Type w} [TopologicalSpace Y]

def changeBase (f : C(Y,X)) : FiberGerm X H →* FiberGerm Y H where
  toFun e := Quotient.liftOn e (fun e => mk (FiberGermRepresentative.changeBase f e))
    (fun a b h => (mk_eq_iff _ _).mpr (changeBase_congr f a b h))
  map_one' := rfl
  map_mul' a b := by
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    apply (mk_eq_iff _ _).mpr
    exact FiberGermRepresentative.changeBase_mul f a b

theorem changeBase_mk (f : C(Y,X)) (e : FiberGermRepresentative X H) :
    changeBase f (mk e)=mk (FiberGermRepresentative.changeBase f e) := rfl

theorem changeBase_id : changeBase (H:=H) (ContinuousMap.id X)=MonoidHom.id (FiberGerm X H) := by
  apply MonoidHom.ext
  intro e
  induction e using Quotient.inductionOn with | _ e =>
  apply (mk_eq_iff _ _).mpr
  exact FiberGermRepresentative.changeBase_id e

theorem changeBase_comp {Z : Type*} [TopologicalSpace Z] (f : C(Y,X)) (g : C(Z,Y)) :
    changeBase (H:=H) (f.comp g)=(changeBase g).comp (changeBase f) := by
  apply MonoidHom.ext
  intro e
  induction e using Quotient.inductionOn with | _ e =>
  apply (mk_eq_iff _ _).mpr
  exact Eventually.of_forall fun _ => rfl

def fromFiberHomeomorphism (X : Type u) (H : Type v) [TopologicalSpace X] [TopologicalSpace H] [Zero H] :
    FiberHomeomorphism X H →* FiberGerm X H where
  toFun e := mk ⟨e.val.toOpenPartialHomeomorph,fun _ => mem_univ _,FiberHomeomorphism.zero_apply e,
    fun z _ => FiberHomeomorphism.fst_apply e z⟩
  map_one' := by
    apply (mk_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => rfl
  map_mul' e f := by
    apply (mk_eq_iff _ _).mpr
    exact Eventually.of_forall fun _ => rfl

theorem fromFiberHomeomorphism_changeBase (f : C(Y,X)) :
    (fromFiberHomeomorphism Y H).comp (FiberHomeomorphism.changeBase f) =
      (changeBase f).comp (fromFiberHomeomorphism X H) := by
  apply MonoidHom.ext
  intro e
  apply (mk_eq_iff _ _).mpr
  exact Eventually.of_forall fun _ => rfl

def realStabilize (d : ℕ) : FiberGerm X (Fin d→ℝ) →* FiberGerm X (Fin (d+1)→ℝ) where
  toFun e := Quotient.liftOn e (fun e => mk (FiberGermRepresentative.realStabilize e))
    (fun a b h => (mk_eq_iff _ _).mpr (realStabilize_congr a b h))
  map_one' := by
    apply (mk_eq_iff _ _).mpr
    apply Eventually.of_forall
    intro z
    change (z.1,Fin.snoc (α:=fun _ : Fin (d+1) => ℝ) (Fin.init z.2) (z.2 (Fin.last d)))=z
    exact Prod.ext rfl (Fin.snoc_init_self z.2)
  map_mul' e f := by
    induction e using Quotient.inductionOn with | _ e =>
    induction f using Quotient.inductionOn with | _ f =>
    exact (mk_eq_iff _ _).mpr (realStabilize_mul e f)

theorem realStabilize_changeBase (d : ℕ) (f : C(Y,X)) :
    (changeBase f).comp (realStabilize (X:=X) d)=(realStabilize (X:=Y) d).comp (changeBase f) := by
  apply MonoidHom.ext
  intro e
  induction e using Quotient.inductionOn with | _ e =>
  exact (mk_eq_iff _ _).mpr (Eventually.of_forall fun _ => rfl)

theorem realStabilize_fromFiberHomeomorphism (d : ℕ) :
    (realStabilize (X:=X) d).comp (fromFiberHomeomorphism X (Fin d→ℝ))=
      (fromFiberHomeomorphism X (Fin (d+1)→ℝ)).comp (FiberHomeomorphism.realStabilize d) := by
  apply MonoidHom.ext
  intro e
  exact (mk_eq_iff _ _).mpr (Eventually.of_forall fun _ => rfl)

end FiberGerm

end GermStructureGroup

section MicrobundleTransitionGerm

open Filter Topology

variable {X : Type u} {E : Type v} {H : Type w} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y] [NormedAddCommGroup H]
    {b : TopologicalMicrobundle X E H}

namespace TopologicalMicrobundle.Trivialization

def transitionRepresentative (s t : b.Trivialization) (f : C(Y,X))
    (hf : ∀ y, f y∈s.base∩t.base) : FiberGermRepresentative Y H where
  coordinates := FiberGermRepresentative.pullbackCoordinates f (s.transition t) (s.transition_projection t)
  zero_mem y := (s.transition_zero t (f y) (hf y)).1
  zero_apply y := by
    change (y,(s.transition t (f y,0)).2)=(y,0)
    rw [(s.transition_zero t (f y) (hf y)).2]
  projection_eq _ _ := rfl

def transitionGerm (s t : b.Trivialization) (f : C(Y,X))
    (hf : ∀ y, f y∈s.base∩t.base) : FiberGerm Y H :=
  FiberGerm.mk (s.transitionRepresentative t f hf)

theorem transitionGerm_trans (s t r : b.Trivialization) (f : C(Y,X))
    (hst : ∀ y, f y∈s.base∩t.base) (htr : ∀ y, f y∈t.base∩r.base) :
    t.transitionGerm r f htr * s.transitionGerm t f hst =
      s.transitionGerm r f (fun y => ⟨(hst y).1,(htr y).2⟩) := by
  apply (FiberGerm.mk_eq_iff _ _).mpr
  let e := s.transitionRepresentative t f hst
  let g := t.transitionRepresentative r f htr
  filter_upwards [e.source_eventually,e.coordinates_tendsto.eventually g.source_eventually] with z hz hz'
  have h1 : (f z.1,z.2)∈(s.transition t).source := hz
  have hEq : (f z.1,(s.transition t (f z.1,z.2)).2)=s.transition t (f z.1,z.2) :=
    Prod.ext (s.transition_projection t (f z.1,z.2) h1).symm rfl
  have h2 : (f z.1,(s.transition t (f z.1,z.2)).2)∈(t.transition r).source := hz'
  rw [hEq] at h2
  have h := (s.transition_cocycle t r (f z.1,z.2) h1 h2).2
  change (z.1,(t.transition r (f z.1,(s.transition t (f z.1,z.2)).2)).2)=
    (z.1,(s.transition r (f z.1,z.2)).2)
  rw [hEq,h]

theorem transitionGerm_self (s : b.Trivialization) (f : C(Y,X)) (hf : ∀ y, f y∈s.base) :
    s.transitionGerm s f (fun y => ⟨hf y,hf y⟩)=1 := by
  apply (FiberGerm.mk_eq_iff _ _).mpr
  let e := s.transitionRepresentative s f (fun y => ⟨hf y,hf y⟩)
  filter_upwards [e.source_eventually] with z hz
  have hz' : (f z.1,z.2)∈(s.transition s).source := hz
  rw [transition_source] at hz'
  obtain ⟨q,hq,he⟩ := hz'
  have ha : s.transition s (f z.1,z.2)=(f z.1,z.2) := by
    rw [← he,transition,OpenPartialHomeomorph.trans_apply,s.coordinates.left_inv hq.1]
  change (z.1,(s.transition s (f z.1,z.2)).2)=z
  rw [ha]

theorem transitionGerm_changeBase {Z : Type*} [TopologicalSpace Z]
    (s t : b.Trivialization) (f : C(Y,X)) (g : C(Z,Y)) (hf : ∀ y, f y ∈ s.base∩t.base) :
    FiberGerm.changeBase g (s.transitionGerm t f hf)=
      s.transitionGerm t (f.comp g) (fun z => hf (g z)) := by
  apply (FiberGerm.mk_eq_iff _ _).mpr
  exact Eventually.of_forall fun _ => rfl

theorem transitionGerm_baseMap_congr (s t : b.Trivialization) (f g : C(Y,X)) (h : f=g)
    (hf : ∀ y, f y∈s.base∩t.base) (hg : ∀ y, g y∈s.base∩t.base) :
    s.transitionGerm t f hf=s.transitionGerm t g hg := by
  subst g
  rfl

theorem transitionGerm_pullback {X' E' : Type*} [TopologicalSpace X'] [TopologicalSpace E']
    {b' : TopologicalMicrobundle X' E' H} (s t : b.Trivialization)
    (e : TopologicalMicrobundle.Isomorphism b' b) (f : C(Y,X'))
    (hf : ∀ y, e.base (f y) ∈ s.base∩t.base) :
    (s.pullback e).transitionGerm (t.pullback e) f hf =
      s.transitionGerm t ((⟨e.base,e.base.continuous⟩ : C(X',X)).comp f) hf := by
  apply (FiberGerm.mk_eq_iff _ _).mpr
  apply Eventually.of_forall
  intro z
  change (z.1,(t.coordinates (e.total (e.total.symm (s.coordinates.symm (e.base (f z.1),z.2))))).2)=
    (z.1,(t.coordinates (s.coordinates.symm (e.base (f z.1),z.2))).2)
  rw [e.total.apply_symm_apply]

end TopologicalMicrobundle.Trivialization

end MicrobundleTransitionGerm

section CompactOpenStructureGroup

variable (E : Type v) [TopologicalSpace E] [Zero E]

def zeroHomeomorphismGroup : Subgroup (E ≃ₜ E) where
  carrier := {e | e 0=0}
  one_mem' := rfl
  mul_mem' {e f} he hf := by
    change e (f 0)=0
    rw [show f 0=0 from hf]
    exact he
  inv_mem' {e} he := e.symm_apply_eq.mpr he.symm

abbrev ZeroHomeomorphism (E : Type v) [TopologicalSpace E] [Zero E] := zeroHomeomorphismGroup E

def zeroHomeomorphismMaps (e : ZeroHomeomorphism E) : C(E,E) × C(E,E) :=
  ((e.val : C(E,E)),(e.val.symm : C(E,E)))

instance zeroHomeomorphismTopology : TopologicalSpace (ZeroHomeomorphism E) :=
  TopologicalSpace.induced (zeroHomeomorphismMaps E) inferInstance

lemma continuous_zeroHomeomorphismMaps : Continuous (zeroHomeomorphismMaps E) := continuous_induced_dom

instance [LocallyCompactSpace E] : IsTopologicalGroup (ZeroHomeomorphism E) where
  continuous_mul := continuous_induced_rng.mpr (by
    have hf := (continuous_zeroHomeomorphismMaps E).fst
    have hi := (continuous_zeroHomeomorphismMaps E).snd
    exact (ContinuousMap.continuous_comp'.comp
      ((hf.comp continuous_snd).prodMk (hf.comp continuous_fst))).prodMk
      (ContinuousMap.continuous_comp'.comp ((hi.comp continuous_fst).prodMk (hi.comp continuous_snd))))
  continuous_inv := continuous_induced_rng.mpr
    ((continuous_zeroHomeomorphismMaps E).snd.prodMk (continuous_zeroHomeomorphismMaps E).fst)

omit [Zero E] in
theorem continuous_parametrized_homeomorph_inverse {X : Type u} [TopologicalSpace X]
    [T2Space E] [LocallyCompactSpace E] [LocallyConnectedSpace E] (f : X → E ≃ₜ E)
    (hf : Continuous fun z : X × E => f z.1 z.2) :
    Continuous fun z : X × E => (f z.1).symm z.2 := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,Filter.tendsto_def]
  intro U hU
  let p := (f z.1).symm z.2
  obtain ⟨U',hU'U,hU',hpU'⟩ := mem_nhds_iff.mp hU
  obtain ⟨K,hK,hpK,hKU'⟩ := exists_compact_subset hU' hpU'
  have hKclosed := hK.isClosed
  have hfrontier : frontier K=K \ interior K := by rw [frontier,hKclosed.closure_eq]
  have hKfrontier : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier (frontier_subset_closure.trans hKclosed.closure_eq.subset)
  have hO : IsOpen ((f z.1) '' interior K) := (f z.1).isOpenMap _ isOpen_interior
  have hzO : z.2 ∈ (f z.1) '' interior K := ⟨p,hpK,(f z.1).apply_symm_apply z.2⟩
  obtain ⟨D,hD,hzD,hDO⟩ := exists_compact_subset hO hzO
  obtain ⟨V,⟨hV,hzV,hVconnected⟩,hVD⟩ := (LocallyConnectedSpace.open_connected_basis z.2).mem_iff.mp
    (isOpen_interior.mem_nhds hzD)
  have hdisjoint : ({z.1} ×ˢ frontier K) ⊆ (fun w : X × E => f w.1 w.2) ⁻¹' Dᶜ := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have hx' : x=z.1 := hx
    subst x
    change f z.1 y ∉ D
    intro hyD
    obtain ⟨w,hw,heq⟩ := hDO hyD
    have hwy := (f z.1).injective heq
    rw [hfrontier,← hwy] at hy
    exact hy.2 hw
  obtain ⟨W,W',hW,_,hzW,hKW',hWW'⟩ := generalized_tube_lemma isCompact_singleton hKfrontier
    (hD.isClosed.isOpen_compl.preimage hf) hdisjoint
  have hFp : Continuous (fun x : X => f x p) := hf.comp (continuous_id.prodMk continuous_const)
  let T := W ∩ (fun x : X => f x p) ⁻¹' V
  have hT : IsOpen T := hW.inter (hV.preimage hFp)
  have hzT : z.1∈T := ⟨hzW (Set.mem_singleton _),by
    change f z.1 p∈V
    simpa only [p,Homeomorph.apply_symm_apply] using hzV⟩
  refine Filter.mem_of_superset ((hT.prod hV).mem_nhds ⟨hzT,hzV⟩) ?_
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hU₁ : IsOpen ((f x) '' interior K) := (f x).isOpenMap _ isOpen_interior
  have hU₂ : IsOpen ((f x) '' Kᶜ) := (f x).isOpenMap _ hKclosed.isOpen_compl
  have hU₁₂ : Disjoint ((f x) '' interior K) ((f x) '' Kᶜ) :=
    (show Disjoint (interior K) Kᶜ from Set.disjoint_left.mpr fun _ h h' => h' (interior_subset h)).image
      (show Set.InjOn (f x) Set.univ from (f x).injective.injOn) (subset_univ _) (subset_univ _)
  have hsub : V ⊆ (f x) '' interior K ∪ (f x) '' Kᶜ := by
    intro y' hy'
    let q := (f x).symm y'
    have hq : f x q=y' := (f x).apply_symm_apply y'
    by_cases hqK : q∈K
    · left
      refine ⟨q,?_ ,hq⟩
      by_contra hn
      have hqfrontier : q∈frontier K := hfrontier.symm ▸ And.intro hqK hn
      have hqout := hWW' (show (x,q)∈W ×ˢ W' from ⟨hx.1,hKW' hqfrontier⟩)
      have hqout' : f x q∉D := hqout
      exact hqout' (hq.symm ▸ interior_subset (hVD hy'))
    · right
      exact ⟨q,hqK,hq⟩
  have hinter : (V ∩ (f x) '' interior K).Nonempty := ⟨f x p,hx.2,⟨p,hpK,rfl⟩⟩
  obtain ⟨q,hq,hqy⟩ := hVconnected.isPreconnected.subset_left_of_subset_union hU₁ hU₂ hU₁₂ hsub hinter hy
  change (f x).symm y ∈ U
  change f x q=y at hqy
  rw [← hqy,(f x).symm_apply_apply]
  exact hU'U (hKU' (interior_subset hq))

theorem continuous_zeroHomeomorphism_iff_forward [T2Space E] [LocallyCompactSpace E]
    [LocallyConnectedSpace E] {X : Type u} [TopologicalSpace X] (f : X → ZeroHomeomorphism E) :
    Continuous f ↔ Continuous (fun x => (f x).val : X → C(E,E)) := by
  constructor
  · intro hf
    exact (continuous_zeroHomeomorphismMaps E).fst.comp hf
  · intro hf
    apply continuous_induced_rng.mpr
    refine hf.prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun x => ((f x).val.symm : C(E,E))) ?_)
    exact continuous_parametrized_homeomorph_inverse E (fun x => (f x).val)
      (continuous_eval.comp ((hf.comp continuous_fst).prodMk continuous_snd))

namespace FiberHomeomorphism

variable {X : Type u} [TopologicalSpace X] {E}

def atBaseHomeomorphism (e : FiberHomeomorphism X E) (x : X) : E ≃ₜ E where
  toFun := fiberMap e x
  invFun := fiberMap e⁻¹ x
  left_inv := fiberMap_inv_left e x
  right_inv := fiberMap_inv_right e x
  continuous_toFun := continuous_snd.comp (e.val.continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_snd.comp (e.val.symm.continuous.comp (continuous_const.prodMk continuous_id))

def atBase (e : FiberHomeomorphism X E) (x : X) : ZeroHomeomorphism E :=
  ⟨atBaseHomeomorphism e x,congrArg Prod.snd (zero_apply e x)⟩

def compactOpenFamily (e : FiberHomeomorphism X E) : C(X,ZeroHomeomorphism E) where
  toFun := atBase e
  continuous_toFun := continuous_induced_rng.mpr <|
    (ContinuousMap.continuous_of_continuous_uncurry (fun x => (zeroHomeomorphismMaps E (atBase e x)).1)
      (continuous_snd.comp e.val.continuous)).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry (fun x => (zeroHomeomorphismMaps E (atBase e x)).2)
      (continuous_snd.comp e.val.symm.continuous))

theorem compactOpenFamily_changeBase {Y : Type w} [TopologicalSpace Y] (f : C(Y,X))
    (e : FiberHomeomorphism X E) : compactOpenFamily (changeBase f e)=(compactOpenFamily e).comp f := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  apply Homeomorph.ext
  intro v
  exact fiberMap_changeBase f e x v

variable [LocallyCompactSpace E]

def fromCompactOpenFamilyHomeomorphism (f : C(X,ZeroHomeomorphism E)) : (X × E) ≃ₜ (X × E) where
  toFun z := (z.1,(f z.1).val z.2)
  invFun z := (z.1,(f z.1).val.symm z.2)
  left_inv z := Prod.ext rfl ((f z.1).val.symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((f z.1).val.apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk (continuous_eval.comp <|
    (((continuous_zeroHomeomorphismMaps E).fst.comp f.continuous).comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_eval.comp <|
    (((continuous_zeroHomeomorphismMaps E).snd.comp f.continuous).comp continuous_fst).prodMk continuous_snd)

def fromCompactOpenFamily (f : C(X,ZeroHomeomorphism E)) : FiberHomeomorphism X E :=
  ⟨fromCompactOpenFamilyHomeomorphism f,fun _ => rfl,fun x => Prod.ext rfl (f x).property⟩

def compactOpenFamilyEquiv : FiberHomeomorphism X E ≃* C(X,ZeroHomeomorphism E) where
  toFun := compactOpenFamily
  invFun := fromCompactOpenFamily
  left_inv e := Subtype.ext (Homeomorph.ext fun z =>
    Prod.ext (fst_apply e z).symm rfl)
  right_inv _ := ContinuousMap.ext fun _ => Subtype.ext (Homeomorph.ext fun _ => rfl)
  map_mul' e g := ContinuousMap.ext fun x => Subtype.ext (Homeomorph.ext (fiberMap_mul e g x))

end FiberHomeomorphism

end CompactOpenStructureGroup

section ClassifyingSpace

open CategoryTheory Opposite Convexity

def simplexWeightsMap {n m : SimplexCategory} (f : n ⟶ m) : C(SimplexWeight n,SimplexWeight m) :=
  ⟨StdSimplex.map f,StdSimplex.continuous_map ℝ f⟩

theorem simplexWeightsMap_id (n : SimplexCategory) :
    simplexWeightsMap (𝟙 n)=ContinuousMap.id (SimplexWeight n) := by
  apply ContinuousMap.ext
  intro x
  exact StdSimplex.map_id x

theorem simplexWeightsMap_comp {n m k : SimplexCategory} (f : n ⟶ m) (g : m ⟶ k) :
    simplexWeightsMap (f ≫ g)=(simplexWeightsMap g).comp (simplexWeightsMap f) := by
  apply ContinuousMap.ext
  intro x
  exact StdSimplex.map_comp x f g

def singularFiberHomeomorphisms (E : Type) [TopologicalSpace E] [Zero E] :
    SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj n := MonCat.of (FiberHomeomorphism (SimplexWeight n.unop) E)
  map f := MonCat.ofHom (FiberHomeomorphism.changeBase (simplexWeightsMap f.unop))
  map_id n := by
    apply MonCat.hom_ext
    change FiberHomeomorphism.changeBase (E:=E) (simplexWeightsMap (𝟙 n.unop)) =
      MonoidHom.id (FiberHomeomorphism (SimplexWeight n.unop) E)
    rw [simplexWeightsMap_id,FiberHomeomorphism.changeBase_id]
  map_comp f g := by
    apply MonCat.hom_ext
    change FiberHomeomorphism.changeBase (E:=E) (simplexWeightsMap (g.unop ≫ f.unop)) =
      (FiberHomeomorphism.changeBase (E:=E) (simplexWeightsMap g.unop)).comp
        (FiberHomeomorphism.changeBase (E:=E) (simplexWeightsMap f.unop))
    rw [simplexWeightsMap_comp,FiberHomeomorphism.changeBase_comp]

def singularFiberGerms (E : Type) [TopologicalSpace E] [Zero E] : SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj n := MonCat.of (FiberGerm (SimplexWeight n.unop) E)
  map f := MonCat.ofHom (FiberGerm.changeBase (simplexWeightsMap f.unop))
  map_id n := by
    apply MonCat.hom_ext
    change FiberGerm.changeBase (H:=E) (simplexWeightsMap (𝟙 n.unop)) =
      MonoidHom.id (FiberGerm (SimplexWeight n.unop) E)
    rw [simplexWeightsMap_id,FiberGerm.changeBase_id]
  map_comp f g := by
    apply MonCat.hom_ext
    change FiberGerm.changeBase (H:=E) (simplexWeightsMap (g.unop ≫ f.unop)) =
      (FiberGerm.changeBase (H:=E) (simplexWeightsMap g.unop)).comp
        (FiberGerm.changeBase (H:=E) (simplexWeightsMap f.unop))
    rw [simplexWeightsMap_comp,FiberGerm.changeBase_comp]

def singularFiberHomeomorphisms_toGerms (E : Type) [TopologicalSpace E] [Zero E] :
    singularFiberHomeomorphisms E ⟶ singularFiberGerms E where
  app n := MonCat.ofHom (FiberGerm.fromFiberHomeomorphism (SimplexWeight n.unop) E)
  naturality _ _ f := by
    apply MonCat.hom_ext
    exact FiberGerm.fromFiberHomeomorphism_changeBase (simplexWeightsMap f.unop)

def singularTopologicalMonoid (A : Type) [TopologicalSpace A] [Monoid A] [ContinuousMul A] :
    SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj n := MonCat.of C(SimplexWeight n.unop,A)
  map f := MonCat.ofHom ((simplexWeightsMap f.unop).compMonoidHom')
  map_id n := by
    apply MonCat.ext
    intro h
    apply ContinuousMap.ext
    intro x
    exact congrArg h (StdSimplex.map_id x)
  map_comp f g := by
    apply MonCat.ext
    intro h
    apply ContinuousMap.ext
    intro x
    exact congrArg h (StdSimplex.map_comp x g.unop f.unop)

def singularFiberHomeomorphisms_compactOpen (E : Type) [TopologicalSpace E] [Zero E] [LocallyCompactSpace E] :
    singularFiberHomeomorphisms E ≅ singularTopologicalMonoid (ZeroHomeomorphism E) :=
  NatIso.ofComponents (fun n => (FiberHomeomorphism.compactOpenFamilyEquiv
    (X:=SimplexWeight n.unop) (E:=E)).toMonCatIso) fun f => by
    apply MonCat.ext
    intro e
    exact FiberHomeomorphism.compactOpenFamily_changeBase (simplexWeightsMap f.unop) e

def monoidCategoryFunctor : MonCat.{0} ⥤ Cat.{0,0} where
  obj M := Cat.of (SingleObj M)
  map {M N} f := Cat.Hom.ofFunctor (SingleObj.mapHom M N f.hom)
  map_id M := Cat.ext (SingleObj.mapHom_id M)
  map_comp f g := Cat.ext (SingleObj.mapHom_comp f.hom g.hom)

def simplicialMonoidClassifyingSpace (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) : SSet.{0} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙
    Functor.uncurry.obj (M ⋙ monoidCategoryFunctor ⋙ nerveFunctor)

def topologicalBundleClassifyingSimplicialSet (d : ℕ) : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularFiberHomeomorphisms (Fin d → ℝ))

def topologicalBundleClassifyingSpace (d : ℕ) : TopCat.{0} :=
  SSet.toTop.obj (topologicalBundleClassifyingSimplicialSet d)

def singularFiberHomeomorphisms_stabilize (d : ℕ) :
    singularFiberHomeomorphisms (Fin d→ℝ) ⟶ singularFiberHomeomorphisms (Fin (d+1)→ℝ) where
  app n := MonCat.ofHom (FiberHomeomorphism.realStabilize (X:=SimplexWeight n.unop) d)
  naturality n m f := by
    apply MonCat.hom_ext
    exact (FiberHomeomorphism.realStabilize_changeBase d (simplexWeightsMap f.unop)).symm

def simplicialMonoidClassifyingSpace_map {M N : SimplexCategoryᵒᵖ ⥤ MonCat.{0}} (φ : M ⟶ N) :
    simplicialMonoidClassifyingSpace M ⟶ simplicialMonoidClassifyingSpace N :=
  Functor.whiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
    (Functor.uncurry.map (Functor.whiskerRight φ (monoidCategoryFunctor ⋙ nerveFunctor)))

def topologicalBundleClassifying_stabilize (d : ℕ) :
    topologicalBundleClassifyingSimplicialSet d ⟶ topologicalBundleClassifyingSimplicialSet (d+1) :=
  simplicialMonoidClassifyingSpace_map (singularFiberHomeomorphisms_stabilize d)

def stableTopologicalBundleClassifyingSimplicialSet : SSet.{0} :=
  Limits.colimit (Functor.ofSequence topologicalBundleClassifying_stabilize)

def stableTopologicalBundleClassifyingSpace : TopCat.{0} :=
  SSet.toTop.obj stableTopologicalBundleClassifyingSimplicialSet

theorem simplicialMonoidClassifyingSpace_map_comp {M N P : SimplexCategoryᵒᵖ ⥤ MonCat.{0}}
    (φ : M ⟶ N) (ψ : N ⟶ P) :
    simplicialMonoidClassifyingSpace_map (φ ≫ ψ)=
      simplicialMonoidClassifyingSpace_map φ ≫ simplicialMonoidClassifyingSpace_map ψ := by
  simp only [simplicialMonoidClassifyingSpace_map,Functor.whiskerRight_comp,
    Functor.map_comp,Functor.whiskerLeft_comp]
  rfl

def singularOrthogonalFiberHomeomorphisms (d : ℕ) : SimplexCategoryᵒᵖ ⥤ MonCat.{0} where
  obj n := MonCat.of (OrthogonalFiberHomeomorphism (SimplexWeight n.unop) d)
  map f := MonCat.ofHom (OrthogonalFiberHomeomorphism.changeBase (simplexWeightsMap f.unop))
  map_id n := by
    apply MonCat.ext
    intro e
    apply Subtype.ext
    change FiberHomeomorphism.changeBase (E:=Fin d→ℝ) (simplexWeightsMap (𝟙 n.unop)) e.val=e.val
    rw [simplexWeightsMap_id,FiberHomeomorphism.changeBase_id]
    rfl
  map_comp f g := by
    apply MonCat.ext
    intro e
    apply Subtype.ext
    change FiberHomeomorphism.changeBase (E:=Fin d→ℝ) (simplexWeightsMap (g.unop ≫ f.unop)) e.val =
      FiberHomeomorphism.changeBase (simplexWeightsMap g.unop)
        (FiberHomeomorphism.changeBase (simplexWeightsMap f.unop) e.val)
    rw [simplexWeightsMap_comp,FiberHomeomorphism.changeBase_comp]
    rfl

def singularOrthogonalFiberHomeomorphisms_matrices (d : ℕ) :
    singularOrthogonalFiberHomeomorphisms d ≅ singularTopologicalMonoid (Matrix.orthogonalGroup (Fin d) ℝ) :=
  NatIso.ofComponents (fun n => (OrthogonalFiberHomeomorphism.matrixFamilyMulEquiv
    (X:=SimplexWeight n.unop) (d:=d)).toMonCatIso) fun f => by
    apply MonCat.ext
    intro e
    exact OrthogonalFiberHomeomorphism.matrixFamily_changeBase (simplexWeightsMap f.unop) e

def singularOrthogonalFiberHomeomorphisms_inclusion (d : ℕ) :
    singularOrthogonalFiberHomeomorphisms d ⟶ singularFiberHomeomorphisms (Fin d→ℝ) where
  app n := MonCat.ofHom (orthogonalFiberHomeomorphismGroup (SimplexWeight n.unop) d).subtype
  naturality _ _ _ := rfl

def singularOrthogonalFiberHomeomorphisms_stabilize (d : ℕ) :
    singularOrthogonalFiberHomeomorphisms d ⟶ singularOrthogonalFiberHomeomorphisms (d+1) where
  app n := MonCat.ofHom (OrthogonalFiberHomeomorphism.stabilize (X:=SimplexWeight n.unop) d)
  naturality _ _ f := by
    apply MonCat.ext
    intro e
    apply Subtype.ext
    exact DFunLike.congr_fun
      (FiberHomeomorphism.realStabilize_changeBase d (simplexWeightsMap f.unop)).symm e.val

theorem singularOrthogonalFiberHomeomorphisms_stabilize_inclusion (d : ℕ) :
    singularOrthogonalFiberHomeomorphisms_stabilize d ≫
        singularOrthogonalFiberHomeomorphisms_inclusion (d+1) =
      singularOrthogonalFiberHomeomorphisms_inclusion d ≫ singularFiberHomeomorphisms_stabilize d := by
  apply NatTrans.ext
  funext n
  rfl

def orthogonalBundleClassifyingSimplicialSet (d : ℕ) : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularOrthogonalFiberHomeomorphisms d)

def orthogonalBundleClassifying_stabilize (d : ℕ) :
    orthogonalBundleClassifyingSimplicialSet d ⟶ orthogonalBundleClassifyingSimplicialSet (d+1) :=
  simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_stabilize d)

def orthogonalToTopologicalBundleClassifying (d : ℕ) :
    orthogonalBundleClassifyingSimplicialSet d ⟶ topologicalBundleClassifyingSimplicialSet d :=
  simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_inclusion d)

theorem orthogonalToTopologicalBundleClassifying_stabilize (d : ℕ) :
    orthogonalBundleClassifying_stabilize d ≫ orthogonalToTopologicalBundleClassifying (d+1) =
      orthogonalToTopologicalBundleClassifying d ≫ topologicalBundleClassifying_stabilize d := by
  exact (simplicialMonoidClassifyingSpace_map_comp
    (singularOrthogonalFiberHomeomorphisms_stabilize d)
    (singularOrthogonalFiberHomeomorphisms_inclusion (d+1))).symm.trans
    ((congrArg simplicialMonoidClassifyingSpace_map
      (singularOrthogonalFiberHomeomorphisms_stabilize_inclusion d)).trans
      (simplicialMonoidClassifyingSpace_map_comp (singularOrthogonalFiberHomeomorphisms_inclusion d)
        (singularFiberHomeomorphisms_stabilize d)))

def stableOrthogonalBundleClassifyingSimplicialSet : SSet.{0} :=
  Limits.colimit (Functor.ofSequence orthogonalBundleClassifying_stabilize)

def stableOrthogonalBundleClassifyingSpace : TopCat.{0} :=
  SSet.toTop.obj stableOrthogonalBundleClassifyingSimplicialSet

def stableOrthogonalToTopologicalBundleClassifyingSimplicial :
    stableOrthogonalBundleClassifyingSimplicialSet ⟶ stableTopologicalBundleClassifyingSimplicialSet :=
  Limits.colimMap (NatTrans.ofSequence
    (F:=Functor.ofSequence orthogonalBundleClassifying_stabilize)
    (G:=Functor.ofSequence topologicalBundleClassifying_stabilize)
    orthogonalToTopologicalBundleClassifying fun d => by
      rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
      exact orthogonalToTopologicalBundleClassifying_stabilize d)

def stableOrthogonalToTopologicalBundleClassifying :
    stableOrthogonalBundleClassifyingSpace ⟶ stableTopologicalBundleClassifyingSpace :=
  SSet.toTop.map stableOrthogonalToTopologicalBundleClassifyingSimplicial

theorem zeroHomeomorphism_realTopology (d : ℕ) :
    (zeroHomeomorphismTopology (Fin d→ℝ)) = TopologicalSpace.induced
      (fun e : ZeroHomeomorphism (Fin d→ℝ) => (e.val : C((Fin d→ℝ),(Fin d→ℝ)))) inferInstance := by
  let : LocallyConnectedSpace (Fin d→ℝ) := locallyConnectedSpace_of_connected_bases
    (fun x => Metric.ball x) (fun _ (r : ℝ) => 0<r) (fun _ => Metric.nhds_basis_ball)
    (fun x r _ => (convex_ball x r).isPreconnected)
  let A := ZeroHomeomorphism (Fin d→ℝ)
  let f : A → C((Fin d→ℝ),(Fin d→ℝ)) := fun e => (e.val : C((Fin d→ℝ),(Fin d→ℝ)))
  apply le_antisymm
  · exact (@continuous_iff_le_induced A _ f (zeroHomeomorphismTopology (Fin d→ℝ)) _).mp
      (continuous_zeroHomeomorphismMaps (Fin d→ℝ)).fst
  · apply continuous_id_iff_le.mp
    exact (@continuous_zeroHomeomorphism_iff_forward (Fin d→ℝ) _ _ _ _ _ A
      (TopologicalSpace.induced f inferInstance) id).mpr continuous_induced_dom

def singularFiberGerms_stabilize (d : ℕ) :
    singularFiberGerms (Fin d→ℝ) ⟶ singularFiberGerms (Fin (d+1)→ℝ) where
  app n := MonCat.ofHom (FiberGerm.realStabilize (X:=SimplexWeight n.unop) d)
  naturality _ _ f := by
    apply MonCat.hom_ext
    exact (FiberGerm.realStabilize_changeBase d (simplexWeightsMap f.unop)).symm

theorem singularFiberHomeomorphisms_toGerms_stabilize (d : ℕ) :
    singularFiberHomeomorphisms_stabilize d ≫ singularFiberHomeomorphisms_toGerms (Fin (d+1)→ℝ) =
      singularFiberHomeomorphisms_toGerms (Fin d→ℝ) ≫ singularFiberGerms_stabilize d := by
  apply NatTrans.ext
  funext n
  apply MonCat.hom_ext
  exact (FiberGerm.realStabilize_fromFiberHomeomorphism (X:=SimplexWeight n.unop) d).symm

def germClassifyingSimplicialSet (H : Type) [TopologicalSpace H] [Zero H] : SSet.{0} :=
  simplicialMonoidClassifyingSpace (singularFiberGerms H)

def germClassifying_stabilize (d : ℕ) :
    germClassifyingSimplicialSet (Fin d→ℝ) ⟶ germClassifyingSimplicialSet (Fin (d+1)→ℝ) :=
  simplicialMonoidClassifyingSpace_map (singularFiberGerms_stabilize d)

def stableGermClassifyingSimplicialSet : SSet.{0} :=
  Limits.colimit (Functor.ofSequence germClassifying_stabilize)

def germClassifying_toStable (d : ℕ) : germClassifyingSimplicialSet (Fin d→ℝ) ⟶ stableGermClassifyingSimplicialSet :=
  Limits.colimit.ι (Functor.ofSequence germClassifying_stabilize) d

def topologicalToGermClassifying (d : ℕ) :
    topologicalBundleClassifyingSimplicialSet d ⟶ germClassifyingSimplicialSet (Fin d→ℝ) :=
  simplicialMonoidClassifyingSpace_map (singularFiberHomeomorphisms_toGerms (Fin d→ℝ))

theorem topologicalToGermClassifying_stabilize (d : ℕ) :
    topologicalBundleClassifying_stabilize d ≫ topologicalToGermClassifying (d+1) =
      topologicalToGermClassifying d ≫ germClassifying_stabilize d :=
  (simplicialMonoidClassifyingSpace_map_comp (singularFiberHomeomorphisms_stabilize d)
    (singularFiberHomeomorphisms_toGerms (Fin (d+1)→ℝ))).symm.trans
    ((congrArg simplicialMonoidClassifyingSpace_map (singularFiberHomeomorphisms_toGerms_stabilize d)).trans
      (simplicialMonoidClassifyingSpace_map_comp (singularFiberHomeomorphisms_toGerms (Fin d→ℝ))
        (singularFiberGerms_stabilize d)))

def stableTopologicalToGermClassifying : stableTopologicalBundleClassifyingSimplicialSet ⟶ stableGermClassifyingSimplicialSet :=
  Limits.colimMap (NatTrans.ofSequence (F:=Functor.ofSequence topologicalBundleClassifying_stabilize)
    (G:=Functor.ofSequence germClassifying_stabilize) topologicalToGermClassifying fun d => by
    rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
    exact topologicalToGermClassifying_stabilize d)

abbrev stableGermClassifyingSpace : TopCat.{u} :=
  SSet.toTop.obj (SSet.uliftFunctor.{u,0}.obj stableGermClassifyingSimplicialSet)

abbrev stableOrthogonalClassifyingSpace : TopCat.{u} :=
  SSet.toTop.obj (SSet.uliftFunctor.{u,0}.obj stableOrthogonalBundleClassifyingSimplicialSet)

def stableOrthogonalToGermClassifying : stableOrthogonalClassifyingSpace.{u} ⟶ stableGermClassifyingSpace.{u} :=
  SSet.toTop.map (SSet.uliftFunctor.{u,0}.map
    (stableOrthogonalToTopologicalBundleClassifyingSimplicial ≫ stableTopologicalToGermClassifying))

section MicrobundleClassifyingMap

variable {X E : Type u} {H : Type} [TopologicalSpace X] [TopologicalSpace E] [NormedAddCommGroup H]

structure MicrobundleChartSimplex (b : TopologicalMicrobundle X E H) (n : SimplexCategory) where
  baseMap : C(SimplexWeight n,X)
  charts : Fin (n.len+1) → b.Trivialization
  image_mem : ∀ i x, baseMap x∈(charts i).base

namespace MicrobundleChartSimplex

variable {b : TopologicalMicrobundle X E H} {n m k : SimplexCategory}

def restrict (f : m ⟶ n) (p : MicrobundleChartSimplex b n) : MicrobundleChartSimplex b m where
  baseMap := p.baseMap.comp (simplexWeightsMap f)
  charts i := p.charts (f i)
  image_mem i x := p.image_mem (f i) (simplexWeightsMap f x)

theorem extensionality (p q : MicrobundleChartSimplex b n) (h : p.baseMap=q.baseMap)
    (hc : p.charts=q.charts) : p=q := by
  cases p
  cases q
  cases h
  cases hc
  rfl

theorem restrict_id (p : MicrobundleChartSimplex b n) : restrict (𝟙 n) p=p := by
  apply extensionality
  · change p.baseMap.comp (simplexWeightsMap (𝟙 n))=p.baseMap
    rw [simplexWeightsMap_id,ContinuousMap.comp_id]
  · rfl

theorem restrict_comp (f : k ⟶ m) (g : m ⟶ n) (p : MicrobundleChartSimplex b n) :
    restrict (f ≫ g) p=restrict f (restrict g p) := by
  apply extensionality
  · change p.baseMap.comp (simplexWeightsMap (f ≫ g))=
      (p.baseMap.comp (simplexWeightsMap g)).comp (simplexWeightsMap f)
    rw [simplexWeightsMap_comp,ContinuousMap.comp_assoc]
  · rfl

def germArrows (p : MicrobundleChartSimplex b n) :
    ComposableArrows (SingleObj (FiberGerm (SimplexWeight n) H)) n.len where
  obj _ := ()
  map {i j} _ := (p.charts i).transitionGerm (p.charts j) p.baseMap
    (fun x => ⟨p.image_mem i x,p.image_mem j x⟩)
  map_id i := (p.charts i).transitionGerm_self p.baseMap (p.image_mem i)
  map_comp {i j k} _ _ := ((p.charts i).transitionGerm_trans (p.charts j) (p.charts k) p.baseMap
    (fun x => ⟨p.image_mem i x,p.image_mem j x⟩) (fun x => ⟨p.image_mem j x,p.image_mem k x⟩)).symm

end MicrobundleChartSimplex

def microbundleChartNerve (b : TopologicalMicrobundle X E H) : SSet.{u} where
  obj n := MicrobundleChartSimplex b n.unop
  map f := TypeCat.ofHom (MicrobundleChartSimplex.restrict f.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun p => MicrobundleChartSimplex.restrict_id p
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => MicrobundleChartSimplex.restrict_comp g.unop f.unop p

def microbundleChartNerve_forget (b : TopologicalMicrobundle X E H) :
    microbundleChartNerve b ⟶ TopCat.toSSet.obj (TopCat.of X) where
  app n := TypeCat.ofHom (fun p => (TopCat.toSSetObjEquiv (TopCat.of X) n).symm p.baseMap)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (TopCat.toSSetObjEquiv_symm_naturality (X:=TopCat.of X) f.unop p.baseMap).symm

def microbundleChartNerve_classifying (b : TopologicalMicrobundle X E H) :
    microbundleChartNerve b ⟶ SSet.uliftFunctor.{u,0}.obj (germClassifyingSimplicialSet H) where
  app _ := TypeCat.ofHom (fun p => ULift.up p.germArrows)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ULift.ext
    apply ComposableArrows.ext (fun _ => rfl)
    intro i hi
    change i < m.unop.len at hi
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

section ChartNerveIsomorphism

variable {X' E' : Type u} [TopologicalSpace X'] [TopologicalSpace E']
    {b : TopologicalMicrobundle X E H} {b' : TopologicalMicrobundle X' E' H}

def MicrobundleChartSimplex.pullback (e : TopologicalMicrobundle.Isomorphism b' b) {n : SimplexCategory}
    (p : MicrobundleChartSimplex b n) : MicrobundleChartSimplex b' n where
  baseMap := (⟨e.base.symm,e.base.symm.continuous⟩ : C(X,X')).comp p.baseMap
  charts i := (p.charts i).pullback e
  image_mem i x := by
    change e.base (e.base.symm (p.baseMap x))∈(p.charts i).base
    rw [e.base.apply_symm_apply]
    exact p.image_mem i x

def microbundleChartNerve_pullback (e : TopologicalMicrobundle.Isomorphism b' b) :
    microbundleChartNerve b ⟶ microbundleChartNerve b' where
  app _ := TypeCat.ofHom (MicrobundleChartSimplex.pullback e)
  naturality _ _ _ := rfl

theorem microbundleChartNerve_pullback_forget (e : TopologicalMicrobundle.Isomorphism b' b) :
    (microbundleChartNerve_pullback e ≫ microbundleChartNerve_forget b') ≫
      TopCat.toSSet.map (TopCat.ofHom (⟨e.base,e.base.continuous⟩ : C(X',X))) =
      microbundleChartNerve_forget b := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply (TopCat.toSSetObjEquiv (TopCat.of X) n).injective
  apply ContinuousMap.ext
  intro z
  exact e.base.apply_symm_apply (p.baseMap z)

theorem microbundleChartNerve_pullback_classifying (e : TopologicalMicrobundle.Isomorphism b' b) :
    microbundleChartNerve_pullback e ≫ microbundleChartNerve_classifying b' =
      microbundleChartNerve_classifying b := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro p
  apply ULift.ext
  change (MicrobundleChartSimplex.pullback e p).germArrows=p.germArrows
  refine ComposableArrows.ext (F:=(MicrobundleChartSimplex.pullback e p).germArrows)
    (G:=p.germArrows) (fun _ => rfl) ?_
  intro i hi
  change i<n.unop.len at hi
  let s := p.charts ⟨i,by omega⟩
  let t := p.charts ⟨i+1,by omega⟩
  let f := (⟨e.base.symm,e.base.symm.continuous⟩ : C(X,X')).comp p.baseMap
  have h : ∀ z, e.base (f z)∈s.base∩t.base := by
    intro z
    change e.base (e.base.symm (p.baseMap z))∈s.base∩t.base
    rw [e.base.apply_symm_apply]
    exact ⟨p.image_mem _ z,p.image_mem _ z⟩
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change (s.pullback e).transitionGerm (t.pullback e) f h =
    s.transitionGerm t p.baseMap (fun z => ⟨p.image_mem _ z,p.image_mem _ z⟩)
  have he : ((⟨e.base,e.base.continuous⟩ : C(X',X)).comp f)=p.baseMap := by
    apply ContinuousMap.ext
    intro z
    exact e.base.apply_symm_apply (p.baseMap z)
  exact (s.transitionGerm_pullback t e f h).trans
    (s.transitionGerm_baseMap_congr t _ _ he _ _)

end ChartNerveIsomorphism

section ChartNerveHomotopy

open scoped Simplicial MonoidalCategory

variable {b : TopologicalMicrobundle X E H} {S : SSet.{u}}

def MicrobundleChartSimplex.mix {n : SimplexCategory} (p q : MicrobundleChartSimplex b n)
    (h : p.baseMap=q.baseMap) (η : Fin (n.len+1)→Fin 2) : MicrobundleChartSimplex b n where
  baseMap := p.baseMap
  charts i := if η i=0 then p.charts i else q.charts i
  image_mem i x := by
    split_ifs
    · exact p.image_mem i x
    · rw [h]
      exact q.image_mem i x

theorem microbundleChartNerve_sameBase (f g : S ⟶ microbundleChartNerve b)
    (h : f ≫ microbundleChartNerve_forget b=g ≫ microbundleChartNerve_forget b)
    (n : SimplexCategoryᵒᵖ) (s : S.obj n) : (f.app n s).baseMap=(g.app n s).baseMap := by
  apply (TopCat.toSSetObjEquiv (TopCat.of X) n).symm.injective
  exact ConcreteCategory.congr_hom (congrArg (fun φ : S ⟶ TopCat.toSSet.obj (TopCat.of X) => φ.app n) h) s

def microbundleChartNerve_mix (f g : S ⟶ microbundleChartNerve b)
    (h : f ≫ microbundleChartNerve_forget b=g ≫ microbundleChartNerve_forget b) :
    S ⊗ Δ[1] ⟶ microbundleChartNerve b where
  app n := TypeCat.ofHom fun z => MicrobundleChartSimplex.mix (f.app n z.1) (g.app n z.1)
    (microbundleChartNerve_sameBase f g h n z.1) (SSet.stdSimplex.asOrderHom z.2)
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro z
    have hf : f.app m (S.map a z.1)=MicrobundleChartSimplex.restrict a.unop (f.app n z.1) :=
      ConcreteCategory.congr_hom (f.naturality a) z.1
    have hg : g.app m (S.map a z.1)=MicrobundleChartSimplex.restrict a.unop (g.app n z.1) :=
      ConcreteCategory.congr_hom (g.naturality a) z.1
    change MicrobundleChartSimplex.mix (f.app m (S.map a z.1)) (g.app m (S.map a z.1))
      (microbundleChartNerve_sameBase f g h m (S.map a z.1))
      (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.obj ⦋1⦌).map a z.2)) =
      MicrobundleChartSimplex.restrict a.unop (MicrobundleChartSimplex.mix (f.app n z.1) (g.app n z.1)
        (microbundleChartNerve_sameBase f g h n z.1) (SSet.stdSimplex.asOrderHom z.2))
    apply MicrobundleChartSimplex.extensionality
    · change (f.app m (S.map a z.1)).baseMap=(f.app n z.1).baseMap.comp (simplexWeightsMap a.unop)
      exact congrArg (fun p : MicrobundleChartSimplex b m.unop => p.baseMap) hf
    · funext i
      change (if SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.obj ⦋1⦌).map a z.2) i=0 then
        (f.app m (S.map a z.1)).charts i else (g.app m (S.map a z.1)).charts i) =
        (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then (f.app n z.1).charts (a.unop i)
          else (g.app n z.1).charts (a.unop i))
      rw [hf,hg]
      rfl

def microbundleChartNerve_homotopy (f g : S ⟶ microbundleChartNerve b)
    (h : f ≫ microbundleChartNerve_forget b=g ≫ microbundleChartNerve_forget b) :
    SSet.Homotopy f g where
  h := microbundleChartNerve_mix f g h
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply MicrobundleChartSimplex.extensionality
    · rfl
    · funext i
      change (if (0 : Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(f.app n x).charts i
      rw [ite_eq_left rfl]
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply MicrobundleChartSimplex.extensionality
    · exact microbundleChartNerve_sameBase f g h n x
    · funext i
      change (if (1 : Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(g.app n x).charts i
      rw [ite_eq_right (by decide)]
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

end ChartNerveHomotopy

def smallSingularSubcomplex (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) :
    (TopCat.toSSet.obj X).Subcomplex where
  obj n := {s | ∃ i, Set.range (X.toSSetObjEquiv n s) ⊆ U i}
  map f := by
    intro s hs
    obtain ⟨i,hi⟩ := hs
    refine ⟨i,?_⟩
    rintro x ⟨z,rfl⟩
    exact hi ⟨StdSimplex.map f.unop z,(TopCat.toSSetObjEquiv_naturality_apply f.unop s z).symm⟩

def smallSingularSubcomplex_map {A B : TopCat.{u}} (f : A ⟶ B) {ι κ : Type*}
    (U : ι → Set A) (V : κ → Set B) (h : ∀ i, ∃ j, f '' U i ⊆ V j) :
    (smallSingularSubcomplex A U : SSet.{u}) ⟶ smallSingularSubcomplex B V where
  app n := TypeCat.ofHom fun s => ⟨(TopCat.toSSet.map f).app n s.val,by
    obtain ⟨i,hi⟩ := s.property
    obtain ⟨j,hj⟩ := h i
    refine ⟨j,?_⟩
    rintro y ⟨z,rfl⟩
    exact hj ⟨A.toSSetObjEquiv n s.val z,hi ⟨z,rfl⟩,rfl⟩⟩
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality a) s.val

theorem smallSingularSubcomplex_map_comp_ι {A B : TopCat.{u}} (f : A ⟶ B) {ι κ : Type*}
    (U : ι → Set A) (V : κ → Set B) (h : ∀ i, ∃ j, f '' U i ⊆ V j) :
    smallSingularSubcomplex_map f U V h ≫ (smallSingularSubcomplex B V).ι =
      (smallSingularSubcomplex A U).ι ≫ TopCat.toSSet.map f := rfl

section SimplicialHomologyMaps

open HomologicalComplex

theorem freeSimplicialComplexMap_comp_exact {S T U : SSet.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    freeSimplicialComplexMap (f ≫ g)=freeSimplicialComplexMap f ≫ freeSimplicialComplexMap g := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact freeSimplicialMap_comp f g n c

theorem freeSimplicialHomologyMap_homotopy {S T : SSet.{u}} {f g : S ⟶ T}
    (h : SSet.Homotopy f g) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap f) n=homologyMap (freeSimplicialComplexMap g) n := by
  let e := (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (simpChainFreeComplexIso S)
  apply (cancel_epi e.hom).mp
  have he (k : S ⟶ T) : e.hom ≫ homologyMap (freeSimplicialComplexMap k) n =
      homologyMap (SSet.chainComplexMap k rationalCoefficient.{u}) n ≫ homologyMap (simpChainFreeComplexIso T).hom n := by
    change homologyMap (simpChainFreeComplexIso S).hom n ≫ homologyMap (freeSimplicialComplexMap k) n = _
    rw [←homologyMap_comp,←homologyMap_comp,simpChainFreeComplexIso_natural]
  rw [he f,he g]
  exact congrArg (fun a => a ≫ homologyMap (simpChainFreeComplexIso T).hom n)
    (h.congr_homologyMap rationalCoefficient.{u} n)

end SimplicialHomologyMaps

section SmallSingularHomology

open CategoryTheory.Limits HomologicalComplex
open scoped Simplicial

variable {T : TopCat.{u}} {ι : Type*} (U : ι → Set T)

def smallSingularSubcomplexDegreeEquiv (n : ℕ) :
    freeSimplicialChain (smallSingularSubcomplex T U) n ≃ₗ[ℚ] smallSingularSubmodule U n :=
  (Finsupp.supportedEquivFinsupp (R:=ℚ) (M:=ℚ) {s | IsSmallSingularSimplex U n s}).symm

theorem smallSingularSubcomplexDegreeEquiv_apply (n : ℕ) (c : freeSimplicialChain (smallSingularSubcomplex T U) n) :
    (smallSingularSubcomplexDegreeEquiv U n c).val=freeSimplicialMap (smallSingularSubcomplex T U).ι n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,map_add]
    exact congrArg₂ (·+·) hx hy
  | single s a =>
    rw [freeSimplicialMap_single]
    exact Finsupp.supportedEquivFinsupp_symm_single _ s a

def smallSingularSubcomplexComplexIso :
    freeSimplicialComplex (smallSingularSubcomplex T U) ≅ smallSingularComplex U :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (smallSingularSubcomplexDegreeEquiv U n).toModuleIso)
    (by
      intro i j hij
      have he : i=j+1 := hij.symm
      subst i
      rw [freeSimplicialComplex_d,smallSingularComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      change freeSimplicialChain (smallSingularSubcomplex T U) (j+1) at c
      apply Subtype.ext
      change freeSimplicialBoundary _ j (smallSingularSubcomplexDegreeEquiv U (j+1) c).val =
        (smallSingularSubcomplexDegreeEquiv U j (freeSimplicialBoundary _ j c)).val
      rw [smallSingularSubcomplexDegreeEquiv_apply U (j+1) c,
        smallSingularSubcomplexDegreeEquiv_apply]
      exact freeSimplicialMap_boundary (smallSingularSubcomplex T U).ι j c)

theorem smallSingularSubcomplexComplexIso_comp :
    (smallSingularSubcomplexComplexIso U).hom ≫ smallSingularInclusion U =
      freeSimplicialComplexMap (smallSingularSubcomplex T U).ι := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact smallSingularSubcomplexDegreeEquiv_apply U n

theorem smallSingularSubcomplex_quasiIso (hU : ∀ i, IsOpen (U i)) (hc : (Set.univ : Set T) ⊆ ⋃ i,U i) :
    QuasiIso (freeSimplicialComplexMap (smallSingularSubcomplex T U).ι) := by
  rw [← smallSingularSubcomplexComplexIso_comp U]
  let := smallSingularInclusion_quasiIso U hU hc
  infer_instance

def smallSingularSubcomplexHomologyIso (hU : ∀ i, IsOpen (U i)) (hc : (Set.univ : Set T) ⊆ ⋃ i,U i)
    (n : ℕ) : (freeSimplicialComplex (smallSingularSubcomplex T U)).homology n ≅ rationalHomology T n := by
  let := smallSingularSubcomplex_quasiIso U hU hc
  exact (asIso (homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex T U).ι) n)).trans
    ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso
      (simpChainFreeComplexIso (TopCat.toSSet.obj T)).symm)

theorem smallSingularSubcomplexHomologyIso_natural {κ : Type*} (V : κ → Set T)
    (hU : ∀ i, IsOpen (U i)) (hcU : (Set.univ : Set T) ⊆ ⋃ i,U i)
    (hV : ∀ i, IsOpen (V i)) (hcV : (Set.univ : Set T) ⊆ ⋃ i,V i)
    (h : smallSingularSubcomplex T V ≤ smallSingularSubcomplex T U) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap (SSet.Subcomplex.homOfLE h)) n ≫
      (smallSingularSubcomplexHomologyIso U hU hcU n).hom=
      (smallSingularSubcomplexHomologyIso V hV hcV n).hom := by
  change homologyMap (freeSimplicialComplexMap (SSet.Subcomplex.homOfLE h)) n ≫
    (homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex T U).ι) n ≫
      homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj T)).inv n) =
    homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex T V).ι) n ≫
      homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj T)).inv n
  rw [← Category.assoc,← homologyMap_comp,← freeSimplicialComplexMap_comp_exact,SSet.Subcomplex.homOfLE_ι]

theorem smallSingularSubcomplexHomologyIso_map {A B : TopCat.{u}} (f : A ⟶ B) {ι κ : Type*}
    (U : ι → Set A) (V : κ → Set B)
    (hU : ∀ i, IsOpen (U i)) (hcU : (Set.univ : Set A) ⊆ ⋃ i,U i)
    (hV : ∀ i, IsOpen (V i)) (hcV : (Set.univ : Set B) ⊆ ⋃ i,V i)
    (h : ∀ i, ∃ j, f '' U i ⊆ V j) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex_map f U V h)) n ≫
      (smallSingularSubcomplexHomologyIso V hV hcV n).hom =
      (smallSingularSubcomplexHomologyIso U hU hcU n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) := by
  let a := (simpChainFreeComplexIso (TopCat.toSSet.obj A)).inv
  let b := (simpChainFreeComplexIso (TopCat.toSSet.obj B)).inv
  have he := simpChainFreeComplexIso_natural (TopCat.toSSet.map f)
  have he' : freeSimplicialComplexMap (TopCat.toSSet.map f) ≫ b =
      a ≫ SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient := by
    rw [← cancel_mono (simpChainFreeComplexIso (TopCat.toSSet.obj B)).hom]
    unfold a b
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,he,Iso.inv_hom_id_assoc]
  change homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex_map f U V h)) n ≫
    (homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex B V).ι) n ≫ homologyMap b n) =
    (homologyMap (freeSimplicialComplexMap (smallSingularSubcomplex A U).ι) n ≫ homologyMap a n) ≫
      homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient) n
  rw [← Category.assoc,← homologyMap_comp,← freeSimplicialComplexMap_comp_exact,smallSingularSubcomplex_map_comp_ι,
    freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  simp only [Category.assoc]
  rw [← homologyMap_comp (freeSimplicialComplexMap (TopCat.toSSet.map f)) b,he',homologyMap_comp]

end SmallSingularHomology

section MetricCover

open HomologicalComplex

variable {X : Type u} [MetricSpace X] {E : Type u} [TopologicalSpace E]

structure MicrobundleMetricCover (b : TopologicalMicrobundle X E H) where
  radius : ℝ
  radius_pos : 0<radius
  chart : X → b.Trivialization
  ball_mem : ∀ x, Metric.ball x (3*radius) ⊆ (chart x).base

def MicrobundleMetricCover.small (b : TopologicalMicrobundle X E H) (C : MicrobundleMetricCover b) :
    (TopCat.toSSet.obj (TopCat.of X)).Subcomplex := smallSingularSubcomplex (TopCat.of X) (fun x => Metric.ball x C.radius)

def microbundleMetricCover (b : TopologicalMicrobundle X E H) [NormedSpace ℝ H] [CompactSpace X] :
    MicrobundleMetricCover b := by
  have hc : (Set.univ : Set X) ⊆ ⋃ t : b.Trivialization, t.base := by
    intro x _
    obtain ⟨t,ht⟩ := b.exists_trivialization x
    exact Set.mem_iUnion.mpr ⟨t,ht⟩
  let h := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t : b.Trivialization => t.open_base) hc
  let δ := h.choose
  have hd : 0<δ := h.choose_spec.1
  let t (x : X) := (h.choose_spec.2 x (Set.mem_univ x)).choose
  have ht (x : X) := (h.choose_spec.2 x (Set.mem_univ x)).choose_spec
  refine ⟨δ/3,by positivity,t,?_⟩
  intro x
  rw [show 3*(δ/3)=δ by ring]
  exact ht x

def MicrobundleMetricCover.chartSimplex (b : TopologicalMicrobundle X E H) (C : MicrobundleMetricCover b)
    {n : SimplexCategoryᵒᵖ} (s : C.small b |>.obj n) : MicrobundleChartSimplex b n.unop where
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

def MicrobundleMetricCover.chartSection (b : TopologicalMicrobundle X E H) (C : MicrobundleMetricCover b) :
    (C.small b : SSet.{u}) ⟶ microbundleChartNerve b where
  app _ := TypeCat.ofHom (C.chartSimplex b)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply MicrobundleChartSimplex.extensionality
    · apply ContinuousMap.ext
      intro z
      exact TopCat.toSSetObjEquiv_naturality_apply f.unop s.val z
    · funext i
      change C.chart ((TopCat.of X).toSSetObjEquiv m ((TopCat.toSSet.obj (TopCat.of X)).map f s.val)
        (StdSimplex.single i))=C.chart ((TopCat.of X).toSSetObjEquiv n s.val (StdSimplex.single (f.unop i)))
      apply congrArg C.chart
      exact (TopCat.toSSetObjEquiv_naturality_apply f.unop s.val (StdSimplex.single i)).trans
        (congrArg ((TopCat.of X).toSSetObjEquiv n s.val) (StdSimplex.map_single i f.unop))

def MicrobundleMetricCover.classifying (b : TopologicalMicrobundle X E H) (C : MicrobundleMetricCover b) :
    (C.small b : SSet.{u}) ⟶ SSet.uliftFunctor.{u,0}.obj (germClassifyingSimplicialSet H) :=
  C.chartSection b ≫ microbundleChartNerve_classifying b

theorem MicrobundleMetricCover.chartSection_forget (b : TopologicalMicrobundle X E H) (C : MicrobundleMetricCover b) :
    C.chartSection b ≫ microbundleChartNerve_forget b = (C.small b).ι := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact (TopCat.toSSetObjEquiv (TopCat.of X) n).symm_apply_apply s.val

def MicrobundleMetricCover.homologyIso (b : TopologicalMicrobundle X E H) (C : MicrobundleMetricCover b) (n : ℕ) :
    (freeSimplicialComplex (C.small b)).homology n ≅ rationalHomology (TopCat.of X) n :=
  smallSingularSubcomplexHomologyIso (fun x => Metric.ball x C.radius) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩) n

def MicrobundleMetricCover.stableClassifying {d : ℕ} (b : TopologicalMicrobundle X E (Fin d→ℝ))
    (C : MicrobundleMetricCover b) : (C.small b : SSet.{u}) ⟶
      SSet.uliftFunctor.{u,0}.obj stableGermClassifyingSimplicialSet :=
  C.classifying b ≫ SSet.uliftFunctor.{u,0}.map (germClassifying_toStable d)

def MicrobundleMetricCover.stableClassifyingSingular {d : ℕ} (b : TopologicalMicrobundle X E (Fin d→ℝ))
    (C : MicrobundleMetricCover b) : (C.small b : SSet.{u}) ⟶ TopCat.toSSet.obj stableGermClassifyingSpace.{u} :=
  C.stableClassifying b ≫ sSetTopAdj.unit.app (SSet.uliftFunctor.{u,0}.obj stableGermClassifyingSimplicialSet)

def MicrobundleMetricCover.stableClassifyingHomology {d : ℕ} (b : TopologicalMicrobundle X E (Fin d→ℝ))
    (C : MicrobundleMetricCover b) (n : ℕ) : rationalHomology (TopCat.of X) n →ₗ[ℚ]
      rationalHomology stableGermClassifyingSpace.{u} n :=
  ((homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso
    (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace.{u})).symm).hom.hom.comp
    ((homologyMap (freeSimplicialComplexMap (C.stableClassifyingSingular b)) n).hom.comp
      ((C.homologyIso b n).inv.hom))

def MicrobundleMetricCover.pullbackStableCharacteristicClass {d : ℕ} (b : TopologicalMicrobundle X E (Fin d→ℝ))
    (C : MicrobundleMetricCover b) (n : ℕ) : rationalCohomology stableGermClassifyingSpace.{u} n →ₗ[ℚ]
      rationalCohomology (TopCat.of X) n := (C.stableClassifyingHomology b n).dualMap

def MicrobundleMetricCover.commonRefinement (b : TopologicalMicrobundle X E H)
    (C D : MicrobundleMetricCover b) : MicrobundleMetricCover b where
  radius := min C.radius D.radius
  radius_pos := lt_min C.radius_pos D.radius_pos
  chart := C.chart
  ball_mem x := (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))).trans
    (C.ball_mem x)

theorem MicrobundleMetricCover.small_mono (b : TopologicalMicrobundle X E H) (C D : MicrobundleMetricCover b)
    (h : C.radius ≤ D.radius) : C.small b ≤ D.small b := by
  intro n s hs
  obtain ⟨x,hx⟩ := hs
  exact ⟨x,hx.trans (Metric.ball_subset_ball h)⟩

theorem MicrobundleMetricCover.homologyIso_refine (b : TopologicalMicrobundle X E H) (C D : MicrobundleMetricCover b)
    (h : C.radius ≤ D.radius) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap (SSet.Subcomplex.homOfLE (C.small_mono b D h))) n ≫
      (D.homologyIso b n).hom=(C.homologyIso b n).hom :=
  smallSingularSubcomplexHomologyIso_natural _ _ _ _ _ _ (C.small_mono b D h) n

theorem MicrobundleMetricCover.stableClassifyingHomology_independent {d : ℕ}
    (b : TopologicalMicrobundle X E (Fin d→ℝ)) (C D : MicrobundleMetricCover b) (n : ℕ) :
    C.stableClassifyingHomology b n = D.stableClassifyingHomology b n := by
  let R := C.commonRefinement b D
  let hC := R.small_mono b C (min_le_left _ _)
  let hD := R.small_mono b D (min_le_right _ _)
  let iC := SSet.Subcomplex.homOfLE hC
  let iD := SSet.Subcomplex.homOfLE hD
  have hc : (R.homologyIso b n).hom =
      homologyMap (freeSimplicialComplexMap iC) n ≫ (C.homologyIso b n).hom :=
    (R.homologyIso_refine b C (min_le_left _ _) n).symm
  have hd : (R.homologyIso b n).hom =
      homologyMap (freeSimplicialComplexMap iD) n ≫ (D.homologyIso b n).hom :=
    (R.homologyIso_refine b D (min_le_right _ _) n).symm
  have hC' : (R.homologyIso b n).hom ≫ (C.homologyIso b n).inv =
      homologyMap (freeSimplicialComplexMap iC) n := by
    rw [hc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have hD' : (R.homologyIso b n).hom ≫ (D.homologyIso b n).inv =
      homologyMap (freeSimplicialComplexMap iD) n := by
    rw [hd,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  have he : (iC ≫ C.chartSection b) ≫ microbundleChartNerve_forget b =
      (iD ≫ D.chartSection b) ≫ microbundleChartNerve_forget b := by
    rw [Category.assoc,Category.assoc,C.chartSection_forget,D.chartSection_forget]
    rfl
  have hh := freeSimplicialHomologyMap_homotopy
    (microbundleChartNerve_homotopy (iC ≫ C.chartSection b) (iD ≫ D.chartSection b) he) n
  suffices heq : ModuleCat.ofHom (C.stableClassifyingHomology b n)=
      ModuleCat.ofHom (D.stableClassifyingHomology b n) from congrArg ModuleCat.Hom.hom heq
  apply (cancel_epi (R.homologyIso b n).hom).mp
  change (R.homologyIso b n).hom ≫ (C.homologyIso b n).inv ≫
    homologyMap (freeSimplicialComplexMap (C.stableClassifyingSingular b)) n ≫
    homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace.{u})).inv n =
    (R.homologyIso b n).hom ≫ (D.homologyIso b n).inv ≫
    homologyMap (freeSimplicialComplexMap (D.stableClassifyingSingular b)) n ≫
    homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace.{u})).inv n
  simp only [reassoc_of% hC',reassoc_of% hD']
  simp only [← Category.assoc]
  rw [←homologyMap_comp (freeSimplicialComplexMap iC) (freeSimplicialComplexMap (C.stableClassifyingSingular b)),
    ←homologyMap_comp (freeSimplicialComplexMap iD) (freeSimplicialComplexMap (D.stableClassifyingSingular b)),
    ←freeSimplicialComplexMap_comp_exact,←freeSimplicialComplexMap_comp_exact]
  let post : microbundleChartNerve b ⟶ TopCat.toSSet.obj stableGermClassifyingSpace.{u} :=
    microbundleChartNerve_classifying b ≫ SSet.uliftFunctor.{u,0}.map (germClassifying_toStable d) ≫
      sSetTopAdj.unit.app (SSet.uliftFunctor.{u,0}.obj stableGermClassifyingSimplicialSet)
  have heq (C' : MicrobundleMetricCover b) (i : (R.small b : SSet.{u}) ⟶ C'.small b) :
      i ≫ C'.stableClassifyingSingular b = (i ≫ C'.chartSection b) ≫ post := by
    change i ≫ ((C'.chartSection b ≫ microbundleChartNerve_classifying b) ≫
      SSet.uliftFunctor.{u,0}.map (germClassifying_toStable d)) ≫
      sSetTopAdj.unit.app (SSet.uliftFunctor.{u,0}.obj stableGermClassifyingSimplicialSet) = _
    unfold post
    simp only [Category.assoc]
  have hmap (C' : MicrobundleMetricCover b) (i : (R.small b : SSet.{u}) ⟶ C'.small b) :
      homologyMap (freeSimplicialComplexMap (i ≫ C'.stableClassifyingSingular b)) n =
      homologyMap (freeSimplicialComplexMap (i ≫ C'.chartSection b)) n ≫
        homologyMap (freeSimplicialComplexMap post) n := by
    calc
      _ = homologyMap (freeSimplicialComplexMap ((i ≫ C'.chartSection b) ≫ post)) n :=
        congrArg (fun k => homologyMap (freeSimplicialComplexMap k) n) (heq C' i)
      _ = homologyMap (freeSimplicialComplexMap (i ≫ C'.chartSection b) ≫ freeSimplicialComplexMap post) n :=
        congrArg (fun k => homologyMap k n) (freeSimplicialComplexMap_comp_exact (i ≫ C'.chartSection b) post)
      _ = _ := homologyMap_comp _ _ _
  rw [hmap C iC,hmap D iD,hh]

section IsomorphismNaturality

variable {X' : Type u} [MetricSpace X'] {E' : Type u} [TopologicalSpace E']
    {d : ℕ} {b : TopologicalMicrobundle X E (Fin d→ℝ)} {b' : TopologicalMicrobundle X' E' (Fin d→ℝ)}

theorem MicrobundleMetricCover.stableClassifyingHomology_natural_of_small
    (e : TopologicalMicrobundle.Isomorphism b' b) (C : MicrobundleMetricCover b)
    (D : MicrobundleMetricCover b')
    (h : ∀ x, e.base '' Metric.ball x D.radius ⊆ Metric.ball (e.base x) C.radius) (n : ℕ) :
    D.stableClassifyingHomology b' n =
      (C.stableClassifyingHomology b n).comp (rationalHomologyMap
        (TopCat.ofHom (⟨e.base,e.base.continuous⟩ : C(X',X))) n) := by
  let f : TopCat.of X' ⟶ TopCat.of X := TopCat.ofHom (⟨e.base,e.base.continuous⟩ : C(X',X))
  let i : (D.small b' : SSet.{u}) ⟶ C.small b :=
    smallSingularSubcomplex_map f (fun x => Metric.ball x D.radius) (fun x => Metric.ball x C.radius)
      (fun x => ⟨e.base x,h x⟩)
  have hf : i ≫ (C.small b).ι = (D.small b').ι ≫ TopCat.toSSet.map f := smallSingularSubcomplex_map_comp_ι _ _ _ _
  have hi : homologyMap (freeSimplicialComplexMap i) n ≫ (C.homologyIso b n).hom =
      (D.homologyIso b' n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) :=
    smallSingularSubcomplexHomologyIso_map f _ _ (fun _ => Metric.isOpen_ball)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self D.radius_pos⟩)
      (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self C.radius_pos⟩)
      (fun x => ⟨e.base x,h x⟩) n
  have hfiso : IsIso (TopCat.toSSet.map f) := by
    change IsIso (TopCat.toSSet.map (TopCat.isoOfHomeo (X:=TopCat.of X') (Y:=TopCat.of X) e.base).hom)
    infer_instance
  have hbase : (i ≫ C.chartSection b ≫ microbundleChartNerve_pullback e) ≫ microbundleChartNerve_forget b' =
      D.chartSection b' ≫ microbundleChartNerve_forget b' := by
    apply (cancel_mono (TopCat.toSSet.map f)).mp
    rw [D.chartSection_forget]
    calc
      _ = (i ≫ C.chartSection b) ≫ ((microbundleChartNerve_pullback e ≫ microbundleChartNerve_forget b') ≫
        TopCat.toSSet.map f) := by simp only [Category.assoc]
      _ = (i ≫ C.chartSection b) ≫ microbundleChartNerve_forget b :=
        congrArg (fun k => (i ≫ C.chartSection b) ≫ k) (microbundleChartNerve_pullback_forget e)
      _ = i ≫ (C.small b).ι := by rw [Category.assoc,C.chartSection_forget]
      _ = _ := hf
  let j := i ≫ C.chartSection b ≫ microbundleChartNerve_pullback e
  have hh := freeSimplicialHomologyMap_homotopy (microbundleChartNerve_homotopy j (D.chartSection b') hbase) n
  let post : microbundleChartNerve b' ⟶ TopCat.toSSet.obj stableGermClassifyingSpace.{u} :=
    microbundleChartNerve_classifying b' ≫ SSet.uliftFunctor.{u,0}.map (germClassifying_toStable d) ≫
      sSetTopAdj.unit.app (SSet.uliftFunctor.{u,0}.obj stableGermClassifyingSimplicialSet)
  have hd : D.stableClassifyingSingular b'=D.chartSection b' ≫ post := by
    unfold post MicrobundleMetricCover.stableClassifyingSingular MicrobundleMetricCover.stableClassifying
      MicrobundleMetricCover.classifying
    simp only [Category.assoc]
  have hc : i ≫ C.stableClassifyingSingular b=j ≫ post := by
    unfold j post MicrobundleMetricCover.stableClassifyingSingular MicrobundleMetricCover.stableClassifying
      MicrobundleMetricCover.classifying
    simp only [Category.assoc]
    rw [← Category.assoc (microbundleChartNerve_pullback e),microbundleChartNerve_pullback_classifying]
  have hmap (k : (D.small b' : SSet.{u}) ⟶ microbundleChartNerve b') :
      homologyMap (freeSimplicialComplexMap (k ≫ post)) n =
        homologyMap (freeSimplicialComplexMap k) n ≫ homologyMap (freeSimplicialComplexMap post) n := by
    rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  have hm : homologyMap (freeSimplicialComplexMap i) n ≫
      homologyMap (freeSimplicialComplexMap (C.stableClassifyingSingular b)) n =
      homologyMap (freeSimplicialComplexMap (D.stableClassifyingSingular b')) n := by
    rw [←homologyMap_comp,←freeSimplicialComplexMap_comp_exact,hc,hd,hmap,hmap,hh]
  suffices heq : ModuleCat.ofHom (D.stableClassifyingHomology b' n)=
      ModuleCat.ofHom ((C.stableClassifyingHomology b n).comp (rationalHomologyMap f n)) from
    congrArg ModuleCat.Hom.hom heq
  apply (cancel_epi (D.homologyIso b' n).hom).mp
  change (D.homologyIso b' n).hom ≫ (D.homologyIso b' n).inv ≫
    homologyMap (freeSimplicialComplexMap (D.stableClassifyingSingular b')) n ≫
    homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace.{u})).inv n =
    (D.homologyIso b' n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) ≫ (C.homologyIso b n).inv ≫
    homologyMap (freeSimplicialComplexMap (C.stableClassifyingSingular b)) n ≫
    homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace.{u})).inv n
  have hi' : (D.homologyIso b' n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) ≫
      (C.homologyIso b n).inv = homologyMap (freeSimplicialComplexMap i) n := by
    calc
      _ = (homologyMap (freeSimplicialComplexMap i) n ≫ (C.homologyIso b n).hom) ≫
        (C.homologyIso b n).inv := (Category.assoc _ _ _).symm.trans
          (congrArg (fun k => k ≫ (C.homologyIso b n).inv) hi.symm)
      _ = _ := by rw [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let kC := homologyMap (freeSimplicialComplexMap (C.stableClassifyingSingular b)) n
  let kD := homologyMap (freeSimplicialComplexMap (D.stableClassifyingSingular b')) n
  let postHom := homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj stableGermClassifyingSpace.{u})).inv n
  let I := homologyMap (freeSimplicialComplexMap i) n
  calc
    _ = kD ≫ postHom := Iso.hom_inv_id_assoc (D.homologyIso b' n) _
    _ = (I ≫ kC) ≫ postHom := congrArg (fun k => k ≫ postHom) hm.symm
    _ = I ≫ kC ≫ postHom := Category.assoc _ _ _
    _ = ((D.homologyIso b' n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) ≫
        (C.homologyIso b n).inv) ≫ kC ≫ postHom := congrArg (fun k => k ≫ kC ≫ postHom) hi'.symm
    _ = _ := by
      rw [Category.assoc]
      exact congrArg (fun k => (D.homologyIso b' n).hom ≫ k)
        (Category.assoc (ModuleCat.ofHom (rationalHomologyMap f n)) (C.homologyIso b n).inv (kC ≫ postHom))

theorem MicrobundleMetricCover.stableClassifyingHomology_natural
    [CompactSpace X'] (e : TopologicalMicrobundle.Isomorphism b' b) (C : MicrobundleMetricCover b)
    (D : MicrobundleMetricCover b') (n : ℕ) :
    D.stableClassifyingHomology b' n =
      (C.stableClassifyingHomology b n).comp (rationalHomologyMap
        (TopCat.ofHom (⟨e.base,e.base.continuous⟩ : C(X',X))) n) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.base.continuous) C.radius C.radius_pos
  let D' : MicrobundleMetricCover b' :=
    ⟨min δ D.radius,lt_min hδ D.radius_pos,D.chart,fun x =>
      (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))).trans (D.ball_mem x)⟩
  rw [D.stableClassifyingHomology_independent b' D' n]
  apply MicrobundleMetricCover.stableClassifyingHomology_natural_of_small e C D' _ n
  intro x y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact h (lt_of_lt_of_le hz (min_le_left _ _))

end IsomorphismNaturality

end MetricCover

end MicrobundleClassifyingMap

end ClassifyingSpace

namespace ClosedOrientedManifold

open CategoryTheory

def tangentClassifyingHomology {d : ℕ} (M : ClosedOrientedManifold.{u} d) (n : ℕ) :
    rationalHomology M.space n →ₗ[ℚ] rationalHomology stableGermClassifyingSpace.{u} n := by
  let : T2Space M.space := M.hausdorff
  let : CompactSpace M.space := M.compact
  let : SecondCountableTopology M.space := M.secondCountable
  letI : MetricSpace M.space := TopologicalSpace.metrizableSpaceMetric M.space
  let b := M.topologicalTangentMicrobundle
  exact (microbundleMetricCover b).stableClassifyingHomology b n

def tangentCharacteristicPullback {d : ℕ} (M : ClosedOrientedManifold.{u} d) (n : ℕ) :
    rationalCohomology stableGermClassifyingSpace.{u} n →ₗ[ℚ] rationalCohomology M.space n :=
  (M.tangentClassifyingHomology n).dualMap

theorem tangentClassifyingHomology_homeomorph {d : ℕ} (M M' : ClosedOrientedManifold.{u} d)
    (e : M'.space ≃ₜ M.space) (n : ℕ) :
    M'.tangentClassifyingHomology n =
      (M.tangentClassifyingHomology n).comp
        (rationalHomologyMap (TopCat.ofHom (⟨e,e.continuous⟩ : C(M'.space,M.space))) n) := by
  let : T2Space M.space := M.hausdorff
  let : CompactSpace M.space := M.compact
  let : SecondCountableTopology M.space := M.secondCountable
  let : MetricSpace M.space := TopologicalSpace.metrizableSpaceMetric M.space
  let : T2Space M'.space := M'.hausdorff
  let : CompactSpace M'.space := M'.compact
  let : SecondCountableTopology M'.space := M'.secondCountable
  let : MetricSpace M'.space := TopologicalSpace.metrizableSpaceMetric M'.space
  exact MicrobundleMetricCover.stableClassifyingHomology_natural
    (M.topologicalTangentMicrobundle_isomorphism M' e)
    (microbundleMetricCover M.topologicalTangentMicrobundle)
    (microbundleMetricCover M'.topologicalTangentMicrobundle) n

theorem tangentCharacteristicPullback_homeomorph {d : ℕ} (M M' : ClosedOrientedManifold.{u} d)
    (e : M'.space ≃ₜ M.space) (n : ℕ) :
    M'.tangentCharacteristicPullback n =
      (rationalCohomologyMap (TopCat.ofHom (⟨e,e.continuous⟩ : C(M'.space,M.space))) n).comp
        (M.tangentCharacteristicPullback n) := by
  unfold tangentCharacteristicPullback
  rw [tangentClassifyingHomology_homeomorph M M' e n]
  rfl

end ClosedOrientedManifold

end Novikov
