module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Novikov.SmoothCobordism.Gluing
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Bases

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (HandleSphere contMDiffAt_of_comp_isLocalDiffeomorphAt)

universe u v w

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

theorem contDiffOn_of_contMDiffOn_model {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {f : H → H'}
    {s : Set H} (hf : ContMDiffOn I J ∞ f s) :
    ContDiffOn ℝ ∞ (J ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := by
  rcases isEmpty_or_nonempty H with h | ⟨⟨x⟩⟩
  · rintro z ⟨_, y, _⟩
    exact (IsEmpty.false y).elim
  have h := (contMDiffOn_iff.1 hf).2 x (f x)
  refine h.mono fun z hz => ?_
  simpa using ⟨hz.2, hz.1⟩

theorem mem_contDiffGroupoid_of_contMDiffOn (f : OpenPartialHomeomorph H H)
    (hf : ContMDiffOn I I ∞ f f.source) (hf' : ContMDiffOn I I ∞ f.symm f.target) :
    f ∈ contDiffGroupoid ∞ I := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  exact ⟨contDiffOn_of_contMDiffOn_model hf, contDiffOn_of_contMDiffOn_model hf'⟩

end Model

structure ModelEmbedding {E₀ H₀ E H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I₀ : ModelWithCorners ℝ E₀ H₀) (I : ModelWithCorners ℝ E H)
    extends OpenPartialHomeomorph H₀ H where
  source_eq : toOpenPartialHomeomorph.source = univ
  smooth : ContMDiff I₀ I ∞ toOpenPartialHomeomorph
  smooth_symm : ContMDiffOn I I₀ ∞ toOpenPartialHomeomorph.symm toOpenPartialHomeomorph.target

instance {E₀ H₀ E H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E₀ H₀}
    {I : ModelWithCorners ℝ E H} : CoeFun (ModelEmbedding I₀ I) fun _ => H₀ → H :=
  ⟨fun κ => κ.toOpenPartialHomeomorph⟩

section Rechart

variable {E₀ H₀ E H : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I : ModelWithCorners ℝ E H}

def Recharted (_ : ModelEmbedding I₀ I) (N : Type u) : Type u := N

variable (κ : ModelEmbedding I₀ I) (N : Type u) [TopologicalSpace N]

instance : TopologicalSpace (Recharted κ N) := inferInstanceAs (TopologicalSpace N)

instance [T2Space N] : T2Space (Recharted κ N) := inferInstanceAs (T2Space N)

instance [SecondCountableTopology N] : SecondCountableTopology (Recharted κ N) :=
  inferInstanceAs (SecondCountableTopology N)

variable [ChartedSpace H₀ N]

def rechartedChart (c : OpenPartialHomeomorph N H₀) : OpenPartialHomeomorph (Recharted κ N) H :=
  (show OpenPartialHomeomorph (Recharted κ N) H₀ from c).trans κ.toOpenPartialHomeomorph

instance : ChartedSpace H (Recharted κ N) where
  atlas := rechartedChart κ N '' atlas H₀ N
  chartAt x := rechartedChart κ N (chartAt H₀ (show N from x))
  mem_chart_source x := ⟨mem_chart_source H₀ (show N from x), by
    change _ ∈ κ.source
    rw [κ.source_eq]
    exact mem_univ _⟩
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas H₀ (show N from x))

instance [IsManifold I₀ ∞ N] : IsManifold I ∞ (Recharted κ N) := by
  have key : ∀ c ∈ atlas H₀ N, ∀ c' ∈ atlas H₀ N,
      ContMDiffOn I I ∞ ((rechartedChart κ N c).symm.trans (rechartedChart κ N c'))
        ((rechartedChart κ N c).symm.trans (rechartedChart κ N c')).source := by
    intro c hc c' hc'
    have h₁ : ContMDiffOn I₀ I₀ ∞ (c.symm.trans c') (c.symm.trans c').source := by
      have ha : ContMDiffOn I₀ I₀ ∞ c' c'.source :=
        contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
      have hb : ContMDiffOn I₀ I₀ ∞ c.symm c.target :=
        contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
      exact ha.comp (hb.mono fun z hz => hz.1) fun z hz => hz.2
    set S := ((rechartedChart κ N c).symm.trans (rechartedChart κ N c')).source with hS
    have h₂ : ContMDiffOn I I₀ ∞ κ.symm S := κ.smooth_symm.mono fun z hz => hz.1.1
    exact κ.smooth.comp_contMDiffOn (h₁.comp h₂ fun z hz => ⟨hz.1.2, hz.2.1⟩)
  have : HasGroupoid (Recharted κ N) (contDiffGroupoid ∞ I) := ⟨by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine mem_contDiffGroupoid_of_contMDiffOn _ (key c hc c' hc') ?_
    exact key c' hc' c hc⟩
  exact IsManifold.mk' I ∞ (Recharted κ N)

def toRecharted (x : N) : Recharted κ N := x

def ofRecharted (x : Recharted κ N) : N := x

variable [IsManifold I₀ ∞ N]

theorem contMDiff_toRecharted : ContMDiff I₀ I ∞ (toRecharted κ N) := fun x => by
  set c := chartAt H₀ x with hc
  have hx : x ∈ c.source := mem_chart_source H₀ x
  have hκ : ∀ z : H₀, z ∈ κ.source := fun z => by
    rw [κ.source_eq]
    exact mem_univ _
  have h₁ : ContMDiffAt I₀ I₀ ∞ c x :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)).contMDiffAt
      (c.open_source.mem_nhds hx)
  have h₂ : ContMDiffAt I I ∞ (rechartedChart κ N c).symm (κ (c x)) := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (mem_image_of_mem _ (chart_mem_atlas H₀ x)))).contMDiffAt
      ((rechartedChart κ N c).open_target.mem_nhds ?_)
    refine ⟨κ.map_source (hκ _), ?_⟩
    change κ.symm (κ (c x)) ∈ c.target
    rw [κ.left_inv (hκ _)]
    exact c.map_source hx
  refine (h₂.comp x ((κ.smooth _).comp x h₁)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change y = c.symm (κ.symm (κ (c y)))
  rw [κ.left_inv (hκ _), c.left_inv hy]

theorem contMDiff_ofRecharted : ContMDiff I I₀ ∞ (ofRecharted κ N) := fun x => by
  set c := chartAt H₀ (ofRecharted κ N x) with hc
  have hx : ofRecharted κ N x ∈ c.source := mem_chart_source H₀ _
  have hκ : ∀ z : H₀, z ∈ κ.source := fun z => by
    rw [κ.source_eq]
    exact mem_univ _
  have hx' : x ∈ (rechartedChart κ N c).source := ⟨hx, hκ _⟩
  have h₁ : ContMDiffAt I I ∞ (rechartedChart κ N c) x :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (mem_image_of_mem _ (chart_mem_atlas H₀ (ofRecharted κ N x))))).contMDiffAt
      ((rechartedChart κ N c).open_source.mem_nhds hx')
  have h₂ : ContMDiffAt I I₀ ∞ κ.symm (rechartedChart κ N c x) :=
    κ.smooth_symm.contMDiffAt (κ.open_target.mem_nhds (κ.map_source (hκ _)))
  have h₃ : ContMDiffAt I₀ I₀ ∞ c.symm (κ.symm (rechartedChart κ N c x)) := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := I₀) (n := ∞) (ofRecharted κ N x))).contMDiffAt
      (c.open_target.mem_nhds ?_)
    change κ.symm (κ (c (ofRecharted κ N x))) ∈ c.target
    rw [κ.left_inv (hκ _)]
    exact c.map_source hx
  refine (h₃.comp x (h₂.comp x h₁)).congr_of_eventuallyEq ?_
  filter_upwards [(rechartedChart κ N c).open_source.mem_nhds hx'] with y hy
  change ofRecharted κ N y = c.symm (κ.symm (κ (c (ofRecharted κ N y))))
  rw [κ.left_inv (hκ _)]
  exact (c.left_inv hy.1).symm

end Rechart

section Glue

variable {A : Type u} {B : Type v} (R : A → B → Prop)

structure IsPartialMatching : Prop where
  right_unique : ∀ {a b b'}, R a b → R a b' → b = b'
  left_unique : ∀ {a a' b}, R a b → R a' b → a = a'

def GlueRel : A ⊕ B → A ⊕ B → Prop
  | .inl a, .inl a' => a = a'
  | .inr b, .inr b' => b = b'
  | .inl a, .inr b => R a b
  | .inr b, .inl a => R a b

variable {R}

def glueSetoid (h : IsPartialMatching R) : Setoid (A ⊕ B) where
  r := GlueRel R
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} => ?_, fun {x y z} => ?_⟩
    · cases x <;> exact rfl
    · cases x <;> cases y <;> simp only [GlueRel] <;> intro hxy
      exacts [hxy.symm, hxy, hxy, hxy.symm]
    · cases x <;> cases y <;> cases z <;> simp only [GlueRel] <;> intro hxy hyz
      · exact hxy.trans hyz
      · exact hxy ▸ hyz
      · exact h.left_unique hxy hyz
      · exact hyz ▸ hxy
      · exact hyz ▸ hxy
      · exact h.right_unique hxy hyz
      · exact hxy ▸ hyz
      · exact hxy.trans hyz

abbrev Glued (h : IsPartialMatching R) : Type max u v := Quotient (glueSetoid h)

variable (h : IsPartialMatching R)

def glueInl (a : A) : Glued h := Quotient.mk (glueSetoid h) (.inl a)

def glueInr (b : B) : Glued h := Quotient.mk (glueSetoid h) (.inr b)

theorem glueInl_injective : Injective (glueInl h) := fun _ _ e => Quotient.exact e

theorem glueInr_injective : Injective (glueInr h) := fun _ _ e => Quotient.exact e

theorem glueInl_eq_glueInr {a : A} {b : B} : glueInl h a = glueInr h b ↔ R a b :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound (s := glueSetoid h) e⟩

theorem range_glueInl_union_range_glueInr : range (glueInl h) ∪ range (glueInr h) = univ := by
  refine eq_univ_of_forall fun x => ?_
  induction x using Quotient.inductionOn with
  | h y => cases y with
    | inl a => exact Or.inl ⟨a, rfl⟩
    | inr b => exact Or.inr ⟨b, rfl⟩

variable [TopologicalSpace A] [TopologicalSpace B]

variable (R) in
structure IsOpenMatching : Prop extends IsPartialMatching R where
  extendLeft : ∀ a b, R a b → ∃ g : A → B, ContinuousAt g a ∧ ∀ᶠ a' in 𝓝 a, R a' (g a')
  extendRight : ∀ a b, R a b → ∃ g : B → A, ContinuousAt g b ∧ ∀ᶠ b' in 𝓝 b, R (g b') b'

theorem continuous_glueInl : Continuous (glueInl h) :=
  continuous_quotient_mk'.comp continuous_inl

theorem continuous_glueInr : Continuous (glueInr h) :=
  continuous_quotient_mk'.comp continuous_inr

theorem isOpenMap_glueInl (ho : IsOpenMatching R) : IsOpenMap (glueInl h) := fun W hW => by
  change IsOpen (Quotient.mk (glueSetoid h) ⁻¹' (glueInl h '' W))
  refine isOpen_sum_iff.2 ⟨?_, ?_⟩
  · convert hW using 1
    exact (glueInl_injective h).preimage_image W
  · refine isOpen_iff_mem_nhds.2 fun b ⟨a, ha, e⟩ => ?_
    have hab : R a b := (glueInl_eq_glueInr h).1 e
    obtain ⟨g, hg, hR⟩ := ho.extendRight a b hab
    have hgb : g b = a := h.left_unique hR.self_of_nhds hab
    filter_upwards [hR, hg.preimage_mem_nhds (hgb ▸ hW.mem_nhds ha)] with b' h₁ h₂
    exact ⟨g b', h₂, (glueInl_eq_glueInr h).2 h₁⟩

theorem isOpenMap_glueInr (ho : IsOpenMatching R) : IsOpenMap (glueInr h) := fun W hW => by
  change IsOpen (Quotient.mk (glueSetoid h) ⁻¹' (glueInr h '' W))
  refine isOpen_sum_iff.2 ⟨?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun a ⟨b, hb, e⟩ => ?_
    have hab : R a b := (glueInl_eq_glueInr h).1 e.symm
    obtain ⟨g, hg, hR⟩ := ho.extendLeft a b hab
    have hga : g a = b := h.right_unique hR.self_of_nhds hab
    filter_upwards [hR, hg.preimage_mem_nhds (hga ▸ hW.mem_nhds hb)] with a' h₁ h₂
    exact ⟨g a', h₂, ((glueInl_eq_glueInr h).2 h₁).symm⟩
  · convert hW using 1
    exact (glueInr_injective h).preimage_image W

theorem isOpenEmbedding_glueInl (ho : IsOpenMatching R) : IsOpenEmbedding (glueInl h) :=
  .of_continuous_injective_isOpenMap (continuous_glueInl h) (glueInl_injective h)
    (isOpenMap_glueInl h ho)

theorem isOpenEmbedding_glueInr (ho : IsOpenMatching R) : IsOpenEmbedding (glueInr h) :=
  .of_continuous_injective_isOpenMap (continuous_glueInr h) (glueInr_injective h)
    (isOpenMap_glueInr h ho)

theorem t2Space_glued [T2Space A] [T2Space B] (ho : IsOpenMatching R)
    (hc : IsClosed {p : A × B | R p.1 p.2}) : T2Space (Glued h) := by
  have hl := isOpenEmbedding_glueInl h ho
  have hr := isOpenEmbedding_glueInr h ho
  have mixed : ∀ a b, glueInl h a ≠ glueInr h b → ∃ U V : Set (Glued h), IsOpen U ∧ IsOpen V ∧
      glueInl h a ∈ U ∧ glueInr h b ∈ V ∧ Disjoint U V := by
    intro a b hab
    have hab' : (a, b) ∈ {p : A × B | R p.1 p.2}ᶜ := fun e => hab ((glueInl_eq_glueInr h).2 e)
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := isOpen_prod_iff.1 hc.isOpen_compl a b hab'
    refine ⟨glueInl h '' U, glueInr h '' V, hl.isOpenMap U hU, hr.isOpenMap V hV,
      mem_image_of_mem _ haU, mem_image_of_mem _ hbV, disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact hUV (mk_mem_prod hx hy) ((glueInl_eq_glueInr h).1 e.symm)
  refine ⟨fun x y hxy => ?_⟩
  have hx : x ∈ range (glueInl h) ∪ range (glueInr h) :=
    range_glueInl_union_range_glueInr h ▸ mem_univ x
  have hy : y ∈ range (glueInl h) ∪ range (glueInr h) :=
    range_glueInl_union_range_glueInr h ▸ mem_univ y
  rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases hy with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · obtain ⟨U, V, hU, hV, ha, ha', hUV⟩ := t2_separation (fun e : a = a' => hxy (e ▸ rfl))
    exact ⟨_, _, hl.isOpenMap U hU, hl.isOpenMap V hV, mem_image_of_mem _ ha,
      mem_image_of_mem _ ha', (disjoint_image_iff (glueInl_injective h)).2 hUV⟩
  · exact mixed a b' hxy
  · obtain ⟨U, V, hU, hV, h₁, h₂, hUV⟩ := mixed a' b hxy.symm
    exact ⟨V, U, hV, hU, h₂, h₁, hUV.symm⟩
  · obtain ⟨U, V, hU, hV, hb, hb', hUV⟩ := t2_separation (fun e : b = b' => hxy (e ▸ rfl))
    exact ⟨_, _, hr.isOpenMap U hU, hr.isOpenMap V hV, mem_image_of_mem _ hb,
      mem_image_of_mem _ hb', (disjoint_image_iff (glueInr_injective h)).2 hUV⟩

theorem secondCountableTopology_glued [SecondCountableTopology A] [SecondCountableTopology B]
    (ho : IsOpenMatching R) : SecondCountableTopology (Glued h) := by
  have hq : IsOpenMap (Quotient.mk (glueSetoid h)) := fun W hW => by
    have e : Quotient.mk (glueSetoid h) '' W =
        glueInl h '' (Sum.inl ⁻¹' W) ∪ glueInr h '' (Sum.inr ⁻¹' W) := by
      ext x
      constructor
      · rintro ⟨a | b, hy, rfl⟩
        exacts [Or.inl ⟨a, hy, rfl⟩, Or.inr ⟨b, hy, rfl⟩]
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        exacts [⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩]
    rw [e]
    exact (isOpenMap_glueInl h ho _ (hW.preimage continuous_inl)).union
      (isOpenMap_glueInr h ho _ (hW.preimage continuous_inr))
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    ⟨Quotient.mk_surjective, continuous_quotient_mk', hq⟩

theorem compactSpace_glued {K : Set A} {L : Set B} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : univ ⊆ glueInl h '' K ∪ glueInr h '' L) : CompactSpace (Glued h) :=
  ⟨((hK.image (continuous_glueInl h)).union (hL.image (continuous_glueInr h))).of_isClosed_subset
    isClosed_univ hKL⟩

end Glue

section Atlas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X]
  {P : Type u} {Q : Type v} [TopologicalSpace P] [TopologicalSpace Q] [ChartedSpace H P] [ChartedSpace H Q]
  [IsManifold I ∞ P] [IsManifold I ∞ Q]

variable (I) in
def SmoothlyOverlaps (j : P → X) (j' : Q → X) : Prop :=
  ∀ x y, j x = j' y → ∃ g : P → Q, ContMDiffAt I I ∞ g x ∧ ∀ᶠ x' in 𝓝 x, j' (g x') = j x'

omit [TopologicalSpace X] [IsManifold I ∞ P] in
theorem smoothlyOverlaps_self (j : P → X) : SmoothlyOverlaps I j j :=
  fun _ _ _ => ⟨id, contMDiffAt_id, Eventually.of_forall fun _ => rfl⟩

def pushChart {j : P → X} (hj : IsOpenEmbedding j) [Nonempty P] (c : OpenPartialHomeomorph P H) :
    OpenPartialHomeomorph X H :=
  (hj.toOpenPartialHomeomorph j).symm.trans c

theorem contMDiffOn_pushChart_transition {j : P → X} {j' : Q → X} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') [Nonempty P] [Nonempty Q] (ho : SmoothlyOverlaps I j j')
    {c : OpenPartialHomeomorph P H} (hc : c ∈ atlas H P) {c' : OpenPartialHomeomorph Q H}
    (hc' : c' ∈ atlas H Q) :
    ContMDiffOn I I ∞ ((pushChart hj c).symm.trans (pushChart hj' c'))
      ((pushChart hj c).symm.trans (pushChart hj' c')).source := by
  intro z hz
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hz₁ : z ∈ c.target := hz.1.1
  have hz₂ : j (c.symm z) ∈ range j' := by
    have := hz.2.1
    change j (c.symm z) ∈ (hj'.toOpenPartialHomeomorph j').target at this
    rwa [hj'.toOpenPartialHomeomorph_target] at this
  obtain ⟨y, hy⟩ := hz₂
  have hinv : (hj'.toOpenPartialHomeomorph j').symm (j (c.symm z)) = y := by
    rw [← hy]
    exact hj'.toOpenPartialHomeomorph_left_inv j'
  have hy' : y ∈ c'.source := by
    have := hz.2.2
    change (hj'.toOpenPartialHomeomorph j').symm (j (c.symm z)) ∈ c'.source at this
    rwa [hinv] at this
  obtain ⟨g, hg, hgj⟩ := ho (c.symm z) y hy.symm
  have hgy : g (c.symm z) = y := hj'.injective (hgj.self_of_nhds.trans hy.symm)
  have h₁ : ContMDiffAt I I ∞ c.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (c.open_target.mem_nhds hz₁)
  have h₂ : ContMDiffAt I I ∞ c' (g (c.symm z)) :=
    hgy.symm ▸ (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')).contMDiffAt
      (c'.open_source.mem_nhds hy')
  refine (h₂.comp z (hg.comp z h₁)).congr_of_eventuallyEq ?_
  filter_upwards [h₁.continuousAt.preimage_mem_nhds hgj] with w hw
  change c' ((hj'.toOpenPartialHomeomorph j').symm (j (c.symm w))) = c' (g (c.symm w))
  rw [← show j' (g (c.symm w)) = j (c.symm w) from hw]
  exact congrArg c' (hj'.toOpenPartialHomeomorph_left_inv j')

theorem isLocalDiffeomorph_of_pushChart [ChartedSpace H X] [IsManifold I ∞ X] {i : P → X}
    (hi : IsOpenEmbedding i)
    (hmem : ∀ [Nonempty P], ∀ c ∈ atlas H P, pushChart hi c ∈ atlas H X) :
    IsLocalDiffeomorph I I ∞ i := by
  intro y
  have : Nonempty P := ⟨y⟩
  set c := chartAt H y with hc
  have hy : y ∈ c.source := mem_chart_source H y
  have hd : pushChart hi c ∈ IsManifold.maximalAtlas I ∞ X :=
    IsManifold.subset_maximalAtlas (hmem c (chart_mem_atlas H y))
  have happ : ∀ z, pushChart hi c (i z) = c z := fun z =>
    congrArg c (hi.toOpenPartialHomeomorph_left_inv i)
  have hsrc : ∀ z ∈ c.source, i z ∈ (pushChart hi c).source := fun z hz => by
    refine ⟨?_, ?_⟩
    · change i z ∈ (hi.toOpenPartialHomeomorph i).target
      rw [hi.toOpenPartialHomeomorph_target]
      exact mem_range_self _
    · change (hi.toOpenPartialHomeomorph i).symm (i z) ∈ c.source
      rwa [hi.toOpenPartialHomeomorph_left_inv]
  have hcsm : c ∈ IsManifold.maximalAtlas I ∞ P := IsManifold.chart_mem_maximalAtlas y
  have fwd : ContMDiffOn I I ∞ i c.source := by
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hd).comp
      (contMDiffOn_of_mem_maximalAtlas hcsm) fun z hz => ?_).congr fun z hz => ?_
    · change c z ∈ (pushChart hi c).target
      rw [← happ]
      exact (pushChart hi c).map_source (hsrc z hz)
    · change i z = (pushChart hi c).symm (c z)
      rw [← happ, (pushChart hi c).left_inv (hsrc z hz)]
  have bwd : ContMDiffOn I I ∞ (hi.toOpenPartialHomeomorph i).symm (i '' c.source) := by
    refine ((contMDiffOn_symm_of_mem_maximalAtlas hcsm).comp
      ((contMDiffOn_of_mem_maximalAtlas hd).mono fun w hw => ?_) fun w hw => ?_).congr
      fun w hw => ?_
    · obtain ⟨z, hz, rfl⟩ := hw
      exact hsrc z hz
    · obtain ⟨z, hz, rfl⟩ := hw
      change pushChart hi c (i z) ∈ c.target
      rw [happ]
      exact c.map_source hz
    · obtain ⟨z, hz, rfl⟩ := hw
      change (hi.toOpenPartialHomeomorph i).symm (i z) = c.symm (pushChart hi c (i z))
      rw [happ, c.left_inv hz, hi.toOpenPartialHomeomorph_left_inv]
  let Φ : PartialDiffeomorph I I P X ∞ := {
    toFun := i
    invFun := (hi.toOpenPartialHomeomorph i).symm
    source := c.source
    target := i '' c.source
    map_source' := fun z hz => mem_image_of_mem _ hz
    map_target' := fun w ⟨z, hz, e⟩ => by
      rw [← e, hi.toOpenPartialHomeomorph_left_inv]
      exact hz
    left_inv' := fun z _ => hi.toOpenPartialHomeomorph_left_inv i
    right_inv' := fun w ⟨z, _, e⟩ => by
      rw [← e, hi.toOpenPartialHomeomorph_left_inv]
    open_source := c.open_source
    open_target := hi.isOpenMap _ c.open_source
    contMDiffOn_toFun := fwd
    contMDiffOn_invFun := bwd }
  exact Φ.isLocalDiffeomorphAt I I ∞ hy

theorem exists_isManifold_of_two {j : P → X} {j' : Q → X} (hj : IsOpenEmbedding j)
    (hj' : IsOpenEmbedding j') (hcover : range j ∪ range j' = univ)
    (h : SmoothlyOverlaps I j j') (h' : SmoothlyOverlaps I j' j) :
    ∃ (_ : ChartedSpace H X) (_ : IsManifold I ∞ X),
      IsLocalDiffeomorph I I ∞ j ∧ IsLocalDiffeomorph I I ∞ j' := by
  set A₁ : Set (OpenPartialHomeomorph X H) :=
    {e | ∃ (_ : Nonempty P) (c : OpenPartialHomeomorph P H), c ∈ atlas H P ∧ e = pushChart hj c}
    with hA₁
  set A₂ : Set (OpenPartialHomeomorph X H) :=
    {e | ∃ (_ : Nonempty Q) (c : OpenPartialHomeomorph Q H), c ∈ atlas H Q ∧ e = pushChart hj' c}
    with hA₂
  have mem₁ : ∀ x : P, haveI : Nonempty P := ⟨x⟩
      j x ∈ (pushChart hj (chartAt H x)).source := fun x => by
    have : Nonempty P := ⟨x⟩
    refine ⟨?_, ?_⟩
    · change j x ∈ (hj.toOpenPartialHomeomorph j).target
      rw [hj.toOpenPartialHomeomorph_target]
      exact mem_range_self _
    · change (hj.toOpenPartialHomeomorph j).symm (j x) ∈ (chartAt H x).source
      rw [hj.toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source H x
  have mem₂ : ∀ x : Q, haveI : Nonempty Q := ⟨x⟩
      j' x ∈ (pushChart hj' (chartAt H x)).source := fun x => by
    have : Nonempty Q := ⟨x⟩
    refine ⟨?_, ?_⟩
    · change j' x ∈ (hj'.toOpenPartialHomeomorph j').target
      rw [hj'.toOpenPartialHomeomorph_target]
      exact mem_range_self _
    · change (hj'.toOpenPartialHomeomorph j').symm (j' x) ∈ (chartAt H x).source
      rw [hj'.toOpenPartialHomeomorph_left_inv]
      exact mem_chart_source H x
  have hex : ∀ x : X, ∃ e ∈ A₁ ∪ A₂, x ∈ e.source := fun x => by
    have hx : x ∈ range j ∪ range j' := hcover ▸ mem_univ x
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨_, Or.inl ⟨⟨y⟩, _, chart_mem_atlas H y, rfl⟩, mem₁ y⟩
    · exact ⟨_, Or.inr ⟨⟨y⟩, _, chart_mem_atlas H y, rfl⟩, mem₂ y⟩
  choose e he hxe using hex
  let cs : ChartedSpace H X :=
    { atlas := A₁ ∪ A₂
      chartAt := e
      mem_chart_source := hxe
      chart_mem_atlas := he }
  have trans : ∀ a ∈ A₁ ∪ A₂, ∀ b ∈ A₁ ∪ A₂,
      ContMDiffOn I I ∞ (a.symm.trans b) (a.symm.trans b).source := by
    rintro _ (⟨_, c, hc, rfl⟩ | ⟨_, c, hc, rfl⟩) _ (⟨_, d, hd, rfl⟩ | ⟨_, d, hd, rfl⟩)
    · exact contMDiffOn_pushChart_transition hj hj (smoothlyOverlaps_self j) hc hd
    · exact contMDiffOn_pushChart_transition hj hj' h hc hd
    · exact contMDiffOn_pushChart_transition hj' hj h' hc hd
    · exact contMDiffOn_pushChart_transition hj' hj' (smoothlyOverlaps_self j') hc hd
  have : HasGroupoid X (contDiffGroupoid ∞ I) := ⟨fun {a b} ha hb =>
    mem_contDiffGroupoid_of_contMDiffOn _ (trans a ha b hb) (trans b hb a ha)⟩
  have hX : IsManifold I ∞ X := IsManifold.mk' I ∞ X
  exact ⟨cs, hX,
    isLocalDiffeomorph_of_pushChart hj fun c hc => Or.inl ⟨inferInstance, c, hc, rfl⟩,
    isLocalDiffeomorph_of_pushChart hj' fun c hc => Or.inr ⟨inferInstance, c, hc, rfl⟩⟩

end Atlas

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem mem_maximalAtlas_of_contMDiffOn (e : OpenPartialHomeomorph M H)
    (h : ContMDiffOn I I ∞ e e.source) (h' : ContMDiffOn I I ∞ e.symm e.target) :
    e ∈ IsManifold.maximalAtlas I ∞ M := by
  refine mem_maximalAtlas_iff.2 fun e' he' => ?_
  have hc : ContMDiffOn I I ∞ e' e'.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he')
  have hc' : ContMDiffOn I I ∞ e'.symm e'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he')
  have h₁ : ContMDiffOn I I ∞ (e.symm.trans e') (e.symm.trans e').source :=
    hc.comp (h'.mono fun z hz => hz.1) fun z hz => hz.2
  have h₂ : ContMDiffOn I I ∞ (e'.symm.trans e) (e'.symm.trans e).source :=
    h.comp (hc'.mono fun z hz => hz.1) fun z hz => hz.2
  exact ⟨mem_contDiffGroupoid_of_contMDiffOn _ h₁ h₂,
    mem_contDiffGroupoid_of_contMDiffOn _ h₂ h₁⟩

variable {M' : Type v} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

omit [IsManifold I ∞ M] in
theorem pushChart_mem_maximalAtlas {j : M → M'} (hj : IsOpenEmbedding j)
    (hd : IsLocalDiffeomorph I I ∞ j) [Nonempty M] {c : OpenPartialHomeomorph M H}
    (hc : c ∈ IsManifold.maximalAtlas I ∞ M) :
    pushChart hj c ∈ IsManifold.maximalAtlas I ∞ M' := by
  set g := hj.toOpenPartialHomeomorph j with hg
  have hinv : ContMDiffOn I I ∞ g.symm g.target := by
    intro y hy
    rw [hg, hj.toOpenPartialHomeomorph_target] at hy
    obtain ⟨x, rfl⟩ := hy
    refine (contMDiffAt_of_comp_isLocalDiffeomorphAt (hd x) ?_).contMDiffWithinAt
    rw [show g.symm ∘ j = id from funext fun z => hj.toOpenPartialHomeomorph_left_inv j]
    exact contMDiffAt_id
  refine mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp (hinv.mono fun z hz => hz.1) fun z hz => hz.2
  · exact hd.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun z hz => hz.1)

omit [ChartedSpace H M] [ChartedSpace H M'] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
theorem pushChart_apply {j : M → M'} (hj : IsOpenEmbedding j) [Nonempty M]
    (c : OpenPartialHomeomorph M H) (x : M) : pushChart hj c (j x) = c x :=
  congrArg c (hj.toOpenPartialHomeomorph_left_inv j)

omit [ChartedSpace H M] [ChartedSpace H M'] [IsManifold I ∞ M] [IsManifold I ∞ M'] in
theorem mem_pushChart_source {j : M → M'} (hj : IsOpenEmbedding j) [Nonempty M]
    {c : OpenPartialHomeomorph M H} {x : M} (hx : x ∈ c.source) :
    j x ∈ (pushChart hj c).source := by
  refine ⟨?_, ?_⟩
  · change j x ∈ (hj.toOpenPartialHomeomorph j).target
    rw [hj.toOpenPartialHomeomorph_target]
    exact mem_range_self _
  · change (hj.toOpenPartialHomeomorph j).symm (j x) ∈ c.source
    rwa [hj.toOpenPartialHomeomorph_left_inv]

end Smooth

section SmoothGlue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
  [ChartedSpace H A] [ChartedSpace H B] [IsManifold I ∞ A] [IsManifold I ∞ B]

structure IsSmoothMatching (R : A → B → Prop) : Prop extends IsPartialMatching R where
  isClosed : IsClosed {p : A × B | R p.1 p.2}
  extendLeft : ∀ a b, R a b → ∃ g : A → B, ContMDiffAt I I ∞ g a ∧ ∀ᶠ a' in 𝓝 a, R a' (g a')
  extendRight : ∀ a b, R a b → ∃ g : B → A, ContMDiffAt I I ∞ g b ∧ ∀ᶠ b' in 𝓝 b, R (g b') b'

variable {I} {R : A → B → Prop}

omit [IsManifold I ∞ A] [IsManifold I ∞ B] in
theorem IsSmoothMatching.isOpenMatching (h : IsSmoothMatching I R) : IsOpenMatching R where
  toIsPartialMatching := h.toIsPartialMatching
  extendLeft a b hab :=
    let ⟨g, hg, hR⟩ := h.extendLeft a b hab
    ⟨g, hg.continuousAt, hR⟩
  extendRight a b hab :=
    let ⟨g, hg, hR⟩ := h.extendRight a b hab
    ⟨g, hg.continuousAt, hR⟩

theorem exists_isManifold_glued (h : IsSmoothMatching I R) :
    ∃ (_ : ChartedSpace H (Glued h.toIsPartialMatching))
      (_ : IsManifold I ∞ (Glued h.toIsPartialMatching)),
      IsLocalDiffeomorph I I ∞ (glueInl h.toIsPartialMatching) ∧
        IsLocalDiffeomorph I I ∞ (glueInr h.toIsPartialMatching) := by
  refine exists_isManifold_of_two (isOpenEmbedding_glueInl _ h.isOpenMatching)
    (isOpenEmbedding_glueInr _ h.isOpenMatching) (range_glueInl_union_range_glueInr _) ?_ ?_
  · intro a b e
    obtain ⟨g, hg, hR⟩ := h.extendLeft a b ((glueInl_eq_glueInr _).1 e)
    exact ⟨g, hg, hR.mono fun a' ha' => ((glueInl_eq_glueInr _).2 ha').symm⟩
  · intro b a e
    obtain ⟨g, hg, hR⟩ := h.extendRight a b ((glueInl_eq_glueInr _).1 e.symm)
    exact ⟨g, hg, hR.mono fun b' hb' => (glueInl_eq_glueInr _).2 hb'⟩

end SmoothGlue

section Codomain

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]

theorem contMDiffAt_of_model {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {f : Y → H} {y : Y}
    (h : ContMDiffAt J 𝓘(ℝ, E) ∞ (fun z => I (f z)) y) : ContMDiffAt J I ∞ f y := by
  have h₁ : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ I.symm (range I) (I (f y)) :=
    I.contMDiffOn_symm _ (mem_range_self _)
  have h₂ := h₁.comp y (h.contMDiffWithinAt (s := univ)) fun z _ => mem_range_self _
  rw [contMDiffWithinAt_univ] at h₂
  exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun z => (I.left_inv (f z)).symm)

theorem contMDiffAt_interval {f : Y → unitInterval} {y : Y}
    (h : ContMDiffAt J 𝓘(ℝ) ∞ (fun z => (f z : ℝ)) y) : ContMDiffAt J (𝓡∂ 1) ∞ f y := by
  have h₁ : ContMDiffWithinAt 𝓘(ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc (0 : ℝ) 1)
      (f y : ℝ) := contMDiffOn_projIcc _ (f y).2
  have h₂ := h₁.comp y (h.contMDiffWithinAt (s := univ)) fun z _ => (f z).2
  rw [contMDiffWithinAt_univ] at h₂
  exact h₂.congr_of_eventuallyEq (Eventually.of_forall fun z => (projIcc_val zero_le_one (f z)).symm)

def liftTo {X : Type*} [TopologicalSpace X] (U : Opens X) (x₀ : U) (f : Y → X)
    [∀ y, Decidable (f y ∈ U)] (y : Y) : U :=
  if h : f y ∈ U then ⟨f y, h⟩ else x₀

theorem eventually_liftTo {X : Type*} [TopologicalSpace X] (U : Opens X) (x₀ : U) {f : Y → X}
    [∀ y, Decidable (f y ∈ U)] {y : Y} (hf : ContinuousAt f y) (h : f y ∈ U) :
    ∀ᶠ z in 𝓝 y, (liftTo U x₀ f z : X) = f z := by
  filter_upwards [hf.preimage_mem_nhds (U.isOpen.mem_nhds h)] with z hz
  rw [liftTo, dite_eq_left (show f z ∈ U from hz)]

theorem contMDiffAt_liftTo {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (U : Opens X) (x₀ : U) {f : Y → X} [∀ y, Decidable (f y ∈ U)] {y : Y}
    (hf : ContMDiffAt J I ∞ f y) (h : f y ∈ U) : ContMDiffAt J I ∞ (liftTo U x₀ f) y :=
  (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
    (hf.congr_of_eventuallyEq (eventually_liftTo U x₀ hf.continuousAt h))

end Codomain

section Normalize

variable {p : ℕ}

def normalizeTo (s₀ : HandleSphere p) (x : EuclideanSpace ℝ (Fin p)) : HandleSphere p :=
  if h : x = 0 then s₀ else
    ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem norm_smul_normalizeTo (s₀ : HandleSphere p) (x : EuclideanSpace ℝ (Fin p)) :
    ‖x‖ • (normalizeTo s₀ x : EuclideanSpace ℝ (Fin p)) = x := by
  unfold normalizeTo
  split_ifs with h
  · rw [h, norm_zero, zero_smul]
  · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h) x

theorem norm_coe_handleSphere (s : HandleSphere p) : ‖(s : EuclideanSpace ℝ (Fin p))‖ = 1 :=
  mem_sphere_zero_iff_norm.1 s.2

theorem eq_of_smul_handleSphere {r r' : ℝ} {s s' : HandleSphere p} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : r • (s : EuclideanSpace ℝ (Fin p)) = r' • (s' : EuclideanSpace ℝ (Fin p))) :
    r = r' := by
  have := congrArg norm h
  rwa [norm_smul, norm_smul, norm_coe_handleSphere, norm_coe_handleSphere, mul_one, mul_one,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg hr'] at this

theorem normalizeTo_smul (s₀ s : HandleSphere p) {r : ℝ} (hr : 0 < r) :
    normalizeTo s₀ (r • (s : EuclideanSpace ℝ (Fin p))) = s := by
  have hn : ‖r • (s : EuclideanSpace ℝ (Fin p))‖ = r := by
    rw [norm_smul, norm_coe_handleSphere, mul_one, Real.norm_of_nonneg hr.le]
  have h := norm_smul_normalizeTo s₀ (r • (s : EuclideanSpace ℝ (Fin p)))
  rw [hn] at h
  exact Subtype.ext (smul_right_injective _ hr.ne' h)

theorem contMDiffAt_normalizeTo (s₀ : HandleSphere p) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ≠ 0) : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) (𝓡 (p - 1)) ∞
      (normalizeTo s₀) x := by
  cases p with
  | zero => exact isEmptyElim s₀
  | succ n =>
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
    let f : U → EuclideanSpace ℝ (Fin (n + 1)) := fun y => ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ •
      (y : EuclideanSpace ℝ (Fin (n + 1)))
    have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ f := fun y => by
      have h : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖z‖⁻¹ • z) y.1 :=
        ((contDiffAt_norm ℝ y.2).inv (norm_ne_zero_iff.2 y.2)).smul contDiffAt_id
      exact h.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt
    have hfs : ∀ y, f y ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2)]
    have hs := hf.codRestrict_sphere (n := n) hfs
    have h : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) ∞
        (fun y : U => normalizeTo (p := n + 1) s₀ y) ⟨x, hx⟩ := by
      refine hs.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact dite_eq_right (show (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 from y.2)
    exact contMDiffAt_subtype_iff.1 h

end Normalize

end Novikov.WallSurgery.Normal
