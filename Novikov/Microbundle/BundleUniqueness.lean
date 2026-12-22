module

public import Novikov.Microbundle.Kister
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

open Set Topology Function

namespace Novikov.TopologicalMicrobundle

universe u v

variable {n : ℕ} {B : Type u} {E : Type v} [TopologicalSpace B] [TopologicalSpace E]
    (b : TopologicalMicrobundle B E (Fin n → ℝ))

structure IsBundleChart (T : Set E) (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E) :
    Prop where
  source_eq : φ.source = V ×ˢ univ
  target_eq : φ.target = T ∩ b.projection ⁻¹' V
  projection_eq : ∀ z ∈ φ.source, b.projection (φ z) = z.1
  zero_eq : ∀ y ∈ V, φ (y, 0) = b.sectionMap y

namespace IsBundleChart

variable {b} {T : Set E} {V : Set B} {φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E}
    (hφ : b.IsBundleChart T V φ)
include hφ

theorem mem_source {y : B} (hy : y ∈ V) (v : Fin n → ℝ) : (y, v) ∈ φ.source := by
  rw [hφ.source_eq]; exact ⟨hy, mem_univ _⟩

theorem mem_total {y : B} (hy : y ∈ V) (v : Fin n → ℝ) : φ (y, v) ∈ T := by
  have := φ.map_source (hφ.mem_source hy v)
  rw [hφ.target_eq] at this
  exact this.1

theorem proj {y : B} (hy : y ∈ V) (v : Fin n → ℝ) : b.projection (φ (y, v)) = y :=
  hφ.projection_eq _ (hφ.mem_source hy v)

theorem mem_target {z : E} (hz : z ∈ T) (hzV : b.projection z ∈ V) : z ∈ φ.target := by
  rw [hφ.target_eq]; exact ⟨hz, hzV⟩

theorem symm_fst {z : E} (hz : z ∈ T) (hzV : b.projection z ∈ V) :
    (φ.symm z).1 = b.projection z := by
  have ht := hφ.mem_target hz hzV
  have h := hφ.projection_eq _ (φ.map_target ht)
  rw [φ.right_inv ht] at h
  exact h.symm

theorem apply_symm {z : E} (hz : z ∈ T) (hzV : b.projection z ∈ V) :
    φ (b.projection z, (φ.symm z).2) = z := by
  rw [← hφ.symm_fst hz hzV]
  exact φ.right_inv (hφ.mem_target hz hzV)

theorem symm_apply {y : B} (hy : y ∈ V) (v : Fin n → ℝ) : φ.symm (φ (y, v)) = (y, v) :=
  φ.left_inv (hφ.mem_source hy v)

theorem mono (W : Set B) (hW : IsOpen W) (hWV : W ⊆ V) :
    b.IsBundleChart T W (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)) := by
  have hsrc : (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).source = W ×ˢ univ := by
    rw [OpenPartialHomeomorph.restrOpen_source, hφ.source_eq]
    exact inter_eq_right.mpr (prod_mono hWV Subset.rfl)
  refine ⟨hsrc, ?_, fun z hz => ?_, fun y hy => hφ.zero_eq y (hWV hy)⟩
  · ext z
    constructor
    · intro hz
      have hw := (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).map_target hz
      rw [hsrc] at hw
      have e : φ ((φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).symm z) = z :=
        (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).right_inv hz
      rw [← e]
      have hs : (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).symm z ∈ φ.source := by
        rw [hφ.source_eq]; exact ⟨hWV hw.1, mem_univ _⟩
      refine ⟨?_, ?_⟩
      · have := φ.map_source hs
        rw [hφ.target_eq] at this
        exact this.1
      · change b.projection (φ _) ∈ W
        rw [hφ.projection_eq _ hs]; exact hw.1
    · rintro ⟨hz, hzW⟩
      have hm : (b.projection z, (φ.symm z).2) ∈
          (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).source := by
        rw [hsrc]; exact ⟨hzW, mem_univ _⟩
      have := (φ.restrOpen (W ×ˢ univ) (hW.prod isOpen_univ)).map_source hm
      change φ (b.projection z, (φ.symm z).2) ∈ _ at this
      rwa [hφ.apply_symm hz (hWV hzW)] at this
  · rw [hsrc] at hz
    exact hφ.projection_eq z (hφ.mem_source (hWV hz.1) _)

end IsBundleChart

structure FiberEmbedding (T₁ T₂ : Set E) where
  toFun : E → E
  continuousOn : ContinuousOn toFun T₁
  mapsTo : MapsTo toFun T₁ T₂
  projection_eq : ∀ z ∈ T₁, b.projection (toFun z) = b.projection z
  section_eq : ∀ y, toFun (b.sectionMap y) = b.sectionMap y
  injOn : InjOn toFun T₁

def SurjectiveOver {b : TopologicalMicrobundle B E (Fin n → ℝ)} {T₁ T₂ : Set E}
    (g : b.FiberEmbedding T₁ T₂) (y : B) : Prop :=
  ∀ w ∈ T₂, b.projection w = y → ∃ z ∈ T₁, b.projection z = y ∧ g.toFun z = w

section Step

variable {b} {T₁ T₂ : Set E} {V : Set B} {φ₁ φ₂ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E}
    (h₁ : b.IsBundleChart T₁ V φ₁) (h₂ : b.IsBundleChart T₂ V φ₂)

def coordinate (φ₁ φ₂ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E) (g : E → E) (y : B)
    (v : Fin n → ℝ) : Fin n → ℝ :=
  (φ₂.symm (g (φ₁ (y, v)))).2

include h₁ h₂

theorem coordinate_spec (g : b.FiberEmbedding T₁ T₂) {y : B} (hy : y ∈ V) (v : Fin n → ℝ) :
    φ₂ (y, coordinate φ₁ φ₂ g.toFun y v) = g.toFun (φ₁ (y, v)) := by
  have hm : g.toFun (φ₁ (y, v)) ∈ T₂ := g.mapsTo (h₁.mem_total hy v)
  have hp : b.projection (g.toFun (φ₁ (y, v))) = y :=
    (g.projection_eq _ (h₁.mem_total hy v)).trans (h₁.proj hy v)
  have h := h₂.apply_symm hm (by rw [hp]; exact hy)
  rwa [hp] at h

theorem continuous_coordinate (g : b.FiberEmbedding T₁ T₂) :
    Continuous fun w : V × (Fin n → ℝ) => coordinate φ₁ φ₂ g.toFun w.1.1 w.2 := by
  have hc₁ : Continuous fun w : V × (Fin n → ℝ) => φ₁ (w.1.1, w.2) :=
    φ₁.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun w => h₁.mem_source w.1.2 _
  have hc₂ : Continuous fun w : V × (Fin n → ℝ) => g.toFun (φ₁ (w.1.1, w.2)) :=
    g.continuousOn.comp_continuous hc₁ fun w => h₁.mem_total w.1.2 _
  refine continuous_snd.comp (φ₂.continuousOn_symm.comp_continuous hc₂ fun w =>
    h₂.mem_target (g.mapsTo (h₁.mem_total w.1.2 _)) ?_)
  rw [g.projection_eq _ (h₁.mem_total w.1.2 _), h₁.proj w.1.2]; exact w.1.2

theorem injective_coordinate (g : b.FiberEmbedding T₁ T₂) {y : B} (hy : y ∈ V) :
    Injective (coordinate φ₁ φ₂ g.toFun y) := fun v w h => by
  have h' := congrArg (fun a => φ₂ (y, a)) h
  simp only [coordinate_spec h₁ h₂ g hy] at h'
  have := congrArg φ₁.symm (g.injOn (h₁.mem_total hy v) (h₁.mem_total hy w) h')
  rw [h₁.symm_apply hy, h₁.symm_apply hy] at this
  exact (Prod.mk.inj this).2

theorem coordinate_zero (g : b.FiberEmbedding T₁ T₂) {y : B} (hy : y ∈ V) :
    coordinate φ₁ φ₂ g.toFun y 0 = 0 := by
  change (φ₂.symm (g.toFun (φ₁ (y, 0)))).2 = 0
  rw [h₁.zero_eq _ hy, g.section_eq, ← h₂.zero_eq _ hy, h₂.symm_apply hy]

def fiberMap (g : b.FiberEmbedding T₁ T₂) (y : V) : Kister.Embeddings n :=
  ⟨(ContinuousMap.curry ⟨fun w : V × (Fin n → ℝ) => coordinate φ₁ φ₂ g.toFun w.1.1 w.2,
    continuous_coordinate h₁ h₂ g⟩) y, injective_coordinate h₁ h₂ g y.2,
    coordinate_zero h₁ h₂ g y.2⟩

theorem continuous_fiberMap (g : b.FiberEmbedding T₁ T₂) : Continuous (fiberMap h₁ h₂ g) :=
  (ContinuousMap.curry ⟨_, continuous_coordinate h₁ h₂ g⟩).continuous.subtype_mk _

variable (F : C(Kister.Embeddings n × unitInterval, Kister.Embeddings n)) (lam : C(B, ℝ))
    (hlam : ∀ y, lam y ∈ unitInterval)

open Classical in
def stepFun (g : b.FiberEmbedding T₁ T₂) (z : E) : E :=
  if hz : b.projection z ∈ V then
    φ₂ (b.projection z,
      (F (fiberMap h₁ h₂ g ⟨_, hz⟩, ⟨lam (b.projection z), hlam _⟩)).1 (φ₁.symm z).2)
  else g.toFun z

theorem stepFun_of_mem (g : b.FiberEmbedding T₁ T₂) {z : E} (hz : b.projection z ∈ V) :
    stepFun h₁ h₂ F lam hlam g z = φ₂ (b.projection z,
      (F (fiberMap h₁ h₂ g ⟨_, hz⟩, ⟨lam (b.projection z), hlam _⟩)).1 (φ₁.symm z).2) :=
  dite_eq_left hz

theorem stepFun_congr (g g' : b.FiberEmbedding T₁ T₂) {y : B}
    (heq : ∀ z ∈ T₁, b.projection z = y → g.toFun z = g'.toFun z) {z : E} (hz : z ∈ T₁)
    (hzy : b.projection z = y) :
    stepFun h₁ h₂ F lam hlam g z = stepFun h₁ h₂ F lam hlam g' z := by
  by_cases hzV : b.projection z ∈ V
  swap
  · rw [stepFun, stepFun, dite_eq_right hzV, dite_eq_right hzV]
    exact heq z hz hzy
  have e : fiberMap h₁ h₂ g ⟨_, hzV⟩ = fiberMap h₁ h₂ g' ⟨_, hzV⟩ := by
    refine Subtype.ext (ContinuousMap.ext fun v => ?_)
    change (φ₂.symm (g.toFun (φ₁ (b.projection z, v)))).2 =
      (φ₂.symm (g'.toFun (φ₁ (b.projection z, v)))).2
    rw [heq _ (h₁.mem_total hzV v) ((h₁.proj hzV v).trans hzy)]
  rw [stepFun_of_mem h₁ h₂ F lam hlam g hzV, stepFun_of_mem h₁ h₂ F lam hlam g' hzV, e]

variable (hF₀ : ∀ g, F (g, 0) = g) (hsupp : tsupport lam ⊆ V)
include hF₀ hsupp

omit hsupp in
theorem stepFun_of_notMem (g : b.FiberEmbedding T₁ T₂) {z : E} (hz : z ∈ T₁)
    (hzs : b.projection z ∉ tsupport lam) : stepFun h₁ h₂ F lam hlam g z = g.toFun z := by
  by_cases hzV : b.projection z ∈ V
  swap
  · exact dite_eq_right hzV
  have h0 : (⟨lam (b.projection z), hlam _⟩ : unitInterval) = 0 :=
    Subtype.ext (show lam (b.projection z) = 0 from
      image_eq_zero_of_notMem_tsupport (f := ⇑lam) hzs)
  rw [stepFun_of_mem h₁ h₂ F lam hlam g hzV, h0, hF₀]
  change φ₂ (b.projection z, coordinate φ₁ φ₂ g.toFun (b.projection z) (φ₁.symm z).2) = _
  rw [coordinate_spec h₁ h₂ g hzV, h₁.apply_symm hz hzV]

theorem continuousOn_stepFun (hV : IsOpen V) (g : b.FiberEmbedding T₁ T₂) :
    ContinuousOn (stepFun h₁ h₂ F lam hlam g) T₁ := by
  let O₁ : Set E := b.projection ⁻¹' V
  let O₂ : Set E := b.projection ⁻¹' (tsupport lam)ᶜ
  have hO₁ : IsOpen O₁ := hV.preimage b.projection.continuous
  have hO₂ : IsOpen O₂ := (isClosed_tsupport _).isOpen_compl.preimage b.projection.continuous
  have c₂ : ContinuousOn (stepFun h₁ h₂ F lam hlam g) (T₁ ∩ O₂) :=
    (g.continuousOn.mono inter_subset_left).congr fun z hz =>
      stepFun_of_notMem h₁ h₂ F lam hlam hF₀ g hz.1 hz.2
  have c₁ : ContinuousOn (stepFun h₁ h₂ F lam hlam g) (T₁ ∩ O₁) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let y : ↥(T₁ ∩ O₁) → V := fun z => ⟨b.projection z.1, z.2.2⟩
    have hp : Continuous fun z : ↥(T₁ ∩ O₁) => b.projection z.1 :=
      b.projection.continuous.comp continuous_subtype_val
    have hy : Continuous y := hp.subtype_mk _
    have hv : Continuous fun z : ↥(T₁ ∩ O₁) => (φ₁.symm z.1).2 :=
      continuous_snd.comp (φ₁.continuousOn_symm.comp_continuous continuous_subtype_val
        fun z => h₁.mem_target z.2.1 z.2.2)
    have hFc : Continuous fun z : ↥(T₁ ∩ O₁) =>
        (F (fiberMap h₁ h₂ g (y z), ⟨lam (b.projection z.1), hlam _⟩)).1 :=
      continuous_subtype_val.comp (F.continuous.comp
        (((continuous_fiberMap h₁ h₂ g).comp hy).prodMk ((lam.continuous.comp hp).subtype_mk _)))
    have he : Continuous fun z : ↥(T₁ ∩ O₁) =>
        (F (fiberMap h₁ h₂ g (y z), ⟨lam (b.projection z.1), hlam _⟩)).1 (φ₁.symm z.1).2 :=
      continuous_eval.comp (hFc.prodMk hv)
    have : Continuous fun z : ↥(T₁ ∩ O₁) => φ₂ (b.projection z.1,
        (F (fiberMap h₁ h₂ g (y z), ⟨lam (b.projection z.1), hlam _⟩)).1 (φ₁.symm z.1).2) :=
      φ₂.continuousOn.comp_continuous (hp.prodMk he) fun z => h₂.mem_source z.2.2 _
    exact this.congr fun z => (stepFun_of_mem h₁ h₂ F lam hlam g z.2.2).symm
  intro z hz
  by_cases hzs : b.projection z ∈ tsupport lam
  · exact (continuousWithinAt_inter (hO₁.mem_nhds (hsupp hzs))).mp (c₁ z ⟨hz, hsupp hzs⟩)
  · exact (continuousWithinAt_inter (hO₂.mem_nhds hzs)).mp (c₂ z ⟨hz, hzs⟩)

omit hF₀ hsupp in
theorem mapsTo_stepFun (g : b.FiberEmbedding T₁ T₂) {z : E} (hz : z ∈ T₁) :
    stepFun h₁ h₂ F lam hlam g z ∈ T₂ ∧
      b.projection (stepFun h₁ h₂ F lam hlam g z) = b.projection z := by
  by_cases hzV : b.projection z ∈ V
  · rw [stepFun_of_mem h₁ h₂ F lam hlam g hzV]
    exact ⟨h₂.mem_total hzV _, h₂.proj hzV _⟩
  · have e : stepFun h₁ h₂ F lam hlam g z = g.toFun z := dite_eq_right hzV
    exact e ▸ ⟨g.mapsTo hz, g.projection_eq z hz⟩

omit hF₀ hsupp in
theorem section_stepFun (g : b.FiberEmbedding T₁ T₂) (y : B) :
    stepFun h₁ h₂ F lam hlam g (b.sectionMap y) = b.sectionMap y := by
  have hps : b.projection (b.sectionMap y) = y := b.projection_section y
  by_cases hy : y ∈ V
  · have hyV : b.projection (b.sectionMap y) ∈ V := by rw [hps]; exact hy
    have hv : (φ₁.symm (b.sectionMap y)).2 = 0 := by
      rw [← h₁.zero_eq y hy, h₁.symm_apply hy]
    rw [stepFun_of_mem h₁ h₂ F lam hlam g hyV, hv, (F _).2.2, h₂.zero_eq _ hyV, hps]
  · have e : stepFun h₁ h₂ F lam hlam g (b.sectionMap y) = g.toFun (b.sectionMap y) :=
      dite_eq_right (by rwa [hps])
    rw [e, g.section_eq]

omit hF₀ hsupp in
theorem injOn_stepFun (g : b.FiberEmbedding T₁ T₂) :
    InjOn (stepFun h₁ h₂ F lam hlam g) T₁ := by
  intro z hz w hw hzw
  have hp : b.projection w = b.projection z := by
    rw [← (mapsTo_stepFun h₁ h₂ F lam hlam g hw).2,
      ← (mapsTo_stepFun h₁ h₂ F lam hlam g hz).2, hzw]
  by_cases hzV : b.projection z ∈ V
  swap
  · have hwV : b.projection w ∉ V := hp ▸ hzV
    have e₁ : stepFun h₁ h₂ F lam hlam g z = g.toFun z := dite_eq_right hzV
    have e₂ : stepFun h₁ h₂ F lam hlam g w = g.toFun w := dite_eq_right hwV
    exact g.injOn hz hw (e₁.symm.trans (hzw.trans e₂))
  have hwV : b.projection w ∈ V := hp ▸ hzV
  have key : ∀ (y : B) (hy : y ∈ V), y = b.projection z →
      φ₂ (y, (F (fiberMap h₁ h₂ g ⟨y, hy⟩, ⟨lam y, hlam _⟩)).1 (φ₁.symm w).2) =
        φ₂ (b.projection z, (F (fiberMap h₁ h₂ g ⟨_, hzV⟩,
          ⟨lam (b.projection z), hlam _⟩)).1 (φ₁.symm w).2) := by
    rintro y hy rfl; rfl
  rw [stepFun_of_mem h₁ h₂ F lam hlam g hzV, stepFun_of_mem h₁ h₂ F lam hlam g hwV,
    key _ hwV hp] at hzw
  have h' := congrArg φ₂.symm hzw
  rw [h₂.symm_apply hzV, h₂.symm_apply hzV] at h'
  have hv := (F _).2.1 (Prod.mk.inj h').2
  rw [← h₁.apply_symm hz hzV, ← h₁.apply_symm hw hwV, hv, hp]

def step (hV : IsOpen V) (g : b.FiberEmbedding T₁ T₂) : b.FiberEmbedding T₁ T₂ :=
  ⟨stepFun h₁ h₂ F lam hlam g, continuousOn_stepFun h₁ h₂ F lam hlam hF₀ hsupp hV g,
    fun _ hz => (mapsTo_stepFun h₁ h₂ F lam hlam g hz).1,
    fun _ hz => (mapsTo_stepFun h₁ h₂ F lam hlam g hz).2,
    section_stepFun h₁ h₂ F lam hlam g, injOn_stepFun h₁ h₂ F lam hlam g⟩

omit hF₀ hsupp in
theorem surjectiveOver_stepFun (g : b.FiberEmbedding T₁ T₂) {y : B} (hy : y ∈ V)
    (hs : Surjective (F (fiberMap h₁ h₂ g ⟨y, hy⟩, ⟨lam y, hlam _⟩)).1) :
    ∀ w ∈ T₂, b.projection w = y →
      ∃ z ∈ T₁, b.projection z = y ∧ stepFun h₁ h₂ F lam hlam g z = w := by
  intro w hw hwp
  have hwV : b.projection w ∈ V := hwp ▸ hy
  obtain ⟨v, hv⟩ := hs (φ₂.symm w).2
  refine ⟨φ₁ (y, v), h₁.mem_total hy v, h₁.proj hy v, ?_⟩
  have hp : b.projection (φ₁ (y, v)) ∈ V := by rw [h₁.proj hy]; exact hy
  have key : ∀ (y' : B) (hy' : y' ∈ V), y' = y →
      φ₂ (y', (F (fiberMap h₁ h₂ g ⟨y', hy'⟩, ⟨lam y', hlam _⟩)).1
          (φ₁.symm (φ₁ (y, v))).2) =
        φ₂ (y, (F (fiberMap h₁ h₂ g ⟨y, hy⟩, ⟨lam y, hlam _⟩)).1 v) := by
    rintro y' hy' rfl
    rw [h₁.symm_apply hy]
  rw [stepFun_of_mem h₁ h₂ F lam hlam g hp, key _ hp (h₁.proj hy v), hv, ← hwp,
    h₂.apply_symm hw hwV]

omit hF₀ hsupp in
theorem surjective_fiberMap (g : b.FiberEmbedding T₁ T₂) {y : B} (hy : y ∈ V)
    (hg : SurjectiveOver g y) : Surjective (fiberMap h₁ h₂ g ⟨y, hy⟩).1 := by
  intro u
  obtain ⟨z, hz, hzp, hzw⟩ := hg _ (h₂.mem_total hy u) (h₂.proj hy u)
  have hzV : b.projection z ∈ V := by rw [hzp]; exact hy
  refine ⟨(φ₁.symm z).2, ?_⟩
  have e : φ₁ (y, (φ₁.symm z).2) = z := by rw [← hzp]; exact h₁.apply_symm hz hzV
  change (φ₂.symm (g.toFun (φ₁ (y, (φ₁.symm z).2)))).2 = u
  rw [e, hzw, h₂.symm_apply hy]

end Step

def FiberIsotopic {T₁ T₂ : Set E} (g : b.FiberEmbedding T₁ T₂) (y : B) : Prop :=
  ∃ H : unitInterval × {z // z ∈ T₁ ∧ b.projection z = y} → E, Continuous H ∧
    (∀ t, Injective fun z => H (t, z)) ∧ (∀ t z, b.projection (H (t, z)) = y) ∧
    (∀ t z, z.1 = b.sectionMap y → H (t, z) = b.sectionMap y) ∧
    (∀ z, H (0, z) = z.1) ∧ ∀ z, H (1, z) = g.toFun z.1

theorem FiberIsotopic.trans_of {T₁ T₂ : Set E} {g g' : b.FiberEmbedding T₁ T₂} {y : B}
    (h : b.FiberIsotopic g y) (K : unitInterval × {z // z ∈ T₁ ∧ b.projection z = y} → E)
    (hKc : Continuous K) (hKi : ∀ t, Injective fun z => K (t, z))
    (hKp : ∀ t z, b.projection (K (t, z)) = y)
    (hKs : ∀ t z, z.1 = b.sectionMap y → K (t, z) = b.sectionMap y)
    (hK0 : ∀ z, K (0, z) = g.toFun z.1) (hK1 : ∀ z, K (1, z) = g'.toFun z.1) :
    b.FiberIsotopic g' y := by
  obtain ⟨H, hHc, hHi, hHp, hHs, hH0, hH1⟩ := h
  let a : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t)
  let c : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * t - 1)
  have ha : Continuous a := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hc : Continuous c := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨fun w => if (w.1 : ℝ) ≤ 1 / 2 then H (a w.1, w.2) else K (c w.1, w.2),
    ?_, fun t => ?_, fun t z => ?_, fun t z hz => ?_, fun z => ?_, fun z => ?_⟩
  · refine Continuous.if_le (hHc.comp ((ha.comp continuous_fst).prodMk continuous_snd))
      (hKc.comp ((hc.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun w hw => ?_
    have h1 : a w.1 = 1 := by
      change projIcc 0 1 zero_le_one (2 * (w.1 : ℝ)) = 1
      rw [hw, show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]
      rfl
    have h0 : c w.1 = 0 := by
      change projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1) = 0
      rw [hw, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, projIcc_left]
      rfl
    rw [h1, h0, hH1, hK0]
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [ite_eq_left ht]
      exact hHi (a t)
    · simp only [ite_eq_right ht]
      exact hKi (c t)
  · change b.projection (if (t : ℝ) ≤ 1 / 2 then H (a t, z) else K (c t, z)) = y
    split_ifs
    exacts [hHp _ _, hKp _ _]
  · change (if (t : ℝ) ≤ 1 / 2 then H (a t, z) else K (c t, z)) = b.sectionMap y
    split_ifs
    exacts [hHs _ _ hz, hKs _ _ hz]
  · have h0 : a 0 = 0 := by
      change projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0
      rw [Set.Icc.coe_zero, mul_zero, projIcc_left]
      rfl
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then H (a 0, z) else K (c 0, z)) = z.1
    rw [ite_eq_left (by rw [Set.Icc.coe_zero]; norm_num), h0, hH0]
  · have h1 : c 1 = 1 := by
      change projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1
      rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, projIcc_right]
      rfl
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then H (a 1, z) else K (c 1, z)) = g'.toFun z.1
    rw [ite_eq_right (by rw [Set.Icc.coe_one]; norm_num), h1, hK1]

theorem fiberIsotopic_step {T₁ T₂ : Set E} {V : Set B}
    {φ₁ φ₂ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E} (h₁ : b.IsBundleChart T₁ V φ₁)
    (h₂ : b.IsBundleChart T₂ V φ₂)
    (F : C(Kister.Embeddings n × unitInterval, Kister.Embeddings n)) (lam : C(B, ℝ))
    (hlam : ∀ y, lam y ∈ unitInterval) (hF₀ : ∀ g, F (g, 0) = g) (hsupp : tsupport lam ⊆ V)
    (hV : IsOpen V) (g : b.FiberEmbedding T₁ T₂) (y : B) (h : b.FiberIsotopic g y) :
    b.FiberIsotopic (step h₁ h₂ F lam hlam hF₀ hsupp hV g) y := by
  by_cases hy : y ∈ V
  swap
  · have e (z : E) (hz : b.projection z = y) :
        (step h₁ h₂ F lam hlam hF₀ hsupp hV g).toFun z = g.toFun z :=
      dite_eq_right (hz ▸ hy)
    obtain ⟨H, hHc, hHi, hHp, hHs, hH0, hH1⟩ := h
    exact ⟨H, hHc, hHi, hHp, hHs, hH0, fun z => (hH1 z).trans (e z.1 z.2.2).symm⟩
  have hmem (z : {z // z ∈ T₁ ∧ b.projection z = y}) : z.1 ∈ φ₁.target := by
    rw [h₁.target_eq]
    exact ⟨z.2.1, by rw [mem_preimage, z.2.2]; exact hy⟩
  have hfst (z : {z // z ∈ T₁ ∧ b.projection z = y}) : (φ₁.symm z.1).1 = y := by
    rw [← h₁.projection_eq _ (φ₁.map_target (hmem z)), φ₁.right_inv (hmem z), z.2.2]
  let v : {z // z ∈ T₁ ∧ b.projection z = y} → (Fin n → ℝ) := fun z => (φ₁.symm z.1).2
  have hv : Continuous v := continuous_snd.comp
    (φ₁.continuousOn_symm.comp_continuous continuous_subtype_val hmem)
  have hzv (z : {z // z ∈ T₁ ∧ b.projection z = y}) : φ₁ (y, v z) = z.1 := by
    have e : (y, v z) = φ₁.symm z.1 := Prod.ext (hfst z).symm rfl
    rw [e, φ₁.right_inv (hmem z)]
  have hsrc (w : Fin n → ℝ) : (y, w) ∈ φ₂.source := h₂.mem_source hy w
  let s : unitInterval → unitInterval := fun t => ⟨t * lam y,
    mul_nonneg t.2.1 (hlam y).1,
    (mul_le_mul t.2.2 (hlam y).2 (hlam y).1 zero_le_one).trans (one_mul 1).le⟩
  have hs : Continuous s := (continuous_subtype_val.mul continuous_const).subtype_mk _
  let f := fiberMap h₁ h₂ g ⟨y, hy⟩
  let K : unitInterval × {z // z ∈ T₁ ∧ b.projection z = y} → E :=
    fun w => φ₂ (y, (F (f, s w.1)).1 (v w.2))
  have hKc : Continuous K := by
    refine φ₂.continuousOn.comp_continuous (continuous_const.prodMk ?_) fun w => hsrc _
    exact continuous_eval.comp ((continuous_subtype_val.comp (F.continuous.comp
      (continuous_const.prodMk (hs.comp continuous_fst)))).prodMk (hv.comp continuous_snd))
  refine h.trans_of b K hKc (fun t a c e => ?_) (fun t z => h₂.proj hy _) (fun t z hz => ?_)
    (fun z => ?_) (fun z => ?_)
  · have e' := φ₂.injOn (hsrc _) (hsrc _) e
    have hva : v a = v c := (F (f, s t)).2.1 (congrArg Prod.snd e' :)
    exact Subtype.ext (by rw [← hzv a, ← hzv c, hva])
  · have hv0 : v z = 0 := by
      have e : φ₁ (y, 0) = z.1 := by rw [h₁.zero_eq y hy, hz]
      change (φ₁.symm z.1).2 = 0
      rw [← e, φ₁.left_inv (h₁.mem_source hy 0)]
    change φ₂ (y, (F (f, s t)).1 (v z)) = b.sectionMap y
    rw [hv0, (F (f, s t)).2.2]
    exact h₂.zero_eq y hy
  · have e0 : s 0 = 0 := Subtype.ext (zero_mul _)
    change φ₂ (y, (F (f, s 0)).1 (v z)) = g.toFun z.1
    rw [e0, hF₀]
    have h' := coordinate_spec h₁ h₂ g hy (v z)
    rw [hzv] at h'
    exact h'
  · have e1 : s 1 = ⟨lam y, hlam y⟩ := Subtype.ext (one_mul _)
    have hp : b.projection z.1 ∈ V := by rw [z.2.2]; exact hy
    change φ₂ (y, (F (f, s 1)).1 (v z)) = stepFun h₁ h₂ F lam hlam g z.1
    rw [e1, stepFun_of_mem h₁ h₂ F lam hlam g hp]
    have key : ∀ (y' : B) (hy' : y' ∈ V), y' = y →
        φ₂ (y', (F (fiberMap h₁ h₂ g ⟨y', hy'⟩, ⟨lam y', hlam _⟩)).1 (v z)) =
          φ₂ (y, (F (f, ⟨lam y, hlam y⟩)).1 (v z)) := by
      rintro y' hy' rfl
      rfl
    exact (key _ hp z.2.2).symm

theorem exists_bundle_isomorphism_isotopic [T2Space B] [ParacompactSpace B] {T₁ T₂ : Set E}
    (hT : T₁ ⊆ T₂)
    (h₁ : ∀ y : B, ∃ (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E),
      y ∈ V ∧ IsOpen V ∧ b.IsBundleChart T₁ V φ)
    (h₂ : ∀ y : B, ∃ (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E),
      y ∈ V ∧ IsOpen V ∧ b.IsBundleChart T₂ V φ) :
    ∃ g : b.FiberEmbedding T₁ T₂, (∀ y, SurjectiveOver g y) ∧ ∀ y, b.FiberIsotopic g y := by
  classical
  let := IsWellOrder.linearOrder (WellOrderingRel (α := B))
  obtain ⟨F, hF₀, hF₁, hFs⟩ := Kister.exists_deformation n
  choose V₁ φ₁ hy₁ hV₁ hφ₁ using h₁
  choose V₂ φ₂ hy₂ hV₂ hφ₂ using h₂
  let V : B → Set B := fun x => V₁ x ∩ V₂ x
  have hV : ∀ x, IsOpen (V x) := fun x => (hV₁ x).inter (hV₂ x)
  have hc₁ := fun x => (hφ₁ x).mono (V x) (hV x) inter_subset_left
  have hc₂ := fun x => (hφ₂ x).mono (V x) (hV x) inter_subset_right
  obtain ⟨lam, hlam⟩ := BumpCovering.exists_isSubordinate (s := univ) isClosed_univ V hV
    (fun x _ => mem_iUnion.mpr ⟨x, hy₁ x, hy₂ x⟩)
  have hlamI : ∀ x y, lam x y ∈ unitInterval := fun x y => ⟨lam.nonneg x y, lam.le_one x y⟩
  let st : B → b.FiberEmbedding T₁ T₂ → b.FiberEmbedding T₁ T₂ := fun x g =>
    step (hc₁ x) (hc₂ x) F (lam x) (hlamI x) hF₀ (hlam x) (hV x) g
  let g₀ : b.FiberEmbedding T₁ T₂ :=
    ⟨id, continuousOn_id, hT, fun _ _ => rfl, fun _ => rfl, injOn_id _⟩
  let run : List B → b.FiberEmbedding T₁ T₂ := fun l => l.foldr st g₀
  have hout : ∀ (x : B) (g : b.FiberEmbedding T₁ T₂), ∀ z ∈ T₁,
      b.projection z ∉ tsupport (lam x) → (st x g).toFun z = g.toFun z := fun x g z hz hzs =>
    stepFun_of_notMem (hc₁ x) (hc₂ x) F (lam x) (hlamI x) hF₀ g hz hzs
  have hfilter : ∀ (y : B) (P : B → Prop) [DecidablePred P],
      (∀ x, ¬ P x → y ∉ tsupport (lam x)) → ∀ l : List B, ∀ z ∈ T₁, b.projection z = y →
      (run l).toFun z = (run (l.filter P)).toFun z := by
    intro y P _ hP l
    induction l with
    | nil => exact fun _ _ _ => rfl
    | cons x l ih =>
      intro z hz hzy
      by_cases hx : P x
      · rw [List.filter_cons_of_pos (by simpa using hx)]
        exact stepFun_congr (hc₁ x) (hc₂ x) F (lam x) (hlamI x) (run l) (run (l.filter P))
          ih hz hzy
      · rw [List.filter_cons_of_neg (by simpa using hx)]
        refine (hout x (run l) z hz ?_).trans (ih z hz hzy)
        rw [hzy]; exact hP x hx
  have hlf : LocallyFinite fun x => tsupport (lam x) := lam.locallyFinite.closure
  have hfin : ∀ y, {x | y ∈ tsupport (lam x)}.Finite := fun y => hlf.point_finite y
  let S : B → Finset B := fun y => (hfin y).toFinset
  have hmemS : ∀ y x, x ∈ S y ↔ y ∈ tsupport (lam x) := fun y x => (hfin y).mem_toFinset
  let l : B → List B := fun y => (S y).sort (· ≤ ·)
  have hloc : ∀ y : B, ∃ (O : Set B) (T : Finset B), IsOpen O ∧ y ∈ O ∧ ∀ y' ∈ O, S y' ⊆ T := by
    intro y
    obtain ⟨t, ht, hfinite⟩ := hlf y
    obtain ⟨O, hOt, hO, hyO⟩ := mem_nhds_iff.mp ht
    refine ⟨O, hfinite.toFinset, hO, hyO, fun y' hy' x hx => hfinite.mem_toFinset.mpr ?_⟩
    exact ⟨y', (hmemS y' x).mp hx, hOt hy'⟩
  have hsort : ∀ (T : Finset B) (y : B), S y ⊆ T →
      (T.sort (· ≤ ·)).filter (· ∈ S y) = l y := by
    intro T y hT'
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((T.pairwise_sort (· ≤ ·)).filter _)
      ((S y).pairwise_sort (· ≤ ·)) ?_
    refine (List.perm_ext_iff_of_nodup ((T.sort_nodup (· ≤ ·)).filter _)
      ((S y).sort_nodup (· ≤ ·))).mpr fun x => ?_
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact and_iff_right_of_imp fun hx => hT' hx
  have hagree : ∀ (T : Finset B) (z : E), z ∈ T₁ → S (b.projection z) ⊆ T →
      (run (T.sort (· ≤ ·))).toFun z = (run (l (b.projection z))).toFun z := by
    intro T z hz hT'
    have h := hfilter (b.projection z) (· ∈ S (b.projection z))
      (fun x hx hs => hx ((hmemS _ _).mpr hs)) (T.sort (· ≤ ·)) z hz rfl
    rwa [hsort T _ hT'] at h
  let G : E → E := fun z => (run (l (b.projection z))).toFun z
  have hGc : ContinuousOn G T₁ := by
    intro z hz
    obtain ⟨O, T, hO, hyO, hOT⟩ := hloc (b.projection z)
    have hOp : b.projection ⁻¹' O ∈ 𝓝 z :=
      (hO.preimage b.projection.continuous).mem_nhds hyO
    have hc : ContinuousWithinAt (run (T.sort (· ≤ ·))).toFun (T₁ ∩ b.projection ⁻¹' O) z :=
      ((run (T.sort (· ≤ ·))).continuousOn.mono inter_subset_left) z ⟨hz, hyO⟩
    refine (continuousWithinAt_inter hOp).mp (hc.congr (fun w hw => ?_) ?_)
    · exact (hagree T w hw.1 (hOT _ hw.2)).symm
    · exact (hagree T z hz (hOT _ hyO)).symm
  have hGrun : ∀ (y : B) (z : E), b.projection z = y → G z = (run (l y)).toFun z := by
    rintro y z rfl; rfl
  let g : b.FiberEmbedding T₁ T₂ :=
    { toFun := G
      continuousOn := hGc
      mapsTo := fun z hz => (run _).mapsTo hz
      projection_eq := fun z hz => (run _).projection_eq z hz
      section_eq := fun y => (run _).section_eq y
      injOn := fun z hz w hw h => by
        have hp : b.projection z = b.projection w := by
          rw [← (run (l (b.projection z))).projection_eq z hz,
            ← (run (l (b.projection w))).projection_eq w hw]
          exact congrArg b.projection h
        refine (run (l (b.projection z))).injOn hz hw ?_
        exact h.trans (hGrun _ w hp.symm) }
  have hiso (y : B) : b.FiberIsotopic g₀ y := by
    refine ⟨fun w => w.2.1, continuous_subtype_val.comp continuous_snd,
      fun _ => Subtype.val_injective, fun _ z => z.2.2, fun _ _ hz => hz, fun _ => rfl,
      fun _ => rfl⟩
  have hrunIso (y : B) : ∀ m : List B, b.FiberIsotopic (run m) y := by
    intro m
    induction m with
    | nil => exact hiso y
    | cons x m ih =>
      exact b.fiberIsotopic_step (hc₁ x) (hc₂ x) F (lam x) (hlamI x) hF₀ (hlam x) (hV x) (run m)
        y ih
  refine ⟨g, fun y w hw hwp => ?_, fun y => ?_⟩
  swap
  · obtain ⟨H, hHc, hHi, hHp, hHs, hH0, hH1⟩ := hrunIso y (l y)
    exact ⟨H, hHc, hHi, hHp, hHs, hH0, fun z => (hH1 z).trans (hGrun y z.1 z.2.2).symm⟩
  have hmono : ∀ (x : B) (g : b.FiberEmbedding T₁ T₂), SurjectiveOver g y →
      SurjectiveOver (st x g) y := by
    intro x g hg w hw hwp
    by_cases hyV : y ∈ V x
    swap
    · obtain ⟨z, hz, hzp, hzw⟩ := hg w hw hwp
      refine ⟨z, hz, hzp, (hout x g z hz fun hs => ?_).trans hzw⟩
      rw [hzp] at hs
      exact hyV (hlam x hs)
    exact surjectiveOver_stepFun (hc₁ x) (hc₂ x) F (lam x) (hlamI x) g hyV
      (hFs _ _ (surjective_fiberMap (hc₁ x) (hc₂ x) g hyV hg)) w hw hwp
  obtain ⟨x₀, hx₀⟩ := lam.eventuallyEq_one' y (mem_univ _)
  have h1 : lam x₀ y = 1 := hx₀.self_of_nhds
  have hx₀s : y ∈ tsupport (lam x₀) :=
    subset_tsupport _ (by rw [Function.mem_support, h1]; exact one_ne_zero)
  have hyV : y ∈ V x₀ := hlam x₀ hx₀s
  have hrun : ∀ m : List B, x₀ ∈ m → SurjectiveOver (run m) y := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · refine surjectiveOver_stepFun (hc₁ x₀) (hc₂ x₀) F (lam x₀) (hlamI x₀) (run m) hyV ?_
        have e : (⟨lam x₀ y, hlamI x₀ y⟩ : unitInterval) = 1 := Subtype.ext h1
        rw [e]
        exact hF₁ _
      · exact hmono x (run m) (ih hm)
  obtain ⟨z, hz, hzp, hzw⟩ :=
    hrun (l y) ((Finset.mem_sort _).mpr ((hmemS y x₀).mpr hx₀s)) w hw hwp
  exact ⟨z, hz, hzp, (hGrun y z hzp).trans hzw⟩

theorem exists_bundle_isomorphism [T2Space B] [ParacompactSpace B] {T₁ T₂ : Set E}
    (hT : T₁ ⊆ T₂)
    (h₁ : ∀ y : B, ∃ (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E),
      y ∈ V ∧ IsOpen V ∧ b.IsBundleChart T₁ V φ)
    (h₂ : ∀ y : B, ∃ (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E),
      y ∈ V ∧ IsOpen V ∧ b.IsBundleChart T₂ V φ) :
    ∃ g : b.FiberEmbedding T₁ T₂, ∀ y, SurjectiveOver g y := by
  obtain ⟨g, hg, -⟩ := b.exists_bundle_isomorphism_isotopic hT h₁ h₂
  exact ⟨g, hg⟩

theorem exists_fiber_inverse {T₁ T₂ : Set E} (g : b.FiberEmbedding T₁ T₂)
    (hg : ∀ y, SurjectiveOver g y)
    (h₁ : ∀ y : B, ∃ (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E),
      y ∈ V ∧ IsOpen V ∧ b.IsBundleChart T₁ V φ)
    (h₂ : ∀ y : B, ∃ (V : Set B) (φ : OpenPartialHomeomorph (B × (Fin n → ℝ)) E),
      y ∈ V ∧ IsOpen V ∧ b.IsBundleChart T₂ V φ) :
    ∃ h : E → E, ContinuousOn h T₂ ∧ (∀ w ∈ T₂, h w ∈ T₁ ∧ g.toFun (h w) = w ∧
      b.projection (h w) = b.projection w) ∧ ∀ z ∈ T₁, h (g.toFun z) = z := by
  classical
  have hex : ∀ w ∈ T₂, ∃ z ∈ T₁, b.projection z = b.projection w ∧ g.toFun z = w :=
    fun w hw => hg _ w hw rfl
  let h : E → E := fun w => if hw : w ∈ T₂ then (hex w hw).choose else w
  have hspec : ∀ w ∈ T₂, h w ∈ T₁ ∧ g.toFun (h w) = w ∧
      b.projection (h w) = b.projection w := by
    intro w hw
    have e : h w = (hex w hw).choose := dite_eq_left hw
    have s := (hex w hw).choose_spec
    rw [e]; exact ⟨s.1, s.2.2, s.2.1⟩
  have hleft : ∀ z ∈ T₁, h (g.toFun z) = z := fun z hz =>
    g.injOn (hspec _ (g.mapsTo hz)).1 hz (hspec _ (g.mapsTo hz)).2.1
  refine ⟨h, fun w₀ hw₀ => ?_, hspec, hleft⟩
  obtain ⟨V₁, φ₁, hy₁, hV₁, hφ₁⟩ := h₁ (b.projection w₀)
  obtain ⟨V₂, φ₂, hy₂, hV₂, hφ₂⟩ := h₂ (b.projection w₀)
  let V := V₁ ∩ V₂
  have hV : IsOpen V := hV₁.inter hV₂
  have c₁ := hφ₁.mono V hV inter_subset_left
  have c₂ := hφ₂.mono V hV inter_subset_right
  set χ₁ := φ₁.restrOpen (V ×ˢ univ) (hV.prod isOpen_univ)
  set χ₂ := φ₂.restrOpen (V ×ˢ univ) (hV.prod isOpen_univ)
  let G : V × (Fin n → ℝ) → V × (Fin n → ℝ) := fun a =>
    (a.1, coordinate χ₁ χ₂ g.toFun a.1.1 a.2)
  have hGc : Continuous G := continuous_fst.prodMk (continuous_coordinate c₁ c₂ g)
  have hGi : Injective G := fun a a' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    rw [← e₁] at e₂
    exact Prod.ext e₁ (injective_coordinate c₁ c₂ g a.1.2 e₂)
  have hGo : IsOpenMap G := fun U hU =>
    isOpen_image_of_fiber_injective hU hGc.continuousOn (fun _ _ => rfl) hGi.injOn
  have hGs : Surjective G := by
    rintro ⟨y, u⟩
    have hm := c₂.mem_total y.2 u
    obtain ⟨z, hz, hzp, hzw⟩ := hg y.1 _ hm (c₂.proj y.2 u)
    have hzV : b.projection z ∈ V := by rw [hzp]; exact y.2
    refine ⟨(y, (χ₁.symm z).2), Prod.ext rfl ?_⟩
    have e : χ₁ (y.1, (χ₁.symm z).2) = z := by rw [← hzp]; exact c₁.apply_symm hz hzV
    change (χ₂.symm (g.toFun (χ₁ (y.1, (χ₁.symm z).2)))).2 = u
    rw [e, hzw, c₂.symm_apply y.2]
  let e : V × (Fin n → ℝ) ≃ₜ V × (Fin n → ℝ) :=
    (Equiv.ofBijective G ⟨hGi, hGs⟩).toHomeomorphOfContinuousOpen hGc hGo
  let S : Set E := T₂ ∩ b.projection ⁻¹' V
  have hS : ContinuousOn h S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let y : S → V := fun w => ⟨b.projection w.1, w.2.2⟩
    have hy : Continuous y :=
      (b.projection.continuous.comp continuous_subtype_val).subtype_mk _
    have hu : Continuous fun w : S => (χ₂.symm w.1).2 :=
      continuous_snd.comp (χ₂.continuousOn_symm.comp_continuous continuous_subtype_val
        fun w => c₂.mem_target w.2.1 w.2.2)
    let a : S → V × (Fin n → ℝ) := fun w => e.symm (y w, (χ₂.symm w.1).2)
    have ha : Continuous a := e.symm.continuous.comp (hy.prodMk hu)
    have : Continuous fun w => χ₁ ((a w).1.1, (a w).2) :=
      χ₁.continuousOn.comp_continuous
        ((continuous_subtype_val.comp (continuous_fst.comp ha)).prodMk (continuous_snd.comp ha))
        fun w => c₁.mem_source (a w).1.2 _
    refine this.congr fun w => ?_
    have hGa : G (a w) = (y w, (χ₂.symm w.1).2) := e.apply_symm_apply _
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj hGa
    have hz : χ₁ ((a w).1.1, (a w).2) ∈ T₁ := c₁.mem_total (a w).1.2 _
    have hgz : g.toFun (χ₁ ((a w).1.1, (a w).2)) = w.1 := by
      rw [← coordinate_spec c₁ c₂ g (a w).1.2, e₂, e₁]
      exact c₂.apply_symm w.2.1 w.2.2
    change χ₁ ((a w).1.1, (a w).2) = h w.1
    rw [← hgz, hleft _ hz]
  have hmem : b.projection ⁻¹' V ∈ 𝓝 w₀ :=
    (hV.preimage b.projection.continuous).mem_nhds ⟨hy₁, hy₂⟩
  exact (continuousWithinAt_inter hmem).mp (hS w₀ ⟨hw₀, hy₁, hy₂⟩)

end Novikov.TopologicalMicrobundle
