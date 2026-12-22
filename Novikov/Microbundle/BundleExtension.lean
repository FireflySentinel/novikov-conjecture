module

public import Novikov.Microbundle.BundleUniqueness
public import Novikov.Microbundle.HomotopyTheorem

@[expose] public section

noncomputable section

open Set Topology Function Metric

namespace Novikov.TopologicalMicrobundle

universe u v

variable {n : ℕ} {B : Type u} {E : Type v} [TopologicalSpace B] [TopologicalSpace E]
    (b : TopologicalMicrobundle B E (Fin n → ℝ))

structure Trivial (T : Set E) (A : Set B) where
  toFun : B × (Fin n → ℝ) → E
  coord : E → Fin n → ℝ
  continuousOn_toFun : ContinuousOn toFun (A ×ˢ univ)
  continuousOn_coord : ContinuousOn coord (T ∩ b.projection ⁻¹' A)
  mem : ∀ y ∈ A, ∀ v, toFun (y, v) ∈ T
  proj : ∀ y ∈ A, ∀ v, b.projection (toFun (y, v)) = y
  coord_toFun : ∀ y ∈ A, ∀ v, coord (toFun (y, v)) = v
  toFun_coord : ∀ z ∈ T, b.projection z ∈ A → toFun (b.projection z, coord z) = z
  zero : ∀ y ∈ A, toFun (y, 0) = b.sectionMap y

def IsBundleOver (T : Set E) (A : Set B) : Prop :=
  ∀ x ∈ A, ∃ W : Set B, IsOpen W ∧ x ∈ W ∧ Nonempty (b.Trivial T (W ∩ A))

def IsCharted (O : Set E) : Prop :=
  ∀ z ∈ O, ∃ c : OpenPartialHomeomorph E (B × (Fin n → ℝ)),
    z ∈ c.source ∧ ∀ w ∈ c.source, (c w).1 = b.projection w

def HasBundlesOver (O : Set E) (A : Set B) : Prop :=
  ∀ O' ⊆ O, IsOpen O' → (∀ y, b.sectionMap y ∈ O') →
    ∃ T ⊆ O' ∩ b.projection ⁻¹' A, b.IsBundleOver T A

theorem isOpen_of_isBundleOver {T O : Set E} {A : Set B} (hO : b.IsCharted O)
    (hTO : T ⊆ O) (hT : b.IsBundleOver T A) :
    IsOpen ((Subtype.val : b.projection ⁻¹' A → E) ⁻¹' T) := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨z, hzA⟩ hz
  change z ∈ T at hz
  obtain ⟨c, hzc, hc⟩ := hO z (hTO hz)
  obtain ⟨W, hW, hxW, ⟨τ⟩⟩ := hT (b.projection z) hzA
  let G : A × (Fin n → ℝ) → A × (Fin n → ℝ) := fun w => (w.1, (c (τ.toFun (w.1.1, w.2))).2)
  let S : Set (A × (Fin n → ℝ)) := {w | w.1.1 ∈ W}
  have hS : IsOpen S := hW.preimage (continuous_subtype_val.comp continuous_fst)
  have hφ : ContinuousOn (fun w : A × (Fin n → ℝ) => τ.toFun (w.1.1, w.2)) S :=
    τ.continuousOn_toFun.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun w hw => ⟨⟨hw, w.1.2⟩, mem_univ _⟩
  let S' : Set (A × (Fin n → ℝ)) := S ∩ (fun w => τ.toFun (w.1.1, w.2)) ⁻¹' c.source
  have hS' : IsOpen S' := hφ.isOpen_inter_preimage hS c.open_source
  have hGc : ContinuousOn G S' :=
    continuousOn_fst.prodMk (continuous_snd.comp_continuousOn
      (c.continuousOn.comp (hφ.mono inter_subset_left) fun w hw => hw.2))
  have hcφ : ∀ w ∈ S', c (τ.toFun (w.1.1, w.2)) = (w.1.1, (G w).2) := fun w hw =>
    Prod.ext ((hc _ hw.2).trans (τ.proj _ ⟨hw.1, w.1.2⟩ _)) rfl
  have hGi : InjOn G S' := by
    intro w hw w' hw' h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have e : c (τ.toFun (w.1.1, w.2)) = c (τ.toFun (w'.1.1, w'.2)) := by
      rw [hcφ w hw, hcφ w' hw']
      exact Prod.ext (congrArg Subtype.val h₁) h₂
    have e' := congrArg τ.coord (c.injOn hw.2 hw'.2 e)
    rw [τ.coord_toFun _ ⟨hw.1, w.1.2⟩, τ.coord_toFun _ ⟨hw'.1, w'.1.2⟩] at e'
    exact Prod.ext h₁ e'
  have hGo : IsOpen (G '' S') :=
    isOpen_image_of_fiber_injective hS' hGc (fun _ _ => rfl) hGi
  let Z : Set (b.projection ⁻¹' A) := Subtype.val ⁻¹' c.source ∩ {y | b.projection y.1 ∈ W}
  have hZ : IsOpen Z := (c.open_source.preimage continuous_subtype_val).inter
    (hW.preimage (b.projection.continuous.comp continuous_subtype_val))
  let k : b.projection ⁻¹' A → A × (Fin n → ℝ) := fun y => (⟨b.projection y.1, y.2⟩, (c y.1).2)
  have hk : ContinuousOn k Z :=
    ((b.projection.continuous.comp continuous_subtype_val).subtype_mk _).continuousOn.prodMk
      (continuous_snd.comp_continuousOn
        (c.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy.1))
  refine ⟨Z ∩ k ⁻¹' (G '' S'), ?_, hk.isOpen_inter_preimage hZ hGo, ⟨hzc, hxW⟩, ?_⟩
  · rintro ⟨y, hyA⟩ ⟨⟨hyc, hyW⟩, w, hw, hwy⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hwy
    have e : c (τ.toFun (w.1.1, w.2)) = c y := by
      rw [hcφ w hw]
      exact Prod.ext ((congrArg Subtype.val h₁).trans (hc y hyc).symm) h₂
    have e' : τ.toFun (w.1.1, w.2) = y := c.injOn hw.2 hyc e
    change y ∈ T
    rw [← e']
    exact τ.mem _ ⟨hw.1, w.1.2⟩ _
  · have hcoord := τ.toFun_coord z hz ⟨hxW, hzA⟩
    refine ⟨(⟨b.projection z, hzA⟩, τ.coord z), ⟨hxW, ?_⟩, ?_⟩
    · change τ.toFun (b.projection z, τ.coord z) ∈ c.source
      rw [hcoord]; exact hzc
    · change (_, (c (τ.toFun (b.projection z, τ.coord z))).2) = (_, (c z).2)
      rw [hcoord]

theorem exists_bundleChart_of_trivial {T : Set E} {A W : Set B} (hT : IsOpen
    ((Subtype.val : b.projection ⁻¹' A → E) ⁻¹' T)) (hW : IsOpen W) (τ : b.Trivial T (W ∩ A)) :
    ∃ φ : OpenPartialHomeomorph (A × (Fin n → ℝ)) (b.projection ⁻¹' A),
      (b.restrict A).IsBundleChart (Subtype.val ⁻¹' T) (Subtype.val ⁻¹' W) φ := by
  classical
  let src : Set (A × (Fin n → ℝ)) := (Subtype.val ⁻¹' W) ×ˢ univ
  let tgt : Set (b.projection ⁻¹' A) := Subtype.val ⁻¹' T ∩ {z | b.projection z.1 ∈ W}
  have hpr : ∀ w : A × (Fin n → ℝ), w ∈ src →
      b.projection (τ.toFun (w.1.1, w.2)) = w.1.1 := fun w hw => τ.proj _ ⟨hw.1, w.1.2⟩ _
  let f : A × (Fin n → ℝ) → b.projection ⁻¹' A := fun w =>
    if h : b.projection (τ.toFun (w.1.1, w.2)) ∈ A then ⟨_, h⟩
    else ⟨b.sectionMap w.1.1, show b.projection (b.sectionMap w.1.1) ∈ A from
      (b.projection_section _).symm ▸ w.1.2⟩
  have hf : ∀ w ∈ src, (f w).1 = τ.toFun (w.1.1, w.2) := by
    intro w hw
    have h : b.projection (τ.toFun (w.1.1, w.2)) ∈ A := by rw [hpr w hw]; exact w.1.2
    simp only [f, dite_eq_left h]
  let g : b.projection ⁻¹' A → A × (Fin n → ℝ) := fun z =>
    (⟨b.projection z.1, z.2⟩, τ.coord z.1)
  have hmaps : ∀ w ∈ src, f w ∈ tgt := by
    intro w hw
    refine ⟨?_, ?_⟩
    · change (f w).1 ∈ T
      rw [hf w hw]; exact τ.mem _ ⟨hw.1, w.1.2⟩ _
    · change b.projection (f w).1 ∈ W
      rw [hf w hw, hpr w hw]; exact hw.1
  let e : PartialEquiv (A × (Fin n → ℝ)) (b.projection ⁻¹' A) :=
    { toFun := f
      invFun := g
      source := src
      target := tgt
      map_source' := hmaps
      map_target' := fun z hz => ⟨hz.2, mem_univ _⟩
      left_inv' := fun w hw => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change b.projection (f w).1 = w.1.1
          rw [hf w hw, hpr w hw]
        · change τ.coord (f w).1 = w.2
          rw [hf w hw, τ.coord_toFun _ ⟨hw.1, w.1.2⟩]
      right_inv' := fun z hz => by
        have hw : g z ∈ src := ⟨hz.2, mem_univ _⟩
        refine Subtype.ext ?_
        rw [hf _ hw]
        exact τ.toFun_coord _ hz.1 ⟨hz.2, z.2⟩ }
  have hsrc : IsOpen src := (hW.preimage continuous_subtype_val).prod isOpen_univ
  have htgt : IsOpen tgt := hT.inter
    (hW.preimage (b.projection.continuous.comp continuous_subtype_val))
  have hfc : ContinuousOn f src := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hf
    exact τ.continuousOn_toFun.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn fun w hw => ⟨⟨hw.1, w.1.2⟩, mem_univ _⟩
  have hgc : ContinuousOn g tgt :=
    ((b.projection.continuous.comp continuous_subtype_val).subtype_mk _).continuousOn.prodMk
      (τ.continuousOn_coord.comp continuous_subtype_val.continuousOn
        fun z hz => ⟨hz.1, hz.2, z.2⟩)
  let Φ : OpenPartialHomeomorph (A × (Fin n → ℝ)) (b.projection ⁻¹' A) :=
    { toPartialEquiv := e
      open_source := hsrc
      open_target := htgt
      continuousOn_toFun := hfc
      continuousOn_invFun := hgc }
  refine ⟨Φ, rfl, rfl, fun w hw => ?_, fun y hy => ?_⟩
  · refine Subtype.ext ?_
    change b.projection (f w).1 = w.1.1
    rw [hf w hw, hpr w hw]
  · refine Subtype.ext ?_
    change (f (y, 0)).1 = b.sectionMap y.1
    have hw : ((y, 0) : A × (Fin n → ℝ)) ∈ src := ⟨hy, mem_univ _⟩
    rw [hf _ hw]
    exact τ.zero _ ⟨hy, y.2⟩

theorem exists_trivial_of_subset {T₁ T₂ : Set E} {A : Set B} [T2Space A] [ParacompactSpace A]
    (h12 : T₁ ⊆ T₂) (hA₁ : ∀ y ∈ A, b.sectionMap y ∈ T₁)
    (hT₁ : IsOpen ((Subtype.val : b.projection ⁻¹' A → E) ⁻¹' T₁))
    (hT₂ : IsOpen ((Subtype.val : b.projection ⁻¹' A → E) ⁻¹' T₂))
    (hb₁ : b.IsBundleOver T₁ A) (τ₂ : b.Trivial T₂ A) : Nonempty (b.Trivial T₁ A) := by
  classical
  have h₁ : ∀ y : A, ∃ (V : Set A) (φ : OpenPartialHomeomorph (A × (Fin n → ℝ))
      (b.projection ⁻¹' A)), y ∈ V ∧ IsOpen V ∧
      (b.restrict A).IsBundleChart (Subtype.val ⁻¹' T₁) V φ := by
    intro y
    obtain ⟨W, hW, hyW, ⟨τ⟩⟩ := hb₁ y.1 y.2
    obtain ⟨φ, hφ⟩ := b.exists_bundleChart_of_trivial hT₁ hW τ
    exact ⟨_, φ, hyW, hW.preimage continuous_subtype_val, hφ⟩
  have h₂ : ∀ y : A, ∃ (V : Set A) (φ : OpenPartialHomeomorph (A × (Fin n → ℝ))
      (b.projection ⁻¹' A)), y ∈ V ∧ IsOpen V ∧
      (b.restrict A).IsBundleChart (Subtype.val ⁻¹' T₂) V φ := by
    intro y
    have e : univ ∩ A = A := univ_inter A
    obtain ⟨φ, hφ⟩ := b.exists_bundleChart_of_trivial hT₂ isOpen_univ (e.symm ▸ τ₂)
    exact ⟨_, φ, mem_univ _, isOpen_univ, hφ⟩
  obtain ⟨g, hg⟩ := (b.restrict A).exists_bundle_isomorphism (preimage_mono h12) h₁ h₂
  obtain ⟨h, hhc, hh, hhg⟩ := (b.restrict A).exists_fiber_inverse g hg h₁ h₂
  have hm : ∀ (y : B) (hy : y ∈ A) (v : Fin n → ℝ),
      τ₂.toFun (y, v) ∈ b.projection ⁻¹' A := fun y hy v => by
    change b.projection _ ∈ A
    rw [τ₂.proj _ hy]; exact hy
  let t : A × (Fin n → ℝ) → b.projection ⁻¹' A := fun w =>
    ⟨τ₂.toFun (w.1.1, w.2), hm _ w.1.2 _⟩
  have ht : Continuous t :=
    (τ₂.continuousOn_toFun.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun w => ⟨w.1.2, mem_univ _⟩).subtype_mk _
  have htm : ∀ w, t w ∈ (Subtype.val ⁻¹' T₂ : Set (b.projection ⁻¹' A)) := fun w =>
    τ₂.mem _ w.1.2 _
  let φ : B × (Fin n → ℝ) → E := fun w => if hw : w.1 ∈ A then (h (t (⟨w.1, hw⟩, w.2))).1
    else b.sectionMap w.1
  let ψ : E → Fin n → ℝ := fun w => if hw : b.projection w ∈ A then
    τ₂.coord (g.toFun ⟨w, hw⟩).1 else 0
  have hφ : ∀ (y : B) (hy : y ∈ A) v, φ (y, v) = (h (t (⟨y, hy⟩, v))).1 := fun y hy v =>
    dite_eq_left hy
  have hψ : ∀ (w : E) (hw : b.projection w ∈ A), ψ w = τ₂.coord (g.toFun ⟨w, hw⟩).1 :=
    fun w hw => dite_eq_left hw
  have hmem : ∀ (y : B) (hy : y ∈ A) v, φ (y, v) ∈ T₁ := fun y hy v => by
    rw [hφ y hy]; exact (hh _ (htm _)).1
  have hproj : ∀ (y : B) (hy : y ∈ A) v, b.projection (φ (y, v)) = y := fun y hy v => by
    rw [hφ y hy]
    exact (congrArg Subtype.val (hh _ (htm (⟨y, hy⟩, v))).2.2).trans (τ₂.proj _ hy v)
  have hψφ : ∀ (y : B) (hy : y ∈ A) v, ψ (φ (y, v)) = v := by
    intro y hy v
    have hm' : b.projection (h (t (⟨y, hy⟩, v))).1 ∈ A := (h (t (⟨y, hy⟩, v))).2
    rw [hφ y hy, hψ _ hm']
    change τ₂.coord (g.toFun (h (t (⟨y, hy⟩, v)))).1 = v
    rw [(hh _ (htm _)).2.1]
    exact τ₂.coord_toFun _ hy v
  have hφψ : ∀ w ∈ T₁, b.projection w ∈ A → φ (b.projection w, ψ w) = w := by
    intro w hw hwA
    have hgm : (g.toFun ⟨w, hwA⟩).1 ∈ T₂ := g.mapsTo (show (⟨w, hwA⟩ : b.projection ⁻¹' A) ∈
      Subtype.val ⁻¹' T₁ from hw)
    have hgp : b.projection (g.toFun ⟨w, hwA⟩).1 = b.projection w :=
      congrArg Subtype.val (g.projection_eq ⟨w, hwA⟩ hw)
    have et : t (⟨b.projection w, hwA⟩, ψ w) = g.toFun ⟨w, hwA⟩ := by
      refine Subtype.ext ?_
      change τ₂.toFun (b.projection w, ψ w) = _
      have e := τ₂.toFun_coord _ hgm (by rw [hgp]; exact hwA)
      rwa [hgp, ← hψ w hwA] at e
    rw [hφ _ hwA, et, hhg _ (show (⟨w, hwA⟩ : b.projection ⁻¹' A) ∈ Subtype.val ⁻¹' T₁ from hw)]
  have hφc : ContinuousOn φ (A ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : ↥(A ×ˢ (univ : Set (Fin n → ℝ))) → A × (Fin n → ℝ) := fun w =>
      (⟨w.1.1, w.2.1⟩, w.1.2)
    have hj : Continuous j :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    have : Continuous fun w => (h (t (j w))).1 :=
      continuous_subtype_val.comp (hhc.comp_continuous (ht.comp hj) fun w => htm _)
    exact this.congr fun w => (hφ w.1.1 w.2.1 w.1.2).symm
  have hψc : ContinuousOn ψ (T₁ ∩ b.projection ⁻¹' A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : ↥(T₁ ∩ b.projection ⁻¹' A) → ↥(b.projection ⁻¹' A) := fun w => ⟨w.1, w.2.2⟩
    have hj : Continuous j := continuous_subtype_val.subtype_mk _
    have hgc : Continuous fun w => (g.toFun (j w)).1 :=
      continuous_subtype_val.comp (g.continuousOn.comp_continuous hj fun w => w.2.1)
    have : Continuous fun w => τ₂.coord (g.toFun (j w)).1 :=
      τ₂.continuousOn_coord.comp_continuous hgc fun w =>
        ⟨g.mapsTo (show j w ∈ Subtype.val ⁻¹' T₁ from w.2.1), (g.toFun (j w)).2⟩
    exact this.congr fun w => (hψ w.1 w.2.2).symm
  refine ⟨⟨φ, ψ, hφc, hψc, hmem, hproj, hψφ, hφψ, fun y hy => ?_⟩⟩
  have h0 : b.sectionMap y ∈ T₁ := hA₁ y hy
  have hp : b.projection (b.sectionMap y) = y := b.projection_section y
  have hm' : b.projection (b.sectionMap y) ∈ A := by rw [hp]; exact hy
  have e : ψ (b.sectionMap y) = 0 := by
    rw [hψ _ hm']
    have hs : (g.toFun ⟨b.sectionMap y, hm'⟩).1 = b.sectionMap y :=
      congrArg Subtype.val (g.section_eq ⟨y, hy⟩)
    rw [hs, ← τ₂.zero y hy, τ₂.coord_toFun y hy]
  have := hφψ _ h0 hm'
  rwa [hp, e] at this

theorem exists_trivial_of_contractible [T2Space B] {O : Set E} (hO : IsOpen O)
    (hs : ∀ y, b.sectionMap y ∈ O) {S : Set B} (hS : IsCompact S)
    (H : C(unitInterval × S, S)) (x₀ : S) (h₀ : ∀ y, H (0, y) = x₀) (h₁ : ∀ y, H (1, y) = y) :
    ∃ T ⊆ O ∩ b.projection ⁻¹' S,
      IsOpen ((Subtype.val : b.projection ⁻¹' S → E) ⁻¹' T) ∧ Nonempty (b.Trivial T S) := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F : C(unitInterval × S, B) := ⟨fun w => (H w).1, continuous_subtype_val.comp H.continuous⟩
  let ζ := b.comap F
  let Z := {y : (unitInterval × S) × E // F y.1 = b.projection y.2}
  have he₀ : IsEmpty (ζ.projection ⁻¹' (univ ×ˢ (∅ : Set S))) :=
    ⟨fun w => w.2.2⟩
  have he₁ : IsEmpty ((ζ.comap (zeroSlice S)).cylinder.projection ⁻¹' (univ ×ˢ (∅ : Set S))) :=
    ⟨fun w => w.2.2⟩
  let f' : MicroIsomorphism (ζ.restrict (univ ×ˢ (∅ : Set S)))
      ((ζ.comap (zeroSlice S)).cylinder.restrict (univ ×ˢ (∅ : Set S))) :=
    ⟨Homeomorph.empty.toOpenPartialHomeomorph, fun a => (a.2.2).elim,
      fun a => (a.2.2).elim, fun z => isEmptyElim z⟩
  obtain ⟨f, -, -⟩ := microbundle_homotopy_relative ζ isClosed_empty isOpen_empty Subset.rfl f'
    (fun z => isEmptyElim z)
  obtain ⟨e, he, hep, hes⟩ := b.localCoordinates x₀.1
  have hx₀ : (x₀.1, (0 : Fin n → ℝ)) ∈ e.target := hes _ he ▸ e.map_source he
  let M := {w : S × (Fin n → ℝ) // (x₀.1, w.2) ∈ e.target}
  have hsymm : ∀ u : Fin n → ℝ, (x₀.1, u) ∈ e.target →
      b.projection (e.symm (x₀.1, u)) = x₀.1 := fun u hu => by
    rw [← hep _ (e.map_target hu), e.right_inv hu]
  have hFp : ∀ w : M, F (0, w.1.1) = b.projection (e.symm (x₀.1, w.1.2)) := fun w =>
    (congrArg Subtype.val (h₀ w.1.1)).trans (hsymm _ w.2).symm
  let pt : M → unitInterval × {a : S × Z // zeroSlice S a.1 = ζ.projection a.2} := fun w =>
    (1, ⟨(w.1.1, ⟨((0, w.1.1), e.symm (x₀.1, w.1.2)), hFp w⟩), rfl⟩)
  have hec : Continuous fun w : M => e.symm (x₀.1, w.1.2) :=
    e.continuousOn_symm.comp_continuous
      (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val)) fun w => w.2
  have hpt : Continuous pt := by
    have h1 : Continuous fun w : M => w.1.1 := continuous_fst.comp continuous_subtype_val
    exact continuous_const.prodMk ((h1.prodMk (((continuous_const.prodMk h1).prodMk
      hec).subtype_mk _)).subtype_mk _)
  let Φ₀ : M → E := fun w => (f.map.symm (pt w)).1.2
  let D₀ : Set M := pt ⁻¹' f.map.target
  have hD₀ : IsOpen D₀ := f.map.open_target.preimage hpt
  have hΦ₀ : ContinuousOn Φ₀ D₀ :=
    (continuous_snd.comp continuous_subtype_val).comp_continuousOn
      (f.map.continuousOn_symm.comp hpt.continuousOn fun _ h => h)
  have hfsymm : ∀ a ∈ f.map.target, ζ.projection (f.map.symm a) = (a.1, a.2.1.1) := by
    intro a ha
    have h := f.projection_eq _ (f.map.map_target ha)
    rw [f.map.right_inv ha] at h
    exact h.symm
  have hΦ₀p : ∀ w ∈ D₀, b.projection (Φ₀ w) = w.1.1.1 := by
    intro w hw
    refine (f.map.symm (pt w)).2.symm.trans ?_
    have h := congrArg F (hfsymm _ hw)
    exact h.trans (congrArg Subtype.val (h₁ w.1.1))
  have hzero : ∀ y : S, ∃ h : (x₀.1, (0 : Fin n → ℝ)) ∈ e.target,
      (⟨(y, 0), h⟩ : M) ∈ D₀ ∧ Φ₀ ⟨(y, 0), h⟩ = b.sectionMap y.1 := by
    intro y
    have e0 : e.symm (x₀.1, 0) = b.sectionMap x₀.1 := by
      rw [← hes _ he, e.left_inv he]
    have ept : pt ⟨(y, 0), hx₀⟩ = f.map (ζ.sectionMap (1, y)) := by
      rw [f.section_eq]
      refine Prod.ext rfl (Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))))
      change e.symm (x₀.1, 0) = b.sectionMap (F (0, y))
      rw [e0]
      exact congrArg b.sectionMap (congrArg Subtype.val (h₀ y)).symm
    have hm := f.section_mem (1, y)
    refine ⟨hx₀, ?_, ?_⟩
    · change pt _ ∈ f.map.target
      rw [ept]; exact f.map.map_source hm
    · change (f.map.symm (pt _)).1.2 = _
      rw [ept, f.map.left_inv hm]
      exact congrArg b.sectionMap (congrArg Subtype.val (h₁ y))
  have hr : ∃ r > (0 : ℝ), ∀ (y : S) (u : Fin n → ℝ), ‖u‖ < r →
      ∃ h : (x₀.1, u) ∈ e.target, (⟨(y, u), h⟩ : M) ∈ D₀ ∧ Φ₀ ⟨(y, u), h⟩ ∈ O := by
    have hj : IsOpenEmbedding (Subtype.val : M → S × (Fin n → ℝ)) :=
      (e.open_target.preimage
        (continuous_const.prodMk continuous_snd)).isOpenEmbedding_subtypeVal
    have hQ : IsOpen (Subtype.val '' (D₀ ∩ Φ₀ ⁻¹' O) : Set (S × (Fin n → ℝ))) :=
      hj.isOpenMap _ (hΦ₀.isOpen_inter_preimage hD₀ hO)
    have h : ∀ᶠ u in 𝓝 (0 : Fin n → ℝ), ∀ y ∈ (univ : Set S),
        (y, u) ∈ Subtype.val '' (D₀ ∩ Φ₀ ⁻¹' O) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      obtain ⟨h, hm, hv⟩ := hzero y
      have : (y, (0 : Fin n → ℝ)) ∈ Subtype.val '' (D₀ ∩ Φ₀ ⁻¹' O) :=
        ⟨⟨(y, 0), h⟩, ⟨hm, by rw [mem_preimage, hv]; exact hs _⟩, rfl⟩
      exact (continuous_snd.prodMk continuous_fst).continuousAt.preimage_mem_nhds
        (hQ.mem_nhds this)
    obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨r, hr, fun y u hu => ?_⟩
    obtain ⟨w, hw, hwy⟩ := hb (mem_ball_zero_iff.mpr hu) y (mem_univ _)
    have hm : (x₀.1, u) ∈ e.target := by
      have := w.2
      rwa [hwy] at this
    have ew : (⟨(y, u), hm⟩ : M) = w := Subtype.ext hwy.symm
    exact ⟨hm, ew ▸ hw.1, ew ▸ hw.2⟩
  obtain ⟨r, hr0, hr⟩ := hr
  let α : (Fin n → ℝ) → Fin n → ℝ := fun v => (r / (1 + ‖v‖)) • v
  let β : (Fin n → ℝ) → Fin n → ℝ := fun u => (r - ‖u‖)⁻¹ • u
  have h1v : ∀ v : Fin n → ℝ, (0 : ℝ) < 1 + ‖v‖ := fun v => by positivity
  have hαn : ∀ v, ‖α v‖ = r * ‖v‖ / (1 + ‖v‖) := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0.le (h1v v).le)]; ring
  have hαr : ∀ v, ‖α v‖ < r := fun v => by
    rw [hαn, div_lt_iff₀ (h1v v)]
    nlinarith [norm_nonneg v]
  have hβα : ∀ v, β (α v) = v := fun v => by
    have h : r - ‖α v‖ = r / (1 + ‖v‖) := by
      rw [hαn]
      have := (h1v v).ne'
      field_simp
      ring
    simp only [β, h]
    exact inv_smul_smul₀ (div_pos hr0 (h1v v)).ne' v
  have hαβ : ∀ u : Fin n → ℝ, ‖u‖ < r → α (β u) = u := fun u hu => by
    have hd : 0 < r - ‖u‖ := sub_pos.mpr hu
    have h : 1 + ‖β u‖ = r / (r - ‖u‖) := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
      have := hd.ne'
      field_simp
      ring
    have h' : r / (1 + ‖β u‖) = r - ‖u‖ := by
      rw [h]
      have := hd.ne'
      have := hr0.ne'
      field_simp
    change (r / (1 + ‖β u‖)) • β u = u
    rw [h']
    exact smul_inv_smul₀ hd.ne' u
  have hαc : Continuous α :=
    (continuous_const.div (continuous_const.add continuous_norm) fun v => (h1v v).ne').smul
      continuous_id
  have hm : ∀ (y : S) (v : Fin n → ℝ), (x₀.1, α v) ∈ e.target := fun y v =>
    (hr y _ (hαr v)).1
  have hmD : ∀ (y : S) (v : Fin n → ℝ), (⟨(y, α v), hm y v⟩ : M) ∈ D₀ := fun y v =>
    (hr y _ (hαr v)).2.1
  let z' : b.projection ⁻¹' S → Z := fun z =>
    ⟨((1, ⟨b.projection z.1, z.2⟩), z.1),
      congrArg Subtype.val (h₁ ⟨b.projection z.1, z.2⟩)⟩
  have hz' : Continuous z' := by
    have hp : Continuous fun z : b.projection ⁻¹' S => (⟨b.projection z.1, z.2⟩ : S) :=
      (b.projection.continuous.comp continuous_subtype_val).subtype_mk _
    exact ((continuous_const.prodMk hp).prodMk continuous_subtype_val).subtype_mk _
  let e₀ : Z → E := fun a => (f.map a).2.1.2.1.2
  let good : Set (b.projection ⁻¹' S) :=
    {z | z' z ∈ f.map.source ∧ e₀ (z' z) ∈ e.source ∧ ‖(e (e₀ (z' z))).2‖ < r}
  let T : Set E := {z | ∃ h : b.projection z ∈ S, (⟨z, h⟩ : b.projection ⁻¹' S) ∈ good}
  have he₀c : ContinuousOn e₀ f.map.source :=
    (continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd)))).comp_continuousOn f.map.continuousOn
  have hgood : IsOpen good := by
    have o₁ : IsOpen (z' ⁻¹' f.map.source) := f.map.open_source.preimage hz'
    have c₁ : ContinuousOn (fun z => e₀ (z' z)) (z' ⁻¹' f.map.source) :=
      he₀c.comp hz'.continuousOn fun _ h => h
    have o₂ := c₁.isOpen_inter_preimage o₁ e.open_source
    have c₂ : ContinuousOn (fun z => ‖(e (e₀ (z' z))).2‖)
        (z' ⁻¹' f.map.source ∩ (fun z => e₀ (z' z)) ⁻¹' e.source) :=
      (continuous_snd.comp_continuousOn (e.continuousOn.comp (c₁.mono inter_subset_left)
        fun _ h => h.2)).norm
    have o₃ := c₂.isOpen_inter_preimage o₂ (isOpen_Iio (a := r))
    have eq : good = (z' ⁻¹' f.map.source ∩ (fun z => e₀ (z' z)) ⁻¹' e.source) ∩
        (fun z => ‖(e (e₀ (z' z))).2‖) ⁻¹' Iio r := by
      ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [eq]; exact o₃
  have hTg : (Subtype.val : b.projection ⁻¹' S → E) ⁻¹' T = good := by
    ext z
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨z.2, h⟩⟩
  have hΦT : ∀ (y : S) (v : Fin n → ℝ), Φ₀ ⟨(y, α v), hm y v⟩ ∈ T ∧
      (e (e₀ (f.map.symm (pt ⟨(y, α v), hm y v⟩)))).2 = α v ∧
      ∀ h, z' ⟨Φ₀ ⟨(y, α v), hm y v⟩, h⟩ = f.map.symm (pt ⟨(y, α v), hm y v⟩) := by
    intro y v
    set w : M := ⟨(y, α v), hm y v⟩ with hw
    have hwD : w ∈ D₀ := hmD y v
    have hp : b.projection (Φ₀ w) = y.1 := hΦ₀p w hwD
    have hS' : b.projection (Φ₀ w) ∈ S := by rw [hp]; exact y.2
    have ez : ∀ h, z' ⟨Φ₀ w, h⟩ = f.map.symm (pt w) := by
      intro h
      refine Subtype.ext (Prod.ext ?_ rfl)
      refine Eq.trans ?_ (hfsymm _ hwD).symm
      exact Prod.ext rfl (Subtype.ext hp)
    have ef : f.map (f.map.symm (pt w)) = pt w := f.map.right_inv hwD
    have ee : e₀ (f.map.symm (pt w)) = e.symm (x₀.1, α v) := by
      change (f.map (f.map.symm (pt w))).2.1.2.1.2 = _
      rw [ef]
    have eu : (e (e₀ (f.map.symm (pt w)))).2 = α v := by
      rw [ee, e.right_inv (hm y v)]
    refine ⟨⟨hS', ?_, ?_, ?_⟩, eu, ez⟩
    · rw [ez]; exact f.map.map_target hwD
    · rw [ez, ee]; exact e.map_target (hm y v)
    · rw [ez, eu]; exact hαr v
  have hTform : ∀ z (h : b.projection z ∈ S), (⟨z, h⟩ : b.projection ⁻¹' S) ∈ good →
      ∃ hu : (x₀.1, (e (e₀ (z' ⟨z, h⟩))).2) ∈ e.target,
        (⟨(⟨b.projection z, h⟩, (e (e₀ (z' ⟨z, h⟩))).2), hu⟩ : M) ∈ D₀ ∧
        Φ₀ ⟨(⟨b.projection z, h⟩, (e (e₀ (z' ⟨z, h⟩))).2), hu⟩ = z := by
    intro z h hz
    set a := z' ⟨z, h⟩ with ha
    have h0 : b.projection (e₀ a) = x₀.1 := by
      have hw := (f.map a).2.1.2.2
      have h2 := (f.map a).2.2
      have h3 : (f.map a).2.1.2.1.1 = (0, (f.map a).2.1.1) := h2.symm
      refine hw.symm.trans ?_
      rw [h3]
      exact congrArg Subtype.val (h₀ _)
    have hpe : e (e₀ a) = (x₀.1, (e (e₀ a)).2) := Prod.ext ((hep _ hz.2.1).trans h0) rfl
    have hu : (x₀.1, (e (e₀ a)).2) ∈ e.target := hpe ▸ e.map_source hz.2.1
    have es : e.symm (x₀.1, (e (e₀ a)).2) = e₀ a := by rw [← hpe, e.left_inv hz.2.1]
    have ept : pt ⟨(⟨b.projection z, h⟩, (e (e₀ a)).2), hu⟩ = f.map a := by
      have hpr := f.projection_eq a hz.1
      have h1 : (f.map a).1 = 1 := congrArg Prod.fst hpr
      have h2 : (f.map a).2.1.1 = ⟨b.projection z, h⟩ := congrArg Prod.snd hpr
      have h3 : (f.map a).2.1.2.1.1 = (0, ⟨b.projection z, h⟩) := by
        rw [← h2]; exact (f.map a).2.2.symm
      refine Prod.ext h1.symm (Subtype.ext (Prod.ext h2.symm (Subtype.ext (Prod.ext h3.symm ?_))))
      exact es
    refine ⟨hu, ?_, ?_⟩
    · change pt _ ∈ f.map.target
      rw [ept]; exact f.map.map_source hz.1
    · change (f.map.symm (pt _)).1.2 = z
      rw [ept, f.map.left_inv hz.1]
  let φ : B × (Fin n → ℝ) → E := fun w =>
    if h : w.1 ∈ S then Φ₀ ⟨(⟨w.1, h⟩, α w.2), hm ⟨w.1, h⟩ w.2⟩ else b.sectionMap w.1
  let ψ : E → Fin n → ℝ := fun z =>
    if h : b.projection z ∈ S then β (e (e₀ (z' ⟨z, h⟩))).2 else 0
  have hφ : ∀ (y : B) (hy : y ∈ S) v, φ (y, v) = Φ₀ ⟨(⟨y, hy⟩, α v), hm ⟨y, hy⟩ v⟩ :=
    fun y hy v => dite_eq_left hy
  have hψ : ∀ z (h : b.projection z ∈ S), ψ z = β (e (e₀ (z' ⟨z, h⟩))).2 :=
    fun z h => dite_eq_left h
  have hφc : ContinuousOn φ (S ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : ↥(S ×ˢ (univ : Set (Fin n → ℝ))) → D₀ := fun w =>
      ⟨⟨(⟨w.1.1, w.2.1⟩, α w.1.2), hm ⟨w.1.1, w.2.1⟩ w.1.2⟩, hmD _ _⟩
    have hj : Continuous j :=
      (((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (hαc.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)).subtype_mk _
    exact (hΦ₀.domRestrict.comp hj).congr fun w => (hφ w.1.1 w.2.1 w.1.2).symm
  have hψc : ContinuousOn ψ (T ∩ b.projection ⁻¹' S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let j : ↥(T ∩ b.projection ⁻¹' S) → good := fun z =>
      ⟨⟨z.1, z.2.2⟩, z.2.1.2⟩
    have hj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hc : ContinuousOn (fun z => β (e (e₀ (z' z))).2) good := by
      have c₁ : ContinuousOn (fun z => e₀ (z' z)) good :=
        he₀c.comp hz'.continuousOn fun _ h => h.1
      have c₂ : ContinuousOn (fun z => (e (e₀ (z' z))).2) good :=
        continuous_snd.comp_continuousOn (e.continuousOn.comp c₁ fun _ h => h.2.1)
      exact ((continuousOn_const.sub c₂.norm).inv₀ fun z hz =>
        (sub_pos.mpr hz.2.2).ne').smul c₂
    exact (hc.domRestrict.comp hj).congr fun z => (hψ z.1 z.2.2).symm
  have hTO : T ⊆ O ∩ b.projection ⁻¹' S := by
    rintro z ⟨h, hz⟩
    obtain ⟨hu, -, hΦ⟩ := hTform z h hz
    obtain ⟨_, _, hO'⟩ := hr ⟨b.projection z, h⟩ _ hz.2.2
    exact ⟨hΦ ▸ hO', h⟩
  refine ⟨T, hTO, hTg ▸ hgood, ⟨⟨φ, ψ, hφc, hψc, fun y hy v => ?_, fun y hy v => ?_,
    fun y hy v => ?_, fun z hz h => ?_, fun y hy => ?_⟩⟩⟩
  · rw [hφ y hy]; exact (hΦT _ v).1
  · rw [hφ y hy]; exact hΦ₀p _ (hmD _ _)
  · have h := (hΦT ⟨y, hy⟩ v).1.choose
    rw [hφ y hy, hψ _ h, (hΦT ⟨y, hy⟩ v).2.2 h, (hΦT ⟨y, hy⟩ v).2.1, hβα]
  · obtain ⟨h', hg⟩ := hz
    obtain ⟨hu, hD, hΦ⟩ := hTform z h hg
    rw [hφ _ h, hψ z h]
    have e1 : (⟨(⟨b.projection z, h⟩, α (β (e (e₀ (z' ⟨z, h⟩))).2)),
        hm ⟨b.projection z, h⟩ (β (e (e₀ (z' ⟨z, h⟩))).2)⟩ : M) =
          ⟨(⟨b.projection z, h⟩, (e (e₀ (z' ⟨z, h⟩))).2), hu⟩ :=
      Subtype.ext (Prod.ext rfl (hαβ _ hg.2.2))
    rw [e1, hΦ]
  · have h0 : α 0 = 0 := smul_zero _
    obtain ⟨h, -, hv⟩ := hzero ⟨y, hy⟩
    rw [hφ y hy]
    have e1 : (⟨(⟨y, hy⟩, α 0), hm ⟨y, hy⟩ 0⟩ : M) = ⟨(⟨y, hy⟩, 0), h⟩ :=
      Subtype.ext (Prod.ext rfl h0)
    rw [e1, hv]

structure CollaredCells (ι : Type*) (A : Set B) where
  cell : ι → Set B
  isClosed_base : IsClosed A
  isCompact_cell : ∀ i, IsCompact (cell i)
  locallyFinite : LocallyFinite cell
  inter_subset : ∀ i j, i ≠ j → cell i ∩ cell j ⊆ A
  height : ι → B → ℝ
  retraction : ι → B → B
  continuousOn_height : ∀ i, ContinuousOn (height i) (cell i)
  height_mem : ∀ i, ∀ y ∈ cell i, height i y ∈ Icc (0 : ℝ) 1
  height_eq_one : ∀ i, ∀ y ∈ cell i, height i y = 1 ↔ y ∈ A
  continuousOn_retraction : ∀ i,
    ContinuousOn (retraction i) (cell i ∩ {y | 1 / 2 ≤ height i y})
  retraction_mem : ∀ i, ∀ y ∈ cell i, 1 / 2 ≤ height i y → retraction i y ∈ cell i ∩ A
  retraction_eq : ∀ i, ∀ y ∈ cell i ∩ A, retraction i y = y
  contractible : ∀ i, ∃ (H : C(unitInterval × cell i, cell i)) (x₀ : cell i),
    (∀ y, H (0, y) = x₀) ∧ ∀ y, H (1, y) = y

theorem continuousOn_of_finite_closed_cover {Y Z κ : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [Finite κ] {f : Y → Z} {S : Set Y} (C : κ → Set Y)
    (hC : ∀ k, IsClosed (C k)) (hcov : S ⊆ ⋃ k, C k) (hf : ∀ k, ContinuousOn f (S ∩ C k)) :
    ContinuousOn f S := by
  intro z hz
  have h : ContinuousWithinAt f (⋃ k, S ∩ C k) z := by
    have hk : ∀ k, ContinuousWithinAt f (S ∩ C k) z := by
      intro k
      by_cases hzk : z ∈ C k
      · exact hf k z ⟨hz, hzk⟩
      have : 𝓝[S ∩ C k] z = ⊥ := by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot]
        exact fun h => hzk ((hC k).closure_subset (closure_mono inter_subset_right h))
      rw [ContinuousWithinAt, this]
      exact Filter.tendsto_bot
    rw [ContinuousWithinAt, nhdsWithin_iUnion]
    exact Filter.tendsto_iSup.mpr hk
  refine h.mono fun y hy => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov hy)
  exact mem_iUnion.mpr ⟨k, hy, hk⟩

variable {b} in
def Trivial.mono {T T' : Set E} {A A' : Set B} (τ : b.Trivial T A) (hA : A' ⊆ A)
    (hT : ∀ z ∈ T, b.projection z ∈ A' → z ∈ T') (hT' : ∀ z ∈ T', b.projection z ∈ A' → z ∈ T) :
    b.Trivial T' A' where
  toFun := τ.toFun
  coord := τ.coord
  continuousOn_toFun := τ.continuousOn_toFun.mono (prod_mono hA Subset.rfl)
  continuousOn_coord := τ.continuousOn_coord.mono fun z hz => ⟨hT' z hz.1 hz.2, hA hz.2⟩
  mem y hy v := hT _ (τ.mem y (hA hy) v) (by rw [τ.proj y (hA hy)]; exact hy)
  proj y hy := τ.proj y (hA hy)
  coord_toFun y hy := τ.coord_toFun y (hA hy)
  toFun_coord z hz hzA := τ.toFun_coord z (hT' z hz hzA) (hA hzA)
  zero y hy := τ.zero y (hA hy)

theorem hasBundlesOver_union [T2Space B] {ι : Type*} {O : Set E} {A : Set B}
    (hOc : b.IsCharted O) (c : CollaredCells ι A) (hA : b.HasBundlesOver O A) :
    b.HasBundlesOver O (A ∪ ⋃ i, c.cell i) := by
  classical
  intro O' hO'O hO' hs
  obtain ⟨F, hF₀, hF₁, -⟩ := Kister.exists_deformation n
  have htriv : ∀ i, ∃ T ⊆ O' ∩ b.projection ⁻¹' c.cell i,
      IsOpen ((Subtype.val : b.projection ⁻¹' c.cell i → E) ⁻¹' T) ∧
        Nonempty (b.Trivial T (c.cell i)) := by
    intro i
    obtain ⟨H, x₀, h₀, h₁⟩ := c.contractible i
    exact b.exists_trivial_of_contractible hO' hs (c.isCompact_cell i) H x₀ h₀ h₁
  choose T hT hTo hτ using htriv
  let τ : ∀ i, b.Trivial (T i) (c.cell i) := fun i => (hτ i).some
  have hOi : ∀ i, ∃ Oi : Set E, IsOpen Oi ∧ ∀ z, b.projection z ∈ c.cell i → (z ∈ Oi ↔ z ∈ T i) := by
    intro i
    obtain ⟨Oi, hOi, h⟩ := isOpen_induced_iff.mp (hTo i)
    exact ⟨Oi, hOi, fun z hz => Set.ext_iff.mp h ⟨z, hz⟩⟩
  choose Oi hOio hOiT using hOi
  let D : Set E := O' ∩ {z | ∀ i, b.projection z ∈ c.cell i → z ∈ Oi i}
  have hD : IsOpen D := by
    have hlf : LocallyFinite fun i => b.projection ⁻¹' c.cell i ∩ (Oi i)ᶜ :=
      (c.locallyFinite.preimage_continuous b.projection.continuous).subset
        fun _ => inter_subset_left
    have hcl := hlf.isClosed_iUnion fun i =>
      ((c.isCompact_cell i).isClosed.preimage b.projection.continuous).inter
        (hOio i).isClosed_compl
    have e : D = O' ∩ (⋃ i, b.projection ⁻¹' c.cell i ∩ (Oi i)ᶜ)ᶜ := by
      ext z
      refine and_congr Iff.rfl ⟨fun h hn => ?_, fun h i hi => by_contra fun hn => h ?_⟩
      · obtain ⟨i, hi, hn⟩ := mem_iUnion.mp hn
        exact hn (h i hi)
      · exact mem_iUnion.mpr ⟨i, hi, hn⟩
    rw [e]; exact hO'.inter hcl.isOpen_compl
  have hsD : ∀ y, b.sectionMap y ∈ D := by
    intro y
    refine ⟨hs y, fun i hi => ?_⟩
    have hp : b.projection (b.sectionMap y) = y := b.projection_section y
    rw [hp] at hi
    refine (hOiT i _ (by rw [hp]; exact hi)).mpr ?_
    rw [← (τ i).zero y hi]
    exact (τ i).mem y hi 0
  have hDO : D ⊆ O := fun z hz => hO'O hz.1
  obtain ⟨Tη, hTη, hη⟩ := hA D hDO hD hsD
  have hηO : Tη ⊆ O := fun z hz => hDO (hTη hz).1
  have hηo := b.isOpen_of_isBundleOver hOc hηO hη
  have hηs : ∀ y ∈ A, b.sectionMap y ∈ Tη := by
    intro y hy
    obtain ⟨W, -, hyW, ⟨σ⟩⟩ := hη y hy
    rw [← σ.zero y ⟨hyW, hy⟩]
    exact σ.mem y ⟨hyW, hy⟩ 0
  let bd : ι → Set B := fun i => c.cell i ∩ A
  have hηT : ∀ i z, z ∈ Tη → b.projection z ∈ bd i → z ∈ T i := by
    intro i z hz hp
    exact (hOiT i z hp.1).mp ((hTη hz).1.2 i hp.1)
  have hbd : ∀ i, Nonempty (b.Trivial (Tη ∩ b.projection ⁻¹' bd i) (bd i)) := by
    intro i
    have : CompactSpace (bd i) :=
      isCompact_iff_compactSpace.mp ((c.isCompact_cell i).inter_right c.isClosed_base)
    have h₁ : IsOpen ((Subtype.val : b.projection ⁻¹' bd i → E) ⁻¹'
        (Tη ∩ b.projection ⁻¹' bd i)) := by
      have hc : Continuous fun z : b.projection ⁻¹' bd i =>
          (⟨z.1, z.2.2⟩ : b.projection ⁻¹' A) := continuous_subtype_val.subtype_mk _
      have := hηo.preimage hc
      convert this using 1
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, z.2⟩⟩
    have h₂ : IsOpen ((Subtype.val : b.projection ⁻¹' bd i → E) ⁻¹'
        (T i ∩ b.projection ⁻¹' bd i)) := by
      have := (hOio i).preimage (continuous_subtype_val :
        Continuous (Subtype.val : b.projection ⁻¹' bd i → E))
      convert this using 1
      ext z
      exact ⟨fun h => (hOiT i _ z.2.1).mpr h.1, fun h => ⟨(hOiT i _ z.2.1).mp h, z.2⟩⟩
    have hb : b.IsBundleOver (Tη ∩ b.projection ⁻¹' bd i) (bd i) := by
      intro y hy
      obtain ⟨W, hW, hyW, ⟨σ⟩⟩ := hη y hy.2
      exact ⟨W, hW, hyW, ⟨σ.mono (inter_subset_inter_right _ inter_subset_right)
        (fun z hz hp => ⟨hz, hp.2⟩) (fun z hz _ => hz.1)⟩⟩
    have τ₂ : b.Trivial (T i ∩ b.projection ⁻¹' bd i) (bd i) :=
      (τ i).mono inter_subset_left (fun z hz hp => ⟨hz, hp⟩) (fun z hz _ => hz.1)
    exact b.exists_trivial_of_subset (A := bd i) (T₁ := Tη ∩ b.projection ⁻¹' bd i)
      (T₂ := T i ∩ b.projection ⁻¹' bd i) (fun z hz => ⟨hηT i z hz.1 hz.2, hz.2⟩)
      (fun y hy => ⟨hηs y hy.2, show b.projection (b.sectionMap y) ∈ bd i from
        (b.projection_section y).symm ▸ hy⟩) h₁ h₂ hb τ₂
  let τbd : ∀ i, b.Trivial (Tη ∩ b.projection ⁻¹' bd i) (bd i) := fun i => (hbd i).some
  let k : ∀ i, B × (Fin n → ℝ) → Fin n → ℝ := fun i w => (τ i).coord ((τbd i).toFun w)
  have hbmem : ∀ i, ∀ y ∈ bd i, ∀ v, (τbd i).toFun (y, v) ∈ T i ∧
      b.projection ((τbd i).toFun (y, v)) = y := by
    intro i y hy v
    have hp := (τbd i).proj y hy v
    exact ⟨hηT i _ ((τbd i).mem y hy v).1 (by rw [hp]; exact hy), hp⟩
  have hkτ : ∀ i, ∀ y ∈ bd i, ∀ v, (τ i).toFun (y, k i (y, v)) = (τbd i).toFun (y, v) := by
    intro i y hy v
    have h := (τ i).toFun_coord _ (hbmem i y hy v).1 (by rw [(hbmem i y hy v).2]; exact hy.1)
    rwa [(hbmem i y hy v).2] at h
  have hkc : ∀ i, Continuous fun w : bd i × (Fin n → ℝ) => k i (w.1.1, w.2) := by
    intro i
    have h₁ : Continuous fun w : bd i × (Fin n → ℝ) => (τbd i).toFun (w.1.1, w.2) :=
      (τbd i).continuousOn_toFun.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun w => ⟨w.1.2, mem_univ _⟩
    exact (τ i).continuousOn_coord.comp_continuous h₁ fun w =>
      ⟨(hbmem i _ w.1.2 _).1, by
        change b.projection _ ∈ c.cell i
        rw [(hbmem i _ w.1.2 _).2]; exact w.1.2.1⟩
  have hkinj : ∀ i, ∀ y : bd i, Injective fun v => k i (y.1, v) := by
    intro i y v w h
    have h' := congrArg (fun a => (τ i).toFun (y.1, a)) h
    simp only [hkτ i _ y.2] at h'
    have := congrArg (τbd i).coord h'
    rwa [(τbd i).coord_toFun _ y.2, (τbd i).coord_toFun _ y.2] at this
  have hk0 : ∀ i, ∀ y : bd i, k i (y.1, 0) = 0 := by
    intro i y
    change (τ i).coord ((τbd i).toFun (y.1, 0)) = 0
    rw [(τbd i).zero _ y.2, ← (τ i).zero _ y.2.1, (τ i).coord_toFun _ y.2.1]
  let g : ∀ i, C(bd i, Kister.Embeddings n) := fun i =>
    ⟨fun y => ⟨(ContinuousMap.curry ⟨_, hkc i⟩) y, hkinj i y, hk0 i y⟩,
      (ContinuousMap.curry ⟨_, hkc i⟩).continuous.subtype_mk _⟩
  let t : ∀ i, c.cell i → unitInterval := fun i y =>
    projIcc 0 1 zero_le_one (2 * (1 - c.height i y.1))
  have htc : ∀ i, Continuous (t i) := fun i =>
    continuous_projIcc.comp (continuous_const.mul
      (continuous_const.sub (c.continuousOn_height i).domRestrict))
  have hhalf : ∀ i (y : c.cell i), y.1 ∈ A → 1 / 2 ≤ c.height i y.1 := fun i y hy => by
    rw [(c.height_eq_one i y.1 y.2).mpr hy]; norm_num
  have hK : ∀ i, ∃ K : Kister.Family n (c.cell i), ∀ (y : c.cell i) (hy : y.1 ∈ A),
      range (K y) = range (g i (⟨c.retraction i y.1,
        c.retraction_mem i y.1 y.2 (hhalf i y hy)⟩ : bd i)).1 := by
    intro i
    let Hi := {y : c.cell i // 1 / 2 ≤ c.height i y.1}
    let r : Hi → bd i := fun y =>
      ⟨c.retraction i y.1.1, c.retraction_mem i y.1.1 y.1.2 y.2⟩
    have hr : Continuous r :=
      ((c.continuousOn_retraction i).comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val)
        fun y => ⟨y.1.2, y.2⟩).subtype_mk _
    have hFc : ∀ (s : Hi → unitInterval), Continuous s →
        Continuous fun w : Hi × (Fin n → ℝ) => (F (g i (r w.1), s w.1)).1 w.2 := fun s hs =>
      continuous_eval.comp ((continuous_subtype_val.comp (F.continuous.comp
        ((((g i).continuous.comp (hr.comp continuous_fst))).prodMk
          (hs.comp continuous_fst)))).prodMk continuous_snd)
    let H₁ : Kister.Family n Hi :=
      ⟨fun y v => (F (g i (r y), 1)).1 v, hFc _ continuous_const,
        fun y => (F _).2.1, fun y => (F _).2.2⟩
    have hH₁ : ∀ y : Hi, Surjective (H₁ y) := fun y => hF₁ _
    let Kv : c.cell i → (Fin n → ℝ) → Fin n → ℝ := fun y v =>
      if h : 1 / 2 ≤ c.height i y.1 then
        (F (g i (r ⟨y, h⟩), t i y)).1 (H₁.inv ⟨y, h⟩ v) else v
    have hKv : ∀ (y : c.cell i) (h : 1 / 2 ≤ c.height i y.1) v,
        Kv y v = (F (g i (r ⟨y, h⟩), t i y)).1 (H₁.inv ⟨y, h⟩ v) := fun y h v =>
      dite_eq_left h
    have hKlow : ∀ (y : c.cell i) v, c.height i y.1 ≤ 1 / 2 → Kv y v = v := by
      intro y v h
      by_cases h' : 1 / 2 ≤ c.height i y.1
      swap
      · exact dite_eq_right h'
      have e : t i y = 1 := by
        refine projIcc_of_right_le _ ?_
        linarith
      rw [hKv y h', e]
      exact H₁.apply_inv (p := ⟨y, h'⟩) (hH₁ _ v)
    have hKc : Continuous fun w : c.cell i × (Fin n → ℝ) => Kv w.1 w.2 := by
      let P : Set (c.cell i × (Fin n → ℝ)) := {w | 1 / 2 ≤ c.height i w.1.1}
      let Q : Set (c.cell i × (Fin n → ℝ)) := {w | c.height i w.1.1 ≤ 1 / 2}
      have hhc : Continuous fun w : c.cell i × (Fin n → ℝ) => c.height i w.1.1 :=
        (c.continuousOn_height i).domRestrict.comp continuous_fst
      have hP : IsClosed P := isClosed_le continuous_const hhc
      have hQ : IsClosed Q := isClosed_le hhc continuous_const
      have cQ : ContinuousOn (fun w : c.cell i × (Fin n → ℝ) => Kv w.1 w.2) Q :=
        continuous_snd.continuousOn.congr fun w hw => hKlow w.1 w.2 hw
      have cP : ContinuousOn (fun w : c.cell i × (Fin n → ℝ) => Kv w.1 w.2) P := by
        rw [continuousOn_iff_continuous_domRestrict]
        let m : P → Hi × (Fin n → ℝ) := fun w => (⟨w.1.1, w.2⟩, w.1.2)
        have hm : Continuous m :=
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val)
        have hinv : Continuous fun w : Hi × (Fin n → ℝ) => H₁.inv w.1 w.2 :=
          H₁.continuousOn_inv.comp_continuous continuous_id fun w => hH₁ w.1 w.2
        have h2 : Continuous fun w : Hi × (Fin n → ℝ) =>
            (F (g i (r w.1), t i w.1.1)).1 (H₁.inv w.1 w.2) :=
          (hFc (fun y => t i y.1) ((htc i).comp continuous_subtype_val)).comp
            (continuous_fst.prodMk hinv)
        exact (h2.comp hm).congr fun w => (hKv w.1.1 w.2 w.1.2).symm
      have hU : P ∪ Q = univ := eq_univ_of_forall fun w =>
        le_total (1 / 2 : ℝ) (c.height i w.1.1)
      rw [← continuousOn_univ, ← hU]
      exact cP.union_of_isClosed cQ hP hQ
    have hKi : ∀ y, Injective (Kv y) := by
      intro y v w h
      by_cases h' : 1 / 2 ≤ c.height i y.1
      swap
      · rwa [show Kv y v = v from dite_eq_right h', show Kv y w = w from dite_eq_right h'] at h
      rw [hKv y h', hKv y h'] at h
      have := congrArg (H₁ ⟨y, h'⟩) ((F _).2.1 h)
      rwa [H₁.apply_inv (hH₁ _ v), H₁.apply_inv (hH₁ _ w)] at this
    have hKz : ∀ y, Kv y 0 = 0 := by
      intro y
      by_cases h' : 1 / 2 ≤ c.height i y.1
      swap
      · exact dite_eq_right h'
      rw [hKv y h', H₁.inv_zero, (F _).2.2]
    refine ⟨⟨Kv, hKc, hKi, hKz⟩, fun y hy => ?_⟩
    have h1 : c.height i y.1 = 1 := (c.height_eq_one i y.1 y.2).mpr hy
    have h' : 1 / 2 ≤ c.height i y.1 := by rw [h1]; norm_num
    have e : t i y = 0 := by
      refine projIcc_of_le_left _ ?_
      rw [h1]; norm_num
    have hsur : Surjective (H₁.inv ⟨y, h'⟩) := fun v =>
      ⟨H₁ ⟨y, h'⟩ v, H₁.inv_apply _ v⟩
    change range (Kv y) = range (g i (r ⟨y, h'⟩)).1
    have eK : Kv y = (g i (r ⟨y, h'⟩)).1 ∘ H₁.inv ⟨y, h'⟩ := by
      funext v
      rw [hKv y h', e, hF₀]
      rfl
    rw [eK]
    exact hsur.range_comp _
  choose K hKr using hK
  have hKinv : ∀ i, Continuous fun w : {w : c.cell i × (Fin n → ℝ) // w.2 ∈ range (K i w.1)} =>
      (K i).inv w.1.1 w.1.2 := fun i =>
    (K i).continuousOn_inv.comp_continuous continuous_subtype_val fun w => w.2
  let T' : ι → Set E := fun i => {z | ∃ h : b.projection z ∈ c.cell i,
    z ∈ T i ∧ (τ i).coord z ∈ range (K i ⟨_, h⟩)}
  let φ' : ∀ i, B × (Fin n → ℝ) → E := fun i w =>
    if h : w.1 ∈ c.cell i then (τ i).toFun (w.1, K i ⟨w.1, h⟩ w.2) else b.sectionMap w.1
  let ψ' : ∀ i, E → Fin n → ℝ := fun i z =>
    if h : b.projection z ∈ c.cell i then (K i).inv ⟨_, h⟩ ((τ i).coord z) else 0
  have hφ' : ∀ i y (h : y ∈ c.cell i) v, φ' i (y, v) = (τ i).toFun (y, K i ⟨y, h⟩ v) :=
    fun i y h v => dite_eq_left h
  have hψ' : ∀ i z (h : b.projection z ∈ c.cell i),
      ψ' i z = (K i).inv ⟨_, h⟩ ((τ i).coord z) := fun i z h => dite_eq_left h
  have hτ' : ∀ i, ∃ τ' : b.Trivial (T' i) (c.cell i), τ'.toFun = φ' i ∧ τ'.coord = ψ' i := by
    intro i
    have hmem : ∀ y ∈ c.cell i, ∀ v, φ' i (y, v) ∈ T' i := by
      intro y hy v
      rw [hφ' i y hy]
      have hp := (τ i).proj y hy (K i ⟨y, hy⟩ v)
      refine ⟨by rw [hp]; exact hy, (τ i).mem y hy _, ?_⟩
      rw [(τ i).coord_toFun y hy]
      have key : ∀ (y' : B) (h' : y' ∈ c.cell i), y' = y →
          K i ⟨y, hy⟩ v ∈ range (K i ⟨y', h'⟩) := by
        rintro y' h' rfl; exact mem_range_self v
      exact key _ _ hp
    have hproj : ∀ y ∈ c.cell i, ∀ v, b.projection (φ' i (y, v)) = y := fun y hy v => by
      rw [hφ' i y hy]; exact (τ i).proj y hy _
    refine ⟨⟨φ' i, ψ' i, ?_, ?_, hmem, hproj, fun y hy v => ?_, fun z hz hzA => ?_,
      fun y hy => ?_⟩, rfl, rfl⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      let m : ↥(c.cell i ×ˢ (univ : Set (Fin n → ℝ))) → c.cell i × (Fin n → ℝ) := fun w =>
        (⟨w.1.1, w.2.1⟩, w.1.2)
      have hm : Continuous m :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      have : Continuous fun w => (τ i).toFun ((m w).1.1, K i (m w).1 (m w).2) :=
        (τ i).continuousOn_toFun.comp_continuous
          ((continuous_subtype_val.comp (continuous_fst.comp hm)).prodMk
            ((K i).continuous_uncurry.comp hm)) fun w => ⟨(m w).1.2, mem_univ _⟩
      exact this.congr fun w => (hφ' i w.1.1 w.2.1 w.1.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have hco : Continuous fun z : ↥(T' i ∩ b.projection ⁻¹' c.cell i) => (τ i).coord z.1 :=
        (τ i).continuousOn_coord.comp_continuous continuous_subtype_val fun z =>
          ⟨z.2.1.2.1, z.2.2⟩
      let m : ↥(T' i ∩ b.projection ⁻¹' c.cell i) →
          {w : c.cell i × (Fin n → ℝ) // w.2 ∈ range (K i w.1)} := fun z =>
        ⟨(⟨b.projection z.1, z.2.2⟩, (τ i).coord z.1), z.2.1.2.2⟩
      have hm : Continuous m :=
        ((((b.projection.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          hco)).subtype_mk _
      exact ((hKinv i).comp hm).congr fun z => (hψ' i z.1 z.2.2).symm
    · have hp := hproj y hy v
      have h' : b.projection (φ' i (y, v)) ∈ c.cell i := by rw [hp]; exact hy
      rw [hψ' i _ h']
      have key : ∀ (y' : B) (h'' : y' ∈ c.cell i), y' = y →
          (K i).inv ⟨y', h''⟩ ((τ i).coord (φ' i (y, v))) = v := by
        rintro y' h'' rfl
        rw [hφ' i _ hy, (τ i).coord_toFun _ hy, (K i).inv_apply]
      exact key _ _ hp
    · obtain ⟨h, hzT, hzr⟩ := hz
      rw [hφ' i _ hzA, hψ' i z hzA, (K i).apply_inv hzr]
      exact (τ i).toFun_coord z hzT hzA
    · rw [hφ' i y hy, (K i).map_zero]
      exact (τ i).zero y hy
  choose τ' hτ'f hτ'c using hτ'
  have hbdK : ∀ i z, b.projection z ∈ bd i → (z ∈ T' i ↔ z ∈ Tη) := by
    intro i z hp
    have hr : c.retraction i (b.projection z) = b.projection z := c.retraction_eq i _ hp
    have hrange : ∀ u : Fin n → ℝ, u ∈ range (K i ⟨_, hp.1⟩) ↔
        ∃ v, k i (b.projection z, v) = u := by
      intro u
      rw [hKr i ⟨_, hp.1⟩ hp.2]
      have key : ∀ (q : B) (hq : q ∈ bd i), q = b.projection z →
          (u ∈ range (g i ⟨q, hq⟩).1 ↔ ∃ v, k i (b.projection z, v) = u) := by
        rintro q hq rfl; exact Iff.rfl
      exact key _ _ hr
    constructor
    · rintro ⟨h, hzT, hzr⟩
      obtain ⟨v, hv⟩ := (hrange _).mp hzr
      have e : (τbd i).toFun (b.projection z, v) = z := by
        rw [← hkτ i _ hp, hv]
        exact (τ i).toFun_coord z hzT hp.1
      exact e ▸ ((τbd i).mem _ hp v).1
    · intro hz
      have hzT := hηT i z hz hp
      have e : (τbd i).toFun (b.projection z, (τbd i).coord z) = z :=
        (τbd i).toFun_coord z ⟨hz, hp⟩ hp
      refine ⟨hp.1, hzT, (hrange _).mpr ⟨(τbd i).coord z, ?_⟩⟩
      exact congrArg (τ i).coord e
  let Tn : Set E := Tη ∪ ⋃ i, T' i
  have hTncell : ∀ i z, z ∈ Tn → b.projection z ∈ c.cell i → z ∈ T' i := by
    rintro i z (hz | hz) hp
    · exact (hbdK i z ⟨hp, (hTη hz).2⟩).mpr hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases hij : i = j
    · exact hij ▸ hj
    have hpj : b.projection z ∈ c.cell j := hj.choose
    have hA' : b.projection z ∈ A := c.inter_subset i j hij ⟨hp, hpj⟩
    exact (hbdK i z ⟨hp, hA'⟩).mpr ((hbdK j z ⟨hpj, hA'⟩).mp hj)
  have hTnA : ∀ z, z ∈ Tn → b.projection z ∈ A → z ∈ Tη := by
    rintro z (hz | hz) hp
    · exact hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact (hbdK j z ⟨hj.choose, hp⟩).mp hj
  refine ⟨Tn, ?_, fun x hx => ?_⟩
  · rintro z (hz | hz)
    · exact ⟨(hTη hz).1.1, Or.inl (hTη hz).2⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    obtain ⟨h, hzT, -⟩ := hj
    exact ⟨(hT j hzT).1, Or.inr (mem_iUnion.mpr ⟨j, h⟩)⟩
  by_cases hxA : x ∈ A
  swap
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hx.resolve_left hxA)
    let W : Set B := (A ∪ ⋃ j : {j // j ≠ i}, c.cell j.1)ᶜ
    have hW : IsOpen W := (c.isClosed_base.union
      ((c.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion
        fun j => (c.isCompact_cell j.1).isClosed)).isOpen_compl
    have hxW : x ∈ W := by
      rintro (h | h)
      · exact hxA h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact hxA (c.inter_subset i j.1 j.2.symm ⟨hi, hj⟩)
    have hsub : W ∩ (A ∪ ⋃ j, c.cell j) ⊆ c.cell i := by
      rintro y ⟨hyW, h | h⟩
      · exact absurd (Or.inl h) hyW
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      by_cases hij : j = i
      · exact hij ▸ hj
      exact absurd (Or.inr (mem_iUnion.mpr ⟨⟨j, hij⟩, hj⟩)) hyW
    exact ⟨W, hW, hxW, ⟨(τ' i).mono hsub
      (fun z hz _ => Or.inr (mem_iUnion.mpr ⟨i, hz⟩))
      (fun z hz hp => hTncell i z hz (hsub hp))⟩⟩
  obtain ⟨W₁, hW₁, hxW₁, ⟨h₁⟩⟩ := hη x hxA
  obtain ⟨N₀, hN₀, hfin⟩ := c.locallyFinite x
  have hnear : ∀ j, x ∈ c.cell j → ∃ N : Set B, IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, y ∈ c.cell j → 1 / 2 < c.height j y ∧ c.retraction j y ∈ W₁ := by
    intro j hj
    have h1 : c.height j x = 1 := (c.height_eq_one j x hj).mpr hxA
    have hr : c.retraction j x = x := c.retraction_eq j x ⟨hj, hxA⟩
    have e₁ : ∀ᶠ y in 𝓝[c.cell j] x, 1 / 2 < c.height j y :=
      (c.continuousOn_height j x hj).eventually
        (lt_mem_nhds (by rw [h1]; norm_num))
    have e₂ : ∀ᶠ y in 𝓝[c.cell j ∩ {y | 1 / 2 ≤ c.height j y}] x, c.retraction j y ∈ W₁ := by
      have hc := c.continuousOn_retraction j x ⟨hj, by
        change 1 / 2 ≤ c.height j x
        rw [h1]; norm_num⟩
      exact hc.eventually (hW₁.mem_nhds (by rw [hr]; exact hxW₁))
    have e₃ : ∀ᶠ y in 𝓝[c.cell j] x, 1 / 2 < c.height j y ∧ c.retraction j y ∈ W₁ := by
      rw [eventually_nhdsWithin_iff] at e₁ e₂ ⊢
      filter_upwards [e₁, e₂] with y a₁ a₂ hy
      exact ⟨a₁ hy, a₂ ⟨hy, (a₁ hy).le⟩⟩
    obtain ⟨N, h, hN, hxN⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp e₃)
    exact ⟨N, hN, hxN, h⟩
  choose N hN hxN hNp using hnear
  let J : Finset ι := hfin.toFinset
  let J' := {j : ι // j ∈ J ∧ x ∈ c.cell j}
  have : Finite J' := Finite.of_injective (β := J) (fun j => ⟨j.1, j.2.1⟩)
    fun a a' h => Subtype.ext (congrArg Subtype.val h :)
  let W : Set B := interior N₀ ∩ W₁ ∩ (⋂ j : J', N j.1 j.2.2) ∩
    (⋃ j : {j : ι // j ∈ J ∧ x ∉ c.cell j}, c.cell j.1)ᶜ
  have : Finite {j : ι // j ∈ J ∧ x ∉ c.cell j} :=
    Finite.of_injective (β := J) (fun j => ⟨j.1, j.2.1⟩)
      fun a a' h => Subtype.ext (congrArg Subtype.val h :)
  have hW : IsOpen W :=
    ((isOpen_interior.inter hW₁).inter (isOpen_iInter_of_finite fun j => hN _ _)).inter
      (isClosed_iUnion_of_finite fun j : {j : ι // j ∈ J ∧ x ∉ c.cell j} =>
        (c.isCompact_cell j.1).isClosed).isOpen_compl
  have hxW : x ∈ W := by
    refine ⟨⟨⟨mem_interior_iff_mem_nhds.mpr hN₀, hxW₁⟩, mem_iInter.mpr fun j => hxN _ _⟩, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact j.2.2 hj
  have hWcell : ∀ y ∈ W, ∀ j, y ∈ c.cell j → (j ∈ J ∧ x ∈ c.cell j) ∧
      1 / 2 < c.height j y ∧ c.retraction j y ∈ W₁ := by
    intro y hy j hj
    have hjJ : j ∈ J := hfin.mem_toFinset.mpr ⟨y, hj, interior_subset hy.1.1.1⟩
    have hxj : x ∈ c.cell j := by
      by_contra h
      exact hy.2 (mem_iUnion.mpr ⟨⟨j, hjJ, h⟩, hj⟩)
    exact ⟨⟨hjJ, hxj⟩, hNp j hxj y (mem_iInter.mp hy.1.2 ⟨j, hjJ, hxj⟩) hj⟩
  have hq : ∀ y ∈ W, ∀ j, y ∈ c.cell j →
      c.retraction j y ∈ bd j ∧ c.retraction j y ∈ W₁ ∩ A := by
    intro y hy j hj
    obtain ⟨-, h2, hw⟩ := hWcell y hy j hj
    have := c.retraction_mem j y hj h2.le
    exact ⟨this, hw, this.2⟩
  have hu : ∀ y ∈ W, ∀ j (hj : y ∈ c.cell j) v,
      h₁.toFun (c.retraction j y, v) ∈ T' j ∧
        b.projection (h₁.toFun (c.retraction j y, v)) = c.retraction j y := by
    intro y hy j hj v
    obtain ⟨hbdj, hwa⟩ := hq y hy j hj
    have hp := h₁.proj _ hwa v
    exact ⟨(hbdK j _ (by rw [hp]; exact hbdj)).mpr (h₁.mem _ hwa v), hp⟩
  let A' : Set B := W ∩ (A ∪ ⋃ j, c.cell j)
  let E₁ : ∀ j, B × (Fin n → ℝ) → E := fun j w =>
    (τ' j).toFun (w.1, (τ' j).coord (h₁.toFun (c.retraction j w.1, w.2)))
  let E₂ : ι → E → Fin n → ℝ := fun j z =>
    h₁.coord ((τ' j).toFun (c.retraction j (b.projection z), (τ' j).coord z))
  have hE₁A : ∀ y ∈ W, ∀ j (hj : y ∈ c.cell j), y ∈ A → ∀ v, E₁ j (y, v) = h₁.toFun (y, v) := by
    intro y hy j hj hyA v
    have hr : c.retraction j y = y := c.retraction_eq j y ⟨hj, hyA⟩
    have hu' := hu y hy j hj v
    rw [hr] at hu'
    change (τ' j).toFun (y, (τ' j).coord (h₁.toFun (c.retraction j y, v))) = _
    rw [hr]
    have h := (τ' j).toFun_coord _ hu'.1 (by rw [hu'.2]; exact hj)
    rwa [hu'.2] at h
  have hE₂A : ∀ j z, z ∈ T' j → b.projection z ∈ c.cell j → b.projection z ∈ A →
      E₂ j z = h₁.coord z := by
    intro j z hz hzj hzA
    have hr : c.retraction j (b.projection z) = b.projection z :=
      c.retraction_eq j _ ⟨hzj, hzA⟩
    change h₁.coord ((τ' j).toFun (c.retraction j (b.projection z), (τ' j).coord z)) = _
    rw [hr, (τ' j).toFun_coord z hz hzj]
  have hcell : ∀ y, y ∈ A' → y ∉ A → ∃ j, y ∈ c.cell j := fun y hy hyA =>
    mem_iUnion.mp (hy.2.resolve_left hyA)
  let φ : B × (Fin n → ℝ) → E := fun w =>
    if w.1 ∈ A then h₁.toFun w
    else if h : ∃ j, w.1 ∈ c.cell j then E₁ h.choose w else b.sectionMap w.1
  let ψ : E → Fin n → ℝ := fun z =>
    if b.projection z ∈ A then h₁.coord z
    else if h : ∃ j, b.projection z ∈ c.cell j then E₂ h.choose z else 0
  have hchoose : ∀ (y : B), y ∉ A → ∀ j (hj : y ∈ c.cell j) (h : ∃ j, y ∈ c.cell j),
      h.choose = j := by
    intro y hyA j hj h
    by_contra hne
    exact hyA (c.inter_subset _ _ hne ⟨h.choose_spec, hj⟩)
  have hφA : ∀ y ∈ A, ∀ v, φ (y, v) = h₁.toFun (y, v) := fun y hy v => ite_eq_left hy
  have hφj : ∀ y ∈ W, ∀ j, y ∈ c.cell j → ∀ v, φ (y, v) = E₁ j (y, v) := by
    intro y hy j hj v
    by_cases hyA : y ∈ A
    · rw [hφA y hyA, hE₁A y hy j hj hyA]
    have hex : ∃ j, y ∈ c.cell j := ⟨j, hj⟩
    change (if y ∈ A then _ else _) = _
    rw [ite_eq_right hyA, dite_eq_left hex, hchoose y hyA j hj hex]
  have hψA : ∀ z, b.projection z ∈ A → ψ z = h₁.coord z := fun z hz => ite_eq_left hz
  have hψj : ∀ z j, z ∈ T' j → b.projection z ∈ c.cell j → ψ z = E₂ j z := by
    intro z j hz hj
    by_cases hzA : b.projection z ∈ A
    · rw [hψA z hzA, hE₂A j z hz hj hzA]
    have hex : ∃ j, b.projection z ∈ c.cell j := ⟨j, hj⟩
    change (if b.projection z ∈ A then _ else _) = _
    rw [ite_eq_right hzA, dite_eq_left hex, hchoose _ hzA j hj hex]
  have hE₁mem : ∀ y ∈ W, ∀ j, y ∈ c.cell j → ∀ v,
      E₁ j (y, v) ∈ T' j ∧ b.projection (E₁ j (y, v)) = y := fun y _ j hj v =>
    ⟨(τ' j).mem y hj _, (τ' j).proj y hj _⟩
  have hφmem : ∀ y ∈ A', ∀ v, φ (y, v) ∈ Tn ∧ b.projection (φ (y, v)) = y := by
    intro y hy v
    by_cases hyA : y ∈ A
    · rw [hφA y hyA]
      exact ⟨Or.inl (h₁.mem y ⟨hy.1.1.1.2, hyA⟩ v), h₁.proj y ⟨hy.1.1.1.2, hyA⟩ v⟩
    obtain ⟨j, hj⟩ := hcell y hy hyA
    rw [hφj y hy.1 j hj]
    exact ⟨Or.inr (mem_iUnion.mpr ⟨j, (hE₁mem y hy.1 j hj v).1⟩), (hE₁mem y hy.1 j hj v).2⟩
  have hsub : A' ⊆ A ∪ ⋃ j : J', c.cell j.1 := by
    rintro y ⟨hyW, hyA | h⟩
    · exact Or.inl hyA
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨⟨j, (hWcell y hyW j hj).1⟩, hj⟩)
  have hφc : ContinuousOn φ (A' ×ˢ univ) := by
    let C : Option J' → Set (B × (Fin n → ℝ)) := fun o =>
      o.elim (Prod.fst ⁻¹' A) fun j => Prod.fst ⁻¹' c.cell j.1
    refine continuousOn_of_finite_closed_cover C (fun o => ?_) (fun w hw => ?_) fun o => ?_
    · cases o with
      | none => exact c.isClosed_base.preimage continuous_fst
      | some j => exact (c.isCompact_cell j.1).isClosed.preimage continuous_fst
    · rcases hsub hw.1 with h | h
      · exact mem_iUnion.mpr ⟨none, h⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some j, hj⟩
    cases o with
    | none =>
      refine (h₁.continuousOn_toFun.mono fun w hw => ?_).congr fun w hw => hφA w.1 hw.2 w.2
      exact ⟨⟨hw.1.1.1.1.1.2, hw.2⟩, mem_univ _⟩
    | some j =>
      let S : Set (B × (Fin n → ℝ)) := A' ×ˢ univ ∩ Prod.fst ⁻¹' c.cell j.1
      change ContinuousOn φ S
      have hS : ∀ w ∈ S, w.1 ∈ W ∧ w.1 ∈ c.cell j.1 := fun w hw => ⟨hw.1.1.1, hw.2⟩
      have c₁ : ContinuousOn (fun w : B × (Fin n → ℝ) => c.retraction j.1 w.1) S :=
        (c.continuousOn_retraction j.1).comp continuous_fst.continuousOn fun w hw =>
          ⟨(hS w hw).2, (hWcell _ (hS w hw).1 _ (hS w hw).2).2.1.le⟩
      have c₂ : ContinuousOn (fun w => h₁.toFun (c.retraction j.1 w.1, w.2)) S :=
        h₁.continuousOn_toFun.comp (c₁.prodMk continuous_snd.continuousOn) fun w hw =>
          ⟨(hq _ (hS w hw).1 _ (hS w hw).2).2, mem_univ _⟩
      have c₃ : ContinuousOn (fun w => (τ' j.1).coord
          (h₁.toFun (c.retraction j.1 w.1, w.2))) S :=
        (τ' j.1).continuousOn_coord.comp c₂ fun w hw =>
          ⟨(hu _ (hS w hw).1 _ (hS w hw).2 _).1, by
            change b.projection _ ∈ c.cell j.1
            rw [(hu _ (hS w hw).1 _ (hS w hw).2 _).2]
            exact (hq _ (hS w hw).1 _ (hS w hw).2).1.1⟩
      have c₄ : ContinuousOn (E₁ j.1) S :=
        (τ' j.1).continuousOn_toFun.comp (continuous_fst.continuousOn.prodMk c₃) fun w hw =>
          ⟨(hS w hw).2, mem_univ _⟩
      exact c₄.congr fun w hw => hφj w.1 (hS w hw).1 j.1 (hS w hw).2 w.2
  have hψc : ContinuousOn ψ (Tn ∩ b.projection ⁻¹' A') := by
    let C : Option J' → Set E := fun o =>
      o.elim (b.projection ⁻¹' A) fun j => b.projection ⁻¹' c.cell j.1
    refine continuousOn_of_finite_closed_cover C (fun o => ?_) (fun z hz => ?_) fun o => ?_
    · cases o with
      | none => exact c.isClosed_base.preimage b.projection.continuous
      | some j => exact (c.isCompact_cell j.1).isClosed.preimage b.projection.continuous
    · rcases hsub hz.2 with h | h
      · exact mem_iUnion.mpr ⟨none, h⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some j, hj⟩
    cases o with
    | none =>
      refine (h₁.continuousOn_coord.mono fun z hz => ?_).congr fun z hz => hψA z hz.2
      exact ⟨hTnA z hz.1.1 hz.2, hz.1.2.1.1.1.2, hz.2⟩
    | some j =>
      let S : Set E := Tn ∩ b.projection ⁻¹' A' ∩ b.projection ⁻¹' c.cell j.1
      change ContinuousOn ψ S
      have hS : ∀ z ∈ S, b.projection z ∈ W ∧ b.projection z ∈ c.cell j.1 ∧ z ∈ T' j.1 :=
        fun z hz => ⟨hz.1.2.1, hz.2, hTncell j.1 z hz.1.1 hz.2⟩
      have c₁ : ContinuousOn (fun z => c.retraction j.1 (b.projection z)) S :=
        (c.continuousOn_retraction j.1).comp b.projection.continuous.continuousOn fun z hz =>
          ⟨(hS z hz).2.1, (hWcell _ (hS z hz).1 _ (hS z hz).2.1).2.1.le⟩
      have c₂ : ContinuousOn (τ' j.1).coord S :=
        (τ' j.1).continuousOn_coord.mono fun z hz => ⟨(hS z hz).2.2, (hS z hz).2.1⟩
      have c₃ : ContinuousOn (fun z => (τ' j.1).toFun
          (c.retraction j.1 (b.projection z), (τ' j.1).coord z)) S :=
        (τ' j.1).continuousOn_toFun.comp (c₁.prodMk c₂) fun z hz =>
          ⟨(hq _ (hS z hz).1 _ (hS z hz).2.1).1.1, mem_univ _⟩
      have c₄ : ContinuousOn (E₂ j.1) S := by
        refine h₁.continuousOn_coord.comp c₃ fun z hz => ?_
        obtain ⟨hbdj, hwa⟩ := hq _ (hS z hz).1 _ (hS z hz).2.1
        have hp := (τ' j.1).proj _ hbdj.1 ((τ' j.1).coord z)
        refine ⟨(hbdK j.1 _ (by rw [hp]; exact hbdj)).mp ((τ' j.1).mem _ hbdj.1 _), ?_⟩
        change b.projection _ ∈ W₁ ∩ A
        rw [hp]; exact hwa
      exact c₄.congr fun z hz => hψj z j.1 (hS z hz).2.2 (hS z hz).2.1
  refine ⟨W, hW, hxW, ⟨⟨φ, ψ, hφc, hψc, fun y hy v => (hφmem y hy v).1,
    fun y hy v => (hφmem y hy v).2, fun y hy v => ?_, fun z hz hzA => ?_, fun y hy => ?_⟩⟩⟩
  · by_cases hyA : y ∈ A
    · rw [hφA y hyA, hψA _ (by rw [h₁.proj y ⟨hy.1.1.1.2, hyA⟩]; exact hyA)]
      exact h₁.coord_toFun y ⟨hy.1.1.1.2, hyA⟩ v
    obtain ⟨j, hj⟩ := hcell y hy hyA
    rw [hφj y hy.1 j hj]
    have hm := hE₁mem y hy.1 j hj v
    rw [hψj _ j hm.1 (by rw [hm.2]; exact hj)]
    change h₁.coord ((τ' j).toFun (c.retraction j (b.projection (E₁ j (y, v))),
      (τ' j).coord (E₁ j (y, v)))) = v
    rw [hm.2]
    have e : (τ' j).coord (E₁ j (y, v)) = (τ' j).coord (h₁.toFun (c.retraction j y, v)) :=
      (τ' j).coord_toFun y hj _
    obtain ⟨hbdj, hwa⟩ := hq y hy.1 j hj
    have hu' := hu y hy.1 j hj v
    have h := (τ' j).toFun_coord _ hu'.1 (by rw [hu'.2]; exact hbdj.1)
    rw [hu'.2] at h
    rw [e, h]
    exact h₁.coord_toFun _ hwa v
  · by_cases hyA : b.projection z ∈ A
    · rw [hψA z hyA, hφA _ hyA]
      exact h₁.toFun_coord z (hTnA z hz hyA) ⟨hzA.1.1.1.2, hyA⟩
    obtain ⟨j, hj⟩ := hcell _ hzA hyA
    have hzT := hTncell j z hz hj
    rw [hψj z j hzT hj, hφj _ hzA.1 j hj]
    obtain ⟨hbdj, hwa⟩ := hq _ hzA.1 j hj
    let u := (τ' j).toFun (c.retraction j (b.projection z), (τ' j).coord z)
    have hup : b.projection u = c.retraction j (b.projection z) := (τ' j).proj _ hbdj.1 _
    have huη : u ∈ Tη :=
      (hbdK j u (by rw [hup]; exact hbdj)).mp ((τ' j).mem _ hbdj.1 _)
    have h := h₁.toFun_coord u huη (by rw [hup]; exact hwa)
    rw [hup] at h
    change (τ' j).toFun (b.projection z,
      (τ' j).coord (h₁.toFun (c.retraction j (b.projection z), h₁.coord u))) = z
    rw [h]
    have e : (τ' j).coord u = (τ' j).coord z := (τ' j).coord_toFun _ hbdj.1 _
    rw [e]
    exact (τ' j).toFun_coord z hzT hj
  · by_cases hyA : y ∈ A
    · rw [hφA y hyA]
      exact h₁.zero y ⟨hy.1.1.1.2, hyA⟩
    obtain ⟨j, hj⟩ := hcell y hy hyA
    rw [hφj y hy.1 j hj]
    obtain ⟨hbdj, hwa⟩ := hq y hy.1 j hj
    have e : (τ' j).coord (h₁.toFun (c.retraction j y, 0)) = 0 := by
      rw [h₁.zero _ hwa, ← (τ' j).zero _ hbdj.1]
      exact (τ' j).coord_toFun _ hbdj.1 0
    change (τ' j).toFun (y, (τ' j).coord (h₁.toFun (c.retraction j y, 0))) = _
    rw [e]
    exact (τ' j).zero y hj

end Novikov.TopologicalMicrobundle
