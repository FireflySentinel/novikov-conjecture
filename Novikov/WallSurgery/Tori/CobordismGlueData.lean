module

public import Novikov.WallSurgery.Tori.CobordismGlueManifold
public import Novikov.WallSurgery.Realization.ComposeCobordism
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere CompactManifold)
open _root_.Novikov.WallSurgery.Normal (liftTo eventually_liftTo contMDiffAt_liftTo
  contMDiffAt_interval)
open _root_.Novikov.WallSurgery.Realization

variable {k n : ℕ}

theorem isLocalDiffeomorph_sumInl {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] :
    IsLocalDiffeomorph I I ∞ (Sum.inl : M → M ⊕ M') := fun x => by
  let Φ : PartialDiffeomorph I I M (M ⊕ M') ∞ := {
    toFun := Sum.inl
    invFun := Sum.elim id fun _ => x
    source := univ
    target := range Sum.inl
    map_source' := fun _ _ => mem_range_self _
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun _ _ => rfl
    right_inv' := fun w ⟨z, e⟩ => by rw [← e]; rfl
    open_source := isOpen_univ
    open_target := isOpen_range_inl
    contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
    contMDiffOn_invFun := (ContMDiff.sumElim contMDiff_id contMDiff_const).contMDiffOn }
  exact Φ.isLocalDiffeomorphAt I I ∞ (mem_univ x)

theorem isLocalDiffeomorph_sumInr {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] :
    IsLocalDiffeomorph I I ∞ (Sum.inr : M' → M ⊕ M') := fun x => by
  let Φ : PartialDiffeomorph I I M' (M ⊕ M') ∞ := {
    toFun := Sum.inr
    invFun := Sum.elim (fun _ => x) id
    source := univ
    target := range Sum.inr
    map_source' := fun _ _ => mem_range_self _
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun _ _ => rfl
    right_inv' := fun w ⟨z, e⟩ => by rw [← e]; rfl
    open_source := isOpen_univ
    open_target := isOpen_range_inr
    contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
    contMDiffOn_invFun := (ContMDiff.sumElim contMDiff_const contMDiff_id).contMDiffOn }
  exact Φ.isLocalDiffeomorphAt I I ∞ (mem_univ x)

theorem trans_lift {E H A B N V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace N] [ChartedSpace H N]
    {e : A → V} {e' : B → V} {w : A} {z : B} (h : Trans I e e' w z) {ι : A → N} {π : N → A}
    (hπ : ContMDiff I I ∞ π) (hπι : ∀ a, π (ι a) = a) (hι : IsOpenEmbedding ι) {ι' : B → N}
    (hι' : ContMDiff I I ∞ ι') {f f' : N → V} (hf : ∀ a, f (ι a) = e a)
    (hf' : ∀ b, f' (ι' b) = e' b) : Trans I f f' (ι w) (ι' z) := by
  obtain ⟨g, hg, hgw, hge⟩ := h
  refine ⟨ι' ∘ g ∘ π, ?_, ?_, ?_⟩
  · refine hι'.contMDiffAt.comp _ ?_
    exact ContMDiffAt.comp_of_eq hg hπ.contMDiffAt (hπι w)
  · change ι' (g (π (ι w))) = ι' z
    rw [hπι, hgw]
  · rw [← hι.map_nhds_eq, eventually_map]
    filter_upwards [hge] with a ha
    change f' (ι' (g (π (ι a)))) = f (ι a)
    rw [hπι, hf', hf, ha]

theorem isOpenEmbedding_image {A N V : Type*} [TopologicalSpace A] [TopologicalSpace N]
    [TopologicalSpace V] {ι : A → N} (hι : IsOpenEmbedding ι) (U : Set A) {f : N → V} {e : A → V}
    (h : ∀ a, f (ι a) = e a) (he : IsOpenEmbedding fun a : U => e a) :
    IsOpenEmbedding fun x : (ι '' U) => f x := by
  have h1 : (fun x : (ι '' U) => f x) =
      (fun a : U => e a) ∘ (hι.isEmbedding.homeomorphImage U).symm := by
    funext x
    obtain ⟨a, rfl⟩ := (hι.isEmbedding.homeomorphImage U).surjective x
    rw [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact h a.1
  rw [h1]
  exact he.comp (hι.isEmbedding.homeomorphImage U).symm.isOpenEmbedding

theorem isLocalDiffeomorphAt_of_piece {E H A N V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace N] [ChartedSpace H N] [TopologicalSpace V]
    [ChartedSpace H V] {ι : A → N} (hι : IsLocalDiffeomorph I I ∞ ι) (O : Opens N) {f : N → V}
    (hf : IsLocalDiffeomorph I I ∞ fun x : O => f x) {e : A → V} (h : ∀ a, f (ι a) = e a)
    {a : A} (ha : ∀ᶠ b in 𝓝 a, ι b ∈ O) : IsLocalDiffeomorphAt I I ∞ e a := by
  have ha0 : ι a ∈ O := ha.self_of_nhds
  have hv := isLocalDiffeomorphAt_opensVal (I := I) O ⟨ι a, ha0⟩
  have hinv := hv.localInverse_isLocalDiffeomorphAt
  have hev : ∀ᶠ b in 𝓝 a, (hv.localInverse (ι b)).1 = ι b :=
    (hι a).contMDiffAt.continuousAt.eventually hv.localInverse_eventuallyEq_right
  refine isLocalDiffeomorphAt_chain (I₂ := I) (I₃ := I) inferInstance inferInstance
    inferInstance inferInstance ι hv.localInverse (fun x : O => f x) (hι a) hinv (hf _) ?_
  filter_upwards [hev] with b hb
  rw [hb, h]

namespace GlueData

variable {y y' y'' : StructureRep k n} {c : Cobordism y y'} {c' : Cobordism y' y''}
  (D : GlueData c c')

abbrev Total (_ : GlueData c c') := c.data.2.manifold ⊕ c'.data.2.manifold

def piece : Fin 4 → Opens D.Total :=
  ![⟨Sum.inl '' D.U0, isOpenMap_inl _ D.isOpen_U0⟩,
    ⟨Sum.inr '' D.U1, isOpenMap_inr _ D.isOpen_U1⟩,
    ⟨Sum.inl '' D.U2, isOpenMap_inl _ D.isOpen_U2⟩,
    ⟨Sum.inl '' D.U3, isOpenMap_inl _ D.isOpen_U3⟩]

def pieceMap : Fin 4 → D.Total → D.Space :=
  ![Sum.elim D.inl D.inr, Sum.elim D.inl D.inr, Sum.elim D.e2 D.inr, Sum.elim D.e3 D.inr]

theorem isOpenEmbedding_piece (i : Fin 4) :
    IsOpenEmbedding fun x : D.piece i => D.pieceMap i x := by
  fin_cases i
  · exact isOpenEmbedding_image IsOpenEmbedding.inl D.U0 (fun _ => rfl) D.isOpenEmbedding_e0
  · exact isOpenEmbedding_image IsOpenEmbedding.inr D.U1 (fun _ => rfl) D.isOpenEmbedding_e1
  · exact isOpenEmbedding_image IsOpenEmbedding.inl D.U2 (fun _ => rfl) D.isOpenEmbedding_e2
  · exact isOpenEmbedding_image IsOpenEmbedding.inl D.U3 (fun _ => rfl) D.isOpenEmbedding_e3

theorem exists_of_notMem_U0 {w : c.data.2.manifold} (hw : w ∉ D.U0) : ∃ q, w = D.u q := by
  obtain ⟨q, hq⟩ := not_not.1 hw
  exact ⟨q, hq.symm⟩

theorem u_of_inner {q : y'.manifold} (hq : q ∈ D.inner) :
    ∃ p ∈ D.P4, (p.2 : ℝ) = 1 / 4 ∧ p.1 = q ∧ D.e3 (D.κ p) = D.inl (D.u q) := by
  set τ : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩ with hτ
  have hv : (τ : ℝ) = 1 / 4 := rfl
  have hp : (q, τ) ∈ D.P4 := ⟨hq, by rw [hv]; norm_num, by rw [hv]; norm_num⟩
  refine ⟨(q, τ), hp, hv, rfl, ?_⟩
  rw [D.e3_κ hp, D.seam_of_nonpos _ (by rw [hv]; norm_num),
    show -(2 * ((q, τ).2 : ℝ) - 1 / 2) = 0 by rw [hv]; norm_num, projIcc_left]
  exact congrArg D.inl (D.hκ.zero q)

theorem u_of_notMem_inner {q : y'.manifold} (hq : q ∉ D.inner) :
    ∃ b : BandDomain k n, dep b = 0 ∧ sig b = 0 ∧ D.C b = D.u q := by
  obtain ⟨a, ha, hs⟩ := exists_of_notMem_inner (D := D) hq
  have h0 : |(0 : ℝ)| < 1 / 2 := by norm_num
  refine ⟨bandPoint a.1.1 a.1.2.1 0 0 h0 le_rfl one_pos, rfl, sig_bandPoint .., ?_⟩
  rw [D.C_face _ _ le_rfl (by norm_num) le_rfl (by norm_num) h0 one_pos]
  have e : faceColl a.1.1 a.1.2.1 0 le_rfl one_pos = a :=
    Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext hs.symm)))
  rw [e, ha]
  exact D.hκ.zero q

theorem phiBand_of_dep_eq_zero {b : BandDomain k n} (hd : dep b = 0) (hs : sig b ≤ 0) :
    phiBand b = b := by
  have e₁ : foldSig (sig b) (dep b / 4) = sig b := by
    rw [hd, zero_div, foldSig, zero_pow two_ne_zero, zero_sub, add_zero, ← neg_sq (sig b),
      Real.sqrt_sq (neg_nonneg.2 hs), neg_sq]
    rcases eq_or_lt_of_le hs with h | h
    · rw [h]
      norm_num
    · field_simp [h.ne]
  have e₂ : foldDep (sig b) (dep b / 4) = dep b := by
    rw [hd, zero_div, foldDep, mul_zero, zero_div]
  refine Eq.trans (Subtype.ext ?_) (bandPoint_eta b)
  exact Prod.ext (congrArg (faceSphere (dirn b)) e₁) (Prod.ext rfl (Subtype.ext e₂))

theorem γ_of_dep_eq_zero {b : BandDomain k n} (hd : dep b = 0) (hs : sig b ≤ 0) :
    D.γ b = D.inl (D.C b) := by
  rw [D.γ_of_nonpos hs, phiBand_of_dep_eq_zero hd hs]

theorem cover (x : D.Space) : ∃ i, x ∈ range fun z : D.piece i => D.pieceMap i z := by
  have left : ∀ w, ∃ i, D.inl w ∈ range fun z : D.piece i => D.pieceMap i z := by
    intro w
    by_cases hw : w ∈ D.U0
    · exact ⟨0, ⟨Sum.inl w, mem_image_of_mem _ hw⟩, rfl⟩
    obtain ⟨q, rfl⟩ := D.exists_of_notMem_U0 hw
    by_cases hq : q ∈ D.inner
    · obtain ⟨p, hp, -, -, e⟩ := D.u_of_inner hq
      exact ⟨3, ⟨Sum.inl (D.κ p), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩, e⟩
    obtain ⟨b, hd, hs, e⟩ := D.u_of_notMem_inner hq
    refine ⟨2, ⟨Sum.inl (D.C b), mem_image_of_mem _ (mem_range_self _)⟩, ?_⟩
    change D.e2 (D.C b) = _
    rw [D.e2_C, D.γ_of_dep_eq_zero hd hs.le, e]
  rcases D.inl_or_inr x with ⟨w, rfl⟩ | ⟨w', rfl⟩
  · exact left w
  by_cases hw : w' ∈ D.U1
  · exact ⟨1, ⟨Sum.inr w', mem_image_of_mem _ hw⟩, rfl⟩
  obtain ⟨q, hq⟩ := not_not.1 hw
  rw [← hq, ← D.inl_u]
  exact left _

theorem seam_eq_u {a : BandDomain k n} {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    (hs : sig a = 0) (h : D.γ a = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2)) : (p.2 : ℝ) = 1 / 4 := by
  have h1 : D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2) = D.inl (D.C (phiBand a)) := by
    rw [← h]
    exact D.γ_of_nonpos hs.le
  have h2 : D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2) = D.inr (D.C' (phiBand a)) := by
    rw [← h]
    exact D.γ_of_nonneg hs.ge
  have t := abs_lt_of_mem_half (D.half_mem hp)
  have l := ((D.seam_eq_inl t).1 h1).1
  have r := ((D.seam_eq_inr t).1 h2).1
  linarith

theorem sig_eq_zero_of_seam {a : BandDomain k n} {p : y'.manifold × unitInterval}
    (h : D.γ a = D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2)) (hτ : (p.2 : ℝ) = 1 / 4) : sig a = 0 := by
  have e : D.γ a = D.inl (D.u p.1) := by
    rw [h, hτ, D.seam_of_nonpos _ (by norm_num),
      show -(2 * (1 / 4 : ℝ) - 1 / 2) = 0 by norm_num, projIcc_left]
    exact congrArg D.inl (D.hκ.zero p.1)
  exact le_antisymm (D.γ_eq_inl.1 e).1 (D.γ_eq_inr.1 (e.trans (D.inl_u _))).1

theorem trans_23 {a : BandDomain k n} {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    (h : D.e2 (D.C a) = D.e3 (D.κ p)) :
    Trans (manifoldModel (k + 1 + n)) D.e2 D.e3 (D.C a) (D.κ p) := by
  have h' := h
  rw [D.e2_C, D.e3_κ hp] at h'
  rcases lt_trichotomy (sig a) 0 with hs | hs | hs
  · have e : D.γ a = D.inl (D.C (phiBand a)) := D.γ_of_nonpos hs.le
    have hw : D.C (phiBand a) ∈ D.U0 := fun ⟨q, hq⟩ => by
      rw [← hq] at e
      exact hs.not_ge (D.γ_eq_inr.1 (e.trans (D.inl_u q))).1
    exact (D.trans_20 hw e.symm).comp (D.trans_03 hw hp (by rw [← e, ← D.e2_C]; exact h))
  · exact D.trans_23_seam hp hs h' (D.seam_eq_u hp hs h')
  · have e : D.γ a = D.inr (D.C' (phiBand a)) := D.γ_of_nonneg hs.le
    have hw : D.C' (phiBand a) ∈ D.U1 := fun ⟨q, hq⟩ => by
      rw [← hq] at e
      exact hs.not_ge (D.γ_eq_inl.1 (e.trans (D.inl_u q).symm)).1
    exact (D.trans_21 hw e.symm).comp (D.trans_13 hw hp (by rw [← e, ← D.e2_C]; exact h))

theorem trans_32 {a : BandDomain k n} {p : y'.manifold × unitInterval} (hp : p ∈ D.P4)
    (h : D.e3 (D.κ p) = D.e2 (D.C a)) :
    Trans (manifoldModel (k + 1 + n)) D.e3 D.e2 (D.κ p) (D.C a) := by
  have h' := h.symm
  rw [D.e2_C, D.e3_κ hp] at h'
  have t := abs_lt_of_mem_half (D.half_mem hp)
  have m1 := hp.2.1
  have m2 := hp.2.2
  rcases lt_trichotomy (2 * (p.2 : ℝ) - 1 / 2) 0 with hs | hs | hs
  · have e : D.e3 (D.κ p) = D.inl (D.κ (p.1, projIcc 0 1 zero_le_one
        (-(2 * (p.2 : ℝ) - 1 / 2)))) := by
      rw [D.e3_κ hp]
      exact D.seam_of_nonpos _ hs.le
    have hw : D.κ (p.1, projIcc 0 1 zero_le_one (-(2 * (p.2 : ℝ) - 1 / 2))) ∈ D.U0 :=
      fun ⟨q, hq⟩ => by
        have h3 : D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2) = D.inr (D.l q) := by
          rw [← D.e3_κ hp, e, ← hq]
          exact D.inl_u q
        exact hs.not_ge ((D.seam_eq_inr t).1 h3).1
    exact (D.trans_30 hw hp e.symm).comp (D.trans_02 hw (by rw [← e, ← D.e2_C]; exact h))
  · have hτ : (p.2 : ℝ) = 1 / 4 := by linarith
    exact D.trans_32_seam hp (D.sig_eq_zero_of_seam h' hτ) h' hτ
  · have e : D.e3 (D.κ p) = D.inr (D.κ' (p.1, projIcc 0 1 zero_le_one
        (2 * (p.2 : ℝ) - 1 / 2))) := by
      rw [D.e3_κ hp]
      exact D.seam_of_nonneg _ hs.le
    have hw : D.κ' (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1 / 2)) ∈ D.U1 :=
      fun ⟨q, hq⟩ => by
        have h3 : D.seam p.1 (2 * (p.2 : ℝ) - 1 / 2) = D.inl (D.u q) := by
          rw [← D.e3_κ hp, e, ← hq]
          exact (D.inl_u q).symm
        exact hs.not_ge ((D.seam_eq_inl t).1 h3).1
    exact (D.trans_31 hw hp e.symm).comp (D.trans_12 hw (by rw [← e, ← D.e2_C]; exact h))

theorem trans_piece (i j : Fin 4) (x y : D.Total) (hx : x ∈ D.piece i) (hy : y ∈ D.piece j)
    (h : D.pieceMap i x = D.pieceMap j y) :
    Trans (manifoldModel (k + 1 + n)) (D.pieceMap i) (D.pieceMap j) x y := by
  have self : ∀ i : Fin 4, ∀ x y : D.Total, x ∈ D.piece i → y ∈ D.piece i →
      D.pieceMap i x = D.pieceMap i y →
      Trans (manifoldModel (k + 1 + n)) (D.pieceMap i) (D.pieceMap i) x y := by
    intro i x y hx hy h
    have e : x = y := congrArg Subtype.val ((D.isOpenEmbedding_piece i).injective
      (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
    exact ⟨id, contMDiffAt_id, e, Eventually.of_forall fun _ => rfl⟩
  have πl : ∀ w0 : c.data.2.manifold, ContMDiff (manifoldModel (k + 1 + n))
      (manifoldModel (k + 1 + n)) ∞ (Sum.elim id (fun _ => w0) : D.Total → _) := fun w0 =>
    ContMDiff.sumElim contMDiff_id contMDiff_const
  have πr : ∀ w0 : c'.data.2.manifold, ContMDiff (manifoldModel (k + 1 + n))
      (manifoldModel (k + 1 + n)) ∞ (Sum.elim (fun _ => w0) id : D.Total → _) := fun w0 =>
    ContMDiff.sumElim contMDiff_const contMDiff_id
  have ll : ∀ {e e' : c.data.2.manifold → D.Space} {f f' : D.Total → D.Space} {w z}
      (_ : Trans (manifoldModel (k + 1 + n)) e e' w z) (_ : ∀ a, f (Sum.inl a) = e a)
      (_ : ∀ a, f' (Sum.inl a) = e' a),
      Trans (manifoldModel (k + 1 + n)) f f' (Sum.inl w) (Sum.inl z) :=
    fun {e e' f f' w z} t h1 h2 => trans_lift t (πl w) (fun _ => rfl) IsOpenEmbedding.inl
      ContMDiff.inl h1 h2
  have lr : ∀ {e : c.data.2.manifold → D.Space} {e' : c'.data.2.manifold → D.Space}
      {f f' : D.Total → D.Space} {w z}
      (_ : Trans (manifoldModel (k + 1 + n)) e e' w z) (_ : ∀ a, f (Sum.inl a) = e a)
      (_ : ∀ a, f' (Sum.inr a) = e' a),
      Trans (manifoldModel (k + 1 + n)) f f' (Sum.inl w) (Sum.inr z) :=
    fun {e e' f f' w z} t h1 h2 => trans_lift t (πl w) (fun _ => rfl) IsOpenEmbedding.inl
      ContMDiff.inr h1 h2
  have rl : ∀ {e : c'.data.2.manifold → D.Space} {e' : c.data.2.manifold → D.Space}
      {f f' : D.Total → D.Space} {w z}
      (_ : Trans (manifoldModel (k + 1 + n)) e e' w z) (_ : ∀ a, f (Sum.inr a) = e a)
      (_ : ∀ a, f' (Sum.inl a) = e' a),
      Trans (manifoldModel (k + 1 + n)) f f' (Sum.inr w) (Sum.inl z) :=
    fun {e e' f f' w z} t h1 h2 => trans_lift t (πr w) (fun _ => rfl) IsOpenEmbedding.inr
      ContMDiff.inl h1 h2
  fin_cases i <;> fin_cases j
  · exact self 0 x y hx hy h
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    change D.inl a = D.inr b at h
    obtain ⟨q, rfl, -⟩ := D.inl_eq_inr.1 h
    exact absurd (mem_range_self q) ha
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy
    change D.inl w = D.e2 (D.C a) at h
    rw [D.e2_C] at h
    exact ll (D.trans_02 hw h) (fun _ => rfl) fun _ => rfl
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hy
    exact ll (D.trans_03 hw hp h) (fun _ => rfl) fun _ => rfl
  · obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    change D.inr a = D.inl b at h
    obtain ⟨q, -, rfl⟩ := D.inl_eq_inr.1 h.symm
    exact absurd (mem_range_self q) ha
  · exact self 1 x y hx hy h
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy
    change D.inr w = D.e2 (D.C a) at h
    rw [D.e2_C] at h
    exact rl (D.trans_12 hw h) (fun _ => rfl) fun _ => rfl
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hy
    exact rl (D.trans_13 hw hp h) (fun _ => rfl) fun _ => rfl
  · obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    change D.e2 (D.C a) = D.inl w at h
    rw [D.e2_C] at h
    exact ll (D.trans_20 hw h.symm) (fun _ => rfl) fun _ => rfl
  · obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    change D.e2 (D.C a) = D.inr w at h
    rw [D.e2_C] at h
    exact lr (D.trans_21 hw h.symm) (fun _ => rfl) fun _ => rfl
  · exact self 2 x y hx hy h
  · obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hy
    exact ll (D.trans_23 hp h) (fun _ => rfl) fun _ => rfl
  · obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact ll (D.trans_30 hw hp h.symm) (fun _ => rfl) fun _ => rfl
  · obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    exact lr (D.trans_31 hw hp h.symm) (fun _ => rfl) fun _ => rfl
  · obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy
    exact ll (D.trans_32 hp h) (fun _ => rfl) fun _ => rfl
  · exact self 3 x y hx hy h

theorem exists_atlas : ∃ (_ : ChartedSpace (ManifoldHalfSpace (k + 1 + n)) D.Space)
    (_ : IsManifold (manifoldModel (k + 1 + n)) ∞ D.Space),
    ∀ i, IsLocalDiffeomorph (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞
      fun x : D.piece i => D.pieceMap i x := by
  refine exists_isManifold_of_family (I := manifoldModel (k + 1 + n))
    (fun i (x : D.piece i) => D.pieceMap i x) D.isOpenEmbedding_piece D.cover
    fun i j x y h => ?_
  obtain ⟨g, hg, hgx, hge⟩ := D.trans_piece i j x.1 y.1 x.2 y.2 h
  classical
  have h1 : ContMDiffAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞
      (fun z : D.piece i => g z.1) x := hg.comp x contMDiff_subtype_val.contMDiffAt
  have hm : g x.1 ∈ D.piece j := hgx.symm ▸ y.2
  refine ⟨liftTo (D.piece j) y fun z : D.piece i => g z.1,
    contMDiffAt_liftTo (D.piece j) y h1 hm, ?_⟩
  have h2 := eventually_liftTo (D.piece j) y h1.continuousAt hm
  have h3 : ∀ᶠ z : D.piece i in 𝓝 x, D.pieceMap j (g z.1) = D.pieceMap i z.1 :=
    (continuous_subtype_val.tendsto x).eventually hge
  filter_upwards [h2, h3] with z a b
  rw [a, b]

instance : ChartedSpace (ManifoldHalfSpace (k + 1 + n)) D.Space := D.exists_atlas.choose

instance : IsManifold (manifoldModel (k + 1 + n)) ∞ D.Space := D.exists_atlas.choose_spec.choose

instance : SecondCountableTopology D.Space :=
  ChartedSpace.secondCountable_of_sigmaCompact (ManifoldHalfSpace (k + 1 + n)) D.Space

theorem isLocalDiffeomorph_piece (i : Fin 4) : IsLocalDiffeomorph (manifoldModel (k + 1 + n))
    (manifoldModel (k + 1 + n)) ∞ fun x : D.piece i => D.pieceMap i x :=
  D.exists_atlas.choose_spec.choose_spec i

theorem isLocalDiffeomorphAt_inl {w : c.data.2.manifold} (hw : w ∈ D.U0) :
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ D.inl w :=
  isLocalDiffeomorphAt_of_piece isLocalDiffeomorph_sumInl (D.piece 0)
    (D.isLocalDiffeomorph_piece 0) (fun _ => rfl)
    (mem_of_superset (D.isOpen_U0.mem_nhds hw) fun _ hb => mem_image_of_mem _ hb)

theorem isLocalDiffeomorphAt_inr {w : c'.data.2.manifold} (hw : w ∈ D.U1) :
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ D.inr w :=
  isLocalDiffeomorphAt_of_piece isLocalDiffeomorph_sumInr (D.piece 1)
    (D.isLocalDiffeomorph_piece 1) (fun _ => rfl)
    (mem_of_superset (D.isOpen_U1.mem_nhds hw) fun _ hb => mem_image_of_mem _ hb)

theorem isLocalDiffeomorphAt_e2 {w : c.data.2.manifold} (hw : w ∈ D.U2) :
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ D.e2 w :=
  isLocalDiffeomorphAt_of_piece isLocalDiffeomorph_sumInl (D.piece 2)
    (D.isLocalDiffeomorph_piece 2) (fun _ => rfl)
    (mem_of_superset (D.isOpen_U2.mem_nhds hw) fun _ hb => mem_image_of_mem _ hb)

theorem isLocalDiffeomorphAt_e3 {w : c.data.2.manifold} (hw : w ∈ D.U3) :
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ D.e3 w :=
  isLocalDiffeomorphAt_of_piece isLocalDiffeomorph_sumInl (D.piece 3)
    (D.isLocalDiffeomorph_piece 3) (fun _ => rfl)
    (mem_of_superset (D.isOpen_U3.mem_nhds hw) fun _ hb => mem_image_of_mem _ hb)

theorem isLocalDiffeomorph_γ : IsLocalDiffeomorph (collarModel (k + 1) n)
    (manifoldModel (k + 1 + n)) ∞ D.γ := fun a => by
  have h1 := D.isLocalDiffeomorph_C a
  have h2 := D.isLocalDiffeomorphAt_e2 (w := D.C a) (mem_range_self _)
  refine isLocalDiffeomorphAt_chain (I₂ := manifoldModel (k + 1 + n))
    (I₃ := manifoldModel (k + 1 + n)) inferInstance inferInstance inferInstance inferInstance
    D.C D.e2 id h1 h2
    ((Diffeomorph.refl (manifoldModel (k + 1 + n)) D.Space ∞).isLocalDiffeomorph _)
    (Eventually.of_forall fun x => (D.e2_C x).symm)

def collar : Collar (j := k + 1) (n := n) (M := D.Space) ⟨D.fV, D.continuous_fV⟩
    (equatorBand k) where
  toFun := D.γ
  isLocalDiffeomorph := D.isLocalDiffeomorph_γ
  eq_iff a b := by
    refine ⟨fun h => ?_, fun h => D.γ_eq_of_C_eq ((c.data.2.collar.eq_iff a b).2 h)⟩
    exact collar_data_of_collarPoint_eq (by rw [← D.fV_γ, ← D.fV_γ, h])
  map_toFun := D.fV_γ
  range_toFun := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩
      change D.fV (D.γ a) ∈ collarImage (k + 1) n (equatorBand k)
      rw [D.fV_γ]
      refine ⟨a.1.1, a.2.1, 1 - dep a / 2,
        ⟨by linarith [dep_lt a], by linarith [dep_nonneg a]⟩, rfl⟩
    change D.fV x ∈ collarImage (k + 1) n (equatorBand k) at hx
    have key : ∀ z : Target (k + 1) n, z ∈ collarImage (k + 1) n (equatorBand k) →
        ∃ (v : HandleSphere k) (σ s : ℝ) (t : Fin n → ℝ), |σ| < 1 / 2 ∧ 0 ≤ s ∧ s < 1 ∧
          (z.1 : EuclideanSpace ℝ (Fin (k + 1))) = merPt v σ s ∧ torusMk t = z.2 := by
      rintro z ⟨u, hu, r, hr, e⟩
      choose t ht using fun i => QuotientAddGroup.mk_surjective (z.2 i)
      have hr1 : r ≤ 1 := hr.2
      have hr2 := hr.1
      set a : BandDomain k n := ⟨(u, t, ⟨2 * (1 - r), by linarith, by linarith⟩), hu,
        show 2 * (1 - r) < 1 by linarith⟩ with ha
      refine ⟨dirn a, sig a, dep a, t, abs_sig a, dep_nonneg a, dep_lt a, ?_, funext ht⟩
      rw [e, ← collarPoint_fst]
      change _ = (1 - (2 * (1 - r)) / 2) • (u : EuclideanSpace ℝ (Fin (k + 1)))
      congr 1
      ring
    have main : ∀ (w : c.data.2.manifold) (v : HandleSphere k) (σ s : ℝ) (t : Fin n → ℝ)
        (hσ : |σ| < 1 / 2) (hs : 0 ≤ s) (hs1 : s < 1), σ ≤ 0 →
        (((D.foldT (c.data.2.map w)).1 : EuclideanSpace ℝ (Fin (k + 1))) = merPt v σ s) →
        torusMk t = (c.data.2.map w).2 → w = D.C (phiBand (bandPoint v t σ s hσ hs hs1)) := by
      intro w v σ s t hσ hs hs1 _ h ht
      have hw1 : ‖((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (c.data.2.map w).1.2
      have e := eq_of_foldPt_eq_merPt hw1 (norm_blendPt_le hw1)
        (mem_sphere_zero_iff_norm.1 v.2) hσ hs1 h
      set a := bandPoint v t σ s hσ hs hs1 with ha
      have hcp : c.data.2.map w = collarPoint (phiBand a).1 := by
        refine Prod.ext (Subtype.ext ?_) ht.symm
        rw [e, collarPoint_fst, show dirn (phiBand a) = dirn a from dirn_bandPoint ..,
          sig_phiBand, dep_phiBand, show dirn a = v from dirn_bandPoint ..,
          show sig a = σ from sig_bandPoint .., show dep a = s from rfl]
      have hmem : w ∈ range D.C := by
        have h1 : c.data.2.map w ∈ collarImage (k + 1) n (equatorBand k) := by
          rw [hcp]
          refine ⟨(phiBand a).1.1, (phiBand a).2.1, 1 - dep (phiBand a) / 2,
            ⟨by linarith [dep_lt (phiBand a)], by linarith [dep_nonneg (phiBand a)]⟩, rfl⟩
        have h2 := c.data.2.collar.range_toFun
        exact h2.symm ▸ h1
      obtain ⟨b, hb⟩ := hmem
      rw [← hb]
      refine (c.data.2.collar.eq_iff _ _).2 (collar_data_of_collarPoint_eq ?_)
      rw [← D.map_C, ← hcp, hb]
    obtain ⟨v, σ, s, t, hσ, hs, hs1, e1, e2⟩ := key _ hx
    rcases D.inl_or_inr x with ⟨w, rfl⟩ | ⟨w', rfl⟩
    · have hw1 : ‖((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (c.data.2.map w).1.2
      have hl := foldPt_last_nonpos hw1
      change ((D.fV (D.inl w)).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ at e1
      rw [D.fV_inl] at e1 e2
      change foldPt ((c.data.2.map w).1 : EuclideanSpace ℝ (Fin (k + 1))) = _ at e1
      rw [e1, merPt_last] at hl
      have hσ0 : σ ≤ 0 := by
        by_contra hc
        have hp := Real.pi_pos
        have h1 := (abs_lt.1 hσ).2
        have h2 : 0 < Real.sin (Real.pi * σ / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hp (not_le.1 hc)) four_pos)
            (by nlinarith)
        have h3 := mul_pos (show 0 < 1 - s / 2 by linarith) h2
        linarith
      have h := main w v σ s t hσ hs hs1 hσ0 e1 e2
      refine ⟨bandPoint v t σ s hσ hs hs1, ?_⟩
      rw [D.γ_of_nonpos (by rw [sig_bandPoint]; exact hσ0), ← h]
    · set z' := targetReflection k n (c'.data.2.map w') with hz'
      have hw1 : ‖(z'.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 z'.1.2
      have hl := foldPt_last_nonpos hw1
      have e1' : ((D.foldT z').1 : EuclideanSpace ℝ (Fin (k + 1))) = merPt v (-σ) s := by
        have h := congrArg (Novikov.WallSurgery.Odd.lastReflection k) e1
        rw [lastReflection_merPt] at h
        rw [← h]
        change _ = Novikov.WallSurgery.Odd.lastReflection k
          (Novikov.WallSurgery.Odd.lastReflection k ((D.foldT z').1 :
            EuclideanSpace ℝ (Fin (k + 1))))
        rw [Novikov.WallSurgery.Odd.lastReflection_lastReflection]
      have e2' : torusMk t = z'.2 := e2
      change foldPt (z'.1 : EuclideanSpace ℝ (Fin (k + 1))) = _ at e1'
      rw [e1', merPt_last] at hl
      have hσ0 : 0 ≤ σ := by
        by_contra hc
        have hp := Real.pi_pos
        have h1 := (abs_lt.1 hσ).1
        have h2 : 0 < Real.sin (Real.pi * -σ / 4) :=
          Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hp (neg_pos.2 (not_le.1 hc))) four_pos)
            (by nlinarith)
        have h3 := mul_pos (show 0 < 1 - s / 2 by linarith) h2
        linarith
      have hσ' : |(-σ)| < 1 / 2 := by rwa [abs_neg]
      set a := bandPoint v t (-σ) s hσ' hs hs1 with ha
      have hw1' := eq_of_foldPt_eq_merPt hw1 (norm_blendPt_le hw1)
        (mem_sphere_zero_iff_norm.1 v.2) hσ' hs1 e1'
      set b := bandPoint v t σ s hσ hs hs1 with hb
      have hphi : (phiBand b) = phiBand a := by
        have h1 : sig b = σ := sig_bandPoint ..
        have h2 : sig a = -σ := sig_bandPoint ..
        have h3 : dirn b = v := dirn_bandPoint ..
        have h4 : dirn a = v := dirn_bandPoint ..
        refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl (Subtype.ext ?_)))
        · change faceSphere (dirn b) (foldSig (sig b) (s / 4)) =
            faceSphere (dirn a) (foldSig (sig a) (s / 4))
          rw [h1, h2, h3, h4, foldSig_neg]
        · change foldDep (sig b) (s / 4) = foldDep (sig a) (s / 4)
          rw [h1, h2, foldDep_neg]
      have hcp : z' = collarPoint (phiBand a).1 := by
        refine Prod.ext (Subtype.ext ?_) e2'.symm
        rw [hw1', collarPoint_fst, show dirn (phiBand a) = dirn a from dirn_bandPoint ..,
          sig_phiBand, dep_phiBand, show dirn a = v from dirn_bandPoint ..,
          show sig a = -σ from sig_bandPoint .., show dep a = s from rfl]
      have hmem : w' ∈ range D.C' := by
        have h1 : c'.reverse.data.2.map w' ∈ collarImage (k + 1) n (equatorBand k) := by
          change z' ∈ _
          rw [hcp]
          refine ⟨(phiBand a).1.1, (phiBand a).2.1, 1 - dep (phiBand a) / 2,
            ⟨by linarith [dep_lt (phiBand a)], by linarith [dep_nonneg (phiBand a)]⟩, rfl⟩
        have h2 := c'.reverse.data.2.collar.range_toFun
        exact h2.symm ▸ h1
      obtain ⟨d, hd⟩ := hmem
      have h : w' = D.C' (phiBand b) := by
        rw [← hd, hphi]
        refine (c'.reverse.data.2.collar.eq_iff _ _).2 (collar_data_of_collarPoint_eq ?_)
        rw [← D.map_C', ← hcp, hd]
        rfl
      refine ⟨b, ?_⟩
      rw [D.γ_of_nonneg (by rw [hb, sig_bandPoint]; exact hσ0), ← h]

end GlueData

end Novikov.WallSurgery.Tori
