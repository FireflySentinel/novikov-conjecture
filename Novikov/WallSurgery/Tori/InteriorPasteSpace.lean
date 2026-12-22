module

public import Novikov.WallSurgery.Tori.InteriorSurgery
public import Novikov.WallSurgery.Tori.InteriorPasteTrace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem norm_tail_handlePoint_le {r : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (z : EuclideanSpace ℝ (Fin r))
    (hz : ‖z‖ ≤ 1) (ρ1 : ρ ≤ 1) :
    ‖WithLp.toLp 2 (Fin.tail (SmoothCobordism.handlePoint ρ hρ z hz).1)‖ ≤ 1 := by
  have e : WithLp.toLp 2 (Fin.tail (SmoothCobordism.handlePoint ρ hρ z hz).1) =
      (ρ * 2 / (1 + ‖z‖ ^ 2)) • z := by
    refine PiLp.ext fun i => ?_
    change ρ * (2 * z i / (1 + ‖z‖ ^ 2)) = ρ * 2 / (1 + ‖z‖ ^ 2) * z i
    ring
  have d : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [e, norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hρ zero_le_two) d.le),
    div_mul_eq_mul_div, div_le_one d]
  have h₁ : 2 * ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  calc ρ * 2 * ‖z‖ = ρ * (2 * ‖z‖) := by ring
    _ ≤ 1 * (1 + ‖z‖ ^ 2) := mul_le_mul ρ1 h₁ (mul_nonneg zero_le_two (norm_nonneg _))
      zero_le_one
    _ = 1 + ‖z‖ ^ 2 := one_mul _

theorem trace_small_of_old_eq_disc {N q r : ℕ}
    {V V' : CompactManifold.{u} (manifoldModel (N + 1))} {B : CompactManifold.{u} (closedModel N)}
    {T : SurgeryTube V q r} {s : Surgery T V'} {c : RelativeCobordism V V' B}
    (τ : SurgeryTrace T s c) (a : τ.tube.complement) (d) (h : τ.handle.old a = τ.handle.disc d) :
    ∃ p v, ‖v‖ ≤ 1 ∧ a.1.1 = T.toFun (p, v) := by
  obtain ⟨-, p, -, e⟩ := (τ.handle.old_eq_disc a d.1 d.2).1 h
  change (a.1 : (cylinder V).carrier) = τ.tube.toFun (p, _) at e
  rw [τ.tube_apply] at e
  exact ⟨p, _, norm_tail_handlePoint_le _ _ _ _
    (SmoothCobordism.norm_le_of_mem_openUnitBall d.1), (Prod.ext_iff.1 e).1⟩

theorem trace_small_of_old_eq_rim {N q r : ℕ}
    {V V' : CompactManifold.{u} (manifoldModel (N + 1))} {B : CompactManifold.{u} (closedModel N)}
    {T : SurgeryTube V q r} {s : Surgery T V'} {c : RelativeCobordism V V' B}
    (τ : SurgeryTrace T s c) (a : τ.tube.complement) (d) (h : τ.handle.old a = τ.handle.rim d) :
    ∃ p v, ‖v‖ ≤ 1 ∧ a.1.1 = T.toFun (p, v) := by
  obtain ⟨-, p, -, e⟩ := (τ.handle.old_eq_rim a d.1 d.2).1 h
  change (a.1 : (cylinder V).carrier) = τ.tube.toFun (p, _) at e
  rw [τ.tube_apply] at e
  exact ⟨p, _, norm_tail_handlePoint_le _ _ _ _
    (SmoothCobordism.norm_le_of_mem_openUnitBall d.1), (Prod.ext_iff.1 e).1⟩

structure TracePaste {N q r : ℕ} {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c) (ι : V → W) {TR : SurgeryTube W q r}
    (sR : Surgery TR V₁) where
  boundary : CompactManifold.{u} (closedModel N)
  total : RelativeCobordism W V₁ boundary
  trace : SurgeryTrace TR sR total
  map : c.total → total.total
  continuous_map : Continuous map
  injective_map : Injective map
  map_old : ∀ a : τ.tube.complement, ∃ h : (show (cylinder W).carrier from (ι a.1.1, a.1.2)) ∈
    trace.tube.complement, map (τ.handle.old a) = trace.handle.old ⟨_, h⟩
  map_disc : ∀ d, map (τ.handle.disc d) = trace.handle.disc d
  map_rim : ∀ d, map (τ.handle.rim d) = trace.handle.rim d
  good : Set c.total
  isOpen_good : IsOpen good
  good_cases : ∀ w ∈ good, w ∈ range τ.handle.disc ∨ w ∈ range τ.handle.rim ∨
    ∃ a : τ.tube.complement, a.1.1 ∉ (manifoldModel (N + 1)).boundary V ∧ τ.handle.old a = w
  disc_good : ∀ d, τ.handle.disc d ∈ good
  rim_good : ∀ d, τ.handle.rim d ∈ good
  old_good : ∀ a : τ.tube.complement, a.1.1 ∉ (manifoldModel (N + 1)).boundary V →
    τ.handle.old a ∈ good
  isLocalDiffeomorphAt_map : ∀ w ∈ good,
    IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ map w
  core : Set c.total
  isCompact_core : IsCompact core
  core_good : core ⊆ good
  disc_core : ∀ d, τ.handle.disc d ∈ core
  rim_core : ∀ d, τ.handle.rim d ∈ core
  old_core : ∀ a : τ.tube.complement, a.1.1 ∈ range T.toFun → τ.handle.old a ∈ core
  closure_of_old_core : ∀ a : τ.tube.complement, τ.handle.old a ∈ core →
    a.1.1 ∈ closure (range T.toFun)
  cover : ∀ z : total.total, z ∈ map '' core ∨
    ∃ b : trace.tube.complement, b.1.1 ∉ range TR.toFun ∧ trace.handle.old b = z
  overlap : ∀ b : trace.tube.complement, b.1.1 ∉ range TR.toFun → ∀ w,
    map w = trace.handle.old b → ∃ a : τ.tube.complement, w = τ.handle.old a ∧
      a.1.1 ∉ range T.toFun ∧ ι a.1.1 = b.1.1 ∧ a.1.2 = b.1.2

theorem nonempty_tracePaste {N q r : ℕ} {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c) (ι : V → W) (hι : Continuous ι)
    (hinj : Injective ι)
    (hl : ∀ w ∉ (manifoldModel (N + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι w)
    (hdis : Disjoint (closure (range T.toFun)) ((manifoldModel (N + 1)).boundary V))
    {TR : SurgeryTube W q r} (hTR : ∀ p, TR.toFun p = ι (T.toFun p)) (sR : Surgery TR V₁) :
    Nonempty (TracePaste τ ι sR) := by
  have intP : ∀ x ∈ closure (range T.toFun), x ∉ (manifoldModel (N + 1)).boundary V :=
    fun x hx hb => Set.disjoint_left.1 hdis hx hb
  have rangeTR : range TR.toFun = ι '' range T.toFun := by
    rw [← range_comp]
    exact congrArg range (funext hTR)
  have TRopen : IsOpen (range TR.toFun) := TR.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  obtain ⟨B', ⟨β⟩⟩ := exists_boundaryManifold W
  obtain ⟨c', -, ⟨τ'⟩⟩ := exists_surgeryTrace β sR
  obtain ⟨Φ, Φc, Φi, Φo, Φd, Φr, Lo, Ld, Lr, -⟩ := exists_traceEmbedding τ τ' ι hι hinj hTR hl
  have tube' : ∀ a z, τ'.tube.toFun (a, z) =
      (ι (τ.tube.toFun (a, z)).1, (τ.tube.toFun (a, z)).2) := by
    intro a z
    rw [τ'.tube_apply, τ.tube_apply]
    exact Prod.ext (hTR _) rfl
  have discTube : ∀ (a : τ.tube.complement) d, τ.handle.old a = τ.handle.disc d →
      a.1.1 ∈ range T.toFun := fun a d h => by
    obtain ⟨p, v, -, e⟩ := trace_small_of_old_eq_disc τ a d h
    exact ⟨_, e.symm⟩
  have rimTube : ∀ (a : τ.tube.complement) d, τ.handle.old a = τ.handle.rim d →
      a.1.1 ∈ range T.toFun := fun a d h => by
    obtain ⟨p, v, -, e⟩ := trace_small_of_old_eq_rim τ a d h
    exact ⟨_, e.symm⟩
  have so := τ.handle.old_isSmoothOpenEmbedding
  have sd := τ.handle.disc_isSmoothOpenEmbedding
  have sr := τ.handle.rim_isSmoothOpenEmbedding
  have cov (z : c.total) : z ∈ range τ.handle.old ∨ z ∈ range τ.handle.disc ∨
      z ∈ range τ.handle.rim := by
    have h : z ∈ range τ.handle.old ∪ range τ.handle.disc ∪ range τ.handle.rim :=
      τ.handle.covers ▸ mem_univ z
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  set pr : τ.tube.complement → V.carrier := fun a => (show V.carrier × unitInterval from a.1).1
    with hpr
  have pc : Continuous pr :=
    continuous_fst.comp (show Continuous fun a : τ.tube.complement =>
      (show V.carrier × unitInterval from a.1) from continuous_subtype_val)
  set G₀ : Set c.total := range τ.handle.disc ∪ range τ.handle.rim ∪
    τ.handle.old '' {a | a.1.1 ∉ (manifoldModel (N + 1)).boundary V} with hG₀
  have G₀o : IsOpen G₀ :=
    (sd.isOpenEmbedding.isOpen_range.union sr.isOpenEmbedding.isOpen_range).union
      (so.isOpenEmbedding.isOpenMap _
        (((ModelWithCorners.isClosed_boundary (I := manifoldModel (N + 1)) (M := V) (n := ∞)
        (by simp)).isOpen_compl).preimage pc))
  have Φl : ∀ w ∈ G₀, IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞
      Φ w := by
    rintro w ((⟨d, rfl⟩ | ⟨d, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact Ld d
    · exact Lr d
    · exact Lo a ha
  set K₁ : Set c.total := closure (range τ.handle.disc ∪ range τ.handle.rim ∪
    τ.handle.old '' {a | a.1.1 ∈ range T.toFun}) with hK₁
  have oldK : ∀ a : τ.tube.complement, τ.handle.old a ∈ K₁ → a.1.1 ∈ closure (range T.toFun) := by
    intro a ha
    have h₁ : a ∈ closure (τ.handle.old ⁻¹' (range τ.handle.disc ∪ range τ.handle.rim ∪
        τ.handle.old '' {a | a.1.1 ∈ range T.toFun})) := by
      rw [← so.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
        so.isOpenEmbedding.continuous]
      exact ha
    have h₂ : τ.handle.old ⁻¹' (range τ.handle.disc ∪ range τ.handle.rim ∪
        τ.handle.old '' {a | a.1.1 ∈ range T.toFun}) ⊆ {a | a.1.1 ∈ range T.toFun} := by
      rintro b ((⟨d, hd⟩ | ⟨d, hd⟩) | ⟨b', hb', e⟩)
      · exact discTube b d hd.symm
      · exact rimTube b d hd.symm
      · rw [so.isOpenEmbedding.injective e] at hb'
        exact hb'
    exact map_mem_closure (f := pr) pc (closure_mono h₂ h₁) fun b hb => hb
  have K₁G : K₁ ⊆ G₀ := by
    intro w hw
    rcases cov w with ⟨a, rfl⟩ | h | h
    · exact Or.inr ⟨a, intP _ (oldK a hw), rfl⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  have K₁o : ∀ a : τ.tube.complement, a.1.1 ∈ range T.toFun → τ.handle.old a ∈ K₁ :=
    fun a ha => subset_closure (Or.inr ⟨a, ha, rfl⟩)
  have so' := τ'.handle.old_isSmoothOpenEmbedding
  have handleR : ∀ (a : τ'.tube.complement) (w : c.total),
      (w ∈ range τ.handle.disc ∨ w ∈ range τ.handle.rim) → Φ w = τ'.handle.old a →
      a.1.1 ∈ range TR.toFun := by
    intro a w hw e
    have key : ∀ (p : SmoothCobordism.HandleSphere q) (ρ : ℝ) (hρ : 0 ≤ ρ)
        (z : EuclideanSpace ℝ (Fin (r + 1))) (hz : ‖z‖ ≤ 1),
        (a.1 : (cylinder W).carrier) = τ'.tube.toFun (p, SmoothCobordism.handlePoint ρ hρ z hz) →
        a.1.1 ∈ range TR.toFun := by
      intro p ρ hρ z hz h
      rw [τ'.tube_apply] at h
      exact ⟨_, ((Prod.ext_iff.1 h).1).symm⟩
    rcases hw with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [Φd] at e
      obtain ⟨-, p, -, h⟩ := (τ'.handle.old_eq_disc a d.1 d.2).1 e.symm
      exact key p _ (norm_nonneg _) _ (SmoothCobordism.norm_le_of_mem_openUnitBall d.2) h
    · rw [Φr] at e
      obtain ⟨-, p, -, h⟩ := (τ'.handle.old_eq_rim a d.1 d.2).1 e.symm
      exact key p _ (norm_nonneg _) _ (SmoothCobordism.norm_rimPoint_le d.2) h
  refine ⟨{
    boundary := B'
    total := c'
    trace := τ'
    map := Φ
    continuous_map := Φc
    injective_map := Φi
    map_old := Φo
    map_disc := Φd
    map_rim := Φr
    good := G₀
    isOpen_good := G₀o
    good_cases := by
      rintro w ((h | h) | ⟨a, ha, e⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨a, ha, e⟩)
    disc_good := fun d => Or.inl (Or.inl (mem_range_self d))
    rim_good := fun d => Or.inl (Or.inr (mem_range_self d))
    old_good := fun a ha => Or.inr ⟨a, ha, rfl⟩
    isLocalDiffeomorphAt_map := Φl
    core := K₁
    isCompact_core := isClosed_closure.isCompact
    core_good := K₁G
    disc_core := fun d => subset_closure (Or.inl (Or.inl (mem_range_self d)))
    rim_core := fun d => subset_closure (Or.inl (Or.inr (mem_range_self d)))
    old_core := K₁o
    closure_of_old_core := oldK
    cover := ?_
    overlap := ?_ }⟩
  · intro z
    have h : z ∈ range τ'.handle.old ∪ range τ'.handle.disc ∪ range τ'.handle.rim :=
      τ'.handle.covers ▸ mem_univ z
    rcases h with (⟨a, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩
    · by_cases ha : a.1.1 ∈ range TR.toFun
      swap
      · exact Or.inr ⟨a, ha, rfl⟩
      rw [rangeTR] at ha
      obtain ⟨x, hx, e⟩ := ha
      have m : (show (cylinder V).carrier from (x, a.1.2)) ∈ τ.tube.complement := by
        rintro ⟨p, hp⟩
        refine a.2 ⟨p, ?_⟩
        have h : τ.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) = (x, a.1.2) := hp
        change τ'.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) = a.1
        rw [tube', h]
        exact Prod.ext e rfl
      refine Or.inl ⟨τ.handle.old ⟨_, m⟩, K₁o _ hx, ?_⟩
      obtain ⟨h', k⟩ := Φo ⟨_, m⟩
      exact k.trans (congrArg τ'.handle.old (Subtype.ext (Prod.ext e rfl)))
    · exact Or.inl ⟨_, subset_closure (Or.inl (Or.inl (mem_range_self d))), Φd d⟩
    · exact Or.inl ⟨_, subset_closure (Or.inl (Or.inr (mem_range_self d))), Φr d⟩
  · intro a ha w e
    rcases cov w with ⟨b, rfl⟩ | h | h
    swap
    · exact (ha (handleR a w (Or.inl h) e)).elim
    swap
    · exact (ha (handleR a _ (Or.inr h) e)).elim
    obtain ⟨h', k⟩ := Φo b
    have j := Subtype.ext_iff.1 (so'.isOpenEmbedding.injective (k.symm.trans e))
    obtain ⟨j₁, j₂⟩ := Prod.ext_iff.1 j
    refine ⟨b, rfl, fun hb => ha ?_, j₁, j₂⟩
    rw [rangeTR, ← j₁]
    exact mem_image_of_mem _ hb

end Novikov.WallSurgery.Tori
