module

public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.TubeModel
public import Novikov.WallSurgery.Odd.FingerTransport
public import Novikov.WallSurgery.Odd.FingerStraight
public import Novikov.SmoothCobordism.SphereSum.Main
public import OAI.DifferentialTopology.LocalIsotopies

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Matrix MulOpposite
open OAI OAI.DifferentialTopology OAI.GeometricTopology.SmoothEmbedding
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair sphereClass)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide Novikov.SmoothCobordism.Whitney
open Novikov.SmoothCobordism.SphereSum

universe u v

section Track

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Z : Type} [TopologicalSpace Z] [SmoothRetract Z]

def Tracks (K₀ : Set V) (F : ℝ → V → Z) (a b : ℝ) : Prop :=
  ∃ (r : ℝ × Z → Z) (τ : ℝ → ℝ) (B : Set Z), IsDiffeomorphism (track r) ∧ (∀ y, r (0, y) = y) ∧
    IsCompact B ∧ (∀ d, ∀ y ∉ B, r (d, y) = y) ∧ Continuous τ ∧ τ 0 = a ∧ τ 1 = b ∧
    ∀ᶠ v in 𝓝ˢ K₀, ∀ d ∈ Icc (0 : ℝ) 1, r (d, F a v) = F (τ d) v

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem Tracks.trans {K₀ : Set V} {F : ℝ → V → Z} {a b c : ℝ} (h₁ : Tracks K₀ F a b)
    (h₂ : Tracks K₀ F b c) : Tracks K₀ F a c := by
  obtain ⟨r₁, τ₁, B₁, d₁, z₁, k₁, s₁, c₁, a₁, b₁, e₁⟩ := h₁
  obtain ⟨r₂, τ₂, B₂, d₂, z₂, k₂, s₂, c₂, a₂, b₂, e₂⟩ := h₂
  set β₁ : ℝ → ℝ := fun d => Real.smoothTransition (2 * d) with hβ₁
  set β₂ : ℝ → ℝ := fun d => Real.smoothTransition (2 * d - 1) with hβ₂
  have hb₁ : ContDiff ℝ ∞ β₁ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb₂ : ContDiff ℝ ∞ β₂ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set r : ℝ × Z → Z := fun z => r₂ (β₂ z.1, r₁ (β₁ z.1, z.2)) with hr
  have hs₁ : ∀ z, SmoothAt r₁ z := fun z => (d₁.smoothAt z).thenComp (SmoothAt.snd _)
  have hs₂ : ∀ z, SmoothAt r₂ z := fun z => (d₂.smoothAt z).thenComp (SmoothAt.snd _)
  have hd : IsDiffeomorphism (track r) := by
    refine IsDiffeomorphism.track (h := r) (fun l => (d₁.of_track (β₁ l)).join (d₂.of_track (β₂ l)))
      fun z => ?_
    have h₁' : SmoothAt (fun z : ℝ × Z => (β₁ z.1, z.2)) z :=
      ((SmoothAt.fst z).thenComp (SmoothAt.of_contDiff hb₁)).mk (SmoothAt.snd z)
    have h₂' : SmoothAt (fun z : ℝ × Z => (β₂ z.1, r₁ (β₁ z.1, z.2))) z :=
      ((SmoothAt.fst z).thenComp (SmoothAt.of_contDiff hb₂)).mk (h₁'.thenComp (hs₁ _))
    exact h₂'.thenComp (hs₂ _)
  have h0 : β₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h0' : β₂ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : β₁ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h1' : β₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  set τ : ℝ → ℝ := fun d => if d ≤ 1 / 2 then τ₁ (β₁ d) else τ₂ (β₂ d) with hτ
  refine ⟨r, τ, B₁ ∪ B₂, hd, fun y => ?_, k₁.union k₂, fun d y hy => ?_, ?_, ?_, ?_, ?_⟩
  · change r₂ (β₂ 0, r₁ (β₁ 0, y)) = y
    rw [h0, h0', z₁, z₂]
  · rw [mem_union, not_or] at hy
    change r₂ (β₂ d, r₁ (β₁ d, y)) = y
    rw [s₁ _ _ hy.1, s₂ _ _ hy.2]
  · refine Continuous.if_le (c₁.comp hb₁.continuous) (c₂.comp hb₂.continuous) continuous_id
      continuous_const fun d hd' => ?_
    subst hd'
    have h₁' : β₁ (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h₂' : β₂ (1 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    change τ₁ (β₁ (1 / 2)) = τ₂ (β₂ (1 / 2))
    rw [h₁', h₂', b₁, a₂]
  · change (if (0 : ℝ) ≤ 1 / 2 then τ₁ (β₁ 0) else τ₂ (β₂ 0)) = a
    rw [ite_eq_left (by norm_num), h0, a₁]
  · change (if (1 : ℝ) ≤ 1 / 2 then τ₁ (β₁ 1) else τ₂ (β₂ 1)) = c
    rw [ite_eq_right (by norm_num), h1', b₂]
  · filter_upwards [e₁, e₂] with v hv₁ hv₂ d _
    have hm : ∀ t : ℝ, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    change r₂ (β₂ d, r₁ (β₁ d, F a v)) = F (if d ≤ 1 / 2 then τ₁ (β₁ d) else τ₂ (β₂ d)) v
    split_ifs with h
    · have h₂' : β₂ d = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h₂', z₂, hv₁ _ (hm _)]
    · have h₁' : β₁ d = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [h₁', hv₁ 1 ⟨zero_le_one, le_rfl⟩, b₁, hv₂ _ (hm _)]

theorem exists_deformation_near [Nonempty V] [Nonempty Z] {K₀ : Set V} (hK₀ : IsCompact K₀)
    {F : ℝ → V → Z} {t₀ : ℝ} (hF : ∀ v ∈ K₀, SmoothAt (fun z : ℝ × V => F z.1 z.2) (t₀, v))
    (he : EmbeddingOn (F t₀) K₀) :
    ∃ (q : ℝ × Z → Z) (B : Set Z) (ε : ℝ), 0 < ε ∧ IsCompact B ∧ (∀ y, q (t₀, y) = y) ∧
      (∀ l, ∀ y ∉ B, q (l, y) = y) ∧
      (∀ l, dist l t₀ < ε → IsDiffeomorphism (fun y => q (l, y)) ∧ ∀ y, SmoothAt q (l, y)) ∧
      ∀ᶠ v in 𝓝ˢ K₀, ∀ l, q (l, F t₀ v) = F l v := by
  obtain ⟨g, hg⟩ := he.exists_leftInverseGerms hK₀
  set h : V → Z := F t₀ with hh
  set p : ℝ × Z → Z := fun z => SmoothRetract.retract (X := Z) (SmoothRetract.embed z.2 +
    (SmoothRetract.embed (F z.1 (g z.2)) - SmoothRetract.embed (h (g z.2)))) with hp
  have hw : ∀ (t : ℝ) (y : Z), F t (g y) = h (g y) → p (t, y) = y := fun t y e => by
    simp [hp, e, SmoothRetract.retract_embed]
  have hi : LocalDeformation p t₀ (h '' K₀) ∅ := by
    refine ⟨?_, Eventually.of_forall fun y => hw t₀ y rfl, fun _ _ =>
      Eventually.of_forall fun _ h => h.elim⟩
    rintro _ ⟨x, hx, rfl⟩
    have v : SmoothAt g (h x) := (hg x hx).inverseSmoothAt
    have hgx : g (h x) = x := (hg x hx).leftInverse_apply
    have y : SmoothAt (fun z : ℝ × V => F z.1 z.2) (t₀, g (h x)) := by
      rw [hgx]
      exact hF x hx
    have j : SmoothAt h (g (h x)) := by
      rw [hgx]
      exact (hg x hx).smoothAt
    have hgs : SmoothAt (fun z : ℝ × Z => g z.2) (t₀, h x) := (SmoothAt.snd _).thenComp v
    have h₁ : SmoothAt (fun z : ℝ × Z => F z.1 (g z.2)) (t₀, h x) :=
      ((SmoothAt.fst _).mk hgs).thenComp y
    have h₂ : SmoothAt (fun z : ℝ × Z => h (g z.2)) (t₀, h x) := hgs.thenComp j
    have r : SmoothAt (SmoothRetract.retract (X := Z)) (SmoothRetract.embed (h x) +
        (SmoothRetract.embed (F t₀ (g (h x))) - SmoothRetract.embed (h (g (h x))))) := by
      simpa [hh] using SmoothAt.smooth_retract (h x)
    have m : SmoothAt (fun z : ℝ × Z => SmoothRetract.embed z.2 +
        (SmoothRetract.embed (F z.1 (g z.2)) - SmoothRetract.embed (h (g z.2)))) (t₀, h x) := by
      fun_prop
    exact m.thenComp r
  obtain ⟨q, B, -, hq, hqK, -⟩ := hi.exists_compact_deformation (U := univ)
    (hK₀.image_of_continuousOn he.cont) univ_mem
  have htrack : ∀ᶠ v in 𝓝ˢ K₀, ∀ t, q (t, h v) = F t v := by
    refine eventually_nhdsSet_iff_forall.2 fun v hv => ?_
    have hc : ContinuousAt h v := (hg v hv).smoothAt.continuousAt
    have h₁ := hc.eventually (hqK.filter_mono (nhds_le_nhdsSet (mem_image_of_mem h hv)))
    filter_upwards [h₁, (hg v hv).leftInverseNear] with w hw₁ hw₂ t
    change g (h w) = w at hw₂
    rw [hw₁ t]
    change SmoothRetract.retract (X := Z) (SmoothRetract.embed (h w) +
      (SmoothRetract.embed (F t (g (h w))) - SmoothRetract.embed (h (g (h w))))) = F t w
    rw [hw₂, add_sub_cancel, SmoothRetract.retract_embed]
  obtain ⟨ε, hε, hdiff⟩ := Metric.eventually_nhds_iff.1 hq.diffeo
  exact ⟨q, B, ε, hε, hq.compact, hq.initial, hq.identityOutside, fun l hl => hdiff hl, htrack⟩

theorem exists_tracks_near [Nonempty V] {K₀ : Set V} (hK₀ : IsCompact K₀) {F : ℝ → V → Z} {t₀ : ℝ}
    (hF : ∀ v ∈ K₀, SmoothAt (fun z : ℝ × V => F z.1 z.2) (t₀, v))
    (he : EmbeddingOn (F t₀) K₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b, |a - t₀| < ε → |b - t₀| < ε → Tracks K₀ F a b := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · refine ⟨1, one_pos, fun a b _ _ => ?_⟩
    exact isEmptyElim (F 0 (Classical.arbitrary V))
  obtain ⟨q, B, ε, hε, hBc, -, hout, hdiff, htrack⟩ := exists_deformation_near hK₀ hF he
  refine ⟨ε, hε, fun a b ha hb => ?_⟩
  set h : V → Z := F t₀ with hh
  set τ : ℝ → ℝ := fun d => a + Real.smoothTransition d * (b - a) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hτm : ∀ d, dist (τ d) t₀ < ε := fun d => by
    have ha' : a ∈ ball t₀ ε := by rwa [mem_ball, Real.dist_eq]
    have hb' : b ∈ ball t₀ ε := by rwa [mem_ball, Real.dist_eq]
    have h := convex_ball t₀ ε ha' hb' (sub_nonneg.2 (Real.smoothTransition.le_one d))
      (Real.smoothTransition.nonneg d) (sub_add_cancel _ _)
    have e : (1 - Real.smoothTransition d) • a + Real.smoothTransition d • b = τ d := by
      change (1 - Real.smoothTransition d) * a + Real.smoothTransition d * b =
        a + Real.smoothTransition d * (b - a)
      ring
    rwa [e, mem_ball] at h
  have hτ0 : τ 0 = a := by
    change a + Real.smoothTransition 0 * (b - a) = a
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, add_zero]
  have hτ1 : τ 1 = b := by
    change a + Real.smoothTransition 1 * (b - a) = b
    rw [Real.smoothTransition.one_of_one_le le_rfl, one_mul, add_sub_cancel]
  have hda : IsDiffeomorphism fun x => q (a, x) := hτ0 ▸ (hdiff _ (hτm 0)).1
  set P : Z ≃ₜ Z := hda.toHomeomorph with hP
  have hPs : IsDiffeomorphism P.symm := IsDiffeomorphism.symm (g := P) hda
  set r : ℝ × Z → Z := fun z => q (τ z.1, P.symm z.2) with hr
  have hd : IsDiffeomorphism (track r) := by
    refine IsDiffeomorphism.track (h := r) (fun l => hPs.join (hdiff _ (hτm l)).1) fun z => ?_
    have h₁ : SmoothAt (fun z : ℝ × Z => (τ z.1, P.symm z.2)) z :=
      ((SmoothAt.fst z).thenComp (SmoothAt.of_contDiff hτs)).mk
        ((SmoothAt.snd z).thenComp (hPs.smoothAt _))
    exact h₁.thenComp ((hdiff _ (hτm _)).2 _)
  refine ⟨r, τ, B, hd, fun y => ?_, hBc, fun d y hy => ?_, hτs.continuous, hτ0, hτ1, ?_⟩
  · change q (τ 0, P.symm y) = y
    rw [hτ0]
    exact P.apply_symm_apply y
  · have e : P y = y := hout a y hy
    have e' : P.symm y = y := by
      conv_lhs => rw [← e]
      exact P.symm_apply_apply y
    change q (τ d, P.symm y) = y
    rw [e', hout _ y hy]
  · filter_upwards [htrack] with v hv d _
    have e : F a v = P (h v) := (hv a).symm
    change q (τ d, P.symm (F a v)) = F (τ d) v
    rw [e, P.symm_apply_apply, hv]

theorem tracks_of_embedding [Nonempty V] {K₀ : Set V} (hK₀ : IsCompact K₀) {F : ℝ → V → Z}
    {s t : ℝ} (hst : s ≤ t)
    (hF : ∀ τ ∈ Icc s t, ∀ v ∈ K₀, SmoothAt (fun z : ℝ × V => F z.1 z.2) (τ, v))
    (he : ∀ τ ∈ Icc s t, EmbeddingOn (F τ) K₀) : Tracks K₀ F s t := by
  refine (isPreconnected_Icc (a := s) (b := t)).induction₂' (fun a b => Tracks K₀ F a b) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  intro x hx
  obtain ⟨ε, hε, h⟩ := exists_tracks_near hK₀ (hF x hx) (he x hx)
  have h0 : |x - x| < ε := by rwa [sub_self, abs_zero]
  refine Eventually.filter_mono nhdsWithin_le_nhds ?_
  filter_upwards [ball_mem_nhds x hε] with y hy
  rw [mem_ball, Real.dist_eq] at hy
  exact ⟨h x y h0 hy, h y x hy h0⟩

end Track

section Radial

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : Chains ℤ U.space (2 * k + 1)} {ι : Type} [Fintype ι]

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

theorem sphereImage_liftOff_eq {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} (C : Set M)
    {g g' : C(HandleSphere (k + 1), Cover U φ)} (h : ∀ a, (g a).1.1 ∈ Cᶜ)
    (h' : ∀ a, (g' a).1.1 ∈ Cᶜ) (Q : C(I × HandleSphere (k + 1), Cover U φ))
    (hQ : ∀ x, (Q x).1.1 ∈ Cᶜ) (h0 : ∀ a, Q (0, a) = g a) (h1 : ∀ a, Q (1, a) = g' a) :
    (sphereImage (liftOff C g h) : Homology ℤ (Cover U (offMap φ C)) k) =
      sphereImage (liftOff C g' h') := by
  have hH : (liftOff C g h).Homotopic (liftOff C g' h') :=
    ⟨⟨coverAvoid C Q hQ, fun a => by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun x : Cover U φ => x.1.1) (h0 a)
      · exact congrArg (fun x : Cover U φ => x.1.2) (h0 a),
    fun a => by
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun x : Cover U φ => x.1.1) (h1 a)
      · exact congrArg (fun x : Cover U φ => x.1.2) (h1 a)⟩⟩
  exact DFunLike.congr_fun (Homology.map_eq_of_homotopic ℤ hH k) (sphereClass k)

theorem relations_eq_of_radial {P : DegreeOneNormalMap.{u} w U A ξ k z}
    {f g : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem g)
    (G : ι → C(HandleSphere (k + 1) × F₁, Cover U P.map)) (σ₁ σ₂ : ι → F₁ → ℝ)
    (h₁c : ∀ i, Continuous (σ₁ i)) (h₂c : ∀ i, Continuous (σ₂ i)) (h₁p : ∀ i b, 0 < σ₁ i b)
    (h₂p : ∀ i b, 0 < σ₂ i b) {ρ : ℝ} (hρ : 0 < ρ)
    (hfG : ∀ i a b, ‖b‖ ≤ ρ → f i (a, b) = G i (a, σ₁ i b • b))
    (hgG : ∀ i a b, g i (a, b) = G i (a, σ₂ i b • b)) : hf.relations = hg.relations := by
  have h0 : ∀ i a, f i (a, 0) = g i (a, 0) := fun i a => by
    rw [hfG i a 0 (by rw [norm_zero]; exact hρ.le), hgG, smul_zero, smul_zero]
  have hC : coreUnion g = coreUnion f :=
    iUnion_congr fun i => congrArg range (funext fun a => by rw [h0])
  set β : ι ⊕ ι → C(HandleSphere (k + 1), HandleSphere (k + 1) × F₁) :=
    Sum.elim (fun _ => meridian k) (fun _ => parallel k) with hβ
  set ν : ι ⊕ ι → ι := Sum.elim id id with hν
  have hβ1 : ∀ t a, ‖(β t a).2‖ = 1 := by
    rintro (t | t) a
    · exact mem_sphere_zero_iff_norm.1 a.2
    · exact mem_sphere_zero_iff_norm.1 (basePoint k).2
  have hbd : ∀ (F : ι → FramedTube U P.map k) t, boundarySpheres F t = (F (ν t)).comp (β t) := by
    intro F t
    rcases t with t | t <;> rfl
  have hsg : ∀ t a, (boundarySpheres g t a).1.1 ∈ (coreUnion f)ᶜ := fun t a => by
    rw [← hC]
    exact hg.boundary_notMem t a
  unfold DegreeOneNormalMap.IsTubeSystem.relations
  rw [relationsOff_congr hC hg.boundary_notMem hsg]
  refine congrArg (fun F => LinearMap.ker (combination F)) (funext fun t => ?_)
  set i := ν t with hi
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : F₁) 1).exists_bound_of_continuousOn
    ((h₁c i).continuousOn.add (h₂c i).continuousOn)
  obtain ⟨e₀, he₀, hmin⟩ : ∃ m : ℝ, 0 < m ∧ ∀ b : F₁, ‖b‖ = 1 → m ≤ σ₂ i b := by
    have hn : (sphere (0 : F₁) 1).Nonempty :=
      ⟨_, (basePoint k).2⟩
    obtain ⟨b₀, -, hb₀⟩ := (isCompact_sphere (0 : F₁) 1).exists_isMinOn hn (h₂c i).continuousOn
    exact ⟨σ₂ i b₀, h₂p i b₀, fun b hb => hb₀ (mem_sphere_zero_iff_norm.2 hb)⟩
  have hM0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 (mem_closedBall_self zero_le_one))
  set ε : ℝ := min (min ρ 1) (e₀ / (M₁ + 1)) with hε
  have hε0 : 0 < ε := lt_min (lt_min hρ one_pos) (div_pos he₀ (by linarith))
  have hερ : ε ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : ∀ b : F₁, ‖b‖ ≤ 1 → σ₁ i b * ε ≤ e₀ ∧ σ₂ i b * ε ≤ e₀ := by
    intro b hb
    have h := hM₁ b (mem_closedBall_zero_iff.2 hb)
    change ‖σ₁ i b + σ₂ i b‖ ≤ M₁ at h
    rw [Real.norm_of_nonneg (add_nonneg (h₁p i b).le (h₂p i b).le)] at h
    have he : M₁ * ε ≤ e₀ := by
      have h' := mul_le_mul_of_nonneg_left (min_le_right (min ρ 1) (e₀ / (M₁ + 1))) hM0
      refine h'.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith [(h₂p i b).le]) hε0.le).trans he
    · exact (mul_le_mul_of_nonneg_right (by linarith [(h₁p i b).le]) hε0.le).trans he
  set c : I → ℝ := fun s => 1 - (s : ℝ) * (1 - ε) with hc
  have hc0 : ∀ s, 0 < c s := fun s => by
    have h := mul_le_of_le_one_left (sub_nonneg.2 hε1) s.2.2
    change 0 < 1 - (s : ℝ) * (1 - ε)
    linarith
  have hcc : Continuous c :=
    continuous_const.sub (continuous_subtype_val.mul continuous_const)
  have hc00 : c 0 = 1 := by
    change 1 - (0 : ℝ) * (1 - ε) = 1
    ring
  have hc1 : c 1 = ε := by
    change 1 - (1 : ℝ) * (1 - ε) = ε
    ring
  have hb1 : Continuous fun x : I × HandleSphere (k + 1) => (β t x.2).1 :=
    continuous_fst.comp ((β t).continuous.comp continuous_snd)
  have hb2 : Continuous fun x : I × HandleSphere (k + 1) => (β t x.2).2 :=
    continuous_snd.comp ((β t).continuous.comp continuous_snd)
  have shrink : ∀ (F : ι → FramedTube U P.map k) (hF : P.IsTubeSystem F)
      (_ : coreUnion F = coreUnion f) (h : ∀ a, (boundarySpheres F t a).1.1 ∈ (coreUnion f)ᶜ),
      ∃ (m : C(HandleSphere (k + 1), Cover U P.map)) (hm : ∀ a, (m a).1.1 ∈ (coreUnion f)ᶜ),
        (∀ a, m a = F i ((β t a).1, ε • (β t a).2)) ∧
        (sphereImage (liftOff (coreUnion f) (boundarySpheres F t) h) :
          Homology ℤ (Cover U (offMap P.map (coreUnion f))) k) =
          sphereImage (liftOff (coreUnion f) m hm) := by
    intro F hF hFC h
    set Q : C(I × HandleSphere (k + 1), Cover U P.map) :=
      ⟨fun x => F i ((β t x.2).1, c x.1 • (β t x.2).2), (F i).continuous.comp
        (hb1.prodMk ((hcc.comp continuous_fst).smul hb2))⟩ with hQ
    have hQm : ∀ x, (Q x).1.1 ∈ (coreUnion f)ᶜ := fun x => by
      rw [← hFC]
      refine hF.notMem_coreUnion _ _ (smul_ne_zero (hc0 _).ne' (norm_pos_iff.1 ?_))
      rw [hβ1]
      exact one_pos
    set m : C(HandleSphere (k + 1), Cover U P.map) :=
      Q.comp ⟨fun a => (1, a), continuous_const.prodMk continuous_id⟩ with hm
    have hmm : ∀ a, (m a).1.1 ∈ (coreUnion f)ᶜ := fun a => hQm (1, a)
    refine ⟨m, hmm, fun a => ?_, sphereImage_liftOff_eq _ h hmm Q hQm (fun a => ?_) fun a => rfl⟩
    · change F i ((β t a).1, c 1 • (β t a).2) = _
      rw [hc1]
    · change F i ((β t a).1, c 0 • (β t a).2) = boundarySpheres F t a
      rw [hc00, one_smul, hbd]
      rfl
  obtain ⟨m₁, hm₁, em₁, q₁⟩ := shrink f hf rfl (hf.boundary_notMem t)
  obtain ⟨m₂, hm₂, em₂, q₂⟩ := shrink g hg hC (hsg t)
  rw [q₂, q₁]
  set d : I × HandleSphere (k + 1) → ℝ := fun x =>
    ((1 - (x.1 : ℝ)) * σ₁ i (ε • (β t x.2).2) + (x.1 : ℝ) * σ₂ i (ε • (β t x.2).2)) * ε with hd
  have hdc : Continuous d := by
    have hs : Continuous fun x : I × HandleSphere (k + 1) => ε • (β t x.2).2 := hb2.const_smul ε
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((h₁c i).comp hs)).add ((continuous_subtype_val.comp continuous_fst).mul
        ((h₂c i).comp hs))).mul continuous_const
  set Q : C(I × HandleSphere (k + 1), Cover U P.map) :=
    ⟨fun x => G i ((β t x.2).1, d x • (β t x.2).2),
      (G i).continuous.comp (hb1.prodMk (hdc.smul hb2))⟩ with hQ
  have hQm : ∀ x, (Q x).1.1 ∈ (coreUnion f)ᶜ := by
    intro x
    set a := (β t x.2).1
    set b := (β t x.2).2 with hbdef
    have hb : ‖b‖ = 1 := hβ1 t x.2
    have hεb : ‖ε • b‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le, hb, mul_one]
      exact hε1
    obtain ⟨hs₁, hs₂⟩ := hsmall _ hεb
    have hd0 : 0 < d x := by
      refine mul_pos ?_ hε0
      rcases lt_or_ge (x.1 : ℝ) 1 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (h₁p _ _))
          (mul_nonneg x.1.2.1 (h₂p _ _).le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 x.1.2.2) (h₁p _ _).le)
          (mul_pos (lt_of_lt_of_le one_pos h) (h₂p _ _))
    have hdle : d x ≤ σ₂ i b := by
      refine le_trans ?_ (hmin b hb)
      have h₁ := mul_le_mul_of_nonneg_left hs₁ (sub_nonneg.2 x.1.2.2)
      have h₂ := mul_le_mul_of_nonneg_left hs₂ x.1.2.1
      change ((1 - (x.1 : ℝ)) * σ₁ i (ε • b) + (x.1 : ℝ) * σ₂ i (ε • b)) * ε ≤ e₀
      linarith
    have hivt : d x ∈ (fun r : ℝ => σ₂ i (r • b) * r) '' Icc 0 1 := by
      refine intermediate_value_Icc zero_le_one
        (((h₂c i).comp (continuous_id.smul continuous_const)).mul continuous_id).continuousOn ?_
      refine ⟨?_, ?_⟩
      · change σ₂ i ((0 : ℝ) • b) * 0 ≤ d x
        rw [mul_zero]
        exact hd0.le
      · change d x ≤ σ₂ i ((1 : ℝ) • b) * 1
        rw [one_smul, mul_one]
        exact hdle
    obtain ⟨r, hr, e⟩ := hivt
    have hr0 : r ≠ 0 := by
      rintro rfl
      change σ₂ i ((0 : ℝ) • b) * 0 = d x at e
      rw [mul_zero] at e
      exact hd0.ne e
    change σ₂ i (r • b) * r = d x at e
    have eQ : Q x = g i (a, r • b) := by
      change G i (a, d x • b) = _
      rw [hgG, smul_smul, e]
    rw [eQ, ← hC]
    refine hg.notMem_coreUnion _ _ (smul_ne_zero hr0 (norm_pos_iff.1 ?_))
    rw [hb]
    exact one_pos
  refine sphereImage_liftOff_eq _ hm₁ hm₂ Q hQm (fun a => ?_) fun a => ?_
  · have hεb : ‖ε • (β t a).2‖ ≤ ρ := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le, hβ1, mul_one]
      exact hερ
    rw [em₁, hfG _ _ _ hεb]
    change G i ((β t a).1, d (0, a) • (β t a).2) = _
    have e : d (0, a) = σ₁ i (ε • (β t a).2) * ε := by
      change ((1 - (0 : ℝ)) * σ₁ i (ε • (β t a).2) + (0 : ℝ) * σ₂ i (ε • (β t a).2)) * ε = _
      ring
    rw [e, smul_smul]
  · rw [em₂, hgG]
    change G i ((β t a).1, d (1, a) • (β t a).2) = _
    have e : d (1, a) = σ₂ i (ε • (β t a).2) * ε := by
      change ((1 - (1 : ℝ)) * σ₁ i (ε • (β t a).2) + (1 : ℝ) * σ₂ i (ε • (β t a).2)) * ε = _
      ring
    rw [e, smul_smul]

end Radial

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem relations_eq_of_isShrinking
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Fintype ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 1) (hfree : ∀ τ ∈ Icc s t, τ ∉ crossingTimes K)
    (f g : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (hg : P.IsTubeSystem g)
    (hfs : IsShrinking K f s) (hgt : IsShrinking K g t) : hf.relations = hg.relations := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine Submodule.ext fun x => ?_
    rw [Subsingleton.elim x 0]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have hint : ∀ i (q : ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))),
      (manifoldModel (2 * k + 1)).IsInteriorPoint (K i q).1.1 := fun i q =>
    ((hK.isLocalDiffeomorph i q.1 q.2).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  let N := ManifoldInterior (manifoldModel (2 * k + 1)) P.manifold
  set c : ι → ℝ × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) → N :=
    fun i q => ManifoldInterior.mk (K i q).1.1 (hint i q) with hc
  have hcs : ∀ i, ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (c i) :=
    fun i q => ManifoldInterior.contMDiffAt_iff_val.mpr (hK.smooth i q)
  obtain ⟨e, he⟩ : ∃ e : ι → ℕ, Injective e :=
    ⟨fun i => (Fintype.equivFin ι i).val, fun a b h =>
      (Fintype.equivFin ι).injective (Fin.val_injective h)⟩
  set m : ι → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → (Fin (2 * k + 1) → ℝ) :=
    fun i => modelTube k (e i) with hm
  have hmi : Injective fun x : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
      m x.1 x.2 := by
    rintro ⟨i, p⟩ ⟨j, q⟩ h
    obtain ⟨h₁, h₂⟩ := eq_of_modelTube_eq h
    exact Prod.ext (he h₁) h₂
  have hml : ∀ i, IsLocalDiffeomorph (tubeModel (k + 1) k) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (m i) :=
    fun i => isLocalDiffeomorph_modelTube (e i)
  have : Nonempty (ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))) :=
    ⟨(Classical.arbitrary ι, (basePoint k, 0))⟩
  set pick := invFun fun x : ι × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
    m x.1 x.2 with hpick
  have hpm : ∀ i p, pick (m i p) = (i, p) := fun i p => leftInverse_invFun hmi (i, p)
  set f₀ : ℝ × (Fin (2 * k + 1) → ℝ) → N := fun z => c (pick z.2).1 (z.1, (pick z.2).2) with hf₀
  have hfm : ∀ τ i p, f₀ (τ, m i p) = c i (τ, p) := fun τ i p => by
    change c (pick (m i p)).1 (τ, (pick (m i p)).2) = _
    rw [hpm]
  have hloc : ∀ i p, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (tubeModel (k + 1) k)
      (Fin (2 * k + 1) → ℝ) (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) ∞,
      m i p ∈ Ψ.source ∧ ∀ v ∈ Ψ.source, m i (Ψ v) = v := fun i p =>
    ⟨(hml i p).localInverse, (hml i p).localInverse_mem_source, fun v hv =>
      (hml i p).localInverse_right_inv hv⟩
  have hfsm : ∀ i p τ, ∀ᶠ z in 𝓝 (τ, m i p), ContMDiffAt (𝓘(ℝ).prod
      𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ f₀ z := by
    intro i p τ
    obtain ⟨Ψ, hmem, hΨ⟩ := hloc i p
    have ho : IsOpen (univ ×ˢ Ψ.source : Set (ℝ × (Fin (2 * k + 1) → ℝ))) :=
      isOpen_univ.prod Ψ.open_source
    filter_upwards [ho.mem_nhds ⟨mem_univ τ, hmem⟩] with z hz
    have hz' : ∀ᶠ y in 𝓝 z, f₀ y = c i (y.1, Ψ y.2) := by
      filter_upwards [ho.mem_nhds hz] with y hy
      have h := hfm y.1 i (Ψ y.2)
      rwa [hΨ _ hy.2] at h
    have hΨs : ContMDiffAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (tubeModel (k + 1) k) ∞ Ψ z.2 :=
      Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hz.2)
    have h : ContMDiffAt (𝓘(ℝ).prod 𝓘(ℝ, Fin (2 * k + 1) → ℝ)) 𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞
        (fun y : ℝ × (Fin (2 * k + 1) → ℝ) => c i (y.1, Ψ y.2)) z :=
      (hcs i _).comp z (contMDiffAt_fst.prodMk (hΨs.comp z contMDiffAt_snd))
    exact h.congr_of_eventuallyEq hz'
  have : Nonempty N := ⟨c (Classical.arbitrary ι) (0, (basePoint k, 0))⟩
  obtain ⟨Am⟩ := nonempty_ambient (Fin (2 * k + 1) → ℝ) N
  let _ := Am.copyRetract
  set F : ℝ → (Fin (2 * k + 1) → ℝ) → Am.Copy := fun τ v => Am.toCopy (f₀ (τ, v)) with hF
  have : CompactSpace (HandleSphere (k + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  set K₀ : Set (Fin (2 * k + 1) → ℝ) :=
    range fun x : ι × HandleSphere (k + 1) => m x.1 (x.2, 0) with hK₀
  have hK₀c : IsCompact K₀ := by
    let _ : TopologicalSpace ι := ⊥
    have : DiscreteTopology ι := ⟨rfl⟩
    exact isCompact_range (continuous_prod_of_discrete_left.2 fun i =>
      (contMDiff_modelTube (e i)).continuous.comp (continuous_id.prodMk continuous_const))
  have hFs : ∀ τ, ∀ v ∈ K₀, SmoothAt (fun z : ℝ × (Fin (2 * k + 1) → ℝ) => F z.1 z.2) (τ, v) := by
    rintro τ _ ⟨⟨i, a⟩, rfl⟩
    have h := hfsm i (a, 0) τ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact smoothAt_toCopy_comp Am h
  have hemb : ∀ τ ∈ Icc s t, EmbeddingOn (F τ) K₀ := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨i, a⟩, rfl⟩
      obtain ⟨Ψ, hmem, hΨ⟩ := hloc i (a, 0)
      have hsm : ∀ᶠ v in 𝓝 (m i (a, 0)), ContMDiffAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          𝓘(ℝ, Fin (2 * k + 1) → ℝ) ∞ (fun v => f₀ (τ, v)) v := by
        have hc' : Continuous fun v : Fin (2 * k + 1) → ℝ => (τ, v) :=
          continuous_const.prodMk continuous_id
        filter_upwards [hc'.continuousAt.eventually (hfsm i (a, 0) τ)] with v hv
        exact hv.comp v (contMDiffAt_const.prodMk contMDiffAt_id)
      refine immersionAt_toCopy_comp Am hsm ?_
      have hΨl : IsLocalDiffeomorphAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (tubeModel (k + 1) k) ∞ Ψ
          (m i (a, 0)) := Ψ.isLocalDiffeomorphAt _ _ _ hmem
      have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1)) ∞
          (fun v => (K i (τ, Ψ v)).1.1) (m i (a, 0)) :=
        IsLocalDiffeomorphAt.comp (hf := hΨl) (hg := hK.isLocalDiffeomorph i τ _)
      have e' : (fun v => (f₀ (τ, v)).val) =ᶠ[𝓝 (m i (a, 0))] fun v => (K i (τ, Ψ v)).1.1 := by
        filter_upwards [Ψ.open_source.mem_nhds hmem] with v hv
        have h := hfm τ i (Ψ v)
        rw [hΨ v hv] at h
        rw [h]
        rfl
      have hfd : MDifferentiableAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) 𝓘(ℝ, Fin (2 * k + 1) → ℝ)
          (fun v => f₀ (τ, v)) (m i (a, 0)) := hsm.self_of_nhds.mdifferentiableAt (by simp)
      have hvd : MDifferentiableAt 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
          (ManifoldInterior.val : N → P.manifold) (f₀ (τ, m i (a, 0))) :=
        (ManifoldInterior.isLocalDiffeomorphAt_val _).contMDiffAt.mdifferentiableAt (by simp)
      have h₂ := mfderiv_comp (m i (a, 0)) hvd hfd
      have h₃ : Injective (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
          (fun v => (f₀ (τ, v)).val) (m i (a, 0))) := by
        rw [e'.mfderiv_eq]
        exact (h₁.mfderivToContinuousLinearEquiv (by simp)).injective
      intro x y hxy
      refine h₃ ?_
      change mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
        (ManifoldInterior.val ∘ fun v => f₀ (τ, v)) (m i (a, 0)) x =
        mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
        (ManifoldInterior.val ∘ fun v => f₀ (τ, v)) (m i (a, 0)) y
      rw [h₂]
      exact congrArg (fun u => (mfderiv 𝓘(ℝ, Fin (2 * k + 1) → ℝ) (manifoldModel (2 * k + 1))
        (ManifoldInterior.val : N → P.manifold) (f₀ (τ, m i (a, 0)))) u) hxy
    · rintro _ ⟨⟨i, a⟩, rfl⟩ _ ⟨⟨j, b⟩, rfl⟩ h
      have h' : f₀ (τ, m i (a, 0)) = f₀ (τ, m j (b, 0)) := (copyHomeomorph Am).injective h
      rw [hfm, hfm] at h'
      have h'' : trackCore K (i, a) τ = trackCore K (j, b) τ := congrArg ManifoldInterior.val h'
      by_cases hne : ((i, a) : ι × HandleSphere (k + 1)) = (j, b)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hne
        rfl
      exact absurd ⟨⟨hs.trans hτ.1, hτ.2.trans ht⟩, (i, a), (j, b), hne, h''⟩ (hfree τ hτ)
  obtain ⟨r, τ, B, hr, hr0, hB, hfix, hτc, hτ0, hτ1, htr⟩ :=
    tracks_of_embedding hK₀c hst (fun τ _ v hv => hFs τ v hv) hemb
  obtain ⟨Fi, hFi, hFi0, hFic, -, hFit⟩ :=
    exists_isotopy_of_track Am (U := univ) r hr hr0 B hB (subset_univ _) hfix
  obtain ⟨H, hH, hH0, hHi, hHv⟩ := exists_isotopy_extend («I» := manifoldModel (2 * k + 1))
    (M := P.manifold) Fi hFi hFi0 hFic
  have hpres : ∀ (d : I) (x : P.manifold), (manifoldModel (2 * k + 1)).IsInteriorPoint x →
      (manifoldModel (2 * k + 1)).IsInteriorPoint (H.slice d x) := by
    intro d x h
    have e := hHv d (ManifoldInterior.mk x h)
    change H.slice d x = _ at e
    rw [e]
    exact ManifoldInterior.val_mem _
  have hJ : ContMDiff ((𝓡∂ 1).prod (manifoldModel (2 * k + 1))) (manifoldModel (2 * k + 1)) ∞
      fun q : I × P.manifold => H.slice q.1 q.2 :=
    contMDiff_snd.comp (H.contMDiff_of_isSmooth hH).1
  obtain ⟨Γ, hΓb, hΓ0, hΓg⟩ := exists_lift_isotopy (U := U) P.map (fun d x => H.slice d x)
    hJ.continuous (fun x => by rw [hH0]; rfl)
  have hsl := fun d : I => H.contMDiff_slice hH d
  obtain ⟨Ht, hHt, hHΓ, -, hrel⟩ := exists_transportedTubes P f hf (fun d x => H.slice d x) Γ
    (fun d => (hsl d).1)
    (fun d x => bijective_mfderiv_of_inverse (hsl d).1 (hsl d).2 (H.slice d).symm_apply_apply
      (H.slice d).apply_symm_apply x)
    (continuous_tangentMap_slice hJ) (fun d => (H.slice d).bijective) hpres hΓb hΓ0 hΓg
  rw [← hrel]
  have hev : ∀ᶠ v in 𝓝ˢ K₀, ∀ d ∈ Icc (0 : ℝ) 1, r (d, F s v) = F (τ d) v := htr
  have huni : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ ∀ a (b : EuclideanSpace ℝ (Fin (k + 1))), ‖b‖ < ρ →
      ∀ d ∈ Icc (0 : ℝ) 1, r (d, F s (m i (a, b))) = F (τ d) (m i (a, b)) := by
    intro i
    obtain ⟨O, hO, hKO, hOp⟩ := eventually_nhdsSet_iff_exists.1 hev
    have hc' : Continuous (m i) := (contMDiff_modelTube (e i)).continuous
    have hsub : (univ : Set (HandleSphere (k + 1))) ×ˢ
        ({0} : Set (EuclideanSpace ℝ (Fin (k + 1)))) ⊆ m i ⁻¹' O := by
      rintro ⟨a, b⟩ ⟨-, hb⟩
      rw [mem_singleton_iff] at hb
      subst hb
      exact hKO ⟨(i, a), rfl⟩
    obtain ⟨u, v', -, hv', hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
      isCompact_singleton (hO.preimage hc') hsub
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hv' 0 (h0v rfl)
    exact ⟨ρ, hρ, fun a b hb => hOp _ (huv ⟨hu (mem_univ a),
      hball (mem_ball_zero_iff.2 hb)⟩)⟩
  choose ρ hρ hρp using huni
  have hlift : ∀ i a (b : EuclideanSpace ℝ (Fin (k + 1))), ‖b‖ < ρ i →
      Γ (1, K i (s, (a, b))) = K i (t, (a, b)) := by
    intro i a b hb
    have cov : IsCoveringMap (Cover.base U P.map) :=
      (Even.Cover.isQuotientCoveringMap_base U P.map).isCoveringMap
    set τ' : I → ℝ := fun d => τ d with hτ'
    have hbase : ∀ d : I, H.slice d (K i (s, (a, b))).1.1 = (K i (τ' d, (a, b))).1.1 := by
      intro d
      have h := hρp i a b hb d d.2
      have h' : Fi.slice d (f₀ (s, m i (a, b))) = f₀ (τ d, m i (a, b)) := by
        rw [hFit]
        change Am.ofCopy (r (d, F s (m i (a, b)))) = _
        rw [h]
        exact Am.ofCopy_toCopy _
      rw [hfm, hfm] at h'
      have h'' := hHv d (c i (s, (a, b)))
      rw [h'] at h''
      exact h''
    have e : (fun d : I => Γ (d, K i (s, (a, b)))) = fun d => K i (τ' d, (a, b)) := by
      refine cov.eq_of_comp_eq (Γ.continuous.comp (continuous_id.prodMk continuous_const))
        ((K i).continuous.comp ((hτc.comp continuous_subtype_val).prodMk continuous_const))
        (funext fun d => ?_) 0 ?_
      · change (Γ (d, K i (s, (a, b)))).1.1 = (K i (τ' d, (a, b))).1.1
        rw [hΓb]
        exact hbase d
      · change Γ (0, K i (s, (a, b))) = K i (τ 0, (a, b))
        rw [hΓ0, hτ0]
    have h := congrFun e 1
    change Γ (1, K i (s, (a, b))) = K i (τ 1, (a, b)) at h
    rwa [hτ1] at h
  choose σ₁ h₁c h₁p h₁ using hfs
  choose σ₂ h₂c h₂p h₂ using hgt
  have hsmall : ∀ i, ∃ η : ℝ, 0 < η ∧ ∀ b : EuclideanSpace ℝ (Fin (k + 1)), ‖b‖ ≤ η →
      ‖σ₁ i b • b‖ < ρ i := by
    intro i
    have hc' : Continuous fun b => σ₁ i b • b := (h₁c i).smul continuous_id
    have h : ∀ᶠ b in 𝓝 (0 : EuclideanSpace ℝ (Fin (k + 1))), ‖σ₁ i b • b‖ < ρ i :=
      hc'.norm.continuousAt.eventually_lt_const (by
        change ‖σ₁ i 0 • (0 : EuclideanSpace ℝ (Fin (k + 1)))‖ < ρ i
        rw [smul_zero, norm_zero]
        exact hρ i)
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 h
    exact ⟨η / 2, half_pos hη, fun b hb => h (by
      rw [dist_zero_right]
      linarith)⟩
  choose η hη hηp using hsmall
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
  set G : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), Cover U P.map) :=
    fun i => timeSlice (K i) t with hG
  refine relations_eq_of_radial hHt hg G σ₁ σ₂ h₁c h₂c h₁p h₂p (hη i₀) (fun i a b hb => ?_)
    fun i a b => h₂ i a b
  rw [hHΓ, h₁ i a b]
  exact hlift i a _ (hηp i b (hb.trans (hi₀ i)))

end

end Novikov.WallSurgery.Odd
