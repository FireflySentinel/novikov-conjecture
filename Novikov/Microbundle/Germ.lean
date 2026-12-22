module

public import Novikov.Microbundle.Basic
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Topology Filter Metric

namespace Novikov.TopologicalMicrobundle

variable {n : ℕ} {B E E' : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace E']

theorem isOpen_image_of_fiber_injective {O : Set (B × (Fin n → ℝ))} (hO : IsOpen O)
    {G : B × (Fin n → ℝ) → B × (Fin n → ℝ)} (hG : ContinuousOn G O)
    (h1 : ∀ w ∈ O, (G w).1 = w.1) (hi : InjOn G O) : IsOpen (G '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨⟨b₀, y₀⟩, h₀, rfl⟩
  obtain ⟨U, T, hU, hT, hbU, hyT, hUT⟩ := isOpen_prod_iff.mp hO b₀ y₀ h₀
  obtain ⟨ε, hε, hεT⟩ := nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hyT)
  have hsub : ∀ b ∈ U, ∀ y ∈ closedBall y₀ ε, (b, y) ∈ O := fun b hb y hy => hUT ⟨hb, hεT hy⟩
  have hcont : ∀ b ∈ U, ContinuousOn (fun y => (G (b, y)).2) (closedBall y₀ ε) := fun b hb =>
    continuous_snd.comp_continuousOn
      (hG.comp (Continuous.prodMk_right b).continuousOn fun y hy => hsub b hb y hy)
  have hinj : ∀ b ∈ U, InjOn (fun y => (G (b, y)).2) (closedBall y₀ ε) := fun b hb y hy z hz h =>
    congrArg Prod.snd (hi (hsub b hb y hy) (hsub b hb z hz)
      (Prod.ext ((h1 _ (hsub b hb y hy)).trans (h1 _ (hsub b hb z hz)).symm) h))
  have hopen : ∀ b ∈ U, IsOpen ((fun y => (G (b, y)).2) '' ball y₀ ε) := fun b hb =>
    OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl
      ((hcont b hb).mono ball_subset_closedBall) ((hinj b hb).mono ball_subset_closedBall)
      isOpen_ball
  obtain ⟨δ, hδ, hδy⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hopen b₀ hbU).mem_nhds (mem_image_of_mem _ (mem_ball_self hε)))
  have htube : ∀ᶠ b in 𝓝 b₀, ∀ y ∈ closedBall y₀ ε,
      dist (G (b, y)).2 (G (b₀, y)).2 < δ / 2 := by
    refine (isCompact_closedBall y₀ ε).eventually_forall_of_forall_eventually fun y hy => ?_
    have h₁ : ContinuousAt (fun w => (G w).2) (b₀, y) :=
      continuousAt_snd.comp (hG.continuousAt (hO.mem_nhds (hsub b₀ hbU y hy)))
    have h₂ : ContinuousAt (fun w : B × (Fin n → ℝ) => (G (b₀, w.2)).2) (b₀, y) :=
      ContinuousAt.comp (g := fun w => (G w).2) (f := fun w : B × (Fin n → ℝ) => (b₀, w.2)) h₁
        (continuousAt_const.prodMk continuousAt_snd)
    exact (h₁.dist h₂).eventually_lt continuousAt_const (by simpa using half_pos hδ)
  obtain ⟨V, hV, hVo, hbV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hbU) htube)
  refine mem_of_superset (prod_mem_nhds (hVo.mem_nhds (by rw [h1 _ h₀]; exact hbV))
    (ball_mem_nhds (G (b₀, y₀)).2 (half_pos hδ))) ?_
  rintro ⟨b, u⟩ ⟨hb, hu⟩
  have hbU' := (hV hb).1
  have hclose := (hV hb).2
  have hcover : ball (G (b₀, y₀)).2 (δ / 2) ⊆ (fun y => (G (b, y)).2) '' ball y₀ ε ∪
      ((fun y => (G (b, y)).2) '' closedBall y₀ ε)ᶜ := by
    intro v hv
    by_cases h : v ∈ (fun y => (G (b, y)).2) '' closedBall y₀ ε
    · obtain ⟨y, hy, rfl⟩ := h
      refine Or.inl ⟨y, ?_, rfl⟩
      rcases (mem_closedBall.mp hy).lt_or_eq with hlt | heq
      · exact hlt
      · refine absurd ?_ (show ¬ (G (b₀, y)).2 ∈ closedBall (G (b₀, y₀)).2 δ from fun hm => ?_)
        · rw [mem_closedBall]
          have h₁ := dist_triangle (G (b₀, y)).2 (G (b, y)).2 (G (b₀, y₀)).2
          have h₂ := hclose y hy
          rw [dist_comm] at h₂
          have h₃ := mem_ball.mp hv
          linarith
        · obtain ⟨z, hz, hzy⟩ := hδy hm
          have hzy' := hinj b₀ hbU (ball_subset_closedBall hz) hy hzy
          rw [hzy', mem_ball, heq] at hz
          exact lt_irrefl _ hz
    · exact Or.inr h
  have hcl : IsClosed ((fun y => (G (b, y)).2) '' closedBall y₀ ε) :=
    ((isCompact_closedBall y₀ ε).image_of_continuousOn (hcont b hbU')).isClosed
  have hmain : ball (G (b₀, y₀)).2 (δ / 2) ⊆ (fun y => (G (b, y)).2) '' ball y₀ ε := by
    refine (convex_ball _ _).isPreconnected.subset_left_of_subset_union (hopen b hbU')
      hcl.isOpen_compl ?_ hcover ?_
    · exact disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
    · exact ⟨(G (b, y₀)).2, mem_ball.mpr (hclose y₀ (mem_closedBall_self hε.le)),
        y₀, mem_ball_self hε, rfl⟩
  obtain ⟨y, hy, hyu⟩ := hmain hu
  have hm := hsub b hbU' y (ball_subset_closedBall hy)
  exact ⟨(b, y), hm, Prod.ext (h1 _ hm) hyu⟩

theorem exists_openPartialHomeomorph_of_injOn (b : TopologicalMicrobundle B E (Fin n → ℝ))
    (b' : TopologicalMicrobundle B E' (Fin n → ℝ)) {A : Set B} {D : Set E} (hD : IsOpen D)
    (hs : ∀ x ∈ A, b.sectionMap x ∈ D) (g : E → E') (hg : ContinuousOn g D)
    (hsec : ∀ x ∈ A, g (b.sectionMap x) = b'.sectionMap x)
    (hp : ∀ z ∈ D, b'.projection (g z) = b.projection z) (hi : InjOn g D) :
    ∃ e : OpenPartialHomeomorph E E',
      (∀ x ∈ A, b.sectionMap x ∈ e.source) ∧ e.source ⊆ D ∧ EqOn e g e.source := by
  classical
  by_cases hE : Nonempty E
  swap
  · have hE' : IsEmpty E' := ⟨fun z => hE ⟨b.sectionMap (b'.projection z)⟩⟩
    have hE₀ : IsEmpty E := not_nonempty_iff.mp hE
    refine ⟨(Homeomorph.empty (X := E) (Y := E')).toOpenPartialHomeomorph, fun x _ => ?_,
      fun z => isEmptyElim z, fun z => isEmptyElim z⟩
    exact isEmptyElim (b.sectionMap x)
  choose h hx hhp hhs using b.localCoordinates
  choose h' hx' hhp' hhs' using b'.localCoordinates
  let N : B → Set E := fun x => (D ∩ g ⁻¹' (h' x).source) ∩ (h x).source
  have hN : ∀ x, IsOpen (N x) := fun x =>
    (hg.isOpen_inter_preimage hD (h' x).open_source).inter (h x).open_source
  have hopen : ∀ x, ∀ M ⊆ N x, IsOpen M → IsOpen (g '' M) := by
    intro x M hM hMo
    have hMh : M ⊆ (h x).source := fun z hz => (hM hz).2
    have hO : IsOpen (h x '' M) := (h x).isOpen_image_of_subset_source hMo hMh
    have hmem : ∀ w ∈ h x '' M, (h x).symm w ∈ M := by
      rintro _ ⟨z, hz, rfl⟩
      rwa [(h x).left_inv (hMh hz)]
    let G : B × (Fin n → ℝ) → B × (Fin n → ℝ) := fun w => h' x (g ((h x).symm w))
    have hGt : G '' (h x '' M) ⊆ (h' x).target := by
      rintro _ ⟨w, hw, rfl⟩
      exact (h' x).map_source (hM (hmem w hw)).1.2
    have hsymm : ContinuousOn (h x).symm (h x '' M) :=
      (h x).continuousOn_symm.mono (image_subset_iff.mpr fun z hz => (h x).map_source (hMh hz))
    have hGc : ContinuousOn G (h x '' M) :=
      (h' x).continuousOn.comp (hg.comp hsymm fun w hw => (hM (hmem w hw)).1.1)
        fun w hw => (hM (hmem w hw)).1.2
    have h1 : ∀ w ∈ h x '' M, (G w).1 = w.1 := by
      intro w hw
      have hm := hM (hmem w hw)
      change (h' x (g ((h x).symm w))).1 = w.1
      rw [hhp' x _ hm.1.2, hp _ hm.1.1, ← hhp x _ hm.2]
      obtain ⟨z, hz, rfl⟩ := hw
      rw [(h x).left_inv (hMh hz)]
    have hGi : InjOn G (h x '' M) := by
      intro w hw v hv hwv
      have hmw := hM (hmem w hw)
      have hmv := hM (hmem v hv)
      have h₁ := (h' x).injOn hmw.1.2 hmv.1.2 hwv
      have h₂ := hi hmw.1.1 hmv.1.1 h₁
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨z', hz', rfl⟩ := hv
      rw [(h x).left_inv (hMh hz), (h x).left_inv (hMh hz')] at h₂
      rw [h₂]
    have heq : g '' M = (h' x).symm '' (G '' (h x '' M)) := by
      rw [image_image, image_image]
      refine image_congr fun z hz => ?_
      change g z = (h' x).symm (h' x (g ((h x).symm (h x z))))
      rw [(h x).left_inv (hMh hz), (h' x).left_inv (hM hz).1.2]
    rw [heq]
    exact (h' x).isOpen_image_symm_of_subset_target
      (isOpen_image_of_fiber_injective hO hGc h1 hGi) hGt
  let S : Set E := ⋃ x ∈ A, N x
  have hS : IsOpen S := isOpen_biUnion fun x _ => hN x
  have hSD : S ⊆ D := iUnion₂_subset fun x _ z hz => hz.1.1
  have hSo : IsOpenMap (S.domRestrict g) := by
    intro M hM
    obtain ⟨M', hM', rfl⟩ := isOpen_induced_iff.mp hM
    have heq : S.domRestrict g '' (Subtype.val ⁻¹' M') = ⋃ x ∈ A, g '' (N x ∩ M') := by
      ext w
      simp only [mem_image, mem_iUnion, mem_inter_iff, mem_preimage, domRestrict_apply, Subtype.exists]
      constructor
      · rintro ⟨z, hz, hzM, rfl⟩
        obtain ⟨x, hxA, hzN⟩ := mem_iUnion₂.mp hz
        exact ⟨x, hxA, z, ⟨hzN, hzM⟩, rfl⟩
      · rintro ⟨x, hxA, z, ⟨hzN, hzM⟩, rfl⟩
        exact ⟨z, mem_iUnion₂.mpr ⟨x, hxA, hzN⟩, hzM, rfl⟩
    rw [heq]
    exact isOpen_biUnion fun x _ => hopen x _ inter_subset_left ((hN x).inter hM')
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict ((hi.mono hSD).toPartialEquiv g S)
    (hg.mono hSD) hSo hS
  refine ⟨e, fun x hxA => ?_, hSD, fun _ _ => rfl⟩
  refine mem_iUnion₂.mpr ⟨x, hxA, ⟨hs x hxA, ?_⟩, hx x⟩
  change g (b.sectionMap x) ∈ (h' x).source
  rw [hsec x hxA]
  exact hx' x

def trivial (B : Type*) [TopologicalSpace B] (n : ℕ) :
    TopologicalMicrobundle B (B × (Fin n → ℝ)) (Fin n → ℝ) where
  sectionMap := ⟨fun x => (x, 0), continuous_id.prodMk continuous_const⟩
  projection := ⟨Prod.fst, continuous_fst⟩
  projection_section _ := rfl
  localCoordinates _ := ⟨OpenPartialHomeomorph.refl _, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩

def IsChartOver (b : TopologicalMicrobundle B E (Fin n → ℝ))
    (h : OpenPartialHomeomorph E (B × (Fin n → ℝ))) (A : Set B) : Prop :=
  (∀ z ∈ h.source, (h z).1 = b.projection z) ∧
    ∀ a ∈ A, b.sectionMap a ∈ h.source ∧ h (b.sectionMap a) = (a, 0)

theorem IsChartOver.mono {b : TopologicalMicrobundle B E (Fin n → ℝ)}
    {h : OpenPartialHomeomorph E (B × (Fin n → ℝ))} {A A' : Set B} (hh : b.IsChartOver h A)
    (hA : A' ⊆ A) : b.IsChartOver h A' :=
  ⟨hh.1, fun a ha => hh.2 a (hA ha)⟩

theorem exists_chartOver_of_mem (b : TopologicalMicrobundle B E (Fin n → ℝ)) (x : B) :
    ∃ h : OpenPartialHomeomorph E (B × (Fin n → ℝ)),
      b.IsChartOver h (b.sectionMap ⁻¹' h.source) ∧ b.sectionMap x ∈ h.source := by
  obtain ⟨e, hx, hp, hs⟩ := b.localCoordinates x
  exact ⟨e, ⟨hp, fun a ha => ⟨ha, hs a ha⟩⟩, hx⟩

theorem exists_chartOver (b : TopologicalMicrobundle B E (Fin n → ℝ)) {A : Set B} {D : Set E}
    (hD : IsOpen D) (k : E → Fin n → ℝ) (hk : ContinuousOn k D)
    (hs : ∀ a ∈ A, b.sectionMap a ∈ D ∧ k (b.sectionMap a) = 0)
    (hi : ∀ z ∈ D, ∀ w ∈ D, b.projection z = b.projection w → k z = k w → z = w) :
    ∃ h : OpenPartialHomeomorph E (B × (Fin n → ℝ)), b.IsChartOver h A ∧ h.source ⊆ D ∧
      ∀ z ∈ h.source, h z = (b.projection z, k z) := by
  obtain ⟨e, he, heD, heq⟩ := exists_openPartialHomeomorph_of_injOn b (trivial B n) (A := A) hD
    (fun a ha => (hs a ha).1) (fun z => (b.projection z, k z))
    (b.projection.continuous.continuousOn.prodMk hk)
    (fun a ha => Prod.ext (b.projection_section a) (hs a ha).2) (fun z _ => rfl)
    (fun z hz w hw h => hi z hz w hw (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine ⟨e, ⟨fun z hz => congrArg Prod.fst (heq hz), fun a ha => ⟨he a ha, ?_⟩⟩, heD,
    fun z hz => heq hz⟩
  rw [heq (he a ha)]
  exact Prod.ext (b.projection_section a) (hs a ha).2

end Novikov.TopologicalMicrobundle
