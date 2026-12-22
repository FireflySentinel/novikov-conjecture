module

public import Novikov.SmoothStructure.ProductTheorem.Line

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure Windowblind

section Glue

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : ℕ} {L : E ≃L[ℝ] (Fin (k + 1) → ℝ)}
  {φ : H ≃ₜ ManifoldHalfSpace (k + 1)} (hφ : ∀ h, manifoldModel (k + 1) (φ h) = L (I h))
  {X : Type*} [TopologicalSpace X]

include hφ in
theorem exists_concordance_refl (θ : DiffStructure I X) :
    ∃ Γ : θ.Concordance θ, Γ.IsConditioned ∧ Γ.IsRel univ := by
  obtain ⟨Γ, c, r⟩ := exists_concordance_of_embedding hφ θ id IsOpenEmbedding.id (f₀ := id)
    (f₁ := id) IsOpenEmbedding.id IsOpenEmbedding.id (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ => rfl
  have cast : ∀ σ τ : DiffStructure I X, σ = θ → τ = θ →
      (∃ Γ : σ.Concordance τ, Γ.IsConditioned ∧ Γ.IsRel univ) →
      ∃ Γ : θ.Concordance θ, Γ.IsConditioned ∧ Γ.IsRel univ := by
    rintro σ τ rfl rfl h
    exact h
  exact cast _ _ (DiffStructure.comap_id θ) (DiffStructure.comap_id θ)
    ⟨Γ, c, r univ isOpen_univ fun _ _ _ => rfl⟩

include hφ in
theorem exists_concordance_glue (σ τ : DiffStructure I X) (W₁ W₂ : Opens X)
    (cov : ∀ x, x ∈ W₁ ∨ x ∈ W₂) (Γ₁ : (σ.restrict W₁).Concordance (τ.restrict W₁))
    (Γ₂ : (σ.restrict W₂).Concordance (τ.restrict W₂)) (c₁ : Γ₁.IsConditioned)
    (c₂ : Γ₂.IsConditioned) (r₁ : Γ₁.IsRel {x : W₁ | x.1 ∈ W₂})
    (r₂ : Γ₂.IsRel {x : W₂ | x.1 ∈ W₁}) :
    ∃ Γ : σ.Concordance τ, Γ.IsConditioned := by
  have piece : ∀ (W : Opens X) (Γ : (σ.restrict W).Concordance (τ.restrict W)),
      ∃ (P : Opens (X × unitInterval)) (i : P → W × unitInterval) (io : IsOpenEmbedding i),
        (∀ z : X × unitInterval, z.1 ∈ W → z ∈ P) ∧ (∀ z : P, z.1.1 ∈ W) ∧
        (∀ z : P, ((i z).1 : X) = z.1.1 ∧ (i z).2 = z.1.2) ∧
        ∀ (θ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ P)
          (O : Opens (W × unitInterval))
          (_ : Γ.total.restrict O = ((θ.restrict W).prod interval).restrict O)
          (_ : ∀ z : Q, i (Opens.inclusion hQ z) ∈ O),
          (Γ.total.comap i io).comap (Opens.inclusion hQ) (Opens.isOpenEmbedding_of_le hQ)
            = (θ.prod interval).restrict Q := by
    intro W Γ
    have vW : IsOpenEmbedding (Subtype.val : W → X) := W.isOpen.isOpenEmbedding_subtypeVal
    let P : Opens (X × unitInterval) := ⟨Prod.fst ⁻¹' W, W.isOpen.preimage continuous_fst⟩
    let i : P → W × unitInterval := fun z => (⟨z.1.1, z.2⟩, z.1.2)
    have io : IsOpenEmbedding i := by
      refine IsOpenEmbedding.of_comp i (vW.prodMap IsOpenEmbedding.id) ?_
      exact P.isOpen.isOpenEmbedding_subtypeVal
    refine ⟨P, i, io, fun _ h => h, fun z => z.2, fun _ => ⟨rfl, rfl⟩, fun θ Q hQ O e hO => ?_⟩
    have q : IsOpenEmbedding (i ∘ Opens.inclusion hQ) := io.comp (Opens.isOpenEmbedding_of_le hQ)
    rw [comap_comp, comap_eq_of_eq_restrict e q hO]
    have p : (θ.restrict W).prod interval
        = (θ.prod interval).comap (Prod.map Subtype.val id) (vW.prodMap IsOpenEmbedding.id) := by
      rw [comap_prod θ interval vW IsOpenEmbedding.id, DiffStructure.comap_id]
      rfl
    rw [p, comap_comp]
    rfl
  obtain ⟨P₁, i₁, io₁, m₁, w₁, v₁, part₁⟩ := piece W₁ Γ₁
  obtain ⟨P₂, i₂, io₂, m₂, w₂, v₂, part₂⟩ := piece W₂ Γ₂
  obtain ⟨O₁, hO₁, e₁⟩ := r₁
  obtain ⟨O₂, hO₂, e₂⟩ := r₂
  have both₁ : ∀ (Q : Opens (X × unitInterval)) (hQ : Q ≤ P₁), (∀ z ∈ Q, z.1 ∈ W₂) →
      (Γ₁.total.comap i₁ io₁).comap (Opens.inclusion hQ) (Opens.isOpenEmbedding_of_le hQ)
        = (σ.prod interval).restrict Q := by
    intro Q hQ h
    refine part₁ σ Q hQ O₁ e₁ fun z => hO₁ ⟨?_, mem_univ _⟩
    change ((i₁ (Opens.inclusion hQ z)).1 : X) ∈ W₂
    rw [(v₁ _).1]
    exact h z.1 z.2
  have both₂ : ∀ (Q : Opens (X × unitInterval)) (hQ : Q ≤ P₂), (∀ z ∈ Q, z.1 ∈ W₁) →
      (Γ₂.total.comap i₂ io₂).comap (Opens.inclusion hQ) (Opens.isOpenEmbedding_of_le hQ)
        = (σ.prod interval).restrict Q := by
    intro Q hQ h
    refine part₂ σ Q hQ O₂ e₂ fun z => hO₂ ⟨?_, mem_univ _⟩
    change ((i₂ (Opens.inclusion hQ z)).1 : X) ∈ W₁
    rw [(v₂ _).1]
    exact h z.1 z.2
  obtain ⟨G, G₁, G₂⟩ : ∃ G : DiffStructure (I.prod (𝓡∂ 1)) (X × unitInterval),
      G.restrict P₁ = Γ₁.total.comap i₁ io₁ ∧ G.restrict P₂ = Γ₂.total.comap i₂ io₂ := by
    let W : Fin 2 → Opens (X × unitInterval) := ![P₁, P₂]
    let ρ : ∀ i, DiffStructure (I.prod (𝓡∂ 1)) (W i) :=
      Fin.cons (Γ₁.total.comap i₁ io₁) (Fin.cons (Γ₂.total.comap i₂ io₂) finZeroElim)
    have c01 : (Γ₁.total.comap i₁ io₁).comap (Opens.inclusion (inf_le_left : P₁ ⊓ P₂ ≤ P₁))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (Γ₂.total.comap i₂ io₂).comap (Opens.inclusion (inf_le_right : P₁ ⊓ P₂ ≤ P₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      rw [both₁ (P₁ ⊓ P₂) inf_le_left fun z hz => w₂ ⟨z, hz.2⟩,
        both₂ (P₁ ⊓ P₂) inf_le_right fun z hz => w₁ ⟨z, hz.1⟩]
    have cmp : ∀ i j, i < j →
        (ρ i).comap (Opens.inclusion (inf_le_left : W i ⊓ W j ≤ W i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (ρ j).comap (Opens.inclusion (inf_le_right : W i ⊓ W j ≤ W j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | exact c01
    have cv : ∀ z : X × unitInterval, ∃ i, z ∈ W i := by
      intro z
      rcases cov z.1 with h | h
      · exact ⟨0, m₁ z h⟩
      · exact ⟨1, m₂ z h⟩
    obtain ⟨G, hG⟩ := exists_glue_of_lt W cv ρ cmp
    exact ⟨G, hG 0, hG 1⟩
  have from₁ : ∀ (θ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ P₁)
      (O : Opens (W₁ × unitInterval))
      (_ : Γ₁.total.restrict O = ((θ.restrict W₁).prod interval).restrict O)
      (_ : ∀ z : Q, i₁ (Opens.inclusion hQ z) ∈ O),
      G.restrict Q = (θ.prod interval).restrict Q := by
    intro θ Q hQ O e hO
    rw [← part₁ θ Q hQ O e hO, ← G₁]
    simp only [DiffStructure.restrict, comap_comp]
    rfl
  have from₂ : ∀ (θ : DiffStructure I X) (Q : Opens (X × unitInterval)) (hQ : Q ≤ P₂)
      (O : Opens (W₂ × unitInterval))
      (_ : Γ₂.total.restrict O = ((θ.restrict W₂).prod interval).restrict O)
      (_ : ∀ z : Q, i₂ (Opens.inclusion hQ z) ∈ O),
      G.restrict Q = (θ.prod interval).restrict Q := by
    intro θ Q hQ O e hO
    rw [← part₂ θ Q hQ O e hO, ← G₂]
    simp only [DiffStructure.restrict, comap_comp]
    rfl
  have ends : ∀ (θ : DiffStructure I X) (t : unitInterval),
      Γ₁.total.AgreeNear ((θ.restrict W₁).prod interval) (univ ×ˢ {t}) →
      Γ₂.total.AgreeNear ((θ.restrict W₂).prod interval) (univ ×ˢ {t}) →
      G.AgreeNear (θ.prod interval) (univ ×ˢ {t}) := by
    rintro θ t ⟨A, hA, a⟩ ⟨B, hB, b⟩
    let Q₁ : Opens (X × unitInterval) := ⟨Subtype.val '' (i₁ ⁻¹' A),
      P₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (A.isOpen.preimage io₁.continuous)⟩
    let Q₂ : Opens (X × unitInterval) := ⟨Subtype.val '' (i₂ ⁻¹' B),
      P₂.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (B.isOpen.preimage io₂.continuous)⟩
    have Q₁P : Q₁ ≤ P₁ := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have Q₂P : Q₂ ≤ P₂ := by
      rintro _ ⟨z, -, rfl⟩
      exact z.2
    have g₁ : G.restrict Q₁ = (θ.prod interval).restrict Q₁ := by
      refine from₁ θ Q₁ Q₁P A a fun z => ?_
      obtain ⟨y, hy, e⟩ := z.2
      have : Opens.inclusion Q₁P z = y := Subtype.ext e.symm
      rw [this]
      exact hy
    have g₂ : G.restrict Q₂ = (θ.prod interval).restrict Q₂ := by
      refine from₂ θ Q₂ Q₂P B b fun z => ?_
      obtain ⟨y, hy, e⟩ := z.2
      have : Opens.inclusion Q₂P z = y := Subtype.ext e.symm
      rw [this]
      exact hy
    refine ⟨Q₁ ⊔ Q₂, ?_, restrict_eq_of_forall fun z hz => ?_⟩
    · rintro z ⟨-, hz⟩
      rw [mem_singleton_iff] at hz
      rcases cov z.1 with h | h
      · refine Or.inl ⟨⟨z, m₁ z h⟩, hA ⟨mem_univ _, ?_⟩, rfl⟩
        rw [(v₁ _).2]
        exact hz
      · refine Or.inr ⟨⟨z, m₂ z h⟩, hB ⟨mem_univ _, ?_⟩, rfl⟩
        rw [(v₂ _).2]
        exact hz
    · rcases hz with h | h
      exacts [⟨Q₁, h, g₁⟩, ⟨Q₂, h, g₂⟩]
  have a0 := ends σ 0 (agreeNear_of_isConditioned c₁ (mem_insert _ _) Γ₁.slice_zero)
    (agreeNear_of_isConditioned c₂ (mem_insert _ _) Γ₂.slice_zero)
  have a1 := ends τ 1 (agreeNear_of_isConditioned c₁ (mem_insert_of_mem _ rfl) Γ₁.slice_one)
    (agreeNear_of_isConditioned c₂ (mem_insert_of_mem _ rfl) Γ₂.slice_one)
  have s0 : σ.IsSliceOf G 0 := by
    obtain ⟨Q, hQ, e⟩ := a0
    exact (isSliceOf_prod σ interval 0).of_restrict_eq e.symm fun x => hQ ⟨mem_univ _, rfl⟩
  have s1 : τ.IsSliceOf G 1 := by
    obtain ⟨Q, hQ, e⟩ := a1
    exact (isSliceOf_prod τ interval 1).of_restrict_eq e.symm fun x => hQ ⟨mem_univ _, rfl⟩
  have corners : G.HasProductCorners σ.boundary interval.boundary := by
    refine hasProductCorners_of_cornerChart hφ fun z => ?_
    have old : ∀ (W : Opens X) (Γ : (σ.restrict W).Concordance (τ.restrict W))
        (P : Opens (X × unitInterval)) (i : P → W × unitInterval) (io : IsOpenEmbedding i)
        (_ : G.restrict P = Γ.total.comap i io)
        (_ : ∀ y : P, ((i y).1 : X) = y.1.1 ∧ (i y).2 = y.1.2) (hz : z ∈ P),
        CornerChart G z (z.1 ∈ σ.boundary ∧ z.2 ∈ interval.boundary) := by
      intro W Γ P i io g v hz
      set w : P := ⟨z, hz⟩ with hw
      obtain ⟨c, hc, hx⟩ := Γ.total.cover (i w)
      have h : CornerChart Γ.total (i w) ((i w).1 ∈ (σ.restrict W).boundary
          ∧ (i w).2 ∈ interval.boundary) := ⟨c, hc, hx, Γ.corners c hc _ hx⟩
      have h' := h.comap io
      rw [← g] at h'
      have q := CornerChart.of_comap (z := w) P.isOpen.isOpenEmbedding_subtypeVal h'
      have b : ((i w).1 ∈ (σ.restrict W).boundary ∧ (i w).2 ∈ interval.boundary)
          = (z.1 ∈ σ.boundary ∧ z.2 ∈ interval.boundary) := by
        rw [DiffStructure.restrict, boundary_comap, mem_preimage, (v w).1, (v w).2]
      rw [b] at q
      exact q
    rcases cov z.1 with h | h
    · exact old W₁ Γ₁ P₁ i₁ io₁ G₁ v₁ (m₁ z h)
    · exact old W₂ Γ₂ P₂ i₂ io₂ G₂ v₂ (m₂ z h)
  exact ⟨⟨G, corners, s0, s1⟩, isConditioned_of_agreeNear a0 a1⟩

end Glue

theorem comap_of_restrict_eq {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {θ : DiffStructure I X} {A : Opens X}
    {θ' : DiffStructure I Z} {κ : A → Z} {κo : IsOpenEmbedding κ}
    (h : θ.restrict A = θ'.comap κ κo) {i : Y → X} (io : IsOpenEmbedding i) {j : Y → Z}
    (jo : IsOpenEmbedding j) (m : ∀ y, i y ∈ A) (ij : ∀ y, κ ⟨i y, m y⟩ = j y) :
    θ.comap i io = θ'.comap j jo := by
  let l : Y → A := fun y => ⟨i y, m y⟩
  have lo : IsOpenEmbedding l := IsOpenEmbedding.of_comp l A.isOpen.isOpenEmbedding_subtypeVal io
  have a : θ.comap i io = (θ.restrict A).comap l lo := by
    rw [DiffStructure.restrict, comap_comp]
    rfl
  rw [a, h, comap_comp]
  have q : κ ∘ l = j := funext ij
  simp only [q]

section Zorn

variable {n : ℕ} {M : Type*} [TopologicalSpace M] (Φ : DiffStructure (lineModel (n + 1)) (M × ℝ))
  (U : Opens M)

theorem cylinder_le {U V : Opens M} (h : U ≤ V) : cylinder U ≤ cylinder V :=
  fun _ hz => ⟨h hz.1, hz.2⟩

def lowSet (V : Opens M) : Opens (cylinder V) :=
  ⟨{w | w.1.1 ∈ U ∨ w.1.2 < 0},
    (U.isOpen.preimage (continuous_fst.comp continuous_subtype_val)).union
      (isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val))⟩

def highSet (V : Opens M) : Opens (cylinder V) :=
  ⟨{w | 1 < w.1.2}, isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)⟩

def tailMap (V : Opens M) (p : V × ℝ) : cylinder V :=
  (cylinderHomeomorph V).symm (p.1, shiftUp p.2)

theorem isOpenEmbedding_tailMap (V : Opens M) : IsOpenEmbedding (tailMap V) :=
  (cylinderHomeomorph V).symm.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpenEmbedding_shiftUp)

theorem tailMap_high (V : Opens M) (p : V × ℝ) : tailMap V p ∈ highSet V := by
  change 1 < 1 + Real.exp p.2
  linarith [Real.exp_pos p.2]

theorem cylinderStructure_tail {V : Opens M} (τ : DiffStructure (manifoldModel (n + 1)) V) :
    (cylinderStructure V τ).comap (tailMap V) (isOpenEmbedding_tailMap V)
      = τ.prod lineStructure := by
  have so : IsOpenEmbedding (Prod.map (id : V → V) shiftUp) :=
    IsOpenEmbedding.id.prodMap isOpenEmbedding_shiftUp
  have a : (cylinderStructure V τ).comap (tailMap V) (isOpenEmbedding_tailMap V)
      = (τ.prod lineStructure).comap (Prod.map id shiftUp) so := by
    rw [cylinderStructure, comap_comp]
    rfl
  rw [a, comap_prod τ lineStructure IsOpenEmbedding.id isOpenEmbedding_shiftUp,
    DiffStructure.comap_id, lineStructure_comap_shiftUp]

theorem tail_of_high {V : Opens M} {S : DiffStructure (lineModel (n + 1)) (cylinder V)}
    {τ : DiffStructure (manifoldModel (n + 1)) V}
    (h : S.restrict (highSet V) = (cylinderStructure V τ).restrict (highSet V)) :
    S.comap (tailMap V) (isOpenEmbedding_tailMap V) = τ.prod lineStructure := by
  rw [comap_eq_of_eq_restrict h (isOpenEmbedding_tailMap V) (tailMap_high V),
    cylinderStructure_tail]

structure Stage where
  set : Opens M
  str : DiffStructure (lineModel (n + 1)) (cylinder set)
  le : U ≤ set
  low : str.restrict (lowSet U set) = (Φ.restrict (cylinder set)).restrict (lowSet U set)
  high : ∃ τ : DiffStructure (manifoldModel (n + 1)) set,
    str.restrict (highSet set) = (cylinderStructure set τ).restrict (highSet set)

variable {Φ U}

def Stage.Extends (P Q : Stage Φ U) : Prop :=
  ∃ h : P.set ≤ Q.set,
    Q.str.comap (Opens.inclusion (cylinder_le h)) (Opens.isOpenEmbedding_of_le (cylinder_le h))
      = P.str

theorem Stage.Extends.trans {P Q R : Stage Φ U} (a : P.Extends Q) (b : Q.Extends R) :
    P.Extends R := by
  obtain ⟨h, e⟩ := a
  obtain ⟨k, f⟩ := b
  refine ⟨h.trans k, ?_⟩
  rw [← e, ← f, comap_comp]
  rfl

theorem Stage.low_eq (P : Stage Φ U) {Y : Type*} [TopologicalSpace Y] {i : Y → cylinder P.set}
    (hi : IsOpenEmbedding i) (h : ∀ y, i y ∈ lowSet U P.set) :
    P.str.comap i hi = Φ.comap (Subtype.val ∘ i)
      ((cylinder P.set).isOpen.isOpenEmbedding_subtypeVal.comp hi) := by
  rw [comap_eq_of_eq_restrict P.low hi h, DiffStructure.restrict, comap_comp]

theorem exists_stage_bound (ρ : DiffStructure (manifoldModel (n + 1)) U)
    (hρ : Φ.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod lineStructure)
    (c : Set (Stage Φ U)) (hc : IsChain Stage.Extends c) : ∃ ub, ∀ a ∈ c, a.Extends ub := by
  rcases c.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · refine ⟨⟨U, Φ.restrict (cylinder U), le_rfl, rfl, ρ, ?_⟩, fun a ha => ha.elim⟩
    have e : Φ.restrict (cylinder U) = cylinderStructure U ρ := by
      rw [cylinderStructure, ← hρ, comap_comp]
      rfl
    rw [e]
  set V : Opens M := ⨆ P : c, P.1.set with hV
  have mem : ∀ x ∈ V, ∃ P : c, x ∈ P.1.set := fun x hx => Opens.mem_iSup.1 hx
  have PV : ∀ P : c, P.1.set ≤ V := fun P => le_iSup (fun P : c => P.1.set) P
  let W : c → Opens (cylinder V) := fun P =>
    ⟨{w | w.1.1 ∈ P.1.set}, P.1.set.isOpen.preimage (continuous_fst.comp continuous_subtype_val)⟩
  let κ : ∀ P : c, W P → cylinder P.1.set := fun P w => ⟨w.1.1, w.2, mem_univ _⟩
  have κo : ∀ P, IsOpenEmbedding (κ P) := fun P => by
    refine IsOpenEmbedding.of_comp (κ P) (cylinder P.1.set).isOpen.isOpenEmbedding_subtypeVal ?_
    exact (cylinder V).isOpen.isOpenEmbedding_subtypeVal.comp
      (W P).isOpen.isOpenEmbedding_subtypeVal
  have total : ∀ P Q : c, P.1.Extends Q.1 ∨ Q.1.Extends P.1 := by
    intro P Q
    by_cases h : P = Q
    · subst h
      exact Or.inl ⟨le_rfl, DiffStructure.comap_id _⟩
    exact hc P.2 Q.2 fun e => h (Subtype.ext e)
  have glue : ∀ P Q : c, P.1.Extends Q.1 → ∀ {Y : Type _} [TopologicalSpace Y]
      (i : Y → W P) (j : Y → W Q) (io : IsOpenEmbedding i) (jo : IsOpenEmbedding j),
      (∀ y, (i y).1 = (j y).1) →
      P.1.str.comap (κ P ∘ i) ((κo P).comp io) = Q.1.str.comap (κ Q ∘ j) ((κo Q).comp jo) := by
    rintro P Q ⟨h, e⟩ Y _ i j io jo ij
    rw [← e, comap_comp]
    have q : Opens.inclusion (cylinder_le h) ∘ κ P ∘ i = κ Q ∘ j := by
      funext y
      refine Subtype.ext ?_
      change ((i y).1.1 : M × ℝ) = (j y).1.1
      rw [ij y]
    simp only [q]
  obtain ⟨S, hS⟩ : ∃ S : DiffStructure (lineModel (n + 1)) (cylinder V),
      ∀ P, S.restrict (W P) = P.1.str.comap (κ P) (κo P) := by
    refine exists_glue W (fun w => ?_) (fun P => P.1.str.comap (κ P) (κo P)) fun P Q => ?_
    · obtain ⟨P, hP⟩ := mem w.1.1 w.2.1
      exact ⟨P, hP⟩
    have i1 : IsOpenEmbedding (Opens.inclusion (inf_le_left : W P ⊓ W Q ≤ W P)) :=
      Opens.isOpenEmbedding_of_le inf_le_left
    have i2 : IsOpenEmbedding (Opens.inclusion (inf_le_right : W P ⊓ W Q ≤ W Q)) :=
      Opens.isOpenEmbedding_of_le inf_le_right
    rw [comap_comp, comap_comp]
    rcases total P Q with h | h
    · exact glue P Q h _ _ i1 i2 fun _ => rfl
    · exact (glue Q P h _ _ i2 i1 fun _ => rfl).symm
  have piece : ∀ (P : c) {Y : Type _} [TopologicalSpace Y] (i : Y → cylinder V)
      (io : IsOpenEmbedding i) (j : Y → cylinder P.1.set) (jo : IsOpenEmbedding j),
      (∀ y, (i y : M × ℝ) = j y) → S.comap i io = P.1.str.comap j jo := by
    intro P Y _ i io j jo ij
    have m : ∀ y, i y ∈ W P := fun y => by
      change (i y : M × ℝ).1 ∈ P.1.set
      rw [ij y]
      exact (j y).2.1
    let l : Y → W P := fun y => ⟨i y, m y⟩
    have lo : IsOpenEmbedding l :=
      IsOpenEmbedding.of_comp l (W P).isOpen.isOpenEmbedding_subtypeVal io
    have a : S.comap i io = (S.restrict (W P)).comap l lo := by
      rw [DiffStructure.restrict, comap_comp]
      rfl
    rw [a, hS, comap_comp]
    have q : κ P ∘ l = j := funext fun y => Subtype.ext (ij y)
    simp only [q]
  choose τ hτ using fun P : c => P.1.high
  let A : c → Opens V := fun P =>
    ⟨Subtype.val ⁻¹' (P.1.set : Set M), P.1.set.isOpen.preimage continuous_subtype_val⟩
  let α : ∀ P : c, A P → P.1.set := fun P x => ⟨x.1.1, x.2⟩
  have αo : ∀ P, IsOpenEmbedding (α P) := fun P => by
    refine IsOpenEmbedding.of_comp (α P) P.1.set.isOpen.isOpenEmbedding_subtypeVal ?_
    exact V.isOpen.isOpenEmbedding_subtypeVal.comp (A P).isOpen.isOpenEmbedding_subtypeVal
  have τc : ∀ P Q : c, P.1.Extends Q.1 → ∀ {Y : Type _} [TopologicalSpace Y]
      (i : Y → P.1.set) (j : Y → Q.1.set) (io : IsOpenEmbedding i) (jo : IsOpenEmbedding j),
      (∀ y, (i y : M) = j y) → (τ P).comap i io = (τ Q).comap j jo := by
    rintro P Q ⟨h, e⟩ Y _ i j io jo ij
    have iv : IsOpenEmbedding (Opens.inclusion h) := Opens.isOpenEmbedding_of_le h
    have key : τ P = (τ Q).comap (Opens.inclusion h) iv := by
      have a := tail_of_high (hτ P)
      have b := tail_of_high (hτ Q)
      have im : IsOpenEmbedding (Prod.map (Opens.inclusion h) (id : ℝ → ℝ)) :=
        iv.prodMap IsOpenEmbedding.id
      have d : P.1.str.comap (tailMap P.1.set) (isOpenEmbedding_tailMap _)
          = (Q.1.str.comap (tailMap Q.1.set) (isOpenEmbedding_tailMap _)).comap _ im := by
        rw [← e, comap_comp, comap_comp]
        rfl
      rw [a, b, comap_prod (τ Q) lineStructure iv IsOpenEmbedding.id, DiffStructure.comap_id] at d
      exact prod_right_cancel d
    rw [key, comap_comp]
    have q : Opens.inclusion h ∘ i = j := funext fun y => Subtype.ext (ij y)
    simp only [q]
  obtain ⟨T, hT⟩ : ∃ T : DiffStructure (manifoldModel (n + 1)) V,
      ∀ P, T.restrict (A P) = (τ P).comap (α P) (αo P) := by
    refine exists_glue A (fun x => ?_) (fun P => (τ P).comap (α P) (αo P)) fun P Q => ?_
    · obtain ⟨P, hP⟩ := mem x.1 x.2
      exact ⟨P, hP⟩
    have i1 : IsOpenEmbedding (Opens.inclusion (inf_le_left : A P ⊓ A Q ≤ A P)) :=
      Opens.isOpenEmbedding_of_le inf_le_left
    have i2 : IsOpenEmbedding (Opens.inclusion (inf_le_right : A P ⊓ A Q ≤ A Q)) :=
      Opens.isOpenEmbedding_of_le inf_le_right
    rw [comap_comp, comap_comp]
    rcases total P Q with h | h
    · exact τc P Q h _ _ ((αo P).comp i1) ((αo Q).comp i2) fun _ => rfl
    · exact (τc Q P h _ _ ((αo Q).comp i2) ((αo P).comp i1) fun _ => rfl).symm
  have ext : ∀ P : c, ∃ h : P.1.set ≤ V, S.comap (Opens.inclusion (cylinder_le h))
      (Opens.isOpenEmbedding_of_le (cylinder_le h)) = P.1.str := by
    intro P
    refine ⟨PV P, ?_⟩
    rw [piece P _ _ id IsOpenEmbedding.id fun _ => rfl, DiffStructure.comap_id]
  have low : S.restrict (lowSet U V) = (Φ.restrict (cylinder V)).restrict (lowSet U V) := by
    refine restrict_eq_of_forall fun z hz => ?_
    obtain ⟨P, hP⟩ := mem z.1.1 z.2.1
    set O : Opens (cylinder V) := lowSet U V ⊓ W P with hO
    refine ⟨O, ⟨hz, hP⟩, ?_⟩
    have vO : IsOpenEmbedding (Subtype.val : O → cylinder V) := O.isOpen.isOpenEmbedding_subtypeVal
    let j : O → cylinder P.1.set := fun w => ⟨w.1.1, w.2.2, mem_univ _⟩
    have jo : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_comp j (cylinder P.1.set).isOpen.isOpenEmbedding_subtypeVal ?_
      exact (cylinder V).isOpen.isOpenEmbedding_subtypeVal.comp vO
    change S.comap _ vO = (Φ.restrict (cylinder V)).comap _ vO
    rw [piece P _ vO j jo fun _ => rfl, P.1.low_eq jo fun w => w.2.1, DiffStructure.restrict,
      comap_comp]
    rfl
  have high : S.restrict (highSet V) = (cylinderStructure V T).restrict (highSet V) := by
    refine restrict_eq_of_forall fun z hz => ?_
    obtain ⟨P, hP⟩ := mem z.1.1 z.2.1
    set O : Opens (cylinder V) := highSet V ⊓ W P with hO
    refine ⟨O, ⟨hz, hP⟩, ?_⟩
    have vO : IsOpenEmbedding (Subtype.val : O → cylinder V) := O.isOpen.isOpenEmbedding_subtypeVal
    let j : O → cylinder P.1.set := fun w => ⟨w.1.1, w.2.2, mem_univ _⟩
    have jo : IsOpenEmbedding j := by
      refine IsOpenEmbedding.of_comp j (cylinder P.1.set).isOpen.isOpenEmbedding_subtypeVal ?_
      exact (cylinder V).isOpen.isOpenEmbedding_subtypeVal.comp vO
    change S.comap _ vO = (cylinderStructure V T).comap _ vO
    rw [piece P _ vO j jo fun _ => rfl,
      comap_eq_of_eq_restrict (hτ P) jo fun w => w.2.1]
    let l : O → A P × ℝ := fun w => (⟨⟨w.1.1.1, PV P w.2.2⟩, w.2.2⟩, w.1.1.2)
    have av : IsOpenEmbedding (Subtype.val : A P → V) := (A P).isOpen.isOpenEmbedding_subtypeVal
    have lo : IsOpenEmbedding l := by
      refine IsOpenEmbedding.of_comp l (g := Prod.map (Subtype.val ∘ Subtype.val) id)
        (((V.isOpen.isOpenEmbedding_subtypeVal.comp av)).prodMap IsOpenEmbedding.id) ?_
      exact (cylinder V).isOpen.isOpenEmbedding_subtypeVal.comp vO
    have am : IsOpenEmbedding (Prod.map (α P) (id : ℝ → ℝ)) := (αo P).prodMap IsOpenEmbedding.id
    have bm : IsOpenEmbedding (Prod.map (Subtype.val : A P → V) (id : ℝ → ℝ)) :=
      av.prodMap IsOpenEmbedding.id
    have e1 : (cylinderStructure P.1.set (τ P)).comap j jo
        = ((τ P).prod lineStructure).comap (Prod.map (α P) id ∘ l) (am.comp lo) := by
      rw [cylinderStructure, comap_comp]
      rfl
    have e2 : (cylinderStructure V T).comap Subtype.val vO
        = (T.prod lineStructure).comap (Prod.map Subtype.val id ∘ l) (bm.comp lo) := by
      rw [cylinderStructure, comap_comp]
      rfl
    have q : (T.prod lineStructure).comap (Prod.map Subtype.val id) bm
        = ((τ P).prod lineStructure).comap (Prod.map (α P) id) am := by
      rw [comap_prod T lineStructure av IsOpenEmbedding.id,
        comap_prod (τ P) lineStructure (αo P) IsOpenEmbedding.id]
      exact congrArg (fun θ : DiffStructure _ (A P) =>
        θ.prod (lineStructure.comap id IsOpenEmbedding.id)) (hT P)
    rw [e1, e2, ← comap_comp _ lo am, ← comap_comp _ lo bm, q]
  exact ⟨⟨V, S, le_trans P₀.le (PV ⟨P₀, hP₀⟩), low, T, high⟩, fun a ha => ext ⟨a, ha⟩⟩

theorem exists_stage_step [MetrizableSpace M] (hn : 4 ≤ n) (P : Stage Φ U) {K : Type*}
    [TopologicalSpace K] (solv : ChartSolvable n K) {v : K → M} (hv : IsOpenEmbedding v) :
    ∃ Q : Stage Φ U, P.Extends Q ∧ range v ⊆ Q.set := by
  obtain ⟨τ, hτ⟩ := P.high
  set Vr : Opens M := ⟨range v, hv.isOpen_range⟩ with hVr
  set M₁ : Opens M := P.set ⊔ Vr with hM₁
  have PM : P.set ≤ M₁ := le_sup_left
  have VM : Vr ≤ M₁ := le_sup_right
  have mc : Continuous fun w : cylinder M₁ => w.1.1 := continuous_fst.comp continuous_subtype_val
  have rc : Continuous fun w : cylinder M₁ => w.1.2 := continuous_snd.comp continuous_subtype_val
  have vc : IsOpenEmbedding (Subtype.val : cylinder M₁ → M × ℝ) :=
    (cylinder M₁).isOpen.isOpenEmbedding_subtypeVal
  set W : Opens (cylinder M₁) := ⟨{w | w.1.1 ∈ P.set ∨ w.1.2 < 0},
    (P.set.isOpen.preimage mc).union (isOpen_Iio.preimage rc)⟩ with hW
  have vW : IsOpenEmbedding (Subtype.val : W → cylinder M₁) := W.isOpen.isOpenEmbedding_subtypeVal
  have vWM : IsOpenEmbedding fun w : W => (w.1.1 : M × ℝ) := vc.comp vW
  let W₁ : Opens W := ⟨{w | w.1.1.1 ∈ P.set}, P.set.isOpen.preimage (mc.comp continuous_subtype_val)⟩
  let W₂ : Opens W := ⟨{w | w.1.1.2 < 0}, isOpen_Iio.preimage (rc.comp continuous_subtype_val)⟩
  have v1 : IsOpenEmbedding (Subtype.val : W₁ → W) := W₁.isOpen.isOpenEmbedding_subtypeVal
  have v2 : IsOpenEmbedding (Subtype.val : W₂ → W) := W₂.isOpen.isOpenEmbedding_subtypeVal
  let κ : W₁ → cylinder P.set := fun w => ⟨w.1.1.1, w.2, mem_univ _⟩
  have κo : IsOpenEmbedding κ := by
    refine IsOpenEmbedding.of_comp κ (cylinder P.set).isOpen.isOpenEmbedding_subtypeVal ?_
    exact vWM.comp v1
  obtain ⟨SW, S1, S2⟩ : ∃ SW : DiffStructure (lineModel (n + 1)) W,
      SW.restrict W₁ = P.str.comap κ κo ∧
      SW.restrict W₂ = Φ.comap (fun w : W₂ => (w.1.1.1 : M × ℝ)) (vWM.comp v2) := by
    let A : Fin 2 → Opens W := ![W₁, W₂]
    let θ : ∀ i, DiffStructure (lineModel (n + 1)) (A i) :=
      Fin.cons (P.str.comap κ κo)
        (Fin.cons (Φ.comap (fun w : W₂ => (w.1.1.1 : M × ℝ)) (vWM.comp v2)) finZeroElim)
    have c01 : (P.str.comap κ κo).comap (Opens.inclusion (inf_le_left : W₁ ⊓ W₂ ≤ W₁))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (Φ.comap (fun w : W₂ => (w.1.1.1 : M × ℝ)) (vWM.comp v2)).comap
          (Opens.inclusion (inf_le_right : W₁ ⊓ W₂ ≤ W₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      have i1 : IsOpenEmbedding (Opens.inclusion (inf_le_left : W₁ ⊓ W₂ ≤ W₁)) :=
        Opens.isOpenEmbedding_of_le inf_le_left
      rw [comap_comp, comap_comp, P.low_eq (κo.comp i1) fun w => Or.inr w.2.2]
      rfl
    have cmp : ∀ i j, i < j →
        (θ i).comap (Opens.inclusion (inf_le_left : A i ⊓ A j ≤ A i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (θ j).comap (Opens.inclusion (inf_le_right : A i ⊓ A j ≤ A j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | exact c01
    have cv : ∀ w : W, ∃ i, w ∈ A i := by
      intro w
      rcases w.2 with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨SW, h⟩ := exists_glue_of_lt A cv θ cmp
    exact ⟨SW, h 0, h 1⟩
  have sqm : StrictMono (Windowblind.squeeze (-1) 0) := by
    refine strictMono_of_deriv_pos fun r => ?_
    obtain ⟨d, p, h⟩ := Windowblind.deriv_squeeze_pos (show (-1 : ℝ) < 0 by norm_num) r
    rw [h.deriv]
    exact p
  have sqc : Continuous (Windowblind.squeeze (-1) 0) := (Windowblind.contDiff_squeeze (-1) 0).continuous
  have sqn : ∀ r, Windowblind.squeeze (-1) 0 r < 0 := fun r => (Windowblind.squeeze_mem (by norm_num : (-1 : ℝ) < 0) r).2
  set F : ℝ → unitInterval → ℝ := fun r t =>
    (thirds t : ℝ) * r + (1 - (thirds t : ℝ)) * Windowblind.squeeze (-1) 0 r with hF
  have Fc : Continuous fun z : ℝ × unitInterval => F z.1 z.2 := by
    have c : Continuous fun z : ℝ × unitInterval => (thirds z.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_thirds.comp continuous_snd)
    exact (c.mul continuous_fst).add ((continuous_const.sub c).mul (sqc.comp continuous_fst))
  have Fm : ∀ t, StrictMono fun r => F r t := by
    intro t a b hab
    have h0 := (thirds t).2.1
    have h1 := (thirds t).2.2
    have s := sqm hab
    change (thirds t : ℝ) * a + (1 - (thirds t : ℝ)) * Windowblind.squeeze (-1) 0 a
      < (thirds t : ℝ) * b + (1 - (thirds t : ℝ)) * Windowblind.squeeze (-1) 0 b
    rcases h0.lt_or_eq with h | h
    · have p := mul_lt_mul_of_pos_left hab h
      have q := mul_le_mul_of_nonneg_left s.le (sub_nonneg.2 h1)
      linarith
    · rw [← h]
      linarith
  have Fn : ∀ r t, r < 0 → F r t < 0 := by
    intro r t hr
    have h0 := (thirds t).2.1
    have h1 := (thirds t).2.2
    have s := sqn r
    change (thirds t : ℝ) * r + (1 - (thirds t : ℝ)) * Windowblind.squeeze (-1) 0 r < 0
    rcases h0.lt_or_eq with h | h
    · have p := mul_neg_of_pos_of_neg h hr
      have q := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) s.le
      linarith
    · rw [← h]
      linarith
  have Gm : ∀ (w : W) (t : unitInterval), (w.1.1.1, F w.1.1.2 t) ∈ cylinder M₁ := fun w _ =>
    ⟨w.1.2.1, mem_univ _⟩
  have Gw : ∀ (w : W) (t : unitInterval), (⟨_, Gm w t⟩ : cylinder M₁) ∈ W := by
    intro w t
    rcases w.2 with h | h
    · exact Or.inl h
    · exact Or.inr (Fn _ t h)
  let G : W × unitInterval → W × unitInterval := fun z => (⟨⟨_, Gm z.1 z.2⟩, Gw z.1 z.2⟩, z.2)
  have Go : IsOpenEmbedding G := by
    refine IsOpenEmbedding.of_comp G (vWM.prodMap IsOpenEmbedding.id) ?_
    have a := (Homeomorph.prodAssoc M ℝ unitInterval).symm.isOpenEmbedding.comp
      ((IsOpenEmbedding.id.prodMap (isOpenEmbedding_of_strictMono_fibres Fc Fm)).comp
        ((Homeomorph.prodAssoc M ℝ unitInterval).isOpenEmbedding.comp
          (vWM.prodMap IsOpenEmbedding.id)))
    exact a
  have em : ∀ w : W, (w.1.1.1, Windowblind.squeeze (-1) 0 w.1.1.2) ∈ cylinder M₁ := fun w =>
    ⟨w.1.2.1, mem_univ _⟩
  let e₁ : W → W := fun w => ⟨⟨_, em w⟩, by
    rcases w.2 with h | h
    · exact Or.inl h
    · exact Or.inr (sqn _)⟩
  have G0 : ∀ (w : W) (t : unitInterval), (t : ℝ) < 1 / 4 → G (w, t) = (e₁ w, t) := by
    intro w t ht
    have c : (thirds t : ℝ) = 0 := by
      rw [thirds_of_le (by linarith)]
      exact Set.Icc.coe_zero
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_))) rfl
    change (thirds t : ℝ) * w.1.1.2 + (1 - (thirds t : ℝ)) * Windowblind.squeeze (-1) 0 w.1.1.2 = _
    rw [c, zero_mul, zero_add, sub_zero, one_mul]
  have G1 : ∀ (w : W) (t : unitInterval), 3 / 4 < (t : ℝ) → G (w, t) = (w, t) := by
    intro w t ht
    have c : (thirds t : ℝ) = 1 := by
      rw [thirds_of_ge (by linarith)]
      exact Set.Icc.coe_one
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext rfl ?_))) rfl
    change (thirds t : ℝ) * w.1.1.2 + (1 - (thirds t : ℝ)) * Windowblind.squeeze (-1) 0 w.1.1.2 = w.1.1.2
    rw [c, one_mul, sub_self, zero_mul, add_zero]
  have e₁o : IsOpenEmbedding e₁ :=
    isOpenEmbedding_of_prod Go (t := 0) (fun w => G0 w 0 (by norm_num)) fun _ => rfl
  obtain ⟨Γ, cΓ, -⟩ := exists_concordance_of_embedding (snoc_model n) SW G Go (f₀ := e₁)
    (f₁ := id) e₁o IsOpenEmbedding.id G0 G1 fun _ => rfl
  have am : ∀ w : cylinder M₁, (w.1.1, Windowblind.squeeze (-1) 0 w.1.2) ∈ cylinder M₁ := fun w =>
    ⟨w.2.1, mem_univ _⟩
  let eall : cylinder M₁ → W := fun w => ⟨⟨_, am w⟩, Or.inr (sqn _)⟩
  have eallo : IsOpenEmbedding eall := by
    refine IsOpenEmbedding.of_comp eall vWM ?_
    have s : IsOpenEmbedding (Windowblind.squeeze (-1) 0) :=
      IsOpenEmbedding.of_continuous_injective_isOpenMap sqc sqm.injective fun O hO => by
        have o := isOpenEmbedding_of_strictMono_fibres (F := fun r (_ : unitInterval) =>
          Windowblind.squeeze (-1) 0 r) (sqc.comp continuous_fst) fun _ => sqm
        have q : IsOpen ((fun y : ℝ => (y, (0 : unitInterval))) ⁻¹'
            ((fun z : ℝ × unitInterval => (Windowblind.squeeze (-1) 0 z.1, z.2)) '' (O ×ˢ univ))) :=
          (o.isOpenMap _ (hO.prod isOpen_univ)).preimage (continuous_id.prodMk continuous_const)
        have e : Windowblind.squeeze (-1) 0 '' O = (fun y : ℝ => (y, (0 : unitInterval))) ⁻¹'
            ((fun z : ℝ × unitInterval => (Windowblind.squeeze (-1) 0 z.1, z.2)) '' (O ×ˢ univ)) := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨x, hx, rfl⟩
            exact ⟨(x, 0), ⟨hx, mem_univ _⟩, rfl⟩
          · rintro y ⟨⟨x, t⟩, ⟨hx, -⟩, h⟩
            exact ⟨x, hx, congrArg Prod.fst h⟩
        rw [e]
        exact q
    have a := (IsOpenEmbedding.id.prodMap s).comp vc
    exact a
  set σh := SW.comap eall eallo with hσh
  have σW : σh.restrict W = SW.comap e₁ e₁o := by
    rw [DiffStructure.restrict, hσh, comap_comp]
    rfl
  have cast : ∀ (X : Type _) [TopologicalSpace X] (a a' b b' : DiffStructure (lineModel (n + 1)) X),
      a = a' → b = b' → (∃ Γ : a.Concordance b, Γ.IsConditioned) →
      ∃ Γ : a'.Concordance b', Γ.IsConditioned := by
    rintro X _ a _ b _ rfl rfl h
    exact h
  obtain ⟨Γ', -⟩ := cast W _ _ _ _ σW.symm (DiffStructure.comap_id SW) ⟨Γ, cΓ⟩
  have : MetrizableSpace (cylinder M₁) := Topology.IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨S₁', hS₁'⟩ := exists_extension_of_concordance hn σh W SW Γ'
  have jm : ∀ p : K × ℝ, (v p.1, shiftUp p.2) ∈ cylinder M₁ := fun p =>
    ⟨VM (mem_range_self _), mem_univ _⟩
  let j : K × ℝ → cylinder M₁ := fun p => ⟨_, jm p⟩
  have jo : IsOpenEmbedding j := by
    refine IsOpenEmbedding.of_comp j vc ?_
    exact hv.prodMap isOpenEmbedding_shiftUp
  set ΦV := S₁'.comap j jo with hΦV
  set UV : Opens K := ⟨v ⁻¹' P.set, P.set.isOpen.preimage hv.continuous⟩ with hUV
  have vU : IsOpenEmbedding (Subtype.val : UV → K) := UV.isOpen.isOpenEmbedding_subtypeVal
  let a : UV → P.set := fun u => ⟨v u.1, u.2⟩
  have ao : IsOpenEmbedding a := by
    refine IsOpenEmbedding.of_comp a P.set.isOpen.isOpenEmbedding_subtypeVal ?_
    exact hv.comp vU
  set ρV := τ.comap a ao with hρV
  have jU : IsOpenEmbedding (j ∘ Prod.map (Subtype.val : UV → K) id) :=
    jo.comp (vU.prodMap IsOpenEmbedding.id)
  have fact : S₁'.comap (j ∘ Prod.map Subtype.val id) jU = ρV.prod lineStructure := by
    have m : ∀ y : UV × ℝ, j (Prod.map Subtype.val id y) ∈ W := fun y => Or.inl y.1.2
    let l : UV × ℝ → W := fun y => ⟨_, m y⟩
    have lo : IsOpenEmbedding l := IsOpenEmbedding.of_comp l vW jU
    have b : S₁'.comap (j ∘ Prod.map Subtype.val id) jU = SW.comap l lo := by
      rw [← hS₁', DiffStructure.restrict, comap_comp]
      rfl
    have am : IsOpenEmbedding (Prod.map a (id : ℝ → ℝ)) := ao.prodMap IsOpenEmbedding.id
    have c : SW.comap l lo = P.str.comap (tailMap P.set ∘ Prod.map a id)
        ((isOpenEmbedding_tailMap _).comp am) :=
      comap_of_restrict_eq S1 lo _ (fun y => y.1.2) fun _ => rfl
    rw [b, c, ← comap_comp _ am (isOpenEmbedding_tailMap _), tail_of_high hτ,
      comap_prod τ lineStructure ao IsOpenEmbedding.id, DiffStructure.comap_id]
  have hρ' : ΦV.comap (Prod.map Subtype.val id) (vU.prodMap IsOpenEmbedding.id)
      = ρV.prod lineStructure := by
    rw [hΦV, comap_comp]
    exact fact
  obtain ⟨σV, hσV, ΓV, cV, rV⟩ := solv ΦV UV ρV hρ'
  set V' : Opens (cylinder M₁) := ⟨{w | w.1.1 ∈ Vr ∧ 1 < w.1.2},
    (Vr.isOpen.preimage mc).inter (isOpen_Ioi.preimage rc)⟩ with hV'
  have rj : range j = V' := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨mem_range_self _, ?_⟩
      change 1 < 1 + Real.exp p.2
      linarith [Real.exp_pos p.2]
    · obtain ⟨k, hk⟩ := hw.1
      refine ⟨(k, Real.log (w.1.2 - 1)), Subtype.ext (Prod.ext hk ?_)⟩
      change 1 + Real.exp (Real.log (w.1.2 - 1)) = w.1.2
      rw [Real.exp_log (sub_pos.2 hw.2)]
      ring
  let h : K × ℝ ≃ₜ V' := jo.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr rj)
  have hj : ∀ y : V', j (h.symm y) = y.1 := fun y =>
    congrArg Subtype.val (h.apply_symm_apply y)
  set W' : Opens (cylinder M₁) := W ⊔ V' with hW'
  have vW' : IsOpenEmbedding (Subtype.val : W' → cylinder M₁) :=
    W'.isOpen.isOpenEmbedding_subtypeVal
  let A₁ : Opens W' := ⟨Subtype.val ⁻¹' (W : Set (cylinder M₁)),
    W.isOpen.preimage continuous_subtype_val⟩
  let A₂ : Opens W' := ⟨Subtype.val ⁻¹' (V' : Set (cylinder M₁)),
    V'.isOpen.preimage continuous_subtype_val⟩
  have a1 : IsOpenEmbedding (Subtype.val : A₁ → W') := A₁.isOpen.isOpenEmbedding_subtypeVal
  have a2 : IsOpenEmbedding (Subtype.val : A₂ → W') := A₂.isOpen.isOpenEmbedding_subtypeVal
  let β : A₁ → W := fun y => ⟨y.1.1, y.2⟩
  have βo : IsOpenEmbedding β := IsOpenEmbedding.of_comp β vW (vW'.comp a1)
  let γ : A₂ → V' := fun y => ⟨y.1.1, y.2⟩
  have γo : IsOpenEmbedding γ :=
    IsOpenEmbedding.of_comp γ V'.isOpen.isOpenEmbedding_subtypeVal (vW'.comp a2)
  have hγ : IsOpenEmbedding (h.symm ∘ γ) := h.symm.isOpenEmbedding.comp γo
  have overlap : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → W) (io : IsOpenEmbedding i)
      (q : Y → V') (qo : IsOpenEmbedding q), (∀ y, (i y).1 = (q y).1) →
      SW.comap i io = (σV.prod lineStructure).comap (h.symm ∘ q)
        (h.symm.isOpenEmbedding.comp qo) := by
    intro Y _ i io q qo iq
    have m : ∀ y, v (h.symm (q y)).1 ∈ P.set := by
      intro y
      have e : (j (h.symm (q y))).1.1 = v (h.symm (q y)).1 := rfl
      rw [← e, hj, ← iq y]
      rcases (i y).2 with k | k
      · exact k
      · have p : 1 < (q y).1.1.2 := (q y).2.2
        rw [← iq y] at p
        linarith
    let l : Y → UV × ℝ := fun y => (⟨(h.symm (q y)).1, m y⟩, (h.symm (q y)).2)
    have lo : IsOpenEmbedding l := by
      refine IsOpenEmbedding.of_comp l (g := Prod.map Subtype.val id)
        (vU.prodMap IsOpenEmbedding.id) ?_
      exact h.symm.isOpenEmbedding.comp qo
    have e1 : SW.comap i io = (ρV.prod lineStructure).comap l lo := by
      have b : SW.comap i io = S₁'.comap (Subtype.val ∘ i) (vW.comp io) := by
        rw [← hS₁', DiffStructure.restrict, comap_comp]
      have c : (Subtype.val ∘ i : Y → cylinder M₁) = (j ∘ Prod.map Subtype.val id) ∘ l := by
        funext y
        change (i y).1 = j (h.symm (q y))
        rw [hj, iq]
      rw [b, ← fact, comap_comp _ lo jU]
      simp only [c]
    have vm : IsOpenEmbedding (Prod.map (Subtype.val : UV → K) (id : ℝ → ℝ)) :=
      vU.prodMap IsOpenEmbedding.id
    have e2 : (σV.prod lineStructure).comap (h.symm ∘ q) (h.symm.isOpenEmbedding.comp qo)
        = ((σV.prod lineStructure).comap _ vm).comap l lo := by
      rw [comap_comp]
      rfl
    rw [e1, e2, comap_prod σV lineStructure vU IsOpenEmbedding.id, DiffStructure.comap_id]
    exact congrArg (fun θ : DiffStructure _ UV => (θ.prod lineStructure).comap l lo) hσV.symm
  obtain ⟨τ', T1, T2⟩ : ∃ τ' : DiffStructure (lineModel (n + 1)) W',
      τ'.restrict A₁ = SW.comap β βo ∧
      τ'.restrict A₂ = (σV.prod lineStructure).comap (h.symm ∘ γ) hγ := by
    let A : Fin 2 → Opens W' := ![A₁, A₂]
    let θ : ∀ i, DiffStructure (lineModel (n + 1)) (A i) :=
      Fin.cons (SW.comap β βo)
        (Fin.cons ((σV.prod lineStructure).comap (h.symm ∘ γ) hγ) finZeroElim)
    have c01 : (SW.comap β βo).comap (Opens.inclusion (inf_le_left : A₁ ⊓ A₂ ≤ A₁))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = ((σV.prod lineStructure).comap (h.symm ∘ γ) hγ).comap
          (Opens.inclusion (inf_le_right : A₁ ⊓ A₂ ≤ A₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      have i1 : IsOpenEmbedding (Opens.inclusion (inf_le_left : A₁ ⊓ A₂ ≤ A₁)) :=
        Opens.isOpenEmbedding_of_le inf_le_left
      have i2 : IsOpenEmbedding (Opens.inclusion (inf_le_right : A₁ ⊓ A₂ ≤ A₂)) :=
        Opens.isOpenEmbedding_of_le inf_le_right
      rw [comap_comp, comap_comp]
      exact overlap _ (βo.comp i1) _ (γo.comp i2) fun _ => rfl
    have cmp : ∀ i j, i < j →
        (θ i).comap (Opens.inclusion (inf_le_left : A i ⊓ A j ≤ A i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (θ j).comap (Opens.inclusion (inf_le_right : A i ⊓ A j ≤ A j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> first
        | exact absurd k (by decide)
        | exact c01
    have cv : ∀ w : W', ∃ i, w ∈ A i := by
      intro w
      rcases w.2 with k | k
      · exact ⟨0, k⟩
      · exact ⟨1, k⟩
    obtain ⟨τ', k⟩ := exists_glue_of_lt A cv θ cmp
    exact ⟨τ', k 0, k 1⟩
  set σ' := S₁'.restrict W' with hσ'
  have s1 : σ'.restrict A₁ = τ'.restrict A₁ := by
    rw [T1]
    have b : σ'.restrict A₁ = (S₁'.restrict W).comap β βo := by
      rw [hσ']
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    rw [b, hS₁']
  have s2 : σ'.restrict A₂ = ΦV.comap (h.symm ∘ γ) hγ := by
    have b : σ'.restrict A₂ = S₁'.comap (j ∘ h.symm ∘ γ) (jo.comp hγ) := by
      rw [hσ']
      simp only [DiffStructure.restrict, comap_comp]
      have c : (Subtype.val ∘ Subtype.val : A₂ → cylinder M₁) = j ∘ h.symm ∘ γ :=
        funext fun y => (hj (γ y)).symm
      simp only [c]
    rw [b, hΦV, comap_comp]
  obtain ⟨Γ₁, c₁, r₁⟩ := exists_concordance_refl (snoc_model n) (σ'.restrict A₁)
  obtain ⟨Γ₁', c₁', r₁'⟩ : ∃ Γ : (σ'.restrict A₁).Concordance (τ'.restrict A₁),
      Γ.IsConditioned ∧ Γ.IsRel univ := by
    have k : ∀ b : DiffStructure (lineModel (n + 1)) A₁, σ'.restrict A₁ = b →
        ∃ Γ : (σ'.restrict A₁).Concordance b, Γ.IsConditioned ∧ Γ.IsRel univ := by
      rintro b rfl
      exact ⟨Γ₁, c₁, r₁⟩
    exact k _ s1
  obtain ⟨Γ₂, c₂, r₂⟩ := ΓV.exists_comap (snoc_model n) cV hγ
  have rel2 : Γ₂.IsRel {y : A₂ | y.1 ∈ A₁} := by
    refine r₂ _ (A₁.isOpen.preimage continuous_subtype_val) ?_
    obtain ⟨O, hO, e⟩ := rV
    refine ⟨O, ?_, e⟩
    rintro ⟨p, t⟩ ⟨⟨y, hy, rfl⟩, -⟩
    refine hO ⟨⟨?_, mem_univ _⟩, mem_univ _⟩
    change v (h.symm (γ y)).1 ∈ P.set
    have k : (j (h.symm (γ y))).1.1 = v (h.symm (γ y)).1 := rfl
    rw [← k, hj]
    have q : 1 < y.1.1.1.2 := y.2.2
    rcases hy with m | m
    · exact m
    · have q' : y.1.1.1.2 < 0 := m
      linarith
  obtain ⟨Γ₂', c₂', r₂'⟩ : ∃ Γ : (σ'.restrict A₂).Concordance (τ'.restrict A₂),
      Γ.IsConditioned ∧ Γ.IsRel {y : A₂ | y.1 ∈ A₁} := by
    have k : ∀ a b : DiffStructure (lineModel (n + 1)) A₂, ΦV.comap (h.symm ∘ γ) hγ = a →
        (σV.prod lineStructure).comap (h.symm ∘ γ) hγ = b →
        ∃ Γ : a.Concordance b, Γ.IsConditioned ∧ Γ.IsRel {y : A₂ | y.1 ∈ A₁} := by
      rintro a b rfl rfl
      exact ⟨Γ₂, c₂, rel2⟩
    exact k _ _ s2.symm T2.symm
  have rel1 : Γ₁'.IsRel {y : A₁ | y.1 ∈ A₂} := by
    obtain ⟨O, hO, e⟩ := r₁'
    exact ⟨O, fun z _ => hO ⟨mem_univ _, mem_univ _⟩, e⟩
  obtain ⟨Γf, cf⟩ := exists_concordance_glue (snoc_model n) σ' τ' A₁ A₂
    (fun w => w.2) Γ₁' Γ₂' c₁' c₂' rel1 r₂'
  obtain ⟨S₁, hS₁⟩ := exists_extension_of_concordance hn S₁' W' τ' Γf
  have S₁W : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → cylinder M₁) (io : IsOpenEmbedding i)
      (l : Y → W) (lo : IsOpenEmbedding l), (∀ y, i y = (l y).1) → S₁.comap i io = SW.comap l lo := by
    intro Y _ i io l lo il
    let q : Y → A₁ := fun y => ⟨⟨(l y).1, Or.inl (l y).2⟩, (l y).2⟩
    have qo : IsOpenEmbedding q := by
      refine IsOpenEmbedding.of_comp q (vW'.comp a1) ?_
      exact vW.comp lo
    have b : S₁.comap i io = (τ'.restrict A₁).comap q qo := by
      rw [← hS₁]
      simp only [DiffStructure.restrict, comap_comp]
      have c : i = Subtype.val ∘ Subtype.val ∘ q := funext il
      simp only [c]
      rfl
    rw [b, T1, comap_comp]
    rfl
  have S₁V : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → cylinder M₁) (io : IsOpenEmbedding i)
      (l : Y → V') (lo : IsOpenEmbedding l), (∀ y, i y = (l y).1) →
      S₁.comap i io = (σV.prod lineStructure).comap (h.symm ∘ l)
        (h.symm.isOpenEmbedding.comp lo) := by
    intro Y _ i io l lo il
    let q : Y → A₂ := fun y => ⟨⟨(l y).1, Or.inr (l y).2⟩, (l y).2⟩
    have qo : IsOpenEmbedding q := by
      refine IsOpenEmbedding.of_comp q (vW'.comp a2) ?_
      exact V'.isOpen.isOpenEmbedding_subtypeVal.comp lo
    have b : S₁.comap i io = (τ'.restrict A₂).comap q qo := by
      rw [← hS₁]
      simp only [DiffStructure.restrict, comap_comp]
      have c : i = Subtype.val ∘ Subtype.val ∘ q := funext il
      simp only [c]
      rfl
    rw [b, T2, comap_comp]
    rfl
  let g : Vr ≃ₜ K := hv.isEmbedding.toHomeomorph.symm
  have gv : ∀ y : Vr, v (g y) = y.1 := fun y =>
    congrArg Subtype.val (hv.isEmbedding.toHomeomorph.apply_symm_apply y)
  let B₁ : Opens M₁ := ⟨Subtype.val ⁻¹' (P.set : Set M), P.set.isOpen.preimage continuous_subtype_val⟩
  let B₂ : Opens M₁ := ⟨Subtype.val ⁻¹' (Vr : Set M), Vr.isOpen.preimage continuous_subtype_val⟩
  have vM : IsOpenEmbedding (Subtype.val : M₁ → M) := M₁.isOpen.isOpenEmbedding_subtypeVal
  have b1 : IsOpenEmbedding (Subtype.val : B₁ → M₁) := B₁.isOpen.isOpenEmbedding_subtypeVal
  have b2 : IsOpenEmbedding (Subtype.val : B₂ → M₁) := B₂.isOpen.isOpenEmbedding_subtypeVal
  let δ : B₁ → P.set := fun y => ⟨y.1.1, y.2⟩
  have δo : IsOpenEmbedding δ :=
    IsOpenEmbedding.of_comp δ P.set.isOpen.isOpenEmbedding_subtypeVal (vM.comp b1)
  let ε : B₂ → Vr := fun y => ⟨y.1.1, y.2⟩
  have εo : IsOpenEmbedding ε :=
    IsOpenEmbedding.of_comp ε Vr.isOpen.isOpenEmbedding_subtypeVal (vM.comp b2)
  have gε : IsOpenEmbedding (g ∘ ε) := g.isOpenEmbedding.comp εo
  obtain ⟨τ₁, U1, U2⟩ : ∃ τ₁ : DiffStructure (manifoldModel (n + 1)) M₁,
      τ₁.restrict B₁ = τ.comap δ δo ∧ τ₁.restrict B₂ = σV.comap (g ∘ ε) gε := by
    let A : Fin 2 → Opens M₁ := ![B₁, B₂]
    let θ : ∀ i, DiffStructure (manifoldModel (n + 1)) (A i) :=
      Fin.cons (τ.comap δ δo) (Fin.cons (σV.comap (g ∘ ε) gε) finZeroElim)
    have c01 : (τ.comap δ δo).comap (Opens.inclusion (inf_le_left : B₁ ⊓ B₂ ≤ B₁))
          (Opens.isOpenEmbedding_of_le inf_le_left)
        = (σV.comap (g ∘ ε) gε).comap (Opens.inclusion (inf_le_right : B₁ ⊓ B₂ ≤ B₂))
          (Opens.isOpenEmbedding_of_le inf_le_right) := by
      have i1 : IsOpenEmbedding (Opens.inclusion (inf_le_left : B₁ ⊓ B₂ ≤ B₁)) :=
        Opens.isOpenEmbedding_of_le inf_le_left
      have i2 : IsOpenEmbedding (Opens.inclusion (inf_le_right : B₁ ⊓ B₂ ≤ B₂)) :=
        Opens.isOpenEmbedding_of_le inf_le_right
      have m : ∀ y : (B₁ ⊓ B₂ : Opens M₁), v (g ⟨y.1.1, y.2.2⟩) ∈ P.set := fun y => by
        rw [gv]
        exact y.2.1
      let l : (B₁ ⊓ B₂ : Opens M₁) → UV := fun y => ⟨g ⟨y.1.1, y.2.2⟩, m y⟩
      have lo : IsOpenEmbedding l :=
        IsOpenEmbedding.of_comp l vU ((g.isOpenEmbedding.comp εo).comp i2)
      have e1 : (τ.comap δ δo).comap (Opens.inclusion (inf_le_left : B₁ ⊓ B₂ ≤ B₁)) i1
          = ρV.comap l lo := by
        rw [hρV, comap_comp, comap_comp]
        have c : δ ∘ Opens.inclusion (inf_le_left : B₁ ⊓ B₂ ≤ B₁) = a ∘ l :=
          funext fun y => Subtype.ext (gv ⟨y.1.1, y.2.2⟩).symm
        simp only [c]
      have e2 : (σV.comap (g ∘ ε) gε).comap (Opens.inclusion (inf_le_right : B₁ ⊓ B₂ ≤ B₂)) i2
          = (σV.restrict UV).comap l lo := by
        rw [DiffStructure.restrict, comap_comp, comap_comp]
        rfl
      rw [e1, e2, hσV]
    have cmp : ∀ i j, i < j →
        (θ i).comap (Opens.inclusion (inf_le_left : A i ⊓ A j ≤ A i))
            (Opens.isOpenEmbedding_of_le inf_le_left)
          = (θ j).comap (Opens.inclusion (inf_le_right : A i ⊓ A j ≤ A j))
            (Opens.isOpenEmbedding_of_le inf_le_right) := by
      intro i j k
      fin_cases i <;> fin_cases j <;> first
        | exact absurd k (by decide)
        | exact c01
    have cv : ∀ x : M₁, ∃ i, x ∈ A i := by
      intro x
      rcases x.2 with k | k
      · exact ⟨0, k⟩
      · exact ⟨1, k⟩
    obtain ⟨τ₁, k⟩ := exists_glue_of_lt A cv θ cmp
    exact ⟨τ₁, k 0, k 1⟩
  have low : S₁.restrict (lowSet U M₁) = (Φ.restrict (cylinder M₁)).restrict (lowSet U M₁) := by
    refine restrict_eq_of_forall fun z hz => ?_
    have both : ∀ (O : Opens (cylinder M₁)), (∀ w ∈ O, w ∈ lowSet U M₁) → (∀ w ∈ O, w ∈ W) →
        ((∀ w ∈ O, w.1.1 ∈ P.set) ∨ (∀ w ∈ O, w.1.2 < 0)) →
        S₁.restrict O = (Φ.restrict (cylinder M₁)).restrict O := by
      intro O lowO OW cases
      have vO : IsOpenEmbedding (Subtype.val : O → cylinder M₁) := O.isOpen.isOpenEmbedding_subtypeVal
      let l : O → W := fun w => ⟨w.1, OW _ w.2⟩
      have lo : IsOpenEmbedding l := IsOpenEmbedding.of_comp l vW vO
      have r : (Φ.restrict (cylinder M₁)).restrict O
          = Φ.comap (Subtype.val ∘ Subtype.val) (vc.comp vO) := by
        simp only [DiffStructure.restrict, comap_comp]
      rw [r]
      change S₁.comap _ vO = _
      rw [S₁W _ vO l lo fun _ => rfl]
      rcases cases with k | k
      · let q : O → cylinder P.set := fun w => ⟨w.1.1, k _ w.2, mem_univ _⟩
        have qo : IsOpenEmbedding q := by
          refine IsOpenEmbedding.of_comp q (cylinder P.set).isOpen.isOpenEmbedding_subtypeVal ?_
          exact vc.comp vO
        have c : SW.comap l lo = P.str.comap q qo :=
          comap_of_restrict_eq S1 lo qo (fun w => k _ w.2) fun _ => rfl
        rw [c, P.low_eq qo fun w => ?_]
        · rfl
        · exact lowO _ w.2
      · exact comap_of_restrict_eq S2 lo (vc.comp vO) (fun w => k _ w.2) fun _ => rfl
    rcases hz with k | k
    · refine ⟨⟨{w | w.1.1 ∈ U}, U.isOpen.preimage mc⟩, k, both _ (fun w h => Or.inl h)
        (fun w h => Or.inl (P.le h)) (Or.inl fun w h => P.le h)⟩
    · refine ⟨⟨{w | w.1.2 < 0}, isOpen_Iio.preimage rc⟩, k, both _ (fun w h => Or.inr h)
        (fun w h => Or.inr h) (Or.inr fun w h => h)⟩
  have high : S₁.restrict (highSet M₁) = (cylinderStructure M₁ τ₁).restrict (highSet M₁) := by
    refine restrict_eq_of_forall fun z hz => ?_
    rcases z.2.1 with k | k
    · set O : Opens (cylinder M₁) := highSet M₁ ⊓ ⟨{w | w.1.1 ∈ P.set}, P.set.isOpen.preimage mc⟩
        with hO
      refine ⟨O, ⟨hz, k⟩, ?_⟩
      have vO : IsOpenEmbedding (Subtype.val : O → cylinder M₁) := O.isOpen.isOpenEmbedding_subtypeVal
      let l : O → W := fun w => ⟨w.1, Or.inl w.2.2⟩
      have lo : IsOpenEmbedding l := IsOpenEmbedding.of_comp l vW vO
      let q : O → cylinder P.set := fun w => ⟨w.1.1, w.2.2, mem_univ _⟩
      have qo : IsOpenEmbedding q := by
        refine IsOpenEmbedding.of_comp q (cylinder P.set).isOpen.isOpenEmbedding_subtypeVal ?_
        exact vc.comp vO
      change S₁.comap _ vO = (cylinderStructure M₁ τ₁).comap _ vO
      have c : SW.comap l lo = P.str.comap q qo :=
        comap_of_restrict_eq S1 lo qo (fun w => w.2.2) fun _ => rfl
      rw [S₁W _ vO l lo fun _ => rfl, c, comap_eq_of_eq_restrict hτ qo fun w => w.2.1]
      let y : O → B₁ × ℝ := fun w => (⟨⟨w.1.1.1, PM w.2.2⟩, w.2.2⟩, w.1.1.2)
      have yo : IsOpenEmbedding y := by
        refine IsOpenEmbedding.of_comp y (g := Prod.map (Subtype.val ∘ Subtype.val) id)
          ((vM.comp b1).prodMap IsOpenEmbedding.id) ?_
        exact vc.comp vO
      have dm : IsOpenEmbedding (Prod.map δ (id : ℝ → ℝ)) := δo.prodMap IsOpenEmbedding.id
      have bm : IsOpenEmbedding (Prod.map (Subtype.val : B₁ → M₁) (id : ℝ → ℝ)) :=
        b1.prodMap IsOpenEmbedding.id
      have e1 : (cylinderStructure P.set τ).comap q qo
          = ((τ.prod lineStructure).comap _ dm).comap y yo := by
        rw [cylinderStructure, comap_comp, comap_comp]
        rfl
      have e2 : (cylinderStructure M₁ τ₁).comap Subtype.val vO
          = ((τ₁.prod lineStructure).comap _ bm).comap y yo := by
        rw [cylinderStructure, comap_comp, comap_comp]
        rfl
      rw [e1, e2, comap_prod τ lineStructure δo IsOpenEmbedding.id,
        comap_prod τ₁ lineStructure b1 IsOpenEmbedding.id]
      exact congrArg (fun θ : DiffStructure _ B₁ =>
        (θ.prod (lineStructure.comap id IsOpenEmbedding.id)).comap y yo) U1.symm
    · set O : Opens (cylinder M₁) := highSet M₁ ⊓ V' with hO
      refine ⟨O, ⟨hz, k, hz⟩, ?_⟩
      have vO : IsOpenEmbedding (Subtype.val : O → cylinder M₁) := O.isOpen.isOpenEmbedding_subtypeVal
      let l : O → V' := fun w => ⟨w.1, w.2.2⟩
      have lo : IsOpenEmbedding l :=
        IsOpenEmbedding.of_comp l V'.isOpen.isOpenEmbedding_subtypeVal vO
      change S₁.comap _ vO = (cylinderStructure M₁ τ₁).comap _ vO
      rw [S₁V _ vO l lo fun _ => rfl]
      let y : O → B₂ × ℝ := fun w => (⟨⟨w.1.1.1, VM w.2.2.1⟩, w.2.2.1⟩, w.1.1.2)
      have yo : IsOpenEmbedding y := by
        refine IsOpenEmbedding.of_comp y (g := Prod.map (Subtype.val ∘ Subtype.val) id)
          ((vM.comp b2).prodMap IsOpenEmbedding.id) ?_
        exact vc.comp vO
      have bm : IsOpenEmbedding (Prod.map (Subtype.val : B₂ → M₁) (id : ℝ → ℝ)) :=
        b2.prodMap IsOpenEmbedding.id
      have e2 : (cylinderStructure M₁ τ₁).comap Subtype.val vO
          = ((τ₁.prod lineStructure).comap _ bm).comap y yo := by
        rw [cylinderStructure, comap_comp, comap_comp]
        rfl
      have sm : IsOpenEmbedding (Prod.map (id : K → K) shiftUp) :=
        IsOpenEmbedding.id.prodMap isOpenEmbedding_shiftUp
      have p : σV.prod lineStructure = (σV.prod lineStructure).comap (Prod.map id shiftUp) sm := by
        rw [comap_prod σV lineStructure IsOpenEmbedding.id isOpenEmbedding_shiftUp,
          DiffStructure.comap_id, lineStructure_comap_shiftUp]
      have gm : IsOpenEmbedding (Prod.map (g ∘ ε) (id : ℝ → ℝ)) := gε.prodMap IsOpenEmbedding.id
      have q : (τ₁.prod lineStructure).comap (Prod.map Subtype.val id) bm
          = (σV.prod lineStructure).comap (Prod.map (g ∘ ε) id) gm := by
        rw [comap_prod τ₁ lineStructure b2 IsOpenEmbedding.id,
          comap_prod σV lineStructure gε IsOpenEmbedding.id]
        exact congrArg (fun θ : DiffStructure _ B₂ =>
          θ.prod (lineStructure.comap id IsOpenEmbedding.id)) U2
      conv_lhs => rw [p]
      rw [e2, q, comap_comp, comap_comp]
      have c : Prod.map id shiftUp ∘ h.symm ∘ l = Prod.map (g ∘ ε) id ∘ y := by
        funext w
        have k := hj (l w)
        have k1 : v (h.symm (l w)).1 = w.1.1.1 := congrArg (fun z : cylinder M₁ => z.1.1) k
        have k2 : shiftUp (h.symm (l w)).2 = w.1.1.2 := congrArg (fun z : cylinder M₁ => z.1.2) k
        refine Prod.ext (hv.injective ?_) k2
        change v (h.symm (l w)).1 = v (g (ε (y w).1))
        rw [k1, gv]
      simp only [c]
  refine ⟨⟨M₁, S₁, le_trans P.le PM, low, τ₁, high⟩, ⟨PM, ?_⟩, VM⟩
  have iP : IsOpenEmbedding (Opens.inclusion (cylinder_le PM)) :=
    Opens.isOpenEmbedding_of_le (cylinder_le PM)
  let l : cylinder P.set → W := fun w => ⟨⟨w.1, PM w.2.1, mem_univ _⟩, Or.inl w.2.1⟩
  have lo : IsOpenEmbedding l := by
    refine IsOpenEmbedding.of_comp l vWM ?_
    exact (cylinder P.set).isOpen.isOpenEmbedding_subtypeVal
  have c : SW.comap l lo = P.str.comap id IsOpenEmbedding.id :=
    comap_of_restrict_eq S1 lo IsOpenEmbedding.id (fun w => w.2.1) fun _ => rfl
  rw [S₁W _ iP l lo fun _ => rfl, c, DiffStructure.comap_id]

theorem product_structure_line {n : ℕ} (hn : 4 ≤ n) {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace (n + 1)) M]
    (Φ : DiffStructure (lineModel (n + 1)) (M × ℝ)) (U : Opens M)
    (ρ : DiffStructure (manifoldModel (n + 1)) U)
    (hρ : Φ.comap (Prod.map Subtype.val id)
      (U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) = ρ.prod lineStructure)
    (hm : 6 ≤ n + 1 ∨ (manifoldModel (n + 1)).boundary M ⊆ U) :
    ∃ σ : DiffStructure (manifoldModel (n + 1)) M, σ.restrict U = ρ ∧
      ∃ Γ : Φ.Concordance (σ.prod lineStructure),
        Γ.IsConditioned ∧ Γ.IsRel (U ×ˢ univ) := by
  obtain ⟨m, hm'⟩ := exists_maximal_of_chains_bounded (r := Stage.Extends (Φ := Φ) (U := U))
    (exists_stage_bound ρ hρ) fun a b => a.trans b
  have full : ∀ x : M, x ∈ m.set := by
    intro x
    by_contra hx
    have key : ∀ {K : Type} [TopologicalSpace K] (_ : ChartSolvable n K) (v : K → M)
        (_ : IsOpenEmbedding v), x ∈ range v → False := by
      intro K _ solv v hv xv
      obtain ⟨Q, h, sub⟩ := exists_stage_step hn m solv hv
      exact hx ((hm' Q h).1 (sub xv))
    have bd : x ∈ (manifoldModel (n + 1)).boundary M → 5 ≤ n := by
      intro xb
      rcases hm with k | k
      · omega
      · exact absurd (m.le (k xb)) hx
    rcases exists_chart_embedding x bd with ⟨v, hv, xv⟩ | ⟨h5, v, hv, xv⟩
    · exact key (chartSolvable_interior hn) v hv xv
    · exact key (chartSolvable_boundary h5) v hv xv
  let ℓ : M × ℝ → cylinder m.set := fun p => ⟨p, full _, mem_univ _⟩
  have ℓo : IsOpenEmbedding ℓ :=
    IsOpenEmbedding.of_comp ℓ (cylinder m.set).isOpen.isOpenEmbedding_subtypeVal
      IsOpenEmbedding.id
  set Λ := m.str.comap ℓ ℓo with hΛ
  have lowΛ : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → M × ℝ) (io : IsOpenEmbedding i),
      (∀ y, (i y).1 ∈ U ∨ (i y).2 < 0) → Λ.comap i io = Φ.comap i io := by
    intro Y _ i io h
    rw [hΛ, comap_comp, m.low_eq (ℓo.comp io) h]
    rfl
  obtain ⟨τ, hτ⟩ := m.high
  let ι : M → m.set := fun x => ⟨x, full x⟩
  have ιo : IsOpenEmbedding ι :=
    IsOpenEmbedding.of_comp ι m.set.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id
  set σ := τ.comap ι ιo with hσ
  have highΛ : ∀ {Y : Type _} [TopologicalSpace Y] (i : Y → M × ℝ) (io : IsOpenEmbedding i),
      (∀ y, 1 < (i y).2) → Λ.comap i io = (σ.prod lineStructure).comap i io := by
    intro Y _ i io h
    rw [hΛ, comap_comp, comap_eq_of_eq_restrict hτ (ℓo.comp io) h, cylinderStructure,
      comap_comp]
    have im : IsOpenEmbedding (Prod.map ι (id : ℝ → ℝ)) := ιo.prodMap IsOpenEmbedding.id
    have p : σ.prod lineStructure = (τ.prod lineStructure).comap (Prod.map ι id) im := by
      rw [comap_prod τ lineStructure ιo IsOpenEmbedding.id, DiffStructure.comap_id]
    rw [p, comap_comp]
    rfl
  have vU : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have jo : IsOpenEmbedding (Prod.map (Subtype.val : U → M) (id : ℝ → ℝ)) :=
    vU.prodMap IsOpenEmbedding.id
  have ΛU : Λ.comap (Prod.map Subtype.val id) jo = ρ.prod lineStructure := by
    rw [lowΛ _ jo fun y => Or.inl y.1.2]
    exact hρ
  have σU : σ.restrict U = ρ := by
    have so : IsOpenEmbedding (Prod.map (id : U → U) shiftUp) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_shiftUp
    have a : (σ.restrict U).prod lineStructure = ρ.prod lineStructure := by
      have p : (σ.restrict U).prod lineStructure
          = (σ.prod lineStructure).comap (Prod.map Subtype.val id) jo := by
        rw [comap_prod σ lineStructure vU IsOpenEmbedding.id, DiffStructure.comap_id]
        rfl
      have q : ∀ θ : DiffStructure (manifoldModel (n + 1)) U,
          (θ.prod lineStructure).comap (Prod.map id shiftUp) so = θ.prod lineStructure := by
        intro θ
        rw [comap_prod θ lineStructure IsOpenEmbedding.id isOpenEmbedding_shiftUp,
          DiffStructure.comap_id, lineStructure_comap_shiftUp]
      have high : ∀ y : U × ℝ, 1 < (Prod.map Subtype.val id (Prod.map id shiftUp y) : M × ℝ).2 := by
        intro y
        change 1 < 1 + Real.exp y.2
        linarith [Real.exp_pos y.2]
      have b : ((σ.restrict U).prod lineStructure).comap (Prod.map id shiftUp) so
          = (ρ.prod lineStructure).comap (Prod.map id shiftUp) so := by
        rw [p, ← hρ, comap_comp, comap_comp, ← highΛ _ (jo.comp so) high,
          lowΛ _ (jo.comp so) fun y => Or.inl y.1.2]
        rfl
      rwa [q, q] at b
    exact prod_right_cancel a
  have win1 : Φ.restrict ⟨univ ×ˢ Ioo (-2 : ℝ) (-1), isOpen_univ.prod isOpen_Ioo⟩
      = Λ.restrict ⟨univ ×ˢ Ioo (-2 : ℝ) (-1), isOpen_univ.prod isOpen_Ioo⟩ := by
    refine (lowΛ _ _ fun w => Or.inr ?_).symm
    have := w.2.2.2
    linarith
  have win2 : Λ.restrict ⟨univ ×ˢ Ioo (1 : ℝ) 2, isOpen_univ.prod isOpen_Ioo⟩
      = (σ.prod lineStructure).restrict ⟨univ ×ˢ Ioo (1 : ℝ) 2, isOpen_univ.prod isOpen_Ioo⟩ :=
    highΛ _ _ fun w => w.2.2.1
  obtain ⟨Γa, ca, ra⟩ := windowblind (by omega) Φ Λ (show (-2 : ℝ) < -1 by norm_num) win1 U ρ ρ
    hρ ΛU
  have σprod : (σ.prod lineStructure).comap (Prod.map Subtype.val id) jo = ρ.prod lineStructure := by
    rw [comap_prod σ lineStructure vU IsOpenEmbedding.id, DiffStructure.comap_id, ← σU]
    rfl
  obtain ⟨Γb, cb, rb⟩ := windowblind (by omega) Λ (σ.prod lineStructure)
    (show (1 : ℝ) < 2 by norm_num) win2 U ρ ρ ΛU σprod
  obtain ⟨Γ, cΓ, rΓ⟩ := Γa.exists_trans (snoc_model n) Γb ca cb
  exact ⟨σ, σU, Γ, cΓ, rΓ _ (U.isOpen.prod isOpen_univ) ra rb⟩

end Zorn

end Novikov
