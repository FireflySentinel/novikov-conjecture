module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.InverseVanish
public import Novikov.SmoothCobordism.Slide.InverseLow
public import Novikov.SmoothCobordism.Slide.InverseHigh
public import Novikov.SmoothCobordism.Fundamental.Represents

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

theorem lift_transport {π M N : Type*} [Group π] [AddCommGroup M] [AddCommGroup N]
    (S : π →* Module.End ℤ M) (T : π →* Module.End ℤ N) (e : M ≃ₗ[ℤ] N)
    (he : ∀ a w, e (S a w) = T a (e w)) (r : MonoidAlgebra ℤ π) (w : M) :
    e (MonoidAlgebra.lift ℤ (Module.End ℤ M) π S r w) =
      MonoidAlgebra.lift ℤ (Module.End ℤ N) π T r (e w) := by
  rw [lift_apply_apply, lift_apply_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [map_zsmul, he]

theorem bijective_orbit_transport {π M N γ : Type*} [Group π] [AddCommGroup M] [AddCommGroup N]
    (S : π →* Module.End ℤ M) (T : π →* Module.End ℤ N) (e : M ≃ₗ[ℤ] N)
    (he : ∀ a w, e (S a w) = T a (e w)) (b : γ → M)
    (hb : Bijective (Finsupp.linearCombination ℤ fun y : π × γ => S y.1 (b y.2))) :
    Bijective (Finsupp.linearCombination ℤ fun y : π × γ => T y.1 (e (b y.2))) := by
  have hv : (fun y : π × γ => T y.1 (e (b y.2))) =
      e.toLinearMap ∘ fun y : π × γ => S y.1 (b y.2) := funext fun y => (he y.1 (b y.2)).symm
  have h : ⇑(Finsupp.linearCombination ℤ fun y : π × γ => T y.1 (e (b y.2))) =
      e ∘ Finsupp.linearCombination ℤ (fun y : π × γ => S y.1 (b y.2)) := funext fun l => by
    rw [hv]
    exact (Finsupp.apply_linearCombination ℤ e.toLinearMap _ l).symm
  rw [h]
  exact e.bijective.comp hb

theorem exists_bottom_equiv {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {x : c.total}
    [ConnectedSpace c.total] (g : c.MorseFunction) (A : Set c.total) (h0A : g ⁻¹' Iic 0 ⊆ A)
    (hA : A ⊆ g ⁻¹' Iic 1)
    (hV : ∀ n, Subsingleton (Relative.Homology ℤ
      (sublevelPair (coverProj c x) (g ⁻¹' Iic 0) A) n)) (n : ℕ) :
    ∃ φ : Relative.Homology ℤ (sublevelPair (coverProj c x) A (g ⁻¹' Iic 1)) n ≃ₗ[ℤ]
        Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) n,
      ∀ a w, φ (translateHom (coverProj c x) coverProj_smul A (g ⁻¹' Iic 1) n a w) =
        coverAct (range c.lower) n a (φ w) := by
  have := stronglyLocallyContractibleSpace_total c
  have hπ : ∀ (a : FundamentalGroup c.total x) y, coverProj c x (a • y) = coverProj c x y :=
    coverProj_smul
  have hout := bijective_tripleOut (coverProj c x) h0A hA hV n
  let eOut := LinearEquiv.ofBijective
    ((tripleOut (coverProj c x) (Y := g ⁻¹' Iic 1) h0A).homologyMap n) hout
  let val : C(coverProj c x ⁻¹' (g ⁻¹' Iic 1), PathCover x) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let inv : C(PathCover x, coverProj c x ⁻¹' (g ⁻¹' Iic 1)) :=
    ⟨fun w => ⟨w, (g.mem_Icc _).2⟩, continuous_id.subtype_mk _⟩
  have hval : MapsTo val (sublevelPair (coverProj c x) (g ⁻¹' Iic 0) (g ⁻¹' Iic 1))
      (coverProj c x ⁻¹' range c.lower) := fun w hw =>
    (g.eq_zero_iff _).1 (le_antisymm hw (g.mem_Icc _).1)
  have hinv : MapsTo inv (coverProj c x ⁻¹' range c.lower)
      (sublevelPair (coverProj c x) (g ⁻¹' Iic 0) (g ⁻¹' Iic 1)) := fun w hw =>
    show g (coverProj c x w) ≤ 0 from ((g.eq_zero_iff _).2 hw).le
  have hvb : Bijective ((Relative.inducedMap ℤ _ _ val hval).homologyMap n) := by
    refine bijective_iff_has_inverse.2
      ⟨(Relative.inducedMap ℤ _ _ inv hinv).homologyMap n, fun w => ?_, fun w => ?_⟩
    · exact (relative_apply_comp val inv (ContinuousMap.id _) rfl hval hinv (mapsTo_id _) n
        w).trans (WallSurgery.Odd.relativeMap_id _ (mapsTo_id _) n w)
    · exact (relative_apply_comp inv val (ContinuousMap.id _) rfl hinv hval (mapsTo_id _) n
        w).trans (WallSurgery.Odd.relativeMap_id _ (mapsTo_id _) n w)
  let ev := LinearEquiv.ofBijective _ hvb
  refine ⟨eOut.symm.trans ev, fun a w => ?_⟩
  let w' := eOut.symm w
  have h₂ : eOut (translateHom (coverProj c x) hπ (g ⁻¹' Iic 0) (g ⁻¹' Iic 1) n a w') =
      translateHom (coverProj c x) hπ A (g ⁻¹' Iic 1) n a (eOut w') :=
    translate_natural (coverProj c x) hπ (ContinuousMap.id _)
      (mapsTo_enlarge (coverProj c x) h0A) (fun _ _ => rfl) a n w'
  have h₃ : eOut.symm (translateHom (coverProj c x) hπ A (g ⁻¹' Iic 1) n a w) =
      translateHom (coverProj c x) hπ (g ⁻¹' Iic 0) (g ⁻¹' Iic 1) n a w' := by
    refine eOut.symm_apply_eq.2 ?_
    exact (congrArg (translateHom (coverProj c x) hπ A (g ⁻¹' Iic 1) n a)
      (eOut.apply_symm_apply w).symm).trans h₂.symm
  have h₄ : (coverDeck a).comp val =
      val.comp (coverTranslate (coverProj c x) hπ (g ⁻¹' Iic 1) a) := rfl
  have hm := (mapsTo_coverDeck (range c.lower) a).comp hval
  have h₅ : (Relative.inducedMap ℤ _ _ val hval).homologyMap n
        (translateHom (coverProj c x) hπ (g ⁻¹' Iic 0) (g ⁻¹' Iic 1) n a w') =
      (Relative.inducedMap ℤ _ _ (coverDeck a) (mapsTo_coverDeck (range c.lower) a)).homologyMap
        n ((Relative.inducedMap ℤ _ _ val hval).homologyMap n w') := by
    refine (relative_apply_comp (coverTranslate (coverProj c x) hπ (g ⁻¹' Iic 1) a) val _ h₄.symm
      (mapsTo_coverTranslate (coverProj c x) hπ (g ⁻¹' Iic 0) (g ⁻¹' Iic 1) a) hval hm n
      w').trans ?_
    exact (relative_apply_comp val (coverDeck a) _ rfl hval (mapsTo_coverDeck (range c.lower) a)
      hm n w').symm
  exact (congrArg ev h₃).trans h₅

theorem handle_data_of_pairs {X E π : Type u} {Z : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace Z] [Group π] [MulAction π E] [ContinuousConstSMul π E] (p : C(E, X))
    (hπ : ∀ (a : π) y, p (a • y) = p y) {A S U Y : Set X} (hAS : A ⊆ S) (hSU : S ⊆ U)
    (hUY : U ⊆ Y)
    (hV : ∀ n, Subsingleton (Relative.Homology ℤ (sublevelPair p S U) n)) {α β : Type}
    [Fintype β] (n : ℕ) (b₀ : β → Relative.Homology ℤ (sublevelPair p A S) n)
    (hb₀ : Bijective (Finsupp.linearCombination ℤ fun y : π × β =>
      translateHom p hπ A S n y.1 (b₀ y.2)))
    (F₀ : α → C(Z, p ⁻¹' S)) (z : α → Relative.Homology ℤ (∅ : Set Z) n)
    (M : α → β → MonoidAlgebra ℤ π)
    (h₀ : ∀ i, MapsTo (F₀ i) (∅ : Set Z) (sublevelPair p A S))
    (hF₀ : ∀ i, (Relative.inducedMap ℤ _ _ (F₀ i) (h₀ i)).homologyMap n (z i) =
      ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) π (translateHom p hπ A S n) (M i j) (b₀ j))
    (F : α → C(Z, p ⁻¹' U)) (hF : ∀ i, F i = (stepMap p hSU).comp (F₀ i))
    (hFA : ∀ i, MapsTo (F i) (∅ : Set Z) (sublevelPair p A U))
    (hsurj : Surjective ((tripleIn p (A := A) hUY).homologyMap n))
    (hrange : LinearMap.range (Finsupp.linearCombination ℤ fun y : π × α =>
        translateHom p hπ A U n y.1
          ((Relative.inducedMap ℤ _ _ (F y.2) (hFA y.2)).homologyMap n (z y.2))) =
      LinearMap.ker ((tripleIn p (A := A) hUY).homologyMap n))
    {K : Type u} [AddCommGroup K] (R : π → K → K)
    (φ : Relative.Homology ℤ (sublevelPair p A Y) n ≃ₗ[ℤ] K)
    (hφ : ∀ a w, φ (translateHom p hπ A Y n a w) = R a (φ w)) :
    ∃ b : β → Relative.Homology ℤ (sublevelPair p A U) n,
      Bijective (Finsupp.linearCombination ℤ fun y : π × β =>
        translateHom p hπ A U n y.1 (b y.2)) ∧
      (∀ i, (Relative.inducedMap ℤ _ _ (F i) (hFA i)).homologyMap n (z i) =
        ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) π (translateHom p hπ A U n) (M i j) (b j)) ∧
      (Subsingleton K → Surjective (Finsupp.linearCombination ℤ fun y : π × α =>
        translateHom p hπ A U n y.1
          ((Relative.inducedMap ℤ _ _ (F y.2) (hFA y.2)).homologyMap n (z y.2)))) ∧
      ∃ ψ : Relative.Homology ℤ (sublevelPair p A U) n →+ K,
        (∀ a w, ψ (translateHom p hπ A U n a w) = R a (ψ w)) ∧ Surjective ψ ∧
          ∀ w, ψ w = 0 ↔ w ∈ Submodule.span ℤ (range fun y : π × α =>
            translateHom p hπ A U n y.1
              ((Relative.inducedMap ℤ _ _ (F y.2) (hFA y.2)).homologyMap n (z y.2))) := by
  let e₁ := LinearEquiv.ofBijective ((tripleIn p (A := A) hSU).homologyMap n)
    (bijective_tripleIn p hAS hSU hV n)
  have he₁ : ∀ a w, e₁ (translateHom p hπ A S n a w) = translateHom p hπ A U n a (e₁ w) :=
    fun a w => translate_natural p hπ (stepMap p hSU) (mapsTo_stepMap p hSU)
      (fun _ _ => Subtype.ext rfl) a n w
  let tIn := (tripleIn p (A := A) hUY).homologyMap n
  let ψ : Relative.Homology ℤ (sublevelPair p A U) n →+ K := (φ.toLinearMap ∘ₗ tIn).toAddMonoidHom
  have hker := hrange.symm.trans (Finsupp.range_linearCombination _)
  have hψ0 : ∀ w, ψ w = 0 ↔ w ∈ Submodule.span ℤ (range fun y : π × α =>
      translateHom p hπ A U n y.1
        ((Relative.inducedMap ℤ _ _ (F y.2) (hFA y.2)).homologyMap n (z y.2))) := fun w =>
    φ.map_eq_zero_iff.trans (SetLike.ext_iff.1 hker w)
  refine ⟨fun j => e₁ (b₀ j), bijective_orbit_transport _ _ e₁ he₁ b₀ hb₀, fun i => ?_,
    fun hK => ?_, ψ, fun a w => ?_, φ.surjective.comp hsurj, hψ0⟩
  · have hc : (Relative.inducedMap ℤ _ _ (F i) (hFA i)).homologyMap n (z i) =
        e₁ ((Relative.inducedMap ℤ _ _ (F₀ i) (h₀ i)).homologyMap n (z i)) :=
      (relative_apply_comp (F₀ i) (stepMap p hSU) (F i) (hF i).symm (h₀ i)
        (mapsTo_stepMap p hSU) (hFA i) n (z i)).symm
    refine hc.trans ((congrArg e₁ (hF₀ i)).trans ((map_sum e₁ _ _).trans
      (Finset.sum_congr rfl fun j _ => ?_)))
    exact lift_transport _ _ e₁ he₁ (M i j) (b₀ j)
  · exact LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination _).trans
      (eq_top_iff.2 fun w _ => (hψ0 w).1 (Subsingleton.elim _ _)))
  · have h₁ : tIn (translateHom p hπ A U n a w) = translateHom p hπ A Y n a (tIn w) :=
      translate_natural p hπ (stepMap p hUY) (mapsTo_stepMap p hUY) (fun _ _ => Subtype.ext rfl)
        a n w
    exact (congrArg φ h₁).trans (hφ a (tIn w))

theorem exists_handle_data_cover {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
    {x : c.total} [ConnectedSpace c.total] {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅) :
    ∃ (H : Type u) (_ : AddCommGroup H) (T : FundamentalGroup c.total x →* Module.End ℤ H)
      (b : Fin β → H) (t : Fin α → H),
      Bijective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
        T y.1 (b y.2)) ∧
      (∀ i, t i = ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) _ T (m.entry i j) (b j)) ∧
      (Subsingleton (Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 2)) →
        Surjective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin α =>
          T y.1 (t y.2))) ∧
      (Subsingleton (Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)) →
        f.criticalPoints ⊆ range m.low ∪ range m.high →
        Injective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin α =>
          T y.1 (t y.2))) ∧
      ∃ ψ : H →+ Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 2),
        (∀ g h, ψ (T g h) = coverAct (range c.lower) (q + 2) g (ψ h)) ∧ Surjective ψ ∧
          ∀ h, ψ h = 0 ↔ h ∈ Submodule.span ℤ (range fun y :
            FundamentalGroup c.total x × Fin α => T y.1 (t y.2))  := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hp : IsQuotientCoveringMap (coverProj c x) (FundamentalGroup c.total x) :=
    isQuotientCoveringMap_pathCover
  have hcov := hp.isCoveringMap
  have hπ : ∀ (a : FundamentalGroup c.total x) y, coverProj c x (a • y) = coverProj c x y :=
    coverProj_smul
  obtain ⟨g, η, hgc, hηξ, hlow, hhigh, hcritv⟩ := exists_rearranged m hord h0
  obtain ⟨Φ, hΦp, hΦ0, hΦs⟩ := exists_lift_flow (coverProj c x) hp
    ⟨fun z => flow η z.1 z.2, continuous_flow η⟩ (fun y => flow_zero η y)
  obtain ⟨L₁, hL₁, hε₁⟩ := nonempty_levelCharts η (1 / 4) (ι := ULift.{u} (Fin β))
    (fun j => m.low j.down) (m.low_injective.comp ULift.down_injective)
    (fun j => (hlow j.down).2.1) (fun j => (hlow j.down).1) (δ := 1 / 32) (by norm_num)
  obtain ⟨L₂, hL₂, hε₂⟩ := nonempty_levelCharts η (3 / 4) (ι := ULift.{u} (Fin α))
    (fun i => m.high i.down) (m.high_injective.comp ULift.down_injective)
    (fun i => (hhigh i.down).2.1) (fun i => (hhigh i.down).1) (δ := 1 / 32) (by norm_num)
  have hind₁ : ∀ j, (L₁.chart j).index = q + 2 := fun j => by
    have h : L₁.point j ∈ η.criticalOfIndex (q + 2) := by
      rw [hL₁]
      exact (hlow j.down).2.2
    obtain ⟨_, h⟩ := h
    rw [L₁.index_chart]
    exact h
  have hind₂ : ∀ i, (L₂.chart i).index = q + 3 := fun i => by
    have h : L₂.point i ∈ η.criticalOfIndex (q + 3) := by
      rw [hL₂]
      exact (hhigh i.down).2.2
    obtain ⟨_, h⟩ := h
    rw [L₂.index_chart]
    exact h
  have hpos₁ := L₁.pos
  have hpos₂ := L₂.pos
  have hcv : ∀ y ∈ g.criticalPoints, g y = 1 / 4 ∨ g y = 3 / 4 ∨ 11 / 12 ≤ g y := by
    intro y hy
    rcases hcritv y hy with ⟨-, h⟩ | ⟨-, h⟩ | ⟨l, hl, -, -, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (h ▸ eleven_div_twelve_le hl))
  have hpt : ∀ y ∈ g.criticalPoints, g y = 1 / 4 → ∃ j, L₁.point j = y := by
    intro y hy h
    rcases hcritv y hy with ⟨⟨j, rfl⟩, -⟩ | ⟨-, h'⟩ | ⟨l, hl, -, -, h'⟩
    · exact ⟨⟨j⟩, by rw [hL₁]⟩
    · linarith
    · have := eleven_div_twelve_le hl
      linarith
  have hAS : {y : c.total | g y < 1 / 4 - L₁.ε} ⊆ {y : c.total | L₁.lowered y < 1 / 4 - L₁.ε} :=
    fun y hy => (L₁.lowered_le y).trans_lt hy
  have hSU : {y : c.total | L₁.lowered y < 1 / 4 - L₁.ε} ⊆ {y : c.total | g y < 3 / 4 - L₂.ε} :=
    fun y (hy : L₁.lowered y < 1 / 4 - L₁.ε) => by
    have h := (L₁.lowered_lt_iff y).1 (lt_trans hy (by linarith))
    change g y < 3 / 4 - L₂.ε
    linarith
  have hUY : {y : c.total | g y < 3 / 4 - L₂.ε} ⊆ g ⁻¹' Iic 1 :=
    fun y _ => (g.mem_Icc y).2
  have h0A : g ⁻¹' Iic 0 ⊆ {y : c.total | g y < 1 / 4 - L₁.ε} :=
    fun y (hy : g y ≤ 0) => by
    change g y < 1 / 4 - L₁.ε
    linarith
  obtain ⟨hV₁, hV₂⟩ := low_level_facts (π := FundamentalGroup c.total x) η (coverProj c x) hcov
    L₁ hε₁ hcv hpt (δ := L₂.ε) hpos₂ hε₂
  obtain ⟨b₀, hb₀, hF₀⟩ := low_side m η hηξ hgc (fun j => (hlow j).1) (fun i => (hhigh i).1) hcritv Φ hΦp
    hΦs L₁ (fun j => congrFun hL₁ j) hind₁ hε₁
  obtain ⟨T₀, hT₀⟩ := exists_low_time m η hηξ hgc (fun i => (hhigh i).1) hcritv L₁
    (fun j => congrFun hL₁ j) hε₁
  have hmem : ∀ i a, coverProj c x (Φ (-T₀, m.liftedSphere i a)) ∈ {y : c.total | L₁.lowered y < 1 / 4 - L₁.ε} := fun i a => by
    change L₁.lowered (coverProj c x (Φ (-T₀, m.liftedSphere i a))) < 1 / 4 - L₁.ε
    rw [hΦp, m.proj_liftedSphere]
    exact hT₀ T₀ le_rfl i a
  obtain ⟨F₀, hF₀v⟩ : ∃ F₀ : Fin α → C(HandleSphere (q + 3), coverProj c x ⁻¹' {y : c.total | L₁.lowered y < 1 / 4 - L₁.ε}),
      ∀ i a, (F₀ i a).1 = Φ (-T₀, m.liftedSphere i a) :=
    ⟨fun i => ⟨fun a => ⟨Φ (-T₀, m.liftedSphere i a), hmem i a⟩,
      (Φ.continuous.comp (continuous_const.prodMk (m.liftedSphere i).continuous)).subtype_mk _⟩,
      fun _ _ => rfl⟩
  obtain ⟨F, hFdef⟩ : ∃ F : Fin α → C(HandleSphere (q + 3), coverProj c x ⁻¹' {y : c.total | g y < 3 / 4 - L₂.ε}),
      ∀ i, F i = (stepMap (coverProj c x) hSU).comp (F₀ i) := ⟨_, fun _ => rfl⟩
  have hFv : ∀ i a, (F i a).1 = Φ (-T₀, m.liftedSphere i a) := fun i a => by
    rw [hFdef]
    exact hF₀v i a
  obtain ⟨z, hz⟩ : ∃ z : Fin α → Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
      ∀ i, z i = orientedSphereClass (m.orient i) := ⟨_, fun _ => rfl⟩
  have hgen : ∀ i w, ∃ n : ℤ, w = n • z i := fun i => by
    rw [hz]
    exact (exists_orientedSphereClass (m.orient i)).choose_spec.1
  have hzu : ∀ i, IsUnit (chartCoordinates q m.spherePoint (z i)) := by
    intro i
    have h : pointRestriction q m.spherePoint (z i) =
        ((m.orient i).sign m.spherePoint : ℤ) • chartClass q m.spherePoint := by
      rw [hz]
      exact (exists_orientedSphereClass (m.orient i)).choose_spec.2 m.spherePoint
    have e : z i = ((m.orient i).sign m.spherePoint : ℤ) •
        (chartCoordinates q m.spherePoint).symm 1 :=
      (bijective_pointRestriction q m.spherePoint).1 (by
        rw [h, map_zsmul, pointRestriction_eq_smul q m.spherePoint
          ((chartCoordinates q m.spherePoint).symm 1), LinearEquiv.apply_symm_apply, one_smul])
    rw [e, map_zsmul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    exact ((m.orient i).sign m.spherePoint).isUnit
  have hT₁ : ∀ i a, g (flow η (-T₀) (m.level.incl (m.sphere i a))) < 1 / 2 := fun i a => by
    have h := (L₁.lowered_lt_iff _).1 (lt_trans (hT₀ T₀ le_rfl i a)
      (show 1 / 4 - L₁.ε < 1 / 4 + L₁.ε by linarith))
    linarith
  have hhigh' := high_side m η hgc hηξ (fun i => (hhigh i).2.2) (fun j => (hlow j).2.2) hcritv
    (coverProj c x) hp hπ Φ hΦp hΦ0 L₂ (fun i => congrFun hL₂ i) hind₂ hε₂ {y : c.total | g y < 1 / 4 - L₁.ε}
  have hFA : ∀ i, MapsTo (F i) (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair (coverProj c x) {y : c.total | g y < 1 / 4 - L₁.ε} {y : c.total | g y < 3 / 4 - L₂.ε}) := fun _ => mapsTo_empty _ _
  obtain ⟨hsurj, hrange, hinj⟩ := hhigh' (hAS.trans hSU) hUY T₀ (fun i => m.liftedSphere i)
    (fun i a => m.proj_liftedSphere i a) hT₁ z hgen hzu F hFv hFA
  have h0Y : {y : c.total | g y < 1 / 4 - L₁.ε} ⊆ g ⁻¹' Iic 1 := (hAS.trans hSU).trans hUY
  have hφ := exists_bottom_equiv (x := x) g {y : c.total | g y < 1 / 4 - L₁.ε} h0A h0Y hV₂
  obtain ⟨φ, hφ₂⟩ := hφ (q + 2)
  have h₀ : ∀ i, MapsTo (F₀ i) (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair (coverProj c x) {y : c.total | g y < 1 / 4 - L₁.ε} {y : c.total | L₁.lowered y < 1 / 4 - L₁.ε}) := fun _ => mapsTo_empty _ _
  have hF₀' : ∀ i, (Relative.inducedMap ℤ _ _ (F₀ i) (h₀ i)).homologyMap (q + 2) (z i) =
      ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) _ (translateHom (coverProj c x) hπ {y : c.total | g y < 1 / 4 - L₁.ε} {y : c.total | L₁.lowered y < 1 / 4 - L₁.ε} (q + 2))
        (m.entry i j) (b₀ j) := fun i => by
    rw [hz]
    exact hF₀ i T₀ (F₀ i) (hF₀v i) (h₀ i)
  obtain ⟨b, hb, ht, hs, ψ, hψT, hψs, hψ0⟩ := handle_data_of_pairs (coverProj c x) hπ hAS hSU hUY
    hV₁ (q + 2) b₀ hb₀ F₀ z (fun i j => m.entry i j) h₀ hF₀' F hFdef hFA hsurj hrange
    (fun a w => coverAct (range c.lower) (q + 2) a w) φ hφ₂
  refine ⟨_, inferInstance, translateHom (coverProj c x) hπ {y : c.total | g y < 1 / 4 - L₁.ε} {y : c.total | g y < 3 / 4 - L₂.ε} (q + 2), b, _, hb, ht, hs,
    fun hK hcrit => ?_, ψ, hψT, hψs, hψ0⟩
  refine hinj (fun n => ?_) hcrit
  by_cases hn : n = q + 3
  · obtain ⟨φ₃, -⟩ := hφ (q + 3)
    subst hn
    exact Or.inl φ₃.injective.subsingleton
  · exact Or.inr hn

theorem exists_handle_data {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
    {x : c.total} [ConnectedSpace c.total] {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅) :
    ∃ (H : Type u) (_ : AddCommGroup H) (T : FundamentalGroup c.total x →* Module.End ℤ H)
      (b : Fin β → H) (t : Fin α → H),
      Bijective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
        T y.1 (b y.2)) ∧
      (∀ i, t i = ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ H) _ T (m.entry i j) (b j)) ∧
      (Subsingleton (Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 2)) →
        Surjective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin α =>
          T y.1 (t y.2))) ∧
      (Subsingleton (Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)) →
        f.criticalPoints ⊆ range m.low ∪ range m.high →
        Injective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin α =>
          T y.1 (t y.2))) := by
  obtain ⟨H, hH, T, b, t, h₁, h₂, h₃, h₄, -⟩ := exists_handle_data_cover m hord h0
  exact ⟨H, hH, T, b, t, h₁, h₂, h₃, h₄⟩

end Novikov.SmoothCobordism.Slide.Inverse
