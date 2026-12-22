module

public import Novikov.WallSurgery.Odd.HandleMayerVietoris

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd

section Functoriality

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem homologyMap_map_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (x : Homology ℤ X n) :
    Homology.map ℤ (g.comp f) n x = Homology.map ℤ g n (Homology.map ℤ f n x) := by
  change (inducedMap ℤ (g.comp f)).homologyMap n x =
    (inducedMap ℤ g).homologyMap n ((inducedMap ℤ f).homologyMap n x)
  rw [inducedMap_comp, ChainMap.homologyMap_comp]
  rfl

theorem homologyMap_map_id (n : ℕ) (x : Homology ℤ X n) :
    Homology.map ℤ (ContinuousMap.id X) n x = x := by
  change (inducedMap ℤ (ContinuousMap.id X)).homologyMap n x = x
  rw [inducedMap_id, ChainMap.homologyMap_id, LinearMap.id_apply]

theorem homologyMap_zero_of_joined (f g : C(X, Y)) (h : ∀ x, Joined (f x) (g x))
    (z : Homology ℤ X 0) : Homology.map ℤ f 0 z = Homology.map ℤ g 0 z := by
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ X).exists_representative 0 z
  have key : ∀ (c : Chains ℤ X 0) (hc : c ∈ (singularComplex ℤ X).cycles 0),
      Homology.map ℤ f 0 ((singularComplex ℤ X).cycleClass c hc) =
        Homology.map ℤ g 0 ((singularComplex ℤ X).cycleClass c hc) := by
    have hall : ∀ c : (singularComplex ℤ X).M 0, c ∈ (singularComplex ℤ X).cycles 0 := fun _ =>
      Submodule.mem_top
    set q : (singularComplex ℤ X).M 0 →ₗ[ℤ] Homology ℤ X 0 :=
      ((singularComplex ℤ X).quotientMap 0).comp
        (LinearMap.codRestrict ((singularComplex ℤ X).cycles 0) LinearMap.id hall) with hq
    have hmaps : (Homology.map ℤ f 0).comp q = (Homology.map ℤ g 0).comp q := by
      refine Chains.hom_ext fun σ => ?_
      let one : C(Simplex 0, X) := σ
      set p : Homology ℤ (Simplex 0) 0 :=
        (singularComplex ℤ (Simplex 0)).cycleClass (generator (ContinuousMap.id _))
          Submodule.mem_top with hp
      have hσ : q (generator σ) = Homology.map ℤ one 0 p := by
        refine congrArg ((singularComplex ℤ X).quotientMap 0) (Subtype.ext ?_)
        change generator σ = push ℤ one 0 (generator (ContinuousMap.id _))
        rw [push_generator]
        rfl
      have hhom : (f.comp one).Homotopic (g.comp one) := by
        have : Subsingleton (Simplex 0) := ⟨fun a b => by
          have h : ∀ c : Simplex 0, c.1 0 = 1 := fun c => by
            have h := c.2.2
            rwa [Fin.sum_univ_one] at h
          refine Subtype.ext (funext fun i => ?_)
          rw [Fin.fin_one_eq_zero i, h, h]⟩
        let v : Simplex 0 := Classical.arbitrary _
        obtain ⟨γ⟩ := h (one v)
        refine ⟨{ toFun := fun a => γ a.1
                  continuous_toFun := γ.continuous.comp continuous_fst
                  map_zero_left := fun x => ?_
                  map_one_left := fun x => ?_ }⟩
        · change γ 0 = f (one x)
          rw [γ.source, Subsingleton.elim x v]
        · change γ 1 = g (one x)
          rw [γ.target, Subsingleton.elim x v]
      change Homology.map ℤ f 0 (q (generator σ)) = Homology.map ℤ g 0 (q (generator σ))
      rw [hσ, ← homologyMap_map_comp, ← homologyMap_map_comp,
        Homology.map_eq_of_homotopic ℤ hhom 0]
    intro c hc
    exact LinearMap.congr_fun hmaps c
  exact key c hc

end Functoriality

section Discrete

variable {D X Y : Type} [TopologicalSpace D] [DiscreteTopology D] [TopologicalSpace X]
  [TopologicalSpace Y]

open scoped Classical in
def discSheetChain (d : D) (n : ℕ) : Chains ℤ (D × X) n →ₗ[ℤ] Chains ℤ X n :=
  Finsupp.linearCombination ℤ fun σ : SingularSimplex (D × X) n =>
    if ∀ t, (σ t).1 = d then generator (ContinuousMap.snd.comp σ) else 0

def discSheetInclusion (d : D) : C(X, D × X) :=
  ⟨fun x => (d, x), continuous_const.prodMk continuous_id⟩

theorem sheet_const {n : ℕ} (σ : C(Simplex n, D × X)) (s t : Simplex n) : (σ s).1 = (σ t).1 :=
  (IsLocallyConstant.iff_continuous fun a => (σ a).1).2 (continuous_fst.comp σ.continuous)
    |>.apply_eq_of_preconnectedSpace s t

open scoped Classical in
omit [DiscreteTopology D] in
theorem sheetChain_generator (d : D) {n : ℕ} (σ : SingularSimplex (D × X) n) :
    discSheetChain d n (generator σ) =
      if ∀ t, (σ t).1 = d then generator (ContinuousMap.snd.comp σ) else 0 := by
  unfold discSheetChain generator
  rw [Finsupp.linearCombination_single, one_smul]

theorem sheetChain_boundary (d : D) (n : ℕ) (c : Chains ℤ (D × X) (n + 1)) :
    discSheetChain d n (boundary ℤ n c) = boundary ℤ n (discSheetChain d (n + 1) c) := by
  classical
  have h : (discSheetChain d n).comp (boundary (X := D × X) ℤ n) =
      (boundary ℤ n).comp (discSheetChain d (n + 1)) := by
    refine Chains.hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, boundary_generator, map_sum,
      sheetChain_generator]
    have hface : ∀ i : Fin (n + 2), (∀ t, ((σ.comp (facet i)) t).1 = d) ↔
        ∀ t, (σ t).1 = d := by
      intro i
      constructor
      · intro h t
        exact (sheet_const σ t _).trans (h (Classical.arbitrary _))
      · intro h t
        exact h _
    by_cases hσ : ∀ t, (σ t).1 = d
    · rw [ite_eq_left hσ, boundary_generator]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, sheetChain_generator, ite_eq_left ((hface i).2 hσ)]
      rfl
    · rw [ite_eq_right hσ, map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul, sheetChain_generator, ite_eq_right (mt (hface i).1 hσ), smul_zero]
  exact LinearMap.congr_fun h c

omit [DiscreteTopology D] in
theorem sheetChain_push (f : C(X, Y)) (d : D) (n : ℕ) (c : Chains ℤ (D × X) n) :
    discSheetChain d n (push ℤ ((ContinuousMap.id D).prodMap f) n c) =
      push ℤ f n (discSheetChain d n c) := by
  classical
  have h : (discSheetChain d n).comp (push ℤ ((ContinuousMap.id D).prodMap f) n) =
      (push ℤ f n).comp (discSheetChain d n) := by
    refine Chains.hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, sheetChain_generator,
      sheetChain_generator]
    have hiff : (∀ t, ((((ContinuousMap.id D).prodMap f).comp σ) t).1 = d) ↔ ∀ t, (σ t).1 = d :=
      Iff.rfl
    by_cases hσ : ∀ t, (σ t).1 = d
    · rw [ite_eq_left (hiff.2 hσ), ite_eq_left hσ, push_generator]
      rfl
    · rw [ite_eq_right (mt hiff.1 hσ), ite_eq_right hσ, map_zero]
  exact LinearMap.congr_fun h c

theorem exists_sum_sheetChain (n : ℕ) (c : Chains ℤ (D × X) n) :
    ∃ S : Finset D, ∀ T : Finset D, S ⊆ T →
      ∑ d ∈ T, push ℤ (discSheetInclusion (X := X) d) n (discSheetChain d n c) = c := by
  classical
  refine ⟨c.support.image fun σ : SingularSimplex (D × X) n => (σ (Classical.arbitrary _)).1,
    fun T hT => ?_⟩
  have gen : ∀ σ : SingularSimplex (D × X) n, (σ (Classical.arbitrary _)).1 ∈ T →
      ∑ d ∈ T, push ℤ (discSheetInclusion (X := X) d) n (discSheetChain d n (generator σ)) =
        generator σ := by
    intro σ hσ
    rw [Finset.sum_eq_single (σ (Classical.arbitrary _)).1]
    · rw [sheetChain_generator, ite_eq_left fun t => sheet_const σ t _, push_generator]
      refine congrArg generator (ContinuousMap.ext fun t => Prod.ext ?_ rfl)
      exact sheet_const σ _ t
    · intro d _ hd
      rw [sheetChain_generator, ite_eq_right fun h => hd (h _).symm, map_zero]
    · exact fun h => absurd hσ h
  have hc : c = ∑ σ ∈ c.support, c σ • generator σ := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (Finsupp.smul_single_one σ (c σ)).symm
  calc ∑ d ∈ T, push ℤ (discSheetInclusion (X := X) d) n (discSheetChain d n c)
      = ∑ σ ∈ c.support, c σ • ∑ d ∈ T,
          push ℤ (discSheetInclusion (X := X) d) n (discSheetChain d n (generator σ)) := by
        conv_lhs => rw [hc]
        simp only [map_sum, map_zsmul, Finset.smul_sum]
        exact Finset.sum_comm
    _ = ∑ σ ∈ c.support, c σ • generator σ :=
        Finset.sum_congr rfl fun σ hσ => by
          rw [gen σ (hT (Finset.mem_image_of_mem _ hσ))]
    _ = c := hc.symm

theorem injective_homology_prod_discrete (f : C(X, Y)) (n : ℕ)
    (h : Injective (Homology.map ℤ f n)) :
    Injective (Homology.map ℤ ((ContinuousMap.id D).prodMap f) n) := by
  change Injective ((inducedMap ℤ ((ContinuousMap.id D).prodMap f)).homologyMap n)
  refine (ChainMap.injective_iff _ n).2 fun c hc hb => ?_
  obtain ⟨b, hb⟩ := hb
  change boundary ℤ n b = push ℤ ((ContinuousMap.id D).prodMap f) n c at hb
  have hcyc : ∀ d : D, (discSheetChain d n c : (singularComplex ℤ X).M n) ∈
      (singularComplex ℤ X).cycles n := by
    intro d
    cases n with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ m =>
      rw [Complex.mem_cycles_succ] at hc
      refine (Complex.mem_cycles_succ _ _ _).2 ?_
      have h0 : boundary ℤ m c = 0 := hc
      exact (sheetChain_boundary d m c).symm.trans ((congrArg (discSheetChain d m) h0).trans
        (map_zero _))
  have hsheet : ∀ d : D, discSheetChain d n c ∈ (singularComplex ℤ X).boundaries n := by
    intro d
    refine (ChainMap.injective_iff (inducedMap ℤ f) n).1 h _ (hcyc d) ⟨discSheetChain d (n + 1) b, ?_⟩
    exact (sheetChain_boundary d n b).symm.trans ((congrArg (discSheetChain d n) hb).trans
      (sheetChain_push f d n c))
  choose a ha using hsheet
  obtain ⟨S, hS⟩ := exists_sum_sheetChain n c
  refine ⟨∑ d ∈ S, push ℤ (discSheetInclusion (X := X) d) (n + 1) (a d), ?_⟩
  change boundary ℤ n (∑ d ∈ S, push ℤ (discSheetInclusion (X := X) d) (n + 1) (a d)) = c
  refine (map_sum _ _ _).trans (Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (hS S subset_rfl))
  exact (push_boundary ℤ (discSheetInclusion (X := X) d) n (a d)).symm.trans
    (congrArg (push ℤ (discSheetInclusion (X := X) d) n) (ha d))

end Discrete

section Suspension

variable {W : Type} [TopologicalSpace W]

def offSlice (K : Set W) (m : ℕ) : Set (W × (Fin m → ℝ)) := {p | p.1 ∈ K → p.2 ≠ 0}

def sliceProj (K : Set W) (m : ℕ) : C(offSlice K m, W) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

def sliceInclusion {K K' : Set W} (h : K ⊆ K') (m : ℕ) : C(offSlice K' m, offSlice K m) :=
  ⟨fun p => ⟨p.1, fun hp => p.2 (h hp)⟩, continuous_subtype_val.subtype_mk _⟩

def halfSlice (K : Set W) (m : ℕ) (ε : ℝ) : Set (offSlice K (m + 1)) :=
  {p | 0 < ε * p.1.2 (Fin.last m) ∨ (p.1.1 ∈ K → Fin.init p.1.2 ≠ 0)}

theorem continuous_init {m : ℕ} : Continuous fun y : Fin (m + 1) → ℝ => Fin.init y :=
  continuous_pi fun i => continuous_apply i.castSucc

theorem continuous_snoc_pair {X : Type*} [TopologicalSpace X] {m : ℕ} {f : X → Fin m → ℝ}
    {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => (Fin.snoc (α := fun _ => ℝ) (f x) (g x) : Fin (m + 1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]
    exact hg
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply i).comp hf

theorem isOpen_halfSlice {K : Set W} (hK : IsClosed K) (m : ℕ) (ε : ℝ) :
    IsOpen (halfSlice K m ε) := by
  have hy : Continuous fun p : offSlice K (m + 1) => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have h₁ : IsOpen {p : offSlice K (m + 1) | 0 < ε * p.1.2 (Fin.last m)} :=
    isOpen_lt continuous_const (continuous_const.mul ((continuous_apply _).comp hy))
  have h₂ : IsOpen {p : offSlice K (m + 1) | p.1.1 ∉ K} :=
    hK.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)
  have h₃ : IsOpen {p : offSlice K (m + 1) | Fin.init p.1.2 ≠ 0} :=
    isOpen_ne.preimage (continuous_init.comp hy)
  have e : halfSlice K m ε = {p | 0 < ε * p.1.2 (Fin.last m)} ∪
      ({p | p.1.1 ∉ K} ∪ {p | Fin.init p.1.2 ≠ 0}) := by
    ext p
    exact or_congr Iff.rfl imp_iff_not_or
  rw [e]
  exact h₁.union (h₂.union h₃)

omit [TopologicalSpace W] in
theorem halfSlice_union (K : Set W) (m : ℕ) : halfSlice K m 1 ∪ halfSlice K m (-1) = univ := by
  refine eq_univ_of_forall fun p => ?_
  by_cases h : p.1.1 ∈ K → Fin.init p.1.2 ≠ 0
  · exact Or.inl (Or.inr h)
  rw [Classical.not_imp, not_not] at h
  have hl : p.1.2 (Fin.last m) ≠ 0 := by
    intro hl
    refine p.2 h.1 (funext fun i => ?_)
    refine Fin.lastCases hl (fun i => ?_) i
    exact congrFun h.2 i
  rcases lt_or_gt_of_ne hl with hl | hl
  · refine Or.inr (Or.inl ?_)
    linarith
  · refine Or.inl (Or.inl ?_)
    linarith

omit [TopologicalSpace W] in
theorem halfSlice_inter {K : Set W} {m : ℕ} (p : ↥(halfSlice K m 1 ∩ halfSlice K m (-1))) :
    p.1.1.1 ∈ K → Fin.init p.1.1.2 ≠ 0 := by
  rcases p.2.1 with h | h
  · rcases p.2.2 with h' | h'
    · exact absurd h' (by linarith)
    · exact h'
  · exact h

def halfSection (K : Set W) (m : ℕ) (ε : ℝ) (hε : ε * ε = 1) : C(W, halfSlice K m ε) :=
  ⟨fun x => ⟨⟨(x, Fin.snoc (α := fun _ => ℝ) 0 ε), fun _ h => by
      have h' := congrFun h (Fin.last m)
      dsimp only at h'
      rw [Fin.snoc_last] at h'
      change ε = 0 at h'
      rw [h', mul_zero] at hε
      exact zero_ne_one hε⟩, Or.inl (by
      dsimp only
      rw [Fin.snoc_last, hε]
      exact one_pos)⟩,
    ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _⟩

theorem halfSection_homotopic (K : Set W) (m : ℕ) (ε : ℝ) (hε : ε * ε = 1) :
    ((halfSection K m ε hε).comp ((sliceProj K (m + 1)).comp
      ⟨Subtype.val, continuous_subtype_val⟩)).Homotopic (ContinuousMap.id _) := by
  have hε0 : ε ≠ 0 := fun h => by
    rw [h, mul_zero] at hε
    exact zero_ne_one hε
  have hx : Continuous fun q : unitInterval × halfSlice K m ε => q.2.1.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have hy : Continuous fun q : unitInterval × halfSlice K m ε => q.2.1.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  have ht : Continuous fun q : unitInterval × halfSlice K m ε => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hlast : Continuous fun q : unitInterval × halfSlice K m ε => q.2.1.1.2 (Fin.last m) :=
    (continuous_apply _).comp hy
  have pos : ∀ (t : unitInterval) (p : halfSlice K m ε), ¬(p.1.1.1 ∈ K → Fin.init p.1.1.2 ≠ 0) →
      0 < ε * ((1 - (t : ℝ)) * p.1.1.2 (Fin.last m) + (t : ℝ) * ε) := by
    intro t p h
    have hp : 0 < ε * p.1.1.2 (Fin.last m) := p.2.resolve_right h
    have e : ε * ((1 - (t : ℝ)) * p.1.1.2 (Fin.last m) + (t : ℝ) * ε) =
        (1 - (t : ℝ)) * (ε * p.1.1.2 (Fin.last m)) + t := by linear_combination (t : ℝ) * hε
    rw [e]
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0, sub_zero, one_mul, add_zero]
      exact hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) hp.le) h0
  have mem₁ : ∀ (t : unitInterval) (p : halfSlice K m ε),
      (p.1.1.1, (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2)
        ((1 - (t : ℝ)) * p.1.1.2 (Fin.last m) + (t : ℝ) * ε) : Fin (m + 1) → ℝ)) ∈
          offSlice K (m + 1) := by
    intro t p hK h
    have h₁ : Fin.init p.1.1.2 = 0 := funext fun i => by
      have h' := congrFun h i.castSucc
      dsimp only at h'
      rwa [Fin.snoc_castSucc] at h'
    have h₂ := pos t p fun c => c hK h₁
    have h₃ := congrFun h (Fin.last m)
    dsimp only at h₃
    rw [Fin.snoc_last] at h₃
    change _ = (0 : ℝ) at h₃
    rw [h₃, mul_zero] at h₂
    exact lt_irrefl _ h₂
  have up₁ : ∀ (t : unitInterval) (p : halfSlice K m ε),
      (⟨_, mem₁ t p⟩ : offSlice K (m + 1)) ∈ halfSlice K m ε := by
    intro t p
    by_cases h : p.1.1.1 ∈ K → Fin.init p.1.1.2 ≠ 0
    · refine Or.inr fun hK => ?_
      change Fin.init (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2) _ : Fin (m + 1) → ℝ) ≠ 0
      rw [Fin.init_snoc]
      exact h hK
    · refine Or.inl ?_
      change 0 < ε * (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2) _ : Fin (m + 1) → ℝ) (Fin.last m)
      rw [Fin.snoc_last]
      exact pos t p h
  have mem₂ : ∀ (t : unitInterval) (p : halfSlice K m ε),
      (p.1.1.1, (Fin.snoc (α := fun _ => ℝ) ((1 - (t : ℝ)) • Fin.init p.1.1.2) ε :
        Fin (m + 1) → ℝ)) ∈ offSlice K (m + 1) := by
    intro t p _ h
    have h' := congrFun h (Fin.last m)
    dsimp only at h'
    rw [Fin.snoc_last] at h'
    exact hε0 h'
  have up₂ : ∀ (t : unitInterval) (p : halfSlice K m ε),
      (⟨_, mem₂ t p⟩ : offSlice K (m + 1)) ∈ halfSlice K m ε := by
    intro t p
    refine Or.inl ?_
    change 0 < ε * (Fin.snoc (α := fun _ => ℝ) ((1 - (t : ℝ)) • Fin.init p.1.1.2) ε :
      Fin (m + 1) → ℝ) (Fin.last m)
    rw [Fin.snoc_last, hε]
    exact one_pos
  set mid : C(halfSlice K m ε, halfSlice K m ε) :=
    ⟨fun p => ⟨⟨_, mem₁ 1 p⟩, up₁ 1 p⟩, by
      refine (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (continuous_snoc_pair (continuous_init.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))) ?_)).subtype_mk _).subtype_mk _
      exact (continuous_const.mul ((continuous_apply _).comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))).add continuous_const⟩ with hmid
  have first : (ContinuousMap.id (halfSlice K m ε)).Homotopic mid := by
    refine ⟨{ toFun := fun q => ⟨⟨_, mem₁ q.1 q.2⟩, up₁ q.1 q.2⟩
              continuous_toFun := ((hx.prodMk (continuous_snoc_pair (continuous_init.comp hy)
                (((continuous_const.sub ht).mul hlast).add
                  (ht.mul continuous_const)))).subtype_mk _).subtype_mk _
              map_zero_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
              map_one_left := fun p => rfl }⟩
    change Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2)
      ((1 - (0 : ℝ)) * p.1.1.2 (Fin.last m) + (0 : ℝ) * ε) = p.1.1.2
    rw [sub_zero, one_mul, zero_mul, add_zero, Fin.snoc_init_self]
  have second : mid.Homotopic ((halfSection K m ε hε).comp ((sliceProj K (m + 1)).comp
      ⟨Subtype.val, continuous_subtype_val⟩)) := by
    refine ⟨{ toFun := fun q => ⟨⟨_, mem₂ q.1 q.2⟩, up₂ q.1 q.2⟩
              continuous_toFun := ((hx.prodMk (continuous_snoc_pair
                ((continuous_const.sub ht).smul (continuous_init.comp hy))
                  continuous_const)).subtype_mk _).subtype_mk _
              map_zero_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
              map_one_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl ?_)) }⟩
    · change (Fin.snoc (α := fun _ => ℝ) ((1 - (0 : ℝ)) • Fin.init p.1.1.2) ε : Fin (m + 1) → ℝ) =
        Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2)
          ((1 - (1 : ℝ)) * p.1.1.2 (Fin.last m) + (1 : ℝ) * ε)
      rw [sub_zero, one_smul, sub_self, zero_mul, zero_add, one_mul]
    · change (Fin.snoc (α := fun _ => ℝ) ((1 - (1 : ℝ)) • Fin.init p.1.1.2) ε : Fin (m + 1) → ℝ) =
        Fin.snoc (α := fun _ => ℝ) 0 ε
      rw [sub_self, zero_smul]
  exact (first.trans second).symm

theorem suspension_injective {K K' : Set W} (hK : IsClosed K) (hK' : IsClosed K') (h : K ⊆ K')
    [Subsingleton (Homology ℤ W 1)]
    (h0 : ∀ z : Homology ℤ (offSlice K' 0) 0,
      Homology.map ℤ (sliceInclusion h 0) 0 z = 0 → z = 0) (m : ℕ)
    (z : Homology ℤ (offSlice K' m) m) (hp : Homology.map ℤ (sliceProj K' m) m z = 0)
    (hi : Homology.map ℤ (sliceInclusion h m) m z = 0) : z = 0 := by
  induction m with
  | zero => exact h0 z hi
  | succ m ih =>
    have maps : ∀ ε : ℝ, MapsTo (sliceInclusion h (m + 1)) (halfSlice K' m ε)
        (halfSlice K m ε) := fun ε p hq => hq.imp id fun c hK => c (h hK)
    set g : C(↥(halfSlice K' m 1 ∩ halfSlice K' m (-1)),
        ↥(halfSlice K m 1 ∩ halfSlice K m (-1))) :=
      ⟨fun p => ⟨sliceInclusion h (m + 1) p.1, maps 1 p.2.1, maps (-1) p.2.2⟩,
        ((sliceInclusion h (m + 1)).continuous.comp continuous_subtype_val).subtype_mk _⟩ with hg
    obtain ⟨w, hwl, -, hwg, hw0⟩ := mayerVietoris_descent _ _ _ _
      (isOpen_halfSlice hK' m 1) (isOpen_halfSlice hK' m (-1)) (halfSlice_union K' m)
      (isOpen_halfSlice hK m 1) (isOpen_halfSlice hK m (-1)) (halfSlice_union K m)
      (sliceInclusion h (m + 1)) (maps 1) (maps (-1)) g (fun _ => rfl) m z hi
    have down : ∀ (L : Set W), Continuous fun p : ↥(halfSlice L m 1 ∩ halfSlice L m (-1)) =>
        (p.1.1.1, Fin.init p.1.1.2) := fun L =>
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
        (continuous_init.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val)))
    set e : ∀ L : Set W, C(↥(halfSlice L m 1 ∩ halfSlice L m (-1)), offSlice L m) := fun L =>
      ⟨fun p => ⟨(p.1.1.1, Fin.init p.1.1.2), halfSlice_inter p⟩, (down L).subtype_mk _⟩ with he
    have off : ∀ (q : offSlice K' m),
        (q.1.1, (Fin.snoc (α := fun _ => ℝ) q.1.2 0 : Fin (m + 1) → ℝ)) ∈
          offSlice K' (m + 1) := by
      intro q hq hz
      refine q.2 hq (funext fun i => ?_)
      have h' := congrFun hz i.castSucc
      dsimp only at h'
      rwa [Fin.snoc_castSucc] at h'
    have both : ∀ (q : offSlice K' m) (ε : ℝ),
        (⟨_, off q⟩ : offSlice K' (m + 1)) ∈ halfSlice K' m ε := by
      intro q ε
      refine Or.inr fun hq => ?_
      change Fin.init (Fin.snoc (α := fun _ => ℝ) q.1.2 0 : Fin (m + 1) → ℝ) ≠ 0
      rw [Fin.init_snoc]
      exact q.2 hq
    set j : C(offSlice K' m, ↥(halfSlice K' m 1 ∩ halfSlice K' m (-1))) :=
      ⟨fun q => ⟨⟨_, off q⟩, both q 1, both q (-1)⟩, by
        refine (((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_snoc_pair (continuous_snd.comp continuous_subtype_val)
            continuous_const)).subtype_mk _).subtype_mk _⟩ with hj
    have hw : w = 0 := by
      have h₁ : Homology.map ℤ (e K') m w = 0 := by
        refine ih _ ?_ ?_
        · have c : (sliceProj K' m).comp (e K') =
              (sliceProj K' (m + 1)).comp ((⟨Subtype.val, continuous_subtype_val⟩ :
                C(halfSlice K' m 1, offSlice K' (m + 1))).comp
                  (handleCoverInterInclusionLeft _ _)) := rfl
          rw [← homologyMap_map_comp, c, homologyMap_map_comp, homologyMap_map_comp, hwl,
            map_zero, map_zero]
        · have c : (sliceInclusion h m).comp (e K') = (e K).comp g := rfl
          rw [← homologyMap_map_comp, c, homologyMap_map_comp, hwg, map_zero]
      have h₂ : (j.comp (e K')).Homotopic (ContinuousMap.id _) := by
        have mem : ∀ (t : unitInterval) (p : ↥(halfSlice K' m 1 ∩ halfSlice K' m (-1))),
            (p.1.1.1, (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2)
              ((t : ℝ) * p.1.1.2 (Fin.last m)) : Fin (m + 1) → ℝ)) ∈ offSlice K' (m + 1) := by
          intro t p hq hz
          refine halfSlice_inter p hq (funext fun i => ?_)
          have h' := congrFun hz i.castSucc
          dsimp only at h'
          rwa [Fin.snoc_castSucc] at h'
        have half : ∀ (t : unitInterval) (p : ↥(halfSlice K' m 1 ∩ halfSlice K' m (-1))) (ε : ℝ),
            (⟨_, mem t p⟩ : offSlice K' (m + 1)) ∈ halfSlice K' m ε := by
          intro t p ε
          refine Or.inr fun hq => ?_
          change Fin.init (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2) _ : Fin (m + 1) → ℝ) ≠ 0
          rw [Fin.init_snoc]
          exact halfSlice_inter p hq
        have hx : Continuous fun q : unitInterval ×
            ↥(halfSlice K' m 1 ∩ halfSlice K' m (-1)) => q.2.1.1.1 :=
          continuous_fst.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_snd))
        have hy : Continuous fun q : unitInterval ×
            ↥(halfSlice K' m 1 ∩ halfSlice K' m (-1)) => q.2.1.1.2 :=
          continuous_snd.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_snd))
        refine ⟨{ toFun := fun q => ⟨⟨_, mem q.1 q.2⟩, half q.1 q.2 1, half q.1 q.2 (-1)⟩
                  continuous_toFun := ((hx.prodMk (continuous_snoc_pair (continuous_init.comp hy)
                    ((continuous_subtype_val.comp continuous_fst).mul
                      ((continuous_apply _).comp hy)))).subtype_mk _).subtype_mk _
                  map_zero_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
                  map_one_left := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl ?_)) }⟩
        · change (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2)
            ((0 : ℝ) * p.1.1.2 (Fin.last m)) : Fin (m + 1) → ℝ) =
              Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2) 0
          rw [zero_mul]
        · change (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1.1.2)
            ((1 : ℝ) * p.1.1.2 (Fin.last m)) : Fin (m + 1) → ℝ) = p.1.1.2
          rw [one_mul, Fin.snoc_init_self]
      have h₃ := Homology.map_eq_of_homotopic ℤ h₂ m
      have h₄ := LinearMap.congr_fun h₃ w
      rwa [homologyMap_map_comp, h₁, map_zero, homologyMap_map_id, eq_comm] at h₄
    obtain ⟨a, b, hz⟩ := hw0 hw
    have one : (1 : ℝ) * 1 = 1 := one_mul 1
    have neg : (-1 : ℝ) * -1 = 1 := by norm_num
    set sp : C(W, offSlice K' (m + 1)) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(halfSlice K' m 1, _)).comp
        (halfSection K' m 1 one) with hsp
    set sm : C(W, offSlice K' (m + 1)) :=
      (⟨Subtype.val, continuous_subtype_val⟩ : C(halfSlice K' m (-1), _)).comp
        (halfSection K' m (-1) neg) with hsm
    have collapse : ∀ (ε : ℝ) (hε : ε * ε = 1) (c : Homology ℤ (halfSlice K' m ε) (m + 1)),
        Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ :
          C(halfSlice K' m ε, offSlice K' (m + 1))) (m + 1) c =
        Homology.map ℤ ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(halfSlice K' m ε, offSlice K' (m + 1))).comp (halfSection K' m ε hε)) (m + 1)
            (Homology.map ℤ ((sliceProj K' (m + 1)).comp
              ⟨Subtype.val, continuous_subtype_val⟩) (m + 1) c) := by
      intro ε hε c
      have h' := LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ
        (halfSection_homotopic K' m ε hε) (m + 1)) c
      rw [homologyMap_map_comp, homologyMap_map_id] at h'
      rw [homologyMap_map_comp, h']
    rw [collapse 1 one a, collapse (-1) neg b] at hz
    set a₀ := Homology.map ℤ ((sliceProj K' (m + 1)).comp
      ⟨Subtype.val, continuous_subtype_val⟩) (m + 1) a with ha₀
    set b₀ := Homology.map ℤ ((sliceProj K' (m + 1)).comp
      ⟨Subtype.val, continuous_subtype_val⟩) (m + 1) b with hb₀
    change z = Homology.map ℤ sp (m + 1) a₀ + Homology.map ℤ sm (m + 1) b₀ at hz
    have hsum : a₀ + b₀ = 0 := by
      have cp : ∀ c : Homology ℤ W (m + 1),
          Homology.map ℤ (sliceProj K' (m + 1)) (m + 1) (Homology.map ℤ sp (m + 1) c) = c :=
        fun c => by
          rw [← homologyMap_map_comp,
            show (sliceProj K' (m + 1)).comp sp = ContinuousMap.id W from rfl, homologyMap_map_id]
      have cm : ∀ c : Homology ℤ W (m + 1),
          Homology.map ℤ (sliceProj K' (m + 1)) (m + 1) (Homology.map ℤ sm (m + 1) c) = c :=
        fun c => by
          rw [← homologyMap_map_comp,
            show (sliceProj K' (m + 1)).comp sm = ContinuousMap.id W from rfl, homologyMap_map_id]
      have h' := congrArg (Homology.map ℤ (sliceProj K' (m + 1)) (m + 1)) hz
      rw [hp, map_add, cp, cm] at h'
      exact h'.symm
    cases m with
    | zero =>
      have e₁ : a₀ = 0 := Subsingleton.elim _ _
      have e₂ : b₀ = 0 := Subsingleton.elim _ _
      rw [hz, e₁, e₂, map_zero, map_zero, add_zero]
    | succ n =>
      have hom : sm.Homotopic sp := by
        set y : unitInterval → Fin (n + 1 + 1) → ℝ := fun t =>
          Fin.snoc (α := fun _ => ℝ) ((1 - |2 * (t : ℝ) - 1|) • Pi.single 0 1) (2 * (t : ℝ) - 1)
          with hy
        have hy0 : ∀ t, y t ≠ 0 := by
          intro t hz
          have h₁ := congrFun hz (Fin.last (n + 1))
          rw [hy] at h₁
          simp only [Fin.snoc_last, Pi.zero_apply] at h₁
          have h₂ := congrFun hz (Fin.castSucc 0)
          rw [hy] at h₂
          simp only [Fin.snoc_castSucc, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
            Pi.zero_apply] at h₂
          rw [h₁, abs_zero, sub_zero] at h₂
          exact one_ne_zero h₂
        have hyc : Continuous y := by
          have ht : Continuous fun t : unitInterval => 2 * (t : ℝ) - 1 :=
            (continuous_const.mul continuous_subtype_val).sub continuous_const
          exact continuous_snoc_pair ((continuous_const.sub ht.abs).smul continuous_const) ht
        refine ⟨{ toFun := fun q => ⟨(q.2, y q.1), fun _ => hy0 q.1⟩
                  continuous_toFun := (continuous_snd.prodMk
                    (hyc.comp continuous_fst)).subtype_mk _
                  map_zero_left := fun x => Subtype.ext (Prod.ext rfl ?_)
                  map_one_left := fun x => Subtype.ext (Prod.ext rfl ?_) }⟩
        · change y 0 = Fin.snoc (α := fun _ => ℝ) 0 (-1)
          simp only [hy, Set.Icc.coe_zero, mul_zero, zero_sub, abs_neg, abs_one, sub_self,
            zero_smul]
        · change y 1 = Fin.snoc (α := fun _ => ℝ) 0 1
          have e : (2 : ℝ) * 1 - 1 = 1 := by norm_num
          simp only [hy, Set.Icc.coe_one, e, abs_one, sub_self, zero_smul]
      rw [hz, Homology.map_eq_of_homotopic ℤ hom, ← map_add, hsum, map_zero]

end Suspension

end Novikov.WallSurgery.Odd
