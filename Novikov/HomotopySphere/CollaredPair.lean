module

public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Instances.NNReal.Lemmas

@[expose] public section

noncomputable section

open Set Function Topology
open scoped unitInterval NNReal

namespace Novikov.HomotopySphere

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

def collarShift (s t : ℝ) : ℝ :=
  max 0 (s - t / 2 * max 0 ((1 - s) / (1 - t / 2)))

theorem hasHomotopyExtension_of_collar.{w} [CompactSpace A] [T2Space X] (i : C(A, X))
    (κ : A × ℝ≥0 → X) (hκ : IsOpenEmbedding κ) (hκ0 : ∀ a, κ (a, 0) = i a) :
    ∀ (Y : Type w) [TopologicalSpace Y] (f : C(X, Y)) (h : C(A × I, Y)),
      (∀ a, h (a, 0) = f (i a)) →
        ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧ ∀ a t, F (i a, t) = h (a, t) := by
  intro Y _ f h h0
  set K : Set (A × ℝ≥0) := univ ×ˢ Iic 1 with hK
  have hKc : IsCompact K := by
    refine isCompact_univ.prod ?_
    have e : (Iic (1 : ℝ≥0)) = Icc 0 1 := by
      ext s
      simp
    rw [e]
    exact isCompact_Icc
  have hden (t : I) : (0 : ℝ) < 1 - (t : ℝ) / 2 := by
    have := t.2.2
    linarith
  set lam : A × ℝ≥0 × I → A × ℝ≥0 := fun p =>
    (p.1, Real.toNNReal (collarShift p.2.1 p.2.2)) with hlam
  have hlamc : Continuous lam := by
    refine continuous_fst.prodMk (continuous_real_toNNReal.comp ?_)
    have hs : Continuous fun p : A × ℝ≥0 × I => (p.2.1 : ℝ) :=
      NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)
    have ht : Continuous fun p : A × ℝ≥0 × I => (p.2.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact continuous_const.max (hs.sub ((ht.div_const 2).mul (continuous_const.max
      ((continuous_const.sub hs).div (continuous_const.sub (ht.div_const 2))
        fun p => (hden p.2.2).ne'))))
  set inner : A × ℝ≥0 × I → Y := fun p =>
    if (p.2.1 : ℝ) ≤ (p.2.2 : ℝ) / 2 then
      h (p.1, projIcc 0 1 zero_le_one ((p.2.2 : ℝ) - 2 * p.2.1))
    else f (κ (lam p)) with hinner
  have hshift0 : ∀ s t : ℝ, 0 ≤ t → t ≤ 1 → s = t / 2 → collarShift s t = 0 := by
    intro s t ht0 ht1 hs
    have h₁ : (0 : ℝ) < 1 - t / 2 := by linarith
    rw [collarShift, hs, div_self h₁.ne', max_eq_right zero_le_one, mul_one, sub_self,
      max_self]
  have hinnerc : Continuous inner := by
    have hs : Continuous fun p : A × ℝ≥0 × I => (p.2.1 : ℝ) :=
      NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)
    have ht : Continuous fun p : A × ℝ≥0 × I => (p.2.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    refine continuous_if_le hs (ht.div_const 2) ?_ ?_ ?_
    · exact (h.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp (ht.sub (continuous_const.mul hs))))).continuousOn
    · exact (f.continuous.comp (hκ.continuous.comp hlamc)).continuousOn
    · intro p hp
      have h₁ : (p.2.2 : ℝ) - 2 * p.2.1 = 0 := by
        rw [hp]
        ring
      have h₂ : lam p = (p.1, 0) := by
        simp only [hlam, hshift0 _ _ p.2.2.2.1 p.2.2.2.2 hp, Real.toNNReal_zero]
      rw [h₁, h₂, hκ0, projIcc_left, ← h0]
      rfl
  have hshift1 : ∀ s t : ℝ, 1 ≤ s → t ≤ 1 → collarShift s t = s := by
    intro s t hs ht
    have h₁ : (0 : ℝ) < 1 - t / 2 := by linarith
    rw [collarShift, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h₁.le), mul_zero,
      sub_zero, max_eq_right (by linarith)]
  have hinner1 : ∀ (a : A) (s : ℝ≥0) (t : I), 1 ≤ s → inner (a, s, t) = f (κ (a, s)) := by
    intro a s t hs
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have h₁ : ¬ (s : ℝ) ≤ (t : ℝ) / 2 := by
      have := t.2.2
      linarith
    simp only [hinner, ite_eq_right h₁, hlam, hshift1 _ _ hs' t.2.2, Real.toNNReal_coe]
  set C₁ : Set (X × I) := Prod.fst ⁻¹' (κ '' K) with hC₁
  set C₂ : Set (X × I) := Prod.fst ⁻¹' (κ '' (univ ×ˢ Iio 1))ᶜ with hC₂
  have hC₁c : IsClosed C₁ := ((hKc.image hκ.continuous).isClosed).preimage continuous_fst
  have hC₂c : IsClosed C₂ :=
    (hκ.isOpenMap _ (isOpen_univ.prod isOpen_Iio)).isClosed_compl.preimage continuous_fst
  classical
  set F : X × I → Y := fun p =>
    if hp : p.1 ∈ κ '' K then inner ((Classical.choose hp).1, (Classical.choose hp).2, p.2)
    else f p.1 with hF
  have hFκ : ∀ q ∈ K, ∀ t : I, F (κ q, t) = inner (q.1, q.2, t) := by
    intro q hq t
    have hp : κ q ∈ κ '' K := mem_image_of_mem _ hq
    have e : Classical.choose hp = q := hκ.injective (Classical.choose_spec hp).2
    simp only [hF, dite_eq_left hp, e]
  have hF₂ : EqOn F (fun p => f p.1) C₂ := by
    intro p hp
    by_cases h₁ : p.1 ∈ κ '' K
    · obtain ⟨q, hq, e⟩ := h₁
      have h₂ : 1 ≤ q.2 := by
        refine le_of_not_gt fun h₃ => hp ⟨q, ⟨mem_univ _, h₃⟩, e⟩
      have e' : p = (κ q, p.2) := Prod.ext e.symm rfl
      conv_lhs => rw [e']
      rw [hFκ q hq, hinner1 _ _ _ h₂]
      exact congrArg f e
    · simp only [hF, dite_eq_right h₁]
  have hF₁ : ContinuousOn F C₁ := by
    have hemb : IsEmbedding (Prod.map (fun q : K => κ q.1) (id : I → I)) :=
      (hκ.isEmbedding.comp IsEmbedding.subtypeVal).prodMap IsEmbedding.id
    have hcont : Continuous (F ∘ Prod.map (fun q : K => κ q.1) (id : I → I)) := by
      have e : F ∘ Prod.map (fun q : K => κ q.1) (id : I → I) =
          fun p : K × I => inner (p.1.1.1, p.1.1.2, p.2) :=
        funext fun p => hFκ _ p.1.2 _
      rw [e]
      exact hinnerc.comp (((continuous_fst.comp continuous_subtype_val).comp continuous_fst).prodMk
        (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
          continuous_snd))
    have hrange : range (Prod.map (fun q : K => κ q.1) (id : I → I)) = C₁ := by
      rw [range_prodMap, range_id, hC₁]
      have e : range (fun q : K => κ q.1) = κ '' K := by
        ext x
        simp
      rw [e, prod_univ]
    rw [← hrange, ← image_univ]
    exact hemb.isInducing.continuousOn_image_iff.2 hcont.continuousOn
  have hcover : C₁ ∪ C₂ = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h₁ : p.1 ∈ κ '' (univ ×ˢ Iio 1)
    · exact Or.inl (image_mono (prod_mono_right Iio_subset_Iic_self) h₁)
    · exact Or.inr h₁
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcover]
    exact hF₁.union_of_isClosed
      ((f.continuous.comp continuous_fst).continuousOn.congr hF₂) hC₁c hC₂c
  refine ⟨⟨F, hFc⟩, fun x => ?_, fun a t => ?_⟩
  · change F (x, 0) = f x
    by_cases h₁ : x ∈ κ '' K
    · obtain ⟨q, hq, rfl⟩ := h₁
      rw [hFκ q hq]
      have h₂ : (q.2 : ℝ) ≤ 1 := by exact_mod_cast hq.2
      simp only [hinner]
      split_ifs with h₃
      · have h₄ : (q.2 : ℝ) = 0 := le_antisymm (by simpa using h₃) q.2.2
        have h₅ : q.2 = 0 := by exact_mod_cast h₄
        have e : q = (q.1, 0) := Prod.ext rfl h₅
        have h₆ : ((0 : I) : ℝ) - 2 * (q.2 : ℝ) = 0 := by simp [h₄]
        rw [h₆, projIcc_left]
        conv_rhs => rw [e, hκ0]
        exact h0 _
      · have h₄ : collarShift q.2 ((0 : I) : ℝ) = q.2 := by
          simp [collarShift]
        simp only [hlam, h₄, Real.toNNReal_coe]
    · simp only [hF, dite_eq_right h₁]
  · change F (i a, t) = h (a, t)
    have hq : (a, (0 : ℝ≥0)) ∈ K := ⟨mem_univ _, zero_le_one⟩
    rw [← hκ0, hFκ _ hq]
    have h₁ : ((0 : ℝ≥0) : ℝ) ≤ (t : ℝ) / 2 := by
      have := t.2.1
      simp only [NNReal.coe_zero]
      linarith
    simp only [hinner, ite_eq_left h₁, NNReal.coe_zero, mul_zero, sub_zero, projIcc_val]

theorem exists_retraction_homotopyRel.{w} {X : Type w} [TopologicalSpace X]
    {A : Type w} [TopologicalSpace A] (i : C(A, X))
    (hi : ∃ e : ContinuousMap.HomotopyEquiv A X, e.toFun = i)
    (hext : ∀ (Y : Type w) [TopologicalSpace Y] (f : C(X, Y)) (h : C(A × I, Y)),
      (∀ a, h (a, 0) = f (i a)) →
        ∃ F : C(X × I, Y), (∀ x, F (x, 0) = f x) ∧ ∀ a t, F (i a, t) = h (a, t))
    (hext' : ∀ (Y : Type w) [TopologicalSpace Y] (f : C(X × I, Y)) (h : C((A × I) × I, Y)),
      (∀ a, h (a, 0) = f (i a.1, a.2)) →
        ∃ F : C((X × I) × I, Y), (∀ x, F (x, 0) = f x) ∧ ∀ a t, F ((i a.1, a.2), t) = h (a, t)) :
    ∃ D : C(X × I, X), (∀ x, D (x, 0) = x) ∧ (∀ x, D (x, 1) ∈ range i) ∧
      ∀ a t, D (i a, t) = i a := by
  obtain ⟨e, he⟩ := hi
  set g : C(X, A) := e.invFun with hg
  have hgi : (g.comp i).Homotopic (ContinuousMap.id A) := he ▸ e.left_inv
  have hig : (i.comp g).Homotopic (ContinuousMap.id X) := he ▸ e.right_inv
  obtain ⟨H⟩ := hgi
  obtain ⟨R, hR0, hRi⟩ := hext A g ⟨fun p => H (p.2, p.1), by fun_prop⟩ fun a => by
    change H (0, a) = g (i a)
    rw [H.apply_zero]
    rfl
  set r : C(X, A) := ⟨fun x => R (x, 1), by fun_prop⟩ with hr
  have hri : ∀ a, r (i a) = a := fun a => by
    change R (i a, 1) = a
    rw [hRi]
    change H (1, a) = a
    rw [H.apply_one]
    rfl
  have hgr : g.Homotopic r := ⟨{
    toFun := fun p => R (p.2, p.1)
    continuous_toFun := by fun_prop
    map_zero_left := hR0
    map_one_left := fun _ => rfl }⟩
  have h₁ : (ContinuousMap.id X).Homotopic (i.comp r) :=
    hig.symm.trans ((ContinuousMap.Homotopic.refl i).comp hgr)
  obtain ⟨G⟩ := h₁
  set f : ℝ × X → X := fun p => G (projIcc 0 1 zero_le_one p.1, p.2) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ s ≤ (0 : ℝ), ∀ x, f (s, x) = x := fun s hs x => by
    change G (projIcc 0 1 zero_le_one s, x) = x
    rw [projIcc_of_le_left _ hs]
    exact G.apply_zero x
  have hf1 : ∀ x, f (1, x) = i (r x) := fun x => by
    change G (projIcc 0 1 zero_le_one 1, x) = i (r x)
    rw [projIcc_right]
    exact G.apply_one x
  set K : X × I → X := fun p =>
    if (p.2 : ℝ) ≤ 1 / 2 then f (2 * p.2, p.1) else f (2 - 2 * p.2, i (r p.1)) with hK
  have hKc : Continuous K := by
    refine continuous_if_le (by fun_prop) continuous_const
      (hfc.comp (by fun_prop)).continuousOn (hfc.comp (by fun_prop)).continuousOn
      fun p hp => ?_
    have h₁ : (2 : ℝ) * p.2 = 1 := by
      rw [hp]
      norm_num
    have h₂ : (2 : ℝ) - 2 * p.2 = 1 := by
      rw [h₁]
      norm_num
    rw [h₂, h₁, hf1, hf1, hri]
  set k : C((A × I) × I, X) := ⟨fun p =>
    f (min (min (2 * (p.1.2 : ℝ)) (2 - 2 * p.1.2)) (1 - p.2), i p.1.1), by
      exact hfc.comp (by fun_prop)⟩ with hk
  have hk0 : ∀ a : A × I, k (a, 0) = K (i a.1, a.2) := fun a => by
    change f (min (min (2 * (a.2 : ℝ)) (2 - 2 * a.2)) (1 - ((0 : I) : ℝ)), i a.1) = _
    have ht := a.2.2
    simp only [hK, Set.Icc.coe_zero, sub_zero]
    split_ifs with h
    · rw [min_eq_left (show 2 * (a.2 : ℝ) ≤ 2 - 2 * a.2 by linarith),
        min_eq_left (show 2 * (a.2 : ℝ) ≤ 1 by linarith)]
    · have h' := lt_of_not_ge h
      rw [min_eq_right (show 2 - 2 * (a.2 : ℝ) ≤ 2 * a.2 by linarith),
        min_eq_left (show 2 - 2 * (a.2 : ℝ) ≤ 1 by linarith), hri]
  obtain ⟨F, hF0, hFi⟩ := hext' X ⟨K, hKc⟩ k hk0
  have hFa : ∀ (a : A) (t u : I), min (min (2 * (t : ℝ)) (2 - 2 * t)) (1 - u) ≤ 0 →
      F ((i a, t), u) = i a := fun a t u h => by
    rw [hFi (a, t) u]
    exact hf0 _ h _
  set P : X × I → (X × I) × I := fun p =>
    ((p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1)),
      projIcc 0 1 zero_le_one (min (3 * (p.2 : ℝ)) (3 - 3 * p.2))) with hP
  have hPc : Continuous P := by fun_prop
  have hP0 : ∀ x, F (P (x, 0)) = x := fun x => by
    have e : P (x, 0) = ((x, 0), 0) := by
      simp only [hP, Set.Icc.coe_zero]
      norm_num [projIcc_of_le_left]
    rw [e, hF0]
    change K (x, 0) = x
    simp only [hK, Set.Icc.coe_zero]
    norm_num
    exact hf0 0 le_rfl x
  have hP1 : ∀ x, F (P (x, 1)) = i (r x) := fun x => by
    have e : P (x, 1) = ((x, 1), 0) := by
      simp only [hP, Set.Icc.coe_one]
      norm_num [projIcc_of_le_left, projIcc_of_right_le]
    rw [e, hF0]
    change K (x, 1) = i (r x)
    simp only [hK, Set.Icc.coe_one]
    norm_num
    exact hf0 0 le_rfl _
  have hPa : ∀ (a : A) (t : I), F (P (i a, t)) = i a := fun a t => by
    refine hFa a _ _ ?_
    have ht := t.2
    rcases le_or_gt (t : ℝ) (1 / 3) with h₁ | h₁
    · refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
      rw [projIcc_of_le_left _ (by linarith)]
      simp
    · rcases le_or_gt (t : ℝ) (2 / 3) with h₂ | h₂
      · refine (min_le_right _ _).trans ?_
        rw [projIcc_of_right_le _ (le_min (by linarith) (by linarith))]
        simp
      · refine (min_le_left _ _).trans ((min_le_right _ _).trans ?_)
        rw [projIcc_of_right_le _ (show (1 : ℝ) ≤ 3 * t - 1 by linarith)]
        norm_num
  refine ⟨⟨F ∘ P, F.continuous.comp hPc⟩, hP0, fun x => ?_, hPa⟩
  exact ⟨r x, (hP1 x).symm⟩

theorem exists_strongDeformationRetraction_of_collar.{w} {A X : Type w} [TopologicalSpace A]
    [TopologicalSpace X] [CompactSpace A] [T2Space X] (i : C(A, X))
    (κ : A × ℝ≥0 → X) (hκ : IsOpenEmbedding κ) (hκ0 : ∀ a, κ (a, 0) = i a)
    (hi : ∃ e : ContinuousMap.HomotopyEquiv A X, e.toFun = i) :
    ∃ D : C(X × I, X), (∀ x, D (x, 0) = x) ∧ (∀ x, D (x, 1) ∈ range i) ∧
      ∀ a t, D (i a, t) = i a := by
  refine exists_retraction_homotopyRel i hi (hasHomotopyExtension_of_collar i κ hκ hκ0) ?_
  let sw : (A × I) × ℝ≥0 ≃ₜ (A × ℝ≥0) × I :=
    (Homeomorph.prodAssoc A I ℝ≥0).trans
      (((Homeomorph.refl A).prodCongr (Homeomorph.prodComm I ℝ≥0)).trans
        (Homeomorph.prodAssoc A ℝ≥0 I).symm)
  exact hasHomotopyExtension_of_collar (A := A × I) (X := X × I)
    ⟨fun p => (i p.1, p.2), by fun_prop⟩ (Prod.map κ id ∘ sw)
    ((hκ.prodMap IsOpenEmbedding.id).comp sw.isOpenEmbedding) fun a =>
      Prod.ext (hκ0 a.1) rfl

theorem exists_homotopyEquiv_of_glued.{w} {A W₁ W₂ W : Type w} [TopologicalSpace A]
    [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W] [CompactSpace W₁]
    [CompactSpace W₂] [T2Space W] (j₁ : C(W₁, W)) (j₂ : C(W₂, W)) (hj₁ : Injective j₁)
    (i₁ : C(A, W₁)) (i₂ : C(A, W₂)) [CompactSpace A] [T2Space W₂] (hi₂ : Injective i₂)
    (hglue : ∀ x, j₁ (i₁ x) = j₂ (i₂ x)) (hcover : range j₁ ∪ range j₂ = univ)
    (hinter : ∀ a b, j₁ a = j₂ b → ∃ x, a = i₁ x ∧ b = i₂ x) (hj₂ : Injective j₂)
    (D : C(W₂ × I, W₂)) (hD0 : ∀ b, D (b, 0) = b) (hD1 : ∀ b, D (b, 1) ∈ range i₂)
    (hDA : ∀ x t, D (i₂ x, t) = i₂ x) :
    ∃ e : ContinuousMap.HomotopyEquiv W₁ W, e.toFun = j₁ := by
  set p : (W₁ × I) ⊕ (W₂ × I) → W × I := Sum.elim (Prod.map j₁ id) (Prod.map j₂ id) with hp
  have hpc : Continuous p :=
    (j₁.continuous.prodMap continuous_id).sumElim (j₂.continuous.prodMap continuous_id)
  have hps : Surjective p := fun z => by
    have h : z.1 ∈ range j₁ ∪ range j₂ := hcover ▸ mem_univ _
    rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
    exacts [⟨Sum.inl (a, z.2), Prod.ext ha rfl⟩, ⟨Sum.inr (b, z.2), Prod.ext hb rfl⟩]
  have hquot : IsQuotientMap (⟨p, hpc⟩ : C((W₁ × I) ⊕ (W₂ × I), W × I)) :=
    hpc.isClosedMap.isQuotientMap hpc hps
  set h₀ : (W₁ × I) ⊕ (W₂ × I) → W :=
    Sum.elim (fun z => j₁ z.1) fun z => j₂ (D z) with hh₀
  have h₀c : Continuous h₀ :=
    (j₁.continuous.comp continuous_fst).sumElim (j₂.continuous.comp D.continuous)
  have hmix : ∀ (a : W₁) (b : W₂) (t : I), j₁ a = j₂ b → j₁ a = j₂ (D (b, t)) := by
    intro a b t h
    obtain ⟨x, -, rfl⟩ := hinter a b h
    rw [hDA, h]
  have hwell : FactorsThrough h₀ p := by
    rintro (⟨a, t⟩ | ⟨b, t⟩) (⟨a', t'⟩ | ⟨b', t'⟩) h <;>
      obtain ⟨h₁, h₂ : t = t'⟩ := Prod.ext_iff.1 h <;> subst h₂
    · exact h₁
    · exact hmix a b' t h₁
    · exact (hmix a' b t h₁.symm).symm
    · change j₂ (D (b, t)) = j₂ (D (b', t))
      rw [hj₂ h₁]
  set H : C(W × I, W) := hquot.lift ⟨h₀, h₀c⟩ hwell with hH
  have hHp : ∀ z, H (p z) = h₀ z := fun z =>
    DFunLike.congr_fun (hquot.lift_comp ⟨h₀, h₀c⟩ hwell) z
  have hi₂e : IsClosedEmbedding i₂ := i₂.continuous.isClosedEmbedding hi₂
  choose k hk using hD1
  have hkc : Continuous k := by
    refine hi₂e.isInducing.continuous_iff.2 ?_
    have e : i₂ ∘ k = fun b => D (b, 1) := funext hk
    rw [e]
    exact D.continuous.comp (continuous_id.prodMk continuous_const)
  set p₁ : W₁ ⊕ W₂ → W := Sum.elim j₁ j₂ with hp₁
  have hp₁c : Continuous p₁ := j₁.continuous.sumElim j₂.continuous
  have hp₁s : Surjective p₁ := fun z => by
    have h : z ∈ range j₁ ∪ range j₂ := hcover ▸ mem_univ _
    rcases h with ⟨a, ha⟩ | ⟨b, hb⟩
    exacts [⟨Sum.inl a, ha⟩, ⟨Sum.inr b, hb⟩]
  have hquot₁ : IsQuotientMap (⟨p₁, hp₁c⟩ : C(W₁ ⊕ W₂, W)) :=
    hp₁c.isClosedMap.isQuotientMap hp₁c hp₁s
  set r₀ : W₁ ⊕ W₂ → W₁ := Sum.elim id fun b => i₁ (k b) with hr₀
  have r₀c : Continuous r₀ := continuous_id.sumElim (i₁.continuous.comp hkc)
  have hmix₁ : ∀ a b, j₁ a = j₂ b → a = i₁ (k b) := by
    intro a b h
    obtain ⟨x, rfl, rfl⟩ := hinter a b h
    have e : k (i₂ x) = x := hi₂ (by rw [hk, hDA])
    rw [e]
  have hwell₁ : FactorsThrough r₀ p₁ := by
    rintro (a | b) (a' | b') h
    · exact hj₁ h
    · exact hmix₁ a b' h
    · exact (hmix₁ a' b h.symm).symm
    · change i₁ (k b) = i₁ (k b')
      rw [hj₂ h]
  set r : C(W, W₁) := hquot₁.lift ⟨r₀, r₀c⟩ hwell₁ with hr
  have hrp : ∀ z, r (p₁ z) = r₀ z := fun z =>
    DFunLike.congr_fun (hquot₁.lift_comp ⟨r₀, r₀c⟩ hwell₁) z
  have hrj : r.comp j₁ = ContinuousMap.id W₁ := ContinuousMap.ext fun a => hrp (Sum.inl a)
  refine ⟨{
    toFun := j₁
    invFun := r
    left_inv := hrj ▸ ContinuousMap.Homotopic.refl _
    right_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun z => H (z.2, z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩ }, rfl⟩
  · obtain ⟨a | b, rfl⟩ := hp₁s x
    · exact hHp (Sum.inl (a, 0))
    · change H (p (Sum.inr (b, 0))) = j₂ b
      rw [hHp]
      change j₂ (D (b, 0)) = j₂ b
      rw [hD0]
  · change H (x, 1) = j₁ (r x)
    obtain ⟨a | b, rfl⟩ := hp₁s x
    · rw [hrp]
      exact hHp (Sum.inl (a, 1))
    · rw [hrp]
      change H (p (Sum.inr (b, 1))) = j₁ (i₁ (k b))
      rw [hHp]
      change j₂ (D (b, 1)) = j₁ (i₁ (k b))
      rw [hglue, hk]

end Novikov.HomotopySphere
