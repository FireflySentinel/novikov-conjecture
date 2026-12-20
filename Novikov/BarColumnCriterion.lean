module

public import Novikov.RationalBarVerticalHomology
public import Novikov.RationalSpectrumBarEvaluation
public import Novikov.ModuleBarAugmentation
public import Novikov.ModuleShortComplexHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical DirectSum Simplicial

namespace Novikov

namespace RationalSpectrumBicomplex

universe u

variable (A : RationalSpectrumBicomplex.{u})

theorem exists_boundary_of_horizontal_exact
    (hexact : ∀ n p (y : A.X n (p+1)), A.h n (n-1) p y = 0 →
      ∃ z : A.X (n+1) (p+2), A.h (n+1) n (p+1) z = y)
    (n : ℤ) (N : ℕ) (hbound : ∀ p, N ≤ p → Subsingleton (A.X n p))
    (r : A.Total n) (hr : A.differential n (n-1) r = 0) (h₀ : ∃ z : A.X (n+1) 1, A.h (n+1) n 0 z = r 0) :
    ∃ y : A.Total (n+1), y 0 = 0 ∧ A.differential (n+1) n y = r := by
  suffices H : ∀ (k m : ℕ), N ≤ m + k → ∀ r : A.Total n, A.differential n (n-1) r = 0 →
      (∀ p < m, r p = 0) → (∃ z : A.X (n+1) (m+1), A.h (n+1) n m z = r m) →
      ∃ y : A.Total (n+1), y 0 = 0 ∧ A.differential (n+1) n y = r from
    H N 0 (by omega) r hr (fun p hp => absurd hp (Nat.not_lt_zero p)) h₀
  intro k
  induction k with
  | zero =>
    intro m hm r _ hlow _
    refine ⟨0, rfl, ?_⟩
    rw [map_zero]
    refine DFinsupp.ext fun p => ?_
    rcases lt_or_ge p m with hp | hp
    · exact (hlow p hp).symm
    · have := hbound p (by omega)
      exact Subsingleton.elim _ _
  | succ k ih =>
    intro m hm r hr hlow hz
    obtain ⟨z, hz⟩ := hz
    let y₀ : A.Total (n+1) := DirectSum.lof ℚ ℕ (fun p => ↑(A.X (n+1) p)) (m+1) z
    let r' := r - A.differential (n+1) n y₀
    have hy (p : ℕ) (hp : m+1 ≠ p) : y₀ p = 0 :=
      DirectSum.of_eq_of_ne (β := fun p => ↑(A.X (n+1) p)) (m+1) p z hp.symm
    have hym : y₀ (m+1) = z := DirectSum.of_eq_same (β := fun p => ↑(A.X (n+1) p)) (m+1) z
    have hr' : A.differential n (n-1) r' = 0 := by
      change A.differential n (n-1) (r - A.differential (n+1) n y₀) = 0
      rw [map_sub, hr, A.differential_differential, sub_self]
    have hcomp (p : ℕ) : r' p = r p - (A.v (n+1) n p (y₀ p) + A.h (n+1) n p (y₀ (p+1))) := by
      rw [← A.differential_component]
      rfl
    have hlow' : ∀ p < m+1, r' p = 0 := by
      intro p hp
      rw [hcomp, hy p (by omega), map_zero, zero_add]
      by_cases hpm : p = m
      · subst p
        rw [hym, hz, sub_self]
      · rw [hy (p+1) (by omega), map_zero, sub_zero]
        exact hlow p (by omega)
    have hcyc : A.h n (n-1) m (r' (m+1)) = 0 := by
      have e := congrArg (fun x : A.Total (n-1) => x m) hr'
      change (A.differential n (n-1) r') m = 0 at e
      rw [A.differential_component, hlow' m (by omega), map_zero, zero_add] at e
      exact e
    obtain ⟨y', hy'₀, hy'⟩ := ih (m+1) (by omega) r' hr' hlow' (hexact n m _ hcyc)
    refine ⟨y₀ + y', ?_, ?_⟩
    · change y₀ 0 + y' 0 = 0
      rw [hy 0 (by omega), hy'₀, add_zero]
    · rw [map_add, hy']
      change A.differential (n+1) n y₀ + (r - A.differential (n+1) n y₀) = r
      abel

end RationalSpectrumBicomplex

universe u

variable (K : HomologicalComplex₂ (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℤ))
    {X : ChainComplex (ModuleCat.{u} ℚ) ℤ} (a : K.X 0 ⟶ X)

private def columnAugmentation (n : ℤ) : TotalColumn K n 0 →ₗ[ℚ] X.X n :=
  (a.f (n-((0:ℕ):ℤ)) ≫ eqToHom (congrArg X.X (by simp))).hom

private theorem totalAugmentation_join (ha : K.d 1 0 ≫ a = 0) (n : ℤ) (x : TotalColumns K n) :
    (rationalTotalAugmentation K a ha).f n (totalColumnJoin K n x) =
      columnAugmentation K a n (x 0) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    change _ = columnAugmentation K a n (x 0 + y 0)
    rw [map_add, map_add, hx, hy, map_add]
  | of p x =>
    rw [← DirectSum.lof_eq_of ℚ ℕ (fun p => ↑(TotalColumn K n p)) p x, totalColumnJoin_lof]
    have h := ConcreteCategory.congr_hom
      (rationalTotalAugmentationDegree_ι K a n p (n-(p:ℤ)) (by omega)) x
    change (rationalTotalAugmentation K a ha).f n (totalColumnInclusion K n p x) = _ at h
    refine h.trans ?_
    cases p with
    | zero =>
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
      rfl
    | succ p =>
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne (p+1) 0 _ (by omega), map_zero]
      rfl

private theorem eqToHom_apply_eq_zero {M N : ModuleCat.{u} ℚ} (h : M = N) (x : M)
    (hx : ConcreteCategory.hom (eqToHom h) x = 0) : x = 0 := by
  subst h
  exact hx

private theorem columnH_lift (n m : ℤ) (p : ℕ) (h : m = n-1) (y : TotalColumn K m p)
    (hy : ∃ z : (K.X (p+1)).X (m-(p:ℤ)), (K.d (p+1) p).f (m-(p:ℤ)) z = y) :
    ∃ z : TotalColumn K n (p+1), (columnBicomplex K).h n m p z = y := by
  subst h
  change ∃ z : TotalColumn K n (p+1), columnH K n (n-1) p z = y
  rw [columnH_next]
  have hq : n-((p+1:ℕ):ℤ) = n-1-(p:ℤ) := by omega
  have G : ∀ q : ℤ, q = n-1-(p:ℤ) → ∀ e : (K.X p).X q = (K.X p).X (n-1-(p:ℤ)),
      ∃ z : (K.X (p+1)).X q,
        ConcreteCategory.hom ((K.d (p+1) p).f q ≫ eqToHom e) z = y := by
    intro q hq e
    subst hq
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, by rw [eqToHom_refl, Category.comp_id, hz]⟩
  exact G _ hq _

theorem rationalTotalAugmentation_quasiIso_of_columns (ha : K.d 1 0 ≫ a = 0)
    (hsurj : ∀ q, Function.Surjective (a.f q))
    (h₀ : ∀ q (y : (K.X 0).X q), a.f q y = 0 → ∃ z : (K.X 1).X q, (K.d 1 0).f q z = y)
    (h₁ : ∀ p q (y : (K.X (p+1)).X q), (K.d (p+1) p).f q y = 0 →
      ∃ z : (K.X (p+2)).X q, (K.d (p+2) (p+1)).f q z = y)
    (q₀ : ℤ) (hbound : ∀ p q, q < q₀ → Subsingleton ((K.X p).X q)) :
    QuasiIso (rationalTotalAugmentation K a ha) := by
  have hexact (n : ℤ) (p : ℕ) (y : (columnBicomplex K).X n (p+1))
      (hy : (columnBicomplex K).h n (n-1) p y = 0) :
      ∃ z : (columnBicomplex K).X (n+1) (p+2), (columnBicomplex K).h (n+1) n (p+1) z = y := by
    change columnH K n (n-1) p y = 0 at hy
    rw [columnH_next] at hy
    exact columnH_lift K (n+1) n (p+1) (by omega) y
      (h₁ p _ y (eqToHom_apply_eq_zero _ _ hy))
  have hzero (n : ℤ) (y : (columnBicomplex K).X n 0) (hy : columnAugmentation K a n y = 0) :
      ∃ z : (columnBicomplex K).X (n+1) 1, (columnBicomplex K).h (n+1) n 0 z = y :=
    columnH_lift K (n+1) n 0 (by omega) y (h₀ _ y (eqToHom_apply_eq_zero _ _ hy))
  have haug (n : ℤ) (z : (K.total (ComplexShape.down ℤ)).X n) :
      (rationalTotalAugmentation K a ha).f n z =
        columnAugmentation K a n (totalColumnSplit K n z 0) := by
    rw [← totalAugmentation_join K a ha n, totalColumnJoin_split]
  have hlift (n : ℤ) (w : X.X n) : ∃ z : (K.total (ComplexShape.down ℤ)).X n,
      (rationalTotalAugmentation K a ha).f n z = w := by
    obtain ⟨y, hy⟩ := hsurj (n-((0:ℕ):ℤ))
      (ConcreteCategory.hom (eqToHom (congrArg X.X (show n = n-((0:ℕ):ℤ) by simp))) w)
    refine ⟨totalColumnJoin K n (DirectSum.lof ℚ ℕ (fun p => ↑(TotalColumn K n p)) 0 y), ?_⟩
    rw [totalAugmentation_join, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    change (a.f (n-((0:ℕ):ℤ)) ≫ eqToHom _) y = w
    rw [ConcreteCategory.comp_apply, hy, ← ConcreteCategory.comp_apply, eqToHom_trans,
      eqToHom_refl, ConcreteCategory.id_apply]
  have hbd (n m : ℤ) (hm : m = n+1) (r : (K.total (ComplexShape.down ℤ)).X n)
      (hr : (K.total (ComplexShape.down ℤ)).d n (n-1) r = 0)
      (he : (rationalTotalAugmentation K a ha).f n r = 0) :
      ∃ y : (K.total (ComplexShape.down ℤ)).X m,
        totalColumnSplit K m y 0 = 0 ∧ (K.total (ComplexShape.down ℤ)).d m n y = r := by
    subst hm
    let s : (columnBicomplex K).Total n := totalColumnSplit K n r
    have hs : (columnBicomplex K).differential n (n-1) s = 0 := by
      rw [columnBicomplex_total_differential]
      change totalColumnSplit K (n-1) ((K.total (ComplexShape.down ℤ)).d n (n-1)
        (totalColumnJoin K n (totalColumnSplit K n r))) = 0
      rw [totalColumnJoin_split, hr, map_zero]
    obtain ⟨y, hy0, hy⟩ := (columnBicomplex K).exists_boundary_of_horizontal_exact hexact n
      (n-q₀+1).toNat (fun p hp => hbound p (n-(p:ℤ)) (by omega)) s hs
      (hzero n _ (by rwa [haug] at he))
    have hd : ∀ (m : ℤ), m = n+1-1 → ∀ t : (columnBicomplex K).Total (n+1),
        (columnBicomplex K).differential (n+1) m t =
          totalColumnSplit K m ((K.total (ComplexShape.down ℤ)).d (n+1) m
            (totalColumnJoin K (n+1) t)) := by
      intro m hm t
      subst hm
      rw [columnBicomplex_total_differential]
      rfl
    rw [hd n (by omega)] at hy
    refine ⟨totalColumnJoin K (n+1) y, ?_, ?_⟩
    · exact (congrArg (fun t : TotalColumns K (n+1) => t 0)
        (totalColumnSplit_join K (n+1) y)).trans hy0
    · have := congrArg (totalColumnJoin K n) hy
      exact (totalColumnJoin_split K n _).symm.trans (this.trans (totalColumnJoin_split K n r))
  have hcomm (n m : ℤ) (z : (K.total (ComplexShape.down ℤ)).X n) :
      X.d n m ((rationalTotalAugmentation K a ha).f n z) =
        (rationalTotalAugmentation K a ha).f m ((K.total (ComplexShape.down ℤ)).d n m z) :=
    ConcreteCategory.congr_hom ((rationalTotalAugmentation K a ha).comm n m) z
  have hdd (i j k : ℤ) (z : (K.total (ComplexShape.down ℤ)).X i) :
      (K.total (ComplexShape.down ℤ)).d j k ((K.total (ComplexShape.down ℤ)).d i j z) = 0 :=
    ConcreteCategory.congr_hom ((K.total (ComplexShape.down ℤ)).d_comp_d i j k) z
  have key (n : ℤ) : QuasiIsoAt (rationalTotalAugmentation K a ha) n := by
    apply (quasiIsoAt_iff' (rationalTotalAugmentation K a ha) (n+1) n (n-1)
      ((ComplexShape.down ℤ).prev_eq' (by rfl))
      ((ComplexShape.down ℤ).next_eq' (by change n-1+1=n; omega))).mpr
    apply ShortComplex.quasiIso_of_cycle_lift
    · intro z₀ hz₀ hb
      let z : (K.total (ComplexShape.down ℤ)).X n := z₀
      have hz : (K.total (ComplexShape.down ℤ)).d n (n-1) z = 0 := hz₀
      change ∃ t : X.X (n+1), X.d (n+1) n t = (rationalTotalAugmentation K a ha).f n z at hb
      change ∃ t : (K.total (ComplexShape.down ℤ)).X (n+1),
        (K.total (ComplexShape.down ℤ)).d (n+1) n t = z
      obtain ⟨w, hw⟩ := hb
      obtain ⟨y, hy⟩ := hlift (n+1) w
      have hr : (K.total (ComplexShape.down ℤ)).d n (n-1)
          (z - (K.total (ComplexShape.down ℤ)).d (n+1) n y) = 0 := by
        rw [map_sub, hz, hdd, sub_self]
      have he : (rationalTotalAugmentation K a ha).f n
          (z - (K.total (ComplexShape.down ℤ)).d (n+1) n y) = 0 := by
        rw [map_sub, ← hcomm, hy, hw, sub_self]
      obtain ⟨y', -, hy'⟩ := hbd n (n+1) rfl _ hr he
      refine ⟨y' + y, ?_⟩
      rw [map_add, hy', sub_add_cancel]
    · intro w₀ hw₀
      let w : X.X n := w₀
      have hw : X.d n (n-1) w = 0 := hw₀
      change ∃ z : (K.total (ComplexShape.down ℤ)).X n,
        (K.total (ComplexShape.down ℤ)).d n (n-1) z = 0 ∧
        ∃ t : X.X (n+1), X.d (n+1) n t = w - (rationalTotalAugmentation K a ha).f n z
      obtain ⟨x, hx⟩ := hlift n w
      have he : (rationalTotalAugmentation K a ha).f (n-1)
          ((K.total (ComplexShape.down ℤ)).d n (n-1) x) = 0 := by
        rw [← hcomm, hx, hw]
      obtain ⟨y, hy0, hy⟩ := hbd (n-1) n (by omega) _ (hdd _ _ _ x) he
      have hay : (rationalTotalAugmentation K a ha).f n y = 0 := by
        rw [haug, hy0, map_zero]
      refine ⟨x - y, ?_, 0, ?_⟩
      · rw [map_sub, hy, sub_self]
      · rw [map_sub, hx, hay, sub_zero, sub_self, map_zero]
  exact (quasiIso_iff _).mpr key

section Spectrum

universe v

variable {C : Type u} [Category.{u} C] (F : C ⥤ ChainComplex (ModuleCat.{max u v} ℚ) ℤ)
    {Y : ChainComplex (ModuleCat.{max u v} ℚ) ℤ} (c : F ⟶ (Functor.const C).obj Y)

def spectrumBarEvaluatedCocone (q : ℤ) :
    spectrumBarEvaluatedDiagram.{u,v} F q ⟶ (Functor.const C).obj (Y.X q) where
  app x := (c.app x).f q
  naturality x y f := by
    have h := congrArg (fun a => a.f q) (c.naturality f)
    exact h

universe w

private theorem single_quasiIso_elements (M : ChainComplex (ModuleCat.{w} ℚ) ℕ)
    (N : ModuleCat.{w} ℚ) (f : M ⟶ (ChainComplex.single₀ _).obj N) [QuasiIso f] :
    Function.Surjective (f.f 0) ∧ (∀ y : M.X 0, f.f 0 y = 0 → ∃ z : M.X 1, M.d 1 0 z = y) ∧
      ∀ (p : ℕ) (y : M.X (p+1)), M.d (p+1) p y = 0 → ∃ z : M.X (p+2), M.d (p+2) (p+1) z = y := by
  let φ := (shortComplexFunctor' (ModuleCat.{w} ℚ) (ComplexShape.down ℕ) 1 0 0).map f
  have hφ : ShortComplex.QuasiIso φ :=
    (quasiIsoAt_iff' f 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero).mp
      inferInstance
  refine ⟨fun b => ?_, fun y hy => ?_, fun p y hy => ?_⟩
  · obtain ⟨a, -, t, ht⟩ := ShortComplex.quasiIso_cycle_lift φ b rfl
    refine ⟨a, ?_⟩
    have h0 : (((ChainComplex.single₀ _).obj N).sc' 1 0 0).f t = 0 := by
      have e : (((ChainComplex.single₀ (ModuleCat.{w} ℚ)).obj N).sc' 1 0 0).f = 0 :=
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 N 1 one_ne_zero).eq_of_src _ _
      rw [e]
      rfl
    exact (sub_eq_zero.mp (h0.symm.trans ht).symm).symm
  · have hcy : (M.sc' 1 0 0).g y = 0 := by
      change M.d 0 0 y = 0
      rw [M.shape 0 0 (by simp)]
      rfl
    have hinj := (ConcreteCategory.bijective_of_isIso (ShortComplex.homologyMap φ)).1
    have h0 : ShortComplex.cycleClass (M.sc' 1 0 0) y hcy = 0 := by
      apply hinj
      rw [ShortComplex.cycleClass_map, map_zero]
      refine (ShortComplex.cycleClass_zero_iff _ _ _).mpr ⟨0, ?_⟩
      rw [map_zero]
      exact hy.symm
    exact (ShortComplex.cycleClass_zero_iff _ _ _).mp h0
  · have he : M.ExactAt (p+1) :=
      (quasiIsoAt_iff_exactAt' f (p+1) (ChainComplex.exactAt_succ_single_obj N p)).mp inferInstance
    exact (ShortComplex.moduleCat_exact_iff _).mp
      ((M.exactAt_iff' (p+2) (p+1) p (ChainComplex.prev ℕ (p+1)) (ChainComplex.next_nat_succ p)).mp he)
      y hy

theorem rationalSpectrumBarAugmentation_quasiIso_of_columns
    (h : ∀ q, QuasiIso (moduleBarAugmentation (spectrumBarEvaluatedDiagram.{u,v} F q)
      (spectrumBarEvaluatedCocone F c q)))
    (q₀ : ℤ) (hb : ∀ (x : C) (q : ℤ), q < q₀ → Subsingleton ((F.obj x).X q)) :
    QuasiIso (rationalSpectrumBarAugmentation F c) := by
  have hcol (q : ℤ) : Function.Surjective ((rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)).f q) ∧
      (∀ y : ((rationalSpectrumBarBicomplex F).X 0).X q,
        (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)).f q y = 0 →
        ∃ z : ((rationalSpectrumBarBicomplex F).X 1).X q,
          ((rationalSpectrumBarBicomplex F).d 1 0).f q z = y) ∧
      ∀ (p : ℕ) (y : ((rationalSpectrumBarBicomplex F).X (p+1)).X q),
        ((rationalSpectrumBarBicomplex F).d (p+1) p).f q y = 0 →
        ∃ z : ((rationalSpectrumBarBicomplex F).X (p+2)).X q,
          ((rationalSpectrumBarBicomplex F).d (p+2) (p+1)).f q z = y := by
    let e := spectrumBarEvalChainIso.{u,v} F q
    let f := e.inv ≫ moduleBarAugmentation (spectrumBarEvaluatedDiagram.{u,v} F q)
      (spectrumBarEvaluatedCocone F c q)
    have : QuasiIso f := by
      have := h q
      exact quasiIso_comp _ _
    have hf : e.hom.f 0 ≫ (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)).f q =
        (moduleBarAugmentation (spectrumBarEvaluatedDiagram.{u,v} F q)
          (spectrumBarEvaluatedCocone F c q)).f 0 := by
      apply ModuleCat.hom_ext
      apply DirectSum.linearMap_ext
      intro x
      apply LinearMap.ext
      intro y
      have e₁ : e.hom.f 0 (DirectSum.lof ℚ _ _ x y) =
          (Sigma.ι (fun z : SpectrumBarIndex (C:=C) (op ⦋0⦌) => F.obj (z.obj 0)) x).f q y := by
        have e₀ : e.hom.f 0 = (spectrumBarEvalLevelIso.{u,v} F q (op ⦋0⦌)).hom := by
          change (spectrumBarEvalLevelIso.{u,v} F q (op ⦋0⦌)).hom ≫ 𝟙 _ = _
          exact Category.comp_id _
        rw [e₀]
        exact spectrumBarEvalLevelIso_lof_apply F q (op ⦋0⦌) x y
      have e₂ := ConcreteCategory.congr_hom (congrArg (fun a => a.f q)
        (Sigma.ι_comp_desc (f := fun z : SpectrumBarIndex (C:=C) (op ⦋0⦌) => F.obj (z.obj 0))
          (fun z => c.app (z.obj 0)) x)) y
      have e₃ : (moduleBarAugmentation (spectrumBarEvaluatedDiagram.{u,v} F q)
          (spectrumBarEvaluatedCocone F c q)).f 0 (DirectSum.lof ℚ _ _ x y) =
          (c.app (x.obj 0)).f q y :=
        moduleBarAugmentLinear_lof (spectrumBarEvaluatedDiagram.{u,v} F q)
          (spectrumBarEvaluatedCocone F c q) (op ⦋0⦌) x y
      change (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)).f q (e.hom.f 0 (DirectSum.lof ℚ _ _ x y)) =
        (moduleBarAugmentation (spectrumBarEvaluatedDiagram.{u,v} F q)
          (spectrumBarEvaluatedCocone F c q)).f 0 (DirectSum.lof ℚ _ _ x y)
      rw [e₁, e₃]
      exact e₂
    have hf' : f.f 0 = (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)).f q := by
      change e.inv.f 0 ≫ (moduleBarAugmentation (spectrumBarEvaluatedDiagram.{u,v} F q)
        (spectrumBarEvaluatedCocone F c q)).f 0 = _
      have hi : e.inv.f 0 ≫ e.hom.f 0 = 𝟙 _ := by
        rw [← HomologicalComplex.comp_f, e.inv_hom_id]
        rfl
      refine (congrArg (fun t => e.inv.f 0 ≫ t) hf.symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun t => t ≫ (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)).f q) hi).trans
          (Category.id_comp _))
    have H := single_quasiIso_elements _ _ f
    rw [hf'] at H
    exact H
  refine rationalTotalAugmentation_quasiIso_of_columns (rationalSpectrumBarBicomplex F)
    (rationalSpectrumBarAugmentLevel F c (op ⦋0⦌)) ?_ (fun q => (hcol q).1) (fun q => (hcol q).2.1)
    (fun p q => (hcol q).2.2 p) q₀ (fun p q hq => ?_)
  have hz : IsZero (((rationalSpectrumBarBicomplex F).X p).X q) := by
    refine IsZero.of_iso ?_ ((rationalChainEvaluation.{max u v} q).mapIso
      (rationalChainSumIso (fun x : SpectrumBarIndex (C:=C) (op ⦋p⦌) => F.obj (x.obj 0))))
    change IsZero (ModuleCat.of ℚ (⨁ x : SpectrumBarIndex (C:=C) (op ⦋p⦌), (F.obj (x.obj 0)).X q))
    have (x : SpectrumBarIndex (C:=C) (op ⦋p⦌)) : Subsingleton ((F.obj (x.obj 0)).X q) := hb _ q hq
    exact ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero hz

end Spectrum

end Novikov
