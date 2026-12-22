module

public import Novikov.WallSurgery.Normal.BelowMiddle.Homotopy
public import Novikov.WallSurgery.Normal.OpenCover

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open SmoothCobordism (HandleSphere)

theorem isConnectedMap_of_retraction {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (j : C(X, Y)) (p : C(Y, X)) (hp : ∀ x, p (j x) = x)
    (H : (j.comp p).HomotopyRel (ContinuousMap.id Y) (range j)) (k : ℕ) : IsConnectedMap k j := by
  intro n _ α
  have bd (z : HandleSphere n) : α.disc (sphereToBall z) = j (α.sphere z) := α.disc_sphere z
  refine ⟨p.comp α.disc, fun z => (congrArg p (bd z)).trans (hp _), ⟨⟨⟨⟨fun w =>
    H (w.1, α.disc w.2), H.continuous.comp (continuous_fst.prodMk (α.disc.continuous.comp continuous_snd))⟩,
    fun x => H.apply_zero _, fun x => H.apply_one _⟩, fun t x hx => ?_⟩⟩⟩
  obtain ⟨z, rfl⟩ := hx
  change H (t, α.disc (sphereToBall z)) = j (p (α.disc (sphereToBall z)))
  exact H.eq_fst t ⟨α.sphere z, (bd z).symm⟩

theorem isConnectedMap_of_fibrewise {Y : Type u} {X : Type v} [TopologicalSpace Y]
    [TopologicalSpace X] (p : C(Y, X)) (s : C(X, Y)) (hp : ∀ x, p (s x) = x)
    (H : (s.comp p).Homotopy (ContinuousMap.id Y)) (hH : ∀ t y, p (H (t, y)) = p y) (k : ℕ) :
    IsConnectedMap k p := by
  intro n _ α
  have bd (z : HandleSphere n) : α.disc (sphereToBall z) = p (α.sphere z) := α.disc_sphere z
  obtain ⟨D, hD0, hD⟩ := exists_disc_homotopy (s.comp α.disc)
    ⟨fun w => H (w.1, α.sphere w.2),
      H.continuous.comp (continuous_fst.prodMk (α.sphere.continuous.comp continuous_snd))⟩
    fun z => (H.apply_zero _).trans (congrArg s (bd z).symm)
  refine ⟨D.comp ⟨fun x => (1, x), by fun_prop⟩, fun z => (hD 1 z).trans (H.apply_one _),
    ContinuousMap.HomotopicRel.symm ⟨⟨⟨p.comp D, fun x => ?_, fun x => rfl⟩, fun t x hx => ?_⟩⟩⟩
  · change p (D (0, x)) = α.disc x
    rw [hD0]
    exact hp _
  · obtain ⟨z, rfl⟩ := hx
    change p (D (t, sphereToBall z)) = α.disc (sphereToBall z)
    rw [hD, bd]
    exact hH _ _

theorem isConnectedMap_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (k : ℕ) :
    IsConnectedMap k (ContinuousMap.mk e e.continuous) := by
  intro n _ α
  have bd (z : HandleSphere n) : α.disc (sphereToBall z) = e (α.sphere z) := α.disc_sphere z
  refine ⟨(ContinuousMap.mk e.symm e.symm.continuous).comp α.disc, fun z => ?_, ?_⟩
  · change e.symm (α.disc (sphereToBall z)) = α.sphere z
    rw [bd, e.symm_apply_apply]
  · have h : (ContinuousMap.mk e e.continuous).comp
        ((ContinuousMap.mk e.symm e.symm.continuous).comp α.disc) = α.disc :=
      ContinuousMap.ext fun x => e.apply_symm_apply _
    rw [h]
    exact ContinuousMap.HomotopicRel.refl _

theorem isConnectedMap_val_of_union {X : Type u} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) (h : P ∪ Q = univ) (k : ℕ)
    (c : IsConnectedMap k (⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
      C((P ∩ Q : Set X), Q))) :
    IsConnectedMap k (⟨Subtype.val, continuous_subtype_val⟩ : C(P, X)) := by
  let φ₁ : (univ : Set P) ≃ₜ P := Homeomorph.Set.univ P
  let φ₁₂ : ((univ : Set P) ∩ Subtype.val ⁻¹' Q : Set P) ≃ₜ (P ∩ Q : Set X) :=
    { toFun := fun w => ⟨w.1.1, w.1.2, w.2.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, mem_univ _, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let e : (Subtype.val ⁻¹' Q : Set P) ≃ₜ (P ∩ Q : Set X) :=
    { toFun := fun w => ⟨w.1.1, w.1.2, w.2⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact isConnectedMap_of_openCover ⟨Subtype.val, continuous_subtype_val⟩ (V₁ := univ)
    (V₂ := Subtype.val ⁻¹' Q) (W₁ := P) (W₂ := Q) isOpen_univ (hQ.preimage continuous_subtype_val)
    hP hQ (univ_union _) h k (ContinuousMap.mk φ₁ φ₁.continuous)
    ((⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
      C((P ∩ Q : Set X), Q)).comp (ContinuousMap.mk e e.continuous))
    (ContinuousMap.mk φ₁₂ φ₁₂.continuous) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (isConnectedMap_homeomorph φ₁ k) (isConnectedMap_comp (isConnectedMap_homeomorph e k) c)
    (isConnectedMap_homeomorph φ₁₂ k)

section Cylinder

variable {N Z W : Type u} [TopologicalSpace N] [TopologicalSpace Z] [TopologicalSpace W]
  (j : C(N, Z)) (l : C(N, W))

inductive CylinderRel : Z ⊕ (N × I) ⊕ W → Z ⊕ (N × I) ⊕ W → Prop
  | left (n : N) : CylinderRel (.inl (j n)) (.inr (.inl (n, 0)))
  | right (n : N) : CylinderRel (.inr (.inl (n, 1))) (.inr (.inr (l n)))

def DoubleCylinder : Type u := Quot (CylinderRel j l)

instance : TopologicalSpace (DoubleCylinder j l) :=
  inferInstanceAs (TopologicalSpace (Quot (CylinderRel j l)))

def cylinderMk : C(Z ⊕ (N × I) ⊕ W, DoubleCylinder j l) := ⟨Quot.mk _, continuous_quot_mk⟩

theorem isQuotientMap_cylinderMk : IsQuotientMap (cylinderMk j l) := isQuotientMap_quot_mk

def cylinderLeft : C(Z, DoubleCylinder j l) :=
  (cylinderMk j l).comp ⟨Sum.inl, continuous_inl⟩

def cylinderMid : C(N × I, DoubleCylinder j l) :=
  (cylinderMk j l).comp ⟨fun p => .inr (.inl p), continuous_inr.comp continuous_inl⟩

def cylinderRight : C(W, DoubleCylinder j l) :=
  (cylinderMk j l).comp ⟨fun w => .inr (.inr w), continuous_inr.comp continuous_inr⟩

theorem cylinderMid_zero (n : N) : cylinderMid j l (n, 0) = cylinderLeft j l (j n) :=
  (Quot.sound (CylinderRel.left n)).symm

theorem cylinderMid_one (n : N) : cylinderMid j l (n, 1) = cylinderRight j l (l n) :=
  Quot.sound (CylinderRel.right n)

def cylinderLift {X : Type*} (f : Z → X) (g : W → X) (F : N × I → X)
    (h₀ : ∀ n, f (j n) = F (n, 0)) (h₁ : ∀ n, F (n, 1) = g (l n)) : DoubleCylinder j l → X :=
  Quot.lift (Sum.elim f (Sum.elim F g)) fun a b r => by
    cases r with
    | left n => exact h₀ n
    | right n => exact h₁ n

theorem continuous_cylinderLift {X : Type*} [TopologicalSpace X] {f : Z → X} {g : W → X}
    {F : N × I → X} (hf : Continuous f) (hg : Continuous g) (hF : Continuous F)
    (h₀ : ∀ n, f (j n) = F (n, 0)) (h₁ : ∀ n, F (n, 1) = g (l n)) :
    Continuous (cylinderLift j l f g F h₀ h₁) :=
  (isQuotientMap_cylinderMk j l).continuous_iff.2 (hf.sumElim (hF.sumElim hg))

def cylinderHeight : C(DoubleCylinder j l, ℝ) :=
  ⟨cylinderLift j l (fun _ => 0) (fun _ => 1) (fun p => (p.2 : ℝ)) (fun _ => rfl) fun _ => rfl,
    continuous_cylinderLift j l continuous_const continuous_const
      (continuous_subtype_val.comp continuous_snd) _ _⟩

def cylinderSqueeze (ρ : C(I × I, I)) (h₀ : ∀ s, ρ (s, 0) = 0) (h₁ : ∀ s, ρ (s, 1) = 1) :
    C(I × DoubleCylinder j l, DoubleCylinder j l) :=
  ⟨fun w => cylinderLift j l (cylinderLeft j l) (cylinderRight j l)
      (fun p => cylinderMid j l (p.1, ρ (w.1, p.2)))
      (fun n => by rw [h₀, cylinderMid_zero]) (fun n => by rw [h₁, cylinderMid_one]) w.2, by
    refine (isQuotientMap_cylinderMk j l).continuous_lift_prod_right ?_
    let e : I × (Z ⊕ (N × I) ⊕ W) ≃ₜ (I × Z) ⊕ (I × (N × I)) ⊕ (I × W) :=
      Homeomorph.prodSumDistrib.trans
        ((Homeomorph.refl _).sumCongr Homeomorph.prodSumDistrib)
    let G : (I × Z) ⊕ (I × (N × I)) ⊕ (I × W) → DoubleCylinder j l :=
      Sum.elim (fun p => cylinderLeft j l p.2)
        (Sum.elim (fun p => cylinderMid j l (p.2.1, ρ (p.1, p.2.2)))
          fun p => cylinderRight j l p.2)
    have hG : Continuous G :=
      ((cylinderLeft j l).continuous.comp continuous_snd).sumElim
        (((cylinderMid j l).continuous.comp (by fun_prop)).sumElim
          ((cylinderRight j l).continuous.comp continuous_snd))
    refine (hG.comp e.continuous).congr fun w => ?_
    obtain ⟨s, z | p | y⟩ := w <;> rfl⟩

theorem isEmbedding_cylinderLeft : IsEmbedding (cylinderLeft j l) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (cylinderLeft j l).continuous)
    fun O hO => ?_⟩, fun a b h => ?_⟩
  · let G : DoubleCylinder j l → Prop := cylinderLift j l (fun z => z ∈ O) (fun _ => False)
      (fun p => j p.1 ∈ O ∧ (p.2 : ℝ) < 1 / 2) (fun n => by norm_num) fun n => by norm_num
    refine isOpen_induced_iff.2 ⟨{x | G x}, (isQuotientMap_cylinderMk j l).isOpen_preimage.1 ?_,
      rfl⟩
    refine isOpen_sum_iff.2 ⟨hO, isOpen_sum_iff.2 ⟨?_, isOpen_empty⟩⟩
    exact (hO.preimage (j.continuous.comp continuous_fst)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  · classical
    let G : DoubleCylinder j l → Set Z := cylinderLift j l (fun z => {z}) (fun _ => ∅)
      (fun p => if p.2 = 0 then {j p.1} else ∅) (fun n => (ite_eq_left rfl).symm)
      fun n => ite_eq_right one_ne_zero
    exact singleton_injective (congrArg G h)

theorem isEmbedding_cylinderRight : IsEmbedding (cylinderRight j l) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (cylinderRight j l).continuous)
    fun O hO => ?_⟩, fun a b h => ?_⟩
  · let G : DoubleCylinder j l → Prop := cylinderLift j l (fun _ => False) (fun w => w ∈ O)
      (fun p => l p.1 ∈ O ∧ 1 / 2 < (p.2 : ℝ)) (fun n => by norm_num) fun n => by norm_num
    refine isOpen_induced_iff.2 ⟨{x | G x}, (isQuotientMap_cylinderMk j l).isOpen_preimage.1 ?_,
      rfl⟩
    refine isOpen_sum_iff.2 ⟨isOpen_empty, isOpen_sum_iff.2 ⟨?_, hO⟩⟩
    exact (hO.preimage (l.continuous.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  · classical
    let G : DoubleCylinder j l → Set W := cylinderLift j l (fun _ => ∅) (fun w => {w})
      (fun p => if p.2 = 1 then {l p.1} else ∅) (fun n => (ite_eq_right zero_ne_one).symm)
      fun n => ite_eq_left rfl
    exact singleton_injective (congrArg G h)

abbrev cylinderInterval : Set I := {t | 1 / 3 < (t : ℝ) ∧ (t : ℝ) < 2 / 3}

theorem isOpenEmbedding_cylinderMid :
    IsOpenEmbedding fun p : N × cylinderInterval => cylinderMid j l (p.1, p.2.1) := by
  classical
  let G : DoubleCylinder j l → Option (N × I) := cylinderLift j l (fun _ => none) (fun _ => none)
    (fun p => if p.2 = 0 ∨ p.2 = 1 then none else some p) (fun n => (ite_eq_left (Or.inl rfl)).symm)
    fun n => ite_eq_left (Or.inr rfl)
  have ne (t : cylinderInterval) : ¬(t.1 = 0 ∨ t.1 = 1) := by
    rintro (h | h)
    · have := t.2.1
      rw [h, Set.Icc.coe_zero] at this
      norm_num at this
    · have := t.2.2
      rw [h, Set.Icc.coe_one] at this
      norm_num at this
  have hG (p : N × cylinderInterval) : G (cylinderMid j l (p.1, p.2.1)) = some (p.1, p.2.1) :=
    ite_eq_right (ne p.2)
  have hJ : IsOpen cylinderInterval :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((cylinderMid j l).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun p p' h => ?_) fun O hO => ?_
  · have e := (hG p).symm.trans ((congrArg G h).trans (hG p'))
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Option.some.inj e)
    exact Prod.ext h₁ (Subtype.ext h₂)
  · refine (isQuotientMap_cylinderMk j l).isOpen_preimage.1 ?_
    have hm : IsOpenEmbedding (Prod.map id Subtype.val : N × cylinderInterval → N × I) :=
      IsOpenEmbedding.id.prodMap hJ.isOpenEmbedding_subtypeVal
    have e : cylinderMk j l ⁻¹'
        ((fun p : N × cylinderInterval => cylinderMid j l (p.1, p.2.1)) '' O) =
        (fun q => Sum.inr (Sum.inl q)) '' (Prod.map id Subtype.val '' O) := by
      ext x
      constructor
      · rintro ⟨p, hp, h⟩
        have e := (congrArg G h).symm.trans (hG p)
        rcases x with z | q | y
        · cases (show (none : Option (N × I)) = some (p.1, p.2.1) from e)
        · change (if q.2 = 0 ∨ q.2 = 1 then none else some q) = some (p.1, p.2.1) at e
          split at e
          · exact absurd e (by simp)
          exact ⟨q, ⟨p, hp, (Option.some.inj e).symm⟩, rfl⟩
        · cases (show (none : Option (N × I)) = some (p.1, p.2.1) from e)
      · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [e]
    exact (IsOpenEmbedding.inr.comp IsOpenEmbedding.inl).isOpenMap _ (hm.isOpenMap _ hO)

end Cylinder

theorem exists_doubleMappingCylinder {N Z W : Type u} [TopologicalSpace N] [TopologicalSpace Z]
    [TopologicalSpace W] (j : C(N, Z)) (l : C(N, W)) :
    ∃ (D : Type u) (_ : TopologicalSpace D) (a : C(Z, D)) (b : C(W, D))
      (H : (a.comp j).Homotopy (b.comp l)),
      (∀ {X : Type v} [TopologicalSpace X] (f : C(Z, X)) (g : C(W, X)), f.comp j = g.comp l →
        ∃ Φ : C(D, X), Φ.comp a = f ∧ Φ.comp b = g ∧ ∀ (t : I) (n : N), Φ (H (t, n)) = f (j n)) ∧
      (∀ q, IsConnectedBelowMap q l → IsConnectedBelowMap q a) ∧
      ∀ q, IsConnectedMap q j → IsConnectedMap q b := by
  let a := cylinderLeft j l
  let b := cylinderRight j l
  let m := cylinderMid j l
  let ht := cylinderHeight j l
  let H : (a.comp j).Homotopy (b.comp l) :=
    { toFun := fun w => m (w.2, w.1)
      continuous_toFun := m.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun n => cylinderMid_zero j l n
      map_one_left := fun n => cylinderMid_one j l n }
  refine ⟨DoubleCylinder j l, inferInstance, a, b, H, fun f g h => ?_, ?_⟩
  · have hfg (n : N) : f (j n) = g (l n) := DFunLike.congr_fun h n
    exact ⟨⟨cylinderLift j l f g (fun p => f (j p.1)) (fun _ => rfl) hfg,
      continuous_cylinderLift j l f.continuous g.continuous
        (f.continuous.comp (j.continuous.comp continuous_fst)) _ _⟩,
      rfl, rfl, fun _ _ => rfl⟩
  let P : Set (DoubleCylinder j l) := {x | ht x < 2 / 3}
  let Q : Set (DoubleCylinder j l) := {x | 1 / 3 < ht x}
  have hP : IsOpen P := isOpen_lt ht.continuous continuous_const
  have hQ : IsOpen Q := isOpen_lt continuous_const ht.continuous
  have hPQ : P ∪ Q = univ := eq_univ_of_forall fun x => by
    rcases lt_or_ge (ht x) (2 / 3) with h | h
    · exact Or.inl h
    · exact Or.inr (show 1 / 3 < ht x by linarith)
  let ρ₁ : C(I × I, I) :=
    ⟨fun w => clampI ((1 - (w.1 : ℝ)) * (w.2 : ℝ) + (w.1 : ℝ) * max 0 (3 * (w.2 : ℝ) - 2)),
      clampI.continuous.comp (by fun_prop)⟩
  let ρ₂ : C(I × I, I) :=
    ⟨fun w => clampI ((1 - (w.1 : ℝ)) * (w.2 : ℝ) + (w.1 : ℝ) * min 1 (3 * (w.2 : ℝ))),
      clampI.continuous.comp (by fun_prop)⟩
  have ρ₁0 (s : I) : ρ₁ (s, 0) = 0 := clampI_zero (by
    change (1 - (s : ℝ)) * ((0 : I) : ℝ) + s * max 0 (3 * ((0 : I) : ℝ) - 2) = 0
    norm_num)
  have ρ₁1 (s : I) : ρ₁ (s, 1) = 1 := clampI_one (by
    change (1 - (s : ℝ)) * ((1 : I) : ℝ) + s * max 0 (3 * ((1 : I) : ℝ) - 2) = 1
    norm_num)
  have ρ₂0 (s : I) : ρ₂ (s, 0) = 0 := clampI_zero (by
    change (1 - (s : ℝ)) * ((0 : I) : ℝ) + s * min 1 (3 * ((0 : I) : ℝ)) = 0
    norm_num)
  have ρ₂1 (s : I) : ρ₂ (s, 1) = 1 := clampI_one (by
    change (1 - (s : ℝ)) * ((1 : I) : ℝ) + s * min 1 (3 * ((1 : I) : ℝ)) = 1
    norm_num)
  let F₁ := cylinderSqueeze j l ρ₁ ρ₁0 ρ₁1
  let F₂ := cylinderSqueeze j l ρ₂ ρ₂0 ρ₂1
  have mid₁ (s t : I) (ht : (t : ℝ) < 2 / 3) : (ρ₁ (s, t) : ℝ) = (1 - (s : ℝ)) * t := by
    have h : max 0 (3 * (t : ℝ) - 2) = 0 := max_eq_left (by linarith)
    have e : (1 - (s : ℝ)) * t + s * max 0 (3 * (t : ℝ) - 2) = (1 - (s : ℝ)) * t := by
      rw [h, mul_zero, add_zero]
    have mem : (1 - (s : ℝ)) * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (sub_nonneg.2 s.2.2) t.2.1,
        (mul_le_of_le_one_left t.2.1 (sub_le_self _ s.2.1)).trans t.2.2⟩
    exact congrArg Subtype.val (clampI_of_eq ⟨_, mem⟩ e)
  have mid₂ (s t : I) (ht : 1 / 3 < (t : ℝ)) : (ρ₂ (s, t) : ℝ) = (1 - (s : ℝ)) * t + s := by
    have h : min 1 (3 * (t : ℝ)) = 1 := min_eq_left (by linarith)
    have e : (1 - (s : ℝ)) * t + s * min 1 (3 * (t : ℝ)) = (1 - (s : ℝ)) * t + s := by
      rw [h, mul_one]
    have mem : (1 - (s : ℝ)) * t + s ∈ Icc (0 : ℝ) 1 := by
      have h₁ := mul_le_mul_of_nonneg_left t.2.2 (sub_nonneg.2 s.2.2)
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) t.2.1) s.2.1, by linarith⟩
    exact congrArg Subtype.val (clampI_of_eq ⟨_, mem⟩ e)
  have P₁ (s : I) (x) (hx : x ∈ P) : F₁ (s, x) ∈ P := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    rcases y with z | p | w
    · exact hx
    · change (ρ₁ (s, p.2) : ℝ) < 2 / 3
      have h : (p.2 : ℝ) < 2 / 3 := hx
      rw [mid₁ s p.2 h]
      exact (mul_le_of_le_one_left p.2.2.1 (sub_le_self _ s.2.1)).trans_lt h
    · exact hx
  have Q₂ (s : I) (x) (hx : x ∈ Q) : F₂ (s, x) ∈ Q := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    rcases y with z | p | w
    · exact hx
    · change 1 / 3 < (ρ₂ (s, p.2) : ℝ)
      have h : 1 / 3 < (p.2 : ℝ) := hx
      rw [mid₂ s p.2 h]
      nlinarith [s.2.1, s.2.2, p.2.2.2]
    · exact hx
  have F₁0 (x) : F₁ (0, x) = x := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    rcases y with z | p | w
    · rfl
    · refine congrArg (fun t => m (p.1, t)) (clampI_of_eq p.2 ?_)
      change (1 - ((0 : I) : ℝ)) * p.2 + ((0 : I) : ℝ) * max 0 (3 * (p.2 : ℝ) - 2) = p.2
      rw [Set.Icc.coe_zero]
      ring
    · rfl
  have F₂0 (x) : F₂ (0, x) = x := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    rcases y with z | p | w
    · rfl
    · refine congrArg (fun t => m (p.1, t)) (clampI_of_eq p.2 ?_)
      change (1 - ((0 : I) : ℝ)) * p.2 + ((0 : I) : ℝ) * min 1 (3 * (p.2 : ℝ)) = p.2
      rw [Set.Icc.coe_zero]
      ring
    · rfl
  have F₁1 (x) (hx : x ∈ P) : F₁ (1, x) ∈ range a := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    rcases y with z | p | w
    · exact ⟨z, rfl⟩
    · have h : (p.2 : ℝ) < 2 / 3 := hx
      have e : ρ₁ (1, p.2) = 0 := by
        refine Subtype.ext ?_
        rw [mid₁ 1 p.2 h, Set.Icc.coe_one, sub_self, zero_mul, Set.Icc.coe_zero]
      refine ⟨j p.1, ?_⟩
      change a (j p.1) = m (p.1, ρ₁ (1, p.2))
      rw [e]
      exact (cylinderMid_zero j l p.1).symm
    · exact absurd (show (1 : ℝ) < 2 / 3 from hx) (by norm_num)
  have F₂1 (x) (hx : x ∈ Q) : F₂ (1, x) ∈ range b := by
    obtain ⟨y, rfl⟩ := Quot.mk_surjective x
    rcases y with z | p | w
    · exact absurd (show (1 / 3 : ℝ) < 0 from hx) (by norm_num)
    · have h : 1 / 3 < (p.2 : ℝ) := hx
      have e : ρ₂ (1, p.2) = 1 := by
        refine Subtype.ext ?_
        rw [mid₂ 1 p.2 h, Set.Icc.coe_one, sub_self, zero_mul, zero_add]
      refine ⟨l p.1, ?_⟩
      change b (l p.1) = m (p.1, ρ₂ (1, p.2))
      rw [e]
      exact (cylinderMid_one j l p.1).symm
    · exact ⟨w, rfl⟩
  have aP (z : Z) : a z ∈ P := show (0 : ℝ) < 2 / 3 by norm_num
  have bQ (w : W) : b w ∈ Q := show (1 / 3 : ℝ) < 1 by norm_num
  let a₁ : C(Z, P) := ⟨fun z => ⟨a z, aP z⟩, a.continuous.subtype_mk _⟩
  let b₂ : C(W, Q) := ⟨fun w => ⟨b w, bQ w⟩, b.continuous.subtype_mk _⟩
  have ha₁ (k : ℕ) : IsConnectedMap k a₁ := by
    let e := (isEmbedding_cylinderLeft j l).toHomeomorph
    let r : C(P, Z) := ⟨fun x => e.symm ⟨F₁ (1, x.1), F₁1 x.1 x.2⟩,
      e.symm.continuous.comp ((F₁.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)⟩
    have hr (x : P) : a (r x) = F₁ (1, x.1) :=
      congrArg Subtype.val (e.apply_symm_apply ⟨F₁ (1, x.1), F₁1 x.1 x.2⟩)
    have fix (s : I) (z : Z) : F₁ (s, a z) = a z := rfl
    have hra (z : Z) : r (a₁ z) = z :=
      (isEmbedding_cylinderLeft j l).injective ((hr (a₁ z)).trans (fix 1 z))
    refine isConnectedMap_of_retraction a₁ r hra
      { toFun := fun w => ⟨F₁ (unitInterval.symm w.1, w.2.1), P₁ _ _ w.2.2⟩
        continuous_toFun := (F₁.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext ?_
        map_one_left := fun x => Subtype.ext ?_
        prop' := fun t x hx => ?_ } k
    · change F₁ (unitInterval.symm 0, x.1) = a (r x)
      rw [unitInterval.symm_zero, hr]
    · change F₁ (unitInterval.symm 1, x.1) = x.1
      rw [unitInterval.symm_one, F₁0]
    · obtain ⟨z, rfl⟩ := hx
      refine Subtype.ext ?_
      change F₁ (unitInterval.symm t, a z) = a (r (a₁ z))
      rw [hra, fix]
  have hb₂ (k : ℕ) : IsConnectedMap k b₂ := by
    let e := (isEmbedding_cylinderRight j l).toHomeomorph
    let r : C(Q, W) := ⟨fun x => e.symm ⟨F₂ (1, x.1), F₂1 x.1 x.2⟩,
      e.symm.continuous.comp ((F₂.continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)⟩
    have hr (x : Q) : b (r x) = F₂ (1, x.1) :=
      congrArg Subtype.val (e.apply_symm_apply ⟨F₂ (1, x.1), F₂1 x.1 x.2⟩)
    have fix (s : I) (w : W) : F₂ (s, b w) = b w := rfl
    have hrb (w : W) : r (b₂ w) = w :=
      (isEmbedding_cylinderRight j l).injective ((hr (b₂ w)).trans (fix 1 w))
    refine isConnectedMap_of_retraction b₂ r hrb
      { toFun := fun w => ⟨F₂ (unitInterval.symm w.1, w.2.1), Q₂ _ _ w.2.2⟩
        continuous_toFun := (F₂.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun x => Subtype.ext ?_
        map_one_left := fun x => Subtype.ext ?_
        prop' := fun t x hx => ?_ } k
    · change F₂ (unitInterval.symm 0, x.1) = b (r x)
      rw [unitInterval.symm_zero, hr]
    · change F₂ (unitInterval.symm 1, x.1) = x.1
      rw [unitInterval.symm_one, F₂0]
    · obtain ⟨w, rfl⟩ := hx
      refine Subtype.ext ?_
      change F₂ (unitInterval.symm t, b w) = b (r (b₂ w))
      rw [hrb, fix]
  have hmid := isOpenEmbedding_cylinderMid j l
  have hrange : range (fun p : N × cylinderInterval => m (p.1, p.2.1)) = P ∩ Q := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.2.2.2, p.2.2.1⟩
    · rintro ⟨h₁, h₂⟩
      obtain ⟨y, rfl⟩ := Quot.mk_surjective x
      rcases y with z | p | w
      · exact absurd (show (1 / 3 : ℝ) < 0 from h₂) (by norm_num)
      · exact ⟨(p.1, ⟨p.2, h₂, h₁⟩), rfl⟩
      · exact absurd (show (1 : ℝ) < 2 / 3 from h₁) (by norm_num)
  let e : N × cylinderInterval ≃ₜ (P ∩ Q : Set (DoubleCylinder j l)) :=
    hmid.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let pr : C(N × cylinderInterval, N) := ⟨Prod.fst, continuous_fst⟩
  have hpr (k : ℕ) : IsConnectedMap k pr := by
    let half : cylinderInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩, by
      change (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 / 3
      norm_num⟩
    have mem (s : I) (t : cylinderInterval) :
        (1 - (s : ℝ)) * (1 / 2) + s * (t.1 : ℝ) ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
      convex_Ioo (1 / 3 : ℝ) (2 / 3) (by norm_num) t.2 (sub_nonneg.2 s.2.2) s.2.1
        (sub_add_cancel _ _)
    have mem' (s : I) (t : cylinderInterval) :
        (1 - (s : ℝ)) * (1 / 2) + s * (t.1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [(mem s t).1], by linarith [(mem s t).2]⟩
    refine isConnectedMap_of_fibrewise pr ⟨fun n => (n, half), by fun_prop⟩ (fun _ => rfl)
      { toFun := fun w => (w.2.1, ⟨⟨_, mem' w.1 w.2.2⟩, mem w.1 w.2.2⟩)
        continuous_toFun := by
          refine (continuous_fst.comp continuous_snd).prodMk
            (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _)
          fun_prop
        map_zero_left := fun p => Prod.ext rfl (Subtype.ext (Subtype.ext ?_))
        map_one_left := fun p => Prod.ext rfl (Subtype.ext (Subtype.ext ?_)) }
      (fun _ _ => rfl) k
    · change (1 - ((0 : I) : ℝ)) * (1 / 2) + ((0 : I) : ℝ) * (p.2.1 : ℝ) = 1 / 2
      rw [Set.Icc.coe_zero]
      ring
    · change (1 - ((1 : I) : ℝ)) * (1 / 2) + ((1 : I) : ℝ) * (p.2.1 : ℝ) = p.2.1
      rw [Set.Icc.coe_one]
      ring
  have down : ∀ k, IsConnectedMap k l →
      IsConnectedMap k (⟨Subtype.val, continuous_subtype_val⟩ : C(P, DoubleCylinder j l)) := by
    intro k hk
    refine isConnectedMap_val_of_union hP hQ hPQ k ?_
    let ψ : C((P ∩ Q : Set (DoubleCylinder j l)), Q) :=
      ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
    have h₁ : IsConnectedMap k (b₂.comp (l.comp (pr.comp (ContinuousMap.mk e.symm
        e.symm.continuous)))) :=
      isConnectedMap_comp (isConnectedMap_comp (isConnectedMap_comp
        (isConnectedMap_homeomorph e.symm k) (hpr k)) hk) (hb₂ k)
    refine isConnectedMap_congr (ContinuousMap.Homotopic.symm ?_) h₁
    have key : (ψ.comp (ContinuousMap.mk e e.continuous)).Homotopic (b₂.comp (l.comp pr)) := by
      have mem (s : I) (p : N × cylinderInterval) : F₂ (s, m (p.1, p.2.1)) ∈ Q :=
        Q₂ s _ p.2.2.1
      have hc : Continuous fun w : I × (N × cylinderInterval) => F₂ (w.1, m (w.2.1, w.2.2.1)) :=
        F₂.continuous.comp (continuous_fst.prodMk (m.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
      refine ⟨{ toFun := fun w => ⟨_, mem w.1 w.2⟩
                continuous_toFun := hc.subtype_mk _
                map_zero_left := fun p => Subtype.ext (F₂0 _)
                map_one_left := fun p => Subtype.ext ?_ }⟩
      have e₁ : ρ₂ (1, p.2.1) = 1 := by
        refine Subtype.ext ?_
        rw [mid₂ 1 p.2.1 p.2.2.1, Set.Icc.coe_one, sub_self, zero_mul, zero_add]
      change m (p.1, ρ₂ (1, p.2.1)) = b (l p.1)
      rw [e₁]
      exact cylinderMid_one j l p.1
    have h₂ := key.comp (ContinuousMap.Homotopic.refl
      (ContinuousMap.mk e.symm e.symm.continuous))
    have e₂ : (ψ.comp (ContinuousMap.mk e e.continuous)).comp
        (ContinuousMap.mk e.symm e.symm.continuous) = ψ :=
      ContinuousMap.ext fun x => congrArg ψ (e.apply_symm_apply x)
    rw [e₂] at h₂
    exact h₂
  have up : ∀ k, IsConnectedMap k j →
      IsConnectedMap k (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, DoubleCylinder j l)) := by
    intro k hk
    refine isConnectedMap_val_of_union hQ hP (union_comm Q P ▸ hPQ) k ?_
    let e' : N × cylinderInterval ≃ₜ (Q ∩ P : Set (DoubleCylinder j l)) :=
      e.trans (Homeomorph.setCongr (inter_comm P Q))
    let ψ : C((Q ∩ P : Set (DoubleCylinder j l)), P) :=
      ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
    have h₁ : IsConnectedMap k (a₁.comp (j.comp (pr.comp (ContinuousMap.mk e'.symm
        e'.symm.continuous)))) :=
      isConnectedMap_comp (isConnectedMap_comp (isConnectedMap_comp
        (isConnectedMap_homeomorph e'.symm k) (hpr k)) hk) (ha₁ k)
    refine isConnectedMap_congr (ContinuousMap.Homotopic.symm ?_) h₁
    have key : (ψ.comp (ContinuousMap.mk e' e'.continuous)).Homotopic (a₁.comp (j.comp pr)) := by
      have mem (s : I) (p : N × cylinderInterval) : F₁ (s, m (p.1, p.2.1)) ∈ P :=
        P₁ s _ p.2.2.2
      have hc : Continuous fun w : I × (N × cylinderInterval) => F₁ (w.1, m (w.2.1, w.2.2.1)) :=
        F₁.continuous.comp (continuous_fst.prodMk (m.continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
      refine ⟨{ toFun := fun w => ⟨_, mem w.1 w.2⟩
                continuous_toFun := hc.subtype_mk _
                map_zero_left := fun p => Subtype.ext (F₁0 _)
                map_one_left := fun p => Subtype.ext ?_ }⟩
      have e₁ : ρ₁ (1, p.2.1) = 0 := by
        refine Subtype.ext ?_
        rw [mid₁ 1 p.2.1 p.2.2.2, Set.Icc.coe_one, sub_self, zero_mul, Set.Icc.coe_zero]
      change m (p.1, ρ₁ (1, p.2.1)) = a (j p.1)
      rw [e₁]
      exact cylinderMid_zero j l p.1
    have h₂ := key.comp (ContinuousMap.Homotopic.refl
      (ContinuousMap.mk e'.symm e'.symm.continuous))
    have e₂ : (ψ.comp (ContinuousMap.mk e' e'.continuous)).comp
        (ContinuousMap.mk e'.symm e'.symm.continuous) = ψ :=
      ContinuousMap.ext fun x => congrArg ψ (e'.apply_symm_apply x)
    rw [e₂] at h₂
    exact h₂
  refine ⟨fun q hq r hr α => ?_, fun q hq => ?_⟩
  · have hl : IsConnectedMap r l := fun s hs => hq s (lt_of_le_of_lt hs hr)
    have e : a = (⟨Subtype.val, continuous_subtype_val⟩ : C(P, DoubleCylinder j l)).comp a₁ := rfl
    have h : IsConnectedMap r a := e ▸ isConnectedMap_comp (ha₁ r) (down r hl)
    exact h r le_rfl α
  · have e : b = (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, DoubleCylinder j l)).comp b₂ := rfl
    rw [e]
    exact isConnectedMap_comp (hb₂ q) (up q hq)

end Novikov.WallSurgery.Normal
