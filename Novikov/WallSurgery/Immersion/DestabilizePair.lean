module

public import Novikov.WallSurgery.Immersion.Destabilize

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Bundle Novikov.WallSurgery.Smale
open scoped Manifold ContDiff unitInterval RealInnerProductSpace

namespace Novikov.WallSurgery

variable {q p n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace n) N]
  [IsManifold (manifoldModel n) ∞ N] {k l : ℕ}

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

namespace PairMonomorphism

theorem ext_toFun {Φ Ψ : PairMonomorphism q p n N k} (h : ∀ w, Φ.toFun w = Ψ.toFun w) :
    Φ = Ψ := by
  have hb : Φ.base = Ψ.base := by
    funext z
    obtain ⟨L, -, hL, -⟩ := Φ.linear z
    obtain ⟨L', -, hL', -⟩ := Ψ.linear z
    exact congrArg (fun q => q.1.proj) ((hL 0 0).symm.trans ((h _).trans (hL' 0 0)))
  have ht : Φ.toFun = Ψ.toFun := funext h
  obtain ⟨b, f, _, _, _⟩ := Φ
  obtain ⟨b', f', _, _, _⟩ := Ψ
  dsimp only at hb ht
  subst hb ht
  rfl

theorem homotopic_of_family {Φ Ψ : PairMonomorphism q p n N k}
    (Θ : I × (pairTube q p × 𝔽 × (Fin k → ℝ)) →
      TangentBundle (manifoldModel n) N × (Fin k → ℝ))
    (hΘ : Continuous Θ) (β : I → pairTube q p → N)
    (hb : ∀ t z, β t z ∈ (manifoldModel n).boundary N ↔ ‖z.1.1‖ = 1)
    (hlin : ∀ t z, ∃ L : (𝔽 × (Fin k → ℝ)) →ₗ[ℝ] (Fin n → ℝ) × (Fin k → ℝ), Injective L ∧
      (∀ X w, Θ (t, (z, X, w)) = (⟨β t z, (L (X, w)).1⟩, (L (X, w)).2)) ∧
      (‖z.1.1‖ = 1 → ∀ X w, ∀ i : Fin n, i.val = 0 →
        (0 ≤ (L (X, w)).1 i ↔ ⟪X.1, z.1.1⟫ ≤ 0)))
    (h0 : ∀ w, Θ (0, w) = Φ.toFun w) (h1 : ∀ w, Θ (1, w) = Ψ.toFun w) : Φ.Homotopic Ψ :=
  ⟨⟨fun t => ⟨β t, fun w => Θ (t, w), hΘ.comp (continuous_const.prodMk continuous_id), hb t,
    hlin t⟩, hΘ, ext_toFun h0, ext_toFun h1⟩⟩

theorem homotopic_refl (Φ : PairMonomorphism q p n N k) : Φ.Homotopic Φ :=
  ⟨⟨fun _ => Φ, Φ.continuous_toFun.comp continuous_snd, rfl, rfl⟩⟩

theorem homotopic_symm {Φ Ψ : PairMonomorphism q p n N k} (h : Φ.Homotopic Ψ) :
    Ψ.Homotopic Φ := by
  obtain ⟨K, hK, h0, h1⟩ := h.exists_family
  refine ⟨⟨fun t => K (unitInterval.symm t), hK.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩⟩
  · dsimp only
    rw [unitInterval.symm_zero, h1]
  · dsimp only
    rw [unitInterval.symm_one, h0]

theorem homotopic_trans {Φ Ψ Χ : PairMonomorphism q p n N k} (h : Φ.Homotopic Ψ)
    (h' : Ψ.Homotopic Χ) : Φ.Homotopic Χ := by
  obtain ⟨K, hK, h0, h1⟩ := h.exists_family
  obtain ⟨K', hK', h0', h1'⟩ := h'.exists_family
  set a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)) with ha
  set b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) with hb
  have hac : Continuous a := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hbc : Continuous b := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨⟨fun t => if (t : ℝ) ≤ 1 / 2 then K (a t) else K' (b t), ?_, ?_, ?_⟩⟩
  · have hc : Continuous fun w : I × (pairTube q p × 𝔽 × (Fin k → ℝ)) =>
        if (w.1 : ℝ) ≤ 1 / 2 then (K (a w.1)).toFun w.2 else (K' (b w.1)).toFun w.2 := by
      refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
        (hK.comp ((hac.comp continuous_fst).prodMk continuous_snd)).continuousOn
        (hK'.comp ((hbc.comp continuous_fst).prodMk continuous_snd)).continuousOn fun w hw => ?_
      have h2 : a w.1 = 1 := by
        simp only [ha, hw]
        norm_num
      have h3 : b w.1 = 0 := by
        simp only [hb, hw]
        norm_num
      rw [h2, h3, h1, h0']
    refine hc.congr fun w => ?_
    dsimp only
    split_ifs <;> rfl
  · have h2 : a 0 = 0 := by simp [ha]
    dsimp only
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), h2, h0]
  · have h2 : b 1 = 1 := by
      simp only [hb, Set.Icc.coe_one]
      norm_num
    dsimp only
    rw [ite_eq_right (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2), h2, h1']

theorem stabilize_self (Φ : PairMonomorphism q p n N k) : Φ.stabilize k le_rfl = Φ := by
  refine ext_toFun fun w => ?_
  refine Prod.ext rfl (funext fun i => ?_)
  change (if hi : (i : ℕ) < k then
    (Φ.toFun (w.1, w.2.1, fun i => w.2.2 (Fin.castLE le_rfl i))).2 ⟨i, hi⟩ else w.2.2 i) =
    (Φ.toFun w).2 i
  rw [dite_eq_left i.isLt]
  rfl

theorem stabilize_zero_apply (Φ : PairMonomorphism q p n N 0) (K : ℕ) (hK : 0 ≤ K)
    (w : pairTube q p × 𝔽 × (Fin K → ℝ)) :
    (Φ.stabilize K hK).toFun w = ((Φ.toFun (w.1, w.2.1, fun i => i.elim0)).1, w.2.2) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change (Φ.toFun (w.1, w.2.1, fun i => w.2.2 (Fin.castLE hK i))).1 = _
    rw [show (fun i => w.2.2 (Fin.castLE hK i)) = fun i : Fin 0 => i.elim0 from
      funext fun i => i.elim0]
  · rfl

theorem exists_unstable_of_standard (Θ : PairMonomorphism q p n N k)
    (hΘ : ∀ (z : pairTube q p) (w : Fin k → ℝ),
      Θ.toFun (z, (0 : 𝔽), w) = (⟨Θ.base z, (0 : Fin n → ℝ)⟩, w)) :
    ∃ Ψ : PairMonomorphism q p n N 0,
      (∀ z X e, Ψ.toFun (z, X, e) = ((Θ.toFun (z, X, 0)).1, e)) ∧
        (Ψ.stabilize k (Nat.zero_le k)).Homotopic Θ := by
  have hsplit : ∀ z, ∃ (a : 𝔽 →ₗ[ℝ] Fin n → ℝ) (c : 𝔽 →ₗ[ℝ] Fin k → ℝ), Injective a ∧
      (∀ X w, Θ.toFun (z, X, w) = (⟨Θ.base z, a X⟩, c X + w)) ∧
      (‖z.1.1‖ = 1 → ∀ X, ∀ i : Fin n, i.val = 0 → (0 ≤ a X i ↔ ⟪X.1, z.1.1⟫ ≤ 0)) := by
    intro z
    obtain ⟨L, hL, hΦ, hbd⟩ := Θ.linear z
    have hw : ∀ w, L (0, w) = (0, w) := by
      intro w
      have h1 := (hΦ 0 w).symm.trans (hΘ z w)
      have h2 : (L (0, w)).1 = 0 := by
        have := congrArg (fun q : TangentBundle (manifoldModel n) N × (Fin k → ℝ) => q.1) h1
        exact eq_of_heq (Bundle.TotalSpace.mk.inj this).2
      have h3 : (L (0, w)).2 = w :=
        congrArg (fun q : TangentBundle (manifoldModel n) N × (Fin k → ℝ) => q.2) h1
      exact Prod.ext h2 h3
    set a : 𝔽 →ₗ[ℝ] Fin n → ℝ := LinearMap.fst ℝ _ _ ∘ₗ L ∘ₗ LinearMap.inl ℝ _ _
    set c : 𝔽 →ₗ[ℝ] Fin k → ℝ := LinearMap.snd ℝ _ _ ∘ₗ L ∘ₗ LinearMap.inl ℝ _ _
    have hsum : ∀ X w, L (X, w) = (a X, c X + w) := by
      intro X w
      have h1 : ((X, w) : 𝔽 × (Fin k → ℝ)) = (X, 0) + (0, w) := by simp
      rw [h1, map_add, hw]
      exact Prod.ext (by simp [a]) (by simp [c])
    refine ⟨a, c, (injective_iff_map_eq_zero _).2 fun X hX => ?_, fun X w => ?_,
      fun hz X i hi => hbd hz X 0 i hi⟩
    · have h1 : L (X, -c X) = 0 := by
        rw [hsum, hX, add_neg_cancel]
        rfl
      exact congrArg Prod.fst ((map_eq_zero_iff L hL).1 h1)
    · exact (hΦ X w).trans (congrArg (fun y : (Fin n → ℝ) × (Fin k → ℝ) =>
        ((⟨Θ.base z, y.1⟩ : TangentBundle (manifoldModel n) N), y.2)) (hsum X w))
  have hΘc : Continuous fun w : pairTube q p × 𝔽 => Θ.toFun (w.1, w.2, 0) :=
    Θ.continuous_toFun.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  let Ψ : PairMonomorphism q p n N 0 :=
    { base := Θ.base
      toFun := fun w => ((Θ.toFun (w.1, w.2.1, 0)).1, w.2.2)
      continuous_toFun := (continuous_fst.comp (hΘc.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd)
      mem_boundary_iff := Θ.mem_boundary_iff
      linear := fun z => by
        obtain ⟨a, c, ha, h, hbd⟩ := hsplit z
        refine ⟨a.prodMap LinearMap.id, Prod.map_injective.2 ⟨ha, injective_id⟩, fun X w => ?_,
          fun hz X _ i hi => hbd hz X i hi⟩
        exact congrArg (fun y : TangentBundle (manifoldModel n) N => (y, w))
          (congrArg Prod.fst (h X 0) :) }
  refine ⟨Ψ, fun _ _ _ => rfl, ?_⟩
  refine homotopic_of_family
    (fun w => ((Θ.toFun w.2).1, (w.1 : ℝ) • (Θ.toFun (w.2.1, w.2.2.1, 0)).2 + w.2.2.2)) ?_
    (fun _ => Θ.base) (fun _ => Θ.mem_boundary_iff) (fun t z => ?_) (fun w => ?_) (fun w => ?_)
  · have h1 : Continuous fun w : I × (pairTube q p × 𝔽 × (Fin k → ℝ)) => Θ.toFun w.2 :=
      Θ.continuous_toFun.comp continuous_snd
    have h2 : Continuous fun w : I × (pairTube q p × 𝔽 × (Fin k → ℝ)) =>
        Θ.toFun (w.2.1, w.2.2.1, 0) :=
      hΘc.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    exact (continuous_fst.comp h1).prodMk (((continuous_subtype_val.comp continuous_fst).smul
      (continuous_snd.comp h2)).add (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))
  · obtain ⟨a, c, ha, h, hbd⟩ := hsplit z
    refine ⟨(a ∘ₗ LinearMap.fst ℝ _ _).prod
      ((t : ℝ) • (c ∘ₗ LinearMap.fst ℝ _ _) + LinearMap.snd ℝ _ _), ?_, fun X w => ?_,
      fun hz X _ i hi => hbd hz X i hi⟩
    · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have h1 : a y.1 = 0 := congrArg Prod.fst hy
      have h2 : (t : ℝ) • c y.1 + y.2 = 0 := congrArg Prod.snd hy
      have h3 : y.1 = 0 := (map_eq_zero_iff a ha).1 h1
      rw [h3, map_zero, smul_zero, zero_add] at h2
      exact Prod.ext h3 h2
    · have e2 : (Θ.toFun (z, X, 0)).2 = c X := (congrArg Prod.snd (h X 0)).trans (add_zero _)
      refine Prod.ext
        (congrArg (fun y : TangentBundle (manifoldModel n) N × (Fin k → ℝ) => y.1) (h X w) :) ?_
      change (t : ℝ) • (Θ.toFun (z, X, 0)).2 + w = (t : ℝ) • c X + w
      rw [e2]
  · obtain ⟨z, X, w⟩ := w
    obtain ⟨a, c, -, h, -⟩ := hsplit z
    change ((Θ.toFun (z, X, w)).1, ((0 : I) : ℝ) • (Θ.toFun (z, X, 0)).2 + w) = _
    rw [Set.Icc.coe_zero, zero_smul, zero_add, stabilize_zero_apply]
    refine Prod.ext ?_ rfl
    exact (congrArg Prod.fst (h X w)).trans (congrArg Prod.fst (h X 0)).symm
  · obtain ⟨z, X, w⟩ := w
    obtain ⟨a, c, -, h, -⟩ := hsplit z
    have e2 : (Θ.toFun (z, X, 0)).2 = c X := (congrArg Prod.snd (h X 0)).trans (add_zero _)
    refine Prod.ext rfl ?_
    change ((1 : I) : ℝ) • (Θ.toFun (z, X, 0)).2 + w = (Θ.toFun (z, X, w)).2
    rw [e2, Set.Icc.coe_one, one_smul]
    exact (congrArg Prod.snd (h X w)).symm

end PairMonomorphism

def pairShrink (w : I × pairTube q p) : pairTube q p :=
  ⟨(w.2.1.1, (1 - (w.1 : ℝ)) • w.2.1.2), w.2.2.1, mem_univ _⟩

theorem continuous_pairShrink : Continuous (pairShrink (q := q) (p := p)) := by
  have h : Continuous fun w : I × pairTube q p => (w.2.1 : 𝔽) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_fst.comp h).prodMk ((continuous_const.sub (continuous_subtype_val.comp
    continuous_fst)).smul (continuous_snd.comp h))).subtype_mk _

theorem pairShrink_zero (z : pairTube q p) : pairShrink (0, z) = z := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change (1 - ((0 : I) : ℝ)) • z.1.2 = z.1.2
  rw [Set.Icc.coe_zero, sub_zero, one_smul]

def pairSpine (x : Disk q) : pairTube q p := ⟨(x.1, 0), x.2, mem_univ _⟩

theorem continuous_pairSpine : Continuous (pairSpine (q := q) (p := p)) :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def pairFoot (z : pairTube q p) : Disk q := ⟨z.1.1, z.2.1⟩

theorem continuous_pairFoot : Continuous (pairFoot (q := q) (p := p)) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem pairShrink_one (z : pairTube q p) : pairShrink (1, z) = pairSpine (pairFoot z) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change (1 - ((1 : I) : ℝ)) • z.1.2 = 0
  rw [Set.Icc.coe_one, sub_self, zero_smul]

def pairRetract (Φ : PairMonomorphism q p n N k) : PairMonomorphism q p n N k where
  base z := Φ.base (pairShrink (1, z))
  toFun w := Φ.toFun (pairShrink (1, w.1), w.2)
  continuous_toFun := Φ.continuous_toFun.comp ((continuous_pairShrink.comp
    (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  mem_boundary_iff z := Φ.mem_boundary_iff (pairShrink (1, z))
  linear z := Φ.linear (pairShrink (1, z))

theorem homotopic_pairRetract (Φ : PairMonomorphism q p n N k) :
    Φ.Homotopic (pairRetract Φ) := by
  refine PairMonomorphism.homotopic_of_family
    (fun w => Φ.toFun (pairShrink (w.1, w.2.1), w.2.2))
    (Φ.continuous_toFun.comp ((continuous_pairShrink.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
    (fun t z => Φ.base (pairShrink (t, z))) (fun t z => Φ.mem_boundary_iff (pairShrink (t, z)))
    (fun t z => Φ.linear (pairShrink (t, z))) (fun w => ?_) (fun _ => rfl)
  change Φ.toFun (pairShrink (0, w.1), w.2) = Φ.toFun w
  rw [pairShrink_zero]

def boundaryInclusion (m : ℕ) : 𝔼 m →L[ℝ] 𝔼 (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) 0 x.ofLp)
      map_add' := fun x y => by
        ext i
        induction i using Fin.cases with
        | zero => exact (add_zero (0 : ℝ)).symm
        | succ i => rfl
      map_smul' := fun a x => by
        ext i
        induction i using Fin.cases with
        | zero => exact (mul_zero a).symm
        | succ i => rfl }

theorem injective_boundaryInclusion (m : ℕ) : Injective (boundaryInclusion m) := by
  intro x y h
  ext i
  exact congrArg (fun v : 𝔼 (m + 1) => v i.succ) h

def boundaryTangent (m : ℕ) : Submodule ℝ (Fin (m + 1) → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0)

theorem mem_boundaryTangent {m : ℕ} {v : Fin (m + 1) → ℝ} : v ∈ boundaryTangent m ↔ v 0 = 0 :=
  Iff.rfl

theorem equiv_boundaryInclusion (m : ℕ) (x : 𝔼 m) :
    EuclideanSpace.equiv (Fin (m + 1)) ℝ (boundaryInclusion m x) =
      Fin.cons (α := fun _ => ℝ) 0 x.ofLp := rfl

namespace GaussMap

variable {m L : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (ManifoldHalfSpace (m + 1)) P]
  [IsManifold (manifoldModel (m + 1)) ∞ P] {K : Set P}
  (G : GaussMap (manifoldModel (m + 1)) K L) (k : ℕ)

def boundaryRange (x : P) : Submodule ℝ (𝔼 L) := Submodule.map (G.lin x) (boundaryTangent m)

theorem range_frame_boundary {x₀ x : P} (hx : x ∈ (chartAt (ManifoldHalfSpace (m + 1)) x₀).source)
    (hb : x ∈ (manifoldModel (m + 1)).boundary P) :
    G.boundaryRange x = LinearMap.range
      (G.frame x₀ x ∘L boundaryInclusion m : 𝔼 m →ₗ[ℝ] 𝔼 L) := by
  set e := trivializationAt (Fin (m + 1) → ℝ) (TangentSpace (manifoldModel (m + 1))) x₀
  obtain ⟨c, hc, h⟩ := exists_normal_coefficient hx hb 0 rfl
  have key : ∀ w : Fin (m + 1) → ℝ,
      w 0 = c * (show Fin (m + 1) → ℝ from e.symmL ℝ x w) 0 := by
    intro w
    have h1 := h (e.symmL ℝ x w)
    have h2 : e.continuousLinearMapAt ℝ x (e.symmL ℝ x w) = w :=
      e.continuousLinearMapAt_symmL (R := ℝ) hx w
    change (show Fin (m + 1) → ℝ from e.continuousLinearMapAt ℝ x (e.symmL ℝ x w)) 0 = _ at h1
    rw [h2] at h1
    exact h1
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    set w : Fin (m + 1) → ℝ := e.continuousLinearMapAt ℝ x v with hw
    have hw0 : w 0 = 0 := by
      have h1 := h v
      change w 0 = c * v 0 at h1
      rw [h1, mem_boundaryTangent.1 hv, mul_zero]
    refine ⟨WithLp.toLp 2 (Fin.tail w), ?_⟩
    change G.frame x₀ x (boundaryInclusion m (WithLp.toLp 2 (Fin.tail w))) = G.lin x v
    rw [G.frame_apply, equiv_boundaryInclusion, show
      (Fin.cons (α := fun _ => ℝ) 0 (WithLp.toLp 2 (Fin.tail w)).ofLp : Fin (m + 1) → ℝ) = w by
        rw [← hw0]
        exact Fin.cons_self_tail w]
    exact congrArg (G.lin x) (e.symmL_continuousLinearMapAt (R := ℝ) hx v)
  · rintro _ ⟨y, rfl⟩
    change G.frame x₀ x (boundaryInclusion m y) ∈ G.boundaryRange x
    rw [G.frame_apply]
    refine Submodule.mem_map_of_mem (mem_boundaryTangent.2 ?_)
    have h1 := key (EuclideanSpace.equiv (Fin (m + 1)) ℝ (boundaryInclusion m y))
    rw [equiv_boundaryInclusion, Fin.cons_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hc.ne'

def boundaryProj (x : P) : 𝔼 (L + k) →L[ℝ] 𝔼 (L + k) :=
  ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm : _ →L[ℝ] _) ∘L
    ((G.boundaryRange x).starProjection.prodMap (ContinuousLinearMap.id ℝ (𝔼 k))) ∘L
    ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)) : _ →L[ℝ] _)

theorem boundaryProj_apply (x : P) (u : 𝔼 (L + k)) :
    G.boundaryProj k x u = (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm
      ((G.boundaryRange x).starProjection (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1,
        (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).2) := rfl

theorem boundaryProj_embed {x : P} {z : (Fin (m + 1) → ℝ) × (Fin k → ℝ)} (hz : z.1 0 = 0) :
    G.boundaryProj k x (G.embed k x z) = G.embed k x z := by
  have h : (G.boundaryRange x).starProjection (G.lin x z.1) = G.lin x z.1 :=
    Submodule.starProjection_eq_self_iff.2
      (show G.lin x z.1 ∈ Submodule.map (G.lin x) (boundaryTangent m) from
        Submodule.mem_map_of_mem (mem_boundaryTangent.2 hz))
  rw [G.boundaryProj_apply, G.embed_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (fun u => (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm
    (u, (EuclideanSpace.equiv (Fin k) ℝ).symm z.2)) h

theorem exists_embed_of_boundaryProj {x : P} {u : 𝔼 (L + k)}
    (hu : G.boundaryProj k x u = u) :
    ∃ z : (Fin (m + 1) → ℝ) × (Fin k → ℝ), z.1 0 = 0 ∧ G.embed k x z = u := by
  have h1 := congrArg (EuclideanSpace.finAddEquivProd (𝕜 := ℝ)) hu
  rw [G.boundaryProj_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
  have h2 : (G.boundaryRange x).starProjection
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1 =
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).1 := congrArg Prod.fst h1
  obtain ⟨v, hv, hve⟩ := Submodule.starProjection_eq_self_iff.1 h2
  refine ⟨(v, EuclideanSpace.equiv (Fin k) ℝ (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) u).2),
    mem_boundaryTangent.1 hv, ?_⟩
  rw [G.embed_apply]
  dsimp only
  rw [ContinuousLinearEquiv.symm_apply_apply, hve]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

theorem isProjField_boundaryProj {X : Type*} [TopologicalSpace X] {f : X → P} (hf : Continuous f)
    (hfK : ∀ x, f x ∈ K) (hfb : ∀ x, f x ∈ (manifoldModel (m + 1)).boundary P) :
    IsProjField (fun x => G.boundaryProj k (f x)) (m + k) := by
  refine ⟨?_, fun x u => ?_, fun x => ?_⟩
  · have h1 : Continuous fun x => (G.boundaryRange (f x)).starProjection :=
      G.continuous_starProjection hf hfK (injective_boundaryInclusion m) _ fun x₀ x hx =>
        G.range_frame_boundary hx (hfb x)
    have h2 : Continuous fun x => (G.boundaryRange (f x)).starProjection.prodMap
        (ContinuousLinearMap.id ℝ (𝔼 k)) :=
      (ContinuousLinearMap.prodMapL ℝ (𝔼 L) (𝔼 L) (𝔼 k) (𝔼 k)).continuous.comp
        (h1.prodMk continuous_const)
    exact continuous_const.clm_comp (h2.clm_comp continuous_const)
  · simp only [G.boundaryProj_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  · set ι : (Fin m → ℝ) →ₗ[ℝ] Fin (m + 1) → ℝ :=
      { toFun := fun y => Fin.cons (α := fun _ => ℝ) 0 y
        map_add' := fun a b => by
          funext i
          induction i using Fin.cases with
          | zero => exact (add_zero (0 : ℝ)).symm
          | succ i => rfl
        map_smul' := fun a b => by
          funext i
          induction i using Fin.cases with
          | zero => exact (mul_zero a).symm
          | succ i => rfl } with hι
    set e : (Fin m → ℝ) × (Fin k → ℝ) →ₗ[ℝ] 𝔼 (L + k) :=
      G.embed k (f x) ∘ₗ ι.prodMap LinearMap.id with he
    have hei : Injective e := by
      refine (G.injective_embed k (hfK x)).comp fun a b hab => Prod.ext (funext fun i => ?_)
        (congrArg Prod.snd hab :)
      exact congrFun (congrArg Prod.fst hab) i.succ
    have h : LinearMap.range (G.boundaryProj k (f x) : 𝔼 (L + k) →ₗ[ℝ] 𝔼 (L + k)) =
        LinearMap.range e := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        have hu : G.boundaryProj k (f x) (G.boundaryProj k (f x) u) =
            G.boundaryProj k (f x) u := by
          simp only [G.boundaryProj_apply, ContinuousLinearEquiv.apply_symm_apply]
          rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
        obtain ⟨z, hz, h⟩ := G.exists_embed_of_boundaryProj k hu
        refine ⟨(Fin.tail z.1, z.2), ?_⟩
        have h0 : (Fin.cons (α := fun _ => ℝ) 0 (Fin.tail z.1) : Fin (m + 1) → ℝ) = z.1 := by
          conv_rhs => rw [← Fin.cons_self_tail z.1]
          exact congrArg (fun a => Fin.cons (α := fun _ => ℝ) a (Fin.tail z.1)) hz.symm
        change G.embed k (f x) (Fin.cons (α := fun _ => ℝ) 0 (Fin.tail z.1), z.2) = _
        rw [h0]
        exact h
      · rintro _ ⟨y, rfl⟩
        exact ⟨_, G.boundaryProj_embed k (x := f x) (z := (ι y.1, y.2)) rfl⟩
    rw [h, LinearMap.finrank_range_of_inj hei, finrank_prod, finrank_fin_fun, finrank_fin_fun]

def normalFunctional (x : P) : 𝔼 (L + k) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) 0 ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
    G.unembed k x

theorem normalFunctional_embed {x : P} (hx : x ∈ K) (z : (Fin (m + 1) → ℝ) × (Fin k → ℝ)) :
    G.normalFunctional k x (G.embed k x z) = z.1 0 := by
  change (G.unembed k x (G.embed k x z)).1 0 = _
  rw [G.unembed_embed k hx]

end GaussMap

section Deform

variable {m : ℕ}

theorem deformable_prod_point {X : Type*} [TopologicalSpace X] {k r : ℕ}
    (h : Deformable X ∅ k r) : Deformable (X × Disk 0) {w | w.2 ∈ (∅ : Set (Disk 0))} k r := by
  have : Unique (Disk 0) :=
    { default := ⟨0, mem_closedBall_self zero_le_one⟩
      uniq := fun z => Subtype.ext (Subsingleton.elim _ _) }
  exact Deformable.of_homeomorph (Homeomorph.prodUnique X (Disk 0)).symm
    (fun _ => iff_of_false (notMem_empty _) (notMem_empty _)) h

theorem deformable_disk_point {d k r : ℕ} (h : d + k < r) :
    Deformable (Disk d × Disk 0)
      {w | ‖(w.1 : 𝔼 d)‖ = 1 ∨ w.2 ∈ (∅ : Set (Disk 0))} k r := by
  have : Unique (Disk 0) :=
    { default := ⟨0, mem_closedBall_self zero_le_one⟩
      uniq := fun z => Subtype.ext (Subsingleton.elim _ _) }
  exact Deformable.of_homeomorph (Homeomorph.prodUnique (Disk d) (Disk 0)).symm
    (fun z => ⟨fun hz => Or.inl hz, fun hz => hz.elim id fun h => h.elim⟩) (deformable_disk h)

end Deform

namespace PairMonomorphism

variable [T2Space N]

theorem exists_unstable (hqp : q + p = n) (hp : 2 ≤ p) (Φ : PairMonomorphism q p n N k) :
    ∃ Ψ : PairMonomorphism q p n N 0, Ψ.StablyHomotopic Φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : LocallyCompactSpace (ManifoldHalfSpace (m + 1)) :=
    (manifoldModel (m + 1)).locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (m + 1)) N
  have : CompactSpace (Disk q) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (Sphere q) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  choose F hF hFe hFb using fun x : Disk q => Φ.linear (pairSpine x)
  set b : Disk q × Disk 0 → N := fun x => Φ.base (pairSpine x.1) with hb
  have hΦc : ∀ w : Fin k → ℝ, Continuous fun x : Disk q × Disk 0 =>
      Φ.toFun (pairSpine x.1, 0, w) := fun w =>
    Φ.continuous_toFun.comp ((continuous_pairSpine.comp continuous_fst).prodMk continuous_const)
  have hFz : ∀ (x : Disk q × Disk 0) w, Φ.toFun (pairSpine x.1, 0, w) =
      (⟨b x, (F x.1 (0, w)).1⟩, (F x.1 (0, w)).2) := fun x w => hFe x.1 0 w
  have hbc : Continuous b := by
    refine ((FiberBundle.continuous_proj _ _).comp (continuous_fst.comp (hΦc 0))).congr fun x => ?_
    change (Φ.toFun (pairSpine x.1, 0, 0)).1.proj = b x
    rw [hFz]
  have hG : ∃ L, Nonempty (GaussMap (manifoldModel (m + 1)) (range b) L) :=
    nonempty_gaussMap (isCompact_range hbc)
  obtain ⟨L, ⟨G⟩⟩ := hG
  have hbK : ∀ x, b x ∈ range b := fun x => mem_range_self x
  set b' : Sphere q × Disk 0 → N := fun y => b (sphereToDisk y.1, y.2) with hb'
  have hb'c : Continuous b' :=
    hbc.comp ((sphereToDisk.continuous.comp continuous_fst).prodMk continuous_snd)
  have hb'b : ∀ y, b' y ∈ (manifoldModel (m + 1)).boundary N := fun y =>
    (Φ.mem_boundary_iff (pairSpine (sphereToDisk y.1))).2 (mem_sphere_zero_iff_norm.1 y.1.2)
  set ι : 𝔼 k →ₗ[ℝ] 𝔽 × (Fin k → ℝ) := LinearMap.inr ℝ _ _ ∘ₗ
    (EuclideanSpace.equiv (Fin k) ℝ).toLinearEquiv.toLinearMap with hι
  set A : Disk q × Disk 0 → 𝔼 k →L[ℝ] 𝔼 (L + k) := fun x =>
    LinearMap.toContinuousLinearMap (G.embed k (b x) ∘ₗ F x.1 ∘ₗ ι) with hA
  set S : Disk q × Disk 0 → 𝔼 k →L[ℝ] 𝔼 (L + k) := fun _ =>
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := k)).symm.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.inr ℝ _ _) with hS
  have hSe : ∀ x w, S x w = G.embed k (b x) (0, EuclideanSpace.equiv (Fin k) ℝ w) := by
    intro x w
    rw [G.embed_apply, map_zero, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hPA : IsProjField (fun x => G.fibreProj k (b x)) (m + 1 + k) :=
    G.isProjField_fibreProj k hbc hbK
  have hPA' : IsProjField (fun y => G.boundaryProj k (b' y)) (m + k) :=
    G.isProjField_boundaryProj k hb'c (fun y => hbK _) hb'b
  have hPP : ∀ (y : Sphere q × Disk 0) v, G.fibreProj k (b (sphereToDisk y.1, y.2))
      (G.boundaryProj k (b' y) v) = G.boundaryProj k (b' y) v := by
    intro y v
    have h : G.boundaryProj k (b' y) (G.boundaryProj k (b' y) v) = G.boundaryProj k (b' y) v :=
      hPA'.idem y v
    obtain ⟨z, -, hz⟩ := G.exists_embed_of_boundaryProj k h
    rw [← hz]
    exact G.fibreProj_embed k _ z
  have hAs : IsSubframe (fun x => G.fibreProj k (b x)) A := by
    refine ⟨?_, fun x => ?_, fun x w => G.fibreProj_embed k (b x) _⟩
    · refine continuous_clm_apply.2 fun w => ?_
      refine (G.continuous_embed k (g := b)
        (v := fun x => (F x.1 (ι w)).1) (w := fun x => (F x.1 (ι w)).2) ?_ ?_).congr fun x => rfl
      · refine (continuous_fst.comp (hΦc (EuclideanSpace.equiv (Fin k) ℝ w))).congr fun x => ?_
        change (Φ.toFun (pairSpine x.1, 0, _)).1 = _
        rw [hFz]
        rfl
      · refine (continuous_snd.comp (hΦc (EuclideanSpace.equiv (Fin k) ℝ w))).congr fun x => ?_
        change (Φ.toFun (pairSpine x.1, 0, _)).2 = _
        rw [hFz]
        rfl
    · refine (G.injective_embed k (hbK x)).comp ((hF x.1).comp ?_)
      exact Prod.mk_right_injective (0 : 𝔽) |>.comp (EuclideanSpace.equiv (Fin k) ℝ).injective
  have hSs : IsSubframe (fun x => G.fibreProj k (b x)) S := by
    refine ⟨continuous_const, fun x v w h => ?_, fun x w => ?_⟩
    · rw [hSe x, hSe x] at h
      exact (EuclideanSpace.equiv (Fin k) ℝ).injective
        (congrArg Prod.snd (G.injective_embed k (hbK x) h))
    · rw [hSe]
      exact G.fibreProj_embed k (b x) _
  have hnormal : ∀ (x : Disk q), ‖(x : 𝔼 q)‖ = 1 → ∀ w : Fin k → ℝ, (F x (0, w)).1 0 = 0 := by
    intro x hx w
    have h1 := (hFb x hx 0 w 0 rfl).2 (by
      change ⟪(0 : 𝔼 q), (x : 𝔼 q)⟫ ≤ 0
      rw [inner_zero_left])
    have h2 := (hFb x hx 0 (-w) 0 rfl).2 (by
      change ⟪(0 : 𝔼 q), (x : 𝔼 q)⟫ ≤ 0
      rw [inner_zero_left])
    have h3 : F x (0, -w) = -F x (0, w) := by
      rw [← map_neg]
      exact congrArg (F x) (Prod.ext neg_zero.symm rfl)
    rw [h3] at h2
    change 0 ≤ -(F x (0, w)).1 0 at h2
    linarith
  obtain ⟨Hd, hHc, hHi, hHm, hH0, hH1, -, hHb⟩ := exists_deforms_of_boundary
    (Q := Disk 0) (p := q) (k := k) (r := m + 1 + k) (r' := m + k) (B := ∅)
    (deformable_prod_point (deformable_handleSphere (show q - 1 + k < m + k by omega)))
    (deformable_disk_point (show q + k < m + 1 + k by omega))
    (P := fun x => G.fibreProj k (b x)) (P' := fun y => G.boundaryProj k (b' y)) (A := A) (S := S)
    hPA hPA' hPP hAs hSs (fun y w => by
      change G.boundaryProj k (b' y) (G.embed k (b' y) (F (sphereToDisk y.1) (ι w))) =
        G.embed k (b' y) (F (sphereToDisk y.1) (ι w))
      exact G.boundaryProj_embed k
        (hnormal (sphereToDisk y.1) (mem_sphere_zero_iff_norm.1 y.1.2) _))
    (fun y w => by
      rw [hSe]
      exact G.boundaryProj_embed k (x := b' y) rfl)
    (eqOn_empty _ _)
  obtain ⟨U, hUc, hUi, hUA, hUP, hU0, -, hUν⟩ := exists_ambient_transport
    (fun x => G.fibreProj k (b x)) hHc (fun w => hHi w.1 w.2) hHm
  have hUnormal : ∀ x : Disk q × Disk 0, ‖(x.1 : 𝔼 q)‖ = 1 → ∀ t v,
      G.normalFunctional k (b x) (U (x, t) v) = G.normalFunctional k (b x) v := by
    intro x hx t v
    refine hUν (G.normalFunctional k (b x)) x (fun s w => ?_) t v
    set y : Sphere q := ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ with hy
    have hxy : (sphereToDisk y, x.2) = x := Prod.ext (Subtype.ext rfl) rfl
    have h := hHb (y, x.2) s w
    rw [hxy] at h
    have hby : b' (y, x.2) = b x := congrArg b hxy
    change G.boundaryProj k (b' (y, x.2)) (Hd (x, s) w) = Hd (x, s) w at h
    rw [hby] at h
    obtain ⟨z, hz, he⟩ := G.exists_embed_of_boundaryProj k h
    rw [← he, G.normalFunctional_embed k (hbK _)]
    exact hz
  set base₀ : pairTube q p → Disk q × Disk 0 := fun z =>
    (pairFoot z, ⟨0, mem_closedBall_self zero_le_one⟩) with hbase₀
  have hbase₀c : Continuous base₀ := continuous_pairFoot.prodMk continuous_const
  set Θ₀ := pairRetract Φ with hΘ₀
  have hΘ₀e : ∀ (z : pairTube q p) X w, Θ₀.toFun (z, X, w) =
      (⟨b (base₀ z), (F (pairFoot z) (X, w)).1⟩, (F (pairFoot z) (X, w)).2) := by
    intro z X w
    change Φ.toFun (pairShrink (1, z), X, w) = _
    rw [pairShrink_one]
    exact hFe (pairFoot z) X w
  have hproj : ∀ w : pairTube q p × 𝔽 × (Fin k → ℝ),
      (Θ₀.toFun w).1.proj = b (base₀ w.1) := fun w =>
    congrArg (fun z : TangentBundle (manifoldModel (m + 1)) N × (Fin k → ℝ) => z.1.proj)
      (hΘ₀e w.1 w.2.1 w.2.2)
  set Λ : I × (pairTube q p × 𝔽 × (Fin k → ℝ)) →
      TangentBundle (manifoldModel (m + 1)) N × (Fin k → ℝ) := fun w =>
    G.transportPoint k (U (base₀ w.2.1, w.1)) (Θ₀.toFun w.2) with hΛ
  have hΛc : Continuous Λ := by
    refine G.continuous_transportPoint k (hUc.comp ?_) (Θ₀.continuous_toFun.comp continuous_snd)
      (fun w => ?_) (fun w u hu => ?_)
    · exact (hbase₀c.comp (continuous_fst.comp continuous_snd)).prodMk continuous_fst
    · rw [hproj]
      exact hbK _
    · change G.fibreProj k (Θ₀.toFun w.2).1.proj u = u at hu
      rw [hproj] at hu ⊢
      exact hUP _ _ _ hu
  have hΛlin : ∀ t (z : pairTube q p),
      ∃ F' : 𝔽 × (Fin k → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) × (Fin k → ℝ), Injective F' ∧
        (∀ y, G.embed k (b (base₀ z)) (F' y) =
          U (base₀ z, t) (G.embed k (b (base₀ z)) (F (pairFoot z) y))) ∧
        (∀ X w, Λ (t, (z, X, w)) = (⟨b (base₀ z), (F' (X, w)).1⟩, (F' (X, w)).2)) ∧
        (‖z.1.1‖ = 1 → ∀ X w, ∀ i : Fin (m + 1), i.val = 0 →
          (0 ≤ (F' (X, w)).1 i ↔ ⟪X.1, z.1.1⟫ ≤ 0)) := by
    intro t z
    obtain ⟨F', hF', he, h⟩ := G.linear_transportPoint k (hbK (base₀ z)) (hUi (base₀ z, t))
      (hUP (base₀ z) t) (hF (pairFoot z))
    refine ⟨F', hF', he, fun X w => ?_, fun hz X w i hi => ?_⟩
    · change G.transportPoint k (U (base₀ z, t)) (Θ₀.toFun (z, X, w)) = _
      rw [hΘ₀e]
      exact h (X, w)
    · have h1 : (F' (X, w)).1 0 = (F (pairFoot z) (X, w)).1 0 := by
        have h2 := hUnormal (base₀ z) hz t (G.embed k (b (base₀ z)) (F (pairFoot z) (X, w)))
        rw [← he, G.normalFunctional_embed k (hbK _), G.normalFunctional_embed k (hbK _)] at h2
        exact h2
      have h3 : i = 0 := Fin.ext hi
      rw [h3, h1]
      exact hFb (pairFoot z) hz X w 0 rfl
  have hbmem : ∀ z : pairTube q p, b (base₀ z) ∈ (manifoldModel (m + 1)).boundary N ↔
      ‖z.1.1‖ = 1 := fun z => Φ.mem_boundary_iff (pairSpine (pairFoot z))
  let Θ₁ : PairMonomorphism q p (m + 1) N k :=
    { base := fun z => b (base₀ z)
      toFun := fun w => Λ (1, w)
      continuous_toFun := hΛc.comp (continuous_const.prodMk continuous_id)
      mem_boundary_iff := hbmem
      linear := fun z => by
        obtain ⟨F', hF', -, h, hbd⟩ := hΛlin 1 z
        exact ⟨F', hF', h, hbd⟩ }
  have hstd : ∀ (z : pairTube q p) (w : Fin k → ℝ),
      Θ₁.toFun (z, (0 : 𝔽), w) = (⟨Θ₁.base z, (0 : Fin (m + 1) → ℝ)⟩, w) := by
    intro z w
    obtain ⟨F', -, he, h, -⟩ := hΛlin 1 z
    change Λ (1, (z, 0, w)) = _
    rw [h]
    have h1 : F' (0, w) = (0, w) := by
      refine G.injective_embed k (hbK (base₀ z)) ?_
      rw [he]
      set w' : 𝔼 k := (EuclideanSpace.equiv (Fin k) ℝ).symm w with hw'
      have hw : EuclideanSpace.equiv (Fin k) ℝ w' = w :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      have h2 : G.embed k (b (base₀ z)) (F (pairFoot z) (0, w)) = Hd (base₀ z, 0) w' := by
        rw [hH0]
        change _ = G.embed k (b (base₀ z)) (F (pairFoot z) (ι w'))
        rw [show ι w' = (0, w) from Prod.ext rfl hw]
      rw [h2, hUA, hH1, hSe, hw]
    exact congrArg (fun y : (Fin (m + 1) → ℝ) × (Fin k → ℝ) =>
      ((⟨b (base₀ z), y.1⟩ : TangentBundle (manifoldModel (m + 1)) N), y.2)) h1
  obtain ⟨Ψ, -, hΨ⟩ := exists_unstable_of_standard Θ₁ hstd
  have h01 : Θ₀.Homotopic Θ₁ := by
    refine homotopic_of_family Λ hΛc (fun _ z => b (base₀ z)) (fun _ z => hbmem z) (fun t z => ?_)
      (fun w => ?_) (fun _ => rfl)
    · obtain ⟨F', hF', -, h, hbd⟩ := hΛlin t z
      exact ⟨F', hF', h, hbd⟩
    · change G.transportPoint k (U (base₀ w.1, 0)) (Θ₀.toFun w) = Θ₀.toFun w
      refine G.transportPoint_of_id k (hU0 _) ?_
      rw [hproj]
      exact hbK _
  refine ⟨Ψ, ⟨⟨k, Nat.zero_le k, le_rfl, ?_⟩⟩⟩
  rw [stabilize_self]
  exact homotopic_trans hΨ (homotopic_symm (homotopic_trans (homotopic_pairRetract Φ) h01))

theorem homotopic_of_stablyHomotopic (hqp : q + p = n) (hp : 2 ≤ p)
    (Φ Ψ : PairMonomorphism q p n N 0) (h : Φ.StablyHomotopic Ψ) : Φ.Homotopic Ψ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : LocallyCompactSpace (ManifoldHalfSpace (m + 1)) :=
    (manifoldModel (m + 1)).locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (m + 1)) N
  have : CompactSpace (Disk q) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (Sphere q) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨M, hk, hl, hM⟩ := h.exists_stabilization
  obtain ⟨Kf, hKc, hK0, hK1⟩ := hM.exists_family
  choose F hF hFe hFb using fun x : Disk q × I => (Kf x.2).linear (pairSpine x.1)
  set b : Disk q × I → N := fun x => (Kf x.2).base (pairSpine x.1) with hb
  have hΦc : ∀ w : Fin M → ℝ, Continuous fun x : Disk q × I =>
      (Kf x.2).toFun (pairSpine x.1, 0, w) := fun w =>
    hKc.comp (continuous_snd.prodMk
      ((continuous_pairSpine.comp continuous_fst).prodMk continuous_const))
  have hFz : ∀ (x : Disk q × I) w, (Kf x.2).toFun (pairSpine x.1, 0, w) =
      (⟨b x, (F x (0, w)).1⟩, (F x (0, w)).2) := fun x w => hFe x 0 w
  have hbc : Continuous b := by
    refine ((FiberBundle.continuous_proj _ _).comp (continuous_fst.comp (hΦc 0))).congr fun x => ?_
    change ((Kf x.2).toFun (pairSpine x.1, 0, 0)).1.proj = b x
    rw [hFz]
  have hG : ∃ L, Nonempty (GaussMap (manifoldModel (m + 1)) (range b) L) :=
    nonempty_gaussMap (isCompact_range hbc)
  obtain ⟨L, ⟨G⟩⟩ := hG
  have hbK : ∀ x, b x ∈ range b := fun x => mem_range_self x
  set b' : Sphere q × I → N := fun y => b (sphereToDisk y.1, y.2) with hb'
  have hb'c : Continuous b' :=
    hbc.comp ((sphereToDisk.continuous.comp continuous_fst).prodMk continuous_snd)
  have hb'b : ∀ y, b' y ∈ (manifoldModel (m + 1)).boundary N := fun y =>
    ((Kf y.2).mem_boundary_iff (pairSpine (sphereToDisk y.1))).2
      (mem_sphere_zero_iff_norm.1 y.1.2)
  set ι : 𝔼 M →ₗ[ℝ] 𝔽 × (Fin M → ℝ) := LinearMap.inr ℝ _ _ ∘ₗ
    (EuclideanSpace.equiv (Fin M) ℝ).toLinearEquiv.toLinearMap with hι
  set A : Disk q × I → 𝔼 M →L[ℝ] 𝔼 (L + M) := fun x =>
    LinearMap.toContinuousLinearMap (G.embed M (b x) ∘ₗ F x ∘ₗ ι) with hA
  set S : Disk q × I → 𝔼 M →L[ℝ] 𝔼 (L + M) := fun _ =>
    LinearMap.toContinuousLinearMap
      ((EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := L) (m := M)).symm.toLinearEquiv.toLinearMap ∘ₗ
        LinearMap.inr ℝ _ _) with hS
  have hSe : ∀ x w, S x w = G.embed M (b x) (0, EuclideanSpace.equiv (Fin M) ℝ w) := by
    intro x w
    rw [G.embed_apply, map_zero, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hPA : IsProjField (fun x => G.fibreProj M (b x)) (m + 1 + M) :=
    G.isProjField_fibreProj M hbc hbK
  have hPA' : IsProjField (fun y => G.boundaryProj M (b' y)) (m + M) :=
    G.isProjField_boundaryProj M hb'c (fun y => hbK _) hb'b
  have hPP : ∀ (y : Sphere q × I) v, G.fibreProj M (b (sphereToDisk y.1, y.2))
      (G.boundaryProj M (b' y) v) = G.boundaryProj M (b' y) v := by
    intro y v
    have h : G.boundaryProj M (b' y) (G.boundaryProj M (b' y) v) = G.boundaryProj M (b' y) v :=
      hPA'.idem y v
    obtain ⟨z, -, hz⟩ := G.exists_embed_of_boundaryProj M h
    rw [← hz]
    exact G.fibreProj_embed M _ z
  have hAs : IsSubframe (fun x => G.fibreProj M (b x)) A := by
    refine ⟨?_, fun x => ?_, fun x w => G.fibreProj_embed M (b x) _⟩
    · refine continuous_clm_apply.2 fun w => ?_
      refine (G.continuous_embed M (g := b)
        (v := fun x => (F x (ι w)).1) (w := fun x => (F x (ι w)).2) ?_ ?_).congr fun x => rfl
      · refine (continuous_fst.comp (hΦc (EuclideanSpace.equiv (Fin M) ℝ w))).congr fun x => ?_
        change ((Kf x.2).toFun (pairSpine x.1, 0, _)).1 = _
        rw [hFz]
        rfl
      · refine (continuous_snd.comp (hΦc (EuclideanSpace.equiv (Fin M) ℝ w))).congr fun x => ?_
        change ((Kf x.2).toFun (pairSpine x.1, 0, _)).2 = _
        rw [hFz]
        rfl
    · refine (G.injective_embed M (hbK x)).comp ((hF x).comp ?_)
      exact Prod.mk_right_injective (0 : 𝔽) |>.comp (EuclideanSpace.equiv (Fin M) ℝ).injective
  have hSs : IsSubframe (fun x => G.fibreProj M (b x)) S := by
    refine ⟨continuous_const, fun x v w h => ?_, fun x w => ?_⟩
    · rw [hSe x, hSe x] at h
      exact (EuclideanSpace.equiv (Fin M) ℝ).injective
        (congrArg Prod.snd (G.injective_embed M (hbK x) h))
    · rw [hSe]
      exact G.fibreProj_embed M (b x) _
  have hnormal : ∀ (x : Disk q × I), ‖(x.1 : 𝔼 q)‖ = 1 → ∀ w : Fin M → ℝ,
      (F x (0, w)).1 0 = 0 := by
    intro x hx w
    have h1 := (hFb x hx 0 w 0 rfl).2 (by
      change ⟪(0 : 𝔼 q), (x.1 : 𝔼 q)⟫ ≤ 0
      rw [inner_zero_left])
    have h2 := (hFb x hx 0 (-w) 0 rfl).2 (by
      change ⟪(0 : 𝔼 q), (x.1 : 𝔼 q)⟫ ≤ 0
      rw [inner_zero_left])
    have h3 : F x (0, -w) = -F x (0, w) := by
      rw [← map_neg]
      exact congrArg (F x) (Prod.ext neg_zero.symm rfl)
    rw [h3] at h2
    change 0 ≤ -(F x (0, w)).1 0 at h2
    linarith
  have hends : EqOn A S {w | w.2 ∈ ({0, 1} : Set I)} := by
    rintro ⟨x, t⟩ ht
    have key : ∀ (Χ : PairMonomorphism q p (m + 1) N 0) (hΧ : 0 ≤ M),
        Kf t = Χ.stabilize M hΧ → A (x, t) = S (x, t) := by
      intro Χ hΧ hKt
      refine ContinuousLinearMap.ext fun w => ?_
      set w' := EuclideanSpace.equiv (Fin M) ℝ w with hw'
      have h1 := hFz (x, t) w'
      rw [show (Kf (x, t).2).toFun (pairSpine (x, t).1, 0, w') =
        (Χ.stabilize M hΧ).toFun (pairSpine x, 0, w') from by rw [← hKt],
        PairMonomorphism.stabilize_zero_apply] at h1
      obtain ⟨L₀, -, hL₀, -⟩ := Χ.linear (pairSpine x)
      have h2 : Χ.toFun (pairSpine x, 0, fun i => i.elim0) =
          (⟨Χ.base (pairSpine x), (0 : Fin (m + 1) → ℝ)⟩, fun i => i.elim0) := by
        have h0 : L₀ (0, fun i => i.elim0) = 0 := by
          rw [show ((0 : 𝔽), (fun i => i.elim0 : Fin 0 → ℝ)) = 0 from
            Prod.ext rfl (funext fun i => i.elim0), map_zero]
        refine (hL₀ 0 (fun i => i.elim0)).trans (Prod.ext ?_ (funext fun i => i.elim0))
        exact congrArg (fun a : Fin (m + 1) → ℝ =>
          (⟨Χ.base (pairSpine x), a⟩ : TangentBundle (manifoldModel (m + 1)) N))
          ((congrArg Prod.fst h0).trans Prod.fst_zero)
      have h1' := (congrArg (fun q : TangentBundle (manifoldModel (m + 1)) N × (Fin 0 → ℝ) =>
        (q.1, w')) h2).symm.trans h1
      have h3 : (F (x, t) (0, w')).1 = 0 := by
        have := (congrArg
          (fun q : TangentBundle (manifoldModel (m + 1)) N × (Fin M → ℝ) => q.1) h1').symm
        exact eq_of_heq (Bundle.TotalSpace.mk.inj this).2
      have h4 : F (x, t) (0, w') = (0, w') := Prod.ext h3
        (congrArg (fun q : TangentBundle (manifoldModel (m + 1)) N × (Fin M → ℝ) => q.2) h1').symm
      rw [hSe]
      change G.embed M (b (x, t)) (F (x, t) (ι w)) = _
      rw [show ι w = (0, w') from rfl, h4]
    rcases ht with ht | ht
    · change t = 0 at ht
      exact key Φ hk (by rw [ht, hK0])
    · change t = 1 at ht
      exact key Ψ hl (by rw [ht, hK1])
  have hbdef : Deformable (Sphere q × I) {w | w.2 ∈ ({0, 1} : Set I)} M (m + M) := by
    rcases Nat.eq_zero_or_pos q with hq | hq
    · have : IsEmpty (Sphere q) := ⟨fun s => Sphere.ne_zero s (by
        subst hq
        exact Subsingleton.elim _ _)⟩
      exact deformable_of_isEmpty _
    · exact deformable_handleSphere_ends (by omega) (by omega)
  obtain ⟨Hd, hHc, hHi, hHm, hH0, hH1, hHr, hHb⟩ := exists_deforms_of_boundary
    (Q := I) (p := q) (k := M) (r := m + 1 + M) (r' := m + M) (B := ({0, 1} : Set I)) hbdef
    (deformable_diskProd (show q + 1 + M < m + 1 + M by omega))
    (P := fun x => G.fibreProj M (b x)) (P' := fun y => G.boundaryProj M (b' y)) (A := A) (S := S)
    hPA hPA' hPP hAs hSs (fun y w => by
      change G.boundaryProj M (b' y) (G.embed M (b' y) (F (sphereToDisk y.1, y.2) (ι w))) =
        G.embed M (b' y) (F (sphereToDisk y.1, y.2) (ι w))
      exact G.boundaryProj_embed M
        (hnormal (sphereToDisk y.1, y.2) (mem_sphere_zero_iff_norm.1 y.1.2) _))
    (fun y w => by
      rw [hSe]
      exact G.boundaryProj_embed M (x := b' y) rfl)
    hends
  obtain ⟨U, hUc, hUi, hUA, hUP, -, hUid, hUν⟩ := exists_ambient_transport
    (fun x => G.fibreProj M (b x)) hHc (fun w => hHi w.1 w.2) hHm
  have hUnormal : ∀ x : Disk q × I, ‖(x.1 : 𝔼 q)‖ = 1 → ∀ t v,
      G.normalFunctional M (b x) (U (x, t) v) = G.normalFunctional M (b x) v := by
    intro x hx t v
    refine hUν (G.normalFunctional M (b x)) x (fun s w => ?_) t v
    set y : Sphere q := ⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩ with hy
    have hxy : (sphereToDisk y, x.2) = x := Prod.ext (Subtype.ext rfl) rfl
    have h := hHb (y, x.2) s w
    rw [hxy] at h
    have hby : b' (y, x.2) = b x := congrArg b hxy
    change G.boundaryProj M (b' (y, x.2)) (Hd (x, s) w) = Hd (x, s) w at h
    rw [hby] at h
    obtain ⟨z, hz, he⟩ := G.exists_embed_of_boundaryProj M h
    rw [← he, G.normalFunctional_embed M (hbK _)]
    exact hz
  set Θ₀ : I × (pairTube q p × 𝔽 × (Fin M → ℝ)) →
      TangentBundle (manifoldModel (m + 1)) N × (Fin M → ℝ) :=
    fun w => (pairRetract (Kf w.1)).toFun w.2 with hΘ₀
  have hΘ₀c : Continuous Θ₀ :=
    hKc.comp (continuous_fst.prodMk ((continuous_pairShrink.comp (continuous_const.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
  have hΘ₀e : ∀ t (z : pairTube q p) X w, Θ₀ (t, (z, X, w)) =
      (⟨b (pairFoot z, t), (F (pairFoot z, t) (X, w)).1⟩, (F (pairFoot z, t) (X, w)).2) := by
    intro t z X w
    change (Kf t).toFun (pairShrink (1, z), X, w) = _
    rw [pairShrink_one]
    exact hFe (pairFoot z, t) X w
  have hproj : ∀ t (w : pairTube q p × 𝔽 × (Fin M → ℝ)),
      (Θ₀ (t, w)).1.proj = b (pairFoot w.1, t) := fun t w =>
    congrArg (fun z : TangentBundle (manifoldModel (m + 1)) N × (Fin M → ℝ) => z.1.proj)
      (hΘ₀e t w.1 w.2.1 w.2.2)
  set Λ : I × (pairTube q p × 𝔽 × (Fin M → ℝ)) →
      TangentBundle (manifoldModel (m + 1)) N × (Fin M → ℝ) := fun w =>
    G.transportPoint M (U ((pairFoot w.2.1, w.1), 1)) (Θ₀ w) with hΛ
  have hΛc : Continuous Λ := by
    refine G.continuous_transportPoint M (hUc.comp ?_) hΘ₀c (fun w => ?_) (fun w u hu => ?_)
    · exact ((continuous_pairFoot.comp (continuous_fst.comp continuous_snd)).prodMk
        continuous_fst).prodMk continuous_const
    · change (Θ₀ (w.1, w.2)).1.proj ∈ range b
      rw [hproj]
      exact hbK _
    · change G.fibreProj M (Θ₀ (w.1, w.2)).1.proj u = u at hu
      change G.fibreProj M (Θ₀ (w.1, w.2)).1.proj (U _ u) = U _ u
      rw [hproj] at hu ⊢
      exact hUP _ _ _ hu
  have hΛstd : ∀ t (z : pairTube q p),
      ∃ F' : 𝔽 × (Fin M → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) × (Fin M → ℝ), Injective F' ∧
        (∀ w, F' (0, w) = (0, w)) ∧
        (∀ X w, Λ (t, (z, X, w)) = (⟨b (pairFoot z, t), (F' (X, w)).1⟩, (F' (X, w)).2)) ∧
        (‖z.1.1‖ = 1 → ∀ X w, ∀ i : Fin (m + 1), i.val = 0 →
          (0 ≤ (F' (X, w)).1 i ↔ ⟪X.1, z.1.1⟫ ≤ 0)) := by
    intro t z
    obtain ⟨F', hF', he, h⟩ := G.linear_transportPoint M (hbK (pairFoot z, t))
      (hUi ((pairFoot z, t), 1)) (hUP (pairFoot z, t) 1) (hF (pairFoot z, t))
    refine ⟨F', hF', fun w => ?_, fun X w => ?_, fun hz X w i hi => ?_⟩
    · refine G.injective_embed M (hbK (pairFoot z, t)) ?_
      rw [he]
      set w' : 𝔼 M := (EuclideanSpace.equiv (Fin M) ℝ).symm w with hw'
      have hw : EuclideanSpace.equiv (Fin M) ℝ w' = w :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      have h2 : G.embed M (b (pairFoot z, t)) (F (pairFoot z, t) (0, w)) =
          Hd ((pairFoot z, t), 0) w' := by
        rw [hH0]
        change _ = G.embed M (b (pairFoot z, t)) (F (pairFoot z, t) (ι w'))
        rw [show ι w' = (0, w) from Prod.ext rfl hw]
      rw [h2, hUA, hH1, hSe, hw]
    · change G.transportPoint M (U ((pairFoot z, t), 1)) (Θ₀ (t, (z, X, w))) = _
      rw [hΘ₀e]
      exact h (X, w)
    · have h1 : (F' (X, w)).1 0 = (F (pairFoot z, t) (X, w)).1 0 := by
        have h2 := hUnormal (pairFoot z, t) hz 1
          (G.embed M (b (pairFoot z, t)) (F (pairFoot z, t) (X, w)))
        rw [← he, G.normalFunctional_embed M (hbK _), G.normalFunctional_embed M (hbK _)] at h2
        exact h2
      have h3 : i = 0 := Fin.ext hi
      rw [h3, h1]
      exact hFb (pairFoot z, t) hz X w 0 rfl
  have hΛends : ∀ t : I, t = 0 ∨ t = 1 → ∀ w, Λ (t, w) = Θ₀ (t, w) := by
    intro t ht w
    refine G.transportPoint_of_id M (fun u => ?_) ?_
    · have htm : t ∈ ({0, 1} : Set I) := ht
      refine hUid (pairFoot w.1, t) (fun s => ?_) 1 u
      rw [hHr (pairFoot w.1, t) htm, hHr (pairFoot w.1, t) htm]
    · rw [hproj]
      exact hbK _
  have hres : (pairRetract Φ).Homotopic (pairRetract Ψ) := by
    have hbmem : ∀ (t : I) (z : pairTube q p),
        b (pairFoot z, t) ∈ (manifoldModel (m + 1)).boundary N ↔ ‖z.1.1‖ = 1 := fun t z =>
      (Kf t).mem_boundary_iff (pairSpine (pairFoot z))
    have hA : ∀ (t : I) (z : pairTube q p), ∃ a : 𝔽 →ₗ[ℝ] Fin (m + 1) → ℝ, Injective a ∧
        (∀ X, (Λ (t, (z, X, 0))).1 = ⟨b (pairFoot z, t), a X⟩) ∧
        (‖z.1.1‖ = 1 → ∀ X, ∀ i : Fin (m + 1), i.val = 0 → (0 ≤ a X i ↔ ⟪X.1, z.1.1⟫ ≤ 0)) := by
      intro t z
      obtain ⟨F', hF', hstd, h, hbd⟩ := hΛstd t z
      set a := LinearMap.fst ℝ _ _ ∘ₗ F' ∘ₗ LinearMap.inl ℝ _ _ with ha
      refine ⟨a, (injective_iff_map_eq_zero _).2 fun X hX => ?_,
        fun X => congrArg (fun y : TangentBundle (manifoldModel (m + 1)) N × (Fin M → ℝ) => y.1)
          (h X 0), fun hz X i hi => hbd hz X 0 i hi⟩
      set c := (F' (X, 0)).2 with hc
      have h1 : F' (X, 0) = F' (0, c) := by
        rw [hstd]
        exact Prod.ext hX rfl
      exact congrArg Prod.fst (hF' h1)
    have hzero : ∀ (Χ : PairMonomorphism q p (m + 1) N 0) (hΧ : 0 ≤ M) (t : I),
        t = 0 ∨ t = 1 → Kf t = Χ.stabilize M hΧ → ∀ z X e,
        ((Λ (t, (z, X, 0))).1, e) = (pairRetract Χ).toFun (z, X, e) := by
      intro Χ hΧ t ht hKt z X e
      rw [hΛends t ht]
      change (((Kf t).toFun (pairShrink (1, z), X, 0)).1, e) = Χ.toFun (pairShrink (1, z), X, e)
      rw [hKt, PairMonomorphism.stabilize_zero_apply,
        show (fun i : Fin 0 => i.elim0) = e from funext fun i => i.elim0]
      exact Prod.ext rfl (funext fun i => i.elim0)
    refine homotopic_of_family
      (fun w => ((Λ (w.1, (w.2.1, w.2.2.1, 0))).1, w.2.2.2)) ?_ (fun t z => b (pairFoot z, t))
      hbmem (fun t z => ?_) (fun w => hzero Φ hk 0 (Or.inl rfl) hK0 w.1 w.2.1 w.2.2)
      (fun w => hzero Ψ hl 1 (Or.inr rfl) hK1 w.1 w.2.1 w.2.2)
    · exact (continuous_fst.comp (hΛc.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_fst.comp
          (continuous_snd.comp continuous_snd)).prodMk continuous_const))))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    · obtain ⟨a, ha, h, hbd⟩ := hA t z
      refine ⟨a.prodMap LinearMap.id, Prod.map_injective.2 ⟨ha, injective_id⟩, fun X w => ?_,
        fun hz X _ i hi => hbd hz X i hi⟩
      exact congrArg (fun y : TangentBundle (manifoldModel (m + 1)) N => (y, w)) (h X :)
  exact homotopic_trans (homotopic_pairRetract Φ)
    (homotopic_trans hres (homotopic_symm (homotopic_pairRetract Ψ)))

end PairMonomorphism

end Novikov.WallSurgery
