module

public import Novikov.SmoothCobordism.Fundamental.SlideRepresents
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves
public import Novikov.SmoothCobordism.Slide.Moves

@[expose] public section

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism

universe u

open MorseFunction MorseFunction.GradientLikeField Slide Whitney LevelGroup

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {q s α β : ℕ} {x : c.total}

theorem exists_marking_smul_row {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) (i : Fin α)
    (ε : ℤˣ) (γ : FundamentalGroup c.total x) :
    ∃ m' : Marking ξ q s α β x, m'.value = m.value ∧ m'.low = m.low ∧ m'.high = m.high ∧
      (∀ b, m'.entry i b = MonoidAlgebra.single γ (ε : ℤ) * m.entry i b) ∧
      (∀ a, a ≠ i → ∀ b, m'.entry a b = m.entry a b) ∧
      ∀ u z, m'.Represents u z ↔
        m.Represents (update u i (u i * MonoidAlgebra.single γ (ε : ℤ))) z := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path x x,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = γ⁻¹ := by
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (γ⁻¹ : FundamentalGroup c.total x))
    exact ⟨ℓ, congrArg FundamentalGroup.fromPath hℓ⟩
  let m' : Marking ξ q s α β x :=
    { m with
      orient := update m.orient i ((m.orient i).smul ε)
      arc := update m.arc i (ℓ.trans (m.arc i)) }
  refine ⟨m', rfl, rfl, rfl, fun b => ?_, fun a ha b => ?_, m.represents_smul i ε γ ℓ hℓ⟩
  · let e : MonoidAlgebra ℤ (FundamentalGroup c.total x) →+
        MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
      AddMonoidHom.mulLeft (MonoidAlgebra.single γ (ε : ℤ))
    have he : Injective e := by
      refine LeftInverse.injective (g := fun y => MonoidAlgebra.single γ⁻¹ (ε : ℤ) * y) fun y => ?_
      change MonoidAlgebra.single γ⁻¹ (ε : ℤ) * (MonoidAlgebra.single γ (ε : ℤ) * y) = y
      rw [← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def, one_mul]
    change m'.entry i b = e (m.entry i b)
    unfold Marking.entry
    rw [e.map_finsum_of_injective he]
    refine finsum_congr fun p => ?_
    rw [e.map_finsum_of_injective he]
    refine finsum_congr fun hp => ?_
    have h₁ : m'.crossing i b p.1 p.2 hp = m.crossing i b p.1 p.2 hp * γ⁻¹ := by
      have harc : m'.arc i = ℓ.trans (m.arc i) := update_self i _ m.arc
      simp only [Marking.crossing, crossingElement]
      rw [harc, ← hℓ]
      exact fromPath_trans_trans ℓ _ _ _
    have h₂ : intersectionSign m'.model (m'.orient i) (m'.normal b) (m'.sphere i) p.1 p.2 =
        ε * intersectionSign m.model (m.orient i) (m.normal b) (m.sphere i) p.1 p.2 := by
      have hor : m'.orient i = (m.orient i).smul ε := update_self i _ m.orient
      simp only [intersectionSign, hor, ManifoldOrientation.smul, Units.val_mul, mul_assoc]
      rfl
    rw [h₁, h₂]
    change _ = MonoidAlgebra.single γ (ε : ℤ) * MonoidAlgebra.single _ _
    rw [MonoidAlgebra.single_mul_single, _root_.mul_inv_rev, inv_inv]
  · have harc : m'.arc a = m.arc a := update_of_ne ha _ m.arc
    have hor : m'.orient a = m.orient a := update_of_ne ha _ m.orient
    unfold Marking.entry Marking.crossing
    rw [harc, hor]

theorem vecMul_one_add_single {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → R) (i j : n) (y : R) :
    vecMul w (1 + Matrix.single i j y) = w + Pi.single j (w i * y) := by
  rw [vecMul_add, vecMul_one]
  refine congrArg (w + ·) (funext fun a => ?_)
  rw [Pi.single_apply]
  change ∑ b, w b * Matrix.single i j y b a = _
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i]
    · rw [Matrix.single_apply_same]
    · intro b _ hb
      rw [Matrix.single_apply_of_row_ne hb.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm h), mul_zero]

theorem exists_marking_add_rows [PathConnectedSpace V] [ConnectedSpace c.total]
    (hπ : ∀ v : V, Bijective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.contMDiff.continuous⟩ v))
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) (hord : ξ.IsOrdered)
    (hlow : ∀ l < q + 2, ξ.criticalOfIndex l = ∅)
    (hsep : ∀ p ∈ f.criticalPoints, f p < m.value ↔ p ∈ ξ.criticalOfIndex (q + 2))
    (hreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value) (i : Fin α)
    (a : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)) (ha : a i = 0) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s α β x),
      g.criticalPoints = f.criticalPoints ∧
      (∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f y) ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ η.IsOrdered ∧ m'.high = m.high ∧
      (∀ p ∈ g.criticalPoints, g p < m'.value ↔ p ∈ η.criticalOfIndex (q + 2)) ∧
      (∀ p ∈ g.criticalPoints, g p ≠ m'.value) ∧
      (∀ b, m'.entry i b = m.entry i b + ∑ j, a j * m.entry j b) ∧
      ∀ z, m.Represents (Pi.single i 1 + a) z → m'.Represents (Pi.single i 1) z := by
  classical
  have hlr : Reflects ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ := by
    intro v p hp
    have h1 := (injective_iff_map_eq_one _).1 (hπ v).1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hp))
    exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath h1)
  have hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v) := fun v => (hπ v).2
  let St : Matrix (Fin α) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x)) → Prop :=
    fun T => ∃ (g : c.MorseFunction) (η : g.GradientLikeField) (m' : Marking η q s α β x),
      g.criticalPoints = f.criticalPoints ∧
      (∀ᶠ y in 𝓝ˢ ((cobordismModel (k + 1)).boundary c.total), g y = f y) ∧
      (∀ l, η.criticalOfIndex l = ξ.criticalOfIndex l) ∧ η.IsOrdered ∧ m'.high = m.high ∧
      (∀ p ∈ g.criticalPoints, g p < m'.value ↔ p ∈ η.criticalOfIndex (q + 2)) ∧
      (∀ p ∈ g.criticalPoints, g p ≠ m'.value) ∧
      (∀ d b, m'.entry d b = ∑ e, T d e * m.entry e b) ∧
      ∀ w z, m.Represents (vecMul w T) z → m'.Represents w z
  have hmul : ∀ (j : Fin α) y (T : Matrix (Fin α) (Fin α)
      (MonoidAlgebra ℤ (FundamentalGroup c.total x))) d e,
      ((1 + Matrix.single i j y) * T) d e = if d = i then T i e + y * T j e else T d e := by
    intro j y T d e
    rw [add_mul, one_mul, Matrix.add_apply]
    split_ifs with h
    · rw [h, Matrix.single_mul_apply_same]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, add_zero]
  have hunit : ∀ j, j ≠ i → ∀ (ε : ℤˣ) (γ : FundamentalGroup c.total x) T, St T →
      St ((1 + Matrix.single i j (MonoidAlgebra.single γ (ε : ℤ))) * T) := by
    rintro j hj ε γ T ⟨g, η, m', hc, hbd, hidx, ho, hhigh, hs, hr, hM, hR⟩
    obtain ⟨m₁, hv₁, hl₁, hh₁, hrow₁, hoth₁, hR₁⟩ := exists_marking_smul_row m' j ε γ
    obtain ⟨g₂, η₂, m₂, hc₂, hbd₂, hidx₂, ho₂, hl₂, hh₂, hs₂, hr₂, he₂, hR₂⟩ :=
      HandleSlide.exists_handle_slide_represents hlr hls m₁ ho
        (fun p _ l hl => not_lt.1 fun h => by
          rw [hidx, hlow l h] at hl
          exact hl)
        (by rwa [hv₁]) (by rwa [hv₁]) hj.symm
    obtain ⟨m₃, hv₃, hl₃, hh₃, hrow₃, hoth₃, hR₃⟩ := exists_marking_smul_row m₂ j ε γ⁻¹
    have hcancel : ∀ y : MonoidAlgebra ℤ (FundamentalGroup c.total x),
        MonoidAlgebra.single γ⁻¹ (ε : ℤ) * (MonoidAlgebra.single γ (ε : ℤ) * y) = y := by
      intro y
      rw [← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def, one_mul]
    have hcancel' : MonoidAlgebra.single γ⁻¹ (ε : ℤ) * MonoidAlgebra.single γ (ε : ℤ) =
        (1 : MonoidAlgebra ℤ (FundamentalGroup c.total x)) := by
      simpa using hcancel 1
    refine ⟨g₂, η₂, m₃, hc₂.trans hc, ?_, fun l => (hidx₂ l).trans (hidx l), ho₂,
      hh₃.trans (hh₂.trans (hh₁.trans hhigh)), by rwa [hv₃], by rwa [hv₃], fun d b => ?_,
      fun w z hz => ?_⟩
    · filter_upwards [hbd₂, hbd] with y h₁ h₂ using h₁.trans h₂
    · have hbase : ∀ d, ∑ e, ((1 + Matrix.single i j (MonoidAlgebra.single γ (ε : ℤ))) * T) d e *
          m.entry e b = if d = i then m'.entry i b +
            MonoidAlgebra.single γ (ε : ℤ) * m'.entry j b else m'.entry d b := by
        intro d
        simp only [hmul]
        split_ifs with h
        · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hM]
        · exact (hM d b).symm
      rw [hbase]
      rcases eq_or_ne d j with rfl | hdj
      · rw [hrow₃, he₂, ite_eq_right hj, hrow₁, hcancel, ite_eq_right hj]
      rw [hoth₃ d hdj, he₂]
      rcases eq_or_ne d i with rfl | hdi
      · rw [ite_eq_left rfl, hoth₁ d hdj, hrow₁, ite_eq_left rfl]
      · rw [ite_eq_right hdi, hoth₁ d hdj, ite_eq_right hdi]
    · rw [← vecMul_vecMul, vecMul_one_add_single] at hz
      have h1 := hR _ _ hz
      rw [hR₃]
      set u2 := update w j (w j * MonoidAlgebra.single γ⁻¹ (ε : ℤ)) with hu2
      set u1 := vecMul u2 (1 + Matrix.single i j 1) with hu1
      have h2 : m₁.Represents u1 z := by
        rw [hR₁]
        have e : update u1 j (u1 j * MonoidAlgebra.single γ (ε : ℤ)) =
            w + Pi.single j (w i * MonoidAlgebra.single γ (ε : ℤ)) := by
          have hu1' : u1 = u2 + Pi.single j (u2 i) := by
            rw [hu1, vecMul_one_add_single, mul_one]
          have hi : u2 i = w i := update_of_ne hj.symm _ _
          funext d
          rcases eq_or_ne d j with rfl | hdj
          · rw [update_self, hu1', Pi.add_apply, Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_same, hi, show u2 d = w d * MonoidAlgebra.single γ⁻¹ (ε : ℤ) from
              update_self _ _ _, add_mul, mul_assoc, hcancel', mul_one]
          · rw [update_of_ne hdj, hu1', Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hdj,
              Pi.single_eq_of_ne hdj, show u2 d = w d from update_of_ne hdj _ _]
        rwa [e]
      have h3 := hR₂ _ _ h2
      have e : vecMul u1 (1 - Matrix.single i j 1) = u2 := by
        rw [hu1, vecMul_vecMul]
        have e' : (1 + Matrix.single i j (1 : MonoidAlgebra ℤ (FundamentalGroup c.total x))) *
            (1 - Matrix.single i j 1) = 1 := by
          rw [add_mul, one_mul, mul_sub, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hj,
            sub_zero, sub_add_cancel]
        rw [e', vecMul_one]
      rwa [e] at h3
  have hadd : ∀ j, j ≠ i → ∀ y z (T : Matrix (Fin α) (Fin α)
      (MonoidAlgebra ℤ (FundamentalGroup c.total x))),
      (1 + Matrix.single i j z) * ((1 + Matrix.single i j y) * T) =
        (1 + Matrix.single i j (y + z)) * T := by
    intro j hj y z T
    rw [← mul_assoc]
    refine congrArg (· * T) ?_
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hj, add_zero,
      Matrix.single_add]
    abel
  have hzero : ∀ j (T : Matrix (Fin α) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x))),
      (1 + Matrix.single i j 0) * T = T := fun j T => by
    rw [Matrix.single_zero, add_zero, one_mul]
  have hall : ∀ j, j ≠ i → ∀ y T, St T → St ((1 + Matrix.single i j y) * T) := by
    intro j hj y
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      intro T h
      rwa [hzero]
    | add y z hy hz =>
      intro T h
      rw [← hadd j hj]
      exact hz _ (hy T h)
    | single γ n =>
      induction n using Int.induction_on with
      | zero =>
        intro T h
        rwa [MonoidAlgebra.single_zero, hzero]
      | succ n ih =>
        intro T h
        rw [MonoidAlgebra.single_add, ← hadd j hj]
        exact hunit j hj 1 γ _ (ih T h)
      | pred n ih =>
        intro T h
        rw [sub_eq_add_neg, MonoidAlgebra.single_add, ← hadd j hj]
        exact hunit j hj (-1) γ _ (ih T h)
  have hsum : ∀ t : Finset (Fin α), St (1 + ∑ j ∈ t, Matrix.single i j (a j)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, add_zero]
      refine ⟨f, ξ, m, rfl, Eventually.of_forall fun _ => rfl, fun _ => rfl, hord, rfl, hsep,
        hreg, fun d b => ?_, fun w z h => ?_⟩
      · exact (congrFun₂ (Matrix.one_mul (Matrix.of m.entry)) d b).symm
      · rwa [vecMul_one] at h
    | insert j t hjt ih =>
      rcases eq_or_ne j i with rfl | hj
      · rw [Finset.sum_insert hjt, ha, Matrix.single_zero, zero_add]
        exact ih
      have e : (1 + Matrix.single i j (a j)) * (1 + ∑ l ∈ t, Matrix.single i l (a l)) =
          1 + ∑ l ∈ insert j t, Matrix.single i l (a l) := by
        have h0 : Matrix.single i j (a j) * ∑ l ∈ t, Matrix.single i l (a l) = 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_eq_zero fun l _ => Matrix.single_mul_single_of_ne _ _ _ _ hj _
        rw [add_mul, one_mul, mul_add, mul_one, h0, add_zero, Finset.sum_insert hjt]
        abel
      rw [← e]
      exact hall j hj _ _ ih
  obtain ⟨g, η, m', hc, hbd, hidx, ho, hhigh, hs, hr, hM, hR⟩ := hsum Finset.univ
  have hrow : ∀ e, (1 + ∑ j, Matrix.single i j (a j)) i e =
      (Pi.single i 1 + a : Fin α → _) e := by
    intro e
    rw [Matrix.add_apply, Matrix.sum_apply, Pi.add_apply]
    have h1 : (1 : Matrix (Fin α) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) i e =
        (Pi.single i 1 : Fin α → _) e := by
      rw [Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    rw [h1, Finset.sum_eq_single e]
    · rw [Matrix.single_apply_same]
    · exact fun l _ hl => Matrix.single_apply_of_col_ne _ _ hl _
    · exact fun h => absurd (Finset.mem_univ _) h
  refine ⟨g, η, m', hc, hbd, hidx, ho, hhigh, hs, hr, fun b => ?_, fun z hz => hR _ _ ?_⟩
  · rw [hM]
    simp only [hrow, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · exact fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · have e : vecMul (Pi.single i 1) (1 + ∑ j, Matrix.single i j (a j)) =
        (Pi.single i 1 + a : Fin α → _) := by
      rw [single_one_vecMul]
      exact funext hrow
    rwa [e]

end Novikov.SmoothCobordism.RelativeCobordism
