module

public import Novikov.ChainSubmoduleQuotient
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

namespace Novikov

variable {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ}

abbrev chainD (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j : ℕ) : C.X i →ₗ[ℚ] C.X j := (C.d i j).hom

theorem chainD_chainD (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i j l : ℕ) (x : C.X i) :
    chainD C j l (chainD C i j x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d i j l) x

theorem chainD_zero (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (x : C.X 0) : chainD C 0 (0 - 1) x = 0 := by
  change (C.d 0 0).hom x = 0
  rw [C.shape 0 0 (by simp)]
  rfl

structure ThomEquivalence (k : ℕ) (f : ∀ m, C.X (k + m) →ₗ[ℚ] D.X m)
    (P : ChainSubmodule C) (Q : ChainSubmodule D) : Prop where
  maps : ∀ m, ∀ z ∈ P.degree (k + m), f m z ∈ Q.degree m
  comm : ∀ m, ∀ z ∈ P.degree (k + (m + 1)),
    chainD D (m + 1) m (f (m + 1) z) = f m (chainD C (k + m + 1) (k + m) z)
  low : ∀ n < k, ∀ z ∈ P.degree n, chainD C n (n - 1) z = 0 →
    ∃ w ∈ P.degree (n + 1), chainD C (n + 1) n w = z
  surj : ∀ m, ∀ y ∈ Q.degree m, chainD D m (m - 1) y = 0 →
    ∃ z ∈ P.degree (k + m), chainD C (k + m) (k + m - 1) z = 0 ∧
      ∃ w ∈ Q.degree (m + 1), chainD D (m + 1) m w = f m z - y
  inj : ∀ m, ∀ z ∈ P.degree (k + m), chainD C (k + m) (k + m - 1) z = 0 →
    (∃ w ∈ Q.degree (m + 1), chainD D (m + 1) m w = f m z) →
    ∃ v ∈ P.degree (k + m + 1), chainD C (k + m + 1) (k + m) v = z

namespace ThomEquivalence

variable {k : ℕ} {f : ∀ m, C.X (k + m) →ₗ[ℚ] D.X m} {P P₁ P₂ : ChainSubmodule C}
  {Q Q₁ Q₂ : ChainSubmodule D}

theorem sup (hI : ThomEquivalence k f (P₁.inf P₂) (Q₁.inf Q₂)) (h₁ : ThomEquivalence k f P₁ Q₁)
    (h₂ : ThomEquivalence k f P₂ Q₂) : ThomEquivalence k f (P₁.sup P₂) (Q₁.sup Q₂) where
  maps m z hz := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_, h₁.maps m a ha, _, h₂.maps m b hb, rfl⟩
  comm m z hz := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    simp only [map_add, h₁.comm m a ha, h₂.comm m b hb]
  low n hn z hz hc := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    have hab : chainD C n (n - 1) a = -chainD C n (n - 1) b := by
      rw [map_add] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have key : ∃ e ∈ (P₁.inf P₂).degree n, chainD C n (n - 1) e = chainD C n (n - 1) a := by
      cases n with
      | zero => exact ⟨0, zero_mem _, by rw [map_zero, chainD_zero]⟩
      | succ n =>
        change ∃ e ∈ (P₁.inf P₂).degree (n + 1), chainD C (n + 1) n e = chainD C (n + 1) n a
        have hm : chainD C (n + 1) n a ∈ (P₁.inf P₂).degree n := by
          refine ⟨P₁.boundary_mem n a ha, ?_⟩
          change chainD C (n + 1) n a = -chainD C (n + 1) n b at hab
          rw [hab]
          exact neg_mem (P₂.boundary_mem n b hb)
        exact hI.low n (by omega) _ hm (chainD_chainD C _ _ _ _)
    obtain ⟨e, he, hde⟩ := key
    obtain ⟨v, hv, hdv⟩ := h₁.low n hn (a - e) (sub_mem ha he.1) (by rw [map_sub, hde, sub_self])
    obtain ⟨v', hv', hdv'⟩ := h₂.low n hn (b + e) (add_mem hb he.2) (by
      rw [map_add, hde, hab, add_neg_cancel])
    exact ⟨v + v', Submodule.mem_sup.mpr ⟨v, hv, v', hv', rfl⟩, by
      rw [map_add, hdv, hdv']
      abel⟩
  surj m y hy hc := by
    cases m with
    | zero =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨z, hz, hzc, w, hw, hdw⟩ := h₁.surj 0 a ha (chainD_zero D _)
      obtain ⟨z', hz', hzc', w', hw', hdw'⟩ := h₂.surj 0 b hb (chainD_zero D _)
      refine ⟨z + z', Submodule.mem_sup.mpr ⟨z, hz, z', hz', rfl⟩, by rw [map_add, hzc, hzc']; exact add_zero _,
        w + w', Submodule.mem_sup.mpr ⟨w, hw, w', hw', rfl⟩, ?_⟩
      rw [map_add, hdw, hdw', map_add]
      abel
    | succ m =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
      change chainD D (m + 1) m (a + b) = 0 at hc
      rw [map_add] at hc
      have hab : chainD D (m + 1) m a = -chainD D (m + 1) m b := eq_neg_of_add_eq_zero_left hc
      have hm : chainD D (m + 1) m a ∈ (Q₁.inf Q₂).degree m := by
        refine ⟨Q₁.boundary_mem m a ha, ?_⟩
        rw [hab]
        exact neg_mem (Q₂.boundary_mem m b hb)
      obtain ⟨z₁, hz₁, hz₁c, w₁, hw₁, hdw₁⟩ := hI.surj m _ hm (chainD_chainD D _ _ _ _)
      have e₁ : chainD D (m + 1) m (a + w₁) = f m z₁ := by
        rw [map_add, hdw₁]
        abel
      have e₂ : chainD D (m + 1) m (b - w₁) = f m (-z₁) := by
        rw [map_sub, hdw₁, map_neg, hab]
        abel
      obtain ⟨c₁, hc₁, hdc₁⟩ := h₁.inj m z₁ hz₁.1 hz₁c ⟨a + w₁, add_mem ha hw₁.1, e₁⟩
      obtain ⟨c₂, hc₂, hdc₂⟩ := h₂.inj m (-z₁) (neg_mem hz₁.2) (by rw [map_neg, hz₁c, neg_zero])
        ⟨b - w₁, sub_mem hb hw₁.2, e₂⟩
      have g₁ : chainD D (m + 1) m (f (m + 1) c₁ - (a + w₁)) = 0 := by
        rw [map_sub, h₁.comm m c₁ hc₁, hdc₁, e₁, sub_self]
      have g₂ : chainD D (m + 1) m (f (m + 1) c₂ - (b - w₁)) = 0 := by
        rw [map_sub, h₂.comm m c₂ hc₂, hdc₂, e₂, sub_self]
      obtain ⟨x₁, hx₁, hx₁c, t₁, ht₁, hdt₁⟩ :=
        h₁.surj (m + 1) _ (sub_mem (h₁.maps _ c₁ hc₁) (add_mem ha hw₁.1)) g₁
      obtain ⟨x₂, hx₂, hx₂c, t₂, ht₂, hdt₂⟩ :=
        h₂.surj (m + 1) _ (sub_mem (h₂.maps _ c₂ hc₂) (sub_mem hb hw₁.2)) g₂
      refine ⟨(c₁ - x₁) + (c₂ - x₂), Submodule.mem_sup.mpr ⟨_, sub_mem hc₁ hx₁, _, sub_mem hc₂ hx₂, rfl⟩,
        ?_, -(t₁ + t₂), neg_mem (Submodule.mem_sup.mpr ⟨t₁, ht₁, t₂, ht₂, rfl⟩), ?_⟩
      · change chainD C (k + m + 1) (k + m) ((c₁ - x₁) + (c₂ - x₂)) = 0
        change chainD C (k + m + 1) (k + m) x₁ = 0 at hx₁c
        change chainD C (k + m + 1) (k + m) x₂ = 0 at hx₂c
        rw [map_add, map_sub, map_sub, hdc₁, hdc₂, hx₁c, hx₂c]
        abel
      · rw [map_neg, map_add, hdt₁, hdt₂]
        simp only [map_add, map_sub]
        abel
  inj m z hz hc hb := by
    obtain ⟨a, ha, b, hb', rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
    have hab : chainD C (k + m) (k + m - 1) a = -chainD C (k + m) (k + m - 1) b := by
      rw [map_add] at hc
      exact eq_neg_of_add_eq_zero_left hc
    have ht : f m a - chainD D (m + 1) m w₁ = -(f m b - chainD D (m + 1) m w₂) := by
      rw [map_add, map_add] at hdw
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (chainD D (m + 1) m w₂), hdw]
    have key : ∃ e ∈ (P₁.inf P₂).degree (k + m),
        chainD C (k + m) (k + m - 1) e = chainD C (k + m) (k + m - 1) a ∧
        chainD D m (m - 1) (f m a - chainD D (m + 1) m w₁ - f m e) = 0 := by
      cases m with
      | zero =>
        cases k with
        | zero =>
          exact ⟨0, zero_mem _, by rw [map_zero]; exact (chainD_zero C _).symm, chainD_zero D _⟩
        | succ k =>
          change ∃ e ∈ (P₁.inf P₂).degree (k + 1), chainD C (k + 1) k e = chainD C (k + 1) k a ∧ _
          have hm : chainD C (k + 1) k a ∈ (P₁.inf P₂).degree k := by
            refine ⟨P₁.boundary_mem k a ha, ?_⟩
            change chainD C (k + 1) k a = -chainD C (k + 1) k b at hab
            rw [hab]
            exact neg_mem (P₂.boundary_mem k b hb')
          obtain ⟨e, he, hde⟩ := hI.low k (by omega) _ hm (chainD_chainD C _ _ _ _)
          exact ⟨e, he, hde, chainD_zero D _⟩
      | succ m =>
        change ∃ e ∈ (P₁.inf P₂).degree (k + m + 1),
          chainD C (k + m + 1) (k + m) e = chainD C (k + m + 1) (k + m) a ∧
          chainD D (m + 1) m (f (m + 1) a - chainD D (m + 2) (m + 1) w₁ - f (m + 1) e) = 0
        change chainD C (k + m + 1) (k + m) a = -chainD C (k + m + 1) (k + m) b at hab
        have hm : chainD C (k + m + 1) (k + m) a ∈ (P₁.inf P₂).degree (k + m) := by
          refine ⟨P₁.boundary_mem _ a ha, ?_⟩
          rw [hab]
          exact neg_mem (P₂.boundary_mem _ b hb')
        have hfa : chainD D (m + 1) m (f (m + 1) a) = f m (chainD C (k + m + 1) (k + m) a) :=
          h₁.comm m a ha
        have hbd : ∃ u ∈ (Q₁.inf Q₂).degree (m + 1),
            chainD D (m + 1) m u = f m (chainD C (k + m + 1) (k + m) a) := by
          refine ⟨f (m + 1) a - chainD D (m + 2) (m + 1) w₁,
            ⟨sub_mem (h₁.maps _ a ha) (Q₁.boundary_mem _ w₁ hw₁), ?_⟩, ?_⟩
          · change f (m + 1) a - chainD D (m + 2) (m + 1) w₁ ∈ Q₂.degree (m + 1)
            rw [show f (m + 1) a - chainD D (m + 2) (m + 1) w₁ =
              -(f (m + 1) b - chainD D (m + 2) (m + 1) w₂) from ht]
            exact neg_mem (sub_mem (h₂.maps _ b hb') (Q₂.boundary_mem _ w₂ hw₂))
          · rw [map_sub, hfa, chainD_chainD, sub_zero]
        have hcyc : chainD C (k + m) (k + m - 1) (chainD C (k + m + 1) (k + m) a) = 0 :=
          chainD_chainD C _ _ _ _
        obtain ⟨e, he, hde⟩ := hI.inj m _ hm hcyc hbd
        refine ⟨e, he, hde, ?_⟩
        have hfe : chainD D (m + 1) m (f (m + 1) e) = f m (chainD C (k + m + 1) (k + m) a) := by
          rw [h₁.comm m e he.1, hde]
        rw [map_sub, map_sub, hfa, chainD_chainD, sub_zero, hfe, sub_self]
    obtain ⟨e, he, hde, htc⟩ := key
    have htm : f m a - chainD D (m + 1) m w₁ - f m e ∈ (Q₁.inf Q₂).degree m := by
      refine ⟨sub_mem (sub_mem (h₁.maps _ a ha) (Q₁.boundary_mem _ w₁ hw₁)) (h₁.maps _ e he.1), ?_⟩
      change f m a - chainD D (m + 1) m w₁ - f m e ∈ Q₂.degree m
      rw [ht]
      exact sub_mem (neg_mem (sub_mem (h₂.maps _ b hb') (Q₂.boundary_mem _ w₂ hw₂)))
        (h₂.maps _ e he.2)
    obtain ⟨z₁, hz₁, hz₁c, s, hs, hds⟩ := hI.surj m _ htm htc
    have hac : chainD C (k + m) (k + m - 1) (a - e - z₁) = 0 := by
      rw [map_sub, map_sub, hde, sub_self, hz₁c, sub_zero]
    have hbc : chainD C (k + m) (k + m - 1) (b + e + z₁) = 0 := by
      rw [map_add, map_add, hde, hz₁c, add_zero, hab, add_neg_cancel]
    have e₁ : chainD D (m + 1) m (w₁ - s) = f m (a - e - z₁) := by
      rw [map_sub, hds, map_sub, map_sub]
      abel
    have e₂ : chainD D (m + 1) m (w₂ + s) = f m (b + e + z₁) := by
      rw [map_add, map_add] at hdw
      rw [map_add, hds, map_add, map_add, eq_sub_of_add_eq' hdw]
      abel
    obtain ⟨v₁, hv₁, hdv₁⟩ := h₁.inj m _ (sub_mem (sub_mem ha he.1) hz₁.1) hac
      ⟨w₁ - s, sub_mem hw₁ hs.1, e₁⟩
    obtain ⟨v₂, hv₂, hdv₂⟩ := h₂.inj m _ (add_mem (add_mem hb' he.2) hz₁.2) hbc
      ⟨w₂ + s, add_mem hw₂ hs.2, e₂⟩
    exact ⟨v₁ + v₂, Submodule.mem_sup.mpr ⟨v₁, hv₁, v₂, hv₂, rfl⟩, by
      rw [map_add, hdv₁, hdv₂]
      abel⟩

theorem congr {f' : ∀ m, C.X (k + m) →ₗ[ℚ] D.X m} (h : ThomEquivalence k f P Q)
    (maps : ∀ m, ∀ z ∈ P.degree (k + m), f' m z ∈ Q.degree m)
    (comm : ∀ m, ∀ z ∈ P.degree (k + (m + 1)),
      chainD D (m + 1) m (f' (m + 1) z) = f' m (chainD C (k + m + 1) (k + m) z))
    (homotopic : ∀ m, ∀ z ∈ P.degree (k + m), chainD C (k + m) (k + m - 1) z = 0 →
      ∃ t ∈ Q.degree (m + 1), chainD D (m + 1) m t = f' m z - f m z) :
    ThomEquivalence k f' P Q where
  maps := maps
  comm := comm
  low := h.low
  surj m y hy hc := by
    obtain ⟨z, hz, hzc, w, hw, hdw⟩ := h.surj m y hy hc
    obtain ⟨t, ht, hdt⟩ := homotopic m z hz hzc
    exact ⟨z, hz, hzc, w + t, add_mem hw ht, by rw [map_add, hdw, hdt]; abel⟩
  inj m z hz hc hb := by
    obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨t, ht, hdt⟩ := homotopic m z hz hc
    exact h.inj m z hz hc ⟨w - t, sub_mem hw ht, by rw [map_sub, hdw, hdt]; abel⟩

end ThomEquivalence

structure SmallChains (P R : ChainSubmodule C) : Prop where
  le : ∀ n, P.degree n ≤ R.degree n
  lift : ∀ n, ∀ z ∈ R.degree n, chainD C n (n - 1) z = 0 →
    ∃ z' ∈ P.degree n, chainD C n (n - 1) z' = 0 ∧
      ∃ w ∈ R.degree (n + 1), chainD C (n + 1) n w = z - z'
  reflect : ∀ n, ∀ z ∈ P.degree n, (∃ w ∈ R.degree (n + 1), chainD C (n + 1) n w = z) →
    ∃ w ∈ P.degree (n + 1), chainD C (n + 1) n w = z

theorem ThomEquivalence.of_small {k : ℕ} {f : ∀ m, C.X (k + m) →ₗ[ℚ] D.X m}
    {P R : ChainSubmodule C} {Q S : ChainSubmodule D} (h : ThomEquivalence k f P Q)
    (hP : SmallChains P R) (hQ : SmallChains Q S)
    (maps : ∀ m, ∀ z ∈ R.degree (k + m), f m z ∈ S.degree m)
    (comm : ∀ m, ∀ z ∈ R.degree (k + (m + 1)),
      chainD D (m + 1) m (f (m + 1) z) = f m (chainD C (k + m + 1) (k + m) z)) :
    ThomEquivalence k f R S where
  maps := maps
  comm := comm
  low n hn z hz hc := by
    obtain ⟨z', hz', hz'c, w, hw, hdw⟩ := hP.lift n z hz hc
    obtain ⟨v, hv, hdv⟩ := h.low n hn z' hz' hz'c
    exact ⟨w + v, add_mem hw (hP.le _ hv), by rw [map_add, hdw, hdv, sub_add_cancel]⟩
  surj m y hy hc := by
    obtain ⟨y', hy', hy'c, t, ht, hdt⟩ := hQ.lift m y hy hc
    obtain ⟨z, hz, hzc, w, hw, hdw⟩ := h.surj m y' hy' hy'c
    exact ⟨z, hP.le _ hz, hzc, w - t, sub_mem (hQ.le _ hw) ht, by
      rw [map_sub, hdw, hdt]
      abel⟩
  inj m z hz hc hb := by
    obtain ⟨z', hz', hz'c, w, hw, hdw⟩ := hP.lift (k + m) z hz hc
    obtain ⟨u, hu, hdu⟩ := hb
    have hfw : chainD D (m + 1) m (f (m + 1) w) = f m z - f m z' := by
      rw [comm m w hw]
      exact (congrArg (f m) hdw).trans (map_sub (f m) _ _)
    have hb' : ∃ u' ∈ S.degree (m + 1), chainD D (m + 1) m u' = f m z' :=
      ⟨u - f (m + 1) w, sub_mem hu (maps (m + 1) w hw), by
        rw [map_sub, hdu, hfw, sub_sub_cancel]⟩
    obtain ⟨u', hu', hdu'⟩ := hQ.reflect m _ (h.maps m z' hz') hb'
    obtain ⟨v, hv, hdv⟩ := h.inj m z' hz' hz'c ⟨u', hu', hdu'⟩
    exact ⟨w + v, add_mem hw (hP.le _ hv), by rw [map_add, hdw, hdv, sub_add_cancel]⟩

theorem ThomEquivalence.of_range {k : ℕ} {C₀ D₀ : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {f : ∀ m, C.X (k + m) →ₗ[ℚ] D.X m} {f₀ : ∀ m, C₀.X (k + m) →ₗ[ℚ] D₀.X m}
    (g : C₀ ⟶ C) (h : D₀ ⟶ D) (hg : ∀ n, Function.Injective (g.f n))
    (hh : ∀ n, Function.Injective (h.f n)) {P : ChainSubmodule C} {Q : ChainSubmodule D}
    (hP : ∀ n, LinearMap.range (g.f n).hom = P.degree n)
    (hQ : ∀ n, LinearMap.range (h.f n).hom = Q.degree n)
    (square : ∀ m x, f m (g.f (k + m) x) = h.f m (f₀ m x))
    (e : ThomEquivalence k f₀ (C := C₀) (D := D₀) ⟨fun _ => ⊤, fun _ _ _ => trivial⟩
      ⟨fun _ => ⊤, fun _ _ _ => trivial⟩) : ThomEquivalence k f P Q := by
  have hmem (n : ℕ) (x : C₀.X n) : g.f n x ∈ P.degree n := hP n ▸ ⟨x, rfl⟩
  have hmem' (n : ℕ) (x : D₀.X n) : h.f n x ∈ Q.degree n := hQ n ▸ ⟨x, rfl⟩
  have hex (n : ℕ) (z : C.X n) (hz : z ∈ P.degree n) : ∃ x : C₀.X n, g.f n x = z := by
    rw [← hP n] at hz
    exact hz
  have hex' (n : ℕ) (z : D.X n) (hz : z ∈ Q.degree n) : ∃ x : D₀.X n, h.f n x = z := by
    rw [← hQ n] at hz
    exact hz
  have gd (i j : ℕ) (x : C₀.X i) : chainD C i j (g.f i x) = g.f j (chainD C₀ i j x) :=
    ConcreteCategory.congr_hom (g.comm i j) x
  have hd (i j : ℕ) (x : D₀.X i) : chainD D i j (h.f i x) = h.f j (chainD D₀ i j x) :=
    ConcreteCategory.congr_hom (h.comm i j) x
  have gc (i j : ℕ) (x : C₀.X i) (hx : chainD C i j (g.f i x) = 0) : chainD C₀ i j x = 0 :=
    hg j (((gd i j x).symm.trans hx).trans (map_zero (g.f j).hom).symm)
  have hc' (i j : ℕ) (x : D₀.X i) (hx : chainD D i j (h.f i x) = 0) : chainD D₀ i j x = 0 :=
    hh j (((hd i j x).symm.trans hx).trans (map_zero (h.f j).hom).symm)
  refine ⟨fun m z hz => ?_, fun m z hz => ?_, fun n hn z hz hc => ?_, fun m y hy hc => ?_,
    fun m z hz hc hb => ?_⟩
  · obtain ⟨x, rfl⟩ := hex _ z hz
    rw [square]
    exact hmem' _ _
  · obtain ⟨x, rfl⟩ := hex _ z hz
    rw [square, hd, e.comm m x trivial]
    exact (square _ _).symm.trans (congrArg (f m) (gd _ _ x).symm)
  · obtain ⟨x, rfl⟩ := hex _ z hz
    obtain ⟨w, -, hw⟩ := e.low n hn x trivial (gc _ _ x hc)
    exact ⟨g.f _ w, hmem _ w, by rw [gd, hw]⟩
  · obtain ⟨x, rfl⟩ := hex' _ y hy
    obtain ⟨z, -, hz, w, -, hw⟩ := e.surj m x trivial (hc' _ _ x hc)
    refine ⟨g.f _ z, hmem _ z, by rw [gd, hz, map_zero], h.f _ w, hmem' _ w, ?_⟩
    rw [hd, hw, square]
    exact map_sub (h.f m).hom _ _
  · obtain ⟨x, rfl⟩ := hex _ z hz
    obtain ⟨u, hu, hdu⟩ := hb
    obtain ⟨w, rfl⟩ := hex' _ u hu
    have hw : chainD D₀ (m + 1) m w = f₀ m x :=
      hh m ((hd _ _ w).symm.trans (hdu.trans (square m x)))
    obtain ⟨v, -, hv⟩ := e.inj m x trivial (gc _ _ x hc) ⟨w, trivial, hw⟩
    exact ⟨g.f _ v, hmem _ v, by rw [gd, hv]⟩

theorem SmallChains.of_quasiIso {C₀ E : ChainComplex (ModuleCat.{0} ℚ) ℕ} (j : C₀ ⟶ E) [QuasiIso j]
    (e : E ⟶ C) (hj : ∀ n, Function.Injective (j.f n)) (he : ∀ n, Function.Injective (e.f n))
    {P R : ChainSubmodule C} (hP : ∀ n, LinearMap.range ((j ≫ e).f n).hom = P.degree n)
    (hR : ∀ n, LinearMap.range (e.f n).hom = R.degree n) : SmallChains P R := by
  have jd (i l : ℕ) (x : C₀.X i) : chainD E i l (j.f i x) = j.f l (chainD C₀ i l x) :=
    ConcreteCategory.congr_hom (j.comm i l) x
  have ed (i l : ℕ) (x : E.X i) : chainD C i l (e.f i x) = e.f l (chainD E i l x) :=
    ConcreteCategory.congr_hom (e.comm i l) x
  have ec (i l : ℕ) (x : E.X i) (h : chainD C i l (e.f i x) = 0) : chainD E i l x = 0 :=
    he l (((ed i l x).symm.trans h).trans (map_zero (e.f l).hom).symm)
  have jc (i l : ℕ) (x : C₀.X i) (h : chainD E i l (j.f i x) = 0) : chainD C₀ i l x = 0 :=
    hj l (((jd i l x).symm.trans h).trans (map_zero (j.f l).hom).symm)
  refine ⟨fun n z hz => ?_, fun n z hz hc => ?_, fun n z hz hb => ?_⟩
  · rw [← hP n] at hz
    obtain ⟨x, rfl⟩ := hz
    exact hR n ▸ ⟨j.f n x, rfl⟩
  · rw [← hR n] at hz
    obtain ⟨y, rfl⟩ := hz
    change E.X n at y
    have hy : y ∈ LinearMap.ker (chainDegreeShortComplex E n).g.hom := ec _ _ y hc
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (homologyMap j n)).surjective
      (chainClass E n ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := chainClass_surjective C₀ n a
    rw [chainClass_natural] at ha
    obtain ⟨t, ht⟩ := (chainClass_eq_iff_boundary E n _ _).mp ha
    have hx : chainD C₀ n (n - 1) x.1 = 0 := x.2
    change chainD E (n + 1) n t = j.f n x.1 - y at ht
    refine ⟨e.f n (j.f n x.1), hP n ▸ ⟨x.1, rfl⟩, by rw [ed, jd, hx, map_zero, map_zero],
      -(e.f (n + 1) t), neg_mem (hR (n + 1) ▸ ⟨t, rfl⟩), ?_⟩
    change chainD C (n + 1) n (-(e.f (n + 1) t)) = e.f n y - e.f n (j.f n x.1)
    rw [map_neg, ed, ht]
    exact (congrArg Neg.neg (map_sub (e.f n).hom _ _)).trans (neg_sub _ _)
  · rw [← hP n] at hz
    obtain ⟨x, rfl⟩ := hz
    change C₀.X n at x
    obtain ⟨w, hw, hdw⟩ := hb
    rw [← hR (n + 1)] at hw
    obtain ⟨t, rfl⟩ := hw
    change E.X (n + 1) at t
    change chainD C (n + 1) n (e.f (n + 1) t) = e.f n (j.f n x) at hdw
    have ht : chainD E (n + 1) n t = j.f n x := he n ((ed _ _ t).symm.trans hdw)
    have hx : chainD C₀ n (n - 1) x = 0 := jc _ _ x (by rw [← ht, chainD_chainD])
    have hx' : x ∈ LinearMap.ker (chainDegreeShortComplex C₀ n).g.hom := hx
    have h0 : homologyMap j n (chainClass C₀ n ⟨x, hx'⟩) = 0 := by
      rw [chainClass_natural]
      exact (chainClass_zero_iff_boundary E n _).mpr ⟨t, ht⟩
    have h1 : chainClass C₀ n ⟨x, hx'⟩ = 0 :=
      (ConcreteCategory.bijective_of_isIso (homologyMap j n)).injective
        (h0.trans (map_zero (homologyMap j n).hom).symm)
    obtain ⟨s, hs⟩ := (chainClass_zero_iff_boundary C₀ n _).mp h1
    refine ⟨e.f (n + 1) (j.f (n + 1) s), hP (n + 1) ▸ ⟨s, rfl⟩, ?_⟩
    change chainD C (n + 1) n (e.f (n + 1) (j.f (n + 1) s)) = e.f n (j.f n x)
    rw [ed, jd]
    exact congrArg (fun y => e.f n (j.f n y)) hs

end Novikov
