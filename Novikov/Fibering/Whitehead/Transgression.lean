module

public import Novikov.Fibering.Whitehead.Comparison

@[expose] public section

noncomputable section

open Set Function
open scoped Topology Topology.Homotopy

namespace Novikov.Fibering.Whitehead

open Novikov.Serre

universe u

variable {R : Type} [CommRing R] {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  {p : C(E, B)} {x : E}

theorem exists_fiberChain_homologous (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (n : ℕ)
    (h : FibreAcyclicity R p x n) (c : NChains R E (n + 1)) (hc : c ∈ flatChains R p x (n + 1))
    (cyc : boundary R E n c = 0) (pc : pushChains p (n + 1) c = 0) :
    ∃ d ∈ fiberChains p x R (n + 1), ∃ y : NChains R E (n + 2),
      boundary R E (n + 1) y = c - d ∧ pushChains p (n + 2) y = 0 := by
  have top : ∃ d ∈ filtChains p x R n (n + 1), d ∈ flatChains R p x (n + 1) ∧
      boundary R E n d = 0 ∧ ∃ y : NChains R E (n + 2), boundary R E (n + 1) y = c - d ∧
        pushChains p (n + 2) y = 0 := by
    have hf : c ∈ filtChains p x R (n + 1) (n + 0 + 1) := flatChains_le_filtChains _ hc
    have h0 : pageMap R p x (n + 1) 0 (recast (Nat.succ_add n 0).symm c) = 0 := by
      have same : (recast (Nat.succ_add n 0).symm c : NChains R E (n + 1 + 0)) = c := rfl
      have ph : phi (p := p) (x := x) (k := n + 1) 0 (c : NChains R E (n + 1 + 0)) = 0 := by
        have mm : (c : NChains R E (n + 1 + 0)) ∈ filtChains p x R (n + 1) (n + 1 + 0) :=
          flatChains_le_filtChains _ hc
        rw [phi_zero_eq mm]
        exact (congrArg _ pc).trans (map_zero _)
      refine Finsupp.ext fun v => ?_
      rw [same, pageMap_apply, ph]
      exact map_zero _
    obtain ⟨d, d1, d2, d3, y, dy, py⟩ := exists_filtration_step hp hpath n 0 c hf hc
      (by rw [show boundary R E (n + 0) c = 0 from cyc]; exact Submodule.zero_mem _) h0
    exact ⟨d, d1, d2, d3.trans cyc, y, dy, py⟩
  have down : ∀ j ≤ n, (∃ d ∈ filtChains p x R j (n + 1),
      d ∈ flatChains R p x (n + 1) ∧ boundary R E n d = 0 ∧
        ∃ y : NChains R E (n + 2), boundary R E (n + 1) y = c - d ∧
          pushChains p (n + 2) y = 0) →
      ∃ d ∈ filtChains p x R 0 (n + 1), ∃ y : NChains R E (n + 2),
        boundary R E (n + 1) y = c - d ∧ pushChains p (n + 2) y = 0 := by
    intro j
    induction j with
    | zero => exact fun _ ⟨d, d1, _, _, y, dy, py⟩ => ⟨d, d1, y, dy, py⟩
    | succ j ihj =>
      intro hj ⟨d, d1, d2, d3, y, dy, py⟩
      refine ihj (by omega) ?_
      obtain ⟨q, hq⟩ : ∃ q, n = j + q := ⟨n - j, by omega⟩
      have step : ∀ (m : ℕ) (hm : m = j + q) (d : NChains R E (m + 1)),
          d ∈ filtChains p x R (j + 1) (m + 1) → d ∈ flatChains R p x (m + 1) →
          boundary R E m d = 0 → q ≤ n →
          ∃ d' ∈ filtChains p x R j (m + 1), d' ∈ flatChains R p x (m + 1) ∧
            boundary R E m d' = 0 ∧ ∃ y : NChains R E (m + 2),
              boundary R E (m + 1) y = d - d' ∧ pushChains p (m + 2) y = 0 := by
        intro m hm d d1 d2 d3 hq'
        subst hm
        have h0 : pageMap R p x (j + 1) q (recast (Nat.succ_add j q).symm d) = 0 := by
          cases j with
          | zero =>
            have := isEmpty_flatIndex_one (p := p) (x := x)
            exact Finsupp.ext fun v => isEmptyElim (α := FlatIndex p x 1) v
          | succ j =>
            have q0 : 0 < q := by omega
            obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
            refine Finsupp.ext fun v => ?_
            have mem := pageMap_mem_FibreH (p := p) (x := x) (j := j + 1) (q := q' + 1)
              (c := recast (Nat.succ_add (j + 1) (q' + 1)).symm d)
              (recast_mem_filtChains _ d1) (fun q'' e => by
                obtain rfl : q'' = q' := by omega
                have key : ∀ (a b : ℕ) (h₁ : a = b) (u : NChains R E (a + 1))
                    (u' : NChains R E (b + 1)), u' = recast (congrArg (· + 1) h₁) u →
                    boundary R E a u = 0 → boundary R E b u' ∈ filtChains p x R (j + 1) b := by
                  intro a b h₁ u u' hu m'
                  subst h₁
                  rw [show u' = u from hu, m']
                  exact Submodule.zero_mem _
                refine key (j + 1 + (q'' + 1)) (j + 1 + 1 + q'') (by omega) d _ ?_ d3
                have rr : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (u : NChains R E a),
                    recast h2 (recast h1 u) = recast (h1.trans h2) u := by
                  intro a b c h1 h2 u
                  subst h1 h2
                  rfl
                exact rr _ _ _ (Nat.succ_add (j + 1) (q'' + 1)).symm (by omega) d) v
            obtain ⟨z, hz, ez⟩ := mem
            rw [← ez, Finsupp.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            obtain ⟨w, hw, dw⟩ := h q' (by omega) z hz.1 (LinearMap.mem_ker.mp hz.2)
            exact ⟨w, hw, dw⟩
        obtain ⟨d', e1, e2, e3, y, dy, py⟩ := exists_filtration_step hp hpath j q d d1 d2
          (by rw [d3]; exact Submodule.zero_mem _) h0
        exact ⟨d', e1, e2, e3.trans d3, y, dy, py⟩
      obtain ⟨d', e1, e2, e3, y', dy', py'⟩ := step n hq d d1 d2 d3 (by omega)
      refine ⟨d', e1, e2, e3, y + y', ?_, ?_⟩
      · rw [map_add, dy, dy', sub_add_sub_cancel]
      · rw [map_add, py, py', add_zero]
  obtain ⟨d, d1, y, dy, py⟩ := down n le_rfl top
  exact ⟨d, filtChains_zero_le_fiberChains _ d1, y, dy, py⟩

variable [PathConnectedSpace E] [PathConnectedSpace B] [Subsingleton (π_ 1 B (p x))]

theorem exists_transgression (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (n : ℕ)
    (h : FibreAcyclicity R p x n) (m : NChains R E (n + 1)) (z : NChains R B (n + 2))
    (hm : boundary R E n m = 0)
    (hz : pushChains p (n + 1) m + boundary R B (n + 1) z = 0) :
    ∃ d ∈ fiberChains p x R (n + 1), boundary R E n d = 0 ∧
      ∃ (a : NChains R E (n + 2)) (b : NChains R B (n + 3)),
        m = d - boundary R E (n + 1) a ∧
          z = pushChains p (n + 2) a + boundary R B (n + 2) b := by
  obtain ⟨r, P, r1, r2, r3, r4⟩ := exists_chainRetraction (R := R) (flatReduction (x := x) hp)
  have : Subsingleton (π_ 1 B ((ContinuousMap.id B) (p x))) :=
    inferInstanceAs (Subsingleton (π_ 1 B (p x)))
  obtain ⟨rB, PB, s1, s2, s3, s4⟩ := exists_chainRetraction (R := R)
    (flatReduction (p := ContinuousMap.id B) (x := p x) (isSerreFibration_id B))
  have flatB : ∀ k, (flatReduction (p := ContinuousMap.id B) (x := p x)
      (isSerreFibration_id B)).chains R k =
      Submodule.span R (cube '' {w : Cube B k | IsBased (p x) w ∧ Skeletal (p x) 2 w}) :=
    fun _ => rfl
  have flatE : ∀ k, (flatReduction (x := x) hp).chains R k = flatChains R p x k := fun _ => rfl
  let m₁ := r (n + 1) m
  have m₁f : m₁ ∈ flatChains R p x (n + 1) := flatE (n + 1) ▸ r1 _ m
  have hP : boundary R E (n + 1) (P (n + 1) m) = m - m₁ := by
    rw [r4, hm, map_zero, sub_zero]
  have m₁cyc : boundary R E n m₁ = 0 := by rw [r3, hm, map_zero]
  have push : ∀ (k : ℕ) (c : NChains R E (k + 1)),
      boundary R B k (pushChains p (k + 1) c) = pushChains p k (boundary R E k c) :=
    fun k c => LinearMap.congr_fun (boundary_pushChains p k) c
  let z₁ := z + pushChains p (n + 2) (P (n + 1) m)
  have dz₁ : boundary R B (n + 1) z₁ = -pushChains p (n + 1) m₁ := by
    rw [map_add, push, hP, map_sub, eq_neg_of_add_eq_zero_right hz]
    abel
  have m₁S : pushChains p (n + 1) m₁ ∈ (flatReduction (p := ContinuousMap.id B) (x := p x)
      (isSerreFibration_id B)).chains R (n + 1) := by
    rw [flatB]
    exact pushChains_flatChains m₁f
  let s := rB (n + 2) z₁
  have sS : s ∈ (flatReduction (p := ContinuousMap.id B) (x := p x)
      (isSerreFibration_id B)).chains R (n + 2) := s1 _ z₁
  have ds : boundary R B (n + 1) s = boundary R B (n + 1) z₁ := by
    rw [s3, dz₁, map_neg, s2 _ _ m₁S]
  have hPB : boundary R B (n + 2) (PB (n + 2) (z₁ - s)) = z₁ - s := by
    have e : rB (n + 2) (z₁ - s) = 0 := by rw [map_sub, s2 _ s sS, sub_self]
    rw [s4, e, map_sub, ds, sub_self, map_zero, sub_zero, sub_zero]
  obtain ⟨c, cf, pc⟩ := exists_flat_lift hp hpath _ s (flatB (n + 2) ▸ sS)
  let m₂ := m₁ + boundary R E (n + 1) c
  have m₂f : m₂ ∈ flatChains R p x (n + 1) := Submodule.add_mem _ m₁f (boundary_flatChains cf)
  have m₂cyc : boundary R E n m₂ = 0 := by
    have bb : boundary R E n (boundary R E (n + 1) c) = 0 :=
      LinearMap.congr_fun (boundary_boundary n) c
    rw [map_add, m₁cyc, bb, add_zero]
  have pm₂ : pushChains p (n + 1) m₂ = 0 := by
    rw [map_add, ← push, pc, ds, dz₁, add_neg_cancel]
  obtain ⟨d, df, y, dy, py⟩ := exists_fiberChain_homologous hp hpath n h m₂ m₂f m₂cyc pm₂
  have dd : boundary R E n d = 0 := by
    have bb : boundary R E n (boundary R E (n + 1) y) = 0 :=
      LinearMap.congr_fun (boundary_boundary n) y
    rw [dy, map_sub, m₂cyc, zero_sub, neg_eq_zero] at bb
    exact bb
  refine ⟨d, df, dd, c - y - P (n + 1) m, PB (n + 2) (z₁ - s), ?_, ?_⟩
  · rw [map_sub, map_sub, dy, hP]
    simp only [m₂]
    abel
  · rw [map_sub, map_sub, pc, py, sub_zero, hPB]
    simp only [z₁]
    abel

end Novikov.Fibering.Whitehead
