module

public import OAI.Topology.VanKampen.Transport
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

noncomputable section

open Set Function Topology Metric OAI.Topology.VanKampen
open scoped unitInterval

namespace Novikov.Fibering.SimplyConnected

universe u

structure Nice {X : Type*} [TopologicalSpace X] (D : Set X) : Prop where
  dense : Dense D
  nbhd : ∀ x, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ContractibleSpace V ∧
    ∀ a ∈ V ∩ D, ∀ b ∈ V ∩ D, JoinedIn (V ∩ D) a b

theorem mk_eq_of_mem {X : Type*} [TopologicalSpace X] {V : Set X} [SimplyConnectedSpace V]
    {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
  have ha : a ∈ V := p.source ▸ hp 0
  have hb : b ∈ V := p.target ▸ hp 1
  let p' : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source,
      Subtype.ext p.target⟩
  let q' : Path (⟨a, ha⟩ : V) ⟨b, hb⟩ :=
    ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source,
      Subtype.ext q.target⟩
  have h := (SimplyConnectedSpace.paths_homotopic p' q').map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X))
  exact Path.Homotopic.Quotient.eq.2 h

def push {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    Loops X x →* Loops Y (f x) :=
  MonoidHom.mk' (fun γ => toLoop ((ofLoop γ).map f)) fun a b => by
    change toLoop ((ofLoop a ▷ ofLoop b).map f) = _
    rw [map_trans, toLoop_trans]

def orderedProd {G : Type*} [Monoid G] (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => orderedProd f n * f n

theorem orderedProd_congr {G : Type*} [Monoid G] {f g : ℕ → G} {n : ℕ} (h : ∀ i < n, f i = g i) :
    orderedProd f n = orderedProd g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orderedProd, orderedProd, ih fun i hi => h i (hi.trans n.lt_succ_self),
      h n n.lt_succ_self]

theorem orderedProd_add {G : Type*} [Monoid G] (f : ℕ → G) (n m : ℕ) :
    orderedProd f (n + m) = orderedProd f n * orderedProd (fun i => f (n + i)) m := by
  induction m with
  | zero => exact (mul_one _).symm
  | succ m ih => rw [← add_assoc, orderedProd, ih, orderedProd, mul_assoc]

theorem orderedProd_mul {G : Type*} [Monoid G] (f : ℕ → G) (n m : ℕ) :
    orderedProd f (n * m) = orderedProd (fun i => orderedProd (fun j => f (i * m + j)) m) n := by
  induction n with
  | zero => rw [zero_mul]; rfl
  | succ n ih => rw [add_one_mul, orderedProd_add, ih, orderedProd]

theorem map_orderedProd {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H) (f : ℕ → G) (n : ℕ) :
    φ (orderedProd f n) = orderedProd (fun i => φ (f i)) n := by
  induction n with
  | zero => exact map_one φ
  | succ n ih => rw [orderedProd, map_mul, ih, orderedProd]

theorem exists_edgeGroup {X : Type u} [MetricSpace X] {D : Set X} (hD : Nice D)
    (hpc : IsPathConnected D) {B : Set X} (hB : IsCompact B) {x0 : X} (hx0D : x0 ∈ D)
    (hx0B : x0 ∈ B) :
    ∃ (Γ : Type u) (_ : Group Γ) (_ : Group.IsFinitelyPresented Γ) (s : Set Γ)
      (φ : Γ →* Loops X x0) (W : Loops B ⟨x0, hx0B⟩ →* Γ), s.Finite ∧ Subgroup.closure s = ⊤ ∧
      (∀ g ∈ s, ∃ p : Path x0 x0, (∀ t, p t ∈ D) ∧ φ g = toLoop (Path.Homotopic.Quotient.mk p)) ∧
      ∀ γ, φ (W γ) = toLoop ((ofLoop γ).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))) := by
  classical
  have hV : ∀ x : X, ∃ V ∈ 𝓝 x, ContractibleSpace V := fun x => by
    obtain ⟨V, hV, -, hc, -⟩ := hD.nbhd x univ Filter.univ_mem
    exact ⟨V, hV, hc⟩
  choose V hVn hVc using hV
  obtain ⟨δ, hδ, hδV⟩ := lebesgue_number_lemma_of_metric hB (c := fun x => interior (V x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hVn x)⟩)
  have hW : ∀ x : X, ∃ W ∈ 𝓝 x, W ⊆ ball x (δ / 4) ∧ ContractibleSpace W ∧
      ∀ a ∈ W ∩ D, ∀ b ∈ W ∩ D, JoinedIn (W ∩ D) a b := fun x =>
    hD.nbhd x _ (ball_mem_nhds x (by positivity))
  choose W hWn hWb hWc hWj using hW
  obtain ⟨ε0, hε0, hε0W⟩ := lebesgue_number_lemma_of_metric hB (c := fun x => interior (W x))
    (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hWn x)⟩)
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ ε0 ∧ 4 * ε ≤ δ := by
    refine ⟨min (ε0 / 2) (δ / 4), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · linarith [min_le_left (ε0 / 2) (δ / 4)]
    · linarith [min_le_right (ε0 / 2) (δ / 4)]
  obtain ⟨Z, hZf, hZD, hx0Z, hBZ, hZB⟩ : ∃ Z : Set X, Z.Finite ∧ Z ⊆ D ∧ x0 ∈ Z ∧
      (∀ b ∈ B, ∃ z ∈ Z, dist b z < ε / 4) ∧ ∀ z ∈ Z, ∃ b ∈ B, dist z b < ε / 4 := by
    obtain ⟨t, htB, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded hB.totallyBounded
      (ε / 8) (by positivity)
    have hd : ∀ y : X, ∃ d ∈ D, dist y d < ε / 8 := fun y =>
      hD.dense.exists_dist_lt y (by positivity)
    choose d hdD hdd using hd
    refine ⟨insert x0 (d '' t), (htf.image d).insert x0, ?_, mem_insert _ _, fun b hb => ?_, ?_⟩
    · exact insert_subset hx0D (image_subset_iff.2 fun y _ => hdD y)
    · obtain ⟨y, hy, hby⟩ := mem_iUnion₂.1 (hcov hb)
      refine ⟨d y, mem_insert_of_mem _ (mem_image_of_mem _ hy), ?_⟩
      have := dist_triangle b y (d y)
      rw [mem_ball] at hby
      linarith [hdd y]
    · rintro z (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨z, hx0B, by rw [dist_self]; positivity⟩
      · refine ⟨y, htB hy, ?_⟩
        rw [dist_comm]
        linarith [hdd y]
  have : Finite Z := hZf.to_subtype
  let z0 : Z := ⟨x0, hx0Z⟩
  let v : X → Z := fun x => if x = x0 then z0
    else if h : ∃ z : Z, dist x z < ε / 4 then h.choose else z0
  have hv0 : v x0 = z0 := ite_eq_left rfl
  have hv : ∀ b ∈ B, dist b (v b) < ε / 4 := by
    intro b hb
    by_cases h0 : b = x0
    · rw [h0, hv0, dist_self]
      positivity
    · have h : ∃ z : Z, dist b z < ε / 4 := by
        obtain ⟨z, hz, h⟩ := hBZ b hb
        exact ⟨⟨z, hz⟩, h⟩
      have e : v b = h.choose := (ite_eq_right h0).trans (dite_eq_left h)
      rw [e]
      exact h.choose_spec
  let rels : Set (FreeGroup (Z × Z)) :=
    {r | ∃ a b c : Z, dist (a : X) b < ε ∧ dist (b : X) c < ε ∧ dist (a : X) c < ε ∧
      r = FreeGroup.of (a, b) * FreeGroup.of (b, c) * (FreeGroup.of (a, c))⁻¹} ∪
    {r | ∃ a b : Z, ε ≤ dist (a : X) b ∧ r = FreeGroup.of (a, b)}
  have hrels : rels.Finite := by
    refine Set.Finite.union ?_ ?_
    · refine (Set.finite_range fun p : Z × Z × Z => FreeGroup.of (p.1, p.2.1) *
        FreeGroup.of (p.2.1, p.2.2) * (FreeGroup.of (p.1, p.2.2))⁻¹).subset ?_
      rintro r ⟨a, b, c, -, -, -, rfl⟩
      exact ⟨(a, b, c), rfl⟩
    · refine (Set.finite_range fun p : Z × Z => FreeGroup.of p).subset ?_
      rintro r ⟨a, b, -, rfl⟩
      exact ⟨(a, b), rfl⟩
  have : Finite rels := hrels.to_subtype
  let e : Z → Z → PresentedGroup rels := fun a b => PresentedGroup.of (a, b)
  have he3 : ∀ a b c : Z, dist (a : X) b < ε → dist (b : X) c < ε → dist (a : X) c < ε →
      e a b * e b c = e a c := by
    intro a b c h1 h2 h3
    have h : PresentedGroup.mk rels
        (FreeGroup.of (a, b) * FreeGroup.of (b, c) * (FreeGroup.of (a, c))⁻¹) = 1 :=
      PresentedGroup.one_of_mem (Or.inl ⟨a, b, c, h1, h2, h3, rfl⟩)
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h
    exact h
  have he1 : ∀ a : Z, e a a = 1 := fun a => by
    have h : dist (a : X) a < ε := by rw [dist_self]; exact hε
    exact mul_left_cancel ((he3 a a a h h h).trans (mul_one _).symm)
  let w : (ℝ → X) → ℕ → PresentedGroup rels := fun g n =>
    orderedProd (fun i => e (v (g (i / n))) (v (g ((i + 1 : ℕ) / n)))) n
  let Mesh : (ℝ → X) → ℕ → Prop := fun g n =>
    0 < n ∧ ∀ s t : ℝ, |s - t| ≤ 1 / n → dist (g s) (g t) < ε / 4
  have hmul : ∀ g n m, Mesh g n → 0 < m → Mesh g (n * m) := by
    intro g n m h hm
    refine ⟨Nat.mul_pos h.1 hm, fun s t hst => h.2 s t (hst.trans ?_)⟩
    refine one_div_le_one_div_of_le (by exact_mod_cast h.1) ?_
    exact_mod_cast Nat.le_mul_of_pos_right n hm
  have htel : ∀ (u : ℕ → Z) (m : ℕ), (∀ i ≤ m, ∀ j ≤ m, dist (u i : X) (u j) < ε) →
      orderedProd (fun j => e (u j) (u (j + 1))) m = e (u 0) (u m) := by
    intro u m
    induction m with
    | zero => exact fun _ => (he1 _).symm
    | succ m ih =>
      intro h
      rw [orderedProd, ih fun i hi j hj => h i (hi.trans m.le_succ) j (hj.trans m.le_succ)]
      exact he3 _ _ _ (h 0 (Nat.zero_le _) m m.le_succ) (h m m.le_succ _ le_rfl)
        (h 0 (Nat.zero_le _) _ le_rfl)
  have hclose : ∀ (p q : X) (a b : Z), dist p a < ε / 4 → dist q b < ε / 4 → dist p q < ε / 2 →
      dist (a : X) b < ε := by
    intro p q a b ha hb hpq
    have h1 := dist_triangle4 (a : X) p q b
    rw [dist_comm (a : X) p] at h1
    linarith
  have href : ∀ g n m, (∀ s, g s ∈ B) → Mesh g n → 0 < m → w g (n * m) = w g n := by
    intro g n m hg h hm
    change orderedProd _ (n * m) = orderedProd _ n
    rw [orderedProd_mul]
    refine orderedProd_congr fun i _ => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h.1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set u : ℕ → Z := fun j => v (g ((i * m + j : ℕ) / (n * m : ℕ))) with hu
    have hud : ∀ j ≤ m, dist (g (i / n)) (u j) < ε / 2 := by
      intro j hj
      have h1 := hv _ (hg ((i * m + j : ℕ) / (n * m : ℕ)))
      have h2 : dist (g (i / n)) (g ((i * m + j : ℕ) / (n * m : ℕ))) < ε / 4 := by
        refine h.2 _ _ ?_
        have e1 : (i : ℝ) / n - ((i * m + j : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) =
            -((j : ℝ) / (n * m)) := by
          push_cast
          field_simp
          ring
        rw [e1, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn0,
          one_mul, mul_comm (n : ℝ)]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hn0.le
      have h3 := dist_triangle (g (i / n)) (g ((i * m + j : ℕ) / (n * m : ℕ))) (u j)
      change dist _ (u j : X) < ε / 4 at h1
      linarith
    have hpair : ∀ a ≤ m, ∀ b ≤ m, dist (u a : X) (u b) < ε := by
      intro a ha b hb
      have h1 := dist_triangle (u a : X) (g (i / n)) (u b)
      rw [dist_comm (u a : X) (g (i / n))] at h1
      linarith [hud a ha, hud b hb]
    have h0 := htel u m hpair
    refine Eq.trans (orderedProd_congr fun j _ => ?_) (h0.trans ?_)
    · simp only [hu]
      rfl
    · have e1 : ((i * m + 0 : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) = i / n := by
        push_cast
        field_simp
        ring
      have e2 : ((i * m + m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) / n := by
        push_cast
        field_simp
      change e (v (g _)) (v (g _)) = _
      rw [e1, e2]
  have hind : ∀ g n m, (∀ s, g s ∈ B) → Mesh g n → Mesh g m → w g n = w g m := by
    intro g n m hg hn hm
    rw [← href g n m hg hn hm.1, mul_comm, href g m n hg hm hn.1]
  have hext : ∀ {a b : B} (p : Path a b), UniformContinuous fun t => (p.extend t : X) := by
    intro a b p
    refine uniformContinuous_subtype_val.comp ?_
    exact (CompactSpace.uniformContinuous_of_continuous p.continuous).comp
      (LipschitzWith.projIcc (zero_le_one' ℝ)).uniformContinuous
  have hmesh : ∀ g : ℝ → X, UniformContinuous g → ∃ n, Mesh g n := by
    intro g hg
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1 hg (ε / 4) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    refine ⟨n + 1, n.succ_pos, fun s t hst => h (lt_of_le_of_lt ?_ hn)⟩
    rw [Real.dist_eq]
    exact_mod_cast hst
  set b0 : B := ⟨x0, hx0B⟩ with hb0
  have hP : ∀ p : Path b0 b0, ∃ n, Mesh (fun t => (p.extend t : X)) n := fun p =>
    hmesh _ (hext p)
  let W0 : Path b0 b0 → PresentedGroup rels := fun p =>
    w (fun t => (p.extend t : X)) (hP p).choose
  have hW0 : ∀ (p : Path b0 b0) n, Mesh (fun t => (p.extend t : X)) n →
      W0 p = w (fun t => (p.extend t : X)) n := fun p n h =>
    hind _ _ _ (fun s => (p.extend s).2) (hP p).choose_spec h
  have hhom : ∀ p q : Path b0 b0, p.Homotopic q → W0 p = W0 q := by
    rintro p q ⟨H⟩
    set G : ℝ × ℝ → X := fun z => (H (projIcc 0 1 zero_le_one z.1,
      projIcc 0 1 zero_le_one z.2) : X) with hG
    have hGu : UniformContinuous G := by
      refine uniformContinuous_subtype_val.comp ?_
      exact (CompactSpace.uniformContinuous_of_continuous H.continuous).comp
        (((LipschitzWith.projIcc (zero_le_one' ℝ)).uniformContinuous.comp
          uniformContinuous_fst).prodMk
          ((LipschitzWith.projIcc (zero_le_one' ℝ)).uniformContinuous.comp uniformContinuous_snd))
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.1 hGu (ε / 4) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
    set N := n + 1 with hN
    have hN0 : (0 : ℝ) < N := by positivity
    have hsq : ∀ s t s' t' : ℝ, |s - s'| ≤ 1 / N → |t - t'| ≤ 1 / N →
        dist (G (s, t)) (G (s', t')) < ε / 4 := by
      intro s t s' t' hs ht
      refine h (lt_of_le_of_lt ?_ hn)
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact_mod_cast max_le hs ht
    set r : ℕ → ℝ → X := fun j t => G (j / N, t) with hr
    have hrm : ∀ j, Mesh (r j) N := fun j => ⟨n.succ_pos, fun s t hst =>
      hsq _ _ _ _ (by rw [sub_self, abs_zero]; positivity) hst⟩
    have hrB : ∀ j s, r j s ∈ B := fun j s => (H _).2
    have hr0 : ∀ j, r j 0 = x0 := by
      intro j
      change (H (projIcc 0 1 zero_le_one (j / N), projIcc 0 1 zero_le_one 0) : X) = x0
      rw [projIcc_left, show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl,
        H.source]
    have hr1 : ∀ j, r j 1 = x0 := by
      intro j
      change (H (projIcc 0 1 zero_le_one (j / N), projIcc 0 1 zero_le_one 1) : X) = x0
      rw [projIcc_right, show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl,
        H.target]
    have hstep : ∀ j, w (r j) N = w (r (j + 1)) N := by
      intro j
      set a : ℕ → ℕ → Z := fun i k => v (r k (i / N)) with ha
      have hcl : ∀ i i' k k' : ℕ, |(i : ℝ) - i'| ≤ 1 → |(k : ℝ) - k'| ≤ 1 →
          dist (a i k : X) (a i' k') < ε := by
        intro i i' k k' hi hk
        refine hclose _ _ _ _ (hv _ (hrB k (i / N))) (hv _ (hrB k' (i' / N))) ?_
        have h1 : dist (r k (i / N)) (r k' (i' / N)) < ε / 4 := by
          refine hsq _ _ _ _ ?_ ?_
          · rw [← sub_div, abs_div, abs_of_pos hN0]
            gcongr
          · rw [← sub_div, abs_div, abs_of_pos hN0]
            gcongr
        linarith
      have h1 : ∀ x : ℝ, x = 0 ∨ x = 1 → |x| ≤ 1 := by
        rintro x (rfl | rfl) <;> norm_num
      have hsub : ∀ i : ℕ, |(i : ℝ) - (i + 1 : ℕ)| ≤ 1 := fun i => by
        push_cast
        rw [show (i : ℝ) - (i + 1) = -1 by ring, abs_neg, abs_one]
      have hsub' : ∀ i : ℕ, |((i + 1 : ℕ) : ℝ) - i| ≤ 1 := fun i => by
        rw [abs_sub_comm]
        exact hsub i
      have hz : ∀ i : ℕ, |(i : ℝ) - i| ≤ 1 := fun i => h1 _ (Or.inl (sub_self _))
      have key : ∀ m, orderedProd (fun i => e (a i j) (a (i + 1) j)) m * e (a m j) (a m (j + 1)) =
          orderedProd (fun i => e (a i (j + 1)) (a (i + 1) (j + 1))) m := by
        intro m
        induction m with
        | zero =>
          have e0 : ∀ k, a 0 k = z0 := by
            intro k
            change v (r k ((0 : ℕ) / N)) = z0
            rw [Nat.cast_zero, zero_div, hr0, hv0]
          rw [e0, e0, he1]
          exact one_mul _
        | succ m ih =>
          rw [orderedProd, orderedProd, ← ih, mul_assoc, mul_assoc]
          congr 1
          rw [he3 _ _ _ (hcl _ _ _ _ (hsub m) (hz j)) (hcl _ _ _ _ (hz _) (hsub j))
              (hcl _ _ _ _ (hsub m) (hsub j)),
            he3 _ _ _ (hcl _ _ _ _ (hz m) (hsub j)) (hcl _ _ _ _ (hsub m) (hz _))
              (hcl _ _ _ _ (hsub m) (hsub j))]
      have hend : ∀ k, a N k = z0 := by
        intro k
        change v (r k ((N : ℕ) / N)) = z0
        rw [div_self hN0.ne', hr1, hv0]
      have h2 := key N
      rw [hend, hend, he1, mul_one] at h2
      exact h2
    have hrows : ∀ j, w (r 0) N = w (r j) N := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => exact ih.trans (hstep j)
    have hp : (fun t => (p.extend t : X)) = r 0 := by
      funext t
      change _ = (H (projIcc 0 1 zero_le_one ((0 : ℕ) / N), projIcc 0 1 zero_le_one t) : X)
      rw [Nat.cast_zero, zero_div, projIcc_left,
        show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, H.apply_zero]
      rfl
    have hq : (fun t => (q.extend t : X)) = r N := by
      funext t
      change _ = (H (projIcc 0 1 zero_le_one ((N : ℕ) / N), projIcc 0 1 zero_le_one t) : X)
      rw [div_self hN0.ne', projIcc_right,
        show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, H.apply_one]
      rfl
    rw [hW0 p N (hp ▸ hrm 0), hW0 q N (hq ▸ hrm N), hp, hq]
    exact hrows N
  have hconc : ∀ p q : Path b0 b0, W0 (p.trans q) = W0 p * W0 q := by
    intro p q
    obtain ⟨n1, h1⟩ := hP p
    obtain ⟨n2, h2⟩ := hP q
    obtain ⟨n3, h3⟩ := hP (p.trans q)
    set n := n1 * n2 * n3 with hn
    have hp : Mesh (fun t => (p.extend t : X)) n := by
      rw [hn, mul_assoc]
      exact hmul _ _ _ h1 (Nat.mul_pos h2.1 h3.1)
    have hq : Mesh (fun t => (q.extend t : X)) n := by
      rw [hn, mul_comm n1, mul_assoc]
      exact hmul _ _ _ h2 (Nat.mul_pos h1.1 h3.1)
    have hpq : Mesh (fun t => ((p.trans q).extend t : X)) n := by
      rw [hn, mul_comm]
      exact hmul _ _ _ h3 (Nat.mul_pos h1.1 h2.1)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.1
    rw [hW0 p n hp, hW0 q n hq, hW0 _ (n * 2) (hmul _ _ _ hpq two_pos), mul_two]
    change orderedProd _ (n + n) = _
    rw [orderedProd_add]
    have hle : ∀ i ≤ n, (p.trans q).extend ((i : ℕ) / ((n + n : ℕ) : ℝ)) = p.extend (i / n) := by
      intro i hi
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
      rw [Path.extend_trans_of_le_half]
      · congr 1
        push_cast
        field_simp
        ring
      · push_cast
        rw [div_le_iff₀ (by positivity)]
        linarith
    have hge : ∀ i : ℕ, (p.trans q).extend (((n + i : ℕ) : ℝ) / ((n + n : ℕ) : ℝ)) =
        q.extend (i / n) := by
      intro i
      rw [Path.extend_trans_of_half_le]
      · congr 1
        push_cast
        field_simp
        ring
      · push_cast
        rw [le_div_iff₀ (by positivity)]
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
    congr 1
    · refine orderedProd_congr fun i hi => ?_
      change e (v ((p.trans q).extend _ : X)) (v ((p.trans q).extend _ : X)) = _
      rw [hle i hi.le, hle (i + 1) hi]
    · refine orderedProd_congr fun i _ => ?_
      change e (v ((p.trans q).extend _ : X)) (v ((p.trans q).extend _ : X)) = _
      rw [hge i, show n + i + 1 = n + (i + 1) by ring, hge (i + 1)]
  have hsg : ∀ a b : Z, dist (a : X) b < ε → ∃ sg : Path (a : X) b,
      (∀ t, sg t ∈ ball (a : X) (δ / 2)) ∧ ∀ t, sg t ∈ D := by
    intro a b hab
    obtain ⟨c, hcB, hac⟩ := hZB a a.2
    obtain ⟨x, hx⟩ := hε0W c hcB
    have ha : (a : X) ∈ W x := interior_subset (hx (mem_ball.2 (by linarith)))
    have hb : (b : X) ∈ W x := by
      refine interior_subset (hx (mem_ball.2 ?_))
      have := dist_triangle (b : X) a c
      rw [dist_comm (b : X) a] at this
      linarith
    have h := hWj x a ⟨ha, hZD a.2⟩ b ⟨hb, hZD b.2⟩
    refine ⟨h.somePath, fun t => ?_, fun t => (h.somePath_mem t).2⟩
    have h1 := hWb x (h.somePath_mem t).1
    have h2 := hWb x ha
    rw [mem_ball] at h1 h2 ⊢
    have := dist_triangle (h.somePath t) x a
    rw [dist_comm x (a : X)] at this
    linarith
  choose sg hsgb hsgD using hsg
  have hlam : ∀ a : Z, ∃ l : Path x0 (a : X), (∀ t, l t ∈ D) ∧
      ∀ h : (a : X) = x0, l = (Path.refl x0).cast rfl h := by
    intro a
    by_cases h : (a : X) = x0
    · exact ⟨(Path.refl x0).cast rfl h, fun _ => hx0D, fun _ => rfl⟩
    · have hj := hpc.joinedIn x0 hx0D a (hZD a.2)
      exact ⟨hj.somePath, hj.somePath_mem, fun c => absurd c h⟩
  choose lam hlamD hlam0 using hlam
  have hsc : ∀ x, SimplyConnectedSpace (V x) := fun x => by
    have := hVc x
    infer_instance
  let f : Z × Z → Loops X x0 := fun ab =>
    if h : dist (ab.1 : X) ab.2 < ε then
      toLoop (Path.Homotopic.Quotient.mk (lam ab.1) ▷ Path.Homotopic.Quotient.mk (sg ab.1 ab.2 h) ▷
        (Path.Homotopic.Quotient.mk (lam ab.2)).symm)
    else 1
  have hfc : ∀ (a b : Z) (h : dist (a : X) b < ε), f (a, b) =
      toLoop (Path.Homotopic.Quotient.mk (lam a) ▷ Path.Homotopic.Quotient.mk (sg a b h) ▷
        (Path.Homotopic.Quotient.mk (lam b)).symm) := fun a b h => dite_eq_left h
  have hf : ∀ r ∈ rels, FreeGroup.lift f r = 1 := by
    rintro r (⟨a, b, c, h1, h2, h3, rfl⟩ | ⟨a, b, h, rfl⟩)
    · rw [map_mul, map_mul, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, mul_inv_eq_one, hfc a b h1, hfc b c h2, hfc a c h3,
        ← toLoop_trans]
      congr 1
      simp only [Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel]
      congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc]
      congr 1
      obtain ⟨d, hdB, had⟩ := hZB a a.2
      obtain ⟨x, hx⟩ := hδV d hdB
      have := hsc x
      have hin : ∀ y : X, dist y d < δ → y ∈ V x := fun y hy =>
        interior_subset (hx (mem_ball.2 hy))
      have hball : ∀ (a' y : X), y ∈ ball a' (δ / 2) → dist a' d < δ / 2 → y ∈ V x := by
        intro a' y hy ha'
        rw [mem_ball] at hy
        exact hin y (by linarith [dist_triangle y a' d])
      have had' : dist (a : X) d < δ / 2 := by linarith
      have hbd : dist (b : X) d < δ / 2 := by
        have := dist_triangle (b : X) a d
        rw [dist_comm (b : X) a] at this
        linarith
      rw [← Path.Homotopic.Quotient.mk_trans]
      refine mk_eq_of_mem (V := V x) _ _ (fun t => ?_) fun t => hball _ _ (hsgb a c h3 t) had'
      have ht : (sg a b h1).trans (sg b c h2) t ∈ range (sg a b h1) ∪ range (sg b c h2) := by
        rw [← Path.trans_range]
        exact mem_range_self t
      rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ hball _ _ (hsgb a b h1 s) had'
      · exact hs ▸ hball _ _ (hsgb b c h2 s) hbd
    · rw [FreeGroup.lift_apply_of]
      exact dite_eq_right (not_lt.2 h)
  let φ : PresentedGroup rels →* Loops X x0 := PresentedGroup.toGroup hf
  have hφ : ∀ a b : Z, φ (e a b) = f (a, b) := fun a b => PresentedGroup.toGroup.of hf
  let Wh : Loops B b0 →* PresentedGroup rels :=
    MonoidHom.mk' (fun γ => Quotient.lift W0 hhom (ofLoop γ)) fun γ γ' => by
      change Quotient.lift W0 hhom (ofLoop γ ▷ ofLoop γ') = _
      induction ofLoop γ using Path.Homotopic.Quotient.ind with | mk p => ?_
      induction ofLoop γ' using Path.Homotopic.Quotient.ind with | mk q => ?_
      exact hconc p q
  refine ⟨PresentedGroup rels, inferInstance, inferInstance, range fun ab : Z × Z => e ab.1 ab.2,
    φ, Wh, finite_range _, PresentedGroup.closure_range_of rels, ?_, fun γ => ?_⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    by_cases h : dist (a : X) b < ε
    · refine ⟨(lam a).trans ((sg a b h).trans (lam b).symm), fun t => ?_, ?_⟩
      · have ht : (lam a).trans ((sg a b h).trans (lam b).symm) t ∈
            range (lam a) ∪ (range (sg a b h) ∪ range (lam b)) := by
          rw [← Path.symm_range (lam b), ← Path.trans_range, ← Path.trans_range]
          exact mem_range_self t
        rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
        · exact hs ▸ hlamD a s
        · exact hs ▸ hsgD a b h s
        · exact hs ▸ hlamD b s
      · rw [hφ, hfc a b h]
        congr 1
    · refine ⟨Path.refl x0, fun _ => hx0D, ?_⟩
      rw [hφ, Path.Homotopic.Quotient.mk_refl, toLoop_refl]
      exact dite_eq_right h
  · change φ (Quotient.lift W0 hhom (ofLoop γ)) = _
    suffices h : ∀ p : Path b0 b0, φ (W0 p) = toLoop ((Path.Homotopic.Quotient.mk p).map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))) by
      induction hγ : ofLoop γ using Path.Homotopic.Quotient.ind with | mk p => ?_
      exact h p
    intro p
    obtain ⟨n, hn⟩ := hP p
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [hW0 p n hn, ← Path.Homotopic.Quotient.mk_map]
    set q : Path x0 x0 := p.map (f := (Subtype.val : B → X)) continuous_subtype_val with hq
    change φ (orderedProd _ n) = toLoop (Path.Homotopic.Quotient.mk q)
    rw [map_orderedProd]
    have hα : ∀ x ∈ B, ∃ α : Path x (v x : X), (∀ t, α t ∈ ball x (δ / 2)) ∧
        ∀ h : x = x0, α = (Path.refl x0).cast h (by rw [h, hv0]) := by
      intro x hx
      by_cases h : x = x0
      · refine ⟨(Path.refl x0).cast h (by rw [h, hv0]), fun t => ?_, fun _ => rfl⟩
        change x0 ∈ ball x (δ / 2)
        rw [h]
        exact mem_ball_self (by positivity)
      · obtain ⟨y, hy⟩ := hε0W x hx
        have hxy : x ∈ W y := interior_subset (hy (mem_ball_self hε0))
        have hvy : (v x : X) ∈ W y := by
          refine interior_subset (hy (mem_ball.2 ?_))
          rw [dist_comm]
          linarith [hv x hx]
        have := hWc y
        have hj : JoinedIn (W y) x (v x) :=
          (isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn x hxy _ hvy
        refine ⟨hj.somePath, fun t => ?_, fun c => absurd c h⟩
        have h1 := hWb y (hj.somePath_mem t)
        have h2 := hWb y hxy
        rw [mem_ball] at h1 h2 ⊢
        have := dist_triangle (hj.somePath t) y x
        rw [dist_comm y x] at this
        linarith
    choose α hαb hα0 using hα
    have hqB : ∀ t, q t ∈ B := fun t => (p t).2
    set τ : ℕ → I := fun m => projIcc 0 1 zero_le_one (m / n) with hτ
    have hext' : ∀ m : ℕ, (p.extend (m / n) : X) = q (τ m) := fun m => rfl
    have hzc : ∀ m : ℕ, dist (v (q (τ m)) : X) (v (q (τ (m + 1)))) < ε := by
      intro m
      refine hclose _ _ _ _ (hv _ (hqB _)) (hv _ (hqB _)) ?_
      have h1 : dist (q (τ m)) (q (τ (m + 1))) < ε / 4 := by
        rw [← hext', ← hext']
        refine hn.2 _ _ ?_
        push_cast
        rw [← sub_div, show (m : ℝ) - (m + 1) = -1 by ring, neg_div, abs_neg,
          abs_of_nonneg (by positivity)]
      linarith
    have key : ∀ m, orderedProd (fun i => φ (e (v (p.extend (i / n) : X))
          (v (p.extend ((i + 1 : ℕ) / n) : X)))) m =
        toLoop (Path.Homotopic.Quotient.mk ((q.subpath 0 (τ m)).cast q.source.symm rfl) ▷
          Path.Homotopic.Quotient.mk (α (q (τ m)) (hqB _)) ▷
          (Path.Homotopic.Quotient.mk (lam (v (q (τ m))))).symm) := by
      intro m
      induction m with
      | zero =>
        have t0 : τ 0 = 0 := by
          rw [hτ]
          simp
        have q0 : q (τ 0) = x0 := by rw [t0, q.source]
        have v0 : (v (q (τ 0)) : X) = x0 := by rw [q0, hv0]
        have h1 : (q.subpath 0 (τ 0)).cast q.source.symm rfl = (Path.refl x0).cast rfl q0 := by
          ext s
          have : (q.subpath 0 (τ 0)) s = q 0 := by
            rw [t0, Path.subpath_self]
            rfl
          exact this.trans q.source
        have h2 : α (q (τ 0)) (hqB _) = (Path.refl x0).cast q0 v0 := hα0 _ _ q0
        have h3 : lam (v (q (τ 0))) = (Path.refl x0).cast rfl v0 := hlam0 _ v0
        rw [h1, h2, h3]
        have gen : ∀ (y z : X) (hy : y = x0) (hz : z = x0),
            toLoop (Path.Homotopic.Quotient.mk ((Path.refl x0).cast rfl hy) ▷
              Path.Homotopic.Quotient.mk ((Path.refl x0).cast hy hz) ▷
              (Path.Homotopic.Quotient.mk ((Path.refl x0).cast rfl hz)).symm) = 1 := by
          intro y z hy hz
          subst y z
          change toLoop (Path.Homotopic.Quotient.refl x0 ▷ Path.Homotopic.Quotient.refl x0 ▷
            (Path.Homotopic.Quotient.refl x0).symm) = 1
          simp
        exact (gen _ _ q0 v0).symm
      | succ m ih =>
        rw [orderedProd, ih]
        have he : φ (e (v (p.extend (m / n) : X)) (v (p.extend ((m + 1 : ℕ) / n) : X))) =
            toLoop (Path.Homotopic.Quotient.mk (lam (v (q (τ m)))) ▷
              Path.Homotopic.Quotient.mk (sg _ _ (hzc m)) ▷
              (Path.Homotopic.Quotient.mk (lam (v (q (τ (m + 1)))))).symm) := by
          rw [hext', hext', hφ, hfc _ _ (hzc m)]
        rw [he, ← toLoop_trans]
        congr 1
        have hS : Path.Homotopic.Quotient.mk ((q.subpath 0 (τ (m + 1))).cast q.source.symm rfl) =
            Path.Homotopic.Quotient.mk ((q.subpath 0 (τ m)).cast q.source.symm rfl) ▷
              Path.Homotopic.Quotient.mk (q.subpath (τ m) (τ (m + 1))) := by
          rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast,
            ← Path.Homotopic.mk_subpath_trans_mk_subpath q 0 (τ m) (τ (m + 1))]
          generalize Path.Homotopic.Quotient.mk (q.subpath 0 (τ m)) = a
          generalize Path.Homotopic.Quotient.mk (q.subpath (τ m) (τ (m + 1))) = b
          have gen : ∀ (y : X) (hy : x0 = y) (z w : X) (a : Path.Homotopic.Quotient y z)
              (b : Path.Homotopic.Quotient z w),
              (a ▷ b).cast hy rfl = a.cast hy rfl ▷ b := by
            intro y hy z w a b
            subst y
            simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
          exact gen _ _ _ _ _ _
        have hkey : Path.Homotopic.Quotient.mk (α (q (τ m)) (hqB _)) ▷
              Path.Homotopic.Quotient.mk (sg _ _ (hzc m)) =
            Path.Homotopic.Quotient.mk (q.subpath (τ m) (τ (m + 1))) ▷
              Path.Homotopic.Quotient.mk (α (q (τ (m + 1))) (hqB _)) := by
          rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
          set c := q (τ m) with hc
          obtain ⟨x, hx⟩ := hδV c (hqB _)
          have := hsc x
          have hin : ∀ y : X, dist y c < δ → y ∈ V x := fun y hy =>
            interior_subset (hx (mem_ball.2 hy))
          have hle : τ m ≤ τ (m + 1) := by
            refine monotone_projIcc zero_le_one ?_
            gcongr
            exact m.le_succ
          have hsubp : ∀ s ∈ Icc (τ m) (τ (m + 1)), dist (q s) c < ε / 4 := by
            intro s hs
            have h1 : dist (p.extend (s : ℝ) : X) (p.extend (m / n) : X) < ε / 4 := by
              have e3 : (p.extend (m / n) : X) = (p.extend (τ m : ℝ) : X) := by
                rw [Path.extend_apply p (τ m).2]
                rfl
              rw [e3]
              refine hn.2 _ _ ?_
              have hL := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul
                (((m + 1 : ℕ) : ℝ) / n) ((m : ℝ) / n)
              rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at hL
              have e1 : ((m + 1 : ℕ) : ℝ) / n - m / n = 1 / n := by
                push_cast
                ring
              rw [e1, abs_of_nonneg (show (0 : ℝ) ≤ 1 / n by positivity)] at hL
              have hs1 : ((τ m : I) : ℝ) ≤ s := hs.1
              have hs2 : (s : ℝ) ≤ (τ (m + 1) : I) := hs.2
              have hL' := (le_abs_self _).trans hL
              change ((τ (m + 1) : I) : ℝ) - (τ m : I) ≤ 1 / n at hL'
              rw [abs_of_nonneg (sub_nonneg.2 hs1)]
              linarith
            have e2 : (p.extend (s : ℝ) : X) = q s := by
              change ((p.extend (s : ℝ)) : X) = (p s : X)
              rw [Path.extend_apply p s.2]
            rwa [e2, hext'] at h1
          have hr : ∀ (y z : X), z ∈ ball y (δ / 2) → dist y c < ε / 2 → z ∈ V x := by
            intro y z hz hy
            rw [mem_ball] at hz
            exact hin z (by linarith [dist_triangle z y c])
          have hcz : dist (v c : X) c < ε / 2 := by
            rw [dist_comm]
            linarith [hv c (hqB _)]
          have hc1 : dist (q (τ (m + 1))) c < ε / 2 := by
            linarith [hsubp _ (right_mem_Icc.2 hle)]
          refine mk_eq_of_mem (V := V x) _ _ (fun t => ?_) fun t => ?_
          · have ht : (α c (hqB _)).trans (sg _ _ (hzc m)) t ∈
                range (α c (hqB _)) ∪ range (sg _ _ (hzc m)) := by
              rw [← Path.trans_range]
              exact mem_range_self t
            rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
            · exact hs ▸ hr _ _ (hαb c (hqB _) s) (by rw [dist_self]; positivity)
            · exact hs ▸ hr _ _ (hsgb _ _ (hzc m) s) hcz
          · have ht : (q.subpath (τ m) (τ (m + 1))).trans (α (q (τ (m + 1))) (hqB _)) t ∈
                range (q.subpath (τ m) (τ (m + 1))) ∪ range (α (q (τ (m + 1))) (hqB _)) := by
              rw [← Path.trans_range]
              exact mem_range_self t
            rcases ht with h | ⟨s, hs⟩
            · rw [Path.range_subpath_of_le q _ _ hle] at h
              obtain ⟨s, hs, hsq⟩ := h
              refine hin _ ?_
              rw [← hsq]
              linarith [hsubp s hs]
            · exact hs ▸ hr _ _ (hαb _ (hqB _) s) hc1
        rw [hS]
        simp only [Path.Homotopic.Quotient.trans_assoc, symm_trans_cancel]
        congr 1
        rw [← Path.Homotopic.Quotient.trans_assoc, hkey, Path.Homotopic.Quotient.trans_assoc]
    rw [key n]
    have tn : τ n = 1 := by
      rw [hτ]
      change projIcc 0 1 zero_le_one ((n : ℝ) / n) = 1
      rw [div_self hn0.ne', projIcc_right]
      rfl
    have qn : q (τ n) = x0 := by rw [tn, q.target]
    have vn : (v (q (τ n)) : X) = x0 := by rw [qn, hv0]
    have h1 : (q.subpath 0 (τ n)).cast q.source.symm rfl = q.cast rfl qn := by
      ext s
      have : ∀ t : I, t = 1 → (q.subpath 0 t) s = q s := by
        rintro t rfl
        rw [Path.subpath_zero_one]
        rfl
      exact this _ tn
    have h2 : α (q (τ n)) (hqB _) = (Path.refl x0).cast qn vn := hα0 _ _ qn
    have h3 : lam (v (q (τ n))) = (Path.refl x0).cast rfl vn := hlam0 _ vn
    rw [h1, h2, h3]
    have gen : ∀ (y z : X) (hy : y = x0) (hz : z = x0),
        toLoop (Path.Homotopic.Quotient.mk (q.cast rfl hy) ▷
          Path.Homotopic.Quotient.mk ((Path.refl x0).cast hy hz) ▷
          (Path.Homotopic.Quotient.mk ((Path.refl x0).cast rfl hz)).symm) =
          toLoop (Path.Homotopic.Quotient.mk q) := by
      intro y z hy hz
      subst y z
      change toLoop (Path.Homotopic.Quotient.mk q ▷ Path.Homotopic.Quotient.refl x0 ▷
        (Path.Homotopic.Quotient.refl x0).symm) = _
      simp
    exact gen _ _ qn vn

theorem exists_loop_generators {X : Type u} [MetricSpace X] [CompactSpace X] {D : Set X}
    (hD : Nice D) (hpc : IsPathConnected D) {x0 : X} (hx0 : x0 ∈ D) :
    ∃ s : Set (Loops X x0), s.Finite ∧ Subgroup.closure s = ⊤ ∧
      ∀ g ∈ s, ∃ p : Path x0 x0, (∀ t, p t ∈ D) ∧ g = toLoop (Path.Homotopic.Quotient.mk p) := by
  obtain ⟨Γ, _, -, s, φ, W, hs, hcl, hsD, hW⟩ :=
    exists_edgeGroup hD hpc isCompact_univ hx0 (mem_univ x0)
  have hsurj : Surjective φ := by
    intro γ
    let c : C(X, (univ : Set X)) := ⟨fun x => ⟨x, mem_univ x⟩, continuous_id.subtype_mk _⟩
    refine ⟨W (push c x0 γ), ?_⟩
    rw [hW]
    change toLoop (((ofLoop γ).map c).map ⟨Subtype.val, continuous_subtype_val⟩) = γ
    have h : ∀ p : Path.Homotopic.Quotient x0 x0,
        (p.map c).map ⟨Subtype.val, continuous_subtype_val⟩ = p := by
      intro p
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      rfl
    rw [h]
    rfl
  refine ⟨φ '' s, hs.image φ, ?_, ?_⟩
  · rw [← MonoidHom.map_closure, hcl, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact hsurj
  · rintro _ ⟨g, hg, rfl⟩
    exact hsD g hg

theorem homotopy_loop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (H : f.Homotopy g) {x : X} (γ : Path x x) :
    Path.Homotopic.Quotient.mk (H.evalAt x) ▷ Path.Homotopic.Quotient.mk (γ.map g.continuous) =
      Path.Homotopic.Quotient.mk (γ.map f.continuous) ▷
        Path.Homotopic.Quotient.mk (H.evalAt x) := by
  let F : C(I × I, Y) := H.toContinuousMap.comp
    ((ContinuousMap.id I).prodMap γ.toContinuousMap)
  let l : Path ((0 : I), (0 : I)) (1, 0) := (Path.id).prod (Path.refl 0)
  let r : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod Path.id
  let l' : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod Path.id
  let r' : Path ((0 : I), (1 : I)) (1, 1) := (Path.id).prod (Path.refl 1)
  have h := (SimplyConnectedSpace.paths_homotopic (l.trans r) (l'.trans r')).map F
  rw [Path.map_trans, Path.map_trans] at h
  have h' := Path.Homotopic.Quotient.eq.2 h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h'
  have a0 : H (0, x) = f x := H.apply_zero x
  have a1 : H (1, x) = g x := H.apply_one x
  have e1 : l.map F.continuous = (H.evalAt x).cast (by
      change H (0, γ 0) = f x
      rw [γ.source, a0]) (by
      change H (1, γ 0) = g x
      rw [γ.source, a1]) := by
    ext t
    change H (t, γ 0) = H (t, x)
    rw [γ.source]
  have e2 : r.map F.continuous = (γ.map g.continuous).cast (by
      change H (1, γ 0) = g x
      rw [γ.source, a1]) (by
      change H (1, γ 1) = g x
      rw [γ.target, a1]) := by
    ext t
    exact H.apply_one (γ t)
  have e3 : l'.map F.continuous = (γ.map f.continuous).cast (by
      change H (0, γ 0) = f x
      rw [γ.source, a0]) (by
      change H (0, γ 1) = f x
      rw [γ.target, a0]) := by
    ext t
    exact H.apply_zero (γ t)
  have e4 : r'.map F.continuous = (H.evalAt x).cast (by
      change H (0, γ 1) = f x
      rw [γ.target, a0]) (by
      change H (1, γ 1) = g x
      rw [γ.target, a1]) := by
    ext t
    change H (t, γ 1) = H (t, x)
    rw [γ.target]
  rw [e1, e2, e3, e4] at h'
  have gen : ∀ (a b c d : Y) (ha : a = f x) (hb : b = g x) (hc : c = g x) (hd : d = f x)
      (p : Path.Homotopic.Quotient (f x) (g x)) (q : Path.Homotopic.Quotient (g x) (g x))
      (q' : Path.Homotopic.Quotient (f x) (f x)),
      p.cast ha hb ▷ q.cast hb hc = q'.cast ha hd ▷ p.cast hd hc → p ▷ q = q' ▷ p := by
    intro a b c d ha hb hc hd p q q' he
    subst a b c d
    simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using he
  refine gen _ _ _ _ ?_ ?_ ?_ ?_ _ _ _ h'
  all_goals simp [F, a0, a1]

theorem isFinitelyPresented_of_homotopyEquiv {X : Type u} [MetricSpace X]
    (hX : Nice (univ : Set X)) [PathConnectedSpace X] {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (x0 : X) :
    Group.IsFinitelyPresented (Loops X x0) := by
  obtain ⟨H⟩ := e.left_inv
  set gf := e.invFun.comp e.toFun with hgf
  set A : Set X := range e.invFun ∪ range fun t : I => H (t, x0) with hA
  set B : Set X := range fun z : I × A => H (z.1, z.2.1) with hB
  have hAc : IsCompact A := (isCompact_range e.invFun.continuous).union
    (isCompact_range (H.continuous.comp (continuous_id.prodMk continuous_const)))
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAc
  have hBc : IsCompact B := isCompact_range (H.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have hAB : A ⊆ B := fun a ha => ⟨(1, ⟨a, ha⟩), H.apply_one a⟩
  have hx0A : x0 ∈ A := Or.inr ⟨1, H.apply_one x0⟩
  have hgA : ∀ y, e.invFun y ∈ A := fun y => Or.inl (mem_range_self y)
  obtain ⟨Γ, _, _, s, φ, W, hs, hcl, -, hW⟩ :=
    exists_edgeGroup hX isPathConnected_univ hBc (mem_univ x0) (hAB hx0A)
  let a0 : A := ⟨x0, hx0A⟩
  let inc : C(A, B) := ⟨inclusion hAB, continuous_inclusion hAB⟩
  let ιA : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιB : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let j : Loops A a0 →* Loops X x0 := push ιA a0
  let i : Loops A a0 →* Loops B (inc a0) := push inc a0
  let c : C(A, B) := ⟨fun a => ⟨gf a.1, hAB (hgA _)⟩,
    (gf.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let HB : c.Homotopy inc :=
    { toFun := fun z => ⟨H (z.1, z.2.1), z, rfl⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun a => Subtype.ext (H.apply_zero a.1)
      map_one_left := fun a => Subtype.ext (H.apply_one a.1) }
  have hHB := fun γ : Path a0 a0 => homotopy_loop HB γ
  have hxmap : ∀ γ : Path x0 x0, Path.Homotopic.Quotient.mk (H.evalAt x0) ▷
      Path.Homotopic.Quotient.mk γ =
      Path.Homotopic.Quotient.mk (γ.map gf.continuous) ▷
        Path.Homotopic.Quotient.mk (H.evalAt x0) := fun γ => homotopy_loop H γ
  have hj : Surjective j := by
    intro γ
    induction hγ : ofLoop γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    have hmem : ∀ t, (H.evalAt x0) t ∈ A := fun t => Or.inr ⟨t, rfl⟩
    have h1 : gf x0 ∈ A := hgA _
    have h2 : (ContinuousMap.id X) x0 ∈ A := hx0A
    let α : Path (⟨gf x0, h1⟩ : A) a0 :=
      ⟨⟨fun t => ⟨(H.evalAt x0) t, hmem t⟩, (H.evalAt x0).continuous.subtype_mk _⟩,
        Subtype.ext (H.evalAt x0).source, Subtype.ext (H.evalAt x0).target⟩
    let q : Path (⟨gf x0, h1⟩ : A) ⟨gf x0, h1⟩ :=
      ⟨⟨fun t => ⟨gf (p t), hgA _⟩, (gf.continuous.comp p.continuous).subtype_mk _⟩,
        Subtype.ext (by
          change gf (p 0) = gf x0
          rw [p.source]), Subtype.ext (by
          change gf (p 1) = gf x0
          rw [p.target])⟩
    refine ⟨toLoop (Path.Homotopic.Quotient.mk (α.symm.trans (q.trans α))), ?_⟩
    change toLoop ((Path.Homotopic.Quotient.mk (α.symm.trans (q.trans α))).map ιA) = γ
    have h3 : (Path.Homotopic.Quotient.mk (α.symm.trans (q.trans α))).map ιA =
        (Path.Homotopic.Quotient.mk (H.evalAt x0)).symm ▷
          Path.Homotopic.Quotient.mk (p.map gf.continuous) ▷
          Path.Homotopic.Quotient.mk (H.evalAt x0) := by
      rw [← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
      rfl
    rw [h3, ← hxmap p]
    have h4 : (Path.Homotopic.Quotient.mk (H.evalAt x0)).symm ▷
        Path.Homotopic.Quotient.mk (H.evalAt x0) ▷ Path.Homotopic.Quotient.mk p =
        Path.Homotopic.Quotient.mk p := symm_trans_cancel _ _
    refine (congrArg toLoop h4).trans ?_
    rw [← hγ]
    rfl
  have hker : j.ker ≤ (W.comp i).ker := by
    intro γ hγ
    rw [MonoidHom.mem_ker] at hγ ⊢
    have hi : i γ = 1 := by
      induction hγ' : ofLoop γ using Path.Homotopic.Quotient.ind with | mk p => ?_
      have hp : Path.Homotopic.Quotient.mk (p.map ιA.continuous) =
          Path.Homotopic.Quotient.refl x0 := by
        have h1 : toLoop ((ofLoop γ).map ιA) = 1 := hγ
        rw [hγ'] at h1
        exact congrArg ofLoop h1
      have hnull : (p.map ιA.continuous).Homotopic (Path.refl x0) :=
        Path.Homotopic.Quotient.eq.1 hp
      let g' : C(Y, B) := ⟨fun y => ⟨e.invFun y, hAB (hgA y)⟩,
        e.invFun.continuous.subtype_mk _⟩
      have h2 := (hnull.map e.toFun).map g'
      have h3 : ((p.map ιA.continuous).map e.toFun.continuous).map g'.continuous =
          p.map c.continuous := by
        ext t
        rfl
      have h4 : ((Path.refl x0).map e.toFun.continuous).map g'.continuous =
          Path.refl (c a0) := by
        ext t
        rfl
      rw [h3, h4] at h2
      have h8 : Path.Homotopic.Quotient.mk (p.map c.continuous) =
          Path.Homotopic.Quotient.refl (c a0) := Path.Homotopic.Quotient.eq.2 h2
      have h5 := (hHB p).trans (congrArg (fun z => z ▷ Path.Homotopic.Quotient.mk (HB.evalAt a0)) h8)
      rw [Path.Homotopic.Quotient.refl_trans] at h5
      have h6 : Path.Homotopic.Quotient.mk (p.map inc.continuous) =
          Path.Homotopic.Quotient.refl (inc a0) := by
        have h7 := congrArg (fun z => (Path.Homotopic.Quotient.mk (HB.evalAt a0)).symm ▷ z) h5
        simp only [symm_trans_cancel] at h7
        rw [h7]
        exact Path.Homotopic.Quotient.symm_trans _
      change toLoop ((ofLoop γ).map inc) = 1
      rw [hγ', ← Path.Homotopic.Quotient.mk_map, h6, toLoop_refl]
    rw [MonoidHom.comp_apply, hi, map_one]
  let sg : Loops X x0 →* Γ := j.liftOfSurjective hj ⟨W.comp i, hker⟩
  have hsg : ∀ γ, sg (j γ) = W (i γ) := fun γ =>
    j.liftOfRightInverse_comp_apply _ _ _ γ
  have hsec : ∀ γ, φ (sg γ) = γ := by
    intro γ
    obtain ⟨g, rfl⟩ := hj γ
    rw [hsg, hW]
    change toLoop (((ofLoop g).map inc).map ιB) = toLoop ((ofLoop g).map ιA)
    congr 1
    induction ofLoop g using Path.Homotopic.Quotient.ind with | mk p => ?_
    rfl
  refine Group.IsFinitelyPresented.of_surjective φ (fun γ => ⟨sg γ, hsec γ⟩) ?_
  refine ⟨(fun g => g * (sg (φ g))⁻¹) '' s, hs.image _, ?_⟩
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) fun γ hγ => ?_
  · rintro _ ⟨g, -, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hsec, mul_inv_cancel]
  · set N := Subgroup.normalClosure ((fun g => g * (sg (φ g))⁻¹) '' s) with hN
    have h : (QuotientGroup.mk' N).comp (sg.comp φ) = QuotientGroup.mk' N := by
      refine MonoidHom.eq_of_eqOn_dense hcl fun g hg => ?_
      change QuotientGroup.mk' N (sg (φ g)) = QuotientGroup.mk' N g
      refine (QuotientGroup.eq.2 ?_).symm
      have h1 : g * (sg (φ g))⁻¹ ∈ N := Subgroup.subset_normalClosure ⟨g, hg, rfl⟩
      have h2 := (inferInstance : N.Normal).conj_mem _ h1 g⁻¹
      have e1 : g⁻¹ * (g * (sg (φ g))⁻¹) * g⁻¹⁻¹ = (sg (φ g))⁻¹ * g := by group
      rw [e1] at h2
      have h3 := N.inv_mem h2
      simpa using h3
    have h1 := DFunLike.congr_fun h γ
    rw [MonoidHom.mem_ker] at hγ
    change QuotientGroup.mk' N (sg (φ γ)) = QuotientGroup.mk' N γ at h1
    rw [hγ, map_one, map_one] at h1
    exact (QuotientGroup.eq_one_iff γ).1 h1.symm

theorem isFinitelyNormallyGenerated_ker {G H : Type*} [Group G] [Group H]
    [Group.IsFinitelyPresented H] (θ : G →* H) (hθ : Surjective θ) {s : Set G} (hs : s.Finite)
    (hg : Subgroup.closure s = ⊤) : θ.ker.IsFinitelyNormallyGenerated := by
  obtain ⟨n, ψ, hψ, R, hR, hRψ⟩ := Group.IsFinitelyPresented.out (G := H)
  choose y hy using fun i : Fin n => hθ (ψ (FreeGroup.of i))
  set α : FreeGroup (Fin n) →* G := FreeGroup.lift y with hα
  have hθα : θ.comp α = ψ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    rw [MonoidHom.comp_apply, hα, FreeGroup.lift_apply_of, hy]
  choose w hw using fun x : G => hψ (θ x)
  set T : Set G := α '' R ∪ (fun x => x⁻¹ * α (w x)) '' s with hT
  refine ⟨T, (hR.image α).union (hs.image _), le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_⟩
  · rintro _ (⟨r, hr, rfl⟩ | ⟨x, -, rfl⟩)
    · have : r ∈ ψ.ker := hRψ ▸ Subgroup.subset_normalClosure hr
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← MonoidHom.comp_apply, hθα]
      exact this
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hθα, hw,
        inv_mul_cancel]
  · intro g hg'
    set q := QuotientGroup.mk' (Subgroup.normalClosure T) with hq
    have hqs : ∀ x ∈ s, q (α (w x)) = q x := by
      intro x hx
      refine (QuotientGroup.eq.2 ?_).symm
      exact Subgroup.subset_normalClosure (Or.inr ⟨x, hx, rfl⟩)
    have hsurj : Surjective (q.comp α) := by
      rw [← MonoidHom.range_eq_top, eq_top_iff]
      have h1 : Subgroup.closure (q '' s) = ⊤ := by
        rw [← MonoidHom.map_closure, hg, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
        exact QuotientGroup.mk'_surjective _
      rw [← h1, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨w x, hqs x hx⟩
    have hker : ψ.ker ≤ (q.comp α).ker := by
      rw [← hRψ]
      refine Subgroup.normalClosure_le_normal fun r hr => ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (Or.inl ⟨r, hr, rfl⟩))
    set h : H →* G ⧸ Subgroup.normalClosure T := ψ.liftOfSurjective hψ ⟨q.comp α, hker⟩ with hh
    have hcomp : ∀ z, h (ψ z) = q (α z) := fun z => ψ.liftOfRightInverse_comp_apply _ _ _ z
    have hqθ : h.comp θ = q := by
      refine MonoidHom.eq_of_eqOn_dense hg fun x hx => ?_
      rw [MonoidHom.comp_apply, ← hw x, hcomp, hqs x hx]
    have h1 := DFunLike.congr_fun hqθ g
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hg', map_one] at h1
    exact (QuotientGroup.eq_one_iff g).1 h1.symm

end Novikov.Fibering.SimplyConnected
