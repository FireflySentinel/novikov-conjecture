module

public import Novikov.SerreClass.Sphere.TotalFG

@[expose] public section

noncomputable section

open Set
open scoped Topology Topology.Homotopy

namespace Novikov.Fibering.Whitehead

open Novikov.Serre

universe u

variable {R : Type} [CommRing R]

theorem exists_chainRetraction {X : Type u} [TopologicalSpace X] (Rd : Reduction X) :
    ∃ (r : ∀ n, NChains R X n →ₗ[R] NChains R X n)
      (P : ∀ n, NChains R X n →ₗ[R] NChains R X (n + 1)),
      (∀ n c, r n c ∈ Rd.chains R n) ∧ (∀ n, ∀ c ∈ Rd.chains R n, r n c = c) ∧
      (∀ n c, boundary R X n (r (n + 1) c) = r n (boundary R X n c)) ∧
      ∀ n c, boundary R X (n + 1) (P (n + 1) c) = c - r (n + 1) c - P n (boundary R X n c) := by
  obtain ⟨r, P, h1, h2, h3, h4⟩ := Rd.exists_retraction (R := R)
  refine ⟨r, P, h1, h2, fun m c => ?_, h4⟩
  have bb : ∀ d : NChains R X (m + 1 + 1), boundary R X m (boundary R X (m + 1) d) = 0 :=
    fun d => LinearMap.congr_fun (boundary_boundary m) d
  have e : r (m + 1) c = c - boundary R X (m + 1) (P (m + 1) c) - P m (boundary R X m c) := by
    rw [h4]
    abel
  rw [e, map_sub, map_sub, bb, sub_zero]
  cases m with
  | zero => rw [h3]; abel
  | succ m =>
    have z : boundary R X m (boundary R X (m + 1) c) = 0 :=
      LinearMap.congr_fun (boundary_boundary m) c
    rw [h4, z, map_zero]
    abel

theorem pushChains_subtype_injective {X : Type u} [TopologicalSpace X] (A : X → Prop) (n : ℕ) :
    Function.Injective (pushChains (R := R)
      (⟨Subtype.val, continuous_subtype_val⟩ : C({x // A x}, X)) n) := by
  classical
  let ι : C({x // A x}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let back : Cube X n → NChains R {x // A x} n := fun w =>
    if h : ∀ y, A (w y) then cube ⟨fun y => ⟨w y, h y⟩, w.continuous.subtype_mk _⟩ else 0
  have deg : ∀ w, Degenerate w → back w = 0 := by
    intro w hw
    cases n with
    | zero => exact hw.elim
    | succ n =>
      obtain ⟨v, rfl⟩ := hw
      by_cases h : ∀ y, A (degen v y)
      · have hv : ∀ y, A (v y) := fun y => by
          have := h (Fin.snoc (α := fun _ => unitInterval) y 0)
          change A (v (Fin.init (Fin.snoc (α := fun _ => unitInterval) y 0))) at this
          rwa [Fin.init_snoc] at this
        refine (dite_eq_left h).trans (cube_degenerate ?_)
        exact ⟨⟨fun y => ⟨v y, hv y⟩, v.continuous.subtype_mk _⟩, ContinuousMap.ext fun y => rfl⟩
      · exact dite_eq_right h
  have key : (NChains.lift back deg).comp (pushChains ι n) = LinearMap.id := by
    refine NChains.hom_ext fun w => ?_
    rw [LinearMap.comp_apply, pushChains_cube, NChains.lift_cube, LinearMap.id_apply]
    exact dite_eq_left fun y => (w y).2
  intro a b h
  have := congrArg (NChains.lift back deg) h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, key] at this

theorem isSerreFibration_id (B : Type u) [TopologicalSpace B] :
    IsSerreFibration (ContinuousMap.id B) :=
  fun _ _ H hH => ⟨H, fun _ => rfl, hH⟩

theorem boundary_recast_boundary {X : Type u} [TopologicalSpace X] {a b : ℕ} (h : a = b + 1)
    (y : NChains R X (a + 1)) : boundary R X b (recast h (boundary R X a y)) = 0 := by
  subst h
  exact LinearMap.congr_fun (boundary_boundary b) y

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {x : E}

theorem exists_flat_lift (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (n : ℕ) (b : NChains R B n)
    (hb : b ∈ Submodule.span R (cube '' {w : Cube B n | IsBased (p x) w ∧ Skeletal (p x) 2 w})) :
    ∃ c ∈ flatChains R p x n, pushChains p n c = b := by
  obtain ⟨L⟩ := exists_lifting (p := p) (x := x) hp hpath n
  suffices Submodule.span R (cube '' {w : Cube B n | IsBased (p x) w ∧ Skeletal (p x) 2 w}) ≤
      (flatChains R p x n).map (pushChains p n) from this hb
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, ⟨hw, sw⟩, rfl⟩
  have c0 : IsFib p x (ContinuousMap.const (Fin 0 → unitInterval) x) :=
    ⟨fun _ => rfl, fun _ => rfl⟩
  let K := L.K w hw 0 (ContinuousMap.const _ x) c0
  have e : p.comp K.cube = w := by
    refine ContinuousMap.ext fun a => ?_
    have h := K.proj a (0 : Fin 0 → unitInterval)
    have : Fin.append a (0 : Fin 0 → unitInterval) = a :=
      funext fun i => append_apply_of_lt a 0 i i.isLt
    rw [this] at h
    exact h
  have s : Skeletal (p x) 2 (p.comp K.cube) := by
    rw [e]
    exact sw
  refine ⟨cube (R := R) (X := E) (n := n) K.cube, cube_mem_flatChains K.based s, ?_⟩
  exact (pushChains_cube p _).trans (congrArg cube e)

theorem pushChains_flatChains {n : ℕ} {c : NChains R E n} (h : c ∈ flatChains R p x n) :
    pushChains p n c ∈
      Submodule.span R (cube '' {w : Cube B n | IsBased (p x) w ∧ Skeletal (p x) 2 w}) := by
  refine flatChains_induction (M := (Submodule.span R
    (cube '' {w : Cube B n | IsBased (p x) w ∧ Skeletal (p x) 2 w})).comap (pushChains p n))
    (fun u hu su => ?_) h
  rw [Submodule.mem_comap, pushChains_cube]
  exact Submodule.subset_span ⟨p.comp u, ⟨fun σ => su _ (by
    have : freeCoordinates (vertexPoint σ) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
      rw [mem_freeCoordinates] at hi
      cases hσ : σ i
      · exact hi.1 (by simp [vertexPoint, hσ, endPoint])
      · exact hi.2 (by simp [vertexPoint, hσ, endPoint])
    rw [this]
    exact Nat.zero_lt_two), su⟩, rfl⟩

theorem flatChains_le_filtChains (n : ℕ) : flatChains R p x n ≤ filtChains p x R n n :=
  flatChains_induction fun _ hu _ => basedChains_le_filtChains n (cube_mem_basedChains hu)

theorem exists_filtration_step (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (j q : ℕ)
    (c : NChains R E (j + q + 1)) (hf : c ∈ filtChains p x R (j + 1) (j + q + 1))
    (hs : c ∈ flatChains R p x (j + q + 1))
    (hz : boundary R E (j + q) c ∈ fiberChains p x R (j + q))
    (h0 : pageMap R p x (j + 1) q (recast (Nat.succ_add j q).symm c) = 0) :
    ∃ c' ∈ filtChains p x R j (j + q + 1), c' ∈ flatChains R p x (j + q + 1) ∧
      boundary R E (j + q) c' = boundary R E (j + q) c ∧
      ∃ y : NChains R E (j + q + 1 + 1), boundary R E (j + q + 1) y = c - c' ∧
        pushChains p (j + q + 1 + 1) y = 0 := by
  have e : j + q + 1 = j + 1 + q := (Nat.succ_add j q).symm
  have t : ∀ (a b : ℕ) (h : a = b) (d : NChains R E a), recast h.symm (recast h d) = d := by
    intro a b h d
    subst h
    rfl
  have hd : ∀ q' (h : q = q' + 1), boundary R E (j + 1 + q') (recast (by omega) (recast e c)) ∈
      filtChains p x R j (j + 1 + q') := by
    intro q' h
    have key : ∀ (a b : ℕ) (h₁ : a = b) (d : NChains R E (a + 1)) (d' : NChains R E (b + 1)),
        d' = recast (congrArg (· + 1) h₁) d → boundary R E a d ∈ fiberChains p x R a →
          boundary R E b d' ∈ filtChains p x R j b := by
      intro a b h₁ d d' hd' m
      subst h₁ hd'
      exact recast_mem_filtChains rfl (monotone_nat_of_le_succ (fun k => filtChains_succ_le k _)
        (Nat.zero_le j) (cube_mem_filt_of_fiber m))
    refine key (j + q) (j + 1 + q') (by omega) c _ ?_ hz
    have r : ∀ (a b d : ℕ) (h1 : a = b) (h2 : b = d) (c : NChains R E a),
        recast h2 (recast h1 c) = recast (h1.trans h2) c := by
      intro a b d h1 h2 c
      subst h1 h2
      rfl
    exact r _ _ _ e (by omega) c
  obtain ⟨y, hy, hyf, hsub⟩ := exists_boundary_of_pageMap_eq_zero hp hpath j q (recast e c)
    (recast_mem_filtChains e hf) (recast_mem_flatChains e hs) hd h0
  have g : ∀ (a b : ℕ) (h : a = b) (d : NChains R E (b + 1)),
      recast h.symm (boundary R E b d) =
        boundary R E a (recast (congrArg (· + 1) h).symm d) := by
    intro a b h d
    subst h
    rfl
  have val : recast e.symm (recast e c - boundary R E (j + 1 + q) y) =
      c - recast e.symm (boundary R E (j + 1 + q) y) := by
    rw [map_sub, t _ _ e]
  have py : ∀ (a b : ℕ) (h : a = b) (d : NChains R E a),
      pushChains p a d = 0 → pushChains p b (recast h d) = 0 := by
    intro a b h d hd'
    subst h
    exact hd'
  refine ⟨c - recast e.symm (boundary R E (j + 1 + q) y), ?_, ?_, ?_,
    recast (congrArg (· + 1) e).symm y, ?_, py _ _ _ _ (pushChains_filtChains (by omega) hy)⟩
  rotate_left 3
  · rw [sub_sub_cancel]
    exact (g _ _ e y).symm
  · rw [← val]
    exact recast_mem_filtChains e.symm hsub
  · have m : boundary R E (j + 1 + q) y ∈ flatChains R p x (j + 1 + q) := boundary_flatChains hyf
    exact Submodule.sub_mem _ hs (recast_mem_flatChains e.symm m)
  · rw [map_sub, boundary_recast_boundary, sub_zero]

variable [PathConnectedSpace E] [PathConnectedSpace B] [Subsingleton (π_ 1 B (p x))]

theorem fibreAcyclicity_of_homology (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (N : ℕ)
    (inj : ∀ n < N, ∀ (z : NChains R E (n + 1)), boundary R E n z = 0 →
      pushChains p (n + 1) z = 0 → ∃ c, boundary R E (n + 1) c = z)
    (surj : ∀ n < N, ∀ (w : NChains R B (n + 1 + 1)), boundary R B (n + 1) w = 0 →
      ∃ z b, boundary R E (n + 1) z = 0 ∧ boundary R B (n + 1 + 1) b = w - pushChains p _ z) :
    FibreAcyclicity R p x N := by
  induction N with
  | zero => exact fun q hq => absurd hq (Nat.not_lt_zero q)
  | succ N ih =>
    have ih := ih (fun n hn => inj n (Nat.lt_succ_of_lt hn))
      (fun n hn => surj n (Nat.lt_succ_of_lt hn))
    intro m hm z hz hdz
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact ih m hm z hz hdz
    have pz : pushChains p (m + 1) z = 0 := pushChains_fiberChains hz
    have zflat : z ∈ flatChains R p x (m + 1) := by
      refine fiberChains_induction (M := flatChains R p x (m + 1))
        (fun w hw => cube_mem_flatChains hw.1 fun y _ => hw.2 y) hz
    obtain ⟨c, hc⟩ := inj m (Nat.lt_succ_self m) z hdz pz
    obtain ⟨r, P, r1, r2, r3, r4⟩ := exists_chainRetraction (R := R) (flatReduction (x := x) hp)
    have flatE : ∀ n, (flatReduction (x := x) hp).chains R n = flatChains R p x n := fun _ => rfl
    let c₁ := r (m + 1 + 1) c
    have c₁f : c₁ ∈ flatChains R p x (m + 1 + 1) := r1 _ c
    have dc₁ : boundary R E (m + 1) c₁ = z := by
      rw [r3, hc]
      exact r2 _ z (by rw [flatE]; exact zflat)
    have cyc : boundary R B (m + 1) (pushChains p (m + 1 + 1) c₁) = 0 := by
      refine (LinearMap.congr_fun (boundary_pushChains p (m + 1)) c₁).trans ?_
      rw [LinearMap.comp_apply, dc₁, pz]
    obtain ⟨e, b, de, db⟩ := surj m (Nat.lt_succ_self m) _ cyc
    let e₁ := r (m + 1 + 1) e
    have e₁f : e₁ ∈ flatChains R p x (m + 1 + 1) := r1 _ e
    have de₁ : boundary R E (m + 1) e₁ = 0 := by rw [r3, de, map_zero]
    have he : boundary R E (m + 1 + 1) (P (m + 1 + 1) e) = e - e₁ := by
      rw [r4, de, map_zero, sub_zero]
    let b₁ := b + pushChains p (m + 1 + 1 + 1) (P (m + 1 + 1) e)
    have db₁ : boundary R B (m + 1 + 1) b₁ =
        pushChains p (m + 1 + 1) c₁ - pushChains p (m + 1 + 1) e₁ := by
      have h : boundary R B (m + 1 + 1) (pushChains p (m + 1 + 1 + 1) (P (m + 1 + 1) e)) =
          pushChains p (m + 1 + 1) (boundary R E (m + 1 + 1) (P (m + 1 + 1) e)) :=
        LinearMap.congr_fun (boundary_pushChains p (m + 1 + 1)) _
      rw [map_add, db, h, he, map_sub]
      abel
    have : Subsingleton (π_ 1 B ((ContinuousMap.id B) (p x))) :=
      inferInstanceAs (Subsingleton (π_ 1 B (p x)))
    obtain ⟨rB, PB, s1, s2, s3, -⟩ := exists_chainRetraction (R := R)
      (flatReduction (p := ContinuousMap.id B) (x := p x) (isSerreFibration_id B))
    have flatB : ∀ n, (flatReduction (p := ContinuousMap.id B) (x := p x)
        (isSerreFibration_id B)).chains R n =
        Submodule.span R (cube '' {w : Cube B n | IsBased (p x) w ∧ Skeletal (p x) 2 w}) :=
      fun _ => rfl
    have b₂m : rB (m + 1 + 1 + 1) b₁ ∈ Submodule.span R
        (cube '' {w : Cube B (m + 1 + 1 + 1) | IsBased (p x) w ∧ Skeletal (p x) 2 w}) := s1 _ b₁
    obtain ⟨f, ff, pf⟩ := exists_flat_lift hp hpath _ _ b₂m
    have db₂ : boundary R B (m + 1 + 1) (rB (m + 1 + 1 + 1) b₁) =
        pushChains p (m + 1 + 1) c₁ - pushChains p (m + 1 + 1) e₁ := by
      rw [s3, db₁, map_sub]
      congr 1
      · exact s2 _ _ (by rw [flatB]; exact pushChains_flatChains c₁f)
      · exact s2 _ _ (by rw [flatB]; exact pushChains_flatChains e₁f)
    let c₂ := c₁ - e₁ - boundary R E (m + 1 + 1) f
    have c₂f : c₂ ∈ flatChains R p x (m + 1 + 1) :=
      Submodule.sub_mem _ (Submodule.sub_mem _ c₁f e₁f) (boundary_flatChains ff)
    have dc₂ : boundary R E (m + 1) c₂ = z := by
      have bb : boundary R E (m + 1) (boundary R E (m + 1 + 1) f) = 0 :=
        LinearMap.congr_fun (boundary_boundary (m + 1)) f
      rw [map_sub, map_sub, dc₁, de₁, bb, sub_zero, sub_zero]
    have pc₂ : pushChains p (m + 1 + 1) c₂ = 0 := by
      have h : boundary R B (m + 1 + 1) (pushChains p (m + 1 + 1 + 1) f) =
          pushChains p (m + 1 + 1) (boundary R E (m + 1 + 1) f) :=
        LinearMap.congr_fun (boundary_pushChains p (m + 1 + 1)) f
      rw [map_sub, map_sub, ← h, pf, db₂, sub_self]
    have top : ∃ d ∈ filtChains p x R (m + 1) (m + 1 + 1), d ∈ flatChains R p x (m + 1 + 1) ∧
        boundary R E (m + 1) d = z := by
      have hf : c₂ ∈ filtChains p x R (m + 1 + 1) (m + 1 + 0 + 1) := flatChains_le_filtChains _ c₂f
      have h0 : pageMap R p x (m + 1 + 1) 0 (recast (Nat.succ_add (m + 1) 0).symm c₂) = 0 := by
        have same : (recast (Nat.succ_add (m + 1) 0).symm c₂ : NChains R E (m + 1 + 1 + 0)) = c₂ :=
          rfl
        have ph : phi (p := p) (x := x) (k := m + 1 + 1) 0
            (c₂ : NChains R E (m + 1 + 1 + 0)) = 0 := by
          have mm : (c₂ : NChains R E (m + 1 + 1 + 0)) ∈
              filtChains p x R (m + 1 + 1) (m + 1 + 1 + 0) := flatChains_le_filtChains _ c₂f
          rw [phi_zero_eq mm]
          exact (congrArg _ pc₂).trans (map_zero _)
        refine Finsupp.ext fun v => ?_
        rw [same, pageMap_apply, ph]
        exact map_zero _
      obtain ⟨d, d1, d2, d3, -⟩ := exists_filtration_step hp hpath (m + 1) 0 c₂ hf c₂f
        (by rw [show boundary R E (m + 1 + 0) c₂ = z from dc₂]; exact hz) h0
      exact ⟨d, d1, d2, d3.trans dc₂⟩
    have down : ∀ j ≤ m + 1, (∃ d ∈ filtChains p x R j (m + 1 + 1),
        d ∈ flatChains R p x (m + 1 + 1) ∧ boundary R E (m + 1) d = z) →
        ∃ d ∈ filtChains p x R 0 (m + 1 + 1), boundary R E (m + 1) d = z := by
      intro j
      induction j with
      | zero => exact fun _ ⟨d, d1, _, d3⟩ => ⟨d, d1, d3⟩
      | succ j ihj =>
        intro hj ⟨d, d1, d2, d3⟩
        refine ihj (by omega) ?_
        obtain ⟨q, hq⟩ : ∃ q, m + 1 = j + q := ⟨m + 1 - j, by omega⟩
        have step : ∀ (n : ℕ) (hn : n = j + q) (z' : NChains R E n) (d : NChains R E (n + 1)),
            z' ∈ fiberChains p x R n → d ∈ filtChains p x R (j + 1) (n + 1) →
            d ∈ flatChains R p x (n + 1) → boundary R E n d = z' → q ≤ m + 1 →
            ∃ d' ∈ filtChains p x R j (n + 1),
              d' ∈ flatChains R p x (n + 1) ∧ boundary R E n d' = z' := by
          intro n hn z' d hz' d1 d2 d3 hq'
          subst hn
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
                (recast_mem_filtChains _ d1) (fun q'' h => by
                  obtain rfl : q'' = q' := by omega
                  have key : ∀ (a b : ℕ) (h₁ : a = b) (u : NChains R E (a + 1))
                      (u' : NChains R E (b + 1)), u' = recast (congrArg (· + 1) h₁) u →
                      boundary R E a u ∈ fiberChains p x R a →
                        boundary R E b u' ∈ filtChains p x R (j + 1) b := by
                    intro a b h₁ u u' hu m'
                    subst h₁ hu
                    exact recast_mem_filtChains rfl (monotone_nat_of_le_succ
                      (fun k => filtChains_succ_le k _)
                      (Nat.zero_le _) (cube_mem_filt_of_fiber m'))
                  refine key (j + 1 + (q'' + 1)) (j + 1 + 1 + q'') (by omega) d _ ?_
                    (by rw [d3]; exact hz')
                  have rr : ∀ (a b c : ℕ) (h1 : a = b) (h2 : b = c) (u : NChains R E a),
                      recast h2 (recast h1 u) = recast (h1.trans h2) u := by
                    intro a b c h1 h2 u
                    subst h1 h2
                    rfl
                  exact rr _ _ _ (Nat.succ_add (j + 1) (q'' + 1)).symm (by omega) d) v
              obtain ⟨y, hy, ey⟩ := mem
              rw [← ey, Finsupp.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              obtain ⟨w, hw, dw⟩ := ih q' (by omega) y hy.1 (LinearMap.mem_ker.mp hy.2)
              exact ⟨w, hw, dw⟩
          obtain ⟨d', e1, e2, e3, -⟩ := exists_filtration_step hp hpath j q d d1 d2
            (by rw [d3]; exact hz') h0
          exact ⟨d', e1, e2, e3.trans d3⟩
        exact step (m + 1) hq z d hz d1 d2 d3 (by omega)
    obtain ⟨d, d1, d3⟩ := down (m + 1) le_rfl top
    exact ⟨d, filtChains_zero_le_fiberChains _ d1, d3⟩

omit [PathConnectedSpace E] [PathConnectedSpace B] [Subsingleton (π_ 1 B (p x))] in
theorem exists_boundary_of_fibreAcyclicity [PathConnectedSpace (Fibre p x)]
    (n : ℕ) (h : FibreAcyclicity R p x (n + 1)) (z : NChains R (Fibre p x) (n + 1))
    (hz : boundary R (Fibre p x) n z = 0) :
    ∃ w, boundary R (Fibre p x) (n + 1) w = z := by
  let ι := fibreInclusion p x
  let b := fibreBase p x
  obtain ⟨r, P, r1, _, r3, r4⟩ := exists_chainRetraction (R := R) (basedReduction b)
  have red : ∀ n, (basedReduction b).chains R n = basedChains R b n := fun _ => rfl
  have z₁b : r (n + 1) z ∈ basedChains R b (n + 1) := red (n + 1) ▸ r1 _ z
  have dz₁ : boundary R (Fibre p x) n (r (n + 1) z) = 0 := by rw [r3, hz, map_zero]
  have hP : boundary R (Fibre p x) (n + 1) (P (n + 1) z) = z - r (n + 1) z := by
    rw [r4, hz, map_zero, sub_zero]
  have push : pushChains ι (n + 1) (r (n + 1) z) ∈ fiberChains p x R (n + 1) := by
    refine basedChains_induction (M := (fiberChains p x R (n + 1)).comap (pushChains ι (n + 1)))
      (fun w hw => ?_) z₁b
    rw [Submodule.mem_comap, pushChains_cube]
    exact cube_mem_fiberChains ⟨fun τ => congrArg Subtype.val (hw τ), fun y => (w y).2⟩
  have comm : ∀ (m : ℕ) (c : NChains R (Fibre p x) (m + 1)),
      boundary R E m (pushChains ι (m + 1) c) = pushChains ι m (boundary R (Fibre p x) m c) :=
    fun m c => LinearMap.congr_fun (boundary_pushChains ι m) c
  obtain ⟨d, hd, dd⟩ := h n (Nat.lt_succ_self n) _ push (by rw [comm, dz₁, map_zero])
  have surj : fiberChains p x R (n + 2) ≤
      (LinearMap.range (pushChains (R := R) ι (n + 2))) := by
    refine fiberChains_induction fun w hw => ?_
    let w' : Cube (Fibre p x) (n + 2) := ⟨fun y => ⟨w y, hw.2 y⟩, w.continuous.subtype_mk _⟩
    exact ⟨cube w', pushChains_cube _ _⟩
  obtain ⟨d', rfl⟩ := surj hd
  have eq : boundary R (Fibre p x) (n + 1) d' = r (n + 1) z := by
    refine pushChains_subtype_injective (fun e => p e = p x) (n + 1) ?_
    change pushChains ι (n + 1) _ = pushChains ι (n + 1) _
    rw [← comm]
    exact dd
  refine ⟨d' + P (n + 1) z, ?_⟩
  rw [map_add, eq, hP]
  abel

end Novikov.Fibering.Whitehead
