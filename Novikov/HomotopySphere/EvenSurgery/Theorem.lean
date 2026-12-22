module

public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain
public import Novikov.HomotopySphere.EvenSurgery.Disjoint
public import Novikov.HomotopySphere.EvenSurgery.SphereSum
public import Novikov.HomotopySphere.EvenSurgery.Surgery
public import Novikov.HomotopySphere.EvenSurgery.SelfIntersection
public import Novikov.HomotopySphere.EvenSurgery.Sum
public import Novikov.HomotopySphere.EvenSurgery.Closing.Nonzero

@[expose] public section

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

universe u

variable {n k : ℕ}

theorem closure_boundsParallelizable_eq (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n) :
    letI := thetaAddCommGroup.{u} n hn
    AddSubgroup.closure {c : Theta.{u} n | ∃ M, Theta.mk M = c ∧ BoundsParallelizable M} =
      AddSubgroup.closure (Set.range fun x : Σ M : OrientedHomotopySphere.{u} n, Filling k M =>
        Theta.mk x.1) := by
  let := thetaAddCommGroup.{u} n hn
  congr 1
  ext c
  constructor
  · rintro ⟨M, rfl, hM⟩
    obtain ⟨F⟩ := exists_filling hk h M hM
    exact ⟨⟨M, F⟩, rfl⟩
  · rintro ⟨⟨M, F⟩, rfl⟩
    exact ⟨M, rfl, boundsParallelizable_of_filling F⟩

theorem theta_mk_eq_zero_of_signature_eq_zero (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    (heven : Even k) (x : Σ M : OrientedHomotopySphere.{u} n, Filling k M)
    (hx : letI := x.2.finite_homology; signature x.2.form = 0) :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk x.1 = 0 := by
  let := thetaAddCommGroup.{u} n hn
  have (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) : Module.Free ℤ y.2.homology :=
    y.2.free_homology hk h
  have (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) : Module.Finite ℤ y.2.homology :=
    y.2.finite_homology
  have hsign (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) (a b : y.2.homology) :
      y.2.form b a = y.2.form a b := by
    rw [y.2.form_swap hk h, heven.neg_one_pow, one_mul]
  refine eq_zero_of_signature_zero (fun y => Theta.mk y.1) (fun y => y.2.form)
    (fun y => ⟨fun a b => hsign y b a⟩)
    (fun y => y.2.bijective_form hk h) (fun y s => ?_)
    (fun y _ => y.2.theta_mk_eq_zero hk h hn) x hx
  have hs : y.2.Represented s.lam := (y.2.represented_iff_of_even hk h heven _).2 s.lam_lam
  obtain ⟨F', e, he, -⟩ := y.2.exists_surgery hk h s hs
  exact ⟨⟨y.1, F'⟩, rfl, e, he⟩

theorem finite_isAddCyclic_closure (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    (heven : Even k) :
    letI := thetaAddCommGroup.{u} n hn
    Finite (AddSubgroup.closure
        {c : Theta.{u} n | ∃ M, Theta.mk M = c ∧ BoundsParallelizable M}) ∧
      IsAddCyclic (AddSubgroup.closure
        {c : Theta.{u} n | ∃ M, Theta.mk M = c ∧ BoundsParallelizable M}) := by
  let := thetaAddCommGroup.{u} n hn
  rw [closure_boundsParallelizable_eq hk h hn]
  have (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) : Module.Free ℤ y.2.homology :=
    y.2.free_homology hk h
  have (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) : Module.Finite ℤ y.2.homology :=
    y.2.finite_homology
  have hsymm (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) : y.2.form.IsSymm :=
    ⟨fun a b => by
      change y.2.form a b = y.2.form b a
      rw [y.2.form_swap hk h, heven.neg_one_pow, one_mul]⟩
  have hnd (y : Σ M : OrientedHomotopySphere.{u} n, Filling k M) (a : y.2.homology)
      (ha : ∀ b, y.2.form a b = 0) : a = 0 :=
    (y.2.bijective_form hk h).1 (LinearMap.ext fun b => by rw [ha, map_zero,
      LinearMap.zero_apply])
  refine finite_isAddCyclic_closure_of_invariant _ (fun y => signature y.2.form)
    (fun x y => ?_) (fun x => ?_)
    (fun x hx => theta_mk_eq_zero_of_signature_eq_zero hk h hn heven x hx) ?_
  · obtain ⟨M, hM, F, e, he, -⟩ := exists_filling_sum hk h hn x.2 y.2
    have : Module.Free ℤ F.homology := F.free_homology hk h
    have : Module.Finite ℤ F.homology := F.finite_homology
    refine ⟨⟨M, F⟩, hM, ?_⟩
    change signature F.form = _
    rw [signature_congr e he]
    exact signature_sumForm (hsymm x) (hsymm y) (hnd x) (hnd y)
  · obtain ⟨M, hM, F, e, he⟩ := exists_filling_neg hk h hn x.2
    have : Module.Finite ℤ F.homology := F.finite_homology
    refine ⟨⟨M, F⟩, hM, ?_⟩
    change signature F.form = _
    rw [signature_congr (B₁ := -x.2.form) e he, signature_neg]
  · obtain ⟨M, hM, F, hF⟩ := exists_filling_signature_ne_zero hk h hn heven
    have : Module.Finite ℤ F.homology := F.finite_homology
    exact ⟨⟨M, F⟩, hM, hF⟩

theorem Filling.represented_neg {M : OrientedHomotopySphere.{u} n} (F : Filling k M) {x : F.homology}
    (hx : F.Represented x) : F.Represented (-x) := by
  obtain ⟨T, g, hg, rfl⟩ := hx
  refine ⟨T, -g, ?_, map_neg _ _⟩
  rw [AddSubgroup.zmultiples_neg, hg]

theorem Filling.represented_add_of_form_eq_zero {M : OrientedHomotopySphere.{u} n} (F : Filling k M)
    (hk : 3 ≤ k) (h : k + k = n + 1) (hodd : Odd k)
    (f g : C(SmoothCobordism.HandleSphere (k + 1), F.total)) (hf : F.IsEmbeddedSphere f)
    (hg : F.IsEmbeddedSphere g) (x y : F.homology) (hx : F.Carries f x) (hy : F.Carries g y)
    (hμ : ∃ μ, F.form x μ = 1) (h0 : F.form x y = 0) (hfn : ¬F.Extends f)
    (hgn : ¬F.Extends g) : F.Represented (x + y) := by
  obtain ⟨Φ, hΦ, hd⟩ := F.exists_diffeomorph_disjoint hk h f g hf hg x y hx hy hμ h0
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ : C(F.total, F.total) := ⟨Φ, Φ.continuous⟩ with hφ
  have hg' : F.IsEmbeddedSphere (φ.comp g) := by
    refine ⟨Φ.toHomeomorph.isEmbedding.comp hg.isEmbedding, Φ.contMDiff.comp hg.contMDiff,
      fun s => ?_, fun s => ?_⟩
    · have hd' : mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) (Φ ∘ g) s =
          (mfderiv (manifoldModel (n + 1)) (manifoldModel (n + 1)) Φ (g s)).comp
            (mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) g s) :=
        mfderiv_comp s (Φ.contMDiff.mdifferentiableAt hne)
          ((hg.contMDiff s).mdifferentiableAt hne)
      change Injective (mfderiv (𝓡 (k + 1 - 1)) (manifoldModel (n + 1)) (Φ ∘ g) s)
      rw [hd']
      exact ((Φ.isLocalDiffeomorph (g s)).mfderivToContinuousLinearEquiv hne).injective.comp
        (hg.injective_mfderiv s)
    · exact ((Φ.isLocalDiffeomorph (g s)).isInteriorPoint_iff hne).1 (hg.isInteriorPoint s)
  have hy' : F.Carries (φ.comp g) y := by
    obtain ⟨a, ha, rfl⟩ := hy
    refine ⟨a, ha, ?_⟩
    refine (LinearMap.congr_fun (OAI.Topology.SingularHomology.Homology.map_comp ℤ g φ k) a).trans ?_
    change OAI.Topology.SingularHomology.Homology.map ℤ φ k _ = _
    rw [OAI.Topology.SingularHomology.Homology.map_eq_of_homotopic ℤ hΦ,
      OAI.Topology.SingularHomology.Homology.map_id]
    rfl
  have hgn' : ¬F.Extends (φ.comp g) := by
    rintro ⟨T, hT⟩
    refine hgn ⟨⟨T.dim_eq, Φ.symm ∘ T.toFun,
      ⟨Φ.symm.toHomeomorph.isOpenEmbedding.comp T.isSmoothOpenEmbedding.isOpenEmbedding,
        fun p => (T.isSmoothOpenEmbedding.isLocalDiffeomorph p).comp (manifoldModel (n + 1)) _
          (Φ.symm.isLocalDiffeomorph _)⟩⟩, fun s => ?_⟩
    change Φ.symm (T.toFun (s, 0)) = g s
    rw [hT]
    exact Φ.symm_apply_apply (g s)
  obtain ⟨e, -, hec, hex⟩ := F.exists_extends_carries_add hk h hodd f (φ.comp g) hf hg' hd x y hx
    hy' hfn hgn'
  exact F.represented_of_extends hec hex

theorem Filling.exists_surgery_step {M : OrientedHomotopySphere.{u} n} (F : Filling k M) (hk : 3 ≤ k)
    (h : k + k = n + 1) (hodd : Odd k) (v w : F.homology) (hvw : F.form v w = 1)
    (hv : F.Represented v) :
    ∃ (F' : Filling k M) (s : IsotropicSplitting F.form (-1))
      (e : F'.homology ≃ₗ[ℤ] s.rest), s.lam = v ∧ s.mu = w ∧
        Module.finrank ℤ F'.homology + 2 = Module.finrank ℤ F.homology ∧
        (∀ a b, F'.form a b = s.restForm (e a) (e b)) ∧
          ∀ a, F.Represented (e a) → F'.Represented a := by
  have := F.free_homology hk h
  have := F.finite_homology
  let s : IsotropicSplitting F.form (-1) :=
    ⟨v, w, F.form_self hk h hodd v, hvw, by rw [F.form_swap hk h, hodd.neg_one_pow, hvw, mul_one]⟩
  obtain ⟨F', e, he, hrep⟩ := F.exists_surgery hk h s hv
  refine ⟨F', s, e, rfl, rfl, ?_, he, hrep⟩
  rw [e.finrank_eq]
  exact s.finrank_rest (by norm_num)

def IsKervairePair (x : Σ M : OrientedHomotopySphere.{u} n, Filling k M) : Prop :=
  Module.finrank ℤ x.2.homology = 2 ∧
    ∃ e f : x.2.homology, x.2.form e f = 1 ∧ ¬x.2.Represented e ∧ ¬x.2.Represented f

theorem theta_mk_eq_zero_or_isKervairePair (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    (hodd : Odd k) (x : Σ M : OrientedHomotopySphere.{u} n, Filling k M) :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk x.1 = 0 ∨ ∃ y : Σ M : OrientedHomotopySphere.{u} n, Filling k M,
      IsKervairePair y ∧ Theta.mk y.1 = Theta.mk x.1 := by
  let := thetaAddCommGroup.{u} n hn
  induction hr : Module.finrank ℤ x.2.homology using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    have := x.2.free_homology hk h
    have := x.2.finite_homology
    cases subsingleton_or_nontrivial x.2.homology with
    | inl hs => exact Or.inl (x.2.theta_mk_eq_zero hk h hn)
    | inr hs =>
      have halt : x.2.form.IsAlt := fun a => x.2.form_self hk h hodd a
      obtain ⟨m, ⟨b⟩⟩ := exists_symplecticBasis x.2.form halt (x.2.bijective_form hk h)
      have step (v w : x.2.homology) (hvw : x.2.form v w = 1) (hv : x.2.Represented v) :
          Theta.mk x.1 = 0 ∨ ∃ y : Σ M : OrientedHomotopySphere.{u} n, Filling k M,
            IsKervairePair y ∧ Theta.mk y.1 = Theta.mk x.1 := by
        obtain ⟨F', s, e, -, -, hrank, -, -⟩ := x.2.exists_surgery_step hk h hodd v w hvw hv
        exact ih (Module.finrank ℤ F'.homology) (by omega) ⟨x.1, F'⟩ rfl
      have hlm (i) : x.2.form (b.lam i) (b.mu i) = 1 := by rw [b.lam_mu, ite_eq_left rfl]
      by_cases hrep : ∃ i, x.2.Represented (b.lam i) ∨ x.2.Represented (b.mu i)
      · obtain ⟨i, hi | hi⟩ := hrep
        · exact step _ _ (hlm i) hi
        · refine step (b.mu i) (-b.lam i) ?_ hi
          rw [map_neg, x.2.form_swap hk h, hodd.neg_one_pow, hlm]
          norm_num
      push Not at hrep
      match m, b, hlm, hrep with
      | 0, b, _, _ =>
        have hbot : (⊥ : Submodule ℤ x.2.homology) = ⊤ := by
          rw [← b.span_eq_top, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty,
            Submodule.span_empty]
        obtain ⟨a, ha⟩ := exists_ne (0 : x.2.homology)
        exact absurd ((Submodule.mem_bot ℤ).1 (hbot ▸ Submodule.mem_top (x := a))) ha
      | 1, b, hlm, hrep =>
        refine Or.inr ⟨x, ⟨?_, b.lam 0, b.mu 0, hlm 0, (hrep 0).1, (hrep 0).2⟩, rfl⟩
        have hskew : x.2.form (b.mu 0) (b.lam 0) = -1 := by
          rw [x.2.form_swap hk h, hodd.neg_one_pow, hlm, mul_one]
        let s : IsotropicSplitting x.2.form (-1) :=
          ⟨b.lam 0, b.mu 0, halt _, hlm 0, hskew⟩
        have hrest : s.rest = ⊥ := by
          refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
          have ha' : a ∈ Submodule.span ℤ ({b.lam 0, b.mu 0} : Set x.2.homology) := by
            have hsp := b.span_eq_top
            rw [Set.range_unique, Set.range_unique, Set.singleton_union] at hsp
            exact hsp ▸ Submodule.mem_top
          obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 ha'
          have h₁ : x.2.form (b.lam 0) (c • b.lam 0 + d • b.mu 0) = 0 := ha.1
          have h₂ : x.2.form (b.mu 0) (c • b.lam 0 + d • b.mu 0) = 0 := ha.2
          rw [map_add, map_smul, map_smul, halt, hlm, smul_zero, zero_add, smul_eq_mul,
            mul_one] at h₁
          rw [map_add, map_smul, map_smul, halt, hskew, smul_zero, add_zero, smul_eq_mul,
            mul_neg_one, neg_eq_zero] at h₂
          rw [h₁, h₂, zero_smul, zero_smul, add_zero]
        have := s.finrank_rest (by norm_num)
        rw [hrest, finrank_bot] at this
        omega
      | m + 2, b, hlm, hrep =>
        obtain ⟨f, hf, hfx⟩ := x.2.exists_embeddedSphere hk h (b.lam 0)
        obtain ⟨g, hg, hgy⟩ := x.2.exists_embeddedSphere hk h (b.lam 1)
        have h0 : x.2.form (b.lam 0) (b.lam 1) = 0 := b.lam_lam 0 1
        refine step (b.lam 0 + b.lam 1) (b.mu 0) ?_ (x.2.represented_add_of_form_eq_zero hk h
          hodd f g hf hg _ _ hfx hgy ⟨_, hlm 0⟩ h0
          (fun he => (hrep 0).1 (x.2.represented_of_extends hfx he))
          (fun he => (hrep 1).1 (x.2.represented_of_extends hgy he)))
        have h10 : (1 : Fin (m + 2)) ≠ 0 := one_ne_zero
        rw [map_add, LinearMap.add_apply, hlm, b.lam_mu, ite_eq_right h10, add_zero]

theorem theta_mk_add_eq_zero_of_isKervairePair (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n)
    (hodd : Odd k) (x y : Σ M : OrientedHomotopySphere.{u} n, Filling k M)
    (hx : IsKervairePair x) (hy : IsKervairePair y) :
    letI := thetaAddCommGroup.{u} n hn
    Theta.mk x.1 + Theta.mk y.1 = 0 := by
  let := thetaAddCommGroup.{u} n hn
  obtain ⟨hrx, e₁, f₁, h₁, he₁, hf₁⟩ := hx
  obtain ⟨hry, e₂, f₂, h₂, he₂, hf₂⟩ := hy
  obtain ⟨M, hM, F, e, he, hs₁, hs₂⟩ := exists_filling_sum hk h hn x.2 y.2
  rw [← hM]
  have hform (p q : x.2.homology) (p' q' : y.2.homology) :
      F.form (e.symm (p, p')) (e.symm (q, q')) = x.2.form p q + y.2.form p' q' := by
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
    rfl
  have sphere₁ (a : x.2.homology) (ha : ¬x.2.Represented a) :
      ∃ g, F.IsEmbeddedSphere g ∧ F.Carries g (e.symm (a, 0)) ∧ ¬F.Extends g := by
    obtain ⟨f, hf, hfa⟩ := x.2.exists_embeddedSphere hk h a
    obtain ⟨g, hg, hga, hge⟩ := hs₁ a f hf hfa
    exact ⟨g, hg, hga, fun hext => ha (x.2.represented_of_extends hfa (hge hext))⟩
  have sphere₂ (a : y.2.homology) (ha : ¬y.2.Represented a) :
      ∃ g, F.IsEmbeddedSphere g ∧ F.Carries g (e.symm (0, a)) ∧ ¬F.Extends g := by
    obtain ⟨f, hf, hfa⟩ := y.2.exists_embeddedSphere hk h a
    obtain ⟨g, hg, hga, hge⟩ := hs₂ a f hf hfa
    exact ⟨g, hg, hga, fun hext => ha (y.2.represented_of_extends hfa (hge hext))⟩
  have hsx (p q : x.2.homology) (hpq : x.2.form p q = 1) : x.2.form q p = -1 := by
    rw [x.2.form_swap hk h, hodd.neg_one_pow, hpq, mul_one]
  have hsy (p q : y.2.homology) (hpq : y.2.form p q = 1) : y.2.form q p = -1 := by
    rw [y.2.form_swap hk h, hodd.neg_one_pow, hpq, mul_one]
  have hxs (a : x.2.homology) : x.2.form a a = 0 := x.2.form_self hk h hodd a
  have hys (a : y.2.homology) : y.2.form a a = 0 := y.2.form_self hk h hodd a
  have hnf₁ : ¬x.2.Represented (-f₁) := fun h' => hf₁ (by
    have := x.2.represented_neg h'
    rwa [neg_neg] at this)
  obtain ⟨g₁, hg₁, hc₁, hn₁⟩ := sphere₁ e₁ he₁
  obtain ⟨g₂, hg₂, hc₂, hn₂⟩ := sphere₂ e₂ he₂
  have hsum : F.Represented (e.symm (e₁, e₂)) := by
    have hsum' : F.Represented (e.symm (e₁, 0) + e.symm (0, e₂)) := by
      refine F.represented_add_of_form_eq_zero hk h hodd g₁ g₂ hg₁ hg₂ _ _ hc₁ hc₂
        ⟨e.symm (f₁, 0), ?_⟩ ?_ hn₁ hn₂
      · rw [hform, h₁, map_zero, add_zero]
      · rw [hform, map_zero, map_zero, LinearMap.zero_apply, add_zero]
    rwa [← map_add, Prod.mk_add_mk, add_zero, zero_add] at hsum'
  have hv₀ : F.form (e.symm (e₁, e₂)) (e.symm (f₁, 0)) = 1 := by
    rw [hform, h₁, map_zero, add_zero]
  obtain ⟨F', s, e', hlam, hmu, hrank, hF', hrep⟩ := F.exists_surgery_step hk h hodd _ _ hv₀ hsum
  obtain ⟨g₃, hg₃, hc₃, hn₃⟩ := sphere₁ (-f₁) hnf₁
  obtain ⟨g₄, hg₄, hc₄, hn₄⟩ := sphere₂ f₂ hf₂
  have hw : F.Represented (e.symm (-f₁, f₂)) := by
    have hw' : F.Represented (e.symm (-f₁, 0) + e.symm (0, f₂)) := by
      refine F.represented_add_of_form_eq_zero hk h hodd g₃ g₄ hg₃ hg₄ _ _ hc₃ hc₄
        ⟨e.symm (e₁, 0), ?_⟩ ?_ hn₃ hn₄
      · rw [hform, map_neg, LinearMap.neg_apply, hsx _ _ h₁, neg_neg, map_zero, add_zero]
      · rw [hform, map_zero, map_zero, LinearMap.zero_apply, add_zero]
    rwa [← map_add, Prod.mk_add_mk, add_zero, zero_add] at hw'
  have hwrest : e.symm (-f₁, f₂) ∈ s.rest := by
    refine ⟨?_, ?_⟩
    · change F.form s.lam _ = 0
      rw [hlam, hform, map_neg, h₁, h₂]
      rfl
    · change F.form s.mu _ = 0
      rw [hmu, hform, map_neg, hxs, map_zero, LinearMap.zero_apply, neg_zero, add_zero]
  have hzrest : e.symm (0, -e₂) ∈ s.rest := by
    refine ⟨?_, ?_⟩
    · change F.form s.lam _ = 0
      rw [hlam, hform, map_zero, map_neg, hys, neg_zero, add_zero]
    · change F.form s.mu _ = 0
      rw [hmu, hform, map_zero, map_zero, LinearMap.zero_apply, add_zero]
  have hwz : F.form (e.symm (-f₁, f₂)) (e.symm (0, -e₂)) = 1 := by
    rw [hform, map_zero, map_neg, hsy _ _ h₂]
    rfl
  set v' : F'.homology := e'.symm ⟨_, hwrest⟩ with hv'
  set w' : F'.homology := e'.symm ⟨_, hzrest⟩ with hw'
  have hv'w' : F'.form v' w' = 1 := by
    rw [hF', hv', hw', e'.apply_symm_apply, e'.apply_symm_apply]
    exact hwz
  have hv'rep : F'.Represented v' := by
    refine hrep v' ?_
    rw [hv', e'.apply_symm_apply]
    exact hw
  obtain ⟨F'', s', e'', -, -, hrank', -, -⟩ := F'.exists_surgery_step hk h hodd v' w' hv'w' hv'rep
  have := x.2.free_homology hk h
  have := x.2.finite_homology
  have := y.2.free_homology hk h
  have := y.2.finite_homology
  have := F''.free_homology hk h
  have := F''.finite_homology
  have h4 : Module.finrank ℤ F.homology = 4 := by
    rw [e.finrank_eq, Module.finrank_prod, hrx, hry]
  have h0 : Module.finrank ℤ F''.homology = 0 := by omega
  have : Subsingleton F''.homology := Module.finrank_zero_iff.1 h0
  exact F''.theta_mk_eq_zero hk h hn

theorem card_closure (hk : 3 ≤ k) (h : k + k = n + 1) (hn : 5 ≤ n) (hodd : Odd k) :
    letI := thetaAddCommGroup.{u} n hn
    Nat.card (AddSubgroup.closure
        {c : Theta.{u} n | ∃ M, Theta.mk M = c ∧ BoundsParallelizable M}) = 1 ∨
      Nat.card (AddSubgroup.closure
        {c : Theta.{u} n | ∃ M, Theta.mk M = c ∧ BoundsParallelizable M}) = 2 := by
  let := thetaAddCommGroup.{u} n hn
  rw [closure_boundsParallelizable_eq hk h hn]
  by_cases h0 : ∀ x : Σ M : OrientedHomotopySphere.{u} n, Filling k M, Theta.mk x.1 = 0
  · refine Or.inl ?_
    have hbot : AddSubgroup.closure (Set.range
        fun x : Σ M : OrientedHomotopySphere.{u} n, Filling k M => Theta.mk x.1) = ⊥ := by
      refine AddSubgroup.closure_eq_bot_iff.2 ?_
      rintro _ ⟨x, rfl⟩
      exact h0 x
    rw [hbot]
    exact AddSubgroup.card_bot
  refine Or.inr ?_
  push Not at h0
  obtain ⟨x, hx⟩ := h0
  obtain ⟨y, hy, hyx⟩ := (theta_mk_eq_zero_or_isKervairePair hk h hn hodd x).resolve_left hx
  have hy0 : Theta.mk y.1 ≠ 0 := hyx ▸ hx
  have h2 := theta_mk_add_eq_zero_of_isKervairePair hk h hn hodd y y hy hy
  have hz : AddSubgroup.closure (Set.range
      fun x : Σ M : OrientedHomotopySphere.{u} n, Filling k M => Theta.mk x.1) =
        AddSubgroup.zmultiples (Theta.mk y.1) := by
    refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
      (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.subset_closure ⟨y, rfl⟩))
    rintro _ ⟨z, rfl⟩
    rcases theta_mk_eq_zero_or_isKervairePair hk h hn hodd z with hz | ⟨w, hw, hwz⟩
    · change Theta.mk z.1 ∈ _
      rw [hz]
      exact zero_mem _
    · have h3 := theta_mk_add_eq_zero_of_isKervairePair hk h hn hodd w y hw hy
      have e : Theta.mk z.1 = Theta.mk y.1 := by
        rw [← hwz]
        exact add_right_cancel (h3.trans h2.symm)
      change Theta.mk z.1 ∈ _
      rw [e]
      exact AddSubgroup.mem_zmultiples _
  rw [hz, Nat.card_zmultiples]
  exact addOrderOf_eq_prime ((two_nsmul _).trans h2) hy0

end Novikov.HomotopySphere.EvenSurgery
