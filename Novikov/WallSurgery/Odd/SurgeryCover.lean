module

public import Novikov.HomotopySphere.OddSurgery.Connectivity
public import Novikov.WallSurgery.Even.Defs
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.HomotopySphere.OddSurgery (unitDisc tubeCore exists_homotopy_avoiding)
open Novikov.WallSurgery.Even (UniversalCover Cover)

universe u v

section Push

variable {E E' S : Type*} [TopologicalSpace E] [TopologicalSpace E'] [T2Space E]
  [TopologicalSpace S] [CompactSpace S] {c : ℕ} {p : C(E', E)} {τ : C(S × unitDisc c, E)}

theorem exists_homotopy_avoiding_lift (hp : IsCoveringMap p) (hτ : IsOpenEmbedding τ)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {m : ℕ} (e : K → Fin m → ℝ)
    (he : Continuous e) (hei : Injective e) (hmc : m < c) (f : C(K, E')) (A : Set K)
    (hA : IsClosed A) (hfA : ∀ a ∈ A, p (f a) ∉ tubeCore τ) :
    ∃ f' : C(K, E'), f.HomotopicRel f' A ∧ ∀ x, p (f' x) ∉ tubeCore τ := by
  obtain ⟨g, ⟨H⟩, hg⟩ := exists_homotopy_avoiding τ hτ e he hei hmc (p.comp f) A hA hfA
  have h0 : ∀ a, H.toContinuousMap (0, a) = p (f a) := fun a => H.apply_zero a
  set L := hp.liftHomotopy H.toContinuousMap f h0 with hL
  have hLp : ∀ t a, p (L (t, a)) = H (t, a) := fun t a =>
    congrFun (hp.liftHomotopy_lifts H.toContinuousMap f h0) (t, a)
  have hL0 : ∀ a, L (0, a) = f a := fun a => hp.liftHomotopy_zero H.toContinuousMap f h0 a
  have hrel : ∀ t, ∀ a ∈ A, L (t, a) = f a := by
    intro t a ha
    have h := hp.eq_of_comp_eq (A := I) (g₁ := fun t => L (t, a)) (g₂ := fun _ => f a)
      (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun t => by
        change p (L (t, a)) = p (f a)
        rw [hLp, H.eq_fst t ha]
        rfl) 0 (hL0 a)
    exact congrFun h t
  refine ⟨⟨fun a => L (1, a), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨{ toContinuousMap := L, map_zero_left := hL0, map_one_left := fun _ => rfl,
       prop' := hrel }⟩, fun x => ?_⟩
  change p (L (1, x)) ∉ tubeCore τ
  rw [hLp, H.apply_one]
  exact hg x

theorem exists_joined_avoiding (hp : IsCoveringMap p) (hτ : IsOpenEmbedding τ) (hc : 0 < c)
    (x : E') : ∃ y : E', p y ∉ tubeCore τ ∧ Joined x y := by
  obtain ⟨f', ⟨H⟩, hf'⟩ := exists_homotopy_avoiding_lift hp hτ (K := Unit) (m := 0)
    (fun _ => Fin.elim0) continuous_const (fun _ _ _ => rfl) hc (ContinuousMap.const _ x) ∅
    isClosed_empty (fun _ h => h.elim)
  exact ⟨f' (), hf' _, ⟨⟨⟨fun t => H (t, ()),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩, H.apply_zero _,
    H.apply_one _⟩⟩⟩

theorem exists_path_avoiding (hp : IsCoveringMap p) (hτ : IsOpenEmbedding τ) (hc : 1 < c)
    {x y : E'} (q : Path x y) (hx : p x ∉ tubeCore τ) (hy : p y ∉ tubeCore τ) :
    ∃ q' : Path x y, q.Homotopic q' ∧ ∀ t, p (q' t) ∉ tubeCore τ := by
  have he : Continuous fun t : I => fun _ : Fin 1 => (t : ℝ) :=
    continuous_pi fun _ => continuous_subtype_val
  have hei : Injective fun t : I => fun _ : Fin 1 => (t : ℝ) := fun t t' h =>
    Subtype.ext (congrFun h 0)
  obtain ⟨f', ⟨H⟩, hf'⟩ := exists_homotopy_avoiding_lift hp hτ _ he hei hc q.toContinuousMap
    {0, 1} (Set.toFinite _).isClosed (by
      rintro t (rfl | rfl)
      · change p (q 0) ∉ tubeCore τ
        rw [q.source]
        exact hx
      · change p (q 1) ∉ tubeCore τ
        rw [q.target]
        exact hy)
  have h0 : f' 0 = x := (H.fst_eq_snd (mem_insert _ _)).symm.trans q.source
  have h1 : f' 1 = y :=
    (H.fst_eq_snd (mem_insert_of_mem _ (mem_singleton _))).symm.trans q.target
  refine ⟨⟨f', h0, h1⟩, ⟨?_⟩, hf'⟩
  exact H

theorem simplyConnectedSpace_avoiding [SimplyConnectedSpace E'] (hp : IsCoveringMap p)
    (hτ : IsOpenEmbedding τ) (hc : 2 < c) :
    SimplyConnectedSpace {x : E' | p x ∉ tubeCore τ} := by
  rw [simply_connected_iff_paths_homotopic']
  have incl : Continuous (Subtype.val : {x : E' | p x ∉ tubeCore τ} → E') :=
    continuous_subtype_val
  refine ⟨?_, fun {a b} q₁ q₂ => ?_⟩
  · have hne : Nonempty {x : E' | p x ∉ tubeCore τ} := by
      obtain ⟨x⟩ := (inferInstance : Nonempty E')
      obtain ⟨y, hy, -⟩ := exists_joined_avoiding hp hτ (by omega) x
      exact ⟨⟨y, hy⟩⟩
    refine ⟨hne, fun a b => ?_⟩
    obtain ⟨q⟩ := PathConnectedSpace.joined a.1 b.1
    obtain ⟨q', -, hq'⟩ := exists_path_avoiding hp hτ (by omega) q a.2 b.2
    exact ⟨⟨⟨fun t => ⟨q' t, hq' t⟩, q'.continuous.subtype_mk _⟩,
      Subtype.ext q'.source, Subtype.ext q'.target⟩⟩
  · obtain ⟨H⟩ : Path.Homotopic (q₁.map incl) (q₂.map incl) :=
      SimplyConnectedSpace.paths_homotopic _ _
    have he : Continuous fun w : I × I => (![(w.1 : ℝ), (w.2 : ℝ)] : Fin 2 → ℝ) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_subtype_val.comp continuous_fst
      · exact continuous_subtype_val.comp continuous_snd
    have hei : Injective fun w : I × I => (![(w.1 : ℝ), (w.2 : ℝ)] : Fin 2 → ℝ) :=
      fun v w h => Prod.ext (Subtype.ext (congrFun h 0)) (Subtype.ext (congrFun h 1))
    set A : Set (I × I) := {w | w.1 = 0 ∨ w.1 = 1 ∨ w.2 = 0 ∨ w.2 = 1} with hAdef
    have hA : IsClosed A := (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const)))
    have hHA : ∀ w ∈ A, p (H.toContinuousMap w) ∉ tubeCore τ := by
      rintro ⟨t, s⟩ (h | h | h | h)
      · obtain rfl : t = 0 := h
        change p (H (0, s)) ∉ tubeCore τ
        rw [H.apply_zero]
        exact (q₁ s).2
      · obtain rfl : t = 1 := h
        change p (H (1, s)) ∉ tubeCore τ
        rw [H.apply_one]
        exact (q₂ s).2
      · obtain rfl : s = 0 := h
        change p (H (t, 0)) ∉ tubeCore τ
        rw [H.source]
        exact a.2
      · obtain rfl : s = 1 := h
        change p (H (t, 1)) ∉ tubeCore τ
        rw [H.target]
        exact b.2
    obtain ⟨G, ⟨K⟩, hG⟩ := exists_homotopy_avoiding_lift hp hτ _ he hei hc H.toContinuousMap A
      hA hHA
    have hGA : ∀ w ∈ A, G w = H w := fun w hw => (K.fst_eq_snd hw).symm
    refine ⟨{ toFun := fun w => ⟨G w, hG w⟩
              continuous_toFun := G.continuous.subtype_mk _
              map_zero_left := fun s => Subtype.ext ?_
              map_one_left := fun s => Subtype.ext ?_
              prop' := fun t s hs => Subtype.ext ?_ }⟩
    · change G (0, s) = (q₁ s).1
      rw [hGA (0, s) (Or.inl rfl), H.apply_zero]
      rfl
    · change G (1, s) = (q₂ s).1
      rw [hGA (1, s) (Or.inr (Or.inl rfl)), H.apply_one]
      rfl
    · change G (t, s) = (q₁ s).1
      rcases hs with rfl | hs
      · rw [hGA (t, 0) (Or.inr (Or.inr (Or.inl rfl))), H.source, q₁.source]
      · rw [mem_singleton_iff] at hs
        subst hs
        rw [hGA (t, 1) (Or.inr (Or.inr (Or.inr rfl))), H.target, q₁.target]

theorem simplyConnectedSpace_of_avoiding (hp : IsCoveringMap p) (hτ : IsOpenEmbedding τ)
    (hc : 1 < c) [Nonempty E'] [SimplyConnectedSpace {x : E' | p x ∉ tubeCore τ}] :
    SimplyConnectedSpace E' := by
  have incl : Continuous (Subtype.val : {x : E' | p x ∉ tubeCore τ} → E') :=
    continuous_subtype_val
  have joined : ∀ x : E', ∃ y : {x : E' | p x ∉ tubeCore τ}, Joined x y.1 := fun x => by
    obtain ⟨y, hy, h⟩ := exists_joined_avoiding hp hτ (by omega) x
    exact ⟨⟨y, hy⟩, h⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨⟨inferInstance, fun a b => ?_⟩, fun x q => ?_⟩
  · obtain ⟨a', ha⟩ := joined a
    obtain ⟨b', hb⟩ := joined b
    exact ha.trans (((PathConnectedSpace.joined a' b').map incl).trans hb.symm)
  · obtain ⟨y, ⟨α⟩⟩ := joined x
    obtain ⟨r, hr, hav⟩ := exists_path_avoiding hp hτ hc (α.symm.trans (q.trans α)) y.2 y.2
    let r' : Path y y := ⟨⟨fun t => ⟨r t, hav t⟩, r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
    have h₁ : Path.Homotopic r' (Path.refl y) := SimplyConnectedSpace.paths_homotopic _ _
    have h₂ : Path.Homotopic r (Path.refl y.1) := h₁.map ⟨Subtype.val, incl⟩
    have h₃ := Path.Homotopic.Quotient.eq.2 (hr.trans h₂)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h₃
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_refl]
    have h₄ := congrArg (fun z => Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk α)
      (Path.Homotopic.Quotient.trans z
        (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk α)))) h₃
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk α)
        (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk α))] using h₄

end Push

section CoverMap

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] (U : UniversalCover π Y)
  {X W : Type u} [TopologicalSpace X] [TopologicalSpace W] {φ : C(X, Y)} {ψ : C(W, Y)}
  {old : C(X, W)}

theorem exists_coverHomeomorph (ho : IsOpenEmbedding old) (hh : (ψ.comp old).Homotopic φ) :
    ∃ h : Cover U φ ≃ₜ (Cover.base U ψ ⁻¹' range old : Set (Cover U ψ)),
      (∀ x, (h x).1.1.1 = old x.1.1) ∧ (∀ (g : π) x, (h (g • x)).1 = g • (h x).1) ∧
      (⟨fun x => (h x).1.1.2, (Cover.map U ψ).continuous.comp
        (continuous_subtype_val.comp h.continuous)⟩ : C(Cover U φ, U.space)).Homotopic
        (Cover.map U φ) := by
  obtain ⟨H⟩ := hh.symm
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have hsm : ∀ (g : π) (e : U.space), U.proj (g • e) = U.proj e := U.proj_smul
  have : ContinuousConstSMul π U.space := inferInstance
  let G : C(I × Cover U φ, Y) := ⟨fun z => H (z.1, z.2.1.1),
    H.continuous.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))⟩
  have hG0 : ∀ x, G (0, x) = U.proj (Cover.map U φ x) := fun x =>
    (H.apply_zero _).trans x.2
  set Gl := cov.liftHomotopy G (Cover.map U φ) hG0 with hGl
  have hGp : ∀ t x, U.proj (Gl (t, x)) = H (t, x.1.1) := fun t x =>
    congrFun (cov.liftHomotopy_lifts G (Cover.map U φ) hG0) (t, x)
  have hGz : ∀ x, Gl (0, x) = x.1.2 := fun x => cov.liftHomotopy_zero G (Cover.map U φ) hG0 x
  have hrange : ∀ w : range old, old (ho.toHomeomorph.symm w) = w.1 := fun w =>
    congrArg Subtype.val (ho.toHomeomorph.apply_symm_apply w)
  let O : Set (Cover U ψ) := Cover.base U ψ ⁻¹' range old
  have hb : Continuous fun y : O => ho.toHomeomorph.symm ⟨y.1.1.1, y.2⟩ :=
    ho.toHomeomorph.symm.continuous.comp
      (((Cover.base U ψ).continuous.comp continuous_subtype_val).subtype_mk _)
  have he : Continuous fun y : O => y.1.1.2 :=
    (Cover.map U ψ).continuous.comp continuous_subtype_val
  let K : C(I × O, Y) := ⟨fun z => H (σ z.1, ho.toHomeomorph.symm ⟨z.2.1.1.1, z.2.2⟩),
    H.continuous.comp ((continuous_symm.comp continuous_fst).prodMk (hb.comp continuous_snd))⟩
  have hK0 : ∀ y, K (0, y) = U.proj ((⟨fun y : O => y.1.1.2, he⟩ : C(O, U.space)) y) := by
    intro y
    change H (σ 0, ho.toHomeomorph.symm ⟨y.1.1.1, y.2⟩) = U.proj y.1.1.2
    rw [symm_zero, H.apply_one]
    exact (congrArg ψ (hrange _)).trans y.1.2
  set Kl := cov.liftHomotopy K ⟨fun y : O => y.1.1.2, he⟩ hK0 with hKl
  have hKp : ∀ t y, U.proj (Kl (t, y)) = H (σ t, ho.toHomeomorph.symm ⟨y.1.1.1, y.2⟩) :=
    fun t y => congrFun (cov.liftHomotopy_lifts K _ hK0) (t, y)
  have hKz : ∀ y, Kl (0, y) = y.1.1.2 := fun y => cov.liftHomotopy_zero K _ hK0 y
  have hfm : ∀ x : Cover U φ, ψ (old x.1.1) = U.proj (Gl (1, x)) := fun x => by
    rw [hGp, H.apply_one]
    rfl
  have hfc : Continuous fun x : Cover U φ => old x.1.1 :=
    old.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hG1 : Continuous fun x : Cover U φ => Gl (1, x) :=
    Gl.continuous.comp (continuous_const.prodMk continuous_id)
  let f : Cover U φ → O := fun x => ⟨⟨(old x.1.1, Gl (1, x)), hfm x⟩, mem_range_self _⟩
  have hf : Continuous f := ((hfc.prodMk hG1).subtype_mk _).subtype_mk _
  have hgm : ∀ y : O, φ (ho.toHomeomorph.symm ⟨y.1.1.1, y.2⟩) = U.proj (Kl (1, y)) :=
    fun y => by
      rw [hKp, symm_one, H.apply_zero]
  have hK1 : Continuous fun y : O => Kl (1, y) :=
    Kl.continuous.comp (continuous_const.prodMk continuous_id)
  let g : O → Cover U φ := fun y =>
    ⟨(ho.toHomeomorph.symm ⟨y.1.1.1, y.2⟩, Kl (1, y)), hgm y⟩
  have hg : Continuous g := (hb.prodMk hK1).subtype_mk _
  have huniq : ∀ (γ₁ γ₂ : C(I, U.space)), (∀ t, U.proj (γ₁ t) = U.proj (γ₂ t)) →
      γ₁ 0 = γ₂ 0 → γ₁ 1 = γ₂ 1 := fun γ₁ γ₂ h h0 =>
    congrFun (cov.eq_of_comp_eq γ₁.continuous γ₂.continuous (funext h) 0 h0) 1
  have hinv : ∀ x : Cover U φ, ho.toHomeomorph.symm ⟨old x.1.1, mem_range_self _⟩ = x.1.1 :=
    fun x => ho.toHomeomorph.symm_apply_apply x.1.1
  have hgf : ∀ x, g (f x) = x := by
    intro x
    refine Subtype.ext (Prod.ext (hinv x) ?_)
    change Kl (1, f x) = x.1.2
    have h := huniq ⟨fun t => Kl (t, f x), Kl.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
      ⟨fun t => Gl (σ t, x), Gl.continuous.comp (continuous_symm.prodMk continuous_const)⟩
      (fun t => by
        change U.proj (Kl (t, f x)) = U.proj (Gl (σ t, x))
        rw [hKp, hGp]
        exact congrArg (fun a => H (σ t, a)) (hinv x))
      (by
        change Kl (0, f x) = Gl (σ 0, x)
        rw [hKz, symm_zero])
    change Kl (1, f x) = Gl (σ 1, x) at h
    rw [h, symm_one, hGz]
  have hfg : ∀ y, f (g y) = y := by
    intro y
    refine Subtype.ext (Subtype.ext (Prod.ext (hrange _) ?_))
    change Gl (1, g y) = y.1.1.2
    have h := huniq ⟨fun t => Gl (t, g y), Gl.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
      ⟨fun t => Kl (σ t, y), Kl.continuous.comp (continuous_symm.prodMk continuous_const)⟩
      (fun t => by
        change U.proj (Gl (t, g y)) = U.proj (Kl (σ t, y))
        rw [hGp, hKp, symm_symm])
      (by
        change Gl (0, g y) = Kl (σ 0, y)
        rw [hGz, symm_zero])
    change Gl (1, g y) = Kl (σ 1, y) at h
    rw [h, symm_one, hKz]
  refine ⟨{ toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
            continuous_toFun := hf, continuous_invFun := hg }, fun _ => rfl, fun a x => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    change Gl (1, a • x) = a • Gl (1, x)
    have h := cov.eq_of_comp_eq (A := I) (g₁ := fun t => Gl (t, a • x))
      (g₂ := fun t => a • Gl (t, x))
      (Gl.continuous.comp (continuous_id.prodMk continuous_const))
      ((Gl.continuous.comp (continuous_id.prodMk continuous_const)).const_smul a)
      (funext fun t => by
        change U.proj (Gl (t, a • x)) = U.proj (a • Gl (t, x))
        rw [hsm, hGp, hGp]
        rfl) 0 (by
        rw [hGz, hGz]
        rfl)
    exact congrFun h 1
  · refine ContinuousMap.Homotopic.symm ⟨{
      toContinuousMap := Gl
      map_zero_left := hGz
      map_one_left := fun _ => rfl }⟩

end CoverMap

end Novikov.WallSurgery.Odd
