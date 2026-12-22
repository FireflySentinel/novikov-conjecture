module

public import Novikov.WallSurgery.Immersion.Transversal

@[expose] public section

noncomputable section

open Set Function Metric Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped unitInterval Topology.Homotopy

namespace Novikov.WallSurgery

section General

variable {E B X Y : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace Y]

theorem exists_path_lift_rel {p : C(E, B)} (hp : IsSerreFibration p) {a b : E} (α : Path a b)
    (β : Path (p a) (p b)) (h : (α.map p.continuous).Homotopic β) :
    ∃ α' : Path a b, α.Homotopic α' ∧ ∀ t, p (α' t) = β t := by
  obtain ⟨H⟩ := h
  let α₀ : C(Fin 1 → I, E) := ⟨fun c => α (c 0), α.continuous.comp (continuous_apply 0)⟩
  let Q : C(I × (Fin 1 → I), B) := ⟨fun w => H (w.1, w.2 0),
    H.continuous.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))⟩
  have hbdry : ∀ c ∈ Cube.boundary (Fin 1), c 0 = 0 ∨ c 0 = 1 := by
    rintro c ⟨j, hj⟩
    rwa [Subsingleton.elim j 0] at hj
  obtain ⟨G, hG, hG0, hGb⟩ := exists_lift_rel hp α₀ Q (fun c => H.apply_zero _) fun u c hc => by
    change H (u, c 0) = p (α (c 0))
    rcases hbdry c hc with h | h
    · rw [h, H.source, α.source]
    · rw [h, H.target, α.target]
  have hm : ∀ t : I, t = 0 ∨ t = 1 → (fun _ : Fin 1 => t) ∈ Cube.boundary (Fin 1) :=
    fun _ ht => ⟨0, ht⟩
  have hc : Continuous fun w : I × I => G (w.1, fun _ => w.2) :=
    G.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
  let α' : Path a b :=
    { toFun := fun t => G (1, fun _ => t)
      continuous_toFun := hc.comp (Continuous.prodMk_right 1)
      source' := (hGb 1 _ (hm 0 (Or.inl rfl))).trans α.source
      target' := (hGb 1 _ (hm 1 (Or.inr rfl))).trans α.target }
  refine ⟨α', ⟨{ toFun := fun w => G (w.1, fun _ => w.2)
                 continuous_toFun := hc
                 map_zero_left := fun _ => hG0 _
                 map_one_left := fun _ => rfl
                 prop' := fun u t ht => hGb u _ (hm t ht) }⟩, fun t => (hG _).trans (H.apply_one _)⟩

theorem exists_path_of_isWeakHomotopyEquivalence {f : C(X, Y)} (hf : IsWeakHomotopyEquivalence f)
    {a b : X} (γ : Path (f a) (f b)) :
    ∃ δ : Path a b, (δ.map f.continuous).Homotopic γ := by
  have hab : Joined a b := by
    have h : Joined (f a) (f b) := ⟨γ⟩
    exact Quotient.exact (hf.bijective_components.1 (a₁ := ⟦a⟧) (a₂ := ⟦b⟧) (Quotient.sound h))
  obtain ⟨δ₀⟩ := hab
  set ℓ : Path (f a) (f a) := γ.trans (δ₀.map f.continuous).symm with hℓ
  let loop : GenLoop (Fin 1) Y (f a) :=
    ⟨⟨fun c => ℓ (c 0), ℓ.continuous.comp (continuous_apply 0)⟩, fun c ⟨j, hj⟩ => by
      rw [Subsingleton.elim j 0] at hj
      rcases hj with hj | hj
      · exact (congrArg ℓ hj).trans ℓ.source
      · exact (congrArg ℓ hj).trans ℓ.target⟩
  obtain ⟨g, hg⟩ := (hf.bijective_homotopyGroup 0 a).2 ⟦loop⟧
  induction g using Quotient.inductionOn with
  | h g =>
    obtain ⟨H⟩ := (show GenLoop.Homotopic (genLoopMap f a g) loop from Quotient.exact hg)
    let l : Path a a :=
      { toFun := fun u => g.1 fun _ => u
        continuous_toFun := g.1.continuous.comp (continuous_pi fun _ => continuous_id)
        source' := g.2 _ ⟨0, Or.inl rfl⟩
        target' := g.2 _ ⟨0, Or.inr rfl⟩ }
    have hl : (l.map f.continuous).Homotopic ℓ := by
      refine ⟨{ toFun := fun w => H (w.1, fun _ => w.2)
                continuous_toFun := H.continuous.comp
                  (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
                map_zero_left := fun u => H.apply_zero _
                map_one_left := fun u => H.apply_one _
                prop' := fun s u hu => ?_ }⟩
      refine H.eq_fst s ⟨0, ?_⟩
      rcases hu with hu | hu
      · exact Or.inl hu
      · exact Or.inr hu
    refine ⟨l.trans δ₀, ?_⟩
    rw [Path.map_trans, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 hl, hℓ, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

end General

section Frames

variable {k q n : ℕ}

abbrev FramedPair (k q n : ℕ) := {w : TransversalSphere k q n × QFrameDisk k q n //
  ∀ x : Sphere k, w.2.1 (sphereToDisk x) = w.1.1.2.1 x}

def framedPairBase : C(FramedPair k q n, TransversalSphere k q n) :=
  ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩

theorem isSerreFibration_framedPairBase :
    IsSerreFibration (framedPairBase (k := k) (q := q) (n := n)) := by
  intro m g H h
  obtain ⟨r, hr, hfix⟩ := exists_cylinderRetraction (k := k)
  have ha : Continuous fun w : (Fin m → I) × Disk k => (g w.1).1.2.1 w.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp (g.continuous.comp continuous_fst)))).eval continuous_snd
  have hb : Continuous fun w : (Fin m → I) × I × Sphere k => (H (w.1, w.2.1)).1.2.1 w.2.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))).eval
        (continuous_snd.comp continuous_snd)
  obtain ⟨G, hGi, hG0, hG1⟩ := exists_glue_cylinder r hr hfix ⟨_, ha⟩ ⟨_, hb⟩
    (fun c x => by
      change (H (c, 0)).1.2.1 x = (g c).1.2.1 (sphereToDisk x)
      rw [h c]
      exact ((g c).2 x).symm)
    (fun _ _ (A : 𝔼 q →L[ℝ] 𝔼 n) => Injective A)
    (fun c x => (g c).1.2.2 x) (fun c t x => (H (c, t)).1.2.2 x)
  have hGi' : ∀ (c : Fin m → I) (p : I × Disk k), Injective (G (c, p)) := hGi
  let Gc : C((Fin m → I) × I, C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) :=
    ContinuousMap.curry ⟨fun w => G (w.1.1, w.1.2, w.2), G.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨⟨fun z => ⟨(H z, ⟨Gc z, fun x => hGi' z.1 (z.2, x)⟩), fun x => hG1 z.1 z.2 x⟩,
    Continuous.subtype_mk (H.continuous.prodMk (Gc.continuous.subtype_mk _)) _⟩,
    fun _ => rfl, fun c => ?_⟩
  exact Subtype.ext (Prod.ext (h c) (Subtype.ext (ContinuousMap.ext fun x => hG0 c x)))

def framedPair : C(TransversalDisk k q n, FramedPair k q n) :=
  ⟨fun z => ⟨(transversalRestriction z, z.1.2), fun _ => rfl⟩,
    (transversalRestriction.continuous.prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩

theorem exists_framedPair_path_fibre (hkn : k < n) (hkq : k < q)
    {z₀ z₁ : TransversalDisk k q n} (h : transversalRestriction z₀ = transversalRestriction z₁)
    (ξ : Path (framedPair z₀) (framedPair z₁))
    (hξ : ∀ t, framedPairBase (ξ t) = transversalRestriction z₁) :
    ∃ δ : Path z₀ z₁, (δ.map framedPair.continuous).Homotopic ξ := by
  set b := transversalRestriction z₁ with hb
  set f₀ : DiskImm k n := z₁.1.1 with hf₀
  set φ₀ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n) := z₁.1.2.1 with hφ₀
  have h₀ : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      φ₀ x ∘L coordinateInclusion k q = f₀.deriv x := fun x _ => z₁.2 x
  have hW := isWeakHomotopyEquivalence_transversal hkn hkq h₀
  have hg : ∀ x : Sphere k, (z₀.1.1 : DiskImm k n) (sphereToDisk x) = f₀ (sphereToDisk x) ∧
      z₀.1.1.deriv (sphereToDisk x) = f₀.deriv (sphereToDisk x) := by
    intro x
    have h1 : z₀.1.1.boundaryData = f₀.boundaryData := congrArg (fun w => w.1.1) h
    refine ⟨congrFun (congrArg BoundaryData.g h1) x, ?_⟩
    rw [← boundaryDerivative_boundaryData, ← boundaryDerivative_boundaryData, h1]
  have hfr : ∀ x : Sphere k, z₀.1.2.1 (sphereToDisk x) = φ₀ (sphereToDisk x) := fun x =>
    congrArg (fun w => w.1.2.1 x) h
  let e₀ : MapPullback (derivativeMap f₀) (columnRestriction hkq h₀) :=
    ⟨(⟨z₀.1.1, fun x hx => hg ⟨x, hx⟩⟩, ⟨φ₀ |> fun _ => z₀.1.2.1, z₀.1.2.2, fun x hx =>
      hfr ⟨x, hx⟩⟩), Subtype.ext (ContinuousMap.ext fun x => (z₀.2 x).symm)⟩
  let e₁ : MapPullback (derivativeMap f₀) (columnRestriction hkq h₀) :=
    ⟨(⟨f₀, fun _ _ => ⟨rfl, rfl⟩⟩, ⟨φ₀, z₁.1.2.2, fun _ _ => rfl⟩),
      Subtype.ext (ContinuousMap.ext fun x => (z₁.2 x).symm)⟩
  have hsph : ∀ (t : I) (x : Disk k), (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      (ξ t).1.2.1 x = φ₀ x := by
    intro t x hx
    have h1 := (ξ t).2 ⟨x, hx⟩
    have h2 : (ξ t).1.1 = b := hξ t
    rw [h2] at h1
    exact h1
  have hfc : Continuous fun t : I => (ξ t).1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val.comp ξ.continuous))
  let ξF : Path (pullbackSnd (derivativeMap f₀) (columnRestriction hkq h₀) e₀)
      (pullbackSnd (derivativeMap f₀) (columnRestriction hkq h₀) e₁) :=
    { toFun := fun t => ⟨(ξ t).1.2.1, (ξ t).1.2.2, hsph t⟩
      continuous_toFun := hfc.subtype_mk _
      source' := Subtype.ext (by
        change (ξ 0).1.2.1 = z₀.1.2.1
        rw [ξ.source]
        rfl)
      target' := Subtype.ext (by
        change (ξ 1).1.2.1 = z₁.1.2.1
        rw [ξ.target]
        rfl) }
  obtain ⟨δ, hδ⟩ := exists_path_of_isWeakHomotopyEquivalence hW ξF
  have hbd : ∀ w : MapPullback (derivativeMap f₀) (columnRestriction hkq h₀),
      w.1.1.1.boundaryData = f₀.boundaryData := by
    intro w
    refine BoundaryData.eq_of_eq ?_ ?_
    · funext x
      exact (w.1.1.2 (sphereToDisk x) x.2).1
    · funext x
      exact DFunLike.congr_fun (w.1.1.2 (sphereToDisk x) x.2).2 (x : 𝔼 k)
  let toDisk : C(MapPullback (derivativeMap f₀) (columnRestriction hkq h₀),
      TransversalDisk k q n) :=
    ⟨fun w => ⟨(w.1.1.1, ⟨w.1.2.1, w.1.2.2.1⟩), fun x =>
      (congrArg (fun a : RelativeFrame f₀ => a.1 x) w.2).symm⟩, by
      refine Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)) _
      exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)⟩
  let toPair : C(ExtendedFrame φ₀, FramedPair k q n) :=
    ⟨fun φ => ⟨(b, ⟨φ.1, φ.2.1⟩), fun x => φ.2.2 (sphereToDisk x) x.2⟩,
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hpair : ∀ w, framedPair (toDisk w) =
      toPair (pullbackSnd (derivativeMap f₀) (columnRestriction hkq h₀) w) := by
    intro w
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (hbd w) (Subtype.ext ?_))) rfl)
    exact ContinuousMap.ext fun x => w.1.2.2.2 (sphereToDisk x) x.2
  have h0 : toDisk e₀ = z₀ := rfl
  have h1 : toDisk e₁ = z₁ := rfl
  refine ⟨(δ.map toDisk.continuous).cast h0.symm h1.symm, ?_⟩
  obtain ⟨K⟩ := hδ
  refine ⟨{ toFun := fun w => toPair (K w)
            continuous_toFun := toPair.continuous.comp K.continuous
            map_zero_left := fun t => ?_
            map_one_left := fun t => ?_
            prop' := fun s t ht => ?_ }⟩
  · change toPair (K (0, t)) = framedPair (toDisk (δ t))
    rw [K.apply_zero, hpair]
    rfl
  · change toPair (K (1, t)) = ξ t
    rw [K.apply_one]
    refine Subtype.ext (Prod.ext (hξ t).symm (Subtype.ext rfl))
  · change toPair (K (s, t)) = framedPair (toDisk (δ t))
    rw [K.eq_fst s ht, hpair]
    rfl

theorem exists_transversalDisk_path (hkn : k < n) (hkq : k < q)
    (y : C(I, TransversalSphere k q n)) (z₀ z₁ : TransversalDisk k q n)
    (h₀ : transversalRestriction z₀ = y 0) (h₁ : transversalRestriction z₁ = y 1)
    (Ψ : C(I × Disk k, 𝔼 q →L[ℝ] 𝔼 n)) (hΨ : ∀ w, Injective (Ψ w))
    (hΨ0 : ∀ x, Ψ (0, x) = z₀.1.2.1 x) (hΨ1 : ∀ x, Ψ (1, x) = z₁.1.2.1 x)
    (hΨy : ∀ t x, Ψ (t, sphereToDisk x) = (y t).1.2.1 x) :
    ∃ Z : C(I, TransversalDisk k q n), Z 0 = z₀ ∧ Z 1 = z₁ ∧
      (∀ t, transversalRestriction (Z t) = y t) ∧
      ∃ Φ : C(I × I × Disk k, 𝔼 q →L[ℝ] 𝔼 n), (∀ w, Injective (Φ w)) ∧
        (∀ t x, Φ (0, t, x) = (Z t).1.2.1 x) ∧ (∀ t x, Φ (1, t, x) = Ψ (t, x)) ∧
        (∀ s t x, Φ (s, t, sphereToDisk x) = (y t).1.2.1 x) ∧
        (∀ s x, Φ (s, 0, x) = z₀.1.2.1 x) ∧ ∀ s x, Φ (s, 1, x) = z₁.1.2.1 x := by
  have hΨs : ∀ t, Continuous fun x : Disk k => Ψ (t, x) := fun t =>
    Ψ.continuous.comp (Continuous.prodMk_right t)
  have hΨc : Continuous fun t : I => (⟨fun x => Ψ (t, x), hΨs t⟩ :
      C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ Ψ.continuous
  let γf : C(I, FramedPair k q n) :=
    ⟨fun t => ⟨(y t, ⟨⟨fun x => Ψ (t, x), hΨs t⟩, fun x => hΨ _⟩), fun x => hΨy t x⟩,
      (y.continuous.prodMk (hΨc.subtype_mk _)).subtype_mk _⟩
  have hγ0 : framedPair z₀ = γf 0 := Subtype.ext (Prod.ext h₀
    (Subtype.ext (ContinuousMap.ext fun x => (hΨ0 x).symm)))
  have hγ1 : framedPair z₁ = γf 1 := Subtype.ext (Prod.ext h₁
    (Subtype.ext (ContinuousMap.ext fun x => (hΨ1 x).symm)))
  let γ : Path (framedPair z₀) (framedPair z₁) := ⟨γf, hγ0.symm, hγ1.symm⟩
  obtain ⟨G, hG, hG0⟩ := isSerreFibration_transversalRestriction (q := q) hkn 0
    (ContinuousMap.const _ z₀) (y.comp ContinuousMap.snd) (fun _ => h₀.symm)
  have hGc : Continuous fun t : I => G (default, t) := G.continuous.comp
    (Continuous.prodMk_right _)
  set z' : TransversalDisk k q n := G (default, 1) with hz'
  have hα0 : G (default, 0) = z₀ := hG0 default
  let α : Path z₀ z' := ⟨⟨fun t => G (default, t), hGc⟩, hα0, rfl⟩
  have hα : ∀ t, transversalRestriction (α t) = y t := fun t => hG (default, t)
  have h' : transversalRestriction z' = transversalRestriction z₁ := (hG (default, 1)).trans h₁.symm
  set μ : Path (framedPair z') (framedPair z₁) := (α.map framedPair.continuous).symm.trans γ with hμ
  have hbase : (μ.map framedPairBase.continuous).Homotopic
      ((Path.refl (framedPairBase (framedPair z₁))).cast h' rfl) := by
    have h2 : (α.map framedPair.continuous).map framedPairBase.continuous =
        ((γ.map framedPairBase.continuous).cast
          (show framedPairBase (framedPair z₀) = framedPairBase (framedPair z₀) from rfl)
          (show framedPairBase (framedPair z') = framedPairBase (framedPair z₁) from h')) := by
      refine Path.ext (funext fun t => ?_)
      exact hα t
    rw [hμ, Path.map_trans, ← Path.map_symm, h2]
    have h3 : ∀ {a b c : TransversalSphere k q n} (β : Path a b) (h : c = b),
        ((β.cast rfl h).symm.trans β).Homotopic ((Path.refl b).cast h rfl) := by
      intro a b c β h
      subst h
      exact (Path.Homotopic.symm_trans β)
    exact h3 _ h'
  have hbase' : (μ.map framedPairBase.continuous).Homotopic
      (⟨ContinuousMap.const _ (framedPairBase (framedPair z₁)), h'.symm, rfl⟩ :
        Path (framedPairBase (framedPair z')) (framedPairBase (framedPair z₁))) := hbase
  obtain ⟨ξ, hξμ, hξb⟩ := exists_path_lift_rel isSerreFibration_framedPairBase μ _ hbase'
  obtain ⟨δ, hδ⟩ := exists_framedPair_path_fibre hkn hkq h' ξ hξb
  set ζ : Path z₀ z₁ := α.trans δ with hζ
  have hζγ : (ζ.map framedPair.continuous).Homotopic γ := by
    rw [hζ, Path.map_trans, ← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 (hδ.trans hξμ.symm), hμ, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨H⟩ := hζγ
  let K : C(I × I, TransversalSphere k q n) :=
    ⟨fun w => framedPairBase (H w), framedPairBase.continuous.comp H.continuous⟩
  have hK0 : ∀ a, K (a, 0) = y 0 := fun a => by
    change framedPairBase (H (a, 0)) = y 0
    rw [H.source]
    exact h₀
  have hK1 : ∀ a, K (a, 1) = y 1 := fun a => by
    change framedPairBase (H (a, 1)) = y 1
    rw [H.target]
    exact h₁
  have hKy : ∀ t, K (1, t) = y t := fun t => by
    change framedPairBase (H (1, t)) = y t
    rw [H.apply_one]
    rfl
  obtain ⟨G, hG, hG0, hGb⟩ := exists_lift_rel
    (isSerreFibration_transversalRestriction (q := q) hkn)
    (⟨fun c => ζ (c 0), ζ.continuous.comp (continuous_apply 0)⟩ : C(Fin 1 → I, _))
    ⟨fun w => K (w.1, w.2 0), K.continuous.comp (continuous_fst.prodMk
      ((continuous_apply 0).comp continuous_snd))⟩
    (fun c => congrArg framedPairBase (H.apply_zero (c 0))) (fun u c hc => by
      obtain ⟨j, hj⟩ := hc
      rw [Subsingleton.elim j 0] at hj
      change K (u, c 0) = transversalRestriction (ζ (c 0))
      rcases hj with hj | hj
      · rw [hj, hK0, ζ.source]
        exact h₀.symm
      · rw [hj, hK1, ζ.target]
        exact h₁.symm)
  have hGz : ∀ u t : I, t = 0 ∨ t = 1 → G (u, fun _ => t) = ζ t := fun u t ht =>
    hGb u (fun _ => t) ⟨0, ht⟩
  have hGc : Continuous fun w : I × I => G (w.1, fun _ => w.2) :=
    G.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
  let Z : C(I, TransversalDisk k q n) :=
    ⟨fun t => G (1, fun _ => t), hGc.comp (Continuous.prodMk_right 1)⟩
  have hZ : ∀ t, transversalRestriction (Z t) = y t := fun t => (hG _).trans (hKy t)
  refine ⟨Z, (hGz 1 0 (Or.inl rfl)).trans ζ.source, (hGz 1 1 (Or.inr rfl)).trans ζ.target, hZ, ?_⟩
  let M₀ : I × I → FramedPair k q n := fun w =>
    if (w.1 : ℝ) ≤ 1 / 2 then framedPair (G (projIcc 0 1 zero_le_one (1 - 2 * w.1), fun _ => w.2))
    else H (projIcc 0 1 zero_le_one (2 * w.1 - 1), w.2)
  have hu : Continuous fun w : I × I => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hGa : Continuous fun w : I × I =>
      G (projIcc 0 1 zero_le_one (1 - 2 * (w.1 : ℝ)), fun _ => w.2) :=
    hGc.comp (f := fun w : I × I => (projIcc 0 1 zero_le_one (1 - 2 * (w.1 : ℝ)), w.2))
      ((continuous_projIcc.comp (continuous_const.sub (continuous_const.mul hu))).prodMk
        continuous_snd)
  have hHa : Continuous fun w : I × I => H (projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1), w.2) :=
    H.continuous.comp ((continuous_projIcc.comp
      ((continuous_const.mul hu).sub continuous_const)).prodMk continuous_snd)
  have hM₀c : Continuous M₀ := by
    refine Continuous.if_le (framedPair.continuous.comp hGa) hHa hu continuous_const
      fun w hw => ?_
    have h1 : (1 : ℝ) - 2 * w.1 = 0 := by rw [hw]; norm_num
    have h2 : 2 * (w.1 : ℝ) - 1 = 0 := by rw [hw]; norm_num
    rw [h1, h2, projIcc_left, show (⟨0, le_rfl, zero_le_one⟩ : I) = 0 from rfl, H.apply_zero]
    have h3 : G (0, fun _ => w.2) = ζ w.2 := hG0 _
    rw [h3]
    rfl
  have habs : ∀ u : I, |2 * (u : ℝ) - 1| ≤ 1 := fun u =>
    abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  set κ : I → I → I := fun r u => ⟨max |2 * (u : ℝ) - 1| r, le_max_of_le_left (abs_nonneg _),
    max_le (habs u) r.2.2⟩ with hκ
  have hκ1 : ∀ u, κ 1 u = 1 := fun u => Subtype.ext (max_eq_right (habs u))
  have hκb : ∀ r u : I, u = 0 ∨ u = 1 → κ r u = 1 := by
    rintro r u (rfl | rfl)
    all_goals
      refine Subtype.ext ?_
      change max |_| (r : ℝ) = 1
      norm_num [r.2.2]
  have hM₀b : ∀ w, framedPairBase (M₀ w) = K (κ 0 w.1, w.2) := by
    intro w
    have hκ0 : ((κ 0 w.1 : I) : ℝ) = |2 * (w.1 : ℝ) - 1| := max_eq_left (abs_nonneg _)
    by_cases h : (w.1 : ℝ) ≤ 1 / 2
    · have h1 : (1 : ℝ) - 2 * w.1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [w.1.2.1]⟩
      have h2 : κ 0 w.1 = projIcc 0 1 zero_le_one (1 - 2 * (w.1 : ℝ)) := by
        refine Subtype.ext ?_
        rw [hκ0, projIcc_of_mem zero_le_one h1, abs_of_nonpos (by linarith)]
        ring
      rw [show M₀ w = framedPair (G (projIcc 0 1 zero_le_one (1 - 2 * w.1), fun _ => w.2)) from
        ite_eq_left h, ← h2]
      exact hG _
    · have h1 : 2 * (w.1 : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [not_le.1 h], by linarith [w.1.2.2]⟩
      have h2 : κ 0 w.1 = projIcc 0 1 zero_le_one (2 * (w.1 : ℝ) - 1) := by
        refine Subtype.ext ?_
        rw [hκ0, projIcc_of_mem zero_le_one h1, abs_of_nonneg h1.1]
      rw [show M₀ w = H (projIcc 0 1 zero_le_one (2 * w.1 - 1), w.2) from ite_eq_right h, ← h2]
      rfl
  have hc01 : Continuous fun c : Fin 2 → I => (c 0, c 1) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have hκc : Continuous fun w : I × (Fin 2 → I) => κ w.1 (w.2 0) := by
    refine Continuous.subtype_mk (((continuous_const.mul (continuous_subtype_val.comp
      ((continuous_apply 0).comp continuous_snd))).sub continuous_const).abs.max
        (continuous_subtype_val.comp continuous_fst)) _
  obtain ⟨N, hN, -, hNb⟩ := exists_lift_rel isSerreFibration_framedPairBase
    (⟨fun c => M₀ (c 0, c 1), hM₀c.comp hc01⟩ : C(Fin 2 → I, _))
    ⟨fun w => K (κ w.1 (w.2 0), w.2 1), K.continuous.comp (hκc.prodMk
      ((continuous_apply 1).comp continuous_snd))⟩
    (fun c => (hM₀b (c 0, c 1)).symm) (fun u c hc => by
      change K (κ u (c 0), c 1) = framedPairBase (M₀ (c 0, c 1))
      rw [hM₀b]
      obtain ⟨j, hj⟩ := hc
      fin_cases j
      · change c 0 = 0 ∨ c 0 = 1 at hj
        change K (κ u (c 0), c 1) = K (κ 0 (c 0), c 1)
        rw [hκb u _ hj, hκb 0 _ hj]
      · change K (κ u (c 0), c 1) = K (κ 0 (c 0), c 1)
        rcases hj with hj | hj
        · change c 1 = 0 at hj
          rw [hj, hK0, hK0]
        · change c 1 = 1 at hj
          rw [hj, hK1, hK1])
  have hpair : Continuous fun w : I × I => (![w.1, w.2] : Fin 2 → I) :=
    continuous_pi fun i => by
      fin_cases i
      exacts [continuous_fst, continuous_snd]
  let V : C(I × I, FramedPair k q n) :=
    ⟨fun w => N (1, ![w.1, w.2]), N.continuous.comp (continuous_const.prodMk hpair)⟩
  have hVb : ∀ s t, framedPairBase (V (s, t)) = y t := fun s t => by
    change framedPairBase (N (1, ![s, t])) = y t
    rw [hN]
    change K (κ 1 s, t) = y t
    rw [hκ1, hKy]
  have hVbd : ∀ s t : I, (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) → V (s, t) = M₀ (s, t) := by
    intro s t h
    refine hNb 1 ![s, t] ?_
    rcases h with h | h | h | h
    exacts [⟨0, Or.inl h⟩, ⟨0, Or.inr h⟩, ⟨1, Or.inl h⟩, ⟨1, Or.inr h⟩]
  have hfr : Continuous fun w : I × I => (V w).1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp V.continuous))
  have hMz : ∀ (s t : I) (z : TransversalDisk k q n), ζ t = z → (t = 0 ∨ t = 1) →
      M₀ (s, t) = framedPair z := by
    intro s t z hz ht
    by_cases h : (s : ℝ) ≤ 1 / 2
    · rw [show M₀ (s, t) = framedPair (G (projIcc 0 1 zero_le_one (1 - 2 * s), fun _ => t)) from
        ite_eq_left h, hGz _ t ht, hz]
    · rw [show M₀ (s, t) = H (projIcc 0 1 zero_le_one (2 * s - 1), t) from ite_eq_right h]
      rcases ht with rfl | rfl
      · rw [H.source, ← hz, ζ.source]
      · rw [H.target, ← hz, ζ.target]
  refine ⟨⟨fun w => (V (w.1, w.2.1)).1.2.1 w.2.2, (hfr.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).eval (continuous_snd.comp continuous_snd)⟩,
    fun w => (V (w.1, w.2.1)).1.2.2 _, fun t x => ?_, fun t x => ?_, fun s t x => ?_,
    fun s x => ?_, fun s x => ?_⟩
  · change (V (0, t)).1.2.1 x = (Z t).1.2.1 x
    have h : M₀ (0, t) = framedPair (Z t) := by
      have h1 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) = 1 := by
        rw [Set.Icc.coe_zero, mul_zero, sub_zero]
        exact projIcc_right _
      rw [show M₀ (0, t) = framedPair (G (projIcc 0 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)),
        fun _ => t)) from ite_eq_left h1, h2]
      rfl
    rw [hVbd 0 t (Or.inl rfl), h]
    rfl
  have hM₁ : ∀ t, M₀ (1, t) = γ t := fun t => by
    have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
      rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
      exact projIcc_right _
    rw [show M₀ (1, t) = H (projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1), t) from
      ite_eq_right h1, h2, H.apply_one]
    rfl
  · change (V (1, t)).1.2.1 x = Ψ (t, x)
    rw [hVbd 1 t (Or.inr (Or.inl rfl)), hM₁]
    rfl
  · change (V (s, t)).1.2.1 (sphereToDisk x) = (y t).1.2.1 x
    rw [(V (s, t)).2 x]
    exact congrArg (fun w : TransversalSphere k q n => w.1.2.1 x) (hVb s t)
  · change (V (s, 0)).1.2.1 x = z₀.1.2.1 x
    rw [hVbd s 0 (Or.inr (Or.inr (Or.inl rfl))), hMz s 0 z₀ ζ.source (Or.inl rfl)]
    rfl
  · change (V (s, 1)).1.2.1 x = z₁.1.2.1 x
    rw [hVbd s 1 (Or.inr (Or.inr (Or.inr rfl))), hMz s 1 z₁ ζ.target (Or.inr rfl)]
    rfl

end Frames

end Novikov.WallSurgery
