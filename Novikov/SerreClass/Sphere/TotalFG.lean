module

public import Novikov.SerreClass.Sphere.FibrationFG
public import Novikov.SerreClass.PathFibration

@[expose] public section

noncomputable section

open Set
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

universe u

variable {R : Type} [CommRing R] {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  {p : C(E, B)} {x : E}

def flatReduction [PathConnectedSpace E] (hp : IsSerreFibration p)
    [Subsingleton (π_ 1 B (p x))] : Reduction E where
  P _ u := IsBased x u ∧ Skeletal (p x) 2 (p.comp u)
  face h i ε := ⟨h.1.face i ε, Skeletal.face (u := p.comp _) h.2 i ε⟩
  degen h := ⟨h.1.degen, Skeletal.degen (u := p.comp _) h.2⟩
  point u := by
    obtain ⟨H, h0, h1⟩ := (basedReduction x).point u
    refine ⟨H, h0, h1, fun z _ => ?_⟩
    have e : z = vertexPoint fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    change p (topCube H z) = p x
    rw [e]
    exact congrArg p (h1 _)
  compress {n} H h := by
    cases n with
    | succ n =>
      refine ⟨H, fun _ => rfl, fun _ _ _ _ => rfl, ?_, fun z hz => ?_⟩
      · intro τ
        have e : vertexPoint τ =
            faceInclusion 0 (τ 0) (vertexPoint fun i : Fin (n + 1) => τ i.succ) := by
          rw [faceInclusion_vertexPoint]
          refine congrArg vertexPoint ?_
          rw [Fin.insertNth_zero']
          exact (Fin.cons_self_tail τ).symm
        rw [e]
        exact (h 0 (τ 0)).1 _
      · have : ∃ i, z i = 0 ∨ z i = 1 := by
          by_contra hc
          have all : freeCoordinates z = Finset.univ := by
            refine Finset.eq_univ_of_forall fun i => mem_freeCoordinates.mpr ?_
            exact ⟨fun e => hc ⟨i, Or.inl e⟩, fun e => hc ⟨i, Or.inr e⟩⟩
          rw [all, Finset.card_univ, Fintype.card_fin] at hz
          omega
        obtain ⟨i, hi⟩ := this
        have face : ∀ ε : Bool, z i = endPoint ε → p (topCube H z) = p x := by
          intro ε e
          have split : z = faceInclusion i ε (i.removeNth z) := by
            rw [faceInclusion_apply, ← e, Fin.insertNth_self_removeNth]
          rw [split]
          refine (h i ε).2 _ (lt_of_le_of_lt ?_ hz)
          refine Finset.card_le_card_of_injOn i.succAbove (fun k hk => ?_)
            Fin.succAbove_right_injective.injOn
          rw [Finset.mem_coe, mem_freeCoordinates] at hk ⊢
          exact hk
        rcases hi with e | e
        · exact face false e
        · exact face true e
    | zero =>
      have ends : ∀ a ∈ Cube.boundary (Fin 1), H (a, fun _ => 1) = x := by
        rintro a ⟨i, hi⟩
        have key : ∀ ε : Bool, a i = endPoint ε → H (a, fun _ => 1) = x := by
          intro ε e
          have split : a = faceInclusion i ε (i.removeNth a) := by
            rw [faceInclusion_apply, ← e, Fin.insertNth_self_removeNth]
          have v : i.removeNth a = vertexPoint fun k : Fin 0 => k.elim0 :=
            funext fun k => k.elim0
          rw [split, v]
          exact (h i ε).1 _
        rcases hi with e | e
        · exact key false e
        · exact key true e
      let Ho : C((Fin 1 → unitInterval) × (Fin 1 → unitInterval), B) := p.comp H
      obtain ⟨K, K0, Kf, K1⟩ := exists_compression (p x) Ho fun a ha => by
        change p (H (a, fun _ => 1)) = p x
        rw [ends a ha]
      let f : C((Fin 1 → unitInterval) × (Fin 1 → unitInterval), B) :=
        K.comp ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩
      let g : (Fin 1 → unitInterval) × (Fin 1 → unitInterval) → E := fun z => H (z.2, z.1)
      have gc : ContinuousOn g (boxSet 1 1) :=
        (H.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousOn
      have zero : (0 : Fin 1 → unitInterval) = fun _ => 0 := rfl
      have gp : ∀ z ∈ boxSet 1 1, p (g z) = f z := by
        rintro ⟨t, a⟩ hz
        change p (H (a, t)) = K (a, t)
        rcases hz with hz | ⟨j, hj⟩
        · have e : t = fun _ => 0 := hz.trans zero
          rw [e, K0]
          rfl
        · have key : ∀ ε : Bool, a j = endPoint ε → p (H (a, t)) = K (a, t) := by
            intro ε e
            have split : a = faceInclusion j ε (j.removeNth a) := by
              rw [faceInclusion_apply, ← e, Fin.insertNth_self_removeNth]
            rw [split]
            exact (Kf j ε _ t).symm
          rcases hj with e | e
          · exact key false e
          · exact key true e
      obtain ⟨G, G1, G2⟩ := hp.lift_box 1 1 f g gc gp
      let H' : C((Fin 1 → unitInterval) × (Fin 1 → unitInterval), E) :=
        G.comp ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩
      have bottom : ∀ a, H' (a, fun _ => 0) = H (a, fun _ => 0) := fun a =>
        G2 _ (Or.inl rfl)
      have sides : ∀ (i : Fin 1) (ε : Bool) (a : Fin 0 → unitInterval) (t : Fin 1 → unitInterval),
          H' (faceInclusion i ε a, t) = H (faceInclusion i ε a, t) := by
        intro i ε a t
        refine G2 (t, faceInclusion i ε a) (Or.inr ⟨i, ?_⟩)
        have e : faceInclusion i ε a i = endPoint ε := by
          rw [faceInclusion_apply, Fin.insertNth_apply_same]
        cases ε
        · exact Or.inl e
        · exact Or.inr e
      refine ⟨H', bottom, sides, fun τ => ?_, fun z _ => ?_⟩
      · have e : vertexPoint τ = faceInclusion 0 (τ 0) (vertexPoint fun k : Fin 0 => k.elim0) := by
          rw [faceInclusion_vertexPoint]
          refine congrArg vertexPoint (funext fun k => ?_)
          rw [Fin.fin_one_eq_zero k, Fin.insertNth_apply_same]
        change H' (vertexPoint τ, fun _ => 1) = x
        rw [e, sides]
        exact (h 0 (τ 0)).1 _
      · change p (G (fun _ => 1, z)) = p x
        rw [G1]
        exact K1 z

theorem reducedFG_iff_homologyFG [PathConnectedSpace E] [Subsingleton (π_ 1 B (p x))]
    (hp : IsSerreFibration p) (n : ℕ) :
    ReducedFG R (flatReduction (x := x) hp) n ↔ (fibrationFiltered R p x).HomologyFG n := by
  let B : Submodule R (flatChains R p x n) := LinearMap.range (flatBoundary R p x n)
  let Z : Submodule R (flatChains R p x n) :=
    (homologyCycles R E n).comap (flatChains R p x n).subtype
  have cycZ : (fibrationFiltered R p x).HomologyFG n ↔ (Z.map B.mkQ).FG := by
    have e : (show Submodule R (flatChains R p x n) from (fibrationFiltered R p x).cycles n) =
        Z := by
      cases n with
      | zero =>
        refine le_antisymm (fun c _ => Submodule.mem_top) fun c _ => ?_
        change (0 : _) = 0
        rfl
      | succ n =>
        refine le_antisymm (fun c hc => ?_) fun c hc => ?_
        · have h : flatBoundary R p x n c = 0 := hc
          exact LinearMap.mem_ker.mpr (congrArg Subtype.val h)
        · have h : flatBoundary R p x n c = 0 := Subtype.ext (LinearMap.mem_ker.mp hc)
          exact h
    change ((show Submodule R (flatChains R p x n) from
      (fibrationFiltered R p x).cycles n).map B.mkQ).FG ↔ _
    rw [e]
  have chains : (flatReduction (x := x) hp).chains R n = flatChains R p x n := rfl
  have bd : B.map (flatChains R p x n).subtype =
      ((flatReduction (x := x) hp).chains R (n + 1)).map (boundary R E n) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c.1, c.2, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨flatBoundary R p x n ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, rfl⟩
  have cyc : Z.map (flatChains R p x n).subtype =
      homologyCycles R E n ⊓ (flatReduction (x := x) hp).chains R n := by
    rw [chains, Submodule.map_comap_subtype, inf_comm]
  have le : B ≤ (((flatReduction (x := x) hp).chains R (n + 1)).map
      (boundary R E n)).comap (flatChains R p x n).subtype :=
    Submodule.map_le_iff_le_comap.mp bd.le
  let φ := Submodule.mapQ B _ (flatChains R p x n).subtype le
  have φinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun a ha => ?_)
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change (Submodule.Quotient.mk (c : NChains R E n) : NChains R E n ⧸
      ((flatReduction (x := x) hp).chains R (n + 1)).map (boundary R E n)) = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero, ← bd] at ha
    obtain ⟨c', hc', e⟩ := ha
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    have : c' = c := Subtype.ext e
    exact this ▸ hc'
  have img : (Z.map B.mkQ).map φ =
      (homologyCycles R E n ⊓ (flatReduction (x := x) hp).chains R n).map
        (((flatReduction (x := x) hp).chains R (n + 1)).map (boundary R E n)).mkQ := by
    rw [← cyc, ← Submodule.map_comp, ← Submodule.map_comp, Submodule.mapQ_mkQ]
  rw [cycZ]
  change Submodule.FG _ ↔ Submodule.FG _
  rw [← img]
  exact ⟨fun h => Submodule.fg_of_fg_map_injective φ φinj h, fun h => h.map φ⟩

theorem fibreH_fg_of_hfg [PathConnectedSpace (Fibre p x)] {q : ℕ} (h : HFG R (Fibre p x) q) :
    (FibreH R p x q).FG := by
  let ι := fibreInclusion p x
  let b := fibreBase p x
  have h' := (hfg_iff_reduced (basedReduction b) q).mp h
  have red : ∀ n, (basedReduction b).chains R n = basedChains R b n := fun _ => rfl
  have push : ∀ n, (basedChains R b n).map (pushChains ι n) = fiberChains p x R n := by
    intro n
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine basedChains_induction (M := (fiberChains p x R n).comap (pushChains ι n))
        (fun w hw => ?_) hc
      rw [Submodule.mem_comap, pushChains_cube]
      exact cube_mem_fiberChains ⟨fun τ => congrArg Subtype.val (hw τ), fun y => (w y).2⟩
    · refine fiberChains_induction fun w hw => ?_
      let w' : Cube (Fibre p x) n := ⟨fun y => ⟨w y, hw.2 y⟩, w.continuous.subtype_mk _⟩
      exact ⟨cube w', cube_mem_basedChains fun τ => Subtype.ext (hw.1 τ), pushChains_cube _ _⟩
  have inj : ∀ n, Function.Injective (pushChains (R := R) ι n) := by
    intro n
    classical
    let back : Cube E n → NChains R (Fibre p x) n := fun w =>
      if h : ∀ y, p (w y) = p x then
        cube ⟨fun y => ⟨w y, h y⟩, w.continuous.subtype_mk _⟩ else 0
    have deg : ∀ w, Degenerate w → back w = 0 := by
      intro w hw
      cases n with
      | zero => exact hw.elim
      | succ n =>
        obtain ⟨v, rfl⟩ := hw
        by_cases h : ∀ y, p (degen v y) = p x
        · have hv : ∀ y, p (v y) = p x := fun y => by
            have := h (Fin.snoc (α := fun _ => unitInterval) y 0)
            change p (v (Fin.init (Fin.snoc (α := fun _ => unitInterval) y 0))) = p x at this
            rwa [Fin.init_snoc] at this
          refine (dite_eq_left h).trans (cube_degenerate ?_)
          exact ⟨⟨fun y => ⟨v y, hv y⟩, v.continuous.subtype_mk _⟩,
            ContinuousMap.ext fun y => rfl⟩
        · exact dite_eq_right h
    have key : (NChains.lift back deg).comp (pushChains ι n) = LinearMap.id := by
      refine NChains.hom_ext fun w => ?_
      rw [LinearMap.comp_apply, pushChains_cube, NChains.lift_cube, LinearMap.id_apply]
      exact dite_eq_left fun y => (w y).2
    exact fun a b h => by
      have := congrArg (NChains.lift back deg) h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, key] at this
  have le : (((basedReduction b).chains R (q + 1)).map (boundary R (Fibre p x) q)).map
      (pushChains ι q) ≤ fibreBd R p x q := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨pushChains ι (q + 1) c, ?_, ?_⟩
    · rw [← push]
      exact ⟨c, hc, rfl⟩
    · exact LinearMap.congr_fun (boundary_pushChains ι q) c
  have le' : ((basedReduction b).chains R (q + 1)).map (boundary R (Fibre p x) q) ≤
      (fibreBd R p x q).comap (pushChains ι q) := Submodule.map_le_iff_le_comap.mp le
  have img : FibreH R p x q = ((homologyCycles R (Fibre p x) q ⊓
      (basedReduction b).chains R q).map
      (((basedReduction b).chains R (q + 1)).map (boundary R (Fibre p x) q)).mkQ).map
      (Submodule.mapQ _ _ (pushChains ι q) le') := by
    rw [← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp]
    change (fibreCycles R p x q).map (fibreBd R p x q).mkQ = _
    congr 1
    rw [red]
    cases q with
    | zero =>
      change fiberChains p x R 0 = Submodule.map _ (⊤ ⊓ _)
      rw [top_inf_eq, push]
    | succ q =>
      change fiberChains p x R (q + 1) ⊓ LinearMap.ker (boundary R E q) =
        Submodule.map (pushChains ι (q + 1))
          (LinearMap.ker (boundary R (Fibre p x) q) ⊓ basedChains R b (q + 1))
      have comm : ∀ c, boundary R E q (pushChains ι (q + 1) c) =
          pushChains ι q (boundary R (Fibre p x) q c) := fun c =>
        LinearMap.congr_fun (boundary_pushChains ι q) c
      refine le_antisymm (fun z hz => ?_) ?_
      · obtain ⟨c, hc, rfl⟩ := (push (q + 1)).symm ▸ hz.1
        refine ⟨c, ⟨LinearMap.mem_ker.mpr (inj q ?_), hc⟩, rfl⟩
        rw [← comm, map_zero]
        exact LinearMap.mem_ker.mp hz.2
      · rintro _ ⟨c, ⟨hz, hc⟩, rfl⟩
        refine ⟨(push (q + 1)) ▸ ⟨c, hc, rfl⟩, LinearMap.mem_ker.mpr ?_⟩
        rw [comm, LinearMap.mem_ker.mp hz, map_zero]
  rw [img]
  exact h'.map _

theorem nonempty_fibreH_zero (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) :
    Nonempty (R ≃ₗ[R] FibreH R p x 0) := by
  let c0 : NChains R E 0 := cube (ContinuousMap.const (Fin 0 → unitInterval) x)
  have c0f : c0 ∈ fiberChains p x R 0 :=
    cube_mem_fiberChains ⟨fun _ => rfl, fun _ => rfl⟩
  let f : R →ₗ[R] FibreH R p x 0 :=
    LinearMap.toSpanSingleton R _ ⟨(fibreBd R p x 0).mkQ c0, c0, c0f, rfl⟩
  let aug : NChains R E 0 →ₗ[R] R := NChains.lift (fun _ => 1) fun _ h => h.elim
  have augb : aug ∘ₗ boundary R E 0 = 0 := NChains.hom_ext fun u => by
    rw [LinearMap.comp_apply, boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one,
      Fin.val_zero, pow_zero, one_smul, map_sub]
    simp only [aug, NChains.lift_cube, sub_self, LinearMap.zero_apply]
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun a ha => ?_)
    have h : (fibreBd R p x 0).mkQ (a • c0) = 0 := by
      rw [map_smul]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp ha)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    obtain ⟨b, -, e⟩ := h
    have := congrArg aug e
    rw [← LinearMap.comp_apply, augb, LinearMap.zero_apply, map_smul] at this
    simp only [aug, c0, NChains.lift_cube, smul_eq_mul, mul_one] at this
    exact this.symm
  · rintro ⟨_, c, hc, rfl⟩
    have span : fiberChains p x R 0 ≤
        (Submodule.span R {(fibreBd R p x 0).mkQ c0}).comap (fibreBd R p x 0).mkQ := by
      refine fiberChains_induction fun w hw => ?_
      obtain ⟨γ, hγ⟩ := hpath (w fun i => i.elim0) (hw.2 _)
      let g : Cube E 1 := γ.toContinuousMap.comp ⟨fun z => z 0, continuous_apply 0⟩
      have gf : (cube g : NChains R E 1) ∈ fiberChains p x R 1 := by
        refine cube_mem_fiberChains ⟨fun τ => ?_, fun y => hγ _⟩
        have gx : g (vertexPoint τ) = γ (endPoint (τ 0)) := rfl
        rw [gx]
        cases τ 0
        · change γ 0 = x
          rw [γ.source]
          exact (congrArg w (funext fun i => i.elim0)).trans (hw.1 fun i : Fin 0 => i.elim0)
        · exact γ.target
      have f0 : face 0 false g = w := by
        refine ContinuousMap.ext fun t => ?_
        have e : t = fun i => i.elim0 := funext fun i => i.elim0
        change γ (faceInclusion 0 false t 0) = w t
        rw [faceInclusion_apply, Fin.insertNth_apply_same, e]
        exact γ.source
      have f1 : face 0 true g = ContinuousMap.const _ x := by
        refine ContinuousMap.ext fun t => ?_
        change γ (faceInclusion 0 true t 0) = x
        rw [faceInclusion_apply, Fin.insertNth_apply_same]
        exact γ.target
      have e : (fibreBd R p x 0).mkQ (cube w) = (fibreBd R p x 0).mkQ c0 := by
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        refine ⟨cube g, gf, ?_⟩
        rw [boundary_cube, cubeBoundary_eq_sum, Fin.sum_univ_one, Fin.val_zero, pow_zero,
          one_smul, f0, f1]
      rw [Submodule.mem_comap, e]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (span hc)
    exact ⟨a, Subtype.ext ha⟩

theorem flatIndex_finite_zero : Finite (FlatIndex p x 0) := by
  refine Finite.of_injective (fun _ => ()) fun a b _ => ?_
  refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun t => ?_))
  have e : t = vertexPoint fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
  rw [e]
  exact (a.1.2.1 _).trans (b.1.2.1 _).symm

theorem baseFG_zero : BaseFG R p x R 0 := by
  have := flatIndex_finite_zero (p := p) (x := x)
  change (Submodule.map _ ⊤).FG
  exact Module.Finite.fg_top.map _

theorem hfg_iff_baseFG [PathConnectedSpace B] [Subsingleton (π_ 1 B (p x))] (k : ℕ) :
    HFG R B k ↔ BaseFG R p x R k := by
  have small : ∀ d, d + 1 < 2 → Subsingleton (π_ (d + 1) B (p x)) := by
    intro d hd
    obtain rfl : d = 0 := by omega
    infer_instance
  let Rd := skeletalReduction (p x) 2 small
  have range : ∀ k, LinearMap.range (baseInclusion R p x k) = Rd.chains R k := by
    intro k
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rw [baseInclusion, Finsupp.range_linearCombination, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨v.1.1, v.2, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have based : IsBased (p x) w := fun τ => by
        refine hw _ ?_
        have : freeCoordinates (vertexPoint τ) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
          rw [mem_freeCoordinates] at hi
          change endPoint (τ i) ≠ 0 ∧ endPoint (τ i) ≠ 1 at hi
          cases h : τ i <;> rw [h] at hi
          · exact hi.1 rfl
          · exact hi.2 rfl
        rw [this]
        exact two_pos
      exact ⟨_, baseInclusion_single (R := R) (p := p) (x := x) k w based hw⟩
  have inj : ∀ k, Function.Injective (baseInclusion R p x k) := fun k =>
    Function.LeftInverse.injective (baseRetraction_inclusion k)
  have cyc : ∀ k, (baseCycles R p x R k).map (baseInclusion R p x k) =
      homologyCycles R B k ⊓ Rd.chains R k := by
    intro k
    cases k with
    | zero =>
      change Submodule.map _ ⊤ = ⊤ ⊓ _
      rw [Submodule.map_top, top_inf_eq, range]
    | succ k =>
      refine le_antisymm ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨LinearMap.mem_ker.mpr ?_, range (k + 1) ▸ ⟨c, rfl⟩⟩
        rw [← baseInclusion_baseD, LinearMap.mem_ker.mp hc, map_zero]
      · rintro z ⟨hz, hm⟩
        obtain ⟨c, rfl⟩ := (range (k + 1)).symm ▸ hm
        refine ⟨c, LinearMap.mem_ker.mpr (inj k ?_), rfl⟩
        rw [baseInclusion_baseD, map_zero]
        exact LinearMap.mem_ker.mp hz
  have bd : ∀ k, (LinearMap.range (baseD R p x R k)).map (baseInclusion R p x k) =
      (Rd.chains R (k + 1)).map (boundary R B k) := by
    intro k
    rw [← range, ← LinearMap.range_comp, ← LinearMap.range_comp]
    congr 1
    exact LinearMap.ext fun c => baseInclusion_baseD k c
  have le : ∀ k, LinearMap.range (baseD R p x R k) ≤
      ((Rd.chains R (k + 1)).map (boundary R B k)).comap (baseInclusion R p x k) := fun k =>
    Submodule.map_le_iff_le_comap.mp (bd k).le
  let φ := Submodule.mapQ _ _ (baseInclusion R p x k) (le k)
  have φinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun a ha => ?_)
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change (Submodule.Quotient.mk (baseInclusion R p x k c) :
      NChains R B k ⧸ (Rd.chains R (k + 1)).map (boundary R B k)) = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero, ← bd] at ha
    obtain ⟨c', hc', e⟩ := ha
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, ← inj k e]
    exact hc'
  have img : ((baseCycles R p x R k).map (LinearMap.range (baseD R p x R k)).mkQ).map φ =
      (homologyCycles R B k ⊓ Rd.chains R k).map
        ((Rd.chains R (k + 1)).map (boundary R B k)).mkQ := by
    rw [← cyc, ← Submodule.map_comp, ← Submodule.map_comp, Submodule.mapQ_mkQ]
  rw [hfg_iff_reduced Rd]
  change Submodule.FG _ ↔ Submodule.FG _
  rw [← img]
  exact ⟨fun h => Submodule.fg_of_fg_map_injective φ φinj h, fun h => h.map φ⟩

theorem isEmpty_flatIndex_one : IsEmpty (FlatIndex p x 1) := by
  refine ⟨fun v => v.1.2.2 ⟨ContinuousMap.const _ (p x), ContinuousMap.ext fun t => ?_⟩⟩
  have h : v.1.1 = ContinuousMap.const _ (p x) := by
    refine ContinuousMap.ext fun t => v.2 t ?_
    exact lt_of_le_of_lt (Finset.card_le_univ _) (by simp)
  rw [h]
  rfl

theorem hfg_of_fibreH_fg [PathConnectedSpace (Fibre p x)] {q : ℕ} (h : (FibreH R p x q).FG) :
    HFG R (Fibre p x) q := by
  let ι := fibreInclusion p x
  let b := fibreBase p x
  have red : ∀ n, (basedReduction b).chains R n = basedChains R b n := fun _ => rfl
  have push : ∀ n, (basedChains R b n).map (pushChains ι n) = fiberChains p x R n := by
    intro n
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine basedChains_induction (M := (fiberChains p x R n).comap (pushChains ι n))
        (fun w hw => ?_) hc
      rw [Submodule.mem_comap, pushChains_cube]
      exact cube_mem_fiberChains ⟨fun τ => congrArg Subtype.val (hw τ), fun y => (w y).2⟩
    · refine fiberChains_induction fun w hw => ?_
      let w' : Cube (Fibre p x) n := ⟨fun y => ⟨w y, hw.2 y⟩, w.continuous.subtype_mk _⟩
      exact ⟨cube w', cube_mem_basedChains fun τ => Subtype.ext (hw.1 τ), pushChains_cube _ _⟩
  have inj : ∀ n, Function.Injective (pushChains (R := R) ι n) := by
    intro n
    classical
    let back : Cube E n → NChains R (Fibre p x) n := fun w =>
      if h : ∀ y, p (w y) = p x then
        cube ⟨fun y => ⟨w y, h y⟩, w.continuous.subtype_mk _⟩ else 0
    have deg : ∀ w, Degenerate w → back w = 0 := by
      intro w hw
      cases n with
      | zero => exact hw.elim
      | succ n =>
        obtain ⟨v, rfl⟩ := hw
        by_cases h : ∀ y, p (degen v y) = p x
        · have hv : ∀ y, p (v y) = p x := fun y => by
            have := h (Fin.snoc (α := fun _ => unitInterval) y 0)
            change p (v (Fin.init (Fin.snoc (α := fun _ => unitInterval) y 0))) = p x at this
            rwa [Fin.init_snoc] at this
          refine (dite_eq_left h).trans (cube_degenerate ?_)
          exact ⟨⟨fun y => ⟨v y, hv y⟩, v.continuous.subtype_mk _⟩,
            ContinuousMap.ext fun y => rfl⟩
        · exact dite_eq_right h
    have key : (NChains.lift back deg).comp (pushChains ι n) = LinearMap.id := by
      refine NChains.hom_ext fun w => ?_
      rw [LinearMap.comp_apply, pushChains_cube, NChains.lift_cube, LinearMap.id_apply]
      exact dite_eq_left fun y => (w y).2
    exact fun a b h => by
      have := congrArg (NChains.lift back deg) h
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, key] at this
  have comm : ∀ (n : ℕ) (c : NChains R (Fibre p x) (n + 1)),
      boundary R E n (pushChains ι (n + 1) c) = pushChains ι n (boundary R (Fibre p x) n c) :=
    fun n c => LinearMap.congr_fun (boundary_pushChains ι n) c
  have le : (((basedReduction b).chains R (q + 1)).map (boundary R (Fibre p x) q)) ≤
      (fibreBd R p x q).comap (pushChains ι q) := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨pushChains ι (q + 1) c, ?_, comm q c⟩
    rw [← push]
    exact ⟨c, hc, rfl⟩
  let φ := Submodule.mapQ _ _ (pushChains ι q) le
  have φinj : Function.Injective φ := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun a ha => ?_)
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change (Submodule.Quotient.mk (pushChains ι q c) : NChains R E q ⧸ fibreBd R p x q) = 0 at ha
    rw [Submodule.Quotient.mk_eq_zero] at ha
    obtain ⟨d, hd, e⟩ := ha
    obtain ⟨d', hd', rfl⟩ := (push (q + 1)).symm ▸ hd
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine ⟨d', hd', inj q ?_⟩
    rw [← comm]
    exact e
  rw [hfg_iff_reduced (basedReduction b)]
  have img : ((homologyCycles R (Fibre p x) q ⊓ (basedReduction b).chains R q).map
      (((basedReduction b).chains R (q + 1)).map (boundary R (Fibre p x) q)).mkQ).map φ =
      FibreH R p x q := by
    rw [← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp]
    change _ = (fibreCycles R p x q).map (fibreBd R p x q).mkQ
    congr 1
    rw [red]
    cases q with
    | zero =>
      change Submodule.map _ (⊤ ⊓ _) = fiberChains p x R 0
      rw [top_inf_eq, push]
    | succ q =>
      change Submodule.map (pushChains ι (q + 1))
          (LinearMap.ker (boundary R (Fibre p x) q) ⊓ basedChains R b (q + 1)) =
        fiberChains p x R (q + 1) ⊓ LinearMap.ker (boundary R E q)
      refine le_antisymm ?_ fun z hz => ?_
      · rintro _ ⟨c, ⟨hz, hc⟩, rfl⟩
        refine ⟨(push (q + 1)) ▸ ⟨c, hc, rfl⟩, LinearMap.mem_ker.mpr ?_⟩
        rw [comm, LinearMap.mem_ker.mp hz, map_zero]
      · obtain ⟨c, hc, rfl⟩ := (push (q + 1)).symm ▸ hz.1
        refine ⟨c, ⟨LinearMap.mem_ker.mpr (inj q ?_), hc⟩, rfl⟩
        rw [← comm, map_zero]
        exact LinearMap.mem_ker.mp hz.2
  change Submodule.FG _
  rw [← img] at h
  exact Submodule.fg_of_fg_map_injective φ φinj h

theorem fibreH_fg_of_pageFG [IsNoetherianRing R] (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x) (q : ℕ)
    (h : (fibrationFiltered R p x).PageFG 0 q) : (FibreH R p x q).FG := by
  let K := fibrationFiltered R p x
  let D := K.denominator 0 q
  let S := K.cyclesAt 2 0 q
  have fib : ∀ c : S, c.1.1 ∈ fiberChains p x R q := fun c =>
    filtChains_zero_le_fiberChains q c.2.1.1
  have cyc : ∀ c : S, c.1.1 ∈ fibreCycles R p x q := by
    intro c
    cases q with
    | zero => exact fib c
    | succ q =>
      refine ⟨fib c, LinearMap.mem_ker.mpr ?_⟩
      have m : K.dd (q + 1) c.1 ∈ K.G (0 + 1 - 2) q := c.2.2
      rw [show 0 + 1 - 2 = 0 from rfl, K.zero, Submodule.mem_bot] at m
      exact congrArg Subtype.val m
  let g : S →ₗ[R] NChains R E q ⧸ fibreBd R p x q :=
    (fibreBd R p x q).mkQ ∘ₗ (flatChains R p x q).subtype ∘ₗ S.subtype
  let f : S →ₗ[R] K.C q ⧸ D := D.mkQ ∘ₗ S.subtype
  have bd : ∀ c : K.C q, c ∈ D → c.1 ∈ fibreBd R p x q := by
    intro c hc
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp hc
    obtain ⟨y, hy, rfl⟩ := hb
    have a0 : a = 0 := by
      change a ∈ K.G 0 q at ha
      rwa [K.zero, Submodule.mem_bot] at ha
    rw [a0, zero_add] at e
    rw [← e]
    change boundary R E q y.1 ∈ fibreBd R p x q
    have yf : y.1 ∈ filtChains p x R 1 (q + 1) := hy.1.1
    have ys : y.1 ∈ flatChains R p x (q + 1) := y.2
    have dy : boundary R E q y.1 ∈ filtChains p x R 0 q := by
      have m : K.dd (q + 1) y ∈ K.G (1 + 1 - 1) q := hy.2
      exact m.1
    let y' : NChains R E (0 + 1 + q) := recast (by omega : q + 1 = 0 + 1 + q) y.1
    have t : ∀ (a b : ℕ) (h1 : a + 1 = b) (h2 : b = a + 1) (c : NChains R E (a + 1)),
        recast h2 (recast h1 c) = c := by
      intro a b h1 h2 c
      subst h2
      rfl
    have g' : ∀ (a b : ℕ) (h1 : b = a) (h2 : b + 1 = a + 1) (h3 : a + 1 = b + 1)
        (c : NChains R E (a + 1)),
        boundary R E b (recast h3 c) = recast h1.symm (boundary R E a c) := by
      intro a b h1 h2 h3 c
      subst h1
      rfl
    have fd : firstD R 0 q y' = recast (Nat.zero_add q).symm (boundary R E q y.1) := by
      change boundary R E (0 + q) (recast (Nat.succ_add 0 q) (recast _ y.1)) = _
      have t' : ∀ (a b d : ℕ) (h1 : a = b) (h2 : b = d) (c : NChains R E a),
          recast h2 (recast h1 c) = recast (h1.trans h2) c := by
        intro a b d h1 h2 c
        subst h1 h2
        rfl
      rw [t']
      exact g' q (0 + q) (Nat.zero_add q) (by omega) (by omega) y.1
    have key := pageMap_firstD hp hpath 0 q y' (recast_mem_filtChains _ yf)
      (recast_mem_flatChains _ ys) (by rw [fd]; exact recast_mem_filtChains _ dy)
    have := isEmpty_flatIndex_one (p := p) (x := x)
    have z : pageMap R p x (0 + 1) q y' = 0 := Finsupp.ext fun v => this.elim v
    rw [z, map_zero, fd] at key
    have fibd : boundary R E q y.1 ∈ fiberChains p x R q := filtChains_zero_le_fiberChains q dy
    obtain ⟨v, hv⟩ := pageMap_zero_fiber fibd
    rw [hv, Finsupp.single_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at key
    exact key
  refine fg_of_fg_ker_range g f (E := S.map D.mkQ) (B := ⊥) h ?_ Submodule.fg_bot bot_le ?_
    fun c hc => ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨c.1, c.2, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      have cf : c ∈ fiberChains p x R q := by
        cases q with
        | zero => exact hc
        | succ q => exact hc.1
      have cs : c ∈ flatChains R p x q := fiberChains_induction (M := flatChains R p x q)
        (fun w hw => cube_mem_flatChains hw.1 fun z _ => hw.2 z) cf
      have mem : (⟨c, cs⟩ : K.C q) ∈ S := by
        refine ⟨⟨cube_mem_filt_of_fiber cf, cs⟩, ?_⟩
        change K.dd q ⟨c, cs⟩ ∈ K.G (0 + 1 - 2) (q - 1)
        rw [show 0 + 1 - 2 = 0 from rfl, K.zero, Submodule.mem_bot]
        cases q with
        | zero => rfl
        | succ q => exact Subtype.ext (LinearMap.mem_ker.mp hc.2)
      exact ⟨⟨⟨c, cs⟩, mem⟩, rfl⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨c.1.1, cyc c, rfl⟩
  · rw [Submodule.mem_bot]
    change (fibreBd R p x q).mkQ c.1.1 = 0
    change D.mkQ c.1 = 0 at hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc ⊢
    exact bd _ hc

variable [IsDomain R] [IsPrincipalIdealRing R] [PathConnectedSpace E] [PathConnectedSpace B]
  [PathConnectedSpace (Fibre p x)] [Subsingleton (π_ 1 B (p x))]

theorem hfg_base (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x)
    (hE : ∀ n, HFG R E n) (hF : ∀ q, HFG R (Fibre p x) q) (k : ℕ) : HFG R B k := by
  have fib : ∀ q, (FibreH R p x q).FG := fun q => fibreH_fg_of_hfg (hF q)
  have total : ∀ n, (fibrationFiltered R p x).HomologyFG n := fun n =>
    (reducedFG_iff_homologyFG (R := R) hp n).mp
      ((hfg_iff_reduced (flatReduction (x := x) hp) n).mp (hE n))
  have base : ∀ k, BaseFG R p x R k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      cases k with
      | zero => exact baseFG_zero
      | succ j =>
        have page : (fibrationFiltered R p x).PageFG (j + 1) (j + 1) := by
          refine (fibrationFiltered R p x).pageFG_bottom j (total (j + 1)) fun i hi => ?_
          cases i with
          | zero => exact pageFG_zero j (fib j)
          | succ i =>
            obtain ⟨q, rfl⟩ : ∃ q, j = i + q + 1 := ⟨j - (i + 1), by omega⟩
            have : Module.Finite R (FibreH R p x q) := Module.Finite.iff_fg.mpr (fib q)
            refine pageFG_succ hp hpath i q (baseFG_of_fg (ih _ (by omega)) fun t ht => ?_)
            exact ih t (by omega)
        have h := baseFG_of_pageFG hp hpath j page
        obtain ⟨e⟩ := nonempty_fibreH_zero (R := R) hpath
        exact baseFG_of_equiv e.symm h
  exact (hfg_iff_baseFG k).mpr (base k)

theorem hfg_fibre (hp : IsSerreFibration p)
    (hpath : ∀ e, p e = p x → ∃ γ : Path e x, ∀ t, p (γ t) = p x)
    (hE : ∀ n, HFG R E n) (hB : ∀ n, HFG R B n) (q : ℕ) : HFG R (Fibre p x) q := by
  have base : ∀ k, BaseFG R p x R k := fun k => (hfg_iff_baseFG k).mp (hB k)
  have total : ∀ n, (fibrationFiltered R p x).HomologyFG n := fun n =>
    (reducedFG_iff_homologyFG (R := R) hp n).mp
      ((hfg_iff_reduced (flatReduction (x := x) hp) n).mp (hE n))
  refine hfg_of_fibreH_fg ?_
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    refine fibreH_fg_of_pageFG hp hpath q
      ((fibrationFiltered R p x).pageFG_column q (total q) fun r r2 rq => ?_)
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, q + 1 = j + t + 1 := ⟨q - j, by omega⟩
    rw [ht]
    have : Module.Finite R (FibreH R p x t) := Module.Finite.iff_fg.mpr (ih t (by omega))
    exact pageFG_succ hp hpath j t (baseFG_of_fg (base _) fun i _ => base i)

end Novikov.Serre
