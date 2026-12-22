module

public import Novikov.WallSurgery.Odd.StablyBasedStabilizeCover

@[expose] public section

noncomputable section

open Set Function Topology unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Odd.Stabilize

universe u v

section Rel

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def relMap (U : Set X) (V : Set Y) (f : C(X, Y)) (h : MapsTo f U V) (n : ℕ) :
    Relative.Homology ℤ U n →ₗ[ℤ] Relative.Homology ℤ V n :=
  (Relative.inducedMap ℤ U V f h).homologyMap n

theorem relMap_comp {U : Set X} {V : Set Y} {W : Set Z} (f : C(X, Y)) (g : C(Y, Z))
    (h : MapsTo f U V) (h' : MapsTo g V W) (n : ℕ) (x : Relative.Homology ℤ U n) :
    relMap V W g h' n (relMap U V f h n x) = relMap U W (g.comp f) (h'.comp h) n x := by
  have e : Relative.inducedMap ℤ U W (g.comp f) (h'.comp h) =
      (Relative.inducedMap ℤ V W g h').comp (Relative.inducedMap ℤ U V f h) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun z => ?_)
    obtain ⟨c, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective m z
    change (supportedComplex ℤ W).projection.f m (push ℤ (g.comp f) m c) =
      (supportedComplex ℤ W).projection.f m (push ℤ g m (push ℤ f m c))
    exact congrArg _ (LinearMap.congr_fun (congrFun (congrArg ChainMap.f
      (OAI.Topology.SingularHomology.inducedMap_comp ℤ f g)) m) c)
  unfold relMap
  rw [e, ChainMap.homologyMap_comp]
  rfl

theorem relMap_id {U : Set X} (f : C(X, X)) (hf : ∀ x, f x = x) (h : MapsTo f U U) (n : ℕ)
    (x : Relative.Homology ℤ U n) : relMap U U f h n x = x := by
  have e : f = ContinuousMap.id X := ContinuousMap.ext hf
  subst e
  have e : Relative.inducedMap ℤ U U (ContinuousMap.id X) h =
      ChainMap.id (Relative.complex ℤ U) := by
    refine ChainMap.ext (funext fun m => LinearMap.ext fun z => ?_)
    obtain ⟨c, rfl⟩ := (supportedComplex ℤ U).shortExact.surjective m z
    exact congrArg ((supportedComplex ℤ U).projection.f m) (push_id ℤ m c)
  unfold relMap
  rw [e, ChainMap.homologyMap_id]
  rfl

theorem relMap_congr {U : Set X} {V : Set Y} {f g : C(X, Y)} (e : f = g) (h : MapsTo f U V)
    (h' : MapsTo g U V) (n : ℕ) (x : Relative.Homology ℤ U n) :
    relMap U V f h n x = relMap U V g h' n x := by
  subst e
  rfl

end Rel

section Split

variable {E : Type*} [TopologicalSpace E]

theorem split_of_retraction {L V : Set E} (hLV : L ⊆ V) (r : C(E, V)) (hr : ∀ v : V, r v.1 = v)
    (n : ℕ) :
    ∃ (i : Relative.Homology ℤ (Subtype.val ⁻¹' L : Set V) n →ₗ[ℤ] Relative.Homology ℤ L n),
      i = relMap _ L ⟨Subtype.val, continuous_subtype_val⟩ (mapsTo_preimage _ L) n ∧
      Injective i ∧ Surjective (relMap L V (ContinuousMap.id E) hLV n) ∧
      (∀ y, relMap L V (ContinuousMap.id E) hLV n (i y) = 0) ∧
      ∀ x, relMap L V (ContinuousMap.id E) hLV n x = 0 → ∃ y, i y = x := by
  let inc : C(V, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have ri : r.comp inc = ContinuousMap.id V := ContinuousMap.ext hr
  have fixV : ∀ m, ∀ c ∈ supportedIn ℤ V m, push ℤ (inc.comp r) m c = c := by
    intro m c hc
    obtain ⟨c', rfl⟩ : c ∈ LinearMap.range (push ℤ (Chains.inclusion V) m) := by
      rw [range_push_inclusion]
      exact hc
    have e : (inc.comp r).comp (Chains.inclusion V) = Chains.inclusion V :=
      ContinuousMap.ext fun v => congrArg Subtype.val (hr v)
    have h := LinearMap.congr_fun (congrFun (congrArg ChainMap.f
      (OAI.Topology.SingularHomology.inducedMap_comp ℤ (Chains.inclusion V) (inc.comp r))) m) c'
    rw [e] at h
    exact h.symm
  have mem : ∀ m (c : Chains ℤ E m), push ℤ (inc.comp r) m c ∈ supportedIn ℤ V m := fun m c =>
    push_supportedIn ℤ (inc.comp r) (fun x _ => (r x).2) m (mem_supportedIn_univ c)
  set i := relMap (Subtype.val ⁻¹' L : Set V) L inc (mapsTo_preimage _ L) n with hi
  refine ⟨i, rfl, ?_, ?_, ?_, ?_⟩
  · have hL : MapsTo r L (Subtype.val ⁻¹' L : Set V) := fun x hx => by
      change (r x).1 ∈ L
      rw [show r x = ⟨x, hLV hx⟩ from hr ⟨x, hLV hx⟩]
      exact hx
    refine LeftInverse.injective (g := relMap L _ r hL n) fun y => ?_
    rw [hi, relMap_comp]
    exact relMap_id _ (fun v => hr v) _ _ _
  · intro y
    obtain ⟨z, hz, rfl⟩ := (Relative.complex ℤ V).exists_representative n y
    obtain ⟨c, rfl⟩ := (supportedComplex ℤ V).shortExact.surjective n z
    change Chains ℤ E n at c
    set c' := c - push ℤ (inc.comp r) n c with hc'
    have cyc : (supportedComplex ℤ L).projection.f n c' ∈ (Relative.complex ℤ L).cycles n := by
      cases n with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ m =>
        refine (Subcomplex.projection_mem_cycles _).2 ?_
        have h1 : boundary ℤ m c ∈ supportedIn ℤ V m :=
          (Subcomplex.projection_mem_cycles _).1 hz
        have h2 : boundary ℤ m c' = 0 := by
          rw [hc', map_sub, ← push_boundary, fixV m _ h1, sub_self]
        change boundary ℤ m c' ∈ supportedIn ℤ L m
        rw [h2]
        exact zero_mem _
    refine ⟨(Relative.complex ℤ L).cycleClass _ cyc, ?_⟩
    refine ((Relative.complex ℤ V).cycleClass_eq_iff _ hz).2 ?_
    have e : (supportedComplex ℤ V).projection.f n (push ℤ (ContinuousMap.id E) n c') =
        (supportedComplex ℤ V).projection.f n c := by
      refine (Subcomplex.projection_eq_iff _).2 ?_
      rw [push_id]
      change c' - c ∈ supportedIn ℤ V n
      rw [hc', show c - push ℤ (inc.comp r) n c - c = -push ℤ (inc.comp r) n c by abel]
      exact neg_mem (mem n c)
    change (supportedComplex ℤ V).projection.f n (push ℤ (ContinuousMap.id E) n c') -
      (supportedComplex ℤ V).projection.f n c ∈ _
    rw [e, sub_self]
    exact zero_mem _
  · intro y
    obtain ⟨z, hz, rfl⟩ := (Relative.complex ℤ (Subtype.val ⁻¹' L : Set V)).exists_representative
      n y
    obtain ⟨c, rfl⟩ := (supportedComplex ℤ (Subtype.val ⁻¹' L : Set V)).shortExact.surjective n z
    change Chains ℤ V n at c
    refine ((Relative.complex ℤ V).cycleClass_eq_zero_iff _).2 ?_
    have e : (supportedComplex ℤ V).projection.f n (push ℤ (ContinuousMap.id E) n
        (push ℤ inc n c)) = 0 := by
      refine ((supportedComplex ℤ V).projection_eq_zero_iff).2 ?_
      rw [push_id]
      exact push_inclusion_mem ℤ V c
    change (supportedComplex ℤ V).projection.f n (push ℤ (ContinuousMap.id E) n
      (push ℤ inc n c)) ∈ _
    rw [e]
    exact zero_mem _
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (Relative.complex ℤ L).exists_representative n x
    obtain ⟨c, rfl⟩ := (supportedComplex ℤ L).shortExact.surjective n z
    change Chains ℤ E n at c
    have hx' := ((Relative.complex ℤ V).cycleClass_eq_zero_iff _).1 hx
    change (supportedComplex ℤ V).projection.f n (push ℤ (ContinuousMap.id E) n c) ∈
      (supportedComplex ℤ V).quotientComplex.boundaries n at hx'
    obtain ⟨d, hd⟩ := ((supportedComplex ℤ V).projection_mem_boundaries).1 hx'
    change Chains ℤ E (n + 1) at d
    change push ℤ (ContinuousMap.id E) n c - boundary ℤ n d ∈ supportedIn ℤ V n at hd
    rw [push_id] at hd
    change c - boundary ℤ n d ∈ supportedIn ℤ V n at hd
    obtain ⟨w, hw⟩ : c - boundary ℤ n d ∈ LinearMap.range (push ℤ (Chains.inclusion V) n) := by
      rw [range_push_inclusion]
      exact hd
    change push ℤ inc n w = c - boundary ℤ n d at hw
    have cyc : (supportedComplex ℤ (Subtype.val ⁻¹' L : Set V)).projection.f n w ∈
        (Relative.complex ℤ (Subtype.val ⁻¹' L : Set V)).cycles n := by
      cases n with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ m =>
        refine (Subcomplex.projection_mem_cycles _).2 ?_
        refine supportedIn_preimage ℤ inc IsEmbedding.subtypeVal _ ?_
        have h1 : boundary ℤ m c ∈ supportedIn ℤ L m := (Subcomplex.projection_mem_cycles _).1 hz
        change push ℤ inc m (boundary ℤ m w) ∈ supportedIn ℤ L m
        rw [push_boundary, hw, map_sub,
          show boundary ℤ m (boundary ℤ (m + 1) d) = 0 from (singularComplex ℤ E).d_sq m d,
          sub_zero]
        exact h1
    refine ⟨(Relative.complex ℤ _).cycleClass _ cyc, ?_⟩
    refine ((Relative.complex ℤ L).cycleClass_eq_iff _ hz).2 ?_
    refine ((supportedComplex ℤ L).projection_mem_boundaries (n := n) (x := push ℤ inc n w - c)).2
      ⟨-d, ?_⟩
    have e : push ℤ inc n w - c - boundary ℤ n (-d) = 0 := by
      rw [hw, map_neg]
      abel
    change push ℤ inc n w - c - boundary ℤ n (-d) ∈ supportedIn ℤ L n
    rw [e]
    exact zero_mem _

end Split

section Deck

variable {E : Type*} [TopologicalSpace E] (Γ : Type*) [Group Γ] [MulAction Γ E]
  [ContinuousConstSMul Γ E]

def smulC (g : Γ) : C(E, E) := ⟨fun e => g • e, continuous_const_smul g⟩

def deckRep (L : Set E) (hL : ∀ g : Γ, MapsTo (smulC (E := E) Γ g) L L) (n : ℕ) :
    Representation ℤ Γ (Relative.Homology ℤ L n) where
  toFun g := relMap L L (smulC Γ g) (hL g) n
  map_one' := LinearMap.ext fun x => relMap_id _ (fun e => one_smul Γ e) _ _ x
  map_mul' g h := LinearMap.ext fun x => by
    change relMap L L (smulC Γ (g * h)) (hL _) n x =
      relMap L L (smulC Γ g) (hL g) n (relMap L L (smulC Γ h) (hL h) n x)
    rw [relMap_comp]
    exact relMap_congr (ContinuousMap.ext fun e => mul_smul g h e) _ _ _ _

def StablyBasedOn (L : Set E) (hL : ∀ g : Γ, MapsTo (smulC (E := E) Γ g) L L) (n s : ℕ) : Prop :=
  ∃ (r : ℕ) (e : Fin r → Relative.Homology ℤ L n) (v : Fin r → Fin s → MonoidAlgebra ℤ Γ),
    Bijective fun a : Fin r → MonoidAlgebra ℤ Γ =>
      (∑ i, (deckRep Γ L hL n).asAlgebraHom (a i) (e i), ∑ i, a i • v i)

end Deck

theorem map_asAlgebraHom {Γ Γ' : Type*} [Group Γ] [Group Γ'] {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (ρ : Representation ℤ Γ M) (τ : Representation ℤ Γ' N) (φ : Γ →* Γ')
    (f : M →ₗ[ℤ] N) (h : ∀ g x, f (ρ g x) = τ (φ g) (f x)) (a : MonoidAlgebra ℤ Γ) (x : M) :
    f (ρ.asAlgebraHom a x) = τ.asAlgebraHom (MonoidAlgebra.mapDomainRingHom ℤ φ a) (f x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g m =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
      Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h]

theorem exists_stabilized {R : Type*} [Ring R] {A H Q : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup H] [Module R H] [AddCommGroup Q] [Module R Q] (i : A →ₗ[R] H) (j : H →ₗ[R] Q)
    (hi : Injective i) (hj : Surjective j) (hji : ∀ x, j (i x) = 0)
    (hex : ∀ h, j h = 0 → ∃ x, i x = h) (y : Q) (hy : Bijective fun l : R => l • y)
    {r s : ℕ} (e : Fin r → A) (v : Fin r → Fin (s + 1) → R)
    (hv : Bijective fun a : Fin r → R => (∑ k, a k • e k, ∑ k, a k • v k)) :
    ∃ (e' : Fin r → H) (v' : Fin r → Fin s → R),
      Bijective fun a : Fin r → R => (∑ k, a k • e' k, ∑ k, a k • v' k) := by
  obtain ⟨z, hz⟩ := hj y
  refine ⟨fun k => i (e k) + v k 0 • z, fun k => Fin.tail (v k), ?_⟩
  let Ψ : A × (Fin (s + 1) → R) → H × (Fin s → R) := fun w =>
    (i w.1 + w.2 0 • z, Fin.tail w.2)
  have hΨ : Bijective Ψ := by
    constructor
    · rintro ⟨x, w⟩ ⟨x', w'⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change i x + w 0 • z = i x' + w' 0 • z at h1
      change Fin.tail w = Fin.tail w' at h2
      have h0 : w 0 = w' 0 := by
        have h3 := congrArg j h1
        simp only [map_add, map_smul, hji, hz, zero_add] at h3
        exact hy.1 h3
      rw [h0] at h1
      have ew : w = w' := by
        rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h0, h2]
      rw [hi (add_right_cancel h1), ew]
    · rintro ⟨h, t⟩
      obtain ⟨l, hl⟩ := hy.2 (j h)
      change l • y = j h at hl
      obtain ⟨x, hx⟩ := hex (h - l • z) (by rw [map_sub, map_smul, hz, hl, sub_self])
      refine ⟨(x, Fin.cons l t), Prod.ext ?_ ?_⟩
      · change i x + (Fin.cons l t : Fin (s + 1) → R) 0 • z = h
        rw [Fin.cons_zero, hx, sub_add_cancel]
      · exact Fin.tail_cons (α := fun _ => R) l t
  have e1 : (fun a : Fin r → R => (∑ k, a k • (i (e k) + v k 0 • z), ∑ k, a k • Fin.tail (v k))) =
      Ψ ∘ fun a => (∑ k, a k • e k, ∑ k, a k • v k) := by
    funext a
    refine Prod.ext ?_ (funext fun m => ?_)
    · change _ = i (∑ k, a k • e k) + (∑ k, a k • v k) 0 • z
      simp only [smul_add, Finset.sum_add_distrib, map_sum, map_smul, Finset.sum_apply,
        Pi.smul_apply, Finset.sum_smul, smul_eq_mul, mul_smul]
    · change (∑ k, a k • Fin.tail (v k)) m = (∑ k, a k • v k) m.succ
      simp only [Finset.sum_apply, Pi.smul_apply]
      rfl
  rw [e1]
  exact hΨ.comp hv

theorem exists_coverEquiv {E E' X Γ Γ' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace X] [Group Γ] [Group Γ'] [MulAction Γ E] [MulAction Γ' E']
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [SimplyConnectedSpace E']
    [LocallyPathConnectedSpace E'] (p : C(E, X)) (p' : C(E', X))
    (hp : IsQuotientCoveringMap p Γ) (hp' : IsQuotientCoveringMap p' Γ') :
    ∃ (F : E ≃ₜ E') (φ : Γ ≃* Γ'), (∀ e, p' (F e) = p e) ∧ ∀ (g : Γ) e, F (g • e) = φ g • F e := by
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨e₀', he⟩ := hp'.surjective (p e₀)
  obtain ⟨F, ⟨F0, hF⟩, -⟩ := hp'.isCoveringMap.existsUnique_continuousMap_lifts p e₀ e₀' he
  obtain ⟨G, ⟨G0, hG⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts p' e₀' e₀ he.symm
  have pF : ∀ e, p' (F e) = p e := fun e => congrFun hF e
  have pG : ∀ e, p (G e) = p' e := fun e => congrFun hG e
  have pg : ∀ (g : Γ) e, p (g • e) = p e := fun g e => hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have pg' : ∀ (g : Γ') e, p' (g • e) = p' e := fun g e => hp'.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  have free' : ∀ (g : Γ') (e : E'), g • e = e → g = 1 := fun g e h => by
    obtain ⟨U, hU, hd⟩ := hp'.disjoint e
    exact hd g ⟨e, ⟨e, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩
  have free : ∀ (g : Γ) (e : E), g • e = e → g = 1 := fun g e h => by
    obtain ⟨U, hU, hd⟩ := hp.disjoint e
    exact hd g ⟨e, ⟨e, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩
  have GF : ∀ e, G (F e) = e := by
    have key : (fun e => G (F e)) = id := by
      refine hp.isCoveringMap.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
        (funext fun e => ?_) e₀ (by rw [F0, G0]; rfl)
      change p (G (F e)) = p e
      rw [pG, pF]
    exact congrFun key
  have FG : ∀ e, F (G e) = e := by
    have key : (fun e => F (G e)) = id := by
      refine hp'.isCoveringMap.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
        (funext fun e => ?_) e₀' (by rw [G0, F0]; rfl)
      change p' (F (G e)) = p' e
      rw [pF, pG]
    exact congrFun key
  have ex : ∀ g : Γ, ∃ g' : Γ', ∀ e, F (g • e) = g' • F e := fun g => by
    obtain ⟨g', hg'⟩ := hp'.apply_eq_iff_mem_orbit.1
      (show p' (F (g • e₀)) = p' (F e₀) by rw [pF, pF, pg])
    refine ⟨g', fun e => ?_⟩
    have c : Continuous fun e => F (g • e) :=
      F.continuous.comp (hp.toContinuousConstSMul.continuous_const_smul g)
    have c' : Continuous fun e => g' • F e :=
      (hp'.toContinuousConstSMul.continuous_const_smul g').comp F.continuous
    have key : (fun e => F (g • e)) = fun e => g' • F e := by
      refine hp'.isCoveringMap.eq_of_comp_eq c c' (funext fun e => ?_) e₀ hg'.symm
      change p' (F (g • e)) = p' (g' • F e)
      rw [pF, pg, pg', pF]
    exact congrFun key e
  choose φ hφ using ex
  have uniq : ∀ (a b : Γ') (e : E'), a • e = b • e → a = b := fun a b e h => by
    have h1 := free' (b⁻¹ * a) e (by rw [mul_smul, h, inv_smul_smul])
    exact (inv_mul_eq_one.1 h1).symm
  have hom : ∀ g h, φ (g * h) = φ g * φ h := fun g h => by
    refine uniq _ _ (F e₀) ?_
    rw [← hφ, mul_smul, mul_smul, hφ, hφ]
  have inj : Injective (MonoidHom.mk' φ hom) := by
    refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    change φ g = 1 at hg
    have h : F (g • e₀) = F e₀ := by rw [hφ, hg, one_smul]
    have h' := congrArg G h
    rw [GF, GF] at h'
    exact free g e₀ h'
  have surj : Surjective (MonoidHom.mk' φ hom) := by
    intro g'
    have h : p (G (g' • e₀')) = p e₀ := by rw [pG, pg', he]
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h
    refine ⟨g, uniq _ _ (F e₀) ?_⟩
    change φ g • F e₀ = g' • F e₀
    rw [← hφ]
    rw [show g • e₀ = G (g' • e₀') from hg, FG, F0]
  exact ⟨⟨⟨F, G, GF, FG⟩, F.continuous, G.continuous⟩,
    MulEquiv.ofBijective (MonoidHom.mk' φ hom) ⟨inj, surj⟩, pF, fun g e => hφ g e⟩

end Novikov.WallSurgery.Odd.Stabilize
