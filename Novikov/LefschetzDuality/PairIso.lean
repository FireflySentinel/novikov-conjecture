module

public import Novikov.LefschetzDuality.Universal
public import Novikov.LefschetzDuality.Collar
public import Novikov.LefschetzDuality.Relative

@[expose] public section

noncomputable section

open Set Function Topology unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains OAI.Topology.SingularHomology.BarycentricSubdivision

namespace Novikov.LefschetzDuality

universe u v

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {A B A' B' : Set X} {q : ℕ}

def RelBounds (A B : Set X) (q : ℕ) (z : Chains R X q) : Prop :=
  ∃ w ∈ supportedIn R B (q + 1), z - boundary R q w ∈ supportedIn R A q

structure PairIso (A B A' B' : Set X) (q : ℕ) : Prop where
  left : A ⊆ A'
  right : B ⊆ B'
  surj : ∀ z' ∈ relCycles R A' B' q, ∃ z ∈ relCycles R A B q, RelBounds R A' B' q (z' - z)
  inj : ∀ z ∈ relCycles R A B q, RelBounds R A' B' q z → RelBounds R A B q z

variable {R}

lemma relCycles_mono (hA : A ⊆ A') (hB : B ⊆ B') : relCycles R A B q ≤ relCycles R A' B' q := by
  intro z hz
  refine ⟨supportedComplex_mono hB _ hz.1, ?_⟩
  cases q with
  | zero => trivial
  | succ k => exact supportedComplex_mono hA _ hz.2

lemma RelBounds.mono {z : Chains R X q} (h : RelBounds R A B q z) (hA : A ⊆ A') (hB : B ⊆ B') :
    RelBounds R A' B' q z := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, supportedComplex_mono hB _ hw, supportedComplex_mono hA _ h⟩

lemma RelBounds.add {z z' : Chains R X q} (h : RelBounds R A B q z) (h' : RelBounds R A B q z') :
    RelBounds R A B q (z + z') := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  refine ⟨w + w', add_mem hw hw', ?_⟩
  rw [map_add, add_sub_add_comm]
  exact add_mem h h'

lemma RelBounds.neg {z : Chains R X q} (h : RelBounds R A B q z) : RelBounds R A B q (-z) := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨-w, neg_mem hw, ?_⟩
  rw [map_neg, ← neg_sub']
  exact neg_mem h

lemma RelBounds.sub {z z' : Chains R X q} (h : RelBounds R A B q z) (h' : RelBounds R A B q z') :
    RelBounds R A B q (z - z') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma RelBounds.of_mem {z : Chains R X q} (h : z ∈ supportedIn R A q) : RelBounds R A B q z :=
  ⟨0, Submodule.zero_mem _, by rwa [map_zero, sub_zero]⟩

lemma RelBounds.boundary {w : Chains R X (q + 1)} (h : w ∈ supportedIn R B (q + 1)) :
    RelBounds R A B q (boundary R q w) :=
  ⟨w, h, by
    rw [sub_self]
    exact Submodule.zero_mem _⟩

lemma PairIso.trans {A'' B'' : Set X} (h : PairIso R A B A' B' q)
    (h' : PairIso R A' B' A'' B'' q) : PairIso R A B A'' B'' q where
  left := h.left.trans h'.left
  right := h.right.trans h'.right
  surj z'' hz'' := by
    obtain ⟨z', hz', e'⟩ := h'.surj z'' hz''
    obtain ⟨z, hz, e⟩ := h.surj z' hz'
    refine ⟨z, hz, ?_⟩
    have := e'.add (e.mono h'.left h'.right)
    rwa [sub_add_sub_cancel] at this
  inj z hz e := h.inj z hz (h'.inj z (relCycles_mono h.left h.right hz) e)

lemma PairIso.relAcyclic (h : PairIso R A B A' B' q) (ha : RelAcyclic R A B q) :
    RelAcyclic R A' B' q := by
  intro z' hz'
  obtain ⟨z, hz, e⟩ := h.surj z' hz'
  have h1 : RelBounds R A' B' q z := RelBounds.mono (ha z hz) h.left h.right
  have := e.add h1
  rwa [sub_add_cancel] at this

lemma relAcyclic_trans {C : Set X} (h₁ : RelAcyclic R A B q) (h₂ : RelAcyclic R B C q)
    (hA : A ⊆ B) (hB : B ⊆ C) : RelAcyclic R A C q := by
  intro z hz
  have hz' : z ∈ relCycles R B C q := relCycles_mono hA le_rfl hz
  obtain ⟨w, hw, hb⟩ := h₂ z hz'
  have hb' : z - boundary R q w ∈ relCycles R A B q := by
    refine ⟨hb, ?_⟩
    cases q with
    | zero => trivial
    | succ k =>
      change OAI.Topology.SingularHomology.Chains.boundary R k
        (z - OAI.Topology.SingularHomology.Chains.boundary R (k + 1) w) ∈ supportedIn R A k
      rw [map_sub, show OAI.Topology.SingularHomology.Chains.boundary R k
        (OAI.Topology.SingularHomology.Chains.boundary R (k + 1) w) = 0 from
        (singularComplex R X).d_sq k w, sub_zero]
      exact hz.2
  have h1 : RelBounds R A C q (z - boundary R q w) := RelBounds.mono (h₁ _ hb') le_rfl hB
  have := h1.add (RelBounds.boundary hw)
  rwa [sub_add_cancel] at this

lemma pairIso_of_acyclic {A₀ : Set X} (h₀ : A₀ ⊆ A) (hAB : A ⊆ B)
    (ha : ∀ k, k = q ∨ k + 1 = q → RelAcyclic R A₀ A k) : PairIso R A₀ B A B q where
  left := h₀
  right := le_rfl
  surj z hz := by
    cases q with
    | zero =>
      refine ⟨z, ⟨hz.1, trivial⟩, ?_⟩
      rw [sub_self]
      exact RelBounds.of_mem (Submodule.zero_mem _)
    | succ q =>
      have hd : OAI.Topology.SingularHomology.Chains.boundary R q z ∈ relCycles R A₀ A q := by
        refine ⟨hz.2, ?_⟩
        cases q with
        | zero => trivial
        | succ k =>
          change OAI.Topology.SingularHomology.Chains.boundary R k
            (OAI.Topology.SingularHomology.Chains.boundary R (k + 1) z) ∈ supportedIn R A₀ k
          rw [show OAI.Topology.SingularHomology.Chains.boundary R k
            (OAI.Topology.SingularHomology.Chains.boundary R (k + 1) z) = 0 from
            (singularComplex R X).d_sq k z]
          exact Submodule.zero_mem _
      obtain ⟨w, hw, h⟩ := ha q (Or.inr rfl) _ hd
      refine ⟨z - w, ⟨sub_mem hz.1 (supportedComplex_mono hAB _ hw), ?_⟩, ?_⟩
      · change OAI.Topology.SingularHomology.Chains.boundary R q (z - w) ∈ supportedIn R A₀ q
        rwa [map_sub]
      · rw [sub_sub_cancel]
        exact RelBounds.of_mem hw
  inj z hz h := by
    obtain ⟨w, hw, hb⟩ := h
    have hb' : z - boundary R q w ∈ relCycles R A₀ A q := by
      refine ⟨hb, ?_⟩
      cases q with
      | zero => trivial
      | succ k =>
        change OAI.Topology.SingularHomology.Chains.boundary R k
          (z - OAI.Topology.SingularHomology.Chains.boundary R (k + 1) w) ∈ supportedIn R A₀ k
        rw [map_sub, show OAI.Topology.SingularHomology.Chains.boundary R k
          (OAI.Topology.SingularHomology.Chains.boundary R (k + 1) w) = 0 from
          (singularComplex R X).d_sq k w, sub_zero]
        exact hz.2
    have h1 : RelBounds R A₀ B q (z - boundary R q w) :=
      RelBounds.mono (ha q (Or.inl rfl) _ hb') le_rfl hAB
    have := h1.add (RelBounds.boundary hw)
    rwa [sub_add_cancel] at this

lemma homotopy_relBounds {g : C(X, X)} (T : ContinuousMap.Homotopy (ContinuousMap.id X) g)
    (hA : ∀ t, ∀ x ∈ A, T (t, x) ∈ A') (hB : ∀ t, ∀ x ∈ B, T (t, x) ∈ B')
    {z : Chains R X q} (hz : z ∈ relCycles R A B q) :
    RelBounds R A' B' q (z - push R g q z) := by
  refine ⟨prismOp R T q z, prismOp_supported R T q hB hz.1, ?_⟩
  cases q with
  | zero =>
    have h := prismOp_zero R T z
    rw [push_id] at h
    rw [h, sub_self]
    exact Submodule.zero_mem _
  | succ k =>
    have h := prismOp_succ R T k z
    rw [push_id] at h
    rw [h, add_sub_cancel_left]
    exact prismOp_supported R T k hA hz.2

lemma push_relCycles {Y : Type*} [TopologicalSpace Y] (g : C(X, Y)) {A' B' : Set Y}
    (hA : MapsTo g A A') (hB : MapsTo g B B') {z : Chains R X q} (hz : z ∈ relCycles R A B q) :
    push R g q z ∈ relCycles R A' B' q := by
  refine ⟨push_supportedIn R g hB q hz.1, ?_⟩
  cases q with
  | zero => trivial
  | succ k =>
    change OAI.Topology.SingularHomology.Chains.boundary R k (push R g (k + 1) z) ∈ _
    rw [← push_boundary]
    exact push_supportedIn R g hA k hz.2

lemma RelBounds.push {Y : Type*} [TopologicalSpace Y] (g : C(X, Y)) {A' B' : Set Y}
    (hA : MapsTo g A A') (hB : MapsTo g B B') {z : Chains R X q} (h : RelBounds R A B q z) :
    RelBounds R A' B' q (OAI.Topology.SingularHomology.Chains.push R g q z) := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨OAI.Topology.SingularHomology.Chains.push R g (q + 1) w,
    push_supportedIn R g hB _ hw, ?_⟩
  rw [← push_boundary, ← map_sub]
  exact push_supportedIn R g hA q h

lemma pairIso_of_homotopy (hA : A ⊆ A') (hB : B ⊆ B')
    {g : C(X, X)} (T : ContinuousMap.Homotopy (ContinuousMap.id X) g)
    (tA : ∀ t, ∀ x ∈ A, T (t, x) ∈ A) (tB : ∀ t, ∀ x ∈ B, T (t, x) ∈ B)
    (tA' : ∀ t, ∀ x ∈ A', T (t, x) ∈ A') (tB' : ∀ t, ∀ x ∈ B', T (t, x) ∈ B')
    (gA : MapsTo g A' A) (gB : MapsTo g B' B) : PairIso R A B A' B' q where
  left := hA
  right := hB
  surj z hz := ⟨_, push_relCycles g gA gB hz, homotopy_relBounds T tA' tB' hz⟩
  inj z hz h := by
    have h1 := RelBounds.push g gA gB h
    have h2 := homotopy_relBounds T tA tB hz
    have := h2.add h1
    rwa [sub_add_cancel] at this

lemma mem_supportedIn_inter {S T : Set X} {c : Chains R X q} (h₁ : c ∈ supportedIn R S q)
    (h₂ : c ∈ supportedIn R T q) : c ∈ supportedIn R (S ∩ T) q := by
  have h1 : c ∈ supported R (simplicesIn S q) := h₁
  have h2 : c ∈ supported R (simplicesIn T q) := h₂
  change c ∈ supported R (simplicesIn (S ∩ T) q)
  rw [supported, Finsupp.mem_supported] at h1 h2 ⊢
  exact fun τ hτ t => ⟨h1 hτ t, h2 hτ t⟩

lemma iterate_relBounds (k : ℕ) {z : Chains R X q} (hz : z ∈ relCycles R A B q) :
    iterate R k q z ∈ relCycles R A B q ∧ RelBounds R A B q (z - iterate R k q z) := by
  induction k with
  | zero =>
    rw [BarycentricSubdivision.iterate_zero, sub_self]
    exact ⟨hz, RelBounds.of_mem (Submodule.zero_mem _)⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    set a := iterate R k q z with ha
    rw [BarycentricSubdivision.iterate_succ, ← ha]
    have hs : subdivide R q a ∈ relCycles R A B q := by
      refine ⟨subdivide_supported R B q h1.1, ?_⟩
      cases q with
      | zero => trivial
      | succ m =>
        change OAI.Topology.SingularHomology.Chains.boundary R m (subdivide R (m + 1) a) ∈ _
        rw [show OAI.Topology.SingularHomology.Chains.boundary R m (subdivide R (m + 1) a) =
          subdivide R m (OAI.Topology.SingularHomology.Chains.boundary R m a) from
          ((chainMap (X := X) R).comm m a).symm]
        exact subdivide_supported R A m h1.2
    have h3 : RelBounds R A B q (a - subdivide R q a) := by
      cases q with
      | zero =>
        rw [homotopy_zero]
        exact RelBounds.boundary (homotopyOp_supported R B 0 h1.1)
      | succ m =>
        rw [homotopy_succ]
        exact (RelBounds.boundary (homotopyOp_supported R B (m + 1) h1.1)).add
          (RelBounds.of_mem (homotopyOp_supported R A m h1.2))
    refine ⟨hs, ?_⟩
    have := h2.add h3
    rwa [sub_add_sub_cancel] at this

lemma pairIso_of_excision (hB : IsOpen B) (hA' : IsOpen A') :
    PairIso R (A' ∩ B) B A' (B ∪ A') q where
  left := inter_subset_left
  right := subset_union_left
  surj z hz := by
    obtain ⟨k, hk⟩ := eventually_iterate_two R hB hA' hz.1
    obtain ⟨h1, h2⟩ := iterate_relBounds k hz
    obtain ⟨b, hb, a, ha, e⟩ := Submodule.mem_sup.mp hk
    have hbz : b = iterate R k q z - a := by rw [← e, add_sub_cancel_right]
    refine ⟨b, ⟨hb, ?_⟩, ?_⟩
    · cases q with
      | zero => trivial
      | succ m =>
        refine mem_supportedIn_inter ?_ ((supportedComplex R B).d_mem hb)
        rw [hbz, map_sub]
        exact sub_mem h1.2 ((supportedComplex R A').d_mem ha)
    · have h3 : RelBounds R A' (B ∪ A') q a := RelBounds.of_mem ha
      have := h2.add h3
      rwa [← e, show z - (b + a) + a = z - b by abel] at this
  inj z hz h := by
    obtain ⟨w, hw, a, haa⟩ : ∃ w ∈ supportedIn R (B ∪ A') (q + 1),
        ∃ a ∈ supportedIn R A' q, z = boundary R q w + a := by
      obtain ⟨w, hw, h⟩ := h
      exact ⟨w, hw, _, h, (add_sub_cancel _ _).symm⟩
    obtain ⟨k, hk⟩ := eventually_iterate_two R hB hA' hw
    obtain ⟨w₁, hw₁, w₂, hw₂, e⟩ := Submodule.mem_sup.mp hk
    obtain ⟨h1, h2⟩ := iterate_relBounds k hz
    have hz' : iterate R k q z - boundary R q w₁ =
        boundary R q w₂ + iterate R k q a := by
      conv_lhs => rw [haa.2]
      rw [map_add, iterate_boundary, ← e, map_add]
      abel
    have h3 : iterate R k q z - boundary R q w₁ ∈ supportedIn R (A' ∩ B) q := by
      refine mem_supportedIn_inter ?_ (sub_mem h1.1 ((supportedComplex R B).d_mem hw₁))
      rw [hz']
      exact add_mem ((supportedComplex R A').d_mem hw₂) (iterate_supported R k haa.1)
    have h4 : RelBounds R (A' ∩ B) B q (iterate R k q z) := ⟨w₁, hw₁, h3⟩
    have := h2.add h4
    rwa [sub_add_cancel] at this

lemma exists_push_subtype {S : Set X} {c : Chains R X q} (hc : c ∈ supportedIn R S q) :
    ∃ c' : Chains R S q, push R (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) q c' = c := by
  have h : supportedIn R S q ≤ LinearMap.range
      (push R (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) q) := by
    refine supported_le fun τ hτ => ?_
    refine ⟨generator (⟨fun t => ⟨τ t, hτ t⟩, τ.continuous.subtype_mk _⟩ :
      SingularSimplex S q), ?_⟩
    rw [push_generator]
    rfl
  exact h hc

lemma relAcyclic_of_retraction {S : Set X} (T : C(I × S, S)) (h₀ : ∀ x, T (0, x) = x)
    (h₁ : ∀ x, (T (1, x)).1 ∈ A) (hA : ∀ t (x : S), x.1 ∈ A → (T (t, x)).1 ∈ A) :
    RelAcyclic R A S q := by
  intro z hz
  set ι : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
  obtain ⟨c, hc⟩ := exists_push_subtype hz.1
  let g : C(S, S) := ⟨fun x => T (1, x), T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id S) g :=
    { toContinuousMap := T
      map_zero_left := h₀
      map_one_left := fun _ => rfl }
  have hcA : c ∈ relCycles R (ι ⁻¹' A) univ q := by
    refine ⟨mem_supportedIn_univ _, ?_⟩
    cases q with
    | zero => trivial
    | succ k =>
      change OAI.Topology.SingularHomology.Chains.boundary R k c ∈ supportedIn R (ι ⁻¹' A) k
      have h1 : push R ι k (OAI.Topology.SingularHomology.Chains.boundary R k c) ∈
          supportedIn R A k := by
        rw [push_boundary, hc]
        exact hz.2
      have h2 := supportedIn_union_of_preimage R (j := ι) IsEmbedding.subtypeVal (S := A) (T := A)
        (Submodule.mem_sup_left h1)
      rwa [sup_idem] at h2
  have h3 : RelBounds R (ι ⁻¹' A) univ q (c - push R g q c) :=
    homotopy_relBounds H (fun t x hx => hA t x hx) (fun _ _ _ => mem_univ _) hcA
  have h4 : RelBounds R (ι ⁻¹' A) univ q (push R g q c) :=
    RelBounds.of_mem (push_supportedIn R g (A := univ) (fun x _ => h₁ x) q (mem_supportedIn_univ c))
  have h5 := h3.add h4
  rw [sub_add_cancel] at h5
  have h6 := RelBounds.push ι (A' := A) (B' := S) (fun x hx => hx) (fun x _ => x.2) h5
  rwa [hc] at h6

structure MapIso {Y : Type u} [TopologicalSpace Y] (φ : C(X, Y)) (A B : Set X) (A' B' : Set Y)
    (q : ℕ) : Prop where
  left : MapsTo φ A A'
  right : MapsTo φ B B'
  surj : ∀ w ∈ relCycles R A' B' q, ∃ z ∈ relCycles R A B q,
    RelBounds R A' B' q (w - push R φ q z)
  inj : ∀ z ∈ relCycles R A B q, RelBounds R A' B' q (push R φ q z) → RelBounds R A B q z

lemma MapIso.trans_pairIso {Y : Type u} [TopologicalSpace Y] {φ : C(X, Y)} {A' B' A'' B'' : Set Y}
    (h : MapIso (R := R) φ A B A' B' q) (h' : PairIso R A' B' A'' B'' q) :
    MapIso (R := R) φ A B A'' B'' q where
  left := h.left.mono_right h'.left
  right := h.right.mono_right h'.right
  surj w hw := by
    obtain ⟨v, hv, e⟩ := h'.surj w hw
    obtain ⟨z, hz, e'⟩ := h.surj v hv
    refine ⟨z, hz, ?_⟩
    have := e.add (e'.mono h'.left h'.right)
    rwa [sub_add_sub_cancel] at this
  inj z hz e := h.inj z hz (h'.inj _ (push_relCycles φ h.left h.right hz) e)

lemma PairIso.trans_mapIso {Y : Type u} [TopologicalSpace Y] {φ : C(X, Y)} {A₀ B₀ : Set X}
    {A'' B'' : Set Y} (h : PairIso R A₀ B₀ A B q) (h' : MapIso (R := R) φ A B A'' B'' q) :
    MapIso (R := R) φ A₀ B₀ A'' B'' q where
  left := h'.left.mono_left h.left
  right := h'.right.mono_left h.right
  surj w hw := by
    obtain ⟨v, hv, e⟩ := h'.surj w hw
    obtain ⟨z, hz, e'⟩ := h.surj v hv
    refine ⟨z, hz, ?_⟩
    have := e.add (RelBounds.push φ h'.left h'.right e')
    rwa [map_sub, sub_add_sub_cancel] at this
  inj z hz e := h.inj z hz (h'.inj z (relCycles_mono h.left h.right hz) e)

lemma mapIso_of_inverse {Y : Type u} [TopologicalSpace Y] {φ : C(X, Y)} {r : C(Y, X)}
    (hr : r.comp φ = ContinuousMap.id X) {g : C(Y, Y)} (hg : g = φ.comp r)
    (T : ContinuousMap.Homotopy (ContinuousMap.id Y) g) {A' B' : Set Y}
    (hA : MapsTo φ A A') (hB : MapsTo φ B B') (rA : MapsTo r A' A) (rB : MapsTo r B' B)
    (tA : ∀ t, ∀ y ∈ A', T (t, y) ∈ A') (tB : ∀ t, ∀ y ∈ B', T (t, y) ∈ B') :
    MapIso (R := R) φ A B A' B' q where
  left := hA
  right := hB
  surj w hw := by
    refine ⟨push R r q w, push_relCycles r rA rB hw, ?_⟩
    have h := homotopy_relBounds T tA tB hw
    rw [push_comp]
    rwa [hg] at h
  inj z hz h := by
    have h1 := RelBounds.push r rA rB h
    rwa [push_comp, hr, push_id] at h1

end Novikov.LefschetzDuality
