module

public import Novikov.HomotopySphere.OddSurgery.Contractibility

@[expose] public section

noncomputable section

open Set Function Topology Module OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.HomotopySphere.OddSurgery.Parity

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)
open LefschetzDuality (intCast intCast_boundary Cochain coboundary compactCochains compactCocycles
  compactCoboundaries CompactCohomology compactClass)

variable {X : Type u} [TopologicalSpace X]

lemma boundary_boundary (R : Type) [CommRing R] (n : ℕ) (x : Chains R X (n + 2)) :
    Chains.boundary R n (Chains.boundary R (n + 1) x) = 0 :=
  (singularComplex R X).d_sq n x

def homologyClass (R : Type) [CommRing R] (n : ℕ) :
    LinearMap.ker (Chains.boundary R (X := X) n) →ₗ[R] Homology R X (n + 1) :=
  (singularComplex R X).quotientMap (n + 1)

lemma homologyClass_surjective (R : Type) [CommRing R] (n : ℕ) :
    Surjective (homologyClass (X := X) R n) :=
  fun a => by
    obtain ⟨c, hc, rfl⟩ := (singularComplex R X).exists_representative (n + 1) a
    exact ⟨⟨c, hc⟩, rfl⟩

lemma homologyClass_eq_zero (R : Type) [CommRing R] (n : ℕ)
    (z : LinearMap.ker (Chains.boundary R (X := X) n)) :
    homologyClass R n z = 0 ↔
      ∃ b : Chains R X (n + 2), Chains.boundary R (n + 1) b = z.1 :=
  (singularComplex R X).cycleClass_eq_zero_iff z.2

lemma exists_boundary_of_subsingleton (R : Type) [CommRing R] (n : ℕ)
    [Subsingleton (Homology R X (n + 1))] (z : Chains R X (n + 1))
    (hz : Chains.boundary R n z = 0) :
    ∃ b : Chains R X (n + 2), Chains.boundary R (n + 1) b = z :=
  (homologyClass_eq_zero R n ⟨z, hz⟩).1 (Subsingleton.elim _ _)

lemma surjective_intCast_two (n : ℕ) : Surjective (intCast (X := X) (ZMod 2) n) :=
  Finsupp.mapRange_surjective (Int.castAddHom (ZMod 2)) (map_zero _) ZMod.intCast_surjective

lemma exists_two_nsmul_of_intCast_eq_zero (n : ℕ) (c : Chains ℤ X n)
    (hc : intCast (ZMod 2) n c = 0) : ∃ d : Chains ℤ X n, c = 2 • d := by
  refine ⟨Finsupp.mapRange (fun a : ℤ => a / 2) (Int.zero_ediv 2) c, Finsupp.ext fun σ => ?_⟩
  have h : ((c σ : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun hc σ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
  omega

lemma intCast_two_nsmul (n : ℕ) (d : Chains ℤ X n) : intCast (ZMod 2) n (2 • d) = 0 := by
  rw [map_nsmul]
  exact ZModModule.char_nsmul_eq_zero 2 _

lemma eq_zero_of_two_nsmul_eq_zero {n : ℕ} {d : Chains ℤ X n} (hd : 2 • d = 0) : d = 0 := by
  refine Finsupp.ext fun σ => ?_
  have h : 2 • d σ = 0 := DFunLike.congr_fun hd σ
  rw [nsmul_eq_mul] at h
  rw [Finsupp.zero_apply]
  omega

lemma exists_boundary_half_of_subsingleton (n : ℕ) [Subsingleton (Homology ℤ X n)]
    (d : Chains ℤ X n) (c : Chains ℤ X (n + 1)) (hc : Chains.boundary ℤ n c = 2 • d) :
    ∃ e : Chains ℤ X (n + 1), Chains.boundary ℤ n e = d := by
  cases n with
  | zero =>
    exact ((singularComplex ℤ X).cycleClass_eq_zero_iff (Complex.mem_cycles_zero _ d)).1
      (Subsingleton.elim _ _)
  | succ m =>
    refine exists_boundary_of_subsingleton ℤ m d (eq_zero_of_two_nsmul_eq_zero ?_)
    rw [← map_nsmul, ← hc, boundary_boundary]

lemma exists_boundary_half_zero [PathConnectedSpace X] (d : Chains ℤ X 0) (c : Chains ℤ X 1)
    (hc : Chains.boundary ℤ 0 c = 2 • d) : ∃ e : Chains ℤ X 1, Chains.boundary ℤ 0 e = d := by
  refine EvenSurgery.ker_augment_le_range_boundary (R := ℤ) (X := X) ?_
  have h := congrArg (augment ℤ) hc
  rw [augment_boundary, map_nsmul, nsmul_eq_mul] at h
  rw [LinearMap.mem_ker]
  omega

lemma exists_integral_cycle_lift (n : ℕ)
    (half : ∀ (d : Chains ℤ X n) (c : Chains ℤ X (n + 1)), Chains.boundary ℤ n c = 2 • d →
      ∃ e : Chains ℤ X (n + 1), Chains.boundary ℤ n e = d)
    (w : Chains (ZMod 2) X (n + 1)) (hw : Chains.boundary (ZMod 2) n w = 0) :
    ∃ z : Chains ℤ X (n + 1), Chains.boundary ℤ n z = 0 ∧ intCast (ZMod 2) (n + 1) z = w := by
  obtain ⟨c, rfl⟩ := surjective_intCast_two (n + 1) w
  obtain ⟨d, hd⟩ := exists_two_nsmul_of_intCast_eq_zero n (Chains.boundary ℤ n c)
    ((intCast_boundary (ZMod 2) c).trans hw)
  obtain ⟨e, he⟩ := half d c hd
  refine ⟨c - 2 • e, ?_, ?_⟩
  · rw [map_sub, map_nsmul, he, hd, sub_self]
  · rw [map_sub, intCast_two_nsmul, sub_zero]

lemma subsingleton_homology_two_succ (n : ℕ) [Subsingleton (Homology ℤ X (n + 1))]
    (half : ∀ (d : Chains ℤ X n) (c : Chains ℤ X (n + 1)), Chains.boundary ℤ n c = 2 • d →
      ∃ e : Chains ℤ X (n + 1), Chains.boundary ℤ n e = d) :
    Subsingleton (Homology (ZMod 2) X (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨w, rfl⟩ := homologyClass_surjective (ZMod 2) n a
  obtain ⟨z, hz, hzw⟩ := exists_integral_cycle_lift n half w.1 w.2
  obtain ⟨b, hb⟩ := exists_boundary_of_subsingleton ℤ n z hz
  exact (homologyClass_eq_zero (ZMod 2) n w).2 ⟨intCast (ZMod 2) (n + 2) b,
    (intCast_boundary (ZMod 2) b).symm.trans
      ((congrArg (intCast (ZMod 2) (n + 1)) hb).trans hzw)⟩

lemma subsingleton_homology_two [PathConnectedSpace X] (k : ℕ)
    (h : ∀ i, 0 < i → i < k → Subsingleton (Homology ℤ X i)) (i : ℕ) (h0 : 0 < i) (hi : i < k) :
    Subsingleton (Homology (ZMod 2) X i) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have := h (n + 1) h0 hi
  refine subsingleton_homology_two_succ n ?_
  cases n with
  | zero => exact exists_boundary_half_zero
  | succ m =>
    have := h (m + 1) m.succ_pos (by omega)
    exact exists_boundary_half_of_subsingleton (m + 1)

theorem card_quotient_doubles_eq_two_pow {X : Type u} [TopologicalSpace X] (n : ℕ)
    [AddGroup.FG (integralHomology (TopCat.of X) (n + 1))] (h : Subsingleton (Homology ℤ X n)) :
    Module.Finite (ZMod 2) (Homology (ZMod 2) X (n + 1)) ∧
      Nat.card (integralHomology (TopCat.of X) (n + 1) ⧸
        doubles (integralHomology (TopCat.of X) (n + 1))) =
        2 ^ finrank (ZMod 2) (Homology (ZMod 2) X (n + 1)) := by
  have half := exists_boundary_half_of_subsingleton (X := X) n
  let E := homologyEquiv X (n + 1)
  let p : LinearMap.ker (Chains.boundary ℤ (X := X) n) →+ integralHomology (TopCat.of X) (n + 1) :=
    E.symm.toLinearMap.toAddMonoidHom.comp (homologyClass ℤ n).toAddMonoidHom
  have hp : Surjective p := E.symm.surjective.comp (homologyClass_surjective ℤ n)
  have hcyc (z : LinearMap.ker (Chains.boundary ℤ (X := X) n)) :
      intCast (ZMod 2) (n + 1) z.1 ∈ LinearMap.ker (Chains.boundary (ZMod 2) (X := X) n) := by
    rw [LinearMap.mem_ker, ← intCast_boundary, LinearMap.mem_ker.1 z.2, map_zero]
  let q : LinearMap.ker (Chains.boundary ℤ (X := X) n) →+
      LinearMap.ker (Chains.boundary (ZMod 2) (X := X) n) :=
    AddMonoidHom.mk' (fun z => ⟨intCast (ZMod 2) (n + 1) z.1, hcyc z⟩) fun a b =>
      Subtype.ext (map_add (intCast (ZMod 2) (n + 1)) a.1 b.1)
  let g : LinearMap.ker (Chains.boundary ℤ (X := X) n) →+ Homology (ZMod 2) X (n + 1) :=
    (homologyClass (ZMod 2) n).toAddMonoidHom.comp q
  have hpzero (z : LinearMap.ker (Chains.boundary ℤ (X := X) n)) :
      p z = 0 ↔ ∃ b : Chains ℤ X (n + 2), Chains.boundary ℤ (n + 1) b = z.1 :=
    E.symm.map_eq_zero_iff.trans (homologyClass_eq_zero ℤ n z)
  have hgzero (z : LinearMap.ker (Chains.boundary ℤ (X := X) n)) :
      g z = 0 ↔ ∃ b : Chains (ZMod 2) X (n + 2),
        Chains.boundary (ZMod 2) (n + 1) b = intCast (ZMod 2) (n + 1) z.1 :=
    homologyClass_eq_zero (ZMod 2) n (q z)
  have hker : p.ker ≤ g.ker := fun z hz => by
    obtain ⟨b, hb⟩ := (hpzero z).1 hz
    exact (hgzero z).2 ⟨intCast (ZMod 2) (n + 2) b,
      (intCast_boundary (ZMod 2) b).symm.trans (congrArg (intCast (ZMod 2) (n + 1)) hb)⟩
  let f := p.liftOfSurjective hp ⟨g, hker⟩
  have hf (z : LinearMap.ker (Chains.boundary ℤ (X := X) n)) : f (p z) = g z :=
    p.liftOfRightInverse_comp_apply _ _ ⟨g, hker⟩ z
  have hfs : Surjective f := fun a => by
    obtain ⟨w, rfl⟩ := homologyClass_surjective (ZMod 2) n a
    obtain ⟨z, hz, hzw⟩ := exists_integral_cycle_lift n half w.1 w.2
    refine ⟨p ⟨z, hz⟩, (hf _).trans (congrArg (homologyClass (ZMod 2) n) (Subtype.ext hzw))⟩
  have hfk : f.ker = doubles (integralHomology (TopCat.of X) (n + 1)) := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨z, rfl⟩ := hp x
      rw [AddMonoidHom.mem_ker, hf, hgzero] at hx
      obtain ⟨w, hw⟩ := hx
      obtain ⟨b, rfl⟩ := surjective_intCast_two (n + 2) w
      obtain ⟨d, hd⟩ := exists_two_nsmul_of_intCast_eq_zero (n + 1)
        (z.1 - Chains.boundary ℤ (n + 1) b) (by
          rw [map_sub, intCast_boundary, sub_eq_zero]
          exact hw.symm)
      have hdc : d ∈ LinearMap.ker (Chains.boundary ℤ (X := X) n) := by
        refine LinearMap.mem_ker.2 (eq_zero_of_two_nsmul_eq_zero ?_)
        rw [← map_nsmul, ← hd, map_sub, LinearMap.mem_ker.1 z.2, boundary_boundary, sub_zero]
      refine ⟨p ⟨d, hdc⟩, ?_⟩
      change 2 • p ⟨d, hdc⟩ = p z
      rw [← map_nsmul, eq_comm, ← sub_eq_zero, ← map_sub, hpzero]
      refine ⟨b, ?_⟩
      change Chains.boundary ℤ (n + 1) b = z.1 - 2 • d
      rw [← hd, sub_sub_cancel]
    · rintro _ ⟨y, rfl⟩
      change f (2 • y) = 0
      rw [map_nsmul]
      exact ZModModule.char_nsmul_eq_zero 2 _
  have : AddGroup.FG (Homology (ZMod 2) X (n + 1)) := AddGroup.fg_of_surjective hfs
  have : Module.Finite ℤ (Homology (ZMod 2) X (n + 1)) := Module.Finite.iff_addGroup_fg.2 this
  have hfin : Module.Finite (ZMod 2) (Homology (ZMod 2) X (n + 1)) :=
    Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) _
  refine ⟨hfin, ?_⟩
  rw [← hfk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hfs).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

lemma exists_extension_of_ker_le {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d : V →ₗ[K] W) (χ : V →ₗ[K] K)
    (h : LinearMap.ker d ≤ LinearMap.ker χ) : ∃ θ : W →ₗ[K] K, ∀ x, θ (d x) = χ x := by
  obtain ⟨θ, hθ⟩ := LinearMap.exists_extend
    (((LinearMap.ker d).liftQ χ h).comp d.quotKerEquivRange.symm.toLinearMap)
  refine ⟨θ, fun x => ?_⟩
  have e := LinearMap.congr_fun hθ ⟨d x, LinearMap.mem_range_self d x⟩
  refine e.trans ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    show (⟨d x, LinearMap.mem_range_self d x⟩ : LinearMap.range d) =
      d.quotKerEquivRange (Submodule.Quotient.mk x) from Subtype.ext rfl,
    LinearEquiv.symm_apply_apply]
  rfl

lemma exists_cochain_of_subspace {K : Type} [Field K] (A : Set X) (j : ℕ)
    [Subsingleton (Homology K A (j + 1))]
    (χ : Cochain K X (j + 1))
    (h : ∀ w ∈ supportedIn K A (j + 2), χ (Chains.boundary K (j + 1) w) = 0) :
    ∃ θ : Cochain K X j, ∀ c ∈ supportedIn K A (j + 1),
      θ (Chains.boundary K j c) = χ c := by
  let d : supportedIn K A (j + 1) →ₗ[K] Chains K X j :=
    (Chains.boundary K j).comp (supportedIn K A (j + 1)).subtype
  have hker : LinearMap.ker d ≤
      LinearMap.ker (χ.comp (supportedIn K A (j + 1)).subtype) := by
    rintro ⟨c, hc⟩ hdc
    change χ c = 0
    rw [← range_push_inclusion] at hc
    obtain ⟨a, rfl⟩ := hc
    have ha : Chains.boundary K j a = 0 := by
      refine injective_push K (Chains.inclusion A)
        (show Injective (Chains.inclusion A) from Subtype.val_injective) j ?_
      rw [push_boundary, map_zero]
      exact hdc
    obtain ⟨b, hb⟩ := exists_boundary_of_subsingleton K j a ha
    rw [← hb, push_boundary]
    exact h _ (push_inclusion_mem K A b)
  obtain ⟨θ, hθ⟩ := exists_extension_of_ker_le (K := K) (V := supportedIn K A (j + 1))
    (W := Chains K X j) d (χ.comp (supportedIn K A (j + 1)).subtype) hker
  exact ⟨θ, fun c hc => hθ ⟨c, hc⟩⟩

lemma nonempty_compactCohomology_relative_equiv {K : Type} [Field K] [CompactSpace X]
    (A : Set X) (j : ℕ)
    [Subsingleton (Homology K A (j + 1))] [Subsingleton (Homology K A (j + 2))] :
    Nonempty (CompactCohomology K A (j + 2) ≃ₗ[K]
      CompactCohomology K (∅ : Set X) (j + 2)) := by
  have hle : compactCocycles K A (j + 2) ≤
      compactCocycles K (∅ : Set X) (j + 2) := fun φ hφ =>
    ⟨by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, hφ.2⟩
  have hA (ψ : Cochain K X (j + 1)) (hψ : ∀ c ∈ supportedIn K A (j + 1), ψ c = 0) :
      ψ ∈ compactCochains K A (j + 1) :=
    ⟨hψ, univ, isCompact_univ, LefschetzDuality.vanishes_compl_univ K ψ⟩
  let f : compactCocycles K A (j + 2) →ₗ[K]
      CompactCohomology K (∅ : Set X) (j + 2) :=
    (compactClass K).comp (Submodule.inclusion hle)
  have hf : Surjective f := fun a => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hφ : coboundary K (j + 2) φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
    obtain ⟨θ, hθ⟩ := exists_cochain_of_subspace A (j + 1) φ.1 fun w _ =>
      LinearMap.congr_fun hφ w
    have hχ : φ.1 - coboundary K (j + 1) θ ∈ compactCocycles K A (j + 2) := by
      have hvan : ∀ c ∈ supportedIn K A (j + 2),
          (φ.1 - coboundary K (j + 1) θ) c = 0 := fun c hc =>
        sub_eq_zero.2 (hθ c hc).symm
      refine ⟨⟨hvan, univ, isCompact_univ, LefschetzDuality.vanishes_compl_univ K _⟩,
        LinearMap.mem_ker.2 ?_⟩
      rw [map_sub, hφ, zero_sub, neg_eq_zero]
      exact LinearMap.ext fun w =>
        (congrArg θ (boundary_boundary K (j + 1) w)).trans θ.map_zero
    refine ⟨⟨_, hχ⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change φ.1 - coboundary K (j + 1) θ - φ.1 ∈
      (compactCochains K (∅ : Set X) (j + 1)).map (coboundary K (j + 1))
    refine ⟨-θ, by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, ?_⟩
    rw [map_neg]
    abel
  have hker : LinearMap.ker f = (compactCoboundaries K A (j + 2)).comap
      (compactCocycles K A (j + 2)).subtype := by
    refine le_antisymm (fun φ hφ => ?_) fun φ hφ => ?_
    · have h1 := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hφ)
      change φ.1 ∈ (compactCochains K (∅ : Set X) (j + 1)).map
        (coboundary K (j + 1)) at h1
      obtain ⟨ψ, -, hψ⟩ := h1
      obtain ⟨θ, hθ⟩ := exists_cochain_of_subspace A j ψ fun w hw =>
        (LinearMap.congr_fun hψ w).trans (φ.2.1.1 w hw)
      change φ.1 ∈ (compactCochains K A (j + 1)).map (coboundary K (j + 1))
      refine ⟨ψ - coboundary K j θ, hA _ fun c hc => sub_eq_zero.2 (hθ c hc).symm, ?_⟩
      rw [map_sub, hψ, sub_eq_self]
      exact LinearMap.ext fun w =>
        (congrArg θ (boundary_boundary K j w)).trans θ.map_zero
    · change φ.1 ∈ (compactCochains K A (j + 1)).map (coboundary K (j + 1)) at hφ
      obtain ⟨ψ, -, hψ⟩ := hφ
      refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      change φ.1 ∈ (compactCochains K (∅ : Set X) (j + 1)).map
        (coboundary K (j + 1))
      exact ⟨ψ, by rw [EvenSurgery.compactCochains_empty]; exact Submodule.mem_top, hψ⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hf)⟩

theorem finrank_homology_filling {m : ℕ} (M : OrientedHomotopySphere.{u} (2 * (m + 2)))
    (V : Filling (m + 2) M.toCompactManifold) (h : IsConnectedBelow (m + 2) V.total)
    [Finite V.homology] :
    Module.Finite (ZMod 2) (Homology (ZMod 2) V.total (m + 2)) ∧
      Module.Finite (ZMod 2) (Homology (ZMod 2) V.total (m + 2 + 1)) ∧
      finrank (ZMod 2) (Homology (ZMod 2) V.total (m + 2 + 1)) =
        finrank (ZMod 2) (Homology (ZMod 2) V.total (m + 2)) := by
  have := h.1
  have : SimplyConnectedSpace V.total :=
    EvenSurgery.simplyConnectedSpace_of_subsingleton_pi (h.2 1 one_pos (by omega))
  have := pathConnectedSpace_homotopySphere (by omega) M
  have : Nonempty M.toCompactManifold := inferInstanceAs (Nonempty M.space)
  let β := V.boundary
  have hβ : Continuous β.toFun := β.isSmoothEmbedding.isEmbedding.continuous
  let A : Set V.total := range β.toFun
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range (X := M.space) hβ)
  have hlow (i : ℕ) (h0 : 0 < i) (hi : i < m + 2) : Subsingleton (Homology ℤ V.total i) := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact EvenSurgery.subsingleton_homology_of_homotopyGroup (m + 2) h.2 j hi
  have hA (i : ℕ) (h0 : 0 < i) (hi : i < 2 * (m + 2)) : Subsingleton (Homology ℤ A i) := by
    have := EvenSurgery.subsingleton_homology_of_homotopySphere M h0 hi
    let e : M.space ≃ₜ A := β.isSmoothEmbedding.isEmbedding.toHomeomorph
    have hinj := injective_of_retraction (e.symm : C(A, M.space)) (e : C(M.space, A))
      (by
        rw [show (e : C(M.space, A)).comp (e.symm : C(A, M.space)) = ContinuousMap.id _ from
          ContinuousMap.ext e.apply_symm_apply]) i
    exact ⟨fun a b => hinj (Subsingleton.elim (α := Homology ℤ M.space i) _ _)⟩
  have hA1 : Subsingleton (Homology (ZMod 2) A (m + 1)) :=
    subsingleton_homology_two (2 * (m + 2)) hA (m + 1) (by omega) (by omega)
  have hA2 : Subsingleton (Homology (ZMod 2) A (m + 2)) :=
    subsingleton_homology_two (2 * (m + 2)) hA (m + 2) (by omega) (by omega)
  have : Finite (integralHomology (TopCat.of V.total) (m + 1 + 1)) := ‹Finite V.homology›
  have hfin : Module.Finite (ZMod 2) (Homology (ZMod 2) V.total (m + 2)) :=
    (card_quotient_doubles_eq_two_pow (X := V.total) (m + 1)
      (hlow (m + 1) (by omega) (by omega))).1
  have hcol := LefschetzDuality.isCollaredManifold_range_boundaryParametrization β
  obtain ⟨z, hz⟩ : ∃ z : Chains ℤ V.total (2 * (m + 2) + 1),
      LefschetzDuality.IsFundamentalChain A (2 * (m + 2)) z :=
    EvenSurgery.exists_relativeFundamentalChain (n := 2 * m + 3) β
  obtain ⟨D, -⟩ := LefschetzDuality.exists_lefschetzDuality_relative (ZMod 2) hcol hz
    (m + 2 + 1) (m + 2) (by omega)
  obtain ⟨F⟩ := nonempty_compactCohomology_relative_equiv (K := ZMod 2) A m
  obtain ⟨K, -⟩ := EvenSurgery.exists_kroneckerEquiv (R := ZMod 2) (X := V.total) (m + 1)
    inferInstance (subsingleton_homology_two (m + 2) hlow)
  let G := D.symm.trans (F.trans K)
  exact ⟨hfin, Module.Finite.equiv G.symm, G.finrank_eq.trans Subspace.dual_finrank_eq⟩

end Novikov.HomotopySphere.OddSurgery.Parity
