module

public import Novikov.StableHomeomorphism.End.Cut.Defs
public import Novikov.LefschetzDuality.Statements
public import Novikov.LefschetzDuality.Orientation
public import Novikov.LefschetzDuality.Relative

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision
open Novikov.SmoothCobordism Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.EndCollar

universe u

@[instance_reducible]
def chartedSpaceOfHomeomorph {d : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℝ) Y] (e : X ≃ₜ Y) : ChartedSpace (Fin d → ℝ) X :=
  letI := e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  ChartedSpace.comp (Fin d → ℝ) Y X

theorem nonempty_orientationFamily {d : ℕ} {W : Type u} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (Fin d → ℝ) W] {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (h : W ≃ₜ Y) : Nonempty (OrientationFamily W d) := by
  have : T2Space Y := h.t2Space
  let := chartedSpaceOfHomeomorph (d := d) h.symm
  obtain ⟨o, ho⟩ := exists_isGeneratorSystem (d := d) (M := Y)
  let := trivialDeck Y
  have : ContinuousConstSMul PUnit.{1} Y := ⟨fun _ => continuous_id⟩
  obtain ⟨μ⟩ := exists_orientationFamily_quotient (trivialDeck_covering Y) ho
    fun _ x => mapClass_id (fun _ h => h) (o x)
  let j : C(Y, W) := ⟨h.symm, h.symm.continuous⟩
  have hj : IsOpenEmbedding j := h.symm.isOpenEmbedding
  have hm (K : Set W) : MapsTo j (h '' K)ᶜ Kᶜ := fun y hy hK =>
    hy ⟨h.symm y, hK, h.apply_symm_apply y⟩
  refine ⟨⟨fun K hK => push ℤ j d (μ.chain (h '' K) (hK.image h.continuous)),
    fun K hK => (Relative.inducedMap ℤ _ _ j (hm K)).maps_cycles (μ.relative _ _),
    fun K L hK hL hKL => ?_, fun K hK x hx => ?_⟩⟩
  · obtain ⟨_, ⟨w, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp
      (μ.sub_mem (h '' K) (h '' L) (hK.image h.continuous) (hL.image h.continuous)
        (image_mono hKL))
    rw [← map_sub, ← he, map_add, push_boundary]
    exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right (push_supportedIn ℤ j (hm K) d hs))
  · have hg := μ.isLocalGenerator (h '' K) (hK.image h.continuous) (h x) (mem_image_of_mem h hx)
    have e := (localGenerator_push hj hg.choose).1 hg
    rwa [show j (h x) = x from h.symm_apply_apply x] at e

theorem exists_boundary_add_of_boundary_mem {X : Type*} [TopologicalSpace X] {P Q : Set X} {n : ℕ}
    (k : ℕ) {c : Chains ℤ X (n + 1)}
    (hc : boundary ℤ n c ∈ supportedIn ℤ P n ⊔ supportedIn ℤ Q n) :
    c - iterate ℤ k (n + 1) c ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
      (supportedIn ℤ P (n + 1) ⊔ supportedIn ℤ Q (n + 1)) := by
  induction k with
  | zero => rw [BarycentricSubdivision.iterate_zero, sub_self]; exact Submodule.zero_mem _
  | succ k ih =>
    have hs : iterate ℤ k (n + 1) c - subdivide ℤ (n + 1) (iterate ℤ k (n + 1) c) ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔
          (supportedIn ℤ P (n + 1) ⊔ supportedIn ℤ Q (n + 1)) := by
      rw [homotopy_succ, ← iterate_boundary]
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp (iterate_two_mono ℤ k hc)
      rw [← e, map_add]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
        (Submodule.mem_sup_right (add_mem
          (Submodule.mem_sup_left (homotopyOp_supported ℤ P n ha))
          (Submodule.mem_sup_right (homotopyOp_supported ℤ Q n hb))))
    have := add_mem ih hs
    rwa [sub_add_sub_cancel, ← BarycentricSubdivision.iterate_succ] at this

theorem exists_relative_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : C(X, Y)} (hj : IsOpenEmbedding j) {A : Set Y} (hA : IsOpen A)
    (hcover : range j ∪ A = univ) (n : ℕ) (z : Chains ℤ Y (n + 1))
    (hz : boundary ℤ n z ∈ supportedIn ℤ A n) :
    ∃ c : Chains ℤ X (n + 1), boundary ℤ n c ∈ supportedIn ℤ (j ⁻¹' A) n ∧
      push ℤ j (n + 1) c - z ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ A (n + 1) := by
  have hz' : (supportedComplex ℤ A).projection.f (n + 1) z ∈
      (Relative.complex ℤ A).cycles (n + 1) := (Subcomplex.projection_mem_cycles _).2 hz
  set ρ := Relative.inducedMap ℤ (j ⁻¹' A) A j (mapsTo_preimage j A) with hρ
  obtain ⟨a, ha⟩ := (Relative.excision ℤ j hA hj hcover (n + 1)).2
    ((Relative.complex ℤ A).cycleClass _ hz')
  obtain ⟨y, hy, rfl⟩ := (Relative.complex ℤ (j ⁻¹' A)).exists_representative (n + 1) a
  obtain ⟨c, rfl⟩ := (supportedComplex ℤ (j ⁻¹' A)).shortExact.surjective (n + 1) y
  refine ⟨c, (Subcomplex.projection_mem_cycles _).1 hy, ?_⟩
  have h := ((Relative.complex ℤ A).cycleClass_eq_iff (ρ.maps_cycles hy) hz').1
    ((ρ.homologyMap_cycleClass hy).symm.trans ha)
  have h' : (supportedComplex ℤ A).projection.f (n + 1) (push ℤ j (n + 1) c - z) ∈
      (Relative.complex ℤ A).boundaries (n + 1) :=
    (map_sub ((supportedComplex ℤ A).projection.f (n + 1)) _ _).symm ▸ h
  obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).1 h'
  exact Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, _, hw, add_sub_cancel _ _⟩

theorem nonempty_fundamentalFamily_of_retraction {dim : ℕ} {W : Type u} [TopologicalSpace W]
    [T2Space W] (ν : OrientationFamily W (dim + 1)) {Z : Set W} (hZ : IsClosed Z) {A : Set Z}
    {O : Set W} (hO : IsOpen O) (hsub : Z ⊆ O) (r : C(O, Z))
    (hrid : ∀ x : O, (x : W) ∈ Z → (r x : W) = x) (hrA : ∀ x : O, (x : W) ∉ Z → r x ∈ A)
    (hint : ∀ x : Z, x ∉ A → (x : W) ∈ interior Z) : Nonempty (FundamentalFamily A dim) := by
  let j : C(O, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : IsOpenEmbedding j := hO.isOpenEmbedding_subtypeVal
  let val : C(Z, W) := ⟨Subtype.val, continuous_subtype_val⟩
  let P : Set O := Subtype.val ⁻¹' Zᶜ
  have hP : IsOpen P := hZ.isOpen_compl.preimage continuous_subtype_val
  let Q (K : Set Z) : Set O := r ⁻¹' Kᶜ
  have hQ (K : Set Z) (hK : IsCompact K) : IsOpen (Q K) :=
    hK.isClosed.isOpen_compl.preimage r.continuous
  have key (K : Set Z) (hK : IsCompact K) : ∃ d : Chains ℤ O (dim + 1),
      boundary ℤ dim d ∈ supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim ∧
        push ℤ j (dim + 1) d - ν.chain (val '' K) (hK.image val.continuous) ∈
          LinearMap.range (boundary ℤ (dim + 1)) ⊔ supportedIn ℤ (val '' K)ᶜ (dim + 1) := by
    have hK' : IsCompact (val '' K) := hK.image val.continuous
    obtain ⟨d, hd, hdz⟩ := exists_relative_lift hj hK'.isClosed.isOpen_compl
      (eq_univ_of_forall fun x => by
        by_cases h : x ∈ val '' K
        · obtain ⟨y, -, rfl⟩ := h
          exact Or.inl ⟨⟨y.1, hsub y.2⟩, rfl⟩
        · exact Or.inr h) dim (ν.chain (val '' K) hK')
      ((Subcomplex.projection_mem_cycles _).1 (ν.relative _ hK'))
    have hcov : j ⁻¹' (val '' K)ᶜ ⊆ P ∪ Q K := fun x hx => by
      by_cases h : (x : W) ∈ Z
      · refine Or.inr fun hr => hx ⟨r x, hr, hrid x h⟩
      · exact Or.inl h
    obtain ⟨k, hk⟩ := eventually_iterate_two ℤ hP (hQ K hK)
      (supportedComplex_mono hcov dim hd)
    refine ⟨iterate ℤ k (dim + 1) d, by rwa [← iterate_boundary], ?_⟩
    have hrel : (supportedComplex ℤ (j ⁻¹' (val '' K)ᶜ)).projection.f (dim + 1) d ∈
        (Relative.complex ℤ (j ⁻¹' (val '' K)ᶜ)).cycles (dim + 1) :=
      (Subcomplex.projection_mem_cycles _).2 hd
    obtain ⟨_, ⟨w, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.mp (iterate_homotopic ℤ k hrel)
    have h1 : push ℤ j (dim + 1) d - push ℤ j (dim + 1) (iterate ℤ k (dim + 1) d) ∈
        LinearMap.range (boundary ℤ (dim + 1)) ⊔ supportedIn ℤ (val '' K)ᶜ (dim + 1) := by
      rw [← map_sub, ← e, map_add, push_boundary]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
        (Submodule.mem_sup_right (push_supportedIn ℤ j (mapsTo_preimage j _) _ hs))
    have h2 := sub_mem hdz h1
    rwa [sub_sub_sub_cancel_left] at h2
  choose d hd hdz using key
  have hrP : MapsTo r P A := fun x hx => hrA x hx
  have hrQ (K : Set Z) : MapsTo r (Q K) Kᶜ := mapsTo_preimage _ _
  have hpush (K : Set Z) (n : ℕ) {a : Chains ℤ O n}
      (ha : a ∈ supportedIn ℤ P n ⊔ supportedIn ℤ (Q K) n) :
      push ℤ r n a ∈ supportedIn ℤ A n ⊔ supportedIn ℤ Kᶜ n := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add]
    exact add_mem (Submodule.mem_sup_left (push_supportedIn ℤ r hrP n hx))
      (Submodule.mem_sup_right (push_supportedIn ℤ r (hrQ K) n hy))
  refine ⟨⟨fun K hK => push ℤ r (dim + 1) (d K hK), fun K hK => ?_, fun K L hK hL hKL => ?_,
    fun K hK x hx hxA => ?_⟩⟩
  · rw [← push_boundary]
    exact hpush K dim (hd K hK)
  · have hK' : IsCompact (val '' K) := hK.image val.continuous
    have hL' : IsCompact (val '' L) := hL.image val.continuous
    have hcompl : (val '' L)ᶜ ⊆ (val '' K)ᶜ := compl_subset_compl.mpr (image_mono hKL)
    have hW : push ℤ j (dim + 1) (d L hL - d K hK) ∈
        LinearMap.range (boundary ℤ (dim + 1)) ⊔ supportedIn ℤ (val '' K)ᶜ (dim + 1) := by
      have h1 := (sup_le_sup_left (supportedComplex_mono hcompl (dim + 1)) _ :
        LinearMap.range (boundary ℤ (dim + 1)) ⊔ supportedIn ℤ (val '' L)ᶜ (dim + 1) ≤
          LinearMap.range (boundary ℤ (dim + 1)) ⊔ supportedIn ℤ (val '' K)ᶜ (dim + 1)) (hdz L hL)
      have h2 := ν.sub_mem _ _ hK' hL' (image_mono hKL)
      have h3 := add_mem (sub_mem h1 (hdz K hK)) h2
      rw [map_sub]
      convert h3 using 1
      abel
    have hQL : Q L ⊆ Q K := preimage_mono (compl_subset_compl.mpr hKL)
    have hdL : boundary ℤ dim (d L hL) ∈
        supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim :=
      (sup_le_sup_left (supportedComplex_mono hQL dim) _ :
        supportedIn ℤ P dim ⊔ supportedIn ℤ (Q L) dim ≤
          supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim) (hd L hL)
    have hdd : boundary ℤ dim (d L hL - d K hK) ∈
        supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim := by
      rw [map_sub]
      exact sub_mem hdL (hd K hK)
    have hO' : d L hL - d K hK ∈ LinearMap.range (boundary ℤ (dim + 1)) ⊔
        supportedIn ℤ (P ∪ Q K) (dim + 1) := by
      have hrel : boundary ℤ dim (d L hL - d K hK) ∈
          supportedIn ℤ (j ⁻¹' (val '' K)ᶜ) dim := by
        have hPK : P ⊆ j ⁻¹' (val '' K)ᶜ := fun y hy ⟨z, _, hz⟩ =>
          hy ((show (z : W) = y.1 from hz) ▸ z.2)
        have hQK : Q K ⊆ j ⁻¹' (val '' K)ᶜ := fun y hy ⟨z, hzK, hz⟩ => by
          have hys : (y : W) ∈ Z := by
            change (z : W) = y at hz
            exact hz ▸ z.2
          have e : r y = z := Subtype.ext ((hrid y hys).trans hz.symm)
          exact hy (e ▸ hzK)
        exact (sup_le (supportedComplex_mono hPK dim) (supportedComplex_mono hQK dim) :
          supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim ≤
            supportedIn ℤ (j ⁻¹' (val '' K)ᶜ) dim) hdd
      have hcyc : (supportedComplex ℤ (j ⁻¹' (val '' K)ᶜ)).projection.f (dim + 1)
          (d L hL - d K hK) ∈ (Relative.complex ℤ (j ⁻¹' (val '' K)ᶜ)).cycles (dim + 1) :=
        (Subcomplex.projection_mem_cycles _).2 hrel
      set ρ := Relative.inducedMap ℤ (j ⁻¹' (val '' K)ᶜ) (val '' K)ᶜ j (mapsTo_preimage j _)
        with hρ
      have h0 : (Relative.complex ℤ (j ⁻¹' (val '' K)ᶜ)).cycleClass _ hcyc = 0 := by
        refine (Relative.excision ℤ j hK'.isClosed.isOpen_compl hj (eq_univ_of_forall fun y => by
          by_cases h : y ∈ val '' K
          · obtain ⟨z, -, rfl⟩ := h
            exact Or.inl ⟨⟨z.1, hsub z.2⟩, rfl⟩
          · exact Or.inr h) (dim + 1)).1 ?_
        rw [map_zero]
        refine (ρ.homologyMap_cycleClass hcyc).trans
          (((Relative.complex ℤ (val '' K)ᶜ).cycleClass_eq_zero_iff (ρ.maps_cycles hcyc)).2 ?_)
        obtain ⟨_, ⟨w, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.mp hW
        exact (Subcomplex.projection_mem_boundaries _).2
          ⟨w, show push ℤ j (dim + 1) (d L hL - d K hK) - boundary ℤ (dim + 1) w ∈ _ by
            rwa [← e, add_sub_cancel_left]⟩
      obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).1
        (((Relative.complex ℤ (j ⁻¹' (val '' K)ᶜ)).cycleClass_eq_zero_iff hcyc).1 h0)
      have hcov : j ⁻¹' (val '' K)ᶜ ⊆ P ∪ Q K := fun y hy => by
        by_cases h : (y : W) ∈ Z
        · exact Or.inr fun hr => hy ⟨r y, hr, hrid y h⟩
        · exact Or.inl h
      exact Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, _, supportedComplex_mono hcov (dim + 1) hw,
        add_sub_cancel _ _⟩
    obtain ⟨_, ⟨w, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.mp hO'
    obtain ⟨k, hk⟩ := eventually_iterate_two ℤ hP (hQ K hK) hs
    have hsb : boundary ℤ dim s ∈
        supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim := by
      have h1 : boundary ℤ dim s = boundary ℤ dim (d L hL - d K hK) := by
        rw [← e, map_add, show boundary ℤ dim (boundary ℤ (dim + 1) w) = 0 from
          (singularComplex ℤ O).d_sq dim w, zero_add]
      exact h1 ▸ hdd
    have hsum : d L hL - d K hK ∈ LinearMap.range (boundary ℤ (dim + 1)) ⊔
        (supportedIn ℤ P (dim + 1) ⊔ supportedIn ℤ (Q K) (dim + 1)) := by
      have h1 := add_mem (exists_boundary_add_of_boundary_mem k hsb)
        (Submodule.mem_sup_right (S := LinearMap.range (boundary ℤ (dim + 1))) hk)
      rw [sub_add_cancel] at h1
      rw [← e]
      exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _)) h1
    obtain ⟨_, ⟨w', rfl⟩, t, ht, e'⟩ := Submodule.mem_sup.mp hsum
    rw [← map_sub, ← e', map_add, push_boundary, sup_assoc]
    exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right (hpush K (dim + 1) ht))
  · have hK' : IsCompact (val '' K) := hK.image val.continuous
    set Ω : Set W := interior Z with hΩ
    have hxΩ : (x : W) ∈ Ω := hint x hxA
    let a : C(Ω, O) := ⟨fun y => ⟨y.1, hsub (interior_subset y.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
    have ha : IsOpenEmbedding a :=
      IsOpenEmbedding.of_comp a hj isOpen_interior.isOpenEmbedding_subtypeVal
    let b : C(Ω, Z) := ⟨fun y => ⟨y.1, interior_subset y.2⟩,
      continuous_subtype_val.subtype_mk _⟩
    have hb : IsOpenEmbedding b := by
      refine ⟨IsEmbedding.of_comp b.continuous continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
      have e : range b = Subtype.val ⁻¹' Ω :=
        Set.ext fun y => ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y.1, hy⟩, rfl⟩⟩
      rw [e]
      exact isOpen_interior.preimage continuous_subtype_val
    have hxO : (x : W) ∈ O := hsub x.2
    have hdK : boundary ℤ dim (d K hK) ∈ supportedIn ℤ ({⟨x.1, hxO⟩}ᶜ : Set O) dim := by
      have h1 : P ⊆ ({⟨x.1, hxO⟩}ᶜ : Set O) := fun y hy h => hy (by
        rw [mem_singleton_iff.mp h]
        exact x.2)
      have h2 : Q K ⊆ ({⟨x.1, hxO⟩}ᶜ : Set O) := fun y hy h => by
        have e : r y = x := by
          rw [mem_singleton_iff.mp h]
          exact Subtype.ext (hrid _ x.2)
        exact hy (e ▸ hx)
      exact (sup_le (supportedComplex_mono h1 dim) (supportedComplex_mono h2 dim) :
        supportedIn ℤ P dim ⊔ supportedIn ℤ (Q K) dim ≤
          supportedIn ℤ ({⟨x.1, hxO⟩}ᶜ : Set O) dim) (hd K hK)
    have hcover : range a ∪ ({⟨x.1, hxO⟩}ᶜ : Set O) = univ := by
      refine eq_univ_of_forall fun y => ?_
      by_cases h : y = ⟨x.1, hxO⟩
      · exact Or.inl ⟨⟨x.1, hxΩ⟩, h.symm⟩
      · exact Or.inr h
    obtain ⟨f, hf, hfd⟩ := exists_relative_lift ha isOpen_compl_singleton hcover dim
      (d K hK) hdK
    have hfW : push ℤ j (dim + 1) (push ℤ a (dim + 1) f) -
        ν.chain (val '' K) hK' ∈ LinearMap.range (boundary ℤ (dim + 1)) ⊔
          supportedIn ℤ ({(x : W)}ᶜ : Set W) (dim + 1) := by
      have hxK : (val '' K)ᶜ ⊆ ({(x : W)}ᶜ : Set W) :=
        compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_image_of_mem val hx))
      have h1 := (sup_le_sup_left (supportedComplex_mono hxK (dim + 1)) _ :
        LinearMap.range (boundary ℤ (dim + 1)) ⊔ supportedIn ℤ (val '' K)ᶜ (dim + 1) ≤
          LinearMap.range (boundary ℤ (dim + 1)) ⊔
            supportedIn ℤ ({(x : W)}ᶜ : Set W) (dim + 1)) (hdz K hK)
      have hjx : MapsTo j ({⟨x.1, hxO⟩}ᶜ : Set O) ({(x : W)}ᶜ : Set W) := fun y hy h =>
        hy (Subtype.ext h)
      have h2 : push ℤ j (dim + 1) (push ℤ a (dim + 1) f - d K hK) ∈
          LinearMap.range (boundary ℤ (dim + 1)) ⊔
            supportedIn ℤ ({(x : W)}ᶜ : Set W) (dim + 1) := by
        obtain ⟨_, ⟨w, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.mp hfd
        rw [← e, map_add, push_boundary]
        refine add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
          (Submodule.mem_sup_right (push_supportedIn ℤ j hjx _ hs))
      have h3 := add_mem h2 h1
      rwa [map_sub, sub_add_sub_cancel] at h3
    have hfc : (supportedComplex ℤ ({⟨x.1, hxΩ⟩}ᶜ : Set Ω)).projection.f (dim + 1) f ∈
        (Relative.complex ℤ ({⟨x.1, hxΩ⟩}ᶜ : Set Ω)).cycles (dim + 1) := by
      refine (Subcomplex.projection_mem_cycles _).2 (supportedComplex_mono ?_ dim hf)
      intro y hy h
      exact hy (mem_singleton_iff.mpr (by rw [mem_singleton_iff.mp h]; rfl))
    have hgen : IsLocalGenerator (dim + 1) (x : W) (push ℤ j (dim + 1) (push ℤ a (dim + 1) f)) :=
      localGenerator_congr hfW (ν.isLocalGenerator _ hK' _ (mem_image_of_mem val hx))
    have hja : push ℤ j (dim + 1) (push ℤ a (dim + 1) f) = push ℤ (j.comp a) (dim + 1) f :=
      push_comp ..
    have hΩgen : IsLocalGenerator (dim + 1) (⟨x.1, hxΩ⟩ : Ω) f :=
      (localGenerator_push (j := j.comp a) (hj.comp ha) hfc).2 (hja ▸ hgen)
    have hsidegen : IsLocalGenerator (dim + 1) x (push ℤ b (dim + 1) f) :=
      (localGenerator_push hb hfc).1 hΩgen
    refine localGenerator_congr ?_ hsidegen
    obtain ⟨_, ⟨w, rfl⟩, s, hs, e⟩ := Submodule.mem_sup.mp hfd
    have hrs : push ℤ r (dim + 1) s ∈ supportedIn ℤ ({x}ᶜ : Set Z) (dim + 1) := by
      have hrx : MapsTo r ({⟨x.1, hxO⟩}ᶜ : Set O) ({x}ᶜ : Set Z) := fun y hy h => by
        refine hy ?_
        have hys : (y : W) ∈ Z := by
          by_contra hn
          have h1 := hrA y hn
          rw [show r y = x from h] at h1
          exact hxA h1
        exact Subtype.ext ((hrid y hys).symm.trans (congrArg Subtype.val h))
      exact push_supportedIn ℤ r hrx _ hs
    have hrab : push ℤ r (dim + 1) (push ℤ a (dim + 1) f) = push ℤ b (dim + 1) f := by
      have h1 : r.comp a = b := ContinuousMap.ext fun y =>
        Subtype.ext (hrid _ (interior_subset y.2))
      rw [← h1]
      exact push_comp ..
    have h2 : push ℤ r (dim + 1) (d K hK) - push ℤ b (dim + 1) f =
        -(boundary ℤ (dim + 1) (push ℤ r (dim + 2) w) + push ℤ r (dim + 1) s) := by
      rw [← push_boundary, ← map_add, e, map_sub, hrab, neg_sub]
    rw [h2]
    exact neg_mem (add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right hrs))

namespace Cut

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]
  (c : Cut m W)

theorem exists_levelRetraction :
    ∃ (O : Set W) (r : C(O, c.side)), IsOpen O ∧ c.side ⊆ O ∧ range c.map ⊆ O ∧
      (∀ x : O, (x : W) ∈ c.side → (r x : W) = x) ∧
        ∀ x : O, (x : W) ∉ c.side → (r x : W) ∈ c.level := by
  classical
  set O : Set W := interior c.side ∪ range c.map with hO
  have hsub : c.side ⊆ O := fun x hx => by
    by_cases h : x ∈ interior c.side
    · exact Or.inl h
    · obtain ⟨s, rfl⟩ := c.mem_level hx h
      exact Or.inr (mem_range_self _)
  rcases isEmpty_or_nonempty c.S with hS | hS
  · have hu (x : O) : (x : W) ∈ c.side :=
      x.2.elim (fun h => interior_subset h) fun ⟨p, _⟩ => (hS.false p.1).elim
    exact ⟨O, ⟨fun x => ⟨x.1, hu x⟩, continuous_subtype_val.subtype_mk _⟩,
      isOpen_interior.union c.smooth.isOpenEmbedding.isOpen_range, hsub, subset_union_right,
      fun _ _ => rfl, fun x hx => (hx (hu x)).elim⟩
  have : Nonempty (c.S × ℝ) := ⟨(Classical.arbitrary c.S, 0)⟩
  set e := c.smooth.isOpenEmbedding.toOpenPartialHomeomorph c.map with he
  have hinv (p : c.S × ℝ) : e.symm (c.map p) = p :=
    c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_left_inv c.map
  set g : O → W := fun x => if x.1 ∈ c.side then x.1 else c.map ((e.symm x.1).1, 0) with hg
  have hrange (x : O) (hx : x.1 ∈ c.coside) : x.1 ∈ range c.map :=
    x.2.resolve_left hx
  have hmem (x : O) : g x ∈ c.side := by
    by_cases h : x.1 ∈ c.side
    · simpa only [hg, ite_eq_left h] using h
    · simp only [hg, ite_eq_right h]
      exact (c.mem_side _ 0).2 le_rfl
  have h1 : ContinuousOn g (Subtype.val ⁻¹' c.side) :=
    continuous_subtype_val.continuousOn.congr fun x hx => ite_eq_left hx
  have h2 : ContinuousOn g (Subtype.val ⁻¹' c.coside) := by
    have h3 : ContinuousOn (fun x : O => c.map ((e.symm x.1).1, 0))
        (Subtype.val ⁻¹' c.coside) :=
      c.continuous_level.comp_continuousOn (continuous_fst.comp_continuousOn
        (e.continuousOn_symm.comp continuous_subtype_val.continuousOn fun x hx => by
          rw [he, c.smooth.isOpenEmbedding.toOpenPartialHomeomorph_target]
          exact hrange x hx))
    refine h3.congr fun x hx => ?_
    by_cases h : x.1 ∈ c.side
    · obtain ⟨s, hs⟩ := c.mem_level h hx
      simp only [hg, ite_eq_left h]
      rw [← hs, hinv]
    · exact ite_eq_right h
  have hcont : Continuous g := by
    have hU : (univ : Set O) = Subtype.val ⁻¹' c.side ∪ Subtype.val ⁻¹' c.coside := by
      rw [← preimage_union, c.side_union_coside, preimage_univ]
    rw [← continuousOn_univ, hU]
    exact h1.union_of_isClosed h2 (c.isClosed.preimage continuous_subtype_val)
      (c.isClosed_coside.preimage continuous_subtype_val)
  refine ⟨O, ⟨fun x => ⟨g x, hmem x⟩, hcont.subtype_mk _⟩,
    isOpen_interior.union c.smooth.isOpenEmbedding.isOpen_range, hsub, subset_union_right,
    fun x hx => ite_eq_left hx, fun x hx => ?_⟩
  change g x ∈ c.level
  simp only [hg, ite_eq_right hx]
  exact mem_range_self _

theorem nonempty_fundamentalFamily_side [T2Space W] (ν : OrientationFamily W (m + 2)) :
    Nonempty (FundamentalFamily c.sideLevel (m + 1)) := by
  obtain ⟨O, r, hO, hsub, -, hrid, hrlevel⟩ := c.exists_levelRetraction
  exact nonempty_fundamentalFamily_of_retraction ν c.isClosed hO hsub r hrid
    (fun x hx => hrlevel x hx) fun x hx => by
      by_contra h
      exact hx (c.mem_level x.2 h)

theorem isCollaredManifold_sideLevel [T2Space W] : IsCollaredManifold (m + 1) c.sideLevel := by
  let e : c.S → c.sideLevel := fun s =>
    ⟨⟨c.map (s, 0), (c.mem_side s 0).2 le_rfl⟩, s, rfl⟩
  have he : IsHomeomorph e := by
    refine isHomeomorph_iff_continuous_bijective.2
      ⟨(c.continuous_level.subtype_mk _).subtype_mk _, fun s t h => ?_, fun a => ?_⟩
    · exact c.injective_level (congrArg (fun a : c.sideLevel => (a.1.1 : W)) h)
    · obtain ⟨s, hs⟩ := a.2
      exact ⟨s, Subtype.ext (Subtype.ext hs)⟩
  let eh : c.S ≃ₜ c.sideLevel := he.homeomorph e
  have heh (a : c.sideLevel) : c.map (eh.symm a, 0) = a.1.1 := by
    conv_rhs => rw [← eh.apply_symm_apply a]
    rfl
  have : CompactSpace c.sideLevel := eh.compactSpace
  have hcoll (p : c.sideLevel × I) : c.map (eh.symm p.1, (p.2 : ℝ)) ∈ c.side :=
    (c.mem_side _ _).2 p.2.2.1
  let col : c.sideLevel × I → c.side := fun p => ⟨c.map (eh.symm p.1, (p.2 : ℝ)), hcoll p⟩
  have hcol : Continuous col :=
    (c.smooth.isOpenEmbedding.continuous.comp ((eh.symm.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have hinj : Injective col := fun p q h => by
    have h1 := c.smooth.isOpenEmbedding.injective (congrArg Subtype.val h)
    exact Prod.ext (eh.symm.injective (congrArg Prod.fst h1))
      (Subtype.ext (congrArg Prod.snd h1))
  refine ⟨⟨col, hcol.isClosedEmbedding hinj, fun a => Subtype.ext (heh a), ?_⟩, ?_, ?_⟩
  · have e1 : col '' {p | (p.2 : ℝ) < 1} =
        Subtype.val ⁻¹' (c.map '' (univ ×ˢ Ioo (-1) 1)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(eh.symm p.1, p.2), ⟨mem_univ _, (by norm_num : (-1 : ℝ) < 0).trans_le p.2.2.1, hp⟩,
          rfl⟩
      · rintro ⟨⟨s, t⟩, ⟨-, -, ht⟩, h⟩
        have h0 : 0 ≤ t := (c.mem_side s t).1 (h ▸ y.2)
        refine ⟨(eh s, ⟨t, h0, ht.le⟩), ht, Subtype.ext ?_⟩
        change c.map (eh.symm (eh s), t) = y.1
        rw [eh.symm_apply_apply, h]
    rw [e1]
    exact (c.smooth.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage
      continuous_subtype_val
  · let U : TopologicalSpace.Opens W := ⟨interior c.side, isOpen_interior⟩
    have hU (x : (c.sideLevelᶜ : Set c.side)) : (x.1.1 : W) ∈ U := by
      by_contra h
      exact x.2 (c.mem_level x.1.2 h)
    have hL (y : U) : (⟨y.1, interior_subset y.2⟩ : c.side) ∈ (c.sideLevelᶜ : Set c.side) := by
      rintro ⟨s, hs⟩
      have h1 : c.map (s, 0) ∈ interior c.side := by
        change c.map (s, 0) = y.1 at hs
        exact hs ▸ y.2
      exact lt_irrefl (0 : ℝ) ((c.mem_interior_side s 0).1 h1)
    let φ : (c.sideLevelᶜ : Set c.side) ≃ₜ U :=
      { toFun := fun x => ⟨x.1.1, hU x⟩
        invFun := fun y => ⟨⟨y.1, interior_subset y.2⟩, hL y⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact ⟨chartedSpaceOfHomeomorph φ⟩
  · exact ⟨chartedSpaceOfHomeomorph eh.symm⟩

end Cut

end Novikov.EndCollar
