module

public import Novikov.LefschetzDuality.RelativeDuality
public import Novikov.CollarSign

@[expose] public section

noncomputable section

open Set Function Topology Metric unitInterval OAI.Topology.SingularHomology
open OAI.Topology.SingularHomology.Chains OAI.Topology.SingularHomology.BarycentricSubdivision
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.LefschetzDuality

universe u v w

set_option maxSynthPendingDepth 3

section Model

variable (n : ℕ)

def modelBoundary : C(Fin n → ℝ, NNReal × (Fin n → ℝ)) :=
  ⟨fun u => (0, u), Continuous.prodMk continuous_const continuous_id⟩

def modelSegment : Set (NNReal × (Fin n → ℝ)) := {p | p.2 = 0 ∧ p.1 ≤ 1 / 4}

def modelFold : C(Fin (n + 1) → ℝ, NNReal × (Fin n → ℝ)) :=
  halfCoordinates (ContinuousMap.id (NNReal × (Fin n → ℝ)))

def modelSink : C(I × (NNReal × (Fin n → ℝ)), NNReal × (Fin n → ℝ)) :=
  ⟨fun p => (p.2.1 + Real.toNNReal p.1 * (1 / 2 - p.2.1), p.2.2),
    Continuous.prodMk ((continuous_fst.comp continuous_snd).add
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_const.sub (continuous_fst.comp continuous_snd))))
      (continuous_snd.comp continuous_snd)⟩

lemma prism_generator_point {m : ℕ} (hm : m = n + 1) :
    ∀ d : Chains ℤ (NNReal × (Fin n → ℝ)) m,
      IsRelCycle ℤ (modelSegment n)ᶜ m d →
        d ∈ LinearMap.range (boundary ℤ m) ⊔ supportedIn ℤ (modelSegment n)ᶜ m := by
  intro d hd
  let T : ContinuousMap.Homotopy (ContinuousMap.id (NNReal × (Fin n → ℝ)))
      ((modelSink n).comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))) :=
    { toContinuousMap := modelSink n
      map_zero_left := fun p => by
        change (p.1 + Real.toNNReal ((0 : I) : ℝ) * (1 / 2 - p.1), p.2) = p
        rw [Set.Icc.coe_zero, Real.toNNReal_zero, zero_mul, add_zero]
      map_one_left := fun _ => rfl }
  have hT : ∀ t, ∀ p ∈ (modelSegment n)ᶜ, T (t, p) ∈ (modelSegment n)ᶜ := by
    intro t p hp h
    refine hp ⟨h.1, le_trans ?_ h.2⟩
    exact le_add_of_nonneg_right zero_le
  have h1 := push_sub_mem ℤ T m (S := (modelSegment n)ᶜ) (S₀ := (modelSegment n)ᶜ) hT d
    (fun k e => by
      subst e
      exact hd)
  rw [push_id] at h1
  have h2 : push ℤ ((modelSink n).comp ((ContinuousMap.const _ (1 : I)).prodMk
      (ContinuousMap.id _))) m d ∈ supportedIn ℤ (modelSegment n)ᶜ m := by
    refine push_supportedIn ℤ _ (A := univ) (fun p _ => ?_) m (mem_supportedIn_univ d)
    rintro ⟨-, h⟩
    change p.1 + Real.toNNReal ((1 : I) : ℝ) * (1 / 2 - p.1) ≤ 1 / 4 at h
    rw [Set.Icc.coe_one, Real.toNNReal_one, one_mul, add_tsub_eq_max] at h
    have : (1 / 2 : NNReal) ≤ 1 / 4 := le_trans (le_max_right _ _) h
    rw [← NNReal.coe_le_coe] at this
    norm_num at this
  have := add_mem h1 (Submodule.mem_sup_right (S := LinearMap.range (boundary ℤ m)) h2)
  rwa [sub_add_cancel] at this

lemma model_prism_generator :
    IsLocalGenerator (n + 1) ((1 / 4 : NNReal), (0 : Fin n → ℝ))
      (push ℤ (modelFold n) (n + 1) (prismOperator (modelHomotopy n) n (modelChain n))) := by
  set P := prismOperator (modelHomotopy n) n (modelChain n) with hP
  have hPc : (supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).projection.f (n + 1) P ∈
      (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycles (n + 1) :=
    (Subcomplex.projection_mem_cycles _).mpr (modelPrism_boundary_mem n)
  have hPg : IsLocalGenerator (n + 1) (0 : Fin (n + 1) → ℝ) P := by
    have hc : (Relative.complex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).cycleClass _ hPc =
        modelClass n := rfl
    have hu := Int.isUnit_mul_self (isUnit_collarSign n)
    refine ⟨hPc, (RealLocalHomology.Cycles.topEquiv (n + 1)).trans
      (LinearEquiv.smulOfUnit (isUnit_collarSign n).unit), ?_⟩
    rw [hc]
    change collarSign n * collarSign n = 1
    exact hu
  set B : Set (Fin (n + 1) → ℝ) := ball 0 (1 / 8) with hB
  have hBo : IsOpen B := isOpen_ball
  let jB : C(B, Fin (n + 1) → ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hjB : IsOpenEmbedding jB := hBo.isOpenEmbedding_subtypeVal
  have hcov : B ∪ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = 0
    · exact Or.inl (hy ▸ mem_ball_self (by norm_num))
    · exact Or.inr hy
  obtain ⟨k, hk⟩ := eventually_iterate_two ℤ (n := n + 1) (c := P) hBo isOpen_compl_singleton
    (by rw [hcov]; exact mem_supportedIn_univ _)
  obtain ⟨a, ha, s, hs, has⟩ := Submodule.mem_sup.mp hk
  have ha' : a ∈ (supportedIn ℤ (univ : Set B) (n + 1)).map (push ℤ jB (n + 1)) := by
    rw [map_supportedIn ℤ jB IsInducing.subtypeVal, image_univ,
      show range jB = B from Subtype.range_val]
    exact ha
  obtain ⟨w, -, hw⟩ := ha'
  have h1 := iterate_homotopic ℤ k hPc
  obtain ⟨d, ⟨y, rfl⟩, t, ht, hdt⟩ := Submodule.mem_sup.mp h1
  have hsplit : P = push ℤ jB (n + 1) w + (boundary ℤ (n + 1) y + (t + s)) := by
    rw [hw]
    have e1 : P = iterate ℤ k (n + 1) P + (boundary ℤ (n + 1) y + t) := by
      rw [hdt, add_sub_cancel]
    conv_lhs => rw [e1]
    rw [← has]
    abel
  have hts : t + s ∈ supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) (n + 1) := add_mem ht hs
  have hwP : push ℤ jB (n + 1) w - P ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
      supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) (n + 1) := by
    have e : push ℤ jB (n + 1) w - P = boundary ℤ (n + 1) (-y) + -(t + s) := by
      rw [map_neg]
      conv_lhs => rw [hsplit]
      abel
    rw [e]
    exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_right (neg_mem hts))
  have h2 := localGenerator_congr hwP hPg
  have hb : boundary ℤ n (push ℤ jB (n + 1) w) ∈
      supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) n := by
    have e : push ℤ jB (n + 1) w = P - boundary ℤ (n + 1) y - (t + s) := by
      conv_rhs => rw [hsplit]
      abel
    rw [e, map_sub, map_sub,
      show boundary ℤ n (boundary ℤ (n + 1) y) = 0 from
        (singularComplex ℤ (Fin (n + 1) → ℝ)).d_sq n y, sub_zero]
    exact sub_mem (modelPrism_boundary_mem n)
      ((supportedComplex ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ))).d_mem hts)
  set b₀ : B := ⟨0, mem_ball_self (by norm_num)⟩ with hb₀
  have hwc : (supportedComplex ℤ ({b₀}ᶜ : Set B)).projection.f (n + 1) w ∈
      (Relative.complex ℤ ({b₀}ᶜ : Set B)).cycles (n + 1) := by
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    have h : boundary ℤ n w ∈ supportedIn ℤ (jB ⁻¹' {0}ᶜ) n :=
      supportedIn_preimage ℤ jB IsEmbedding.subtypeVal _ (by rw [push_boundary]; exact hb)
    have e : jB ⁻¹' ({0}ᶜ : Set (Fin (n + 1) → ℝ)) = ({b₀}ᶜ : Set B) := by
      ext z
      exact ⟨fun hz h => hz (congrArg Subtype.val h), fun hz h => hz (Subtype.ext h)⟩
    rwa [e] at h
  have h3 : IsLocalGenerator (n + 1) b₀ w := (localGenerator_push hjB hwc).mpr h2
  let eB : C(B, NNReal × (Fin n → ℝ)) := (modelFold n).comp jB
  have hcoord : ∀ z : B, ((eB z).1 : ℝ) = z.1 0 + 1 / 4 := by
    intro z
    have h := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm z.1 0).trans (mem_ball_zero_iff.mp z.2).le))).1
    change ((Real.toNNReal (z.1 0 + 1 / 4)) : ℝ) = _
    exact Real.coe_toNNReal _ (by linarith)
  have heB : IsOpenEmbedding eB := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap eB.continuous (fun z z' h => ?_)
      (fun W hW => ?_)
    · refine Subtype.ext (funext fun i => ?_)
      induction i using Fin.cases with
      | zero =>
        have := congrArg (fun p : NNReal × (Fin n → ℝ) => (p.1 : ℝ)) h
        simp only [hcoord] at this
        linarith
      | succ i => exact congrFun (congrArg Prod.snd h) i
    · have hW' : IsOpen (jB '' W) := hjB.isOpenMap W hW
      let g : NNReal × (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun p =>
        Fin.cons ((p.1 : ℝ) - 1 / 4) p.2
      have hg : Continuous g := Continuous.finCons
        ((NNReal.continuous_coe.comp continuous_fst).sub continuous_const) continuous_snd
      have e : eB '' W = g ⁻¹' (jB '' W) := by
        ext p
        constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨z, hz, ?_⟩
          change z.1 = Fin.cons (((eB z).1 : ℝ) - 1 / 4) (Fin.tail z.1)
          rw [hcoord, add_sub_cancel_right, Fin.cons_self_tail]
        · rintro ⟨z, hz, hzp⟩
          refine ⟨z, hz, Prod.ext (NNReal.coe_injective ?_) ?_⟩
          · rw [hcoord]
            have := congrFun hzp 0
            change z.1 0 = (p.1 : ℝ) - 1 / 4 at this
            linarith
          · funext i
            have := congrFun hzp i.succ
            exact this
      rw [e]
      exact hW'.preimage hg
  have h4 := (localGenerator_push heB hwc).mp h3
  have e0 : eB b₀ = ((1 / 4 : NNReal), (0 : Fin n → ℝ)) := by
    refine Prod.ext (NNReal.coe_injective ?_) rfl
    rw [hcoord]
    change (0 : ℝ) + 1 / 4 = ((1 / 4 : NNReal) : ℝ)
    rw [zero_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [e0] at h4
  refine localGenerator_congr ?_ h4
  have hm : MapsTo (modelFold n) ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ) := by
    have := halfCoordinates_mapsTo (ContinuousMap.id (NNReal × (Fin n → ℝ))) injective_id
    exact this
  have e : push ℤ (modelFold n) (n + 1) P - push ℤ eB (n + 1) w =
      boundary ℤ (n + 1) (push ℤ (modelFold n) (n + 2) y) +
        push ℤ (modelFold n) (n + 1) (t + s) := by
    conv_lhs => arg 1; rw [hsplit]
    rw [map_add, push_comp, map_add, push_boundary, add_sub_cancel_left]
  rw [e]
  exact add_mem (Submodule.mem_sup_left (LinearMap.mem_range_self _ _))
    (Submodule.mem_sup_right (push_supportedIn ℤ _ hm _ hts))

theorem model_boundary (d : Chains ℤ (NNReal × (Fin n → ℝ)) (n + 1))
    (m : Chains ℤ (Fin n → ℝ) n)
    (h : boundary ℤ n d - push ℤ (modelBoundary n) n m ∈ supportedIn ℤ (modelSegment n)ᶜ n)
    (hd : IsLocalGenerator (n + 1) ((1 / 4 : NNReal), (0 : Fin n → ℝ)) d) :
    IsLocalGenerator n (0 : Fin n → ℝ) m := by
  set S := modelSegment n with hS
  set ρ := modelFold n with hρ
  set z := modelChain n with hz
  set c₀ := push ℤ ρ (n + 1) (prismOperator (modelHomotopy n) n z) with hc₀
  have hρf : ρ.comp (modelLevel n (-(1 / 4))) = modelBoundary n := by
    refine ContinuousMap.ext fun u => Prod.ext ?_ rfl
    change Real.toNNReal (-(1 / 4) + 1 / 4) = 0
    rw [neg_add_cancel, Real.toNNReal_zero]
  have hρg : ∀ u, (ρ.comp (modelLevel n (1 / 4))) u ∈ Sᶜ := by
    rintro u ⟨-, h'⟩
    change Real.toNNReal (1 / 4 + 1 / 4) ≤ 1 / 4 at h'
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by norm_num), NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat] at h'
    norm_num at h'
  have hA : boundary ℤ n c₀ - push ℤ (modelBoundary n) n z ∈ supportedIn ℤ Sᶜ n := by
    have hg : push ℤ ρ n (push ℤ (modelLevel n (1 / 4)) n z) ∈ supportedIn ℤ Sᶜ n := by
      rw [push_comp]
      exact push_supportedIn ℤ _ (A := univ) (fun u _ => hρg u) n (mem_supportedIn_univ z)
    have hf : push ℤ ρ n (push ℤ (modelLevel n (-(1 / 4))) n z) =
        push ℤ (modelBoundary n) n z := by
      rw [push_comp, hρf]
    have hzc := modelChain_cycle n
    rw [← hz] at hzc
    have key : ∀ (m : ℕ) (z : Chains ℤ (Fin m → ℝ) m),
        (∀ (k : ℕ) (e : m = k + 1), boundary ℤ k (e ▸ z) ∈ supportedIn ℤ ({0}ᶜ : Set (Fin m → ℝ)) k) →
        boundary ℤ m (push ℤ (modelFold m) (m + 1) (prismOperator (modelHomotopy m) m z)) -
          (push ℤ (modelFold m) m (push ℤ (modelLevel m (-(1 / 4))) m z) -
            push ℤ (modelFold m) m (push ℤ (modelLevel m (1 / 4)) m z)) ∈
          supportedIn ℤ (modelSegment m)ᶜ m := by
      intro m z hzb
      cases m with
      | zero =>
        have h0 := prismOp_zero ℤ (modelHomotopy 0) z
        rw [← push_boundary]
        change push ℤ (modelFold 0) 0 (boundary ℤ 0 (prismOp ℤ (modelHomotopy 0) 0 z)) - _ ∈ _
        rw [← h0, map_sub, sub_self]
        exact Submodule.zero_mem _
      | succ k =>
        have h0 := prismHomotopy_boundary (modelHomotopy (k + 1)) k z
        rw [← push_boundary]
        have e : boundary ℤ (k + 1) (prismOperator (modelHomotopy (k + 1)) (k + 1) z) =
            push ℤ (modelLevel (k + 1) (-(1 / 4))) (k + 1) z -
              push ℤ (modelLevel (k + 1) (1 / 4)) (k + 1) z -
              prismOperator (modelHomotopy (k + 1)) k (boundary ℤ k z) :=
          eq_sub_of_add_eq h0
        rw [e, map_sub, map_sub, sub_sub_cancel_left]
        have hm : ∀ (t : I), ∀ u ∈ ({0}ᶜ : Set (Fin (k + 1) → ℝ)),
            modelHomotopy (k + 1) (t, u) ∈ modelFold (k + 1) ⁻¹' (modelSegment (k + 1))ᶜ := by
          intro t u hu h'
          refine hu (funext fun i => ?_)
          exact congrFun h'.1 i
        exact neg_mem (push_supportedIn ℤ _
          (A := modelFold (k + 1) ⁻¹' (modelSegment (k + 1))ᶜ) (fun _ hx => hx) _
          (prismHomotopy_supportedIn (modelHomotopy (k + 1)) {0}ᶜ _ hm k _ (hzb k rfl)))
    have hzb : ∀ (k : ℕ) (e : n = k + 1), boundary ℤ k (e ▸ z) ∈
        supportedIn ℤ ({0}ᶜ : Set (Fin n → ℝ)) k := by
      intro k e
      subst e
      exact (Subcomplex.projection_mem_cycles _).mp hzc
    have h1 := key n z hzb
    rw [← hρ, ← hc₀, hf] at h1
    have := sub_mem h1 hg
    rwa [sub_sub, sub_add_cancel] at this
  have hβ : boundary ℤ n d - push ℤ (modelBoundary n) n m ∈ supportedIn ℤ Sᶜ n := h
  have hι : IsEmbedding (modelBoundary n) :=
    IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ => rfl) continuous_snd
      (modelBoundary n).continuous
  have hpre : modelBoundary n ⁻¹' Sᶜ = ({0}ᶜ : Set (Fin n → ℝ)) := by
    ext u
    exact ⟨fun h1 h2 => h1 ⟨h2, zero_le⟩, fun h1 h2 => h1 h2.1⟩
  have hmc : (supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n m ∈
      (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycles n := by
    have key : ∀ (k : ℕ) (d : Chains ℤ (NNReal × (Fin n → ℝ)) (k + 1))
        (m : Chains ℤ (Fin n → ℝ) k),
        boundary ℤ k d - push ℤ (modelBoundary n) k m ∈ supportedIn ℤ Sᶜ k →
        (supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f k m ∈
          (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycles k := by
      intro k d m h
      cases k with
      | zero => exact Complex.mem_cycles_zero _ _
      | succ k =>
        refine (Subcomplex.projection_mem_cycles _).mpr ?_
        change boundary ℤ k m ∈ supportedIn ℤ ({0}ᶜ : Set (Fin n → ℝ)) k
        rw [← hpre]
        refine supportedIn_preimage ℤ _ hι _ ?_
        rw [push_boundary]
        have e : push ℤ (modelBoundary n) (k + 1) m = boundary ℤ (k + 1) d -
            (boundary ℤ (k + 1) d - push ℤ (modelBoundary n) (k + 1) m) := by
          rw [sub_sub_cancel]
        rw [e, map_sub, show boundary ℤ k (boundary ℤ (k + 1) d) = 0 from
          (singularComplex ℤ (NNReal × (Fin n → ℝ))).d_sq k d, zero_sub]
        exact neg_mem ((supportedComplex ℤ Sᶜ).d_mem h)
    exact key n d m h
  set cm := (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ hmc with hcm
  set k' : ℤ := RealLocalHomology.Cycles.topEquiv n cm with hk'
  have hzc := modelChain_cycle n
  rw [← hz] at hzc
  have hzcl : (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ hzc =
      localStandardClass n := modelChain_class n
  have hmz : ∃ v : Chains ℤ (Fin n → ℝ) (n + 1),
      m - k' • z - boundary ℤ n v ∈ supportedIn ℤ ({0}ᶜ : Set (Fin n → ℝ)) n := by
    have e0 : (supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n (m - k' • z) =
        (supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n m -
          k' • (supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n z :=
      (map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _))
    have hsub : (supportedComplex ℤ ({0}ᶜ : Set (Fin n → ℝ))).projection.f n (m - k' • z) ∈
        (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycles n := by
      rw [e0]
      exact sub_mem hmc (Submodule.smul_of_tower_mem _ _ hzc)
    have h0 : (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ hsub = 0 := by
      have e1 : (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass _ hsub =
          cm - k' • localStandardClass n := by
        rw [hcm, ← hzcl]
        change (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).quotientMap n _ =
          (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).quotientMap n _ -
            k' • (Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).quotientMap n _
        refine Eq.trans (congrArg _ (Subtype.ext ?_))
          ((map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _)))
        exact e0
      rw [e1]
      refine (RealLocalHomology.Cycles.topEquiv n).injective ?_
      rw [map_sub, map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, map_zero,
        smul_eq_mul, mul_one, ← hk', sub_self]
    exact (Subcomplex.projection_mem_boundaries _).mp
      (((Relative.complex ℤ ({0}ᶜ : Set (Fin n → ℝ))).cycleClass_eq_zero_iff hsub).mp h0)
  obtain ⟨v, hv⟩ := hmz
  set x := d - k' • c₀ - push ℤ (modelBoundary n) (n + 1) v with hx
  have hxb : boundary ℤ n x ∈ supportedIn ℤ Sᶜ n := by
    have hιt : push ℤ (modelBoundary n) n (m - k' • z - boundary ℤ n v) ∈ supportedIn ℤ Sᶜ n :=
      push_supportedIn ℤ _ (A := {0}ᶜ)
        (show MapsTo (modelBoundary n) ({0}ᶜ : Set (Fin n → ℝ)) Sᶜ from
          fun u hu h' => hu h'.1) n hv
    have e : boundary ℤ n x =
        (boundary ℤ n d - push ℤ (modelBoundary n) n m) -
          k' • (boundary ℤ n c₀ - push ℤ (modelBoundary n) n z) +
          push ℤ (modelBoundary n) n (m - k' • z - boundary ℤ n v) := by
      have hv' : boundary ℤ n (push ℤ (modelBoundary n) (n + 1) v) =
          push ℤ (modelBoundary n) n (boundary ℤ n v) := (push_boundary _ _ _ _).symm
      rw [hx, map_sub, map_sub, map_zsmul, hv', map_sub, map_sub, map_zsmul, smul_sub]
      abel
    rw [e]
    exact add_mem (sub_mem hβ (Submodule.smul_of_tower_mem _ _ hA)) hιt
  have hxz := prism_generator_point n rfl x hxb
  have hyS : ((1 / 4 : NNReal), (0 : Fin n → ℝ)) ∈ S := ⟨rfl, le_rfl⟩
  have hSy : supportedIn ℤ Sᶜ (n + 1) ≤
      supportedIn ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ) (n + 1) := fun c hc =>
    supportedComplex_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hyS)) _ hc
  have hdc : d - k' • c₀ ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔
      supportedIn ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ) (n + 1) := by
    have e : d - k' • c₀ = x + push ℤ (modelBoundary n) (n + 1) v := by
      rw [hx, sub_add_cancel]
    rw [e]
    refine add_mem ((sup_le_sup_left hSy _ : _ ≤ LinearMap.range (boundary ℤ (n + 1)) ⊔ _) hxz)
      (Submodule.mem_sup_right (push_supportedIn ℤ _ (A := univ)
        (show MapsTo (modelBoundary n) univ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ) from
          fun u _ h' => ?_) _ (mem_supportedIn_univ v)))
    have h0 := congrArg (fun p : NNReal × (Fin n → ℝ) => (p.1 : ℝ)) h'
    change ((0 : NNReal) : ℝ) = ((1 / 4 : NNReal) : ℝ) at h0
    rw [NNReal.coe_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h0
    norm_num at h0
  have hc₀g := model_prism_generator n
  rw [← hz, ← hρ, ← hc₀] at hc₀g
  obtain ⟨hc₀c, ec, hec⟩ := hc₀g
  obtain ⟨hdcyc, ed, hed⟩ := hd
  have hunit : IsUnit k' := by
    obtain ⟨b, ⟨w, rfl⟩, s, hs, he⟩ := Submodule.mem_sup.mp hdc
    have e0 : (supportedComplex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ)).projection.f (n + 1)
        (d - k' • c₀) =
        (supportedComplex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ)).projection.f (n + 1) d -
          k' • (supportedComplex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ)).projection.f
            (n + 1) c₀ :=
      (map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _))
    have hbd : (supportedComplex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ)).projection.f (n + 1)
        (d - k' • c₀) ∈
          (Relative.complex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ)).boundaries (n + 1) := by
      refine (Subcomplex.projection_mem_boundaries _).mpr ⟨w, ?_⟩
      change d - k' • c₀ - boundary ℤ (n + 1) w ∈
        supportedIn ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ) (n + 1)
      rw [← he, add_sub_cancel_left]
      exact hs
    set Q := Relative.complex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ :
      Set (NNReal × (Fin n → ℝ))) with hQ
    have hsub : (supportedComplex ℤ ({((1 / 4 : NNReal), (0 : Fin n → ℝ))}ᶜ)).projection.f (n + 1)
        (d - k' • c₀) ∈ Q.cycles (n + 1) := Q.boundaries_le_cycles _ hbd
    have h0 : Q.cycleClass _ hsub = 0 := (Q.cycleClass_eq_zero_iff hsub).mpr hbd
    have e1 : Q.cycleClass _ hsub = Q.cycleClass _ hdcyc - k' • Q.cycleClass _ hc₀c := by
      change Q.quotientMap (n + 1) _ = Q.quotientMap (n + 1) _ - k' • Q.quotientMap (n + 1) _
      refine Eq.trans (congrArg _ (Subtype.ext ?_))
        ((map_sub _ _ _).trans (congrArg _ (map_zsmul _ _ _)))
      exact e0
    rw [h0] at e1
    have e2 : Q.cycleClass _ hdcyc = k' • Q.cycleClass _ hc₀c := sub_eq_zero.mp e1.symm
    have e3 : Q.cycleClass _ hc₀c = ed (Q.cycleClass _ hc₀c) • Q.cycleClass _ hdcyc := by
      refine ed.injective ?_
      rw [map_zsmul, hed, smul_eq_mul, mul_one]
    have e4 : k' * ed (Q.cycleClass _ hc₀c) = 1 := by
      have h5 := congrArg ed (e2.trans (congrArg (k' • ·) e3))
      rwa [map_zsmul, map_zsmul, hed, smul_eq_mul, smul_eq_mul, mul_one, eq_comm] at h5
    exact IsUnit.of_mul_eq_one _ e4
  refine ⟨hmc, (RealLocalHomology.Cycles.topEquiv n).trans (LinearEquiv.smulOfUnit hunit.unit), ?_⟩
  change k' * RealLocalHomology.Cycles.topEquiv n cm = 1
  rw [← hk']
  exact Int.isUnit_mul_self hunit

end Model

end Novikov.LefschetzDuality
