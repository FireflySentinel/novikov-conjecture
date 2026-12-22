module

public import Novikov.WallSurgery.Tori.Normal.DoubleManifold
public import Novikov.WallSurgery.Tori.Normal.TangentFrames
public import Novikov.WallSurgery.Tori.Normal.Orientation

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix Novikov.PontryaginDef
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (glueInl glueInr glueInl_eq_glueInr glueInl_injective
  glueInr_injective isOpenEmbedding_glueInl isOpenEmbedding_glueInr exists_isManifold_glued
  range_glueInl_union_range_glueInr normalizeTo norm_smul_normalizeTo)

variable {k n r m K : ℕ}

structure NormalFraming (y : StructureRep k n) (r m K : ℕ) where
  rank : m = k + n + r + K
  extra : 0 < r
  D : (x : y.manifold) →
    (TangentSpace (manifoldModel (k + n)) x × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ)
  continuous_D : Continuous fun p : TangentBundle (manifoldModel (k + n)) y.manifold ×
    (Fin r → ℝ) => D p.1.proj (p.1.2, p.2)
  injective_D : ∀ x, Injective (D x)
  J : FrameSpace k n r →L[ℝ] (Fin m → ℝ)
  injective_J : Injective J
  collar_D : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → ∀ v w,
    D (y.collar.toFun a)
        (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun a v, w) =
      J (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarVec a v, w)
  P : C(y.manifold, NormalGrass m K)
  normal : ∀ x v, (P x).1.mulVec (D x v) = 0
  P₀ : NormalGrass m K
  collar_P : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) < 1 / 2 → P (y.collar.toFun a) = P₀

namespace NormalFraming

variable {y : StructureRep k n} (F : NormalFraming y r m K)

def leftJ : (Fin m → ℝ) →L[ℝ] FrameSpace k n r :=
  LinearMap.toContinuousLinearMap (LinearMap.exists_leftInverse_of_injective F.J.toLinearMap
    (LinearMap.ker_eq_bot.2 F.injective_J)).choose

theorem leftJ_J (z : FrameSpace k n r) : F.leftJ (F.J z) = z :=
  LinearMap.congr_fun (LinearMap.exists_leftInverse_of_injective F.J.toLinearMap
    (LinearMap.ker_eq_bot.2 F.injective_J)).choose_spec z

def twistAmbient (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  F.J.comp ((twistPath F.extra τ v).comp F.leftJ) +
    (ContinuousLinearMap.id ℝ _ - F.J.comp F.leftJ)

theorem twistAmbient_apply (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) (x : Fin m → ℝ) :
    F.twistAmbient τ v x =
      F.J (twistPath F.extra τ v (F.leftJ x)) + (x - F.J (F.leftJ x)) := rfl

theorem twistAmbient_J (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) (z : FrameSpace k n r) :
    F.twistAmbient τ v (F.J z) = F.J (twistPath F.extra τ v z) := by
  rw [twistAmbient_apply, F.leftJ_J, sub_self, add_zero]

theorem injective_twistAmbient {τ : ℝ} (h : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin k)) :
    Injective (F.twistAmbient τ v) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have e := congrArg F.leftJ hx
  rw [twistAmbient_apply, map_add, map_sub, F.leftJ_J, F.leftJ_J, sub_self, add_zero,
    map_zero] at e
  have z : F.leftJ x = 0 := twistPath_injective F.extra h v (e.trans (map_zero _).symm)
  rw [twistAmbient_apply, z, map_zero, map_zero, zero_add, sub_zero] at hx
  exact hx

def twistMatrix (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' (F.twistAmbient τ v).toLinearMap

theorem twistMatrix_mulVec (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) (x : Fin m → ℝ) :
    F.twistMatrix τ v *ᵥ x = F.twistAmbient τ v x :=
  LinearMap.toMatrix'_mulVec _ x

theorem det_twistMatrix {τ : ℝ} (h : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin k)) :
    IsUnit (F.twistMatrix τ v).det := by
  refine isUnit_iff_ne_zero.mpr fun d0 => ?_
  obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.mpr d0
  rw [F.twistMatrix_mulVec] at hx
  exact x0 (F.injective_twistAmbient h v (hx.trans (map_zero _).symm))

theorem continuous_twistMatrix : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin k) =>
    F.twistMatrix p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  have e : (fun p : ℝ × EuclideanSpace ℝ (Fin k) => F.twistMatrix p.1 p.2 i j) = fun p =>
      F.twistAmbient p.1 p.2 (Pi.single j 1) i := by
    funext p
    have h := congrFun (F.twistMatrix_mulVec p.1 p.2 (Pi.single j 1)) i
    rwa [mulVec_single_one] at h
  rw [e]
  simp only [twistAmbient_apply]
  exact (continuous_apply i).comp ((F.J.continuous.comp
    (continuous_twistPath F.extra _)).add continuous_const)

def twisted (τ : ℝ) (v : EuclideanSpace ℝ (Fin k)) (Q : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  F.twistMatrix τ v * Q * (F.twistMatrix τ v)⁻¹

theorem twisted_idem {τ : ℝ} (h : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin k))
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q * Q = Q) :
    F.twisted τ v Q * F.twisted τ v Q = F.twisted τ v Q := by
  have u := F.det_twistMatrix h v
  have e : (F.twistMatrix τ v)⁻¹ * F.twistMatrix τ v = 1 := nonsing_inv_mul _ u
  unfold twisted
  rw [Matrix.mul_assoc (F.twistMatrix τ v * Q), ← Matrix.mul_assoc (F.twistMatrix τ v)⁻¹,
    ← Matrix.mul_assoc (F.twistMatrix τ v)⁻¹, e, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (F.twistMatrix τ v), hQ]

theorem trace_twisted {τ : ℝ} (h : 0 ≤ τ) (v : EuclideanSpace ℝ (Fin k))
    (Q : Matrix (Fin m) (Fin m) ℝ) : (F.twisted τ v Q).trace = Q.trace := by
  unfold twisted
  rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ (F.det_twistMatrix h v),
    Matrix.one_mul]

def jProj : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix' (F.J.comp F.leftJ).toLinearMap

theorem jProj_mulVec (x : Fin m → ℝ) : F.jProj *ᵥ x = F.J (F.leftJ x) :=
  LinearMap.toMatrix'_mulVec _ x

theorem jProj_idem : F.jProj * F.jProj = F.jProj := by
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, F.jProj_mulVec, F.jProj_mulVec, F.leftJ_J]

theorem trace_jProj : F.jProj.trace = (k + n + r : ℕ) := by
  have proj : LinearMap.IsProj (LinearMap.range F.J.toLinearMap)
      (F.J.comp F.leftJ).toLinearMap :=
    ⟨fun x => ⟨F.leftJ x, rfl⟩, fun x hx => by
      obtain ⟨z, rfl⟩ := hx
      change F.J (F.leftJ (F.J z)) = F.J z
      rw [F.leftJ_J]⟩
  unfold jProj
  rw [← trace_toLin'_eq, toLin'_toMatrix', proj.trace,
    LinearMap.finrank_range_of_inj (f := F.J.toLinearMap) F.injective_J]
  simp [Module.finrank_prod]

def normalProj : Matrix (Fin m) (Fin m) ℝ := orthProj F.jProj

theorem P_proj (x : y.manifold) :
    (1 - (F.P x).1) * (1 - (F.P x).1) = 1 - (F.P x).1 := by
  have h := (F.P x).2.2.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, h, sub_self, sub_zero]

theorem trace_P (Q : NormalGrass m K) : (Q.1).trace = K := by
  have idem : (toLin' Q.1).comp (toLin' Q.1) = toLin' Q.1 := by
    rw [← toLin'_mul, Q.2.2.1]
  have proj : LinearMap.IsProj (LinearMap.range (toLin' Q.1)) (toLin' Q.1) :=
    ⟨fun v => LinearMap.mem_range_self _ v, fun v hv => by
      obtain ⟨u, rfl⟩ := hv
      exact LinearMap.congr_fun idem u⟩
  rw [← trace_toLin'_eq, proj.trace]
  exact_mod_cast Q.2.2.2

theorem trace_complement (x : y.manifold) : (1 - (F.P x).1).trace = (k + n + r : ℕ) := by
  rw [trace_sub, trace_one, Fintype.card_fin, trace_P]
  have h := F.rank
  rw [h]
  push_cast
  ring

theorem complement_D (x : y.manifold) (v) : (1 - (F.P x).1) *ᵥ F.D x v = F.D x v := by
  rw [sub_mulVec, one_mulVec, F.normal, sub_zero]

theorem exists_collar_quarter (k0 : 0 < k) :
    ∃ c : collarDomain k n ⊤, (c.1.2.2 : ℝ) = 1 / 4 := by
  have h : (1 / 4 : ℝ) < 1 := by norm_num
  exact ⟨⟨(⟨EuclideanSpace.single ⟨0, k0⟩ 1, by simp⟩, 0, ⟨1 / 4, by norm_num⟩), trivial, h⟩,
    rfl⟩

theorem complement_J (x : y.manifold) (h : 3 / 4 < ‖discVec y x‖) (z : FrameSpace k n r) :
    (1 - (F.P x).1) *ᵥ F.J z = F.J z := by
  have k0 : 0 < k := by
    refine Nat.pos_of_ne_zero fun c => ?_
    subst c
    have : discVec y x = 0 := Subsingleton.elim _ _
    rw [this, norm_zero] at h
    norm_num at h
  obtain ⟨c₀, hc₀⟩ := exists_collar_quarter (k := k) (n := n) k0
  obtain ⟨c, hc⟩ := exists_collar_eq y (q := x) (lt_trans (by norm_num) h)
  have cs : (c.1.2.2 : ℝ) < 1 / 2 := by
    have e : ‖discVec y x‖ = 1 - (c.1.2.2 : ℝ) / 2 := by
      rw [← hc]
      unfold discVec
      rw [y.collar.map_toFun, norm_collarPoint]
    linarith
  have P0 : F.P x = F.P₀ := hc ▸ F.collar_P c cs
  have q : (c₀.1.2.2 : ℝ) < 1 / 2 := by
    rw [hc₀]
    norm_num
  obtain ⟨v, hv⟩ := surjective_mfderiv_collarVec c₀ (by rw [hc₀]; norm_num) z.1
  have e := F.collar_D c₀ q v z.2
  rw [hv] at e
  have N := F.normal (y.collar.toFun c₀)
    (mfderiv (collarModel k n) (manifoldModel (k + n)) y.collar.toFun c₀ v, z.2)
  rw [e, F.collar_P c₀ q] at N
  change F.P₀.1 *ᵥ F.J (z.1, z.2) = 0 at N
  rw [sub_mulVec, one_mulVec, P0, N, sub_zero]

theorem complement_eq_jProj (x : y.manifold) (h : 3 / 4 < ‖discVec y x‖) :
    (1 - (F.P x).1) * F.jProj = F.jProj ∧ F.jProj * (1 - (F.P x).1) = 1 - (F.P x).1 := by
  have first : (1 - (F.P x).1) * F.jProj = F.jProj := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, F.jProj_mulVec, F.complement_J x h]
  refine ⟨first, ?_⟩
  set Q := 1 - (F.P x).1 with hQ
  have le : LinearMap.range F.J.toLinearMap ≤ LinearMap.range (toLin' Q) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨F.J z, F.complement_J x h z⟩
  have idem : (toLin' Q).comp (toLin' Q) = toLin' Q := by
    rw [← toLin'_mul, hQ, F.P_proj]
  have proj : LinearMap.IsProj (LinearMap.range (toLin' Q)) (toLin' Q) :=
    ⟨fun v => LinearMap.mem_range_self _ v, fun v hv => by
      obtain ⟨u, rfl⟩ := hv
      exact LinearMap.congr_fun idem u⟩
  have dim : Module.finrank ℝ (LinearMap.range (toLin' Q)) = k + n + r := by
    have t := proj.trace
    rw [trace_toLin'_eq, hQ, F.trace_complement] at t
    exact_mod_cast t.symm
  have eq : LinearMap.range F.J.toLinearMap = LinearMap.range (toLin' Q) := by
    refine Submodule.eq_of_le_of_finrank_eq le ?_
    rw [dim, LinearMap.finrank_range_of_inj (f := F.J.toLinearMap) F.injective_J]
    simp [Module.finrank_prod]
  refine ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec]
  have m : Q *ᵥ Pi.single i 1 ∈ LinearMap.range F.J.toLinearMap :=
    eq ▸ ⟨Pi.single i 1, rfl⟩
  obtain ⟨z, hz⟩ := m
  change F.J z = Q *ᵥ Pi.single i 1 at hz
  rw [← hz, F.jProj_mulVec, F.leftJ_J]

theorem jProj_twisted {τ : ℝ} (h0 : 0 ≤ τ) (x : y.manifold) (h : 3 / 4 < ‖discVec y x‖)
    (v : EuclideanSpace ℝ (Fin k)) :
    orthProj (F.twisted τ v (1 - (F.P x).1)) = F.normalProj := by
  obtain ⟨a, b⟩ := F.complement_eq_jProj x h
  set L := F.twistMatrix τ v with hL
  have u := F.det_twistMatrix h0 v
  have li : L⁻¹ * L = 1 := nonsing_inv_mul _ u
  have rl : L * L⁻¹ = 1 := mul_nonsing_inv _ u
  have pres : F.jProj * (L * F.jProj) = L * F.jProj := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, hL, F.twistMatrix_mulVec, F.jProj_mulVec (Pi.single i 1),
      F.twistAmbient_J, F.jProj_mulVec, F.leftJ_J]
  have inv : L⁻¹ * F.jProj = F.jProj * (L⁻¹ * F.jProj) := by
    have surj : ∀ z : FrameSpace k n r, ∃ z', twistPath F.extra τ v z' = z := by
      have s := LinearMap.injective_iff_surjective.mp
        (show Injective (twistPath (n := n) F.extra τ v).toLinearMap from
          twistPath_injective F.extra h0 v)
      exact s
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, F.jProj_mulVec (Pi.single i 1)]
    obtain ⟨z, hz⟩ := surj (F.leftJ (Pi.single i 1))
    have e : L⁻¹ *ᵥ F.J (F.leftJ (Pi.single i 1)) = F.J z := by
      have f : L *ᵥ F.J z = F.J (F.leftJ (Pi.single i 1)) := by
        rw [hL, F.twistMatrix_mulVec, F.twistAmbient_J, hz]
      rw [← f, mulVec_mulVec, li, one_mulVec]
    rw [e, F.jProj_mulVec, F.leftJ_J]
  refine orthProj_congr (F.twisted_idem h0 v (F.P_proj x)) F.jProj_idem ?_ ?_
  · unfold twisted
    rw [← hL, Matrix.mul_assoc, inv, Matrix.mul_assoc L,
      ← Matrix.mul_assoc (1 - (F.P x).1) F.jProj, a, ← inv, ← Matrix.mul_assoc, rl,
      Matrix.one_mul]
  · unfold twisted
    have e : F.jProj * (L * (1 - (F.P x).1)) = L * (1 - (F.P x).1) := by
      rw [← b, ← Matrix.mul_assoc L, ← Matrix.mul_assoc F.jProj, pres]
    rw [← hL, ← Matrix.mul_assoc F.jProj, e]

end NormalFraming

end Novikov.WallSurgery.Tori
