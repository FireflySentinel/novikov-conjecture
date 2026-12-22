module

public import Novikov.PositiveDeterminantPath
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Determinant

@[expose] public section

noncomputable section

open Set Function Filter Topology
open scoped unitInterval

namespace Novikov.WallSurgery.Tori

theorem continuousAt_of_comp_eq {X V C D : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {G : X → V →L[ℝ] C} {H : X → V →L[ℝ] D}
    {α : X → C →L[ℝ] D} {x₀ : X} (hG : ContinuousAt G x₀) (hH : ContinuousAt H x₀)
    (hs : Surjective (G x₀)) (hα : ∀ᶠ x in 𝓝 x₀, (α x).comp (G x) = H x) : ContinuousAt α x₀ := by
  have : CompleteSpace C := FiniteDimensional.complete ℝ C
  obtain ⟨r, hr⟩ := (G x₀).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs)
  set R : C →L[ℝ] V := r.toContinuousLinearMap with hR
  set M : X → C →L[ℝ] C := fun x => (G x).comp R with hM
  have hM0 : M x₀ = 1 := ContinuousLinearMap.ext fun c => DFunLike.congr_fun hr c
  have hMc : ContinuousAt M x₀ := hG.clm_comp continuousAt_const
  have hinv : ContinuousAt (fun x => Ring.inverse (M x)) x₀ := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_ hMc
    rw [hM0]
    exact NormedRing.inverse_continuousAt (1 : (C →L[ℝ] C)ˣ)
  have hu : ∀ᶠ x in 𝓝 x₀, IsUnit (M x) := by
    refine hMc.eventually_mem (Units.isOpen.mem_nhds ?_)
    rw [hM0]
    exact isUnit_one
  refine ((hH.clm_comp continuousAt_const).clm_comp hinv :
    ContinuousAt (fun x => ((H x).comp R).comp (Ring.inverse (M x))) x₀).congr ?_
  filter_upwards [hα, hu] with x hx hux
  refine ContinuousLinearMap.ext fun c => ?_
  have h : M x (Ring.inverse (M x) c) = c :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (M x) hux) c
  change H x (R (Ring.inverse (M x) c)) = α x c
  rw [← hx]
  change α x (M x (Ring.inverse (M x) c)) = α x c
  rw [h]

theorem exists_path_of_det_pos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →L[ℝ] V) (h : 0 < LinearMap.det (T : V →ₗ[ℝ] V)) :
    ∃ a b : C(unitInterval, V →L[ℝ] V), (∀ s v, a s (b s v) = v) ∧ (∀ s v, b s (a s v) = v) ∧
      (∀ v, a 0 v = v) ∧ ∀ v, a 1 v = T v := by
  set e := Module.finBasis ℝ V with he
  have hdet : 0 < (LinearMap.toMatrix e e (T : V →ₗ[ℝ] V)).det := by
    rwa [LinearMap.det_toMatrix]
  obtain ⟨γ, hγ⟩ := Novikov.joinedIn_one_of_det_pos _ hdet
  have hne : ∀ s, IsUnit (γ s).det := fun s => isUnit_iff_ne_zero.2 (hγ s)
  set L : Matrix (Fin (Module.finrank ℝ V)) (Fin (Module.finrank ℝ V)) ℝ →ₗ[ℝ] (V →L[ℝ] V) :=
    (Module.End.toContinuousLinearMap V).toLinearEquiv.toLinearMap.comp
      (Matrix.toLin e e).toLinearMap with hL
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hLv : ∀ M v, L M v = Matrix.toLin e e M v := fun _ _ => rfl
  have hinv : Continuous fun s => (γ s)⁻¹ := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    refine (continuousAt_matrix_inv (γ s) ?_).comp γ.continuous.continuousAt
    have e₀ : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [e₀]
    exact continuousAt_inv₀ (hγ s)
  refine ⟨⟨fun s => L (γ s), hLc.comp γ.continuous⟩, ⟨fun s => L (γ s)⁻¹, hLc.comp hinv⟩,
    fun s v => ?_, fun s v => ?_, fun v => ?_, fun v => ?_⟩
  · change Matrix.toLin e e (γ s) (Matrix.toLin e e (γ s)⁻¹ v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul e e e, Matrix.mul_nonsing_inv _ (hne s),
      Matrix.toLin_one, LinearMap.id_apply]
  · change Matrix.toLin e e (γ s)⁻¹ (Matrix.toLin e e (γ s) v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin_mul e e e, Matrix.nonsing_inv_mul _ (hne s),
      Matrix.toLin_one, LinearMap.id_apply]
  · change Matrix.toLin e e (γ 0) v = v
    rw [γ.source, Matrix.toLin_one, LinearMap.id_apply]
  · change Matrix.toLin e e (γ 1) v = T v
    rw [γ.target, Matrix.toLin_toMatrix]
    rfl

section Swindle

variable {E U' V' U V CA CB Xt S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U'] [NormedSpace ℝ U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup CA] [NormedSpace ℝ CA]
  [NormedAddCommGroup CB] [NormedSpace ℝ CB] [NormedAddCommGroup Xt] [NormedSpace ℝ Xt]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

structure Frame (E V U C : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup C] [NormedSpace ℝ C] where
  toFun : (E × V × U) →L[ℝ] C
  inv : C →L[ℝ] (E × V × U)
  proj : V →L[ℝ] V
  apply_proj : ∀ t v u, toFun (t, proj v, u) = toFun (t, v, u)
  apply_inv : ∀ c, toFun (inv c) = c
  inv_apply : ∀ t v u, inv (toFun (t, v, u)) = (t, proj v, u)

namespace Frame

variable (A : Frame E V' U' CA) (B : Frame E V U CB) (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)

theorem proj_proj (v : V') : A.proj (A.proj v) = A.proj v := by
  have h := A.inv_apply 0 (A.proj v) 0
  rw [A.apply_proj, A.inv_apply] at h
  exact (congrArg (fun z => z.2.1) h).symm

theorem proj_inv (c : CA) : A.proj (A.inv c).2.1 = (A.inv c).2.1 := by
  have h := A.inv_apply (A.inv c).1 (A.inv c).2.1 (A.inv c).2.2
  rw [show ((A.inv c).1, (A.inv c).2.1, (A.inv c).2.2) = A.inv c from rfl, A.apply_inv] at h
  exact (congrArg (fun z => z.2.1) h).symm

def swHom : (V' × U' × Xt) →L[ℝ] V × S :=
  let z : (V' × U' × Xt) →L[ℝ] E × V × U :=
    B.inv.comp (ι.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ U' Xt).comp
      (ContinuousLinearMap.snd ℝ V' (U' × Xt))))
  ((ContinuousLinearMap.fst ℝ V U).comp ((ContinuousLinearMap.snd ℝ E (V × U)).comp z)).prod
    (θ.symm.toContinuousLinearMap.comp
      ((A.toFun.comp ((-(ContinuousLinearMap.fst ℝ E (V × U)).comp z).prod
        ((ContinuousLinearMap.fst ℝ V' (U' × Xt)).prod ((ContinuousLinearMap.fst ℝ U' Xt).comp
          (ContinuousLinearMap.snd ℝ V' (U' × Xt)))))).prod
        ((ContinuousLinearMap.snd ℝ V U).comp ((ContinuousLinearMap.snd ℝ E (V × U)).comp z))))

theorem swHom_apply (v : V') (u : U') (x : Xt) :
    A.swHom B θ ι (v, u, x) = ((B.inv (ι x)).2.1,
      θ.symm (A.toFun (-(B.inv (ι x)).1, v, u), (B.inv (ι x)).2.2)) := rfl

def swInv : (V × S) →L[ℝ] V' × U' × Xt :=
  let cu : (V × S) →L[ℝ] CA × U := θ.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ V S)
  let z : (V × S) →L[ℝ] E × V' × U' := A.inv.comp ((ContinuousLinearMap.fst ℝ CA U).comp cu)
  ((ContinuousLinearMap.fst ℝ V' U').comp ((ContinuousLinearMap.snd ℝ E (V' × U')).comp z)).prod
    (((ContinuousLinearMap.snd ℝ V' U').comp ((ContinuousLinearMap.snd ℝ E (V' × U')).comp z)).prod
      (ι.symm.toContinuousLinearMap.comp (B.toFun.comp
        ((-(ContinuousLinearMap.fst ℝ E (V' × U')).comp z).prod
          ((ContinuousLinearMap.fst ℝ V S).prod
            ((ContinuousLinearMap.snd ℝ CA U).comp cu))))))

theorem swInv_apply (w : V) (e : S) :
    A.swInv B θ ι (w, e) = ((A.inv (θ e).1).2.1, (A.inv (θ e).1).2.2,
      ι.symm (B.toFun (-(A.inv (θ e).1).1, w, (θ e).2))) := rfl

theorem swInv_swHom (v : V') (u : U') (x : Xt) :
    A.swInv B θ ι (A.swHom B θ ι (v, u, x)) = (A.proj v, u, x) := by
  rw [swHom_apply, swInv_apply, θ.apply_symm_apply, A.inv_apply]
  dsimp only
  rw [neg_neg, show ((B.inv (ι x)).1, (B.inv (ι x)).2.1, (B.inv (ι x)).2.2) = B.inv (ι x) from
    rfl, B.apply_inv, ι.symm_apply_apply]

theorem swHom_swInv (w : V) (e : S) :
    A.swHom B θ ι (A.swInv B θ ι (w, e)) = (B.proj w, e) := by
  rw [swInv_apply, swHom_apply, ι.apply_symm_apply, B.inv_apply]
  dsimp only
  rw [neg_neg, show ((A.inv (θ e).1).1, (A.inv (θ e).1).2.1, (A.inv (θ e).1).2.2) =
    A.inv (θ e).1 from rfl, A.apply_inv, show ((θ e).1, (θ e).2) = θ e from rfl,
    θ.symm_apply_apply]

theorem swHom_proj (v : V') (r : U' × Xt) :
    A.swHom B θ ι (A.proj v, r) = A.swHom B θ ι (v, r) := by
  obtain ⟨u, x⟩ := r
  rw [swHom_apply, swHom_apply, A.apply_proj]

theorem swInv_proj (w : V) (e : S) : A.swInv B θ ι (B.proj w, e) = A.swInv B θ ι (w, e) := by
  rw [swInv_apply, swInv_apply, B.apply_proj]

def ast : (E × V' × U' × Xt) →L[ℝ] CA × Xt :=
  (A.toFun.comp ((ContinuousLinearMap.fst ℝ E (V' × U' × Xt)).prod
    (((ContinuousLinearMap.fst ℝ V' (U' × Xt)).prod ((ContinuousLinearMap.fst ℝ U' Xt).comp
      (ContinuousLinearMap.snd ℝ V' (U' × Xt)))).comp
        (ContinuousLinearMap.snd ℝ E (V' × U' × Xt))))).prod
    ((ContinuousLinearMap.snd ℝ U' Xt).comp ((ContinuousLinearMap.snd ℝ V' (U' × Xt)).comp
      (ContinuousLinearMap.snd ℝ E (V' × U' × Xt))))

theorem ast_apply (t : E) (v : V') (u : U') (x : Xt) :
    (A.ast : (E × V' × U' × Xt) →L[ℝ] CA × Xt) (t, v, u, x) = (A.toFun (t, v, u), x) := rfl

def astInv : (CA × Xt) →L[ℝ] E × V' × U' × Xt :=
  let z : (CA × Xt) →L[ℝ] E × V' × U' := A.inv.comp (ContinuousLinearMap.fst ℝ CA Xt)
  ((ContinuousLinearMap.fst ℝ E (V' × U')).comp z).prod
    (((ContinuousLinearMap.fst ℝ V' U').comp ((ContinuousLinearMap.snd ℝ E (V' × U')).comp z)).prod
      (((ContinuousLinearMap.snd ℝ V' U').comp ((ContinuousLinearMap.snd ℝ E (V' × U')).comp z)).prod
        (ContinuousLinearMap.snd ℝ CA Xt)))

theorem astInv_apply (a : CA) (x : Xt) :
    A.astInv (a, x) = ((A.inv a).1, (A.inv a).2.1, (A.inv a).2.2, x) := rfl

theorem ast_astInv (c : CA × Xt) : A.ast (A.astInv c) = c := by
  obtain ⟨a, x⟩ := c
  rw [astInv_apply, ast_apply, show ((A.inv a).1, (A.inv a).2.1, (A.inv a).2.2) = A.inv a from
    rfl, A.apply_inv]

theorem astInv_ast (t : E) (v : V') (u : U') (x : Xt) :
    A.astInv (A.ast (t, v, u, x)) = (t, A.proj v, u, x) := by
  rw [ast_apply, astInv_apply, A.inv_apply]

def conj (M : (V' × U' × Xt) →L[ℝ] V' × U' × Xt) : (CA × Xt) →L[ℝ] CA × Xt :=
  A.ast.comp (((ContinuousLinearMap.fst ℝ E (V' × U' × Xt)).prod
    (M.comp (ContinuousLinearMap.snd ℝ E (V' × U' × Xt)))).comp A.astInv)

theorem conj_apply (M : (V' × U' × Xt) →L[ℝ] V' × U' × Xt) (c : CA × Xt) :
    A.conj M c = A.ast ((A.astInv c).1, M (A.astInv c).2) := rfl

theorem conj_eq_self (M : (V' × U' × Xt) →L[ℝ] V' × U' × Xt)
    (hM : ∀ v u x, M (A.proj v, u, x) = (A.proj v, u, x)) (c : CA × Xt) : A.conj M c = c := by
  obtain ⟨a, x⟩ := c
  have h := hM (A.inv a).2.1 (A.inv a).2.2 x
  rw [A.proj_inv] at h
  have e : M (A.astInv (a, x)).2 = (A.astInv (a, x)).2 := h
  rw [conj_apply, e]
  exact A.ast_astInv (a, x)

theorem conj_conj (M N P : (V' × U' × Xt) →L[ℝ] V' × U' × Xt)
    (h : ∀ v u x, M (A.proj (N (v, u, x)).1, (N (v, u, x)).2) = P (v, u, x)) (c : CA × Xt) :
    A.conj M (A.conj N c) = A.conj P c := by
  have key : ∀ t v u x, A.conj M (A.ast (t, N (v, u, x))) = A.ast (t, P (v, u, x)) := by
    intro t v u x
    have e : A.astInv (A.ast (t, N (v, u, x))) =
        (t, A.proj (N (v, u, x)).1, (N (v, u, x)).2.1, (N (v, u, x)).2.2) :=
      A.astInv_ast t (N (v, u, x)).1 (N (v, u, x)).2.1 (N (v, u, x)).2.2
    rw [conj_apply, e]
    exact congrArg (fun z => A.ast (t, z)) (h v u x)
  exact key (A.astInv c).1 (A.astInv c).2.1 (A.astInv c).2.2.1 (A.astInv c).2.2.2

def rot (s : ℝ) : (E × V × S) →L[ℝ] CA × Xt :=
  let cu : (E × V × S) →L[ℝ] CA × U := θ.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ V S).comp (ContinuousLinearMap.snd ℝ E (V × S)))
  let z : (E × V × S) →L[ℝ] E × V' × U' := A.inv.comp ((ContinuousLinearMap.fst ℝ CA U).comp cu)
  let t : (E × V × S) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (V × S)
  let t₁ : (E × V × S) →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (V' × U')).comp z
  (A.toFun.comp ((Real.cos s • t + Real.sin s • t₁).prod
      ((ContinuousLinearMap.snd ℝ E (V' × U')).comp z))).prod
    (ι.symm.toContinuousLinearMap.comp (B.toFun.comp ((Real.sin s • t - Real.cos s • t₁).prod
      (((ContinuousLinearMap.fst ℝ V S).comp (ContinuousLinearMap.snd ℝ E (V × S))).prod
        ((ContinuousLinearMap.snd ℝ CA U).comp cu)))))

theorem rot_apply (s : ℝ) (t : E) (w : V) (e : S) :
    A.rot B θ ι s (t, w, e) =
      (A.toFun (Real.cos s • t + Real.sin s • (A.inv (θ e).1).1, (A.inv (θ e).1).2),
        ι.symm (B.toFun (Real.sin s • t - Real.cos s • (A.inv (θ e).1).1, w, (θ e).2))) := rfl

def rotInv (s : ℝ) : (CA × Xt) →L[ℝ] E × V × S :=
  let za : (CA × Xt) →L[ℝ] E × V' × U' := A.inv.comp (ContinuousLinearMap.fst ℝ CA Xt)
  let zb : (CA × Xt) →L[ℝ] E × V × U := B.inv.comp (ι.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ CA Xt))
  let ta : (CA × Xt) →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (V' × U')).comp za
  let tb : (CA × Xt) →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (V × U)).comp zb
  (Real.cos s • ta + Real.sin s • tb).prod
    (((ContinuousLinearMap.fst ℝ V U).comp ((ContinuousLinearMap.snd ℝ E (V × U)).comp zb)).prod
      (θ.symm.toContinuousLinearMap.comp ((A.toFun.comp ((Real.sin s • ta - Real.cos s • tb).prod
        ((ContinuousLinearMap.snd ℝ E (V' × U')).comp za))).prod
          ((ContinuousLinearMap.snd ℝ V U).comp ((ContinuousLinearMap.snd ℝ E (V × U)).comp zb)))))

theorem rotInv_apply (s : ℝ) (a : CA) (x : Xt) :
    A.rotInv B θ ι s (a, x) =
      (Real.cos s • (A.inv a).1 + Real.sin s • (B.inv (ι x)).1, (B.inv (ι x)).2.1,
        θ.symm (A.toFun (Real.sin s • (A.inv a).1 - Real.cos s • (B.inv (ι x)).1, (A.inv a).2),
          (B.inv (ι x)).2.2)) := rfl

theorem rot_zero (t : E) (w : V) (e : S) :
    A.rot B θ ι 0 (t, w, e) = A.ast (t, A.swInv B θ ι (w, e)) := by
  rw [rot_apply, swInv_apply, ast_apply, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    zero_smul, one_smul, add_zero, zero_sub]

theorem rot_pi_div_two (t : E) (w : V) (e : S) :
    A.rot B θ ι (Real.pi / 2) (t, w, e) = ((θ e).1, ι.symm (B.toFun (t, w, (θ e).2))) := by
  rw [rot_apply, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, one_smul,
    zero_smul, zero_add, sub_zero, show ((A.inv (θ e).1).1, (A.inv (θ e).1).2) = A.inv (θ e).1
      from rfl, A.apply_inv]

theorem rot_proj (s : ℝ) (t : E) (w : V) (e : S) :
    A.rot B θ ι s (t, B.proj w, e) = A.rot B θ ι s (t, w, e) := by
  rw [rot_apply, rot_apply, B.apply_proj]

theorem cos_sin_cancel (s : ℝ) (a b : E) :
    Real.cos s • (Real.cos s • a + Real.sin s • b) +
        Real.sin s • (Real.sin s • a - Real.cos s • b) = a ∧
      Real.sin s • (Real.cos s • a + Real.sin s • b) -
        Real.cos s • (Real.sin s • a - Real.cos s • b) = b := by
  have h := Real.cos_sq_add_sin_sq s
  constructor
  · calc _ = (Real.cos s ^ 2 + Real.sin s ^ 2) • a := by module
      _ = a := by rw [h, one_smul]
  · calc _ = (Real.cos s ^ 2 + Real.sin s ^ 2) • b := by module
      _ = b := by rw [h, one_smul]

theorem rotInv_rot (s : ℝ) (t : E) (w : V) (e : S) :
    A.rotInv B θ ι s (A.rot B θ ι s (t, w, e)) = (t, B.proj w, e) := by
  set z := A.inv (θ e).1 with hz
  have hz' : A.toFun z = (θ e).1 := A.apply_inv _
  have hp : A.proj z.2.1 = z.2.1 := A.proj_inv _
  have h := cos_sin_cancel s t z.1
  have e₁ : A.inv (A.toFun (Real.cos s • t + Real.sin s • z.1, z.2)) =
      (Real.cos s • t + Real.sin s • z.1, z.2) := by
    refine (A.inv_apply _ z.2.1 z.2.2).trans ?_
    rw [hp]
  rw [rot_apply, rotInv_apply, ι.apply_symm_apply, B.inv_apply, ← hz, e₁]
  dsimp only
  rw [h.1, h.2, show (z.1, z.2) = z from rfl, hz', show ((θ e).1, (θ e).2) = θ e from rfl,
    θ.symm_apply_apply]

theorem rot_rotInv (s : ℝ) (c : CA × Xt) : A.rot B θ ι s (A.rotInv B θ ι s c) = c := by
  obtain ⟨a, x⟩ := c
  set za := A.inv a with hza
  set zb := B.inv (ι x) with hzb
  have hp : A.proj za.2.1 = za.2.1 := A.proj_inv _
  have h := cos_sin_cancel s za.1 zb.1
  have e₁ : A.inv (A.toFun (Real.sin s • za.1 - Real.cos s • zb.1, za.2)) =
      (Real.sin s • za.1 - Real.cos s • zb.1, za.2) := by
    refine (A.inv_apply _ za.2.1 za.2.2).trans ?_
    rw [hp]
  rw [rotInv_apply, rot_apply, ← hza, ← hzb, θ.apply_symm_apply]
  dsimp only
  rw [e₁]
  dsimp only
  rw [h.1, h.2, show (za.1, za.2) = za from rfl,
    show (zb.1, zb.2.1, zb.2.2) = zb from rfl, hza, A.apply_inv, hzb, B.apply_inv,
    ι.symm_apply_apply]

end Frame

end Swindle

section Frames

variable {E E₂ U' V' U V CA CB Xt S : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup CA] [NormedSpace ℝ CA] [NormedAddCommGroup CB] [NormedSpace ℝ CB]
  [NormedAddCommGroup Xt] [NormedSpace ℝ Xt] [NormedAddCommGroup S] [NormedSpace ℝ S]

theorem exists_fiber_inverse [FiniteDimensional ℝ CA] (T : E →L[ℝ] CA) (P : E →L[ℝ] E)
    (hPP : ∀ a, P (P a) = P a) (hT : ∀ a, T (P a) = T a) (h : BijOn T {a | P a = a} univ) :
    ∃ R : CA →L[ℝ] E, (∀ c, T (R c) = c) ∧ ∀ a, R (T a) = P a := by
  set K : Submodule ℝ E := LinearMap.eqLocus P.toLinearMap LinearMap.id with hK
  have hmem : ∀ a, a ∈ K ↔ P a = a := fun _ => Iff.rfl
  have hbij : Bijective (T.toLinearMap.domRestrict K) := by
    refine ⟨fun a b hab => Subtype.ext (h.injOn a.2 b.2 hab), fun c => ?_⟩
    obtain ⟨a, ha, hac⟩ := h.surjOn (mem_univ c)
    exact ⟨⟨a, ha⟩, hac⟩
  set e := LinearEquiv.ofBijective _ hbij with he
  set R : CA →L[ℝ] E := (K.subtype.comp e.symm.toLinearMap).toContinuousLinearMap with hR
  have h₁ : ∀ c, T (R c) = c := fun c => e.apply_symm_apply c
  refine ⟨R, h₁, fun a => ?_⟩
  have h₂ : R (T a) ∈ K := (e.symm (T a)).2
  refine h.injOn h₂ (hPP a) ?_
  rw [h₁, hT]

theorem exists_frame [FiniteDimensional ℝ CA] (A : (E × V × U) →L[ℝ] CA) (P : V →L[ℝ] V)
    (hPP : ∀ v, P (P v) = P v) (hA : ∀ t v u, A (t, P v, u) = A (t, v, u))
    (hb : BijOn A {p | P p.2.1 = p.2.1} univ) :
    ∃ F : Frame E V U CA, F.toFun = A ∧ F.proj = P := by
  set P' : (E × V × U) →L[ℝ] E × V × U :=
    (ContinuousLinearMap.id ℝ E).prodMap (P.prodMap (ContinuousLinearMap.id ℝ U)) with hP'
  have hP'v : ∀ t v u, P' (t, v, u) = (t, P v, u) := fun _ _ _ => rfl
  have e : {p : E × V × U | P p.2.1 = p.2.1} = {a | P' a = a} := by
    ext ⟨t, v, u⟩
    change P v = v ↔ P' (t, v, u) = (t, v, u)
    rw [hP'v, Prod.ext_iff, Prod.ext_iff]
    simp
  rw [e] at hb
  obtain ⟨R, h₁, h₂⟩ := exists_fiber_inverse A P'
    (fun ⟨t, v, u⟩ => by rw [hP'v, hP'v, hPP]) (fun ⟨t, v, u⟩ => hA t v u) hb
  exact ⟨⟨A, R, P, hA, h₁, fun t v u => h₂ (t, v, u)⟩, rfl, rfl⟩

namespace Frame

def idFrame (E V U : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U] : Frame E V U (E × V × U) where
  toFun := ContinuousLinearMap.id ℝ _
  inv := ContinuousLinearMap.id ℝ _
  proj := ContinuousLinearMap.id ℝ _
  apply_proj _ _ _ := rfl
  apply_inv _ := rfl
  inv_apply _ _ _ := rfl

def precomp (A : Frame E V U CA) (L : E₂ ≃L[ℝ] E) : Frame E₂ V U CA where
  toFun := A.toFun.comp ((L : E₂ →L[ℝ] E).prodMap (ContinuousLinearMap.id ℝ (V × U)))
  inv := (((L.symm : E →L[ℝ] E₂)).prodMap (ContinuousLinearMap.id ℝ (V × U))).comp A.inv
  proj := A.proj
  apply_proj t v u := A.apply_proj (L t) v u
  apply_inv c := by
    change A.toFun (L (L.symm (A.inv c).1), (A.inv c).2) = c
    rw [L.apply_symm_apply]
    exact A.apply_inv c
  inv_apply t v u := by
    change (L.symm (A.inv (A.toFun (L t, v, u))).1, (A.inv (A.toFun (L t, v, u))).2) =
      (t, A.proj v, u)
    rw [A.inv_apply, L.symm_apply_apply]

theorem rot_precomp (A : Frame E V' U' CA) (B : Frame E V U CB) (θ : S ≃L[ℝ] CA × U)
    (ι : Xt ≃L[ℝ] CB) (L : E₂ ≃L[ℝ] E) (s : ℝ) (t : E₂) (w : V) (e : S) :
    (A.precomp L).rot (B.precomp L) θ ι s (t, w, e) = A.rot B θ ι s (L t, w, e) := by
  have h : L ((A.precomp L).inv (θ e).1).1 = (A.inv (θ e).1).1 := L.apply_symm_apply _
  rw [rot_apply, rot_apply, ← h]
  change (A.toFun (L (Real.cos s • t + Real.sin s • ((A.precomp L).inv (θ e).1).1), _),
    ι.symm (B.toFun (L (Real.sin s • t - Real.cos s • ((A.precomp L).inv (θ e).1).1), w, _))) = _
  rw [map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  rfl

theorem rotInv_precomp (A : Frame E V' U' CA) (B : Frame E V U CB) (θ : S ≃L[ℝ] CA × U)
    (ι : Xt ≃L[ℝ] CB) (L : E₂ ≃L[ℝ] E) (s : ℝ) (c : CA × Xt) :
    (A.precomp L).rotInv (B.precomp L) θ ι s c =
      (L.symm (A.rotInv B θ ι s c).1, (A.rotInv B θ ι s c).2) := by
  obtain ⟨a, x⟩ := c
  have h₁ : ((A.precomp L).inv a).1 = L.symm (A.inv a).1 := rfl
  have h₂ : ((B.precomp L).inv (ι x)).1 = L.symm (B.inv (ι x)).1 := rfl
  have h₃ : ((A.precomp L).inv a).2 = (A.inv a).2 := rfl
  have h₄ : ((B.precomp L).inv (ι x)).2 = (B.inv (ι x)).2 := rfl
  rw [rotInv_apply, rotInv_apply, h₁, h₂, h₃, h₄]
  refine Prod.ext ?_ (Prod.ext rfl (congrArg θ.symm (Prod.ext ?_ rfl)))
  · change _ = L.symm (Real.cos s • (A.inv a).1 + Real.sin s • (B.inv (ι x)).1)
    rw [map_add, map_smul, map_smul]
  · change A.toFun (L (Real.sin s • L.symm (A.inv a).1 - Real.cos s • L.symm (B.inv (ι x)).1), _) =
      A.toFun _
    rw [map_sub, map_smul, map_smul, L.apply_symm_apply, L.apply_symm_apply]
    rfl

theorem conj_precomp (A : Frame E V' U' CA) (L : E₂ ≃L[ℝ] E)
    (M : (V' × U' × Xt) →L[ℝ] V' × U' × Xt) : (A.precomp L).conj M = A.conj M := by
  refine ContinuousLinearMap.ext fun ⟨a, x⟩ => ?_
  change (A.toFun (L (L.symm (A.inv a).1), (M ((A.inv a).2.1, (A.inv a).2.2, x)).1,
    (M ((A.inv a).2.1, (A.inv a).2.2, x)).2.1), _) = _
  rw [L.apply_symm_apply]
  rfl

theorem swHom_congr (A : Frame E V' U' CA) (B : Frame E V U CB) (A₂ : Frame E₂ V' U' CA)
    (B₂ : Frame E₂ V U CB) (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB) (D : E →L[ℝ] E₂)
    (hp : B.proj = B₂.proj) (hA : ∀ t v u, A.toFun (t, v, u) = A₂.toFun (D t, v, u))
    (hB : ∀ t w u, B.toFun (t, w, u) = B₂.toFun (D t, w, u)) :
    A.swHom B θ ι = A₂.swHom B₂ θ ι := by
  refine ContinuousLinearMap.ext fun ⟨v, u, x⟩ => ?_
  have h : B₂.inv (ι x) = (D (B.inv (ι x)).1, (B.inv (ι x)).2) := by
    have h₁ : B₂.toFun (D (B.inv (ι x)).1, (B.inv (ι x)).2) = ι x := by
      refine (hB _ _ _).symm.trans ?_
      exact B.apply_inv _
    rw [← h₁]
    refine (B₂.inv_apply _ (B.inv (ι x)).2.1 (B.inv (ι x)).2.2).trans ?_
    rw [← hp, B.proj_inv, h₁]
  rw [swHom_apply, swHom_apply, h]
  dsimp only
  rw [← map_neg, ← hA]

theorem rot_std {C' C : Type*} [NormedAddCommGroup C'] [NormedSpace ℝ C']
    [NormedAddCommGroup C] [NormedSpace ℝ C] (A : Frame E V' U' (E₂ × C' × U'))
    (B : Frame E V U (E₂ × C × U)) (θ : S ≃L[ℝ] (E₂ × C' × U') × U) (ι : Xt ≃L[ℝ] E₂ × C × U)
    (δ : E →L[ℝ] E₂) (T' : V' →L[ℝ] C') (T : V →L[ℝ] C)
    (hA : ∀ t v u, A.toFun (t, v, u) = (δ t, T' v, u))
    (hB : ∀ t w u, B.toFun (t, w, u) = (δ t, T w, u)) (s : ℝ) (t : E) (w : V) (e : S) :
    A.rot B θ ι s (t, w, e) =
      (idFrame E₂ C' U').rot (idFrame E₂ C U) θ ι s (δ t, T w, e) := by
  have h : (δ (A.inv (θ e).1).1, T' (A.inv (θ e).1).2.1, (A.inv (θ e).1).2.2) = (θ e).1 := by
    rw [← hA]
    exact A.apply_inv _
  rw [rot_apply, rot_apply]
  change _ = ((Real.cos s • δ t + Real.sin s • (θ e).1.1, (θ e).1.2),
    ι.symm (Real.sin s • δ t - Real.cos s • (θ e).1.1, T w, (θ e).2))
  generalize A.inv (θ e).1 = z at h ⊢
  rw [hA, hB, ← h]
  simp only [map_add, map_sub, map_smul]

end Frame

end Frames

section Continuity

variable {X E U' V' U V CA CB Xt S : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U'] [NormedSpace ℝ U']
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup CA] [NormedSpace ℝ CA]
  [NormedAddCommGroup CB] [NormedSpace ℝ CB] [NormedAddCommGroup Xt] [NormedSpace ℝ Xt]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

namespace Frame

variable {A : X → Frame E V' U' CA} {B : X → Frame E V U CB} {x₀ : X}
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ U]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ CA] [FiniteDimensional ℝ Xt] [FiniteDimensional ℝ S]

theorem continuousAt_inv (hA : ContinuousAt (fun x => (A x).toFun) x₀)
    (hp : ContinuousAt (fun x => (A x).proj) x₀) : ContinuousAt (fun x => (A x).inv) x₀ := by
  set P : X → (E × V' × U') →L[ℝ] E × V' × U' := fun x =>
    (ContinuousLinearMap.id ℝ E).prodMap ((A x).proj.prodMap (ContinuousLinearMap.id ℝ U'))
    with hP
  have hPc : ContinuousAt P x₀ := continuousAt_clm_apply.2 fun ⟨t, v, u⟩ =>
    continuousAt_const.prodMk ((hp.clm_apply continuousAt_const).prodMk continuousAt_const)
  refine continuousAt_of_comp_eq hA hPc (fun c => ⟨(A x₀).inv c, (A x₀).apply_inv c⟩)
    (Eventually.of_forall fun x => ContinuousLinearMap.ext fun ⟨t, v, u⟩ => ?_)
  exact (A x).inv_apply t v u

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ CA] [FiniteDimensional ℝ S] in
theorem continuousAt_swHom (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)
    (hA : ContinuousAt (fun x => (A x).toFun) x₀) (hB : ContinuousAt (fun x => (B x).inv) x₀) :
    ContinuousAt (fun x => (A x).swHom (B x) θ ι) x₀ := by
  refine continuousAt_clm_apply.2 fun ⟨v, u, r⟩ => ?_
  have hz : ContinuousAt (fun x => (B x).inv (ι r)) x₀ := hB.clm_apply continuousAt_const
  refine hz.snd.fst.prodMk (θ.symm.continuous.continuousAt.comp ?_)
  exact (hA.clm_apply (hz.fst.neg.prodMk continuousAt_const)).prodMk hz.snd.snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ U] [FiniteDimensional ℝ CA] [FiniteDimensional ℝ Xt] in
theorem continuousAt_swInv (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)
    (hA : ContinuousAt (fun x => (A x).inv) x₀) (hB : ContinuousAt (fun x => (B x).toFun) x₀) :
    ContinuousAt (fun x => (A x).swInv (B x) θ ι) x₀ := by
  refine continuousAt_clm_apply.2 fun ⟨w, e⟩ => ?_
  have hz : ContinuousAt (fun x => (A x).inv (θ e).1) x₀ := hA.clm_apply continuousAt_const
  refine hz.snd.fst.prodMk (hz.snd.snd.prodMk (ι.symm.continuous.continuousAt.comp ?_))
  exact hB.clm_apply (hz.fst.neg.prodMk continuousAt_const)

omit [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ U] [FiniteDimensional ℝ CA] [FiniteDimensional ℝ Xt] in
theorem continuousAt_rot {τ : X → ℝ} (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)
    (hτ : ContinuousAt τ x₀) (hA : ContinuousAt (fun x => (A x).toFun) x₀)
    (hAi : ContinuousAt (fun x => (A x).inv) x₀) (hB : ContinuousAt (fun x => (B x).toFun) x₀) :
    ContinuousAt (fun x => (A x).rot (B x) θ ι (τ x)) x₀ := by
  refine continuousAt_clm_apply.2 fun ⟨t, w, e⟩ => ?_
  have hz : ContinuousAt (fun x => (A x).inv (θ e).1) x₀ := hAi.clm_apply continuousAt_const
  have hc : ContinuousAt (fun x => Real.cos (τ x)) x₀ := Real.continuous_cos.continuousAt.comp hτ
  have hs : ContinuousAt (fun x => Real.sin (τ x)) x₀ := Real.continuous_sin.continuousAt.comp hτ
  refine (hA.clm_apply (((hc.smul continuousAt_const).add (hs.smul hz.fst)).prodMk
    hz.snd)).prodMk (ι.symm.continuous.continuousAt.comp ?_)
  exact hB.clm_apply (((hs.smul continuousAt_const).sub (hc.smul hz.fst)).prodMk
    continuousAt_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ S] in
theorem continuousAt_rotInv {τ : X → ℝ} (θ : S ≃L[ℝ] CA × U) (ι : Xt ≃L[ℝ] CB)
    (hτ : ContinuousAt τ x₀) (hA : ContinuousAt (fun x => (A x).toFun) x₀)
    (hAi : ContinuousAt (fun x => (A x).inv) x₀) (hBi : ContinuousAt (fun x => (B x).inv) x₀) :
    ContinuousAt (fun x => (A x).rotInv (B x) θ ι (τ x)) x₀ := by
  refine continuousAt_clm_apply.2 fun ⟨a, r⟩ => ?_
  have hza : ContinuousAt (fun x => (A x).inv a) x₀ := hAi.clm_apply continuousAt_const
  have hzb : ContinuousAt (fun x => (B x).inv (ι r)) x₀ := hBi.clm_apply continuousAt_const
  have hc : ContinuousAt (fun x => Real.cos (τ x)) x₀ := Real.continuous_cos.continuousAt.comp hτ
  have hs : ContinuousAt (fun x => Real.sin (τ x)) x₀ := Real.continuous_sin.continuousAt.comp hτ
  refine ((hc.smul hza.fst).add (hs.smul hzb.fst)).prodMk (hzb.snd.fst.prodMk
    (θ.symm.continuous.continuousAt.comp ?_))
  exact (hA.clm_apply (((hs.smul hza.fst).sub (hc.smul hzb.fst)).prodMk hza.snd)).prodMk
    hzb.snd.snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ U'] [FiniteDimensional ℝ V'] in
theorem continuousAt_conj {M : X → (V' × U' × Xt) →L[ℝ] V' × U' × Xt}
    (hA : ContinuousAt (fun x => (A x).toFun) x₀) (hAi : ContinuousAt (fun x => (A x).inv) x₀)
    (hM : ContinuousAt M x₀) : ContinuousAt (fun x => (A x).conj (M x)) x₀ := by
  refine continuousAt_clm_apply.2 fun ⟨a, r⟩ => ?_
  have hz : ContinuousAt (fun x => (A x).inv a) x₀ := hAi.clm_apply continuousAt_const
  have hm : ContinuousAt (fun x => M x (((A x).inv a).2.1, ((A x).inv a).2.2, r)) x₀ :=
    hM.clm_apply (hz.snd.fst.prodMk (hz.snd.snd.prodMk continuousAt_const))
  exact (hA.clm_apply (hz.fst.prodMk (hm.fst.prodMk hm.snd.fst))).prodMk hm.snd.snd

end Frame

end Continuity

end Novikov.WallSurgery.Tori
