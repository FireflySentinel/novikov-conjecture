module

public import Novikov.HomotopySphere.Framed.Obstruction.SParallel

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Novikov.ThomSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

open SmoothCobordism (closedModel)

universe u

section Reverse

variable {q s k : ℕ}

def signMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal fun i => if i.val = 0 then -1 else 1

theorem signMatrix_transpose_mul (k : ℕ) : (signMatrix k).transpose * signMatrix k = 1 := by
  rw [signMatrix, diagonal_transpose, diagonal_mul_diagonal]
  refine (congrArg diagonal (funext fun i => ?_)).trans diagonal_one
  split_ifs <;> norm_num

theorem det_signMatrix (hk : 0 < k) : (signMatrix k).det = -1 := by
  have e : ∀ i : Fin k, (if i.val = 0 then (-1 : ℝ) else 1) =
      if i = ⟨0, hk⟩ then -1 else 1 := fun i => by
    simp only [Fin.ext_iff]
  rw [signMatrix, det_diagonal, Finset.prod_congr rfl fun i _ => e i,
    Finset.prod_ite_eq' Finset.univ (⟨0, hk⟩ : Fin k) fun _ => (-1 : ℝ)]
  exact ite_eq_left (Finset.mem_univ _)

def reverseFrame (A : Frame q k) : Frame q k :=
  ⟨A.1 * signMatrix k, by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1.transpose, A.2, Matrix.one_mul,
      signMatrix_transpose_mul]⟩

def reversePlane : C(OrientedPlane q k, OrientedPlane q k) :=
  ⟨Quotient.map reverseFrame (fun A B h => by
    obtain ⟨g, hg, h⟩ := h
    obtain ⟨hg1, hg2⟩ := mem_specialOrthogonalGroup_iff.mp hg
    set d := signMatrix k with hd
    have hdd : d.transpose * d = 1 := signMatrix_transpose_mul k
    have hdd' : d * d.transpose = 1 := mul_eq_one_comm.mp hdd
    have hgo : g.transpose * g = 1 := (mem_orthogonalGroup_iff' (Fin k) ℝ).mp hg1
    refine ⟨d.transpose * g * d, mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr ?_, ?_⟩, ?_⟩
    · change (d.transpose * g * d).transpose * (d.transpose * g * d) = 1
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc d.transpose * (g.transpose * d) * (d.transpose * g * d)
          = d.transpose * (g.transpose * (d * d.transpose) * g) * d := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hdd', Matrix.mul_one, hgo, Matrix.mul_one, hdd]
    · rw [det_mul, det_mul, det_transpose, hg2, mul_one]
      have h1 := congrArg det hdd
      rwa [det_mul, det_transpose, det_one] at h1
    · change B.1 * d = A.1 * d * (d.transpose * g * d)
      rw [h, Matrix.mul_assoc A.1 d, ← Matrix.mul_assoc d, ← Matrix.mul_assoc d, hdd',
        Matrix.one_mul, ← Matrix.mul_assoc]),
  Continuous.quotient_map' (Continuous.subtype_mk
    (continuous_subtype_val.matrix_mul continuous_const) _) _⟩

theorem projection_reversePlane (P : OrientedPlane q k) :
    (reversePlane P).projection = P.projection := by
  induction P using Quotient.inductionOn with
  | h A =>
    change frameProjection (A.1 * signMatrix k) = frameProjection A.1
    have e : (A.1 * signMatrix k) * (A.1 * signMatrix k).transpose = A.1 * A.1.transpose := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (signMatrix k),
        mul_eq_one_comm.mp (signMatrix_transpose_mul k), Matrix.one_mul]
    unfold frameProjection
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := DFunLike.congr_fun (frameMap_mul (A.1 * signMatrix k)
      (A.1 * signMatrix k).transpose) v
    have h2 := DFunLike.congr_fun (frameMap_mul A.1 A.1.transpose) v
    rw [e] at h1
    exact h1.symm.trans h2

theorem reversePlane_ne (hk : 0 < k) (P : OrientedPlane q k) : reversePlane P ≠ P := by
  induction P using Quotient.inductionOn with
  | h A =>
    intro h
    obtain ⟨g, hg, e⟩ := Quotient.exact h
    have e' : A.1 = A.1 * signMatrix k * g := e
    have h1 := congrArg (A.1.transpose * ·) e'
    simp only [Matrix.mul_assoc] at h1
    rw [A.2, ← Matrix.mul_assoc A.1.transpose, A.2, Matrix.one_mul] at h1
    have h2 := congrArg det h1
    rw [det_one, det_mul, det_signMatrix hk,
      (mem_specialOrthogonalGroup_iff.mp hg).2] at h2
    norm_num at h2

end Reverse

theorem eq_or_eq_reverse_of_projection {q s k : ℕ} (h : s + k = q) (hk : 0 < k)
    {B : Matrix (Fin q) (Fin s) ℝ} (hB : Injective B.mulVec) (P : OrientedPlane q k)
    (hP : ∀ v, P.projection (WithLp.toLp 2 (B *ᵥ v)) = 0) :
    P = orientedComplement h hk B hB ∨ P = reversePlane (orientedComplement h hk B hB) := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective P
  obtain ⟨A₀, hA₀⟩ := exists_isOrientedComplement h hk hB
  rw [orientedComplement_eq h hk hB hA₀]
  have horth : B.transpose * A.1 = 0 := by
    have h1 : A.1.transpose * B = 0 := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      rw [zero_mulVec, ← mulVec_mulVec]
      have h2 := hP (Pi.single i 1)
      change frameMap A.1 (frameMap A.1.transpose (WithLp.toLp 2 (B *ᵥ Pi.single i 1))) = 0 at h2
      have h3 := congrArg (frameMap A.1.transpose) h2
      have e : ∀ z, frameMap A.1.transpose (frameMap A.1 z) = z := by
        intro z
        have h4 := DFunLike.congr_fun (frameMap_mul A.1.transpose A.1) z
        rw [A.2, frameMap_one] at h4
        exact h4.symm
      rw [e, map_zero] at h3
      exact congrArg WithLp.ofLp h3
    have h2 := congrArg Matrix.transpose h1
    rwa [transpose_mul, transpose_transpose, transpose_zero] at h2
  obtain ⟨g, hg, hgg, -⟩ := exists_transition_of_isOrientedComplement h hA₀ horth
  have hdet : g.det * g.det = 1 := by
    have := congrArg det hgg
    rwa [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.mp hdet with h1 | h1
  · left
    exact (Quotient.sound (s := frameSetoid q k) (a := A₀) (b := A)
      ⟨g, mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr hgg, h1⟩, hg⟩).symm
  · right
    set d := signMatrix k with hd
    have hdd : d.transpose * d = 1 := signMatrix_transpose_mul k
    have hdd' : d * d.transpose = 1 := mul_eq_one_comm.mp hdd
    set g' := d.transpose * g with hg'
    have hAg : A.1 = (reverseFrame A₀).1 * g' := by
      change A.1 = A₀.1 * d * (d.transpose * g)
      rw [hg, Matrix.mul_assoc, ← Matrix.mul_assoc d, hdd', Matrix.one_mul]
    have hg'o : g'.transpose * g' = 1 := by
      rw [hg', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc d, hdd',
        Matrix.one_mul, hgg]
    have hg'd : g'.det = 1 := by
      rw [hg', det_mul, det_transpose, det_signMatrix hk, h1]
      norm_num
    exact (Quotient.sound (s := frameSetoid q k) (a := reverseFrame A₀) (b := A)
      ⟨g', mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr hg'o, hg'd⟩, hAg⟩).symm

theorem exists_isNormalGaussMap {m r q k : ℕ} {H : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (Fin m → ℝ) H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold J ∞ X] [SimplyConnectedSpace X] (D : GaussDatum J X r q) (h : m + r + k = q)
    (hk : 0 < k) : ∃ γ : C(X, OrientedPlane q k), IsNormalGaussMap D γ := by
  have : LocallyPathConnectedSpace (range J) := J.convex_range.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace H :=
    J.isClosedEmbedding.isEmbedding.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace H X
  set E : Type _ := {p : X × OrientedPlane q k //
    ∀ v, p.2.projection (WithLp.toLp 2 (D.toFun p.1 v)) = 0} with hE
  set pr : E → X := fun z => z.1.1 with hpr
  have hprc : Continuous pr := continuous_fst.comp continuous_subtype_val
  have local_ : ∀ x₀ : X, ∃ U : Set X, x₀ ∈ U ∧ IsOpen U ∧ ∃ sec : U → OrientedPlane q k,
      Continuous sec ∧ ∀ (x : U) (P : OrientedPlane q k),
        (∀ v, P.projection (WithLp.toLp 2 (D.toFun x.1 v)) = 0) ↔
          P = sec x ∨ P = reversePlane (sec x) := by
    intro x₀
    set e := trivializationAt (Fin m → ℝ) (TangentSpace J : X → Type _) x₀ with he
    refine ⟨e.baseSet, FiberBundle.mem_baseSet_trivializationAt' x₀, e.open_baseSet, ?_⟩
    set t : X → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := fun x => e.symmL ℝ x with ht
    have hti : ∀ x ∈ e.baseSet, Injective (t x) := by
      intro x hx v w hvw
      have h1 := congrArg (e.continuousLinearMapAt ℝ x)
        (show e.symmL ℝ x v = e.symmL ℝ x w from hvw)
      rwa [e.continuousLinearMapAt_symmL hx, e.continuousLinearMapAt_symmL hx] at h1
    have hts : ∀ x ∈ e.baseSet, Surjective (t x) := fun x hx v =>
      ⟨e.continuousLinearMapAt ℝ x v, e.symmL_continuousLinearMapAt hx v⟩
    set L : X → ((Fin (m+r)) → ℝ) →L[ℝ] (Fin q → ℝ) := fun x => (D.toFun x).comp
      (((t x).prodMap (ContinuousLinearMap.id ℝ (Fin r → ℝ))).comp
        ((appendEquiv m r).symm : (Fin (m+r) → ℝ) →L[ℝ] (Fin m → ℝ) × (Fin r → ℝ))) with hL
    set B : X → Matrix (Fin q) (Fin (m+r)) ℝ := fun x => LinearMap.toMatrix' (L x).toLinearMap
      with hB
    have hBv : ∀ x v, B x *ᵥ v = D.toFun x (t x ((appendEquiv m r).symm v).1,
        ((appendEquiv m r).symm v).2) := by
      intro x v
      rw [hB]
      dsimp only
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    have hBi : ∀ x ∈ e.baseSet, Injective (B x).mulVec := by
      intro x hx v w hvw
      rw [hBv, hBv] at hvw
      obtain ⟨h1, h2⟩ := Prod.mk.inj (D.injective x hvw)
      exact (appendEquiv m r).symm.injective (Prod.ext (hti x hx h1) h2)
    have hsec : ∀ v : Fin m → ℝ, ContinuousOn
        (fun x => (⟨x, t x v⟩ : TangentBundle J X)) e.baseSet := by
      intro v
      have h1 : ContinuousOn (fun x => e.toOpenPartialHomeomorph.symm (x, v)) e.baseSet := by
        refine e.toOpenPartialHomeomorph.continuousOn_symm.comp
          (continuousOn_id.prodMk continuousOn_const) fun x hx => ?_
        rw [e.target_eq]
        exact ⟨hx, mem_univ _⟩
      refine h1.congr fun x hx => ?_
      rw [show t x v = e.symm x v from e.symmL_apply (R := ℝ) hx v]
      exact e.mk_symm hx v
    have hBc : ContinuousOn B e.baseSet := by
      refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
      set z := (appendEquiv m r).symm (Pi.single i 1) with hz
      have h2 : ContinuousOn (fun x => ((⟨x, t x z.1⟩ : TangentBundle J X), z.2)) e.baseSet :=
        (hsec z.1).prodMk continuousOn_const
      have h3 := (continuous_apply a).comp_continuousOn
        (D.continuous_toFun.comp_continuousOn h2)
      refine h3.congr fun x _ => ?_
      rw [hB]
      dsimp only
      rw [LinearMap.toMatrix'_apply]
      rfl
    have h' : m + r + k = q := h
    refine ⟨fun x => orientedComplement h' hk (B x.1) (hBi x.1 x.2), ?_, fun x P => ?_⟩
    · exact continuous_orientedComplement h' hk (fun x : e.baseSet => B x.1)
        (continuousOn_iff_continuous_domRestrict.1 hBc) fun x => hBi x.1 x.2
    · have himg : ∀ w, ∃ v, B x.1 *ᵥ v = D.toFun x.1 w := by
        intro w
        obtain ⟨v₁, hv₁⟩ := hts x.1 x.2 w.1
        refine ⟨appendEquiv m r (v₁, w.2), ?_⟩
        rw [hBv, ContinuousLinearEquiv.symm_apply_apply]
        dsimp only
        rw [hv₁]
      have hnorm : ∀ v, (orientedComplement h' hk (B x.1) (hBi x.1 x.2)).projection
          (WithLp.toLp 2 (B x.1 *ᵥ v)) = 0 := by
        intro v
        obtain ⟨A, hA⟩ := exists_isOrientedComplement h' hk (hBi x.1 x.2)
        rw [orientedComplement_eq h' hk (hBi x.1 x.2) hA]
        change frameMap A.1 (frameMap A.1.transpose (WithLp.toLp 2 (B x.1 *ᵥ v))) = 0
        have h4 : frameMap A.1.transpose (WithLp.toLp 2 (B x.1 *ᵥ v)) = 0 := by
          change WithLp.toLp 2 (A.1.transpose *ᵥ (B x.1 *ᵥ v)) = 0
          have h3 := congrArg Matrix.transpose hA.orthogonal
          rw [transpose_mul, transpose_transpose, transpose_zero] at h3
          rw [mulVec_mulVec, h3, zero_mulVec]
          rfl
        rw [h4, map_zero]
      constructor
      · intro hP
        refine eq_or_eq_reverse_of_projection h' hk (hBi x.1 x.2) P fun v => ?_
        rw [hBv]
        exact hP _
      · intro hP w
        obtain ⟨v, hv⟩ := himg w
        rw [← hv]
        rcases hP with rfl | rfl
        · exact hnorm v
        · rw [projection_reversePlane]
          exact hnorm v
  have hcov : IsCoveringMap pr := by
    intro x₀
    obtain ⟨U, hx₀, hU, sec, hσ, hfib⟩ := local_ x₀
    have even : IsEvenlyCovered pr x₀ Bool := by
      refine ⟨inferInstance, U, hx₀, hU, hU.preimage hprc, ?_⟩
      classical
      set secP : U → E := fun x => ⟨(x.1, sec x), (hfib x _).2 (Or.inl rfl)⟩ with hsecP
      set secM : U → E := fun x => ⟨(x.1, reversePlane (sec x)), (hfib x _).2 (Or.inr rfl)⟩ with hsecM
      set W := pr ⁻¹' U with hW
      set up : W → U := fun z => ⟨pr z.1, z.2⟩ with hup
      have hupc : Continuous up := (hprc.comp continuous_subtype_val).subtype_mk _
      set S : Set W := {z | z.1.1.2 = sec (up z)} with hS
      have hsnd : Continuous fun z : W => z.1.1.2 :=
        continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
      have hSc : IsClosed S := isClosed_eq hsnd (hσ.comp hupc)
      have hSo : IsOpen S := by
        have e : Sᶜ = {z : W | z.1.1.2 = reversePlane (sec (up z))} := by
          ext z
          have h1 := (hfib (up z) z.1.1.2).1 z.1.2
          constructor
          · intro hz
            exact h1.resolve_left hz
          · intro hz hz'
            exact reversePlane_ne hk (sec (up z)) (hz.symm.trans hz')
        rw [← isClosed_compl_iff, e]
        exact isClosed_eq hsnd (reversePlane.continuous.comp (hσ.comp hupc))
      have hbool : Continuous fun z : W => decide (z ∈ S) := by
        refine continuous_discrete_rng.2 fun b => ?_
        cases b
        · have e : (fun z : W => decide (z ∈ S)) ⁻¹' {false} = Sᶜ := by
            ext z
            simp
          rw [e]
          exact hSc.isOpen_compl
        · have e : (fun z : W => decide (z ∈ S)) ⁻¹' {true} = S := by
            ext z
            simp
          rw [e]
          exact hSo
      set back : U × Bool → W := fun p => bif p.2 then ⟨secP p.1, p.1.2⟩ else ⟨secM p.1, p.1.2⟩
        with hback
      have hbackc : Continuous back := by
        refine continuous_prod_of_discrete_right.2 fun b => ?_
        cases b
        · refine (Continuous.subtype_mk ?_ _ : Continuous fun x : U => (⟨secM x, x.2⟩ : W))
          exact (continuous_subtype_val.prodMk (reversePlane.continuous.comp hσ)).subtype_mk _
        · refine (Continuous.subtype_mk ?_ _ : Continuous fun x : U => (⟨secP x, x.2⟩ : W))
          exact (continuous_subtype_val.prodMk hσ).subtype_mk _
      refine ⟨⟨⟨fun z => (up z, decide (z ∈ S)), back, fun z => ?_, fun p => ?_⟩,
        hupc.prodMk hbool, hbackc⟩, fun z => rfl⟩
      · have h1 := (hfib (up z) z.1.1.2).1 z.1.2
        by_cases hz : z ∈ S
        · rw [hback]
          dsimp only
          rw [decide_eq_true hz, Bool.cond_true]
          exact Subtype.ext (Subtype.ext (Prod.ext rfl hz.symm))
        · rw [hback]
          dsimp only
          rw [decide_eq_false hz, Bool.cond_false]
          exact Subtype.ext (Subtype.ext (Prod.ext rfl (h1.resolve_left hz).symm))
      · obtain ⟨x, b⟩ := p
        cases b
        · have hn : back (x, false) ∉ S := fun h =>
            reversePlane_ne hk (sec x) h
          exact Prod.ext rfl (decide_eq_false hn)
        · have hy : back (x, true) ∈ S := rfl
          exact Prod.ext rfl (decide_eq_true hy)
    exact even.to_isEvenlyCovered_preimage
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨U, hx₀, -, sec, -, hfib⟩ := local_ x₀
  set z₀ : E := ⟨(x₀, sec ⟨x₀, hx₀⟩), (hfib ⟨x₀, hx₀⟩ _).2 (Or.inl rfl)⟩ with hz₀
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ z₀ rfl
  refine ⟨⟨fun x => (F x).1.2,
    continuous_snd.comp (continuous_subtype_val.comp F.continuous)⟩, fun x v => ?_⟩
  have e : (F x).1.1 = x := congrFun hF x
  have h1 := (F x).2 v
  rwa [e] at h1

def flipDatum {n q : ℕ} {M : OrientedHomotopySphere.{u} n}
    (D : GaussDatum (closedModel n) M.space 3 q) : GaussDatum (closedModel n) M.space 3 q where
  toFun x := (D.toFun x).comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap
    (ContinuousLinearMap.pi fun i : Fin 3 =>
      (if i = 0 then (-1 : ℝ) else 1) • ContinuousLinearMap.proj i))
  injective x a b hab := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (D.injective x hab)
    refine Prod.ext h1 (funext fun i => ?_)
    have h3 := congrFun h2 i
    change (if i = 0 then (-1 : ℝ) else 1) * a.2 i = (if i = 0 then (-1 : ℝ) else 1) * b.2 i at h3
    refine mul_left_cancel₀ ?_ h3
    split_ifs <;> norm_num
  continuous_toFun := by
    have h : Continuous fun w : Fin 3 → ℝ => fun i : Fin 3 =>
        (if i = 0 then (-1 : ℝ) else 1) * w i :=
      continuous_pi fun i => continuous_const.mul (continuous_apply i)
    exact D.continuous_toFun.comp (continuous_fst.prodMk (h.comp continuous_snd))

theorem homotopic_stableGaussMap_of_isNormal {n : ℕ} [NeZero n] {M : OrientedHomotopySphere.{u} n}
    (D : GaussDatum (closedModel n) M.space 3 (2*n+6)) (γ : C(M.space, ObstructionPlane n))
    (hγ : IsNormalGaussMap (D.stabilize (2*n+6)) γ) : γ.Homotopic (stableGaussMap D) := by
  have h1n : 1 ≤ n := NeZero.one_le
  have := M.pathConnectedSpace h1n
  set D' := D.stabilize (2*n+6) with hD'
  have hsk : n + 3 + (3*n+9) = 2*n+6 + (2*n+6) := by omega
  have hk : 0 < 3*n+9 := by omega
  set g := stableGaussMap D with hg
  have dich : ∀ x, γ x = g x ∨ γ x = reversePlane (g x) := by
    intro x
    obtain ⟨hφ, hx, -, -⟩ := positiveChart_spec M h1n x
    have hBi := injective_chartMatrix D' hφ hx
    refine eq_or_eq_reverse_of_projection hsk hk hBi (γ x) fun v => ?_
    unfold GaussDatum.chartMatrix
    rw [LinearMap.toMatrix'_mulVec]
    exact hγ x _
  have hne : ∀ x, g x ≠ reversePlane (g x) := fun x h => reversePlane_ne hk (g x) h.symm
  have hclosed : ∀ f : C(M.space, ObstructionPlane n), IsClosed {x | γ x = f x} := fun f =>
    isClosed_eq γ.continuous f.continuous
  have hall : (∀ x, γ x = g x) ∨ ∀ x, γ x = reversePlane (g x) := by
    set S := {x | γ x = g x} with hS
    have hSo : IsOpen S := by
      have e : Sᶜ = {x | γ x = (reversePlane.comp g) x} := by
        ext x
        constructor
        · intro hx
          exact (dich x).resolve_left hx
        · intro hx hx'
          exact hne x (hx'.symm.trans hx)
      rw [← isClosed_compl_iff, e]
      exact hclosed _
    rcases isClopen_iff.1 ⟨hclosed g, hSo⟩ with h | h
    · right
      intro x
      refine (dich x).resolve_left fun hx => ?_
      have : x ∈ {x | γ x = g x} := hx
      rw [h] at this
      exact this
    · left
      intro x
      change x ∈ {x | γ x = g x}
      rw [h]
      exact mem_univ x
  rcases hall with h | h
  · have e : γ = g := ContinuousMap.ext h
    rw [e]
  · have hflip : γ = stableGaussMap (flipDatum D) := by
      refine ContinuousMap.ext fun x => ?_
      obtain ⟨hφ, hx, -, -⟩ := positiveChart_spec M h1n x
      set φ := positiveChart M h1n x with hφd
      have hBi := injective_chartMatrix D' hφ hx
      obtain ⟨A, hA⟩ := exists_isOrientedComplement hsk hk hBi
      have hgx : g x = Quotient.mk (frameSetoid _ _) A :=
        orientedComplement_eq hsk hk hBi hA
      rw [h x, hgx]
      set F : (Fin (n+3) → ℝ) →L[ℝ] (Fin (n+3) → ℝ) :=
        (appendEquiv n 3 : ((Fin n → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (Fin (n+3) → ℝ)).comp
          (((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prodMap
            (ContinuousLinearMap.pi fun i : Fin 3 =>
              (if i = 0 then (-1 : ℝ) else 1) • ContinuousLinearMap.proj i)).comp
            ((appendEquiv n 3).symm : (Fin (n+3) → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin 3 → ℝ))) with hF
      set G : Matrix (Fin (n+3)) (Fin (n+3)) ℝ := LinearMap.toMatrix' F.toLinearMap with hG
      have hGv : ∀ v, G *ᵥ v = F v := fun v => by
        rw [hG, LinearMap.toMatrix'_mulVec]
        rfl
      have hGdet : G.det = -1 := by
        have hdiag : G = diagonal fun i : Fin (n+3) => if i.val = n then -1 else 1 := by
          refine Matrix.mulVec_injective (funext fun v => funext fun i => ?_)
          rw [hGv, mulVec_diagonal]
          change appendEquiv n 3 (((appendEquiv n 3).symm v).1,
            fun j : Fin 3 => (if j = 0 then (-1 : ℝ) else 1) * ((appendEquiv n 3).symm v).2 j) i = _
          rw [appendEquiv_symm_apply, appendEquiv_apply]
          induction i using Fin.addCases with
          | left i =>
            rw [Fin.append_left, ite_eq_right (show ¬(Fin.castAdd 3 i).val = n from
              Nat.ne_of_lt i.isLt), one_mul]
          | right j =>
            rw [Fin.append_right]
            refine congrArg (· * v (Fin.natAdd n j)) (ite_congr (propext ?_) (fun _ => rfl)
              fun _ => rfl)
            rw [Fin.ext_iff]
            change j.val = 0 ↔ n + j.val = n
            omega
        have e : ∀ i : Fin (n+3), (if i.val = n then (-1 : ℝ) else 1) =
            if i = ⟨n, by omega⟩ then -1 else 1 := fun i => by
          simp only [Fin.ext_iff]
        rw [hdiag, det_diagonal, Finset.prod_congr rfl fun i _ => e i,
          Finset.prod_ite_eq' Finset.univ (⟨n, by omega⟩ : Fin (n+3)) fun _ => (-1 : ℝ)]
        exact ite_eq_left (Finset.mem_univ _)
      have hm : ((flipDatum D).stabilize (2*n+6)).chartMatrix M φ x =
          D'.chartMatrix M φ x * G := by
        refine Matrix.mulVec_injective (funext fun v => ?_)
        rw [← mulVec_mulVec, hGv]
        unfold GaussDatum.chartMatrix
        rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
        change D'.toFun x (chartInverseDeriv M φ x ((appendEquiv n 3).symm v).1,
            fun j : Fin 3 => (if j = 0 then (-1 : ℝ) else 1) * ((appendEquiv n 3).symm v).2 j) =
          D'.toFun x (chartInverseDeriv M φ x ((appendEquiv n 3).symm (F v)).1,
            ((appendEquiv n 3).symm (F v)).2)
        have e : (appendEquiv n 3).symm (F v) =
            (((appendEquiv n 3).symm v).1,
              fun j : Fin 3 => (if j = 0 then (-1 : ℝ) else 1) * ((appendEquiv n 3).symm v).2 j) :=
          (appendEquiv n 3).symm_apply_apply _
        rw [e]
      have hBi2 := injective_chartMatrix ((flipDatum D).stabilize (2*n+6)) hφ hx
      have hA2 : IsOrientedComplement hsk (((flipDatum D).stabilize (2*n+6)).chartMatrix M φ x)
          (reverseFrame A) := by
        refine ⟨?_, ?_⟩
        · change (((flipDatum D).stabilize (2*n+6)).chartMatrix M φ x).transpose *
            (A.1 * signMatrix (3*n+9)) = 0
          rw [hm, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
            (D'.chartMatrix M φ x).transpose, hA.orthogonal, Matrix.zero_mul, Matrix.mul_zero]
        · change 0 < (joinedMatrix hsk (((flipDatum D).stabilize (2*n+6)).chartMatrix M φ x)
            (A.1 * signMatrix (3*n+9))).det
          rw [hm, joinedMatrix_mul, hGdet, det_signMatrix hk]
          have := hA.det_pos
          linarith
      exact (orientedComplement_eq hsk hk hBi2 hA2).symm
    rw [hflip]
    exact homotopic_gaussMap_stabilize (flipDatum D) D h1n (by omega) (by omega)

end Novikov.HomotopySphere
