module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_dual_lefschetz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_commutator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.graded_raise_iterate
public import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.pointwise_hard_lefschetz
public import TauCeti.Algebra.Lie.Sl2.Associative
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_lefschetz_operator

public section

open TauCeti ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Iterated Lefschetz operator as a wedge power.** Applying the Lefschetz operator `j` times to a
real `p`-form `α` gives `ω ^ j ∧ α`, up to the reindexing `p + 2 j = 2 j + p` of the arguments. -/
theorem gradedRaiseIterate_kahlerLefschetzOperator_apply (J : AlmostComplexStructure V) (j p : ℕ)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) (w : Fin (p + 2 * j) → V) :
    gradedRaiseIterate (M := fun q => V [⋀^Fin q]→L[ℝ] ℝ)
        (fun q => kahlerLefschetzOperator J q) j p α w =
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgePow (alternatingFormEquiv V 2 J.kahlerForm) j) α (w ∘ Fin.cast (by omega)) := by
  set ω := alternatingFormEquiv V 2 J.kahlerForm with hω
  have hcast : ∀ (a b : ℕ) (h : a = b) (f : V [⋀^Fin a]→L[ℝ] ℝ) (v : Fin b → V),
      LinearEquiv.cast (R := ℝ) (M := fun q => V [⋀^Fin q]→L[ℝ] ℝ) h f v = f (v ∘ Fin.cast h) := by
    intro a b h; subst h; intro f v; rfl
  have hR : ∀ {a b l : ℕ} (h : a = b) (A : V [⋀^Fin b]→L[ℝ] ℝ) (B : V [⋀^Fin a]→L[ℝ] ℝ),
      (∀ w, A w = B (w ∘ Fin.cast h)) → ∀ (φ : V [⋀^Fin l]→L[ℝ] ℝ) (x : Fin (l + b) → V),
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ A x =
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ B
          (x ∘ Fin.cast (by omega)) := by
    intro a b l h A B hAB φ x
    subst h
    have : A = B := ContinuousAlternatingMap.ext fun w => hAB w
    subst this
    rfl
  have hmu : ∀ {k l : ℕ} (φ : V [⋀^Fin k]→L[ℝ] ℝ) (ψ : V [⋀^Fin l]→L[ℝ] ℝ),
      pairedWedge (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂ φ ψ =
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ := by
    intro k l φ ψ
    have e : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = ContinuousLinearMap.mul ℝ ℝ := by
      ext; simp
    have key : ∀ (m m' : ℝ →L[ℝ] ℝ →L[ℝ] ℝ), m = m' → ∀ hm hm',
        pairedWedge m hm φ ψ = pairedWedge m' hm' φ ψ := by
      rintro m _ rfl _ _; rfl
    exact key _ _ e _ _
  have hL : ∀ (q : ℕ) (β : V [⋀^Fin q]→L[ℝ] ℝ) (x : Fin (q + 2) → V),
      kahlerLefschetzOperator J q β x =
        pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ω β
          (x ∘ Fin.cast (Nat.add_comm 2 q)) := by
    intro q β x
    simp only [kahlerLefschetzOperator, LinearMap.coe_comp, LinearEquiv.coe_coe, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply]
    rw [hcast, hmu]
  induction j generalizing p with
  | zero =>
    show α w = _
    rw [pairedWedge_apply_zero_left]
    simp only [ContinuousLinearMap.mul_apply', wedgePow_zero_apply, one_mul]
    rfl
  | succ j ih =>
    show kahlerLefschetzOperator J (p + 2 * j)
      (gradedRaiseIterate (M := fun q => V [⋀^Fin q]→L[ℝ] ℝ)
        (fun q => kahlerLefschetzOperator J q) j p α) w = _
    rw [hL, hR (by omega) _ _ (ih p α), wedgePow_succ,
      pairedWedge_apply_of_left_eq_smul_cast _ _ (by omega : 2 + 2 * j = 2 * j + 2)
        ((-1 : ℝ) ^ (2 * j * 2))
        (fun v => pairedWedge_comm _ (fun a b => by simp [mul_comm]) _ _ v),
      pairedWedge_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) _ _
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (fun a b c => by simp [mul_assoc])]
    have : ((-1 : ℝ) ^ (2 * j * 2)) = 1 := Even.neg_one_pow ⟨2 * j, by ring⟩
    rw [this, one_smul]
    rfl

/-- **Lowering the top of an `sl₂`-string.** In a graded `sl₂`-setting (raising `E` of degree two,
lowering `F`, `[E, F] = p - n` on degree `p`), with `n = m + 1`: if `E ^ m x = t E ^ n y` for a
degree-two `x` and a degree-zero `y` (as elements of the total space), then
`E ^ m (F x) = n t E ^ m y`. -/
theorem gradedSl2_lower_raise_top {K : Type*} [Field K] [CharZero K]
    {M : ℕ → Type*} [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)] (n : ℕ)
    (E : ∀ p, M p →ₗ[K] M (p + 2)) (F : ∀ p, M (p + 2) →ₗ[K] M p)
    (h0 : ∀ x : M 0, F 0 (E 0 x) = (n : K) • x)
    (h1 : ∀ x : M 1, F 1 (E 1 x) = ((n : K) - 1) • x)
    (h2 : ∀ p (x : M (p + 2)),
      E p (F p x) - F (p + 2) (E (p + 2) x) = ((p : K) + 2 - n) • x)
    (m : ℕ) (hm : n = m + 1) (x : M 2) (y : M 0) (t : K)
    (hxy : (Pi.single (2 + 2 * m) (gradedRaiseIterate E m 2 x) : ∀ p, M p) =
      t • Pi.single (0 + 2 * n) (gradedRaiseIterate E n 0 y)) :
    gradedRaiseIterate E m 0 (F 0 x) = ((n : K) * t) • gradedRaiseIterate E m 0 y := by
  classical
  let Eh : Module.End K (∀ p, M p) := LinearMap.pi fun p =>
    match p with
    | 0 => 0
    | 1 => 0
    | q + 2 => (E q).comp (LinearMap.proj q)
  let Fh : Module.End K (∀ p, M p) := LinearMap.pi fun p => (F p).comp (LinearMap.proj (p + 2))
  let Hh : Module.End K (∀ p, M p) := LinearMap.pi fun p => (((p : K) - n) • LinearMap.proj p)
  have hE0 : ∀ x : ∀ p, M p, Eh x 0 = 0 := fun x => rfl
  have hE1 : ∀ x : ∀ p, M p, Eh x 1 = 0 := fun x => rfl
  have hE2 : ∀ (x : ∀ p, M p) q, Eh x (q + 2) = E q (x q) := fun x q => rfl
  have hF : ∀ (x : ∀ p, M p) p, Fh x p = F p (x (p + 2)) := fun x p => rfl
  have hH : ∀ (x : ∀ p, M p) p, Hh x p = ((p : K) - n) • x p := fun x p => rfl
  clear_value Eh Fh Hh
  have hEF : Eh * Fh - Fh * Eh = Hh := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, hF, hH]
    match p with
    | 0 => simp [hE0, hE2, h0]
    | 1 => simp [hE1, hE2, h1]; module
    | q + 2 =>
      rw [hE2, hE2, hF, h2 q (x (q + 2))]
      push_cast
      ring_nf
  have hHE : Hh * Eh - Eh * Hh = 2 • Eh := by
    refine LinearMap.ext fun x => funext fun p => ?_
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, hH,
      LinearMap.smul_apply, Pi.smul_apply]
    match p with
    | 0 => simp [hE0]
    | 1 => simp [hE1]
    | q + 2 =>
      rw [hE2, hE2, hH, map_smul]
      push_cast
      module
  have hEsingle : ∀ q (z : M q), Eh (Pi.single q z) = Pi.single (q + 2) (E q z) := by
    intro q z
    funext r
    match r with
    | 0 => rw [hE0]; simp
    | 1 => rw [hE1]; simp
    | s + 2 =>
      rw [hE2]
      by_cases hs : s = q
      · subst hs; simp
      · rw [Pi.single_eq_of_ne hs, _root_.map_zero, Pi.single_eq_of_ne (by omega)]
  have hiter : ∀ j p (z : M p),
      (Eh ^ j) (Pi.single p z) = Pi.single (p + 2 * j) (gradedRaiseIterate E j p z) := by
    intro j
    induction j with
    | zero => intro p z; rfl
    | succ j ih =>
      intro p z
      rw [pow_succ', mul_apply_eq_comp, ih, hEsingle]
      rfl
  have hHsingle : ∀ q (z : M q), Hh (Pi.single q z) = (((q : K) - n)) • Pi.single q z := by
    intro q z
    funext r
    rw [hH]
    by_cases hr : r = q
    · subst hr; simp
    · simp [Pi.single_eq_of_ne hr]
  have hFsingle0 : ∀ z : M 0, Fh (Pi.single 0 z) = 0 := by
    intro z; funext r; rw [hF]; simp
  have hFsingle2 : ∀ z : M 2, Fh (Pi.single 2 z) = Pi.single 0 (F 0 z) := by
    intro z; funext r; rw [hF]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [Pi.single_eq_of_ne (show r + 2 ≠ 2 by omega), _root_.map_zero, Pi.single_eq_of_ne hr]
  have hfe (k : ℕ) (z : ∀ p, M p) : Fh ((Eh ^ (k + 1)) z) =
      (Eh ^ (k + 1)) (Fh z) - ((k : K) + 1) • (Eh ^ k) (Hh z + (k : K) • z) := by
    have := congrArg (fun T : Module.End K (∀ p, M p) => T z)
      (TauCeti.Sl2.f_mul_e_pow_succ (E := Eh) (F := Fh) (H := Hh) hEF hHE k)
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.add_apply, natCast_apply_eq_smul, map_add, map_nsmul] at this
    rw [this, map_add, map_smul]
    module
  subst hm
  -- lower the left side
  have hL : Fh ((Eh ^ m) (Pi.single 2 x)) = Pi.single (0 + 2 * m) (gradedRaiseIterate E m 0 (F 0 x)) := by
    rw [← hiter, ← hFsingle2]
    cases m with
    | zero => rfl
    | succ k =>
      rw [hfe, hHsingle]
      have : ((2 : ℕ) : K) - ((k + 1 + 1 : ℕ) : K) = -(k : K) := by push_cast; ring
      rw [this, neg_smul, neg_add_cancel, _root_.map_zero, smul_zero, sub_zero]
  -- lower the right side
  have hR : Fh ((Eh ^ (m + 1)) (Pi.single 0 y)) =
      ((m + 1 : ℕ) : K) • Pi.single (0 + 2 * m) (gradedRaiseIterate E m 0 y) := by
    rw [hfe, hFsingle0, _root_.map_zero, zero_sub, hHsingle, ← hiter, ← add_smul, map_smul, smul_smul]
    rw [← neg_smul]
    congr 1
    push_cast
    ring
  have h := congrArg Fh hxy
  rw [← hiter, ← hiter, map_smul, hL, hR, smul_smul] at h
  have h' := congrFun h (0 + 2 * m)
  simpa [Pi.single_eq_same, mul_comm] using h'

/-- **The trace of a two-form against the Kähler volume.** For an orthogonal complex structure on a
real inner product space of dimension `2 n` with Kähler form `ω`, and a real two-form `a`,
`ω^(n-1) ∧ a = ((n-1)! / n!) (Λ a) ω^n`. -/
@[blueprint "kahler_top_wedge_trace"]
theorem kahlerTopWedge_trace (J : AlmostComplexStructure V)
    (hJ : ∀ u w, ⟪J u, J w⟫ = ⟪u, w⟫) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n) (hn1 : 1 ≤ n)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin (2 * (n - 1) + 2) → V) :
    let ω := alternatingFormEquiv V 2 J.kahlerForm
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgePow ω (n - 1)) a v =
      ((n - 1).factorial / n.factorial * kahlerDualLefschetz J b 0 a ![] : ℝ) *
        wedgePow ω n (v ∘ Fin.cast (by omega)) := by
  intro ω
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let one0 : V [⋀^Fin 0]→L[ℝ] ℝ := wedgePow ω 0
  have hone : ∀ w, one0 w = 1 := fun w => wedgePow_zero_apply ω w
  let G := gradedRaiseIterate (M := fun q => V [⋀^Fin q]→L[ℝ] ℝ)
    (fun q => kahlerLefschetzOperator J q)
  obtain ⟨h0, h1, h2⟩ := kahlerLefschetz_commutator (F := ℝ) J hJ hn b
  have hev : ∀ (i j : ℕ) (h : i = j) (Z : V [⋀^Fin i]→L[ℝ] ℝ) (w : Fin j → V),
      (Pi.single i Z : ∀ p, V [⋀^Fin p]→L[ℝ] ℝ) j w = Z (w ∘ Fin.cast h) := by
    rintro i j rfl Z w
    simp
  let X2 : V [⋀^Fin (2 * (m + 1))]→L[ℝ] ℝ :=
    (Pi.single (2 + 2 * m) (G m 2 a) : ∀ p, V [⋀^Fin p]→L[ℝ] ℝ) (2 * (m + 1))
  let W2 : V [⋀^Fin (2 * (m + 1))]→L[ℝ] ℝ :=
    (Pi.single (0 + 2 * (m + 1)) (G (m + 1) 0 one0) : ∀ p, V [⋀^Fin p]→L[ℝ] ℝ) (2 * (m + 1))
  have hX2 : ∀ w, X2 w = pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (wedgePow ω m) a (w ∘ Fin.cast (by omega)) := by
    intro w
    rw [hev _ _ (by omega), gradedRaiseIterate_kahlerLefschetzOperator_apply]
    rfl
  have hW2 : ∀ w, W2 w = wedgePow ω (m + 1) w := by
    intro w
    rw [hev _ _ (by omega), gradedRaiseIterate_kahlerLefschetzOperator_apply,
      pairedWedge_apply_zero_right, hone]
    simp only [ContinuousLinearMap.mul_apply', mul_one]
    rfl
  -- nonvanishing, from pointwise hard Lefschetz in degree zero
  have hinj := (pointwiseHardLefschetz (F := ℝ) J hJ hn (m + 1) le_rfl).1
  rw [Nat.sub_self] at hinj
  have hone0 : one0 ≠ 0 := fun h => by
    have := hone 0
    rw [h] at this
    simp at this
  have hGn : G (m + 1) 0 one0 ≠ 0 := fun h => hone0 (hinj (h.trans (_root_.map_zero _).symm))
  have hGm : G m 0 one0 ≠ 0 := fun h => hGn (by
    show kahlerLefschetzOperator J (0 + 2 * m) (G m 0 one0) = 0
    rw [h, _root_.map_zero])
  have hW2ne : W2 ≠ 0 := fun h => hGn (by
    ext w
    have : W2 (w ∘ Fin.cast (by omega)) = 0 := by rw [h]; rfl
    rw [hev _ _ (by omega)] at this
    exact this)
  -- top-degree forms form a line
  let B : Module.Basis (Fin (2 * (m + 1))) ℝ V :=
    (stdOrthonormalBasis ℝ V).toBasis.reindex (finCongr hn)
  have hWB : W2 B ≠ 0 := (W2.map_basis_ne_zero_iff B).2 hW2ne
  set t := X2 B / W2 B with ht
  have hXt : X2 = t • W2 := by
    ext w
    rw [ContinuousAlternatingMap.smul_apply, apply_eq_det_mul X2 B, apply_eq_det_mul W2 B, ht,
      smul_eq_mul]
    field_simp
  have hxy : (Pi.single (2 + 2 * m) (G m 2 a) : ∀ p, V [⋀^Fin p]→L[ℝ] ℝ) =
      t • Pi.single (0 + 2 * (m + 1)) (G (m + 1) 0 one0) := by
    funext p
    by_cases hp : p = 2 * (m + 1)
    · subst hp
      exact hXt
    · rw [Pi.smul_apply, Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega), smul_zero]
  have key := gradedSl2_lower_raise_top (K := ℝ) (M := fun q => V [⋀^Fin q]→L[ℝ] ℝ) (m + 1) (fun q => kahlerLefschetzOperator J q)
    (fun q => kahlerDualLefschetz J b q) h0 h1 h2 m rfl a one0 t hxy
  have hΛ : kahlerDualLefschetz J b 0 a = (kahlerDualLefschetz J b 0 a ![]) • one0 := by
    ext w
    rw [ContinuousAlternatingMap.smul_apply, hone, smul_eq_mul, mul_one]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [hΛ, map_smul] at key
  have hc : kahlerDualLefschetz J b 0 a ![] = ((m + 1 : ℕ) : ℝ) * t :=
    smul_left_injective ℝ hGm key
  have hfac : ((m + 1 - 1).factorial : ℝ) / (m + 1).factorial = 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hX := hX2 (v ∘ Fin.cast (by omega))
  rw [hXt, ContinuousAlternatingMap.smul_apply, hW2, smul_eq_mul] at hX
  refine hX.symm.trans ?_
  rw [hfac, hc]
  have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

end HodgeAtoms
