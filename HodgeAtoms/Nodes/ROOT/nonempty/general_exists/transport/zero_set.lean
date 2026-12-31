module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.linear_ode
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.lift_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.local_lift
import TauCeti.Analysis.MvPolynomial.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Connected.Clopen

public section

open MvPolynomial TauCeti Projectivization Set
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- The derivative of the value of a complex polynomial along a real curve. -/
theorem hasDerivAt_eval_curve {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) {y : ℝ → ι → ℂ}
    {y' : ι → ℂ} {s : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t => eval (y t) p) (∑ i, eval (y s) (pderiv i p) * y' i) s := by
  have h := ((p.hasFDerivAt_eval (y s)).restrictScalars ℝ).comp_hasDerivAt s hy
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  simp

/-- **Horizontal curves carry the hypersurfaces.** Let `P j` be finitely many homogeneous
polynomials of the same degree `d + 1`, put `F a = ∑ a j • P j`, and let `c` be a smooth curve in
projective space such that for all times `s` of an open interval the gradient of `F (a₀ + s v)` has
no zero except the origin and the velocity of `c` at `s` is the image of `-(F v x) N`, where
`[x] = c s` and `N` is the dual vector of `F (a₀ + s v)` at `x`. If the point `c s` lies on the
hypersurface `F (a₀ + s v) = 0` for one time of the interval, then for every time. -/
@[blueprint "nl_zero_set_transport"]
theorem mem_zeroLocus_iff_of_horizontal {J : Type*} [Fintype J] {n d : ℕ}
    (P : J → MvPolynomial (Fin (n + 1)) ℂ) (hP : ∀ j, (P j).IsHomogeneous (d + 1))
    (a₀ v : J → ℂ) {b₁ b₂ : ℝ} {c : ℝ → ℙ ℂ (Fin (n + 1) → ℂ)}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ c)
    (hgrad : ∀ s ∈ Ioo b₁ b₂, ∀ x : Fin (n + 1) → ℂ, x ≠ 0 →
      ∃ i, eval x (pderiv i (∑ j, (a₀ + s • v) j • P j)) ≠ 0)
    (hd : ∀ s ∈ Ioo b₁ b₂, ∀ x : puncturedSpace (Fin (n + 1) → ℂ), mkNonzero ℂ n x = c s →
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) c s (1 : ℝ) =
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x
          (-(eval (x : Fin (n + 1) → ℂ) (∑ j, v j • P j)) •
            dualVector (∑ j, (a₀ + s • v) j • P j) (x : Fin (n + 1) → ℂ)))
    {s t : ℝ} (hs : s ∈ Ioo b₁ b₂) (ht : t ∈ Ioo b₁ b₂) :
    c s ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, (a₀ + s • v) j • P j) ↔
      c t ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, (a₀ + t • v) j • P j) := by
  have hhom (a : J → ℂ) : (∑ j, a j • P j).IsHomogeneous (d + 1) :=
    IsHomogeneous.sum _ _ _ fun j _ => by
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin (n + 1)) (a j)).mul (hP j)
  have hadd (s : ℝ) : ∑ j, (a₀ + s • v) j • P j =
      ∑ j, a₀ j • P j + (s : ℂ) • ∑ j, v j • P j := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, add_smul, mul_smul]
  have hmem (F : MvPolynomial (Fin (n + 1)) ℂ) (hF : F.IsHomogeneous (d + 1))
      (y : Fin (n + 1) → ℂ) (hy : y ≠ 0) :
      mk ℂ y hy ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => F) ↔ eval y F = 0 := by
    rw [mem_complexProjectiveZeroLocus]
    constructor
    · exact fun h => h 0 y (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self y)
    · intro h _ w hw
      rw [submodule_mk, Submodule.mem_span_singleton] at hw
      obtain ⟨r, rfl⟩ := hw
      rw [hF.eval_smul, h, mul_zero]
  refine isPreconnected_Ioo.induction₂ (fun s t =>
    c s ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, (a₀ + s • v) j • P j) ↔
      c t ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, (a₀ + t • v) j • P j))
    (fun s₀ hs₀ => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hs ht
  obtain ⟨ε, hε, y, hy, hyc⟩ := exists_local_lift hc s₀
  have hs₀ε : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := by constructor <;> linarith
  -- the equation along the lift, and its derivative
  let f : ℝ → ℂ := fun s => eval (y s) (∑ j, (a₀ + s • v) j • P j)
  have hl (s : ℝ) (hs : s ∈ Ioo b₁ b₂) (hsε : s ∈ Ioo (s₀ - ε) (s₀ + ε)) : ∃ l : ℂ,
      deriv y s + eval (y s) (∑ j, v j • P j) • dualVector (∑ j, (a₀ + s • v) j • P j) (y s) =
        l • y s ∧
      eval (y s) (∑ j, v j • P j) +
        ∑ i, eval (y s) (pderiv i (∑ j, (a₀ + s • v) j • P j)) * deriv y s i =
          l * (d + 1 : ℕ) * f s := by
    obtain ⟨hy0, hcy, hder⟩ := hyc s hsε
    have hx : mkNonzero ℂ n ⟨y s, mem_puncturedSpace.2 hy0⟩ = c s := by
      rw [mkNonzero_apply]
      exact hcy.symm
    have h := (hder.symm.trans (hd s hs _ hx)).trans (mfderiv_mkNonzero_apply _ _)
    exact exists_multiple_of_mfderivMk_eq (hhom _) hy0 (hgrad s hs _ hy0) h
  choose! l hl1 hl2 using hl
  have hyd (s : ℝ) (hsε : s ∈ Ioo (s₀ - ε) (s₀ + ε)) : HasDerivAt y (deriv y s) s :=
    ((hy.contDiffAt (isOpen_Ioo.mem_nhds hsε)).differentiableAt (by simp)).hasDerivAt
  have hf (s : ℝ) (hs : s ∈ Ioo b₁ b₂) (hsε : s ∈ Ioo (s₀ - ε) (s₀ + ε)) :
      HasDerivAt f (l s * (d + 1 : ℕ) * f s) s := by
    have h1 := hasDerivAt_eval_curve (∑ j, a₀ j • P j) (hyd s hsε)
    have h2 := hasDerivAt_eval_curve (∑ j, v j • P j) (hyd s hsε)
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
      simpa using (hasDerivAt_id ((s : ℝ) : ℂ)).comp_ofReal
    have h4 := h1.add (h3.mul h2)
    have h5 : f = fun t => eval (y t) (∑ j, a₀ j • P j) + (t : ℂ) * eval (y t) (∑ j, v j • P j) := by
      funext t
      simp only [f]
      rw [hadd, map_add, smul_eval]
    rw [← hl2 s hs hsε]
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun h5))
    rw [hadd]
    simp only [map_add, Derivation.map_smul, smul_eval, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, one_mul, mul_assoc]
    ring
  -- the factor is bounded near `s₀`
  let w : ℝ → Fin (n + 1) → ℂ := fun s =>
    deriv y s + eval (y s) (∑ j, v j • P j) • dualVector (∑ j, (a₀ + s • v) j • P j) (y s)
  have hyc0 : ContinuousAt y s₀ := (hyd s₀ hs₀ε).continuousAt
  have hw : ContinuousAt w s₀ := by
    have hq : ContinuousAt (fun s : ℝ => ((a₀ + s • v, y s) : (J → ℂ) × (Fin (n + 1) → ℂ))) s₀ :=
      ContinuousAt.prodMk (by fun_prop) hyc0
    have h1 : ContinuousAt (deriv y) s₀ :=
      ((ContDiffOn.continuousOn_deriv_of_isOpen hy isOpen_Ioo (by simp)).continuousAt
        (isOpen_Ioo.mem_nhds hs₀ε))
    have h2 : ContinuousAt (fun s => eval (y s) (∑ j, v j • P j)) s₀ :=
      ((contDiff_eval_real (m := 0) (∑ j, v j • P j)).continuous.continuousAt).comp hyc0
    have h3 := contDiffAt_dualVector_param (m := 0) (fun a : J → ℂ => ∑ j, a j • P j)
      (a₀ + s₀ • v, y s₀) (fun i => (contDiff_eval_pderiv_sum P i).contDiffAt)
      (hgrad s₀ hs₀ _ (hyc s₀ hs₀ε).choose)
    exact h1.add (h2.smul (ContinuousAt.comp (f := fun s : ℝ =>
      ((a₀ + s • v, y s) : (J → ℂ) × (Fin (n + 1) → ℂ))) h3.continuousAt hq))
  have hy0 : ‖y s₀‖ ≠ 0 := norm_ne_zero_iff.mpr (hyc s₀ hs₀ε).choose
  have hbound : ∀ᶠ s in 𝓝 s₀, ‖w s‖ / ‖y s‖ < ‖w s₀‖ / ‖y s₀‖ + 1 :=
    (hw.norm.div hyc0.norm hy0).eventually_lt_const (lt_add_one _)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.mp (hbound.and
    ((isOpen_Ioo.eventually_mem hs₀).and (isOpen_Ioo.eventually_mem hs₀ε)))
  rw [Real.ball_eq_Ioo] at hδs
  have hnear : ∀ᶠ t in 𝓝[Ioo b₁ b₂] s₀, t ∈ Ioo (s₀ - δ) (s₀ + δ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  have hs₀δ : s₀ ∈ Ioo (s₀ - δ) (s₀ + δ) := by constructor <;> linarith
  have hK (s : ℝ) (hs : s ∈ Ioo (s₀ - δ) (s₀ + δ)) :
      ‖l s * (d + 1 : ℕ)‖ ≤ (‖w s₀‖ / ‖y s₀‖ + 1) * (d + 1 : ℕ) := by
    obtain ⟨h1, h2, h3⟩ := hδs s hs
    have hys : 0 < ‖y s‖ := norm_pos_iff.mpr (hyc s h3).choose
    have h4 : ‖w s‖ = ‖l s‖ * ‖y s‖ := by
      rw [← norm_smul, ← hl1 s h2 h3]
    rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [h4, mul_div_cancel_right₀ _ hys.ne'] at h1
    exact h1.le
  filter_upwards [hnear] with t ht
  have key {s t : ℝ} (hs : s ∈ Ioo (s₀ - δ) (s₀ + δ)) (ht : t ∈ Ioo (s₀ - δ) (s₀ + δ))
      (h0 : f s = 0) : f t = 0 :=
    eq_zero_of_hasDerivAt_mul (k := fun s => l s * (d + 1 : ℕ))
      (fun s hs => hf s (hδs s hs).2.1 (hδs s hs).2.2) hK hs ht h0
  obtain ⟨h1, h2, -⟩ := hyc s₀ hs₀ε
  obtain ⟨h3, h4, -⟩ := hyc t (hδs t ht).2.2
  rw [h2, h4, hmem _ (hhom _), hmem _ (hhom _)]
  exact ⟨key hs₀δ ht, key ht hs₀δ⟩

end HodgeAtoms
