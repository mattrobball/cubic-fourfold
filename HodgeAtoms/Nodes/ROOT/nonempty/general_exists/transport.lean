module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Geometry.Manifold.Diffeomorph
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.gradient_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.lift_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.transport.zero_set
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

public section

open MvPolynomial TauCeti Projectivization Set
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- **Transport of smooth hypersurfaces.** Let `P j` be finitely many homogeneous complex polynomials
of the same positive degree in `n + 1` variables, put `F a = ∑ a j • P j`, and suppose that the
gradient of `F a₀` has no zero except the origin. There are a smooth map `Φ` from the product of the
space of coefficients and projective space to projective space, with `Φ (a₀, p) = p`, and a ball
around `a₀` such that for `a` in the ball the gradient of `F a` has no zero except the origin and
`Φ (a, ·)` is a diffeomorphism that maps the hypersurface of `F a₀` onto the hypersurface of `F a`.
The derivative at `t = 0` of `Φ (a₀ + t v, [x])` is the image of the vector `-(F v x) N`, where `N`
is the dual vector of `F a₀` at `x`. -/
@[blueprint "nl_hypersurface_transport"]
theorem exists_hypersurface_transport {J : Type*} [Fintype J] {n d : ℕ}
    (P : J → MvPolynomial (Fin (n + 1)) ℂ) (hP : ∀ j, (P j).IsHomogeneous (d + 1)) (a₀ : J → ℂ)
    (h₀ : ∀ x : Fin (n + 1) → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i (∑ j, a₀ j • P j)) ≠ 0) :
    ∃ Φ : (J → ℂ) × ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (n + 1) → ℂ),
      ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin n → ℂ)) 𝓘(ℝ, Fin n → ℂ) ∞ Φ ∧
      (∀ p, Φ (a₀, p) = p) ∧
      (∀ (v : J → ℂ) (x : puncturedSpace (Fin (n + 1) → ℂ)),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) (fun t : ℝ => Φ (a₀ + t • v, mkNonzero ℂ n x)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x
            (-(eval (x : Fin (n + 1) → ℂ) (∑ j, v j • P j)) •
              dualVector (∑ j, a₀ j • P j) (x : Fin (n + 1) → ℂ))) ∧
      ∃ r > 0, ∀ a ∈ Metric.ball a₀ r,
        (∀ x : Fin (n + 1) → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i (∑ j, a j • P j)) ≠ 0) ∧
        (∃ Ψ : ℙ ℂ (Fin (n + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
          ℙ ℂ (Fin (n + 1) → ℂ), ∀ p, Ψ p = Φ (a, p)) ∧
        (fun p => Φ (a, p)) '' complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, a₀ j • P j) =
          complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, a j • P j) := by
  obtain ⟨r₁, hr₁, hgrad⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_exists_pderiv_ne_zero P hP a₀ h₀)
  let χ : ContDiffBump a₀ := ⟨r₁ / 4, r₁ / 2, by positivity, by linarith⟩
  have hχ1 (a : J → ℂ) (ha : a ∈ Metric.closedBall a₀ (r₁ / 4)) : χ a = 1 :=
    χ.one_of_mem_closedBall ha
  obtain ⟨A, hA, hval⟩ := exists_lift_field P hP χ χ.contDiff (fun a ha => by
    rw [χ.tsupport_eq] at ha
    exact hgrad a (Metric.closedBall_subset_ball (show r₁ / 2 < r₁ by linarith) ha))
  have hval' (a v : J → ℂ) (ha : a ∈ Metric.closedBall a₀ (r₁ / 4))
      (x : puncturedSpace (Fin (n + 1) → ℂ)) (p : ℙ ℂ (Fin (n + 1) → ℂ))
      (hx : mkNonzero ℂ n x = p) : (A (a, p) v : Fin n → ℂ) =
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x
          (-(eval (x : Fin (n + 1) → ℂ) (∑ j, v j • P j)) •
            dualVector (∑ j, a j • P j) (x : Fin (n + 1) → ℂ)) := by
    subst hx
    have h := hval a v x
    rw [hχ1 a ha, one_smul] at h
    exact h
  obtain ⟨Φ, hΦ, hder, hid, r₂, hr₂, hball⟩ := exists_transport_family A hA a₀
  refine ⟨Φ, hΦ, hid, fun v x => (hder v _).trans
    (hval' a₀ v (Metric.mem_closedBall_self (by positivity)) x _ rfl),
    min r₂ (r₁ / 8), lt_min hr₂ (by positivity), fun a ha => ?_⟩
  have ha₂ : a ∈ Metric.ball a₀ r₂ := Metric.ball_subset_ball (min_le_left _ _) ha
  have ha₁ : ‖a - a₀‖ < r₁ / 8 := by
    rw [← mem_ball_iff_norm]
    exact Metric.ball_subset_ball (min_le_right _ _) ha
  have hseg (s : ℝ) (hs : s ∈ Ioo (-2 : ℝ) 2) :
      a₀ + s • (a - a₀) ∈ Metric.closedBall a₀ (r₁ / 4) := by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |s| ≤ 2 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    nlinarith [norm_nonneg (a - a₀), abs_nonneg s]
  obtain ⟨⟨Ψ, hΨ⟩, hcurve⟩ := hball a ha₂
  have hiff (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
      p ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, a₀ j • P j) ↔
        Φ (a, p) ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => ∑ j, a j • P j) := by
    obtain ⟨c, hc, hc0, hc1, hcd⟩ := hcurve p
    have h := mem_zeroLocus_iff_of_horizontal P hP a₀ (a - a₀) (b₁ := -2) (b₂ := 2) hc
      (fun s hs => hgrad _ (Metric.closedBall_subset_ball (by linarith) (hseg s hs)))
      (fun s hs x hx => (hcd s).trans (hval' _ _ (hseg s hs) x _ hx))
      (s := 0) (t := 1) (by norm_num) (by norm_num)
    simpa only [zero_smul, add_zero, one_smul, add_sub_cancel, hc0, hc1] using h
  refine ⟨hgrad a ?_, ⟨Ψ, hΨ⟩, ?_⟩
  · rw [mem_ball_iff_norm]
    linarith
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hiff p).mp hp
    · intro hq
      have h : Φ (a, Ψ.symm q) = q := by rw [← hΨ, Diffeomorph.apply_symm_apply]
      exact ⟨Ψ.symm q, (hiff _).mpr (by rw [h]; exact hq), h⟩

end HodgeAtoms
