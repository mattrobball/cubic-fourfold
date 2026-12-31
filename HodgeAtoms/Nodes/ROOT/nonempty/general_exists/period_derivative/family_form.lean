module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.velocity_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.cone

public section

open MvPolynomial TauCeti Projectivization Filter Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The family of maps `x ↦ (a + t D, Φ (a + t D, ι x))` along a line in the parameter space. -/
def lineFamily (Φ : A × N → N) (ι : X → N) (a D : A) : ℝ × X → A × N :=
  fun p => (a + p.1 • D, Φ (a + p.1 • D, ι p.2))

omit [TopologicalSpace X] [TopologicalSpace N] in
/-- The value of the family of maps along a line. -/
theorem lineFamily_apply (Φ : A × N → N) (ι : X → N) (a D : A) (t : ℝ) (x : X) :
    lineFamily Φ ι a D (t, x) = (a + t • D, Φ (a + t • D, ι x)) := by
  rfl

/-- The family of maps along a line is smooth. -/
theorem contMDiff_lineFamily {Φ : A × N → N} (hΦ : ContMDiff (𝓘(ℝ, A).prod J') J' ∞ Φ) {ι : X → N}
    (hι : ContMDiff I J' ∞ ι) (a D : A) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, A).prod J') ∞ (lineFamily Φ ι a D) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, A) ∞ (fun p : ℝ × X => a + p.1 • D) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.comp contMDiff_fst
  exact h1.prodMk (hΦ.comp (h1.prodMk (hι.comp contMDiff_snd)))

/-- **The derivative of the restricted period form on the cone.** The contraction with the velocity,
for the family of maps along the line through `a₀` with direction `D`, is computed on lifted vectors
by the derivative of the period lift and by its exterior derivative in the direction of the lifted
velocity. -/
@[blueprint "nl_derivative_form_on_cone"]
theorem velocityForm_lineFamily_apply [IsManifold I ∞ X] [IsManifold I 2 X] [IsManifold I 1 X]
    {J : Type*} [Fintype J] {k : ℕ}
    (P : J → MvPolynomial (Fin (k + 1 + 2)) ℂ)
    (W : SmoothForm (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ))
      ((J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ)) ℂ (k + 1)) (a₀ : J → ℂ)
    (hW : ∀ᶠ a in 𝓝 a₀, ∀ (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
        (e : Fin (k + 1) → J → ℂ) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ),
        W.val (a, mkNonzero ℂ (k + 1 + 1) x)
            (fun j => (e j, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
              (mkNonzero ℂ (k + 1 + 1)) x (v j))) =
          periodLift (∑ j, a j • P j) (x : Fin (k + 1 + 2) → ℂ) v)
    (Φ : (J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ) → ℙ ℂ (Fin (k + 1 + 2) → ℂ))
    (hΦ : ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) ∞ Φ)
    (hΦ0 : ∀ p, Φ (a₀, p) = p)
    (hΦd : ∀ (v : J → ℂ) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ)),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (fun t : ℝ => Φ (a₀ + t • v, mkNonzero ℂ (k + 1 + 1) x)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) (mkNonzero ℂ (k + 1 + 1)) x
            (-(eval (x : Fin (k + 1 + 2) → ℂ) (∑ j, v j • P j)) •
              dualVector (∑ j, a₀ j • P j) (x : Fin (k + 1 + 2) → ℂ)))
    (ι : X → ℙ ℂ (Fin (k + 1 + 2) → ℂ)) (hι : ContMDiff I 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) ∞ ι)
    (D : J → ℂ) (p : X) (x : puncturedSpace (Fin (k + 1 + 2) → ℂ))
    (hx : mkNonzero ℂ (k + 1 + 1) x = ι p)
    (hgrad : ∃ i, eval (x : Fin (k + 1 + 2) → ℂ) (pderiv i (∑ j, a₀ j • P j)) ≠ 0)
    (u : Fin (k + 1) → TangentSpace I p) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ)
    (hv : ∀ j, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
        (mkNonzero ℂ (k + 1 + 1)) x (v j) = mfderiv I 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) ι p (u j)) :
    ∃ d : ℂ, HasDerivAt (fun t : ℝ => periodLift (∑ j, (a₀ + t • D) j • P j)
        (x : Fin (k + 1 + 2) → ℂ) v) d 0 ∧
      (velocityForm (lineFamily Φ ι a₀ D) (contMDiff_lineFamily hΦ hι a₀ D) W 0).val p u =
        d + extDeriv (periodLift (∑ j, a₀ j • P j)) (x : Fin (k + 1 + 2) → ℂ)
          (Matrix.vecCons (-(eval (x : Fin (k + 1 + 2) → ℂ) (∑ j, D j • P j)) •
            dualVector (∑ j, a₀ j • P j) (x : Fin (k + 1 + 2) → ℂ)) v) := by
  obtain ⟨d, hd, hval⟩ := mextDeriv_family_periodForm_apply P W a₀ hW x hgrad D
    (-(eval (x : Fin (k + 1 + 2) → ℂ) (∑ j, D j • P j)) •
      dualVector (∑ j, a₀ j • P j) (x : Fin (k + 1 + 2) → ℂ)) v
  refine ⟨d, hd, Eq.trans ?_ hval⟩
  refine (velocityForm_apply _ _ W 0 p u).trans ?_
  have hbase : lineFamily Φ ι a₀ D (0, p) = (a₀, mkNonzero ℂ (k + 1 + 1) x) := by
    rw [lineFamily_apply, zero_smul, add_zero, hΦ0, hx]
  have ht : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ))
      (fun s : ℝ => lineFamily Φ ι a₀ D (s, p)) 0 (1 : ℝ) =
      (D, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) (fun t : ℝ => Φ (a₀ + t • D, ι p)) 0 (1 : ℝ)) := by
    have hline : HasDerivAt (fun t : ℝ => a₀ + t • D) D 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add a₀
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, J → ℂ) (fun t : ℝ => a₀ + t • D) 0 :=
      hline.differentiableAt.mdifferentiableAt
    have hr : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
        (fun t : ℝ => Φ (a₀ + t • D, ι p)) 0 :=
      ((hΦ.mdifferentiable (by simp)) _).comp (0 : ℝ) (hl.prodMk mdifferentiableAt_const)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ))
        (fun s : ℝ => lineFamily Φ ι a₀ D (s, p)) 0 =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, J → ℂ) (fun t : ℝ => a₀ + t • D) 0).prod
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) (fun t : ℝ => Φ (a₀ + t • D, ι p)) 0) :=
      mfderiv_prodMk hl hr
    rw [h1]
    refine Prod.ext ?_ rfl
    refine (congrArg (fun L : ℝ →L[ℝ] (J → ℂ) => L 1) mfderiv_eq_fderiv).trans ?_
    exact (fderiv_apply_one_eq_deriv).trans hline.deriv
  have hy (w : TangentSpace I p) :
      mfderiv I (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ))
        (fun y : X => lineFamily Φ ι a₀ D (0, y)) p w =
      (0, mfderiv I 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) ι p w) := by
    have h0 : (fun y : X => lineFamily Φ ι a₀ D (0, y)) = fun y => (a₀, ι y) := by
      funext y
      rw [lineFamily_apply, zero_smul, add_zero, hΦ0]
    have h1 : mfderiv I (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)) (fun y : X => (a₀, ι y)) p =
        (mfderiv I 𝓘(ℝ, J → ℂ) (fun _ : X => a₀) p).prod
          (mfderiv I 𝓘(ℝ, Fin (k + 1 + 1) → ℂ) ι p) :=
      mfderiv_prodMk mdifferentiableAt_const (hι.mdifferentiable (by simp) p)
    rw [h0, h1, mfderiv_const]
    rfl
  refine (congrArg (mextDeriv W.val (lineFamily Φ ι a₀ D (0, p))) (funext fun j => ?_)).trans
    (congrArg (fun q : (J → ℂ) × ℙ ℂ (Fin (k + 1 + 2) → ℂ) =>
      (mextDeriv W.val q : ((J → ℂ) × (Fin (k + 1 + 1) → ℂ)) [⋀^Fin (k + 1 + 1)]→L[ℝ] ℂ)
        (Matrix.vecCons (D, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (mkNonzero ℂ (k + 1 + 1)) x (-(eval (x : Fin (k + 1 + 2) → ℂ) (∑ j, D j • P j)) •
              dualVector (∑ j, a₀ j • P j) (x : Fin (k + 1 + 2) → ℂ)))
          (fun j => (0, mfderiv 𝓘(ℝ, Fin (k + 1 + 2) → ℂ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
            (mkNonzero ℂ (k + 1 + 1)) x (v j))))) hbase)
  refine Fin.cases ?_ (fun i => ?_) j
  · refine ht.trans (Prod.ext rfl ?_)
    refine Eq.trans ?_ (hΦd D x)
    exact congrArg (fun q => (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (k + 1 + 1) → ℂ)
      (fun t : ℝ => Φ (a₀ + t • D, q)) 0 (1 : ℝ) : Fin (k + 1 + 1) → ℂ)) hx.symm
  · exact (hy (u i)).trans (Prod.ext rfl (hv i).symm)

end HodgeAtoms
