module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.sing_wedge_power
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import TauCeti.Geometry.Manifold.Complex.FormPowIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The fourth wedge power of a two-form is the wedge product of its square with itself. -/
theorem wedge_square_square_eq_wedgePow {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    [IsManifold I ∞ M] [IsManifold I 1 M] (σ : TauCeti.SmoothForm I M ℝ 2) (x : M)
    (v : Fin (4 + 4) → TangentSpace I x) :
    (TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.wedge σ σ) (TauCeti.SmoothForm.wedge σ σ)).val x v =
      (TauCeti.SmoothForm.wedgePow σ 4).val x v := by
  have h2 : TauCeti.SmoothForm.wedgePow σ 2 = TauCeti.SmoothForm.wedge σ σ :=
    (TauCeti.SmoothForm.wedgePow_succ σ 1).trans
      (congrArg (fun τ => TauCeti.SmoothForm.wedge τ σ) (TauCeti.SmoothForm.wedgePow_one σ))
  have h4 : TauCeti.SmoothForm.wedgePow σ 4 =
      TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.wedge σ σ) σ) σ :=
    (TauCeti.SmoothForm.wedgePow_succ σ 3).trans
      (congrArg (fun τ => TauCeti.SmoothForm.wedge τ σ) ((TauCeti.SmoothForm.wedgePow_succ σ 2).trans
        (congrArg (fun τ => TauCeti.SmoothForm.wedge τ σ) h2)))
  have h5 := h4.trans (smoothFormWedge_assoc_cast (TauCeti.SmoothForm.wedge σ σ) σ σ)
  refine Eq.trans ?_ (congrArg (fun τ => τ.val x v) h5).symm
  exact (TauCeti.SmoothForm.cast_apply (I := I) (Nat.add_assoc 4 2 2).symm _ x v).symm

/-- The integral of the product of the square of a two-form with itself is the integral of its fourth
wedge power. -/
theorem integral_wedge_square_square_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [IsManifold I 1 M]
    (σ : TauCeti.SmoothForm I M ℝ 2) {m : ℕ} (hm : m = 4) (h : 2 * m = 4 + 4)
    (o : TauCeti.Manifold.Orientation I M (Fin (2 * m))) :
    TauCeti.integralTopForm (o.reindex (finCongr h))
        (TauCeti.SmoothForm.wedge (TauCeti.SmoothForm.wedge σ σ)
          (TauCeti.SmoothForm.wedge σ σ)).val =
      TauCeti.integralTopForm o (TauCeti.SmoothForm.wedgePow σ m).val := by
  subst hm
  refine (TauCeti.integralTopForm_reindex_finCongr h o _).trans (congrArg _ ?_)
  exact funext fun x => ContinuousAlternatingMap.ext fun v => wedge_square_square_eq_wedgePow σ x v

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The integral of the fourth power of the restricted Fubini-Study form is positive. -/
@[blueprint "nl_kahler_square_pos"]
theorem pairing_kahlerSquare_pos : 0 < F.pairing F.kahlerSquare F.kahlerSquare := by
  have : NeZero (Module.finrank ℂ (Fin 4 → ℂ)) := ⟨by simp⟩
  have hpos := F.isKahler_kahlerForm.compatible.tames.formPowIntegral_pos (g := fun _ => (1 : ℝ))
    continuous_const (fun _ => zero_le_one) (x₀ := Classical.arbitrary F.Points) one_pos
  rw [TauCeti.formPowIntegral_def] at hpos
  simp only [one_smul] at hpos
  rw [F.pairing_def, F.coe_kahlerSquare]
  exact lt_of_lt_of_eq hpos (integral_wedge_square_square_eq F.kahlerForm (by simp) _
    (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) F.Points)).symm

end SmoothCubicEquation

end HodgeAtoms
