module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring
import TauCeti.AlgebraicTopology.Cohomology.Manifold

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry Manifold ContDiff

namespace HodgeAtoms

/-- Remove the equivariant parameter from a degree-two class at a trivial fixed component.
The remaining ordinary class is nilpotent by the dimension bound. -/
theorem base_degree_two_sub_lambda_nilpotent
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] [PathConnectedSpace (ComplexPoint X)]
    [MulAction ℂˣ (ComplexPoint X)] [ContinuousSMul ℂˣ (ComplexPoint X)]
    (ht : ∀ (t : ℂˣ) (x : ComplexPoint X), t • x = x)
    (y : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) 2) :
    ∃ c : ℂ, IsNilpotent ((DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint X) k : Type)) 2 y : BorelCohomologyRing (ComplexPoint X) ℂ) -
        c • borelLambda (ComplexPoint X) ℂ) := by
  let F := ComplexPoint X
  obtain ⟨x, c, hx⟩ := borelTrivialAction_degree_two F ht y
  refine ⟨c, ?_⟩
  rw [hx, add_sub_cancel_right]
  let O := fun k : ℕ => ((TopCat.of F).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)
  let D : OrdinaryCohomologyRing F ℂ := DirectSum.of O 2 x
  suffices h : IsNilpotent D from h.map (ordinaryToBorelCohomology F ht)
  let d := TopologicalSpace.dim X.left
  let : SmoothOfRelativeDimension d X.hom := SmoothOfRelativeDimension.of_isIntegral X.hom
  have hp (n : ℕ) : ∃ a : O (2 * (n + 1)), D ^ (n + 1) = DirectSum.of O _ a := by
    induction n with
    | zero => exact ⟨x, pow_one D⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      rw [pow_succ, ha]
      exact ⟨_, (TopCat.of F).of_mul_of_singularCohomology (k := ℂ) a x⟩
  obtain ⟨a, ha⟩ := hp d
  have hr : Module.finrank ℝ (Fin d → ℂ) = 2 * d := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]
  have hz : CategoryTheory.Limits.IsZero ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * (d + 1))) :=
    TauCeti.isZero_singularCohomology_of_compactSpace (k := ℂ) (M := F) (E := Fin d → ℂ)
      (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) hr (by omega)
  have : Subsingleton (O (2 * (d + 1))) := ModuleCat.subsingleton_of_isZero hz
  refine ⟨d + 1, ?_⟩
  rw [ha, Subsingleton.elim a 0, map_zero]

end HodgeAtoms
