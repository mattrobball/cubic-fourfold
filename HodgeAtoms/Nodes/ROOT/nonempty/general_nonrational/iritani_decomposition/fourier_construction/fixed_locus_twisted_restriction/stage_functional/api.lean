module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Classical
namespace HodgeAtoms
set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false in
/-- The mixed integral is the virtual Borel pushforward of the projective cycle
class of the evaluation pushforward of the cycle. -/
theorem bigJFixed_mixed_integral_apply {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n a b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (t : ℕ)
    (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)) :
    letI := D.hausdorff
    letI := D.charts
    letI := D.compact
    letI := D.integral
    letI := D.noetherian
    letI := D.projective
    letI := D.finiteType
    let cl : rationalChowGroup (D.M PUnit.unit).X (t : ℤ) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) :=
      (show _ →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) from
        projectiveCycleClass D.P (t : ℤ)).comp
          (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
            (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP
              (D.ev PUnit.unit) (D.proper PUnit.unit)))
    bigJFixed_mixed_integral D x t z =
      cohomologyInvTotal
        (virtualBorelPushforward ℂ b (2 * t) D.orientation D.p
          (qToCHomology _ _ (cl z))
          (externalCupProduct ℂ n D.pr x)) := by
  rfl

end HodgeAtoms
