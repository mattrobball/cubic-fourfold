module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.dual_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
import Mathlib.LinearAlgebra.BilinearForm.Properties

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Both orders of the rational integration pairing identify a functional at a
node with a total cohomology class, linearly in the functional. -/
@[blueprint "HodgeAtoms.trrNode_functionals"]
theorem trrNode_functionals (Y : SmoothProjectiveComplexVariety) :
    let TY : TopCat.{0} := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(TY.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    let eQ : ∀ j, H j ≃ₗ[ℚ] AlgebraicTopology.Singular.Cohomology ℚ TY j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) TY))).toLinearEquiv
    let integral : (⨁ r : ℕ, H r) →ₗ[ℚ] ℚ :=
      (rationalIntegration N Y.over).comp (DirectSum.congrLinearEquiv eQ).toLinearMap
    ∃ L R : Module.Dual ℚ (⨁ r, H r) ≃ₗ[ℚ] (⨁ r, H r),
      (∀ F v, integral (L F * v) = F v) ∧ (∀ G v, integral (v * R G) = G v) := by
  intro TY H N eQ integral
  let : FiniteDimensional ℚ (⨁ r, (Singular.Cohomology ℚ TY r : Type)) :=
    TwistInvariance.finiteDimensional_totalBetti Y.over
  let : FiniteDimensional ℚ (⨁ r, H r) :=
    (DirectSum.congrLinearEquiv eQ).symm.finiteDimensional
  let B : LinearMap.BilinForm ℚ (⨁ r, H r) :=
    (LinearMap.mul ℚ (⨁ r, H r)).compr₂ integral
  have hB : B.Nondegenerate := integral_mul_nondegenerate Y
  let D := B.toDual hB
  let E := LinearMap.BilinForm.toDual B.flip hB.flip
  exact ⟨D.symm, E.symm, fun F v => DFunLike.congr_fun (D.apply_symm_apply F) v,
    fun G v => DFunLike.congr_fun (E.apply_symm_apply G) v⟩

end HodgeAtoms
