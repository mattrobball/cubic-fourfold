module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import Other.AlgebraicTopology.Singular.CohomologyZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The total comparison from lifted-coefficient cohomology built with the chosen Betti cochain
isomorphism is `complexPointULiftToBetti`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.ulift_total_comparison"]
theorem ulift_total_comparison_eq (Y : SmoothProjectiveComplexVariety)
    (a : ⨁ r : ℕ, ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op (TopCat.of (ComplexPoint Y.over))))) :
    DirectSum.congrLinearEquiv (fun r =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
        ((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ)
              (TopCat.of (ComplexPoint Y.over))))).toLinearEquiv) a =
      complexPointULiftToBetti Y.over a := by
  have hcmp := fun r => complexBettiCompare_eq_choose (TopCat.of (ComplexPoint Y.over)) r
  simp only [complexPointULiftToBetti, hcmp]

/-- Every complex point of the Hodge group, acting on total complex cohomology, fixes the image of
`A_Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes"]
theorem eulerBetti_fixes_classes (Y : SmoothProjectiveComplexVariety) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    ∀ g, ∀ a ∈ (hodgeClassSpaces Y).1.1,
      ((E.symm.trans (hodgeGroupComplexPointActionHom H D g)).trans E)
          (complexPointULiftToBetti Y.over a) = complexPointULiftToBetti Y.over a := by
  intro H D E g a ha
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  let T : TopCat := TopCat.of (ComplexPoint Y.over)
  let liftRational := DirectSum.congrLinearEquiv fun r : ℕ =>
    let rawToTauCeti :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) r).mapIso
        (bettiHcCochainIso ℚ T).symm
    rawToTauCeti.toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).symm.toLinearEquiv
  let E0 := (liftRational.baseChange ℚ ℂ _ _).trans
    (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  have hfixedA : (Offline.hodgeGroupComplexFixedSubspace H D).map E0.toLinearMap =
      (hodgeClassSpaces Y).1.1 := (hodgeWeightSpaces Y).2.2.1
  have hE (u : ℂ ⊗[ℚ] H) : E u = complexPointULiftToBetti Y.over (E0 u) := by
    simp only [E, eulerBettiComparison.eq_def, E0, liftRational, T, LinearEquiv.trans_apply]
  rw [← hfixedA] at ha
  obtain ⟨u, hu, rfl⟩ := ha
  have hg := (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D u).1 hu g
  change E (hodgeGroupComplexPointActionHom H D g (E.symm
    (complexPointULiftToBetti Y.over (E0 u)))) = complexPointULiftToBetti Y.over (E0 u)
  rw [← hE, E.symm_apply_apply, hg]

/-- A linear automorphism of total cohomology over a field, fixing the degree-zero unit,
fixes every class of degree zero, when the space is path-connected. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixes_degree_zero"]
theorem eulerBetti_fixes_degree_zero {R : Type*} [Field R] (X : TopCat) [PathConnectedSpace X]
    (g : (⨁ n : ℕ, Singular.Cohomology R X n) ≃ₗ[R]
      ⨁ n : ℕ, Singular.Cohomology R X n)
    (hunit : g (DirectSum.of (fun r => Singular.Cohomology R X r) 0
        (Singular.cohomologyUnitZero R X)) =
      DirectSum.of (fun r => Singular.Cohomology R X r) 0
        (Singular.cohomologyUnitZero R X))
    (w : Singular.Cohomology R X 0) :
    g (DirectSum.of (fun r => Singular.Cohomology R X r) 0 w) =
      DirectSum.of (fun r => Singular.Cohomology R X r) 0 w := by
  obtain ⟨r, rfl⟩ := Singular.exists_smul_cohomologyUnitZero R X w
  have hs := (DirectSum.lof R ℕ
    (fun r => Singular.Cohomology R X r) 0).map_smul r
    (Singular.cohomologyUnitZero R X)
  change g (DirectSum.lof R ℕ _ 0 _) = DirectSum.lof R ℕ _ 0 _
  rw [hs, map_smul]
  exact congrArg (r • ·) hunit

end HodgeAtoms
