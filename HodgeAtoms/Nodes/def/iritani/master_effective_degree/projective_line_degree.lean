module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.numerical_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_iso
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.projective_line
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
open scoped MonObj TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P1" => ProjectiveSpace (Fin 2) S

/-- The tangent determinant degree on the projective line is twice the degree of
the hyperplane line bundle. -/
theorem masterProjectiveLine_tangentDeterminant_degree
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf P1)
    (hL : Nonempty
      (L.obj ≅
        (Scheme.Modules.pullback
          (Limits.pullback.snd (Limits.terminal.from S)
            (Limits.terminal.from
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1)))
    (β : oneCycleGroup P1 ⧸
      (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P1,
        (oneCyclePairing (ProjectiveSpace.toBase (Fin 2) S) M).ker)) :
    letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
    letI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
      HodgeAtoms.projective_space_smooth_relative_dimension 1
    degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S)
        (tangentDeterminant (R := ℂ) (X := P1) 1) β =
      2 * degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) L β := by
  classical
  letI : (P1).Over (Spec (.of ℂ)) := ⟨ProjectiveSpace.toBase (Fin 2) S⟩
  letI : SmoothOfRelativeDimension 1 (P1 ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  show degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S)
        (tangentDeterminant (R := ℂ) (X := P1) 1) β =
      2 * degreeOnNumericalQuotient (ProjectiveSpace.toBase (Fin 2) S) L β
  obtain ⟨m, hm⟩ := masterProjectiveLine_degree_eq_mul_eulerDegree β
  have heulDet : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
      (tangentDeterminant (R := ℂ) (X := P1) 1) = 2 := by
    have hP := isPullback_projectiveLine_terminal ℂ
    let e : P1 ⟶ TauCeti.AlgebraicGeometry.projectiveLine ℂ := hP.isoPullback.inv
    haveI : IsIso e := inferInstanceAs (IsIso hP.isoPullback.inv)
    have he : e ≫ (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (.of ℂ)) =
        P1 ↘ Spec (.of ℂ) :=
      hP.isoPullback_inv_fst
    haveI : SmoothOfRelativeDimension 1
        (TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (.of ℂ)) := by
      have h1 : TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (.of ℂ) =
          inv e ≫ (P1 ↘ Spec (.of ℂ)) := by
        rw [← he, IsIso.inv_hom_id_assoc]
      rw [h1]
      exact (MorphismProperty.cancel_left_of_respectsIso
        (@SmoothOfRelativeDimension 1) (inv e) (P1 ↘ Spec (.of ℂ))).2 inferInstance
    rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr
        ⟨(ObjectProperty.ι _).mapIso (tangentDeterminant_pullback_isIso ℂ e he 1).some⟩,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso (k := ℂ) e he,
      TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
    exact projectiveLine_tangentDeterminant_eulerDegree
  rw [hm, hm, heulDet, projectiveLineCanonicalO1EulerDegree L hL]
  ring

end HodgeAtoms
