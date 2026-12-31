module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- A rational curve mapped through a fibre whose composite induces ordinary
Borel inclusion represents an ordinary effective class. -/
theorem seidelRationalFibreImage (Y Z : Over S)
    [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (f : P ⟶ Z) (g : P ⟶ Y)
    (j : TopCat.of (ComplexPoint Y) ⟶ TopCat.of (ComplexPoint Z))
    (L : TopCat.of (ComplexPoint Z) ⟶ borelApproximation (ComplexPoint Y) 2)
    (hf : ∀ x, Point.continuousMap f x = j (Point.continuousMap g x))
    (hj : IntegralKronecker.integralHomologyMap 2 (j ≫ L) =
      IntegralKronecker.integralHomologyMap 2 (borelFibreInclusion (ComplexPoint Y) 2)) :
    let c := stableMapHomologyClass Z Unit (fun _ => Point.continuousMap f)
    ∃ b : borelGeneratedCurveSubgroup Y,
      b.val = homologyMap ℤ 2 L (IntegralKronecker.homologyComparison _ 2 c) ∧
      ∃ d : ↥(projectiveEffectiveCurveHomology Y),
        (QuotientAddGroup.mk b : EquivariantNumericalCurveGroup Y) =
          ordinaryEquivariantCurveClass Y d := by
  intro c
  obtain ⟨z,hz,hs⟩ := stableMapHomologyClass_exists_fundamental Z Unit
    (fun _ => Point.continuousMap f)
  let a := (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).symm z
  let G := TopCat.ofHom (Point.continuousMap g)
  let d : ↥(projectiveEffectiveCurveHomology Y) :=
    ⟨IntegralKronecker.integralHomologyMap 2 G a,
      isOrientedProjectiveCurveImage_mem
        (isOrientedProjectiveCurveImage_mk Y P projective_line_connected
          (projective_space_smooth_relative_dimension 1)
          ⟨⟨{ ambientDimension := 1
              immersion := 𝟙 (P).left
              immersion_toBase := Category.id_comp _ }⟩⟩ g z hz)⟩
  have hfg : TopCat.ofHom (Point.continuousMap f) = G ≫ j := by
    ext1 x
    exact hf x
  have hc : c = IntegralKronecker.integralHomologyMap 2 j d.val := by
    dsimp only [c]
    rw [hs, Fintype.sum_unique, ← IntegralKronecker.integralHomologyMap_apply, hfg,
      IntegralKronecker.integralHomologyMap_comp]
    rfl
  have hrep : ∃ b : borelGeneratedCurveSubgroup Y,
      b.val = homologyMap ℤ 2 (borelFibreInclusion (ComplexPoint Y) 2)
        (IntegralKronecker.homologyComparison _ 2 d.val) ∧
      (QuotientAddGroup.mk b : EquivariantNumericalCurveGroup Y) =
        ordinaryEquivariantCurveClass Y d := by
    dsimp only [ordinaryEquivariantCurveClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    exact ⟨_,rfl,rfl⟩
  obtain ⟨b,hb,hq⟩ := hrep
  refine ⟨b,?_,d,hq⟩
  rw [hb,hc, ← IntegralKronecker.homologyComparison_naturality,
    ← IntegralKronecker.homologyComparison_naturality, ← hj,
    IntegralKronecker.integralHomologyMap_comp]
  rfl

end HodgeAtoms
