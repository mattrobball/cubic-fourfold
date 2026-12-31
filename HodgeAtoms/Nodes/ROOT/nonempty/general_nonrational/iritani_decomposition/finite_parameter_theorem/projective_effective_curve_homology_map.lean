module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- Pushforward of the monoid of effective integral projective curve classes along a morphism
of complex schemes. -/
noncomputable def projectiveEffectiveCurveHomologyMap
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y) :
    projectiveEffectiveCurveHomology X →+ projectiveEffectiveCurveHomology Y where
  toFun β :=
    ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f)) β.1,
      (AddSubmonoid.mem_comap.mp (projectiveEffectiveCurveHomology_le_comap f β.2))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)

end HodgeAtoms
