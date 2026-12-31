module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] _root_.Child1

namespace HodgeAtoms.SchemeEtaleZariski

universe u

local notation:max "L(" m ")" => ringedToposTotalLeftPullback _ _ m

/-- The unbounded direct-image comparison, constructed as the right mate of the
inverse of the change-of-topology pullback isomorphism. -/
@[blueprint "scheme_etale_zariski_derived_direct_image_comparison"]
def schemeEtaleZariskiDerivedDirectImageComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    unboundedTotalDirectImage fZ ⋙ L(εS) ⟶ L(εX) ⋙ unboundedTotalDirectImage fE := by
  intro hX hS fZ fE εX εS
  exact mateEquiv (derivedPullbackDirectImageAdjunction _ _ fZ).derivedAdj
    (derivedPullbackDirectImageAdjunction _ _ fE).derivedAdj
    (schemeEtaleZariskiDerivedPullbackComparison f).inv

end HodgeAtoms.SchemeEtaleZariski
