module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex

public section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The obstruction complex is the derived dual of the derived direct image of the pulled-back
tangent coefficient. -/
@[blueprint "relative_map_obstruction_complex_eq"]
theorem relativeMapObstructionComplex_eq
    {Y U M : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : DifferentialStackModules Y) :
    relativeMapObstructionComplex F π hY hU hM Ω =
      (letI := (derivedSheafMonoidalClosed (Ret[Y])).some
       letI := (derivedSheafMonoidalClosed (Ret[M])).some
       (ihom ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj
          ((dmStackDerivedPullback F hY hU).obj
            ((ihom ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω)).obj
              (𝟙_ Der[Y]))))).obj (𝟙_ Der[M])) := by
  rfl

end HodgeAtoms.Stack
