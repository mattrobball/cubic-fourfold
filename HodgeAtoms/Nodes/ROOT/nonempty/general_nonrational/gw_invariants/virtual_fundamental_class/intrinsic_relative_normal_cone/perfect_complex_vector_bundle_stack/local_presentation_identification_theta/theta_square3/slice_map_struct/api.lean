module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms

public noncomputable section

open CategoryTheory Opposite
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- The underlying sheaf map of `sliceMapRingedMorphism R a` matches the inverse-image
identification `sliceMapRingedMorphism_geometric_L`. -/
theorem sliceMapRingedMorphism_struct_underlying
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) {U U' : C} (a : U' ⟶ U) :
    (underlyingInverseImageIdentification (sliceMapRingedMorphism R a).geometric).hom.app (R.over U) ≫
      (sheafCompose (J.over U') (forget CommRingCat.{w})).map
        (sliceMapRingedMorphism R a).structureMap =
      (eqToIso (sliceMapRingedMorphism_geometric_L R a)).hom.app
        ((sheafCompose (J.over U) (forget CommRingCat.{w})).obj (R.over U)) :=
  continuousPushforwardRingedMorphism_struct_underlying (K := J.over U')
    (F := Over.map a) (R.over U)

end HodgeAtoms.Stack
