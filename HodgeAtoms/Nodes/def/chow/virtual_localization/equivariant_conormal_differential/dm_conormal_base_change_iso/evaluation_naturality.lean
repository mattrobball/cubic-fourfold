module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.direct_image_values

/-!
# Naturality of the evaluation of a direct image section

Two lemmas on `dmEvaluateDirectImage`: restricting the point of the inverse image restricts
the evaluation of a section of a direct image module, and restricting a section of a direct
image along a morphism of étale objects of the target agrees with evaluating at the image point.

Taken from the proved part of `probe_scratch.lean` on run `opencode-1225-7xa4`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Restricting a point of the inverse image of a scheme chart restricts the evaluation of a
section of a direct image module. -/
theorem dmEvaluateDirectImage_point_map
    {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (f : V' ⟶ V)
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V))
    (y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj M).val.obj
      (op W)) :
    dmEvaluateDirectImage i hX hF M
        (((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W))).obj.map f.op a) y =
      M.val.map f.op (dmEvaluateDirectImage i hX hF M a y) := by
  rw [dmEvaluateDirectImage_def, dmEvaluateDirectImage_def]
  exact HodgeAtoms.Stack.evaluateDirectImageSection_point_map
    (inducedEtaleRingedToposMorphism i hX hF).geometric
    ((SheafOfModules.toSheaf _ ⋙ sheafCompose
      (etaleTopology F.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) f a y

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a section of a direct image along a morphism of étale objects of the target and
evaluating at the restricted point gives the same result as evaluating at the image point. -/
theorem dmEvaluateDirectImage_section_map
    {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    {W W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (v : W' ⟶ W)
    {V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W'))).obj.obj (op V'))
    (y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj M).val.obj
      (op W)) :
    dmEvaluateDirectImage i hX hF M a
        (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism i hX hF)).obj M).val.map v.op y) =
      dmEvaluateDirectImage i hX hF M
        (((inducedEtaleRingedToposMorphism i hX hF).geometric.L.map
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map v))).hom.app (op V') a) y := by
  conv_lhs => rw [dmEvaluateDirectImage_def]
  conv_rhs => rw [dmEvaluateDirectImage_def]
  rw [HodgeAtoms.Stack.moduleDirectImage_map_apply
    (inducedEtaleRingedToposMorphism i hX hF) M v y]
  exact (HodgeAtoms.Stack.evaluateDirectImageSection_section_map
    (inducedEtaleRingedToposMorphism i hX hF).geometric
    ((SheafOfModules.toSheaf _ ⋙ sheafCompose
      (etaleTopology F.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj M) v a y)

end HodgeAtoms
