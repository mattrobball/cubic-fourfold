module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]


end

set_option backward.isDefEq.respectTransparency false in
/-- For a square of ringed-topos morphisms with an invertible comparison of its
composites, express compatibility of the relative representable isomorphism
with the absolute representable map via the two induced maps into the pulled-back
absolute representable. -/
def isChartSliceRepresentableComparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D) (B : Over U) (W : Over V)
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    [HasWeakSheafify (J.over U) (Type w)] [HasWeakSheafify (K.over V) (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : rEt.geometric.L ≅ J.overPullback (Type w) U)
    (restrictionFl : rFl.geometric.L ≅ K.overPullback (Type w) V)
    (absolute :
      v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) ⟶
        (presheafToSheaf K (Type w)).obj (yoneda.obj W.left))
    (relative :
      vU.geometric.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
        (presheafToSheaf (K.over V) (Type w)).obj (yoneda.obj W)) : Prop :=
  let YB := (presheafToSheaf J (Type w)).obj (yoneda.obj B.left)
  let YW := (presheafToSheaf K (Type w)).obj (yoneda.obj W.left)
  CommSq
    relative.hom
    (vU.geometric.L.map (chartSliceYonedaProjection J B ≫ restrictionEt.inv.app YB))
    (chartSliceYonedaProjection K W)
    (square.toGeometricIso.alpha.hom.app YB ≫ rFl.geometric.L.map absolute ≫ restrictionFl.hom.app YW)









end HodgeAtoms.Stack
