module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.Embedding.TruncGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w u

section SingleSite

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]





end SingleSite

section ChartModel

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- Factor a ringed-topos morphism through the pure topological inverse image of its
source structure sheaf followed by the change-of-rings morphism on the target site. -/
def ringedToposFactorizationIso {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) :
    let B := (Sheaf.ringedInverseImage f.geometric).obj R
    let fGeom : Sheaf.RingedToposMorphism R B := ⟨f.geometric, 𝟙 B⟩
    let gRing : Sheaf.RingedToposMorphism B S := ringedToposMorphismOfRingMap f.structureMap
    Sheaf.RingedToposMorphism.Iso (fGeom.comp gRing) f := by
  intro B fGeom gRing
  refine Sheaf.RingedToposMorphism.Iso.mk (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
    (f := GeometricMorphism.comp f.geometric (GeometricMorphism.id K))
    (g := f.geometric) (Functor.rightUnitor f.geometric.L)) ?_
  have h := (Sheaf.RingedToposMorphism.ringedUnitorCompatibility fGeom).2
  change (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
        (f := GeometricMorphism.comp f.geometric (GeometricMorphism.id K))
        (g := f.geometric) (Functor.rightUnitor f.geometric.L))).hom.app R ≫ 𝟙 B =
    (Sheaf.RingedToposMorphism.comp fGeom (Sheaf.RingedToposMorphism.id B)).structureMap at h
  rw [Category.comp_id] at h
  have h1 := congrArg (fun m => m ≫ f.structureMap) h
  simpa only [Category.assoc, Sheaf.RingedToposMorphism.comp,
    Sheaf.RingedToposMorphism.id, ringedToposMorphismOfRingMap, gRing, fGeom] using h1




end ChartModel

end HodgeAtoms.Stack
