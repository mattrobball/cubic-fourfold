module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.adjunction_endpoint_transport

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_paste.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.right_post
public section

namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans Bicategory

attribute [local instance] _root_.Child1

universe w

section DescendedMapApply

variable {C C' D D' E E' : Type w}
  [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
  [SmallCategory E] [SmallCategory E']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
  {R : Sheaf J CommRingCat.{w}} {R' : Sheaf J' CommRingCat.{w}}
  {B : Sheaf K CommRingCat.{w}} {B' : Sheaf K' CommRingCat.{w}}
  {T : Sheaf M CommRingCat.{w}} {T' : Sheaf M' CommRingCat.{w}}
  (ε : RingedToposMorphism R B) (ε' : RingedToposMorphism R' B')
  (η : RingedToposMorphism R R')
  (p : RingedToposMorphism B B') (q : RingedToposMorphism T T')
  (F : RingedToposMorphism T B) (F' : RingedToposMorphism T' B')
  (e : RingedToposMorphism.Iso (ε.comp p) (η.comp ε'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]

set_option backward.isDefEq.respectTransparency false in
/-- Change the base on the receiving total site after descending the
cotangent comparison, preserving the given augmentation cell. -/
theorem bigJFixed_descended_paste
    (H : RingedToposMorphism T B')
    (δ : RingedToposMorphism.Iso (F.comp p) H)
    (u : RingedToposMorphism.Iso H (q.comp F')) :
    let k := (inverseImageTwoMorphismComparison u.toGeometricIso).hom.app T ≫
      (inverseImageCompositionComparison q.geometric F'.geometric).hom.app T ≫
      (ringedInverseImage F'.geometric).map q.structureMap
    ∃ hk : k ≫ F'.structureMap = H.structureMap,
      ringedToposCotangentDescendedMap ε ε' η p (RingedToposMorphism.id _) F H e
        (δ.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor _))) ≫
          (unboundedTotalDirectImage ε').map
            (cotangentIdentityChange H.structureMap F'.structureMap k hk) =
        ringedToposCotangentDescendedMap ε ε' η p q F F' e (δ.trans u) := by
  intro k
  obtain ⟨hk,hh⟩ := bigJFixed_square_paste F p H q F' δ u
  refine ⟨hk, ?_⟩
  let z := δ.trans (ringedToposIsoSymm (RingedToposMorphism.leftUnitor H))
  have hb : ringedToposCotangentBaseChange.{w} F H (RingedToposMorphism.id _) p z ≫
      cotangentIdentityChange H.structureMap F'.structureMap k hk =
      ringedToposCotangentBaseChange.{w} F F' q p (δ.trans u) := by
    rw [ringedToposCotangentBaseChange_def, ringedToposCotangentBaseChange_def]
    exact ringedToposCotangentMap_postcomp F.structureMap H.structureMap F'.structureMap p
      _ k _ _ hk _ hh
  rw [ringedToposCotangentDescendedMap_apply, ringedToposCotangentDescendedMap_apply]
  dsimp only
  rw [← Adjunction.homEquiv_naturality_right, Category.assoc, Category.assoc, hb]
  rfl

end DescendedMapApply
end HodgeAtoms
