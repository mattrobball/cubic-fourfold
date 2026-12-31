module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_total

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A comparison on total categories with the marked unit identifies the
top arrow with the selected quotient atlas. -/
theorem atlasMap_iso_of_total {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
    (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let P := stackActionQuotientSlicePresentation G X A
    let j := (stackActionQuotient_unit_marked_exists G X A).choose
    (Pseudofunctor.CoGrothendieck.map j ⋙ P.2.val.functor ≅ Φ) →
    (Pseudofunctor.CoGrothendieck.map k ⋙
      (sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor) ≅
      sliceExtensionTotalComparison X.val ⋙ Φ) →
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor)
      (G := (stackActionQuotient G X A).X.toSchPseudofunctor))
        k (stackActionQuotientAtlasMap G X A).left) := by
  intro P j θ eK
  have := sliceExtensionTotalComparison_isEquivalence P.1
  let L := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let f := Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G X A).left
  obtain ⟨i⟩ := atlasMap_totalComparison G X A
  let eAtlas : f ⋙ L ≅ sliceExtensionTotalComparison X.val ⋙ Φ :=
    (Functor.associator f (sliceExtensionTotalComparison P.1) P.2.val.functor).symm ≪≫
    Functor.isoWhiskerRight i P.2.val.functor ≪≫
    Functor.associator (sliceExtensionTotalComparison X.val)
      (Pseudofunctor.CoGrothendieck.map j) P.2.val.functor ≪≫
    Functor.isoWhiskerLeft (sliceExtensionTotalComparison X.val) θ
  exact ⟨(exists_strongTransIso_of_total_comp L
    (u := k) (v := (stackActionQuotientAtlasMap G X A).left) (eK ≪≫ eAtlas.symm)).choose⟩

end HodgeAtoms.Stack
