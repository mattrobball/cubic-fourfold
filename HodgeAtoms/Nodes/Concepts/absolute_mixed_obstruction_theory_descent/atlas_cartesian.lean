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

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The specific atlas used in the mixed-stage markings is Cartesian over
the point of the classifying stack classifying the trivial torsor. -/
theorem stackActionQuotientAtlasMap_cartesian {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X,
      IsTwoCartesian (stackActionQuotientAtlasMap G X A).left
        (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      ∀ (T : Scheme.{0}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h := by
  obtain ⟨Φ, hΦ, θ, _, full, ess⟩ := markedUnit_cartesian G X A
  obtain ⟨k, t, hc, ht, eK, _⟩ := stackActionQuotient_unit_naturalSquare G X A Φ hΦ full ess
  obtain ⟨σ⟩ := atlasMap_iso_of_total G X A k Φ θ eK
  exact ⟨t, isTwoCartesian_of_iso_top_bot
    (A := (StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (B := (stackActionQuotient G X A).X) (C := schemeStack S)
    (D := (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (bot := t) (bot' := t) σ (Iso.refl _) hc, ht⟩

end HodgeAtoms.Stack
