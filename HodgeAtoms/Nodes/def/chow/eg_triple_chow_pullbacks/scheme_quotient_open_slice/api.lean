module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_slice
import all HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

lemma sliceExtensionTotalComparison_ofAlgSpace_to_ofSlice_obj {S : Scheme.{u}} (B : Over S)
    (hFB_grp : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).obj ⟨U⟩))
    (hFB_stack : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B)).IsStack (Scheme.fppfTopology.over S))
    {T : Scheme.{u}} (g : T ⟶ B.left) :
    (sliceExtensionTotalComparison (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj B))).obj
      ⟨T, ((ofAlgSpace_to_ofSlice B hFB_grp hFB_stack).left.app ⟨op T⟩).toFunctor.obj ⟨⟨g⟩⟩⟩ =
    ⟨Over.mk (g ≫ B.hom), ULift.up (Discrete.mk (Over.homMk g rfl : Over.mk (g ≫ B.hom) ⟶ B))⟩ := by rfl

end HodgeAtoms.Stack
