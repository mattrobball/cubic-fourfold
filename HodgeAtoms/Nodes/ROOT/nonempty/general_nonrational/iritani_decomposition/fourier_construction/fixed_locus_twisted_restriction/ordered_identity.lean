module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_local
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.contribution_sum
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
open IsLocalRing
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
/-- Compare the projection with its slice extension in the identity presentation. -/
theorem bigJFixed_ordered_identity (X M : FppfSliceStack S) (α : X.val ⟶ M.val)
    {R : StackOver S} (ψ : StackOver.Hom (OnBase X) R) (g : StackOver.Hom R (OnBase M))
    (hψ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp g.left) (StackOver.ofSliceMap X.property.1 M.property.1 X.property.2 M.property.2 α).left)) :
    let E : StackOver.Hom (OnBase X) (OnBase X) := 𝟙 (OnBase X).toOver
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (ψ.left.vcomp g.left)) := by
  intro E
  refine ⟨fun V => inferInstanceAs (𝟭 ((OnBase X).X.toSchPseudofunctor.obj V)).IsEquivalence,?_⟩
  have eq := stackOver_id_left_vcomp
    (StackOver.ofSliceMap X.property.1 M.property.1 X.property.2 M.property.2 α)
  rw [StackOver.ofSliceMap_left] at hψ eq
  exact ⟨eqToIso eq ≪≫ hψ.some.symm⟩
end HodgeAtoms
