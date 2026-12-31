module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.comparison_composition_geometric_cells.equivariant_total
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_total
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.mixed_section_arrow
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget

/-- Compare the atlas and its projection with the marked unit and torsor forgetful functor. -/
theorem mixedAtlasComparisons {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    let P := stackActionQuotientSlicePresentation T X.stack X.action
    let I := sliceExtensionTotalComparison X.stack.val
    let N := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    Nonempty (map A ⋙ W ≅ I ⋙ N.functor) ∧
      Nonempty (map q.left ⋙ sliceExtensionTotalComparison F ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _) ∧
      W.IsEquivalence := by
  intro S T M q F A P I N W
  let j := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose
  let i := (atlasMap_totalComparison T X.stack X.action).some
  let θ := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose_spec.choose_spec.2.2.choose
  let eK : map A ⋙ W ≅ I ⋙ N.functor :=
    (Functor.associator (map A) (sliceExtensionTotalComparison P.1) P.2.val.functor).symm ≪≫
      Functor.isoWhiskerRight i P.2.val.functor ≪≫
      Functor.associator I (map j) P.2.val.functor ≪≫ Functor.isoWhiskerLeft I θ
  let eQ := (exists_quotientForget_marking T X.stack X.action).choose
  haveI : W.IsEquivalence :=
    have := sliceExtensionTotalComparison_isEquivalence P.1
    Functor.isEquivalence_trans (sliceExtensionTotalComparison P.1) P.2.val.functor
  exact ⟨⟨eK⟩, ⟨eQ⟩, inferInstance⟩
end
end HodgeAtoms
