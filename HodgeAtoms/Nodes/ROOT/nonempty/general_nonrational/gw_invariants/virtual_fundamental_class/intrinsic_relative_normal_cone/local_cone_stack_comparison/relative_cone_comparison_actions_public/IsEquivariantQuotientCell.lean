module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeEquivariantComparisonData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
















/-- The compatibility predicate for an invertible modification `cell : f ≅ g` with
respect to fixed equivariant comparison data `dataF` and `dataG`: there exists an
equivariant 2-isomorphism `e` from `dataF.equivariantMap` to `dataG.equivariantMap`
whose induced total-category modification square commutes with `cell` and the stored
total-category natural isomorphisms `dataF.totalIdentification` and
`dataG.totalIdentification`. -/
def IsEquivariantQuotientCell {T : Scheme.{0}}
    {F G : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (A : RelativeConePointedActionData F) (B : RelativeConePointedActionData G)
    {f g : F ⟶ G}
    (dataF : RelativeConeEquivariantComparisonData F G A B f)
    (dataG : RelativeConeEquivariantComparisonData F G A B g)
    (cell : f ≅ g) : Prop :=
  letI : ∀ U, LocallySmall.{0} (F.obj U) := A.locallySmall
  letI : ∀ U, LocallySmall.{0} (G.obj U) := B.locallySmall
  let source := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms F) ⋙
    shrinkHomsTotalComparison F
  let target := sliceExtensionTotalComparison (Pseudofunctor.shrinkHoms G) ⋙
    shrinkHomsTotalComparison G
  ∃ e : Cones.EquivariantIso dataF.equivariantMap dataG.equivariantMap,
      ∀ x, dataF.totalIdentification.hom.app x ≫
        target.map (totalModificationComponent e.iso x).hom =
        (totalModificationComponent cell (source.obj x)).hom ≫
          dataG.totalIdentification.hom.app x


end HodgeAtoms.Stack
