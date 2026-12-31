module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- There is a neutral map naturally identified on total
categories with the trivial torsor functor over schemes. -/
theorem neutralTotalMarking {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    ∃ (t : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (e : Pseudofunctor.CoGrothendieck.map t ⋙ sliceExtensionTotalComparison F ≅
        schemeStackTotalFunctor S ⋙ trivialTorsorFunctor G),
      ∀ x, ∃ h, (totalProj F).map (e.hom.app x) = eqToHom h := by
  intro F
  let D := (quotientStackOver G.X (Over.mk (𝟙 S))).X
  have : (sliceExtensionTotalComparison F).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence F
  obtain ⟨t, e, he⟩ := exists_strongTrans_of_model
    (F := (schemeStack S).toSchPseudofunctor) (H := sliceExtension F)
    (fun U => D.isGroupoid U.unop) (totalProj F) (sliceExtensionTotalComparison F)
    (totalComparison_forget F) (schemeStackTotalFunctor S ⋙ trivialTorsorFunctor G)
    ((congrArg (schemeStackTotalFunctor S ⋙ ·)
      (congrArg (· ⋙ Over.forget S) (trivialTorsorFunctor_forget G))).trans
        schemeStackTotalFunctor_forget)
  exact ⟨t, e, he⟩

end HodgeAtoms.Stack
