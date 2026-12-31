module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The total comparison carries a vertical arrow of the quotient stack to a lift of the identity. -/
theorem quotientStackOver_vertical_lift {S : Scheme.{u}} (G P : Over S)
    [GrpObj G] [ModObj G P] [IsAffineHom G.hom] :
    let K := (quotientStackOver G P).X.toSchPseudofunctor
    let H := quotientSlice G P
    let σ : K.CoGrothendieck ⥤ H.CoGrothendieck := sliceExtensionTotalComparison H
    ∀ (V : Scheme.{u}) {x y : K.obj ⟨op V⟩} (f : x ⟶ y),
      (totalProj H).IsHomLift (𝟙 V) (σ.map ((Pseudofunctor.CoGrothendieck.ι K V).map f)) := by
  intro K H σ V x y f
  let φ := (Pseudofunctor.CoGrothendieck.ι K V).map f
  exact IsHomLift.of_fac (p := totalProj H) (𝟙 V) (σ.map φ)
    x.2 y.2 (sliceExtensionTotalComparison_map_base_left H φ).symm

end HodgeAtoms.Stack
