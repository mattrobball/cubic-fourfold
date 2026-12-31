module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The base scheme of the torsor of a quotient test is the specified test,
naturally and by the presentation's actual transport on each object. -/
@[blueprint "action_quotient_underlying_test_marking"]
def actionQuotientUnderlyingTestMarking {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let c := sliceExtensionTotalComparison P.1
    let R := c ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    {i : R ⋙ totalProj H ≅ Pseudofunctor.CoGrothendieck.forget (sliceExtension P.1) //
      ∀ x, i.hom.app x = eqToHom
        ((congrArg Over.left (Functor.congr_obj P.2.property (c.obj x))).trans x.fiber.2)} := by
  intro P H c R
  let a := Functor.isoWhiskerRight (eqToIso P.2.property) (Over.forget S)
  let b := sliceExtensionTotalComparisonProjection P.1
  refine ⟨Functor.isoWhiskerLeft c a ≪≫ b, ?_⟩
  intro x
  change (Over.forget S).map ((eqToIso P.2.property).hom.app (c.obj x)) ≫ eqToHom x.fiber.2 = _
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans]

end HodgeAtoms.Stack
