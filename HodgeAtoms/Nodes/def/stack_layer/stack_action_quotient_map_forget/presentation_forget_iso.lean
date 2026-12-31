module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.instIsHomLiftCoGrothendieckOverTotalProjIdValHomEqObj
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_inv_hom_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget

public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

section SliceComparison

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The canonical identification of the total functor of the slice forgetful map with the
composition of the presentation of the action quotient and the projection to the total category
of `BG`. -/
noncomputable def stackActionQuotientSlicePresentationForgetIso (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A) ≅
      (stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
        Pseudofunctor.CoGrothendieck.forget
          (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
            (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor') := by
  let P := stackActionQuotientSlicePresentation G X A
  let BGSlice := quotientSlice G.X (Over.mk (𝟙 S))
  have groupoid : ∀ U : (Over S)ᵒᵖ, IsGroupoid (BGSlice.obj ⟨U⟩) := fun U => by
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop)
    infer_instance
  let fFX := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  let overFX : fFX ⋙ Pseudofunctor.CoGrothendieck.forget BGSlice ≅
      Pseudofunctor.CoGrothendieck.forget P.1 := eqToIso P.2.property
  exact strongTransOfFibredFunctorIso groupoid fFX overFX

end SliceComparison

end HodgeAtoms.Stack
