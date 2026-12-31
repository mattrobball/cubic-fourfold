module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.CoherentEquivariantMaps
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-! # Total-category comparisons for the action quotient forgetful map

The total functor of `stackActionQuotientForget` is identified, under the slice-extension
comparisons, with the total functor of the slice forgetful map, and the latter with the
presentation of the action quotient composed with the forgetful functor from coherent
equivariant maps.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Helper: canonical `sliceExtensionTotalComparison` isomorphism for `stackActionQuotientForget`. -/
def stackActionQuotientForgetTotalIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X_P : FppfSliceStack S)
    (A_P : CoherentGroupPresheafAction (yonedaGrp.obj G) X_P.val) :
    let presP := stackActionQuotientSlicePresentation G X_P A_P
    let BGSlice := quotientSlice G.X (Over.mk (𝟙 S))
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G X_P A_P).left ⋙
        sliceExtensionTotalComparison BGSlice ≅
      sliceExtensionTotalComparison presP.1 ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_P A_P) := by
  exact StackOver.ofSliceMapComparison _ _ _ _ _

/-- Helper: canonical isomorphism `CoGrothendieck.map (stackActionQuotientSliceForget ...) ≅
presP.2.val.functor ⋙ F_forget`. -/
def stackActionQuotientSliceForgetTotalIso {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X_P : FppfSliceStack S)
    (A_P : CoherentGroupPresheafAction (yonedaGrp.obj G) X_P.val) :
    let presP := stackActionQuotientSlicePresentation G X_P A_P
    let F_forget := Pseudofunctor.CoGrothendieck.forget
      (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A_P).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X_P A_P) ≅
      presP.2.val.functor ⋙ F_forget := by
  let presP := stackActionQuotientSlicePresentation G X_P A_P
  let BGSlice := quotientSlice G.X (Over.mk (𝟙 S))
  let F_forget := Pseudofunctor.CoGrothendieck.forget
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A_P).toPseudofunctor.comp
      (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have hBG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (BGSlice.obj ⟨U⟩) :=
    fun U => by change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop); infer_instance
  exact strongTransOfFibredFunctorIso hBG (presP.2.val.functor ⋙ F_forget)
    (eqToIso presP.2.property)

end HodgeAtoms.Stack
