module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_fibre_data_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.atlas_chart_lift_fibre_data_thin
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-!
# The 2-fibre product of the refined atlas chart with a test scheme is representable

Given the chart configuration of `atlas_chart_lift_space_rep` and the representability of the
chart map to `X`, the 2-fibre product of the lift `h_{A'U} ⟶ X ×_S h_T` with any test map from a
scheme stack is represented by an algebraic space, with comparison equivalences.
-/

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If `f : h_Y ⟶ X` is representable by algebraic spaces and is equipped with a 2-cell over `S`
to a map `g : h_Y ⟶ h_T`, then the 2-fibre product of the induced lift with any map from a scheme
stack into `X ×_S h_T` is represented by an algebraic space. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_fibre_data"]
theorem atlas_chart_lift_fibre_data
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    {T Y : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (f : (schemeStack Y).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : (schemeStack Y).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor)
    (θ : (f ≫ p) ≅ (g ≫ t))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (T' : Scheme.{u})
    (t' : (schemeStack T').toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor) :
    Nonempty (SpaceRep (twoFibreProductLift p t f g θ) t') := by
  classical
  let L : (schemeStack Y).toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor :=
    twoFibreProductLift p t f g θ
  haveI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (L.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor))) := by
    intro b
    haveI : Small.{u} (CategoricalPullback (L.app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor) := by
      apply small_of_surjective.{u, u + 1, u} (f := fun s :
          Σ (y : b.unop ⟶ Y) (w' : b.unop ⟶ T'),
            ((L.app ⟨b⟩).toFunctor.obj
                (⟨⟨y⟩⟩ : (schemeStack Y).toSchPseudofunctor.obj ⟨b⟩) ≅
              (t'.app ⟨b⟩).toFunctor.obj
                (⟨⟨w'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩)) =>
        ⟨⟨⟨s.1⟩⟩, ⟨⟨s.2.1⟩⟩, s.2.2⟩)
      intro c
      rcases c with ⟨⟨⟨y⟩⟩, ⟨⟨w'⟩⟩, e⟩
      exact ⟨⟨y, w', e⟩, rfl⟩
    infer_instance
  exact spaceRep_from_isoClasses L t'
    (atlasChartLiftFibreData_isoClassPresheaf_isAlgebraicSpace p V t f g θ hf T' t'
      L rfl)
    (atlas_chart_lift_fibre_data_thin p V t f g θ hf T' t' L rfl).1
    (atlas_chart_lift_fibre_data_thin p V t f g θ hf T' t' L rfl).2

end HodgeAtoms.Stack
