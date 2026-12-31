module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_extension_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import TauCeti.CategoryTheory.Bicategory.Basic

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.refined_chart
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_extension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Replace the ambient scheme and lift an étale chart of the centre,
retaining the image of the specified point. -/
theorem coneSpecialization_changeAmbient {X B : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} (W : RelativeConeEmbeddingChart p)
    {P' V₀ : Scheme.{0}} (r : P' ⟶ W.P) (h : V₀ ⟶ W.U) [Etale h]
    (i' : V₀ ⟶ P') [hi'_closed : IsClosedImmersion i'] (comm : i' ≫ r = h ≫ W.i)
    (hrsmooth : IsRepresentableWith (HoldsViaSome @Smooth) ((schemeStackMap r).vcomp W.toTarget))
    (x : V₀)
    (Z : ∀ P : Scheme.{0}, StackInGroupoids.Hom (schemeStack P) B → Prop)
    (hz : Z P' ((schemeStackMap r).vcomp W.toTarget)) :
    ∃ (b : RelativeConeEmbeddingChart p) (y : b.U),
      StackPoints.ofScheme b.toSource y = StackPoints.ofScheme W.toSource (h x) ∧
      Z b.P b.toTarget := by
  let pS : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor := p
  let I : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap i'
  let R : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap r
  let A : (schemeStack V₀).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap h
  let E : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap W.i
  let S : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let T : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
  let hcomp : I ≫ R ≅ A ≫ E :=
    eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq i' r).symm ≪≫
      eqToIso (congrArg HodgeAtoms.schemeStackMap comm) ≪≫
      eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq h W.i)
  let over : E ≫ T ≅ S ≫ pS :=
    Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) T ≪≫
      W.overTarget
  let O1 : I ≫ (R ≫ T) ≅ (A ≫ S) ≫ pS :=
    (α_ I R T).symm ≪≫
      Bicategory.whiskerRightIso hcomp T ≪≫
      α_ A E T ≪≫
      Bicategory.whiskerLeftIso A over ≪≫
      (α_ A S pS).symm
  let W1 : RelativeConeEmbeddingChart p :=
    { U := V₀
      toSource := A ≫ S
      etale := by
        dsimp only [A, S]
        exact compositionRepresentableEtale (HodgeAtoms.schemeStackMap h) W.toSource
          (schemeStackMap_representableEtale h) W.etale
      P := P'
      toTarget := R ≫ T
      smooth := hrsmooth
      i := i'
      isClosedImmersion := hi'_closed
      overTarget := O1 }
  refine ⟨W1, x, ?_, hz⟩
  change StackPoints.ofScheme ((schemeStackMap h).vcomp W.toSource) x = _
  rw [schemeStackMap_def]
  exact StackPoints.ofScheme_precomp W.toSource h x

end HodgeAtoms.Stack
