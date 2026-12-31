module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientSquareFibrewiseEquivalence
import HodgeAtoms.Nodes.def.stack_layer.coherent_action_restriction_public.restrictGroupHom.api

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For the trivial coherent action of a group scheme `G` on an fppf stack `F`, the quotient
`[F/G]` with its projection to `F` (from a supplied descent of the identity cocone) and its
forgetful morphism to the classifying stack `BG` forms a 2-Cartesian square over the base:
`[F/G] = F × BG`. -/
@[blueprint "trivial_action_quotient_square"]
theorem trivialActionQuotientSquare {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc) :
    IsTwoCartesian (trivialActionQuotientProjection G F desc hdesc).left
      (stackActionQuotientForget G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).left
      (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
      (quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase := by
  have hsq2 : IsTwoCartesian
      (StackOver.ofSliceMap
        (stackActionQuotient_isStack G F
          ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
            (yonedaGrp.map (𝟙 G)))
          (stackActionQuotientSlicePresentation G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).1
          (stackActionQuotientSlicePresentation G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).2.val
          (stackActionQuotientSlicePresentation G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).2.property).1 F.property.1
        (stackActionQuotient_isStack G F
          ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
            (yonedaGrp.map (𝟙 G)))
          (stackActionQuotientSlicePresentation G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).1
          (stackActionQuotientSlicePresentation G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).2.val
          (stackActionQuotientSlicePresentation G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).2.property).2 F.property.2 desc).left
      (stackActionQuotientForget G F
        ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
          (yonedaGrp.map (𝟙 G)))).left
      (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
      (quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase := by
    refine ⟨{ isGroupoidValued_source :=
                (StackOver.ofSlice F.val F.property.1 F.property.2).X.isGroupoid
              isGroupoidValued_target := (schemeStack S).isGroupoid
              isGroupoidValued_base :=
                (quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).X.isGroupoid
              apex := (stackActionQuotient G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).X.toSchPseudofunctor
              fst := (StackOver.ofSliceMap
                (stackActionQuotient_isStack G F
                  ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                    (yonedaGrp.map (𝟙 G)))
                  (stackActionQuotientSlicePresentation G F
                    ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                      (yonedaGrp.map (𝟙 G)))).1
                  (stackActionQuotientSlicePresentation G F
                    ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                      (yonedaGrp.map (𝟙 G)))).2.val
                  (stackActionQuotientSlicePresentation G F
                    ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                      (yonedaGrp.map (𝟙 G)))).2.property).1 F.property.1
                (stackActionQuotient_isStack G F
                  ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                    (yonedaGrp.map (𝟙 G)))
                  (stackActionQuotientSlicePresentation G F
                    ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                      (yonedaGrp.map (𝟙 G)))).1
                  (stackActionQuotientSlicePresentation G F
                    ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                      (yonedaGrp.map (𝟙 G)))).2.val
                  (stackActionQuotientSlicePresentation G F
                    ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                      (yonedaGrp.map (𝟙 G)))).2.property).2 F.property.2 desc).left
              snd := (stackActionQuotientForget G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).left
              comm := eqToIso (by
                exact (CategoryTheory.Over.w (StackOver.ofSliceMap
          (stackActionQuotient_isStack G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))
            (stackActionQuotientSlicePresentation G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).1
            (stackActionQuotientSlicePresentation G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).2.val
            (stackActionQuotientSlicePresentation G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).2.property).1 F.property.1
          (stackActionQuotient_isStack G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))
            (stackActionQuotientSlicePresentation G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).1
            (stackActionQuotientSlicePresentation G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).2.val
            (stackActionQuotientSlicePresentation G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).2.property).2 F.property.2 desc)).trans (CategoryTheory.Over.w (stackActionQuotientForget G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G))))).symm)
              isEquivalence :=
                trivialActionQuotientSquare_fibrewiseEquivalence G F hdesc },
            rfl, HEq.rfl, HEq.rfl⟩
  have aux : ∀ (Bact : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
      (hB : (trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
        (yonedaGrp.map (𝟙 G)) = Bact),
      IsTwoCartesian ((congrArg (fun Bact => StackOver.Hom
          (stackActionQuotient G F Bact)
          (StackOver.ofSlice F.val F.property.1 F.property.2)) hB).mp
          (StackOver.ofSliceMap
            (stackActionQuotient_isStack G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))
              (stackActionQuotientSlicePresentation G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).1
              (stackActionQuotientSlicePresentation G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).2.val
              (stackActionQuotientSlicePresentation G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).2.property).1 F.property.1
            (stackActionQuotient_isStack G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))
              (stackActionQuotientSlicePresentation G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).1
              (stackActionQuotientSlicePresentation G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).2.val
              (stackActionQuotientSlicePresentation G F
                ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                  (yonedaGrp.map (𝟙 G)))).2.property).2 F.property.2 desc)).left
        (stackActionQuotientForget G F Bact).left
        (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
        (quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase := by
    intro Bact hB
    subst hB
    exact hsq2
  exact aux _ (trivialCoherentAction_restrictGroup _ _)

end HodgeAtoms.Stack
