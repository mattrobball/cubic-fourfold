module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.full
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.ess
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.stack_action_quotient_forget_torsor_marking

import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.sliceSquare

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For the trivial coherent action, the comparison functor from each fibre of the
action quotient `[F/G]` (for the restricted trivial action) to the categorical
pullback of the fibres of `F` and `BG` over the base is an equivalence. -/
@[blueprint "trivial_action_quotient_square_fibrewise_equivalence"]
theorem trivialActionQuotientSquare_fibrewiseEquivalence {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc) :
    ∀ b : Scheme.{u}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (((StackOver.ofSlice F.val F.property.1 F.property.2).toBase).app ⟨b⟩).toFunctor
        (((quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase).app ⟨b⟩).toFunctor
        ((stackActionQuotient G F
          ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
            (yonedaGrp.map (𝟙 G)))).X.toSchPseudofunctor.obj ⟨b⟩)).obj
        (⟨(((StackOver.ofSliceMap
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
                (yonedaGrp.map (𝟙 G)))).2.property).2 F.property.2 desc).left).app
            (LocallyDiscrete.mk b)).toFunctor,
          (((stackActionQuotientForget G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).left).app (LocallyDiscrete.mk b)).toFunctor,
          Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp
              (eqToIso (by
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
              (yonedaGrp.map (𝟙 G))))).symm) :
                @Iso _ Pseudofunctor.StrongTrans.homCategory
                  (((StackOver.ofSliceMap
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
                (yonedaGrp.map (𝟙 G)))).2.property).2 F.property.2 desc).left).vcomp (StackOver.ofSlice F.val F.property.1 F.property.2).toBase)
                  (((stackActionQuotientForget G F
            ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
              (yonedaGrp.map (𝟙 G)))).left).vcomp (quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase))
              (LocallyDiscrete.mk b))⟩ :
          CategoricalPullback.CatCommSqOver
            (((StackOver.ofSlice F.val F.property.1 F.property.2).toBase).app
              ⟨b⟩).toFunctor
            (((quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase).app
              ⟨b⟩).toFunctor
            ((stackActionQuotient G F
              ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup
                (yonedaGrp.map (𝟙 G)))).X.toSchPseudofunctor.obj ⟨b⟩))).IsEquivalence := by
  let A' := (trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup (yonedaGrp.map (𝟙 G))
  let P := stackActionQuotientSlicePresentation G F A'
  let hP := stackActionQuotient_isStack G F A' P.1 P.2.val P.2.property
  let kMap := StackOver.ofSliceMap hP.1 F.property.1 hP.2 F.property.2 desc
  let k := kMap.left
  let p := (stackActionQuotientForget G F A').left
  let f := (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
  let g := (quotientStackOver (Grp.X G) (Over.mk (𝟙 S))).toBase
  let cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (k.vcomp f) (p.vcomp g) :=
      eqToIso ((CategoryTheory.Over.w kMap).trans
        (CategoryTheory.Over.w (stackActionQuotientForget G F A')).symm)
  let Q := quotientSlice G.X (Over.mk (𝟙 S))
  let p' := P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
  have := sliceExtensionTotalComparison_isEquivalence P.1
  have := sliceExtensionTotalComparison_isEquivalence F.val
  have := sliceExtensionTotalComparison_isEquivalence Q
  obtain ⟨ep, hep⟩ := stackActionQuotientForgetTorsorMarking G F A'
  obtain ⟨eQ, heQ⟩ := exists_toBase_marking F.val F.property.1 F.property.2
  obtain ⟨et, het⟩ := exists_toBase_marking Q
    (fun U => by change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop); infer_instance)
    (quotientSlice_isStack G.X (Over.mk (𝟙 S)))
  obtain ⟨sq, hcomm⟩ := twoCartesianSquareAt_of_sliceTotal (S := S)
    (X := (StackOver.ofSlice P.1 hP.1 hP.2).X)
    (Y := (StackOver.ofSlice F.val F.property.1 F.property.2).X)
    (Z := (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    k p f g cell (sliceExtensionTotalComparison P.1) (sliceExtensionTotalComparison F.val)
    (sliceExtensionTotalComparison Q) (Pseudofunctor.CoGrothendieck.map desc) p'
    (Pseudofunctor.CoGrothendieck.forget F.val) (Pseudofunctor.CoGrothendieck.forget Q)
    P.2.property.symm (StackOver.ofSliceMapComparison hP.1 F.property.1 hP.2 F.property.2 desc)
    eQ ep et (fun x => ⟨_, StackOver.ofSliceMapComparison_vertical hP.1 F.property.1
      hP.2 F.property.2 desc x⟩) heQ (fun x => ⟨_, hep x⟩) het
    (fun {a b} n m hn => trivialActionQuotient_sliceTotalFull G F hdesc (t := a) (t' := b) n m hn)
    (trivialActionQuotient_sliceTotalEss G F hdesc)
  exact isEquivalence_of_twoCartesianSquareAt cell sq hcomm

end HodgeAtoms.Stack
