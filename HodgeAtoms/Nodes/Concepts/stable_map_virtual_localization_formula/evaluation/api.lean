module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- At a stabilizing identity stage, evaluation on the reparametrized fixed stack
admits a coherent equivariant structure with its given slice map. -/
theorem identityStageEquivariantEvaluation
    {S : Scheme.{0}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    [IsFiltered (TorusReparametrizations T)] (R : ReparametrizedHomotopyFixedData X A)
    (hT : IsSplitTorusOver T) :
    let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
    (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
      (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
    let L := R.colimit.stackification.stack
    let B := trivialCoherentAction (yonedaGrp.obj T) L.val
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
    ∃ α : B.action ⟶ A.action,
      (B.restrict ▸ A.restrict ▸ J.whiskerLeft α : L.val ⟶ X.val) = R.toOriginal.hom := by
  intro s hs L B J
  let lifts (D : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :=
    ∃ α : B.action ⟶ D.action,
      (B.restrict ▸ D.restrict ▸ J.whiskerLeft α : L.val ⟶ X.val) = R.toOriginal.hom
  change lifts A
  rw [← CoherentGroupPresheafAction.restrictGroup_yonedaGrp_id T A]
  let D := A.restrictGroup (yonedaGrp.map (𝟙 T))
  obtain ⟨α, hα, hn⟩ := torusFixed_equivariantEvaluation_of_stageEquivalence R s hs
  let β : B.action ⟶ D.action := α
  refine ⟨β, ?_⟩
  have he : HEq (J.whiskerLeft β) R.toOriginal.hom :=
    strongTrans_heq_of_components B.restrict D.restrict (fun U => hα U.as)
      (fun f => hn f.as)
  exact eq_of_heq ((heq_of_eqRec_eqRec_eq (Hom := fun F G => F ⟶ G)
    B.restrict D.restrict (s := J.whiskerLeft β) rfl).symm.trans he)

end HodgeAtoms
