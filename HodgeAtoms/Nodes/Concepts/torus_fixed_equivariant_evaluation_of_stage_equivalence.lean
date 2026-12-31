module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_equivariant_evaluation
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Transfer the universal stage fixing across an equivalence with the bicolimit. -/
@[blueprint "torus_fixed_equivariant_evaluation_of_stage_equivalence"]
theorem torusFixed_equivariantEvaluation_of_stageEquivalence
    {S : Scheme.{u}} {T : Grp (Over S)} {X : FppfSliceStack S}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    [IsFiltered (TorusReparametrizations T)] (R : ReparametrizedHomotopyFixedData X A)
    (i : TorusReparametrizations T)
    (hi : ∀ U : (Over S)ᵒᵖ,
      (((stackUnderlying (Scheme.fppfTopology.over S)).map
        (R.colimit.cocone.leg i)).app ⟨U⟩).toFunctor.IsEquivalence) :
    let forget := stackUnderlying (Scheme.fppfTopology.over S)
    let π := Grothendieck.forget (deloopedPresheaf i.presheaf)
    let pull := Grothendieck.map
      (Functor.whiskerRight i.overTarget (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
    let L := R.colimit.stackification.stack.val
    ∃ α : π.toPseudofunctor.comp L ⟶ pull.toPseudofunctor.comp A.action,
      (∀ U : (Over S)ᵒᵖ,
        HEq (α.app ⟨i.presheaf.singleObjSection.toFunctor.obj U⟩) ((forget.map R.toOriginal).app ⟨U⟩)) ∧
      (∀ {U V : (Over S)ᵒᵖ} (f : U ⟶ V),
        HEq (α.naturality ⟨i.presheaf.singleObjSection.toFunctor.map f⟩)
          ((forget.map R.toOriginal).naturality ⟨f⟩)) := by
  intro forget π pull L
  let Y := (R.stages.diagram.obj ⟨i⟩).val
  let J := i.presheaf.singleObjSection.toFunctor.toPseudofunctor
  let ℓ : Y ⟶ L := forget.map (R.colimit.cocone.leg i)
  have : ∀ a, (ℓ.app a).toFunctor.IsEquivalence := fun ⟨U⟩ => hi U
  have hL : J.comp (π.toPseudofunctor.comp L) = L := (trivialCoherentAction i.presheaf L).restrict
  have hY : J.comp (π.toPseudofunctor.comp Y) = Y := (trivialCoherentAction i.presheaf Y).restrict
  have hX : J.comp (pull.toPseudofunctor.comp A.action) = X.val :=
    (A.restrictGroup i.overTarget).restrict
  let E := ℓ.equivalenceOfIsEquivalence
  have hk : HEq (J.whiskerLeft (π.toPseudofunctor.whiskerLeft E.inv)) E.inv :=
    strongTrans_heq_of_components hL hY (fun _ => HEq.rfl) (fun _ => HEq.rfl)
  obtain ⟨α₀, ⟨hα₀, -⟩, -⟩ := torusFixedStageEquivariantEvaluation R.stages i
  have hψ : HEq (J.whiskerLeft α₀) (forget.map (R.stages.forget.leg i)) :=
    heq_of_eqRec_eqRec_eq (Hom := fun F G => F ⟶ G) hY hX hα₀
  obtain ⟨e, -⟩ := R.compatible
  have c : E.inv ≫ ℓ ≅ 𝟙 L := E.counit
  have d : ℓ ≫ forget.map R.toOriginal ≅ forget.map (R.stages.forget.leg i) :=
    (forget.mapComp (R.colimit.cocone.leg i) R.toOriginal).symm ≪≫ forget.map₂Iso (e i)
  obtain ⟨α, hα⟩ := exists_strongTrans_whiskerLeft_heq J (fun x => ⟨x.as.base⟩) (fun _ => rfl)
    (fun _ => rfl) hL hY hX (π.toPseudofunctor.whiskerLeft E.inv) hk α₀ hψ c d
  have hcomp := strongTrans_heq_components hL hX hα
  exact ⟨α, fun U => hcomp.1 ⟨U⟩, fun f => hcomp.2 ⟨f⟩⟩

end HodgeAtoms
