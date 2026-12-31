module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.stage_full.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.unit_section
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_evaluation_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.torusFixedFiberCat

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- Fullness and faithfulness transport along an equality of source categories. -/
theorem full_faithful_of_source_eq {C D E : Cat.{u, u + 1}} (h : C = D) (F : C ⥤ E)
    (G : D ⥤ E) [G.Full] [G.Faithful] (hF : (eqToHom h.symm).toFunctor ⋙ F = G) :
    F.Full ∧ F.Faithful := by
  subst h
  change F = G at hF
  rw [hF]
  exact ⟨inferInstance, inferInstance⟩

/-- Forgetting the homotopy fixed structure at any reparametrization is fully faithful
on the slice over each test scheme. -/
theorem torusFixedStage_sliceFullFaithful (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T) (U : (Over S)ᵒᵖ) :
    ((D.forget.leg i).hom.app ⟨U⟩).toFunctor.Full ∧
    ((D.forget.leg i).hom.app ⟨U⟩).toFunctor.Faithful := by
  cases U with | op U =>
  obtain ⟨W, π, e, g, he, hg, univ, hf⟩ :=
    splitTorus_faithful_unit_test X hDM hSep i.source_isSplitTorusOver U
  obtain ⟨E, hE⟩ := HomotopyFixedFiber.evaluate_lift i.overTarget A U
  have hfullE : E.Full := HomotopyFixedFiber.full_of_faithful_unit i.presheafIso i.overTarget A
    X.property.1 π e he g hg univ hf E hE
  have hfaith := homotopyFixedFiber_evaluate_faithful i.overTarget A X.property.1 U
  have hcomp : (E ⋙ actionFiberInclusion A U).Faithful := hE.symm ▸ hfaith
  have hfaithE : E.Faithful := CategoryTheory.Functor.Faithful.of_comp E (actionFiberInclusion A U)
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate i.overTarget A U)
  let R := (ShrinkHoms.equivalence.{u} (HomotopyFixedFiber i.overTarget A U)).inverse
  have h : (eqToHom (D.fiber_eq i U).symm).toFunctor ⋙
      ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor = R ⋙ E := by
    apply actionFiberInclusion_cancel A U
    exact (D.evaluate i U).trans (congrArg (R ⋙ ·) hE.symm)
  have hfullR : R.Full := by unfold R; infer_instance
  have hfaithR : R.Faithful := by unfold R; infer_instance
  exact @full_faithful_of_source_eq _ _ (X.val.obj ⟨op U⟩) (D.fiber_eq i U)
    ((D.forget.leg i).hom.app ⟨op U⟩).toFunctor (R ⋙ E)
    (@CategoryTheory.Functor.Full.comp _ _ _ _ _ _ R E hfullR hfullE)
    (@CategoryTheory.Functor.Faithful.comp _ _ _ _ _ _ R E hfaithR hfaithE) h

end HodgeAtoms
