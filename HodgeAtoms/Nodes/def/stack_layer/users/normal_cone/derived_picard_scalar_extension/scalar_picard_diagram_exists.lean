module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram.compatible.api

@[expose] public section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

section ScalarDiagramExists

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w})

/-- A coherent scalar Picard presentation exists for every arrow of sheaves of modules:
the scalar action is by pushforward along multiplication by sections. -/
@[blueprint "scalar_picard_diagram_exists"]
theorem scalarPicard_diagramExists (d : Arrow (SheafOfModules.{w} O)) :
    ∃ (H : PicardStackDiagram (Grothendieck (scalarMonoids O.obj)))
      (h : H.Transition)
      (η : ((H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).Hom
        (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj d))
        (PicardStackDiagram.reindexTransition
          (multiplicativeScalarRestrictionSection O.obj).toFunctor h)
        (quotientPicardRestriction J ((SheafOfModules.toSheaf O).mapArrow.obj d)))),
      CoherentScalarPicardPresentation d H h η := by
  exact ⟨scalarDiagram J O d, scalarDiagramTransition J O d, scalarDiagramEta J O d,
    scalarDiagram_coherentPresentation J O d⟩

end ScalarDiagramExists

end HodgeAtoms.Stack
