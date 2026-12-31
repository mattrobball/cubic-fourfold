module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_global_section_order
public import Mathlib.CategoryTheory.Comma.Arrow

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing

/-- Restriction to an integral substack is the module pullback of the
section, up to isomorphisms of both source and target. -/
theorem restrictSectionToSubstack_arrow
    {B : Scheme.{u}} (X : StackOver B) (hX : IsDeligneMumford X.X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (V : IntegralClosedSubstack X) :
    let P := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing V.W.toStack.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (ClosedSubstack.inclusionOver X V.W).left hX
        (wholeIntegralClosedSubstack X V).isDeligneMumford)
    Nonempty (Arrow.mk (restrictSectionToSubstack X hX F s V) ≅ Arrow.mk (P.map s)) := by
  have changeEnds {D : Type (u + 2)} [Category.{u + 1} D] {A B C E G : D}
      (i : A ⟶ B) (f : B ⟶ C) (j : C ⟶ E) (k : E ⟶ G)
      [IsIso i] [IsIso j] [IsIso k] :
      Nonempty (Arrow.mk (i ≫ f ≫ j ≫ k) ≅ Arrow.mk f) := by
    refine ⟨(Arrow.isoMk' f (i ≫ f ≫ j ≫ k) (asIso i).symm (asIso (j ≫ k)) ?_).symm⟩
    exact IsIso.inv_hom_id_assoc i _
  intro P
  unfold restrictSectionToSubstack
  dsimp only
  apply changeEnds

end HodgeAtoms.Stack
