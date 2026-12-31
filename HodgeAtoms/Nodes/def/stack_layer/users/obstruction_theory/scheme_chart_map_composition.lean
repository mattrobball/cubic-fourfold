module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The scheme morphism selected by a composite chart arrow is the composite of the selected
scheme morphisms. -/
@[blueprint "def.stack_layer.users.obstruction_theory.scheme_chart_map_composition"]
theorem schemeChartMapComposition (X : AlgSpace.{u})
    (A B C : (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))ᵒᵖ)
    (f : A ⟶ B) (k : B ⟶ C) :
    dmEtaleChartMap (Z := ofAlgSpace X) (W := A.unop) (W' := C.unop) (f ≫ k).unop.hom =
      dmEtaleChartMap (Z := ofAlgSpace X) (W := B.unop) (W' := C.unop) k.unop.hom ≫
        dmEtaleChartMap (Z := ofAlgSpace X) (W := A.unop) (W' := B.unop) f.unop.hom := by
  simp only [dmEtaleChartMap_def]
  apply Functor.map_injective AlgSpace.ofScheme
  simp only [Functor.map_preimage, Functor.map_comp]
  rw [CategoryTheory.unop_comp, InducedCategory.comp_hom]
  cat_disch

end HodgeAtoms.Stack
