module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.structure_sheaf_scheme_chart_sections

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Evaluation on two scheme presentations commutes with pullback along
a map of presheaves represented by a morphism of the schemes. -/
theorem schemeChart_functions_map {U W : Scheme.{u}} {F G : Scheme.{u}ᵒᵖ ⥤ Type u}
    (j : yoneda.obj W ⟶ F) (i : yoneda.obj U ⟶ G)
    (f : F ⟶ G) (π : W ⟶ U) (h : yoneda.map π ≫ i = j ≫ f) (a : globalFunctions G) :
    (globalFunctionsMap f a).val (F.elementsMk (op W) (j.app (op W) (𝟙 W))) =
      π.appTop.hom (a.val (G.elementsMk (op U) (i.app (op U) (𝟙 U)))) := by
  have he : f.app (op W) (j.app (op W) (𝟙 W)) = G.map π.op (i.app (op U) (𝟙 U)) := by
    refine (congrArg (fun t : yoneda.obj W ⟶ G => t.app (op W) (𝟙 W)) h.symm).trans ?_
    refine Eq.trans ?_ (i.naturality_apply π.op (𝟙 U))
    change i.app (op W) (𝟙 W ≫ π) = i.app (op W) (π ≫ 𝟙 U)
    rw [Category.id_comp, Category.comp_id]
  rw [globalFunctionsMap_apply_val]
  change a.val (G.elementsMk (op W) (f.app (op W) (j.app (op W) (𝟙 W)))) = _
  rw [he]
  exact globalFunctions_val_map a π (i.app (op U) (𝟙 U))

end HodgeAtoms.Stack
