module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.scheme_section_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.scheme_section_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- On the terminal chart of a scheme, the section associated to a scheme
map is the ordinary pullback of its global function. -/
theorem dmSchemeSection_chart_val {W V : Scheme.{0}} (r : W ⟶ V) (t : Γ(V, ⊤)) :
    (dmSchemeSection (schemeStackMap r) t).val (op (schemeEtaleObj W (𝟙 W))) =
      (representedGlobalSectionsEvaluation W).symm (r.appTop t) := by
  apply (representedGlobalSectionsEvaluation W).injective
  rw [RingEquiv.apply_symm_apply]
  let j := Functor.elementsMk (yoneda.obj W) (op W) (𝟙 W)
  let z := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
  change (Scheme.Γ.map ((((schemeStackMap r).app ⟨op W⟩).toFunctor.obj
    ((z.object.v.app ⟨op W⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as.op)) t = _
  have h := schemeEtaleComparisonFunctor_obj_v_app_obj W (Scheme.Etale.mk (𝟙 W)) (op W) j.2
  rw [h]
  change (Scheme.Γ.map (((𝟙 W ≫ 𝟙 W) ≫ r).op)) t = _
  rw [Category.id_comp, Category.id_comp]
  rfl

end HodgeAtoms.Stack
