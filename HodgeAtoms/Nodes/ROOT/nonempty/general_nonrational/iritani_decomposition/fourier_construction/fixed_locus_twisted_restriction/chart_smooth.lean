module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.lift_map

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
namespace HodgeAtoms

/-- Every scheme chart of the small étale site of a smooth scheme is smooth
over the same base. -/
theorem bigJFixed_chart_smooth {Y S : Scheme.{0}} (p : Y ⟶ S) [Smooth p]
    (A : SchemeChartEtaleObjectData (schemeStack Y).toSchPseudofunctor) :
    Smooth (schemeChartToBase A (schemeStackMap p)) := by
  let Z := AlgSpace.ofScheme.obj Y
  let V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace Z).toSchPseudofunctor)
    (fun B : SchemeChartEtaleObjectData (ofAlgSpace Z).toSchPseudofunctor => B.object) := A
  have h := schemeChartToBase_square (Z := Z) (Z' := Z) V V (𝟙 Z)
    (AlgSpace.ofScheme.map p) (𝟙 Z) p (by simp) (𝟙 V.U) (by rw [AlgSpace.ofScheme.map_id, Category.id_comp, Category.comp_id])
  rw [Category.id_comp] at h
  have he := schemeChartToBase_etale (Iso.refl Z) V
  rw [schemeStackMap_def]
  change Smooth (schemeChartToBase V (ofPresheafHom (AlgSpace.ofScheme.map p).hom))
  rw [h]
  dsimp only [Iso.refl] at he
  infer_instance

end HodgeAtoms
