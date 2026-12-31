module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
namespace HodgeAtoms.Stack.CotangentLocal
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A Cartesian lift of a chart admits a compatible source map for every
commuting pair of maps on the source scheme and the ambient atlas. -/
theorem cartesianAtlasSquare {U P B A V : Scheme.{u}}
    (i : U ⟶ P) (k : B ⟶ A)
    (s : (schemeStack B).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (t : (schemeStack A).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor)
    (hc : IsTwoCartesian s (schemeStackMap k) (schemeStackMap i) t)
    (x : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (y : V ⟶ A) (e : x ≫ schemeStackMap i ≅ schemeStackMap y ≫ t) :
    ∃ z : V ⟶ B, Nonempty (schemeStackMap z ≫ s ≅ x) ∧ z ≫ k = y := by
  obtain ⟨a, ⟨ha⟩, ⟨hb⟩⟩ := isTwoCartesian_lift_over_scheme hc x (schemeStackMap y) e
  let z : V ⟶ B := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj B) a)
  have hz : schemeStackMap z = a := schemeStackMap_preimage_homOfStrongTrans a
  rw [← hz] at ha hb
  exact ⟨z, ⟨ha⟩, eq_of_schemeStackMap_iso (eqToIso (schemeStackMap_comp_eq z k) ≪≫ hb)⟩

end HodgeAtoms.Stack.CotangentLocal
