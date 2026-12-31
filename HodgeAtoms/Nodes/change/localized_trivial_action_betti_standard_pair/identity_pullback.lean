module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_scheme_point
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Recognize a pullback of Cartesian modules on scheme stacks by checking
the ordinary pullback of their values at the identity points. -/
theorem schemeStack_carrierIso_of_identity_pullback {A B : Scheme.{u}} (p : A ⟶ B)
    (M : StackFiniteLocallyFreeModule (schemeStack A))
    (N : StackFiniteLocallyFreeModule (schemeStack B))
    (i : Nonempty ((M.pullback ⟨A, ⟨⟨𝟙 A⟩⟩⟩).obj ≅
      (Scheme.Modules.pullback p).obj (N.pullback ⟨B, ⟨⟨𝟙 B⟩⟩⟩).obj)) :
    Nonempty (M.carrier ≅ (stackFiniteLocallyFree_pullback (schemeStackMap p) N).carrier) := by
  let a : (schemeStack A).toSchPseudofunctor.CoGrothendieck := ⟨A, ⟨⟨𝟙 A⟩⟩⟩
  let b : (schemeStack B).toSchPseudofunctor.CoGrothendieck := ⟨B, ⟨⟨𝟙 B⟩⟩⟩
  let y : (schemeStack B).toSchPseudofunctor.CoGrothendieck := ⟨A, ⟨⟨p⟩⟩⟩
  have hy : N.pullback ((Pseudofunctor.CoGrothendieck.map (schemeStackMap p)).obj a) =
      N.pullback y := by
    have e : ((schemeStackMap p).app ⟨Opposite.op A⟩).toFunctor.obj a.fiber =
        y.fiber := by
      have et := schemeStackMap_app_obj_point p (b := Opposite.op A) (𝟙 A)
      rw [Category.id_comp] at et
      exact et
    let F : (schemeStack B).toSchPseudofunctor.obj ⟨Opposite.op A⟩ →
        FiniteLocallyFreeSheaf A := fun z => N.pullback ⟨A, z⟩
    exact congrArg F e
  obtain ⟨k, hk⟩ := exists_schemeStack_arrow p (𝟙 B) p (Category.comp_id p)
  let tr : (FiniteLocallyFreeSheaf.pullback p).obj (N.pullback b) ≅ N.pullback y :=
    eqToIso (congrArg (fun f : A ⟶ B => (FiniteLocallyFreeSheaf.pullback f).obj
      (N.pullback b)) hk.symm) ≪≫ stackFiniteLocallyFree_trans N k
  obtain ⟨e⟩ := i
  refine schemeStack_carrierIso_of_identity M _ ?_
  change M.pullback a ≅ (stackFiniteLocallyFree_pullback (schemeStackMap p) N).pullback a
  rw [stackFiniteLocallyFree_pullback_pullback, hy]
  refine ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree A) ?_ ≪≫ tr
  exact e ≪≫ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj p (N.pullback b))).symm

end HodgeAtoms.Stack
