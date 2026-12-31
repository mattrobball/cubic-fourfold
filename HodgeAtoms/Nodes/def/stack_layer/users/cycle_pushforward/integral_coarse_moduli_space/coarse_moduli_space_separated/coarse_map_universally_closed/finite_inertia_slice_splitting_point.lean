module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point

/-!
# The lifted field point maps to the same point of the stack

Step of `finite_inertia_slice_splitting`: if the class of `uy : Sy ⟶ U` in the point
space of `h_U` maps to `x` under the map induced by `a : h_U ⟶ X`, and
`uy' : Sy ⟶ U'` lies over `uy` along `g : U' ⟶ U`, then the class of `uy'` in the point
space of `h_U'` maps to `x` under the map induced by the composite `h_U' ⟶ X`, by
functoriality of the induced maps on point spaces.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `uy' ≫ g = uy` and the class of `uy` maps to `x` under `a`, then the class of `uy'`
maps to `x` under the composite `(schemeStackMap g).vcomp a`. -/
@[blueprint "finite_inertia_slice_splitting_point"]
theorem finiteInertia_sliceSplittingPoint (X : StackInGroupoids.{u})
    (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) X)
    (Sy : Scheme.{u}) (hSy : IsSpecOfField Sy) (uy : Sy ⟶ U)
    (x : dmFiniteTypeProperStacks.points X)
    (hoy : (Classical.choose (stackPoints_map_continuous a))
      (show dmFiniteTypeProperStacks.points (schemeStack U) from
        (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩ : StackPoints (schemeStack U))) = x)
    (U' : Scheme.{u}) (g : U' ⟶ U) (uy' : Sy ⟶ U') (huy' : uy' ≫ g = uy) :
    (Classical.choose (stackPoints_map_continuous ((schemeStackMap g).vcomp a)))
      (show dmFiniteTypeProperStacks.points (schemeStack U') from
        (Quot.mk _ ⟨Sy, hSy, ⟨⟨uy'⟩⟩⟩ : StackPoints (schemeStack U'))) = x := by
  have hmap := (Classical.choose_spec
    (stackPoints_map_continuous ((schemeStackMap g).vcomp a))).2 ⟨Sy, hSy, ⟨⟨uy'⟩⟩⟩
  have hmap0 := (Classical.choose_spec (stackPoints_map_continuous a)).2
    ⟨Sy, hSy, ⟨⟨uy⟩⟩⟩
  rw [hmap, ← hoy, hmap0]
  have h1 := schemeStackMap_app_obj_point g (ψ := uy')
  rw [huy'] at h1
  have hobj : (((schemeStackMap g).vcomp a).app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy'⟩⟩ =
      ((a.app ⟨op Sy⟩).toFunctor.obj ⟨⟨uy⟩⟩ :
        X.toSchPseudofunctor.obj ⟨op Sy⟩) :=
    congrArg ((a.app ⟨op Sy⟩).toFunctor.obj) h1
  rw [hobj]

end HodgeAtoms.Stack
