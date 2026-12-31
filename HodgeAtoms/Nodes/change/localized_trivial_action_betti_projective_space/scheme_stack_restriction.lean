module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.scheme_maps_module
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.g2_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A sheaf isomorphism after pullback induces an isomorphism of the
associated Cartesian modules on the scheme stacks. -/
theorem schemeStackMap_ofSchemeMaps_carrier_iso {A B : Scheme.{u}} (h : A ⟶ B)
    (L : FiniteLocallyFreeSheaf B) (N : FiniteLocallyFreeSheaf A)
    (e : Nonempty ((FiniteLocallyFreeSheaf.pullback h).obj L ≅ N))
    (c : ∀ y : (schemeStack B).toSchPseudofunctor.CoGrothendieck, y.base ⟶ B)
    (hc : ∀ {x y : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      f.base ≫ c y = c x)
    (cn : ∀ y : (schemeStack A).toSchPseudofunctor.CoGrothendieck, y.base ⟶ A)
    (hcn : ∀ {x y : (schemeStack A).toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      f.base ≫ cn y = cn x)
    (tc : ∀ y, c y = y.fiber.down.as) (tn : ∀ y, cn y = y.fiber.down.as) :
    Nonempty ((stackFiniteLocallyFree_pullback (schemeStackMap h)
      (stackFiniteLocallyFree_ofSchemeMaps L c hc)).carrier ≅
      (stackFiniteLocallyFree_ofSchemeMaps N cn hcn).carrier) := by
  let c' := fun w : (schemeStack A).toSchPseudofunctor.CoGrothendieck => cn w ≫ h
  have hc' : ∀ {x y : (schemeStack A).toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      f.base ≫ c' y = c' x := by
    intro x y f
    dsimp only [c']
    rw [← Category.assoc, hcn f]
  have hpoint : ∀ w, c' w = c ((Pseudofunctor.CoGrothendieck.map (schemeStackMap h)).obj w) := by
    intro w
    dsimp only [c']
    rw [tn, tc, Pseudofunctor.CoGrothendieck.map_obj_fiber]
    exact (congrArg (fun z : (schemeStack B).toSchPseudofunctor.obj ⟨Opposite.op w.base⟩ =>
      z.down.as) (schemeStackMap_app_obj_point h (b := Opposite.op w.base) w.fiber.down.as)).symm
  obtain ⟨i⟩ := stackFiniteLocallyFree_ofSchemeMaps_pullback (schemeStackMap h) L c hc c' hc' hpoint
  obtain ⟨j⟩ := stackFiniteLocallyFree_ofSchemeMaps_comp_iso h L cn hcn hc'
  obtain ⟨k⟩ := stackFiniteLocallyFree_ofSchemeMaps_iso_of_iso _ N e.some cn hcn hcn
  exact ⟨i ≪≫ j.symm ≪≫ k⟩

end HodgeAtoms.Stack
