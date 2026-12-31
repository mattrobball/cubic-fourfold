module

public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction_public.StackMorphismHasTransportNaturality
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z

attribute [local instance] CategoryTheory.uliftCategory








/-- Two stack morphisms whose naturality is induced by object equalities coincide if
their fibre functors coincide. -/
theorem cat_strongTrans_eq_of_transport
    {J : GrothendieckTopology Scheme.{u}}
    {K L : StackInGroupoidsOn.{u + 1, u, u, u + 1} J} {α β : K ⟶ L}
    (happ : ∀ V, α.hom.app V = β.hom.app V)
    (hα : StackMorphismHasTransportNaturality α)
    (hβ : StackMorphismHasTransportNaturality β) :
    α = β := by
  have hhom : α.hom = β.hom := by
    refine cat_strongTrans_ext happ ?_
    intro V W v x
    obtain ⟨e, he⟩ := hα v x
    obtain ⟨d, hd⟩ := hβ v x
    have hObj := congrArg
      (fun k : K.val.obj V ⟶ L.val.obj V => k.toFunctor.obj x) (happ V)
    have hCod := congrArg (L.val.map v).toFunctor.obj hObj
    have idHEq {a b : L.val.obj W} (h : a = b) : HEq (𝟙 a) (𝟙 b) := by
      cases h
      rfl
    exact (heq_of_eq he).trans ((eqToHom_heq_id_cod _ _ e).trans
      ((idHEq hCod).trans ((eqToHom_heq_id_cod _ _ d).symm.trans (heq_of_eq hd.symm))))
  exact congrArg Bicategory.InducedBicategory.mkHom hhom

end HodgeAtoms
