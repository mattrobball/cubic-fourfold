module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-! # Finite-type models of genus-zero marked maps over a base scheme -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- A finite-type model of an object `xi` of the pseudofunctor of genus-zero `n`-marked maps to
`Y` on `Sch/S`, over an `S`-scheme `U`: an `S`-scheme `T` of finite type over `S`, an object
`eta` over `T`, a morphism `phi : U ⟶ T` over `S` and an isomorphism `phi^* eta ≅ xi` over `U`.
This structure records such data; it does not assert their existence. -/
@[blueprint "def.stack_layer.users.concepts.gw_stable_map_finite_type_model"]
structure FiniteTypeModelData {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) (U : Over S)
    (xi : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op U))) where
  /-- the finite-type base, a scheme over `S` -/
  T : Over S
  /-- `T ⟶ S` is of finite type: locally of finite type and quasi-compact -/
  finiteType : LocallyOfFiniteType T.hom ∧ QuasiCompact T.hom
  /-- the model object over `T` -/
  eta : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op T))
  /-- the classifying morphism over `S` -/
  phi : U ⟶ T
  /-- the comparison isomorphism `phi^* eta ≅ xi` -/
  theta : ((markedMapSlicePseudofunctor sY n).map phi.op.toLoc).toFunctor.obj eta ≅ xi

end HodgeAtoms.Stack
