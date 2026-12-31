module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Toric varieties over a base scheme

This packages a normal integral finite-type separated scheme over an arbitrary base scheme `S`,
together with a dense open immersion of the rank-indexed split torus
`HodgeAtoms.splitTorusOver S (ULift (Fin rank))` and a group-scheme action extending
multiplication along that immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

/-- A toric variety over a base scheme `S`, with its dense split torus open immersion and
group-scheme action extending torus multiplication. -/
@[blueprint "toric_variety_over_ring"]
structure HodgeAtoms.ToricVarietyOver (S : Scheme.{u}) where
  /-- The rank of the dense algebraic torus. -/
  rank : ℕ
  /-- The scheme and its structure morphism to the base scheme `S`. -/
  X : Over S
  /-- The underlying scheme is integral. -/
  [integral : IsIntegral X.left]
  /-- The structure morphism is separated. -/
  separated : IsSeparated X.hom
  /-- The structure morphism is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType X.hom
  /-- The structure morphism is quasi-compact. -/
  quasiCompact : QuasiCompact X.hom
  /-- The underlying scheme is normal. -/
  [normal : TauCeti.AlgebraicGeometry.IsNormalScheme X.left]
  /-- The embedding of the rank-`rank` split torus over `S`. -/
  embedding : (HodgeAtoms.splitTorusOver S (ULift.{u} (Fin rank))).X ⟶ X
  /-- The torus embedding is an open immersion. -/
  embedding_isOpenImmersion : IsOpenImmersion embedding.left
  /-- The image of the torus embedding is dense in the underlying scheme. -/
  embedding_dense : DenseRange embedding.left
  /-- The action of the split torus on `X`, as a module object over `S`. -/
  action : ModObj ((HodgeAtoms.splitTorusOver S (ULift.{u} (Fin rank))).X) X
  /-- Restricting the action to the torus image agrees with the torus multiplication. -/
  action_extends_multiplication :
    ((HodgeAtoms.splitTorusOver S (ULift.{u} (Fin rank))).X ◁ embedding) ≫ action.smul =
      μ[(HodgeAtoms.splitTorusOver S (ULift.{u} (Fin rank))).X] ≫ embedding
