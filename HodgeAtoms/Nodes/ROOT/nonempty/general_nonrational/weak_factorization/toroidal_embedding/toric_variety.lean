module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Toric varieties over the complex numbers

This packages a normal integral finite-type separated scheme over `Spec ℂ`, together
with a dense open immersion of Tau Ceti's rank-indexed split torus
`TauCeti.SplitTorus.groupScheme ℂ (Fin rank)` and a group
scheme action extending multiplication along that immersion. The open torus image is
the actual range open subscheme of the specified open immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A toric variety over `Spec ℂ`, with its actual dense torus open and group-scheme action. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety"]
structure HodgeAtoms.ToricVariety where
  /-- The rank of the dense algebraic torus. -/
  rank : ℕ
  /-- The actual scheme and its structure morphism to `Spec ℂ`. -/
  X : Over 𝐒
  /-- The underlying scheme is integral. -/
  [integral : IsIntegral X.left]
  /-- The actual structure morphism is separated. -/
  separated : IsSeparated X.hom
  /-- The actual structure morphism is locally of finite type. -/
  locallyOfFiniteType : LocallyOfFiniteType X.hom
  /-- The actual structure morphism is quasi-compact, so it is of finite type. -/
  quasiCompact : QuasiCompact X.hom
  /-- Every local ring of the scheme is integrally closed. -/
  normal_local_ring (x : X.left) : IsIntegrallyClosed (X.left.presheaf.stalk x)
  /-- The embedding of the rank-`rank` split torus `TauCeti.SplitTorus.groupScheme ℂ (Fin rank)`. -/
  embedding : (TauCeti.SplitTorus.groupScheme ℂ (Fin rank)).X ⟶ X
  /-- The specified embedding is an actual open immersion. -/
  embedding_isOpenImmersion : IsOpenImmersion embedding.left
  /-- The actual image of the embedding is dense in the underlying scheme. -/
  embedding_dense : DenseRange embedding.left
  /-- The action of the existing torus object on `X`, as a native module object. -/
  action : ModObj ((TauCeti.SplitTorus.groupScheme ℂ (Fin rank)).X) X
  /-- Restricting the action to the torus image agrees with the torus multiplication. -/
  action_extends_multiplication :
    ((TauCeti.SplitTorus.groupScheme ℂ (Fin rank)).X ◁ embedding) ≫ action.smul =
      μ[(TauCeti.SplitTorus.groupScheme ℂ (Fin rank)).X] ≫ embedding

#print HodgeAtoms.ToricVariety
#print axioms HodgeAtoms.ToricVariety
#print HodgeAtoms.ToricVariety.rank
#print axioms HodgeAtoms.ToricVariety.rank
#print HodgeAtoms.ToricVariety.X
#print axioms HodgeAtoms.ToricVariety.X
#print HodgeAtoms.ToricVariety.integral
#print axioms HodgeAtoms.ToricVariety.integral
#print HodgeAtoms.ToricVariety.separated
#print axioms HodgeAtoms.ToricVariety.separated
#print HodgeAtoms.ToricVariety.locallyOfFiniteType
#print axioms HodgeAtoms.ToricVariety.locallyOfFiniteType
#print HodgeAtoms.ToricVariety.quasiCompact
#print axioms HodgeAtoms.ToricVariety.quasiCompact
#print HodgeAtoms.ToricVariety.normal_local_ring
#print axioms HodgeAtoms.ToricVariety.normal_local_ring
#print HodgeAtoms.ToricVariety.embedding
#print axioms HodgeAtoms.ToricVariety.embedding
#print HodgeAtoms.ToricVariety.embedding_isOpenImmersion
#print axioms HodgeAtoms.ToricVariety.embedding_isOpenImmersion
#print HodgeAtoms.ToricVariety.embedding_dense
#print axioms HodgeAtoms.ToricVariety.embedding_dense
#print HodgeAtoms.ToricVariety.action
#print axioms HodgeAtoms.ToricVariety.action
#print HodgeAtoms.ToricVariety.action_extends_multiplication
#print axioms HodgeAtoms.ToricVariety.action_extends_multiplication
