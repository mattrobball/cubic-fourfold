module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_product.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.chow_transport
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.punctured_coordinates
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "GT₁" => (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X

/-- Multiplication of the base by a split one-dimensional torus shifts
rational Chow groups by one via flat pullback. -/
theorem torusProjection_chow_bijective (X : StackOver S) (hX : IsSeparatedDMFiniteType X) :
    let W := groupSchemeActionProduct GT₁ X
    let q : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor GT₁ X) rfl
    ∃ (hW : IsSeparatedDMFiniteType W) (hq : IsFlatMorphismDMStacks q.left)
      (dq : IsPureRelativeDimensionDMStacks q.left 1),
      ∀ k, Function.Bijective (rationalChowFlatPullback hW hX q hq 1 dq k) := by
  intro W q
  obtain ⟨b, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec X.X hX.1 1
    (stackFiniteLocallyFree_unit X.X) (stackFiniteLocallyFree_unit_rank X.X)
  obtain ⟨U, p, hU, hp, dp, bij, c, nat, hom, ff, surj⟩ := unitLine_punctured_coordinates X hX b
  obtain ⟨e, he, ⟨i⟩⟩ := torusProduct_equivalence_of_coordinates p c nat hom ff surj
  exact rationalChowFlatPullback_bijective_transport hU hX p q 1 hp dp bij e he i

end HodgeAtoms.Stack
