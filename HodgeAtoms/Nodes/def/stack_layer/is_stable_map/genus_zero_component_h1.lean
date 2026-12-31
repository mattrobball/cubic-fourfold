module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.Normalization
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_h1_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero

/-!
# Components of a curve with `H¹(𝒪) = 0` have normalization with `H¹(𝒪) = 0`

On a prestable curve `X` over a field with `H¹(X, 𝒪_X) = 0`, the normalization `Ẽ` of every
irreducible component `E` of `X` also has `H¹(Ẽ, 𝒪_Ẽ) = 0`: `H¹(X, 𝒪_X) ⟶ H¹(E, 𝒪_E)` is
surjective since `X` has dimension one, and `H¹(E, 𝒪_E) ⟶ H¹(Ẽ, 𝒪_Ẽ)` is surjective since the
normalization is finite and an isomorphism away from finitely many points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Let `K` be a field and `p : X ⟶ Spec K` a prestable curve (proper, at worst nodal of relative
dimension one, geometrically connected) with `H¹(X, 𝒪_X) = 0`. For every irreducible component
`E` of `X`, with generic point `η`, the relative normalization `Ẽ` of `Spec κ(η) ⟶ X` (the
normalization of `E`) has `H¹(Ẽ, 𝒪_Ẽ) = 0`. -/
@[blueprint "def.stack_layer.is_stable_map.genus_zero_component_h1"]
theorem subsingleton_cohomology_one_normalization_of_irreducibleComponent (K : Type u) [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [PrestableFamily p]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (X.fromSpecResidueField hE.1.genericPoint).normalization.ringCatSheaf)
      1) := by
  letI : IsNoetherian X := {
    __ := LocallyOfFiniteType.isLocallyNoetherian p
    __ := QuasiCompact.compactSpace_of_compactSpace p }
  have hComponent :=
    HodgeAtoms.subsingleton_cohomology_one_irreducibleComponent_of_subsingleton
      K p hX hE
  exact HodgeAtoms.subsingleton_cohomology_one_normalization_of_component
    K p hE hComponent

end HodgeAtoms
