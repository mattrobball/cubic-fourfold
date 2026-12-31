module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.squares
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)

/-- **Pullback commutes with the dual of the sections of a pulled back bundle.** For a proper
family of nodal curves over a Deligne–Mumford stack `M` with a map `F` to a scheme `Y`, a
vector bundle `Z` on `Y` and any map `g` from a Deligne–Mumford stack to `M`, the map from
the pullback along `g` of the dual of the derived direct image of `F^* Z` to the dual of its
pullback is an isomorphism. -/
theorem bigJFixed_nodal_dualPullback {M U N : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hN : IsDeligneMumford N)
    {π : StackInGroupoids.Hom U M} (hπ : IsProperNodalFamily π)
    (F : StackInGroupoids.Hom U (schemeStack Y)) (g : StackInGroupoids.Hom N M)
    {Z : D[schemeStack Y]} (hZb : IsBundleComplex Z) :
    IsIso (dualPullback hM hN g
      ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj Z))) := by
  have hflat := hπ.2.2.2.2.2.1
  have hπrepr : IsRepresentableWith (fun _ _ _ => True) π := by
    refine ⟨hflat.1, hflat.2.1, fun W t => ?_⟩
    obtain ⟨R, -⟩ := hflat.2.2 W t
    exact ⟨R, trivial⟩
  have hP : IsDeligneMumford (twoFibreProductStack g π) :=
    twoFibreProductStack_isDeligneMumford g π hN hM.isAlgebraicStack hU.isAlgebraicStack hπrepr
  obtain ⟨Q, h₁, h₂, h₃⟩ := stackTwoFibreProductCartesianCell_isTwoCartesian g π
  obtain ⟨sq, -⟩ := exists_twoCartesianSquareAt_swap (TwoCartesianSquareAt.mk Q h₁ h₂ h₃)
  exact (mapBaseChange_isIso hM hU hN hP hπ F sq (Iso.refl _) hZb).2

end HodgeAtoms.Stack
