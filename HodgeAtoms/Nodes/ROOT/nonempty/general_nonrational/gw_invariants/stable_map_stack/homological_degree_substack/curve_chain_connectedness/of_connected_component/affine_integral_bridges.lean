module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_integral_bridges.irreducible_component_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_integral_bridges.bridges_from_component_chain

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (𝟙 S)



@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_integral_bridges"]
theorem affineIntegralBridges
    (T : Over S) [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (x y : P ⟶ T)
    (hxy : connectedComponent (x.left (⊥ : PrimeSpectrum ℂ)) =
      connectedComponent (y.left (⊥ : PrimeSpectrum ℂ))) :
    ∃ (n : ℕ), 1 ≤ n ∧
      ∃ t : Fin (n + 1) → (P ⟶ T),
        t 0 = x ∧ t (Fin.last n) = y ∧
        ∀ i : Fin n,
          ∃ (U : Over S),
            IsAffine U.left ∧ IsIntegral U.left ∧
            LocallyOfFiniteType U.hom ∧ QuasiCompact U.hom ∧
            ∃ (j : U ⟶ T) (a b : P ⟶ U),
              a ≫ j = t (Fin.castSucc i) ∧
              b ≫ j = t (Fin.succ i) := by
  obtain ⟨m, hm, C, hC, hx, hy, hmeet⟩ :=
    exists_irreducibleComponentChain T x y hxy
  exact affineBridges_of_irreducibleComponentChain T x y m hm C hC hx hy hmeet

end HodgeAtoms.ConnectedCurveChain

end
