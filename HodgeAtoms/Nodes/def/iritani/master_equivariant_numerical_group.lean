module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Bundle
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The fibre inclusion `y ↦ [e₀, y]` of `Y` into its `k`-th finite Borel model `E_k ×_T Y`
over the base point `[e₀] ∈ ℙ^k`, where `e₀ = (1, 0, …, 0)`. -/
def borelFibreInclusion (Y : Type u) [TopologicalSpace Y] [MulAction ℂˣ Y] (k : ℕ) :
    TopCat.of Y ⟶ borelApproximation Y k :=
  TopCat.ofHom
    { toFun := fun y => TauCeti.BalancedProduct.mk ℂˣ
        (E := Units.nonZeroSubMul ℂ (Fin (k + 1) → ℂ))
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (k + 1) → ℂ); simp⟩ y
      continuous_toFun := continuous_quotient_mk'.comp
        (continuous_const.prodMk continuous_id) }




/- The quotient construction below applies to any complex scheme with a continuous torus action;
the master blowup is only one instance. -/




end HodgeAtoms
