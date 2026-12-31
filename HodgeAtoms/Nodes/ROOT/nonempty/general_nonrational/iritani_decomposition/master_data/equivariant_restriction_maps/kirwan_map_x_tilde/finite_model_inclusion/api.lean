module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.Module.ExtendByZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! Zero-padding v gives the canonical inclusion of finite Borel models.
Reference: Hatcher, Algebraic Topology, §4.D. -/


/-- On a class `[v, y]`, the finite-model inclusion extends `v` by zero along `Fin.castLE`. -/
theorem finiteModelInclusion_mk (F : Type u) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (n m : ℕ) (hnm : n ≤ m)
    (e : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) (y : F) :
    finiteModelInclusion F n m hnm (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.BalancedProduct.mk ℂˣ
        ⟨Function.ExtendByZero.continuousLinearMap ℂ ℂ
            (Fin.castLE (Nat.add_le_add_right hnm 1)) e.val,
          (map_ne_zero_iff _ (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
            ℂ ℂ _ (Fin.castLE_injective _)).injective).2 e.property⟩ y :=
  MulActionHom.orbitRelQuotientMap_mk _ _

end HodgeAtoms
