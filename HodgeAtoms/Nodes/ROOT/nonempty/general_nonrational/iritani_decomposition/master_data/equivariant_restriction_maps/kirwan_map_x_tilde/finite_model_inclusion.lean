module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.Module.ExtendByZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation

public noncomputable section

open CategoryTheory MonoidalCategory Bundle
open scoped Manifold ContDiff

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

/-! Zero-padding v gives the canonical inclusion of finite Borel models.
Reference: Hatcher, Algebraic Topology, §4.D. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_inclusion"]
def finiteModelInclusion (F : Type u) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] (n m : ℕ) (hnm : n ≤ m) :
    borelApproximation F n ⟶ borelApproximation F m := by
  let L : (Fin (n + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
    Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (Nat.add_le_add_right hnm 1))
  have hL : Function.Injective L :=
    (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap ℂ ℂ _
      (Fin.castLE_injective _)).injective
  let pad (v : {v : Fin (n + 1) → ℂ // v ≠ 0}) : {v : Fin (m + 1) → ℂ // v ≠ 0} :=
    ⟨L v.val, (map_ne_zero_iff L hL).2 v.property⟩
  let f : ({v : Fin (n + 1) → ℂ // v ≠ 0} × F) →ₑ[(id : ℂˣ → ℂˣ)]
      ({v : Fin (m + 1) → ℂ // v ≠ 0} × F) :=
    { toFun := Prod.map pad id
      map_smul' := fun t a => Prod.ext (Subtype.ext (by
        change L ((t : ℂ) • a.1.val) = (t : ℂ) • L a.1.val
        exact map_smul L (t : ℂ) a.1.val)) rfl }
  have hpad : Continuous pad :=
    (L.continuous.comp continuous_subtypeVal).subtype_mk _
  exact TopCat.ofHom
    { toFun := f.orbitRelQuotientMap
      continuous_toFun := by
        apply isQuotientMap_quotient_mk'.continuous_iff.mpr
        change Continuous (f.orbitRelQuotientMap ∘ Quotient.mk _)
        rw [MulActionHom.orbitRelQuotientMap_comp_mk]
        exact continuous_quotient_mk'.comp (hpad.prodMap continuous_id) }



end HodgeAtoms
