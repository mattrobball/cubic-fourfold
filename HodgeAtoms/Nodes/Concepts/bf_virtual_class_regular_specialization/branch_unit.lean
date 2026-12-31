module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_field

import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.BaseChangeDivisibility

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

/-- At a point of the common locus mapping to a divisor, the residue unit
induced by the ambient tame symbol commutes with smooth change of chart. -/
theorem regularSpecialization_branchUnit
    {X X' Z Z' : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral X']
    [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsNormalScheme X] [IsNormalScheme X']
    {f : Z' ⟶ Z} (i : Z ⟶ X) (i' : Z' ⟶ X') (h : X' ⟶ X) [Smooth h] [IsDominant h]
    (hi : f ≫ i = i' ≫ h) (a b : X.functionFieldˣ)
    (z : Z') (hz : Order.coheight (i (f z)) = 1) (hz' : Order.coheight (i' z) = 1) :
    f.residueFieldMap z (i.residueFieldMap (f z) ((cycleComponentFunctionFieldEquiv (i (f z))).symm
      (tameResidue X (i (f z)) hz a b).val)) =
    i'.residueFieldMap z ((cycleComponentFunctionFieldEquiv (i' z)).symm
      (tameResidue X' (i' z) hz' (Units.map h.functionFieldMap.hom.toMonoidHom a)
        (Units.map h.functionFieldMap.hom.toMonoidHom b)).val) := by
  have he : i (f z) = h (i' z) := congrArg (fun p : Z' ⟶ X => p z) hi
  have hright : Order.coheight (h (i' z)) = 1 := he ▸ hz
  rw [← regularSpecialization_tameField h (i' z) hz' hright a b]
  let val := fun (p : Z' ⟶ X) (hp : Order.coheight (p z) = 1) =>
    p.residueFieldMap z ((cycleComponentFunctionFieldEquiv (p z)).symm
      (tameResidue X (p z) hp a b).val)
  have eq : ∀ (p q : Z' ⟶ X) (e : p = q) (hp : Order.coheight (p z) = 1)
      (hq : Order.coheight (q z) = 1), val p hp = val q hq := by
    rintro p _ rfl _ _
    rfl
  rw [Stacks.Chow.residueFieldMap_comp_apply f i, Stacks.Chow.residueFieldMap_comp_apply i' h]
  exact eq _ _ hi hz hright

end HodgeAtoms
