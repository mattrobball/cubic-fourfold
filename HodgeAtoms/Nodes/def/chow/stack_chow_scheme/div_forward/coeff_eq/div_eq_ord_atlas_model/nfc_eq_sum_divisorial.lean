module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_normalization_fiber_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The normalization fibre coefficient, unfolded: it is the sum over the support
of the principal divisor of `f` of the finite point fibre degree of the divisor
times its divisorial order (the numerator of the principal-divisor coefficient,
which is the integer divisorial order cast to the rationals). -/
theorem normalizationFiberCoefficient_eq_sum_divisorialOrder {K F : Type u} [Field K] [Field F]
    (Y : StackOver (Spec (CommRingCat.of K))) (k : ℤ) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (f' : (substackFunctionField Y W)ˣ)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.X) :
    normalizationFiberCoefficient Y k W hW ν f' r =
      ∑ D ∈ (principalDivisor K Y k W hW ν f').support,
        (finitePointFiberDegree
          ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp
            ((ν.nu ≫ ClosedSubstack.inclusionOver Y W.W :
              ν.source.toOver ⟶ Y.toOver).left)) r : ℤ) *
        divisorialOrder K Y W k hW ν D.1 (by simpa [D.2.2] using D.2.1) (Additive.ofMul f') := by
  unfold normalizationFiberCoefficient
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [coeff_principalDivisor, Rat.num_intCast]

end HodgeAtoms.Stack
