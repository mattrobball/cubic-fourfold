module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The lifted sum is the proper pushforward of the sum of the capped lifts. -/
theorem bigJFixed_lifted_sum_eq (X : AffineEquivariantDMStack ℂ 1)
    (G : FppfSliceStack S)
    (hG : IsSeparatedDMFiniteType (StackOver.ofSlice G.val G.property.1 G.property.2))
    (f : (trivialEquivariantDMStack G hG 1).action.action ⟶ X.action.action)
    (hf : IsProperMorphismDMStacks (trivialEquivariantDMStack G hG 1).isDM X.isDM
      (coherentActionUnderlyingMap T (trivialEquivariantDMStack G hG 1).stack
        (trivialEquivariantDMStack G hG 1).action X.stack X.action f))
    (s₀ : Finset (LocalizedTrivialActionBettiIndex 1 G))
    (a : LocalizedTrivialActionBettiIndex 1 G → EquivariantChowCoefficients.{0} 1) :
    bigJFixed_lifted_sum X G hG f hf s₀ a =
      equivariantChowTotalMap (trivialEquivariantDMStack G hG 1) X id
        (equivariantChowPushforward (trivialEquivariantDMStack G hG 1) X f hf)
        (∑ i ∈ s₀, equivariantOpCap (trivialEquivariantDMStack G hG 1)
          (equivariantChowCoefficientMap (trivialEquivariantDMStack G hG 1) (a i))
          (DirectSum.lof ℚ ℤ
            (fun l => EquivariantChowGroup (trivialEquivariantDMStack G hG 1) l) (i.2.1 : ℤ)
            (trivialEquivariantChowLift 1 G hG i.1.2 i.2.1 i.2.2))) := by rfl

end HodgeAtoms
