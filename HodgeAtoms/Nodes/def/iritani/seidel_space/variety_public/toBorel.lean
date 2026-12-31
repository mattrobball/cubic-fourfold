module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
import HodgeConjecture.Lemmas.AlgebraicTopology.LocalHomology.SphereSimplicialHomology
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.Group.Ideal
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.ModelTheory.Quotients
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Order.Quotient
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.LowerUpperTopology
public import Std.Sat.CNF.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))






section

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
  (E : SeidelVariety k Y)





open scoped Classical in
/-- The map of the complex points of a Seidel variety to the second finite Borel model of `Y`,
fibrewise the identity, along an equivariant map of the nonzero vectors of `ℂ²` which covers the
classifying map of the cocharacter `k`. -/
def SeidelVariety.toBorel
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val) :
    TopCat.of (ComplexPoint E.variety.over) ⟶ borelApproximation (ComplexPoint Y.over) 2 :=
  TopCat.ofHom (ContinuousMap.comp
    { toFun := Quotient.lift
        (fun p : SeidelVector × ComplexPoint Y.over =>
          TauCeti.BalancedProduct.mk ℂˣ (φ p.1) p.2) (by
          rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨s, hs⟩
          obtain rfl : s • b = a := congrArg Prod.fst hs
          obtain rfl : (s ^ k : ℂˣ) • y' = y := congrArg Prod.snd hs
          change TauCeti.BalancedProduct.mk ℂˣ (φ (s • b)) ((s ^ k : ℂˣ) • y') =
            TauCeti.BalancedProduct.mk ℂˣ (φ b) y'
          have h : φ (s • b) = (s ^ k : ℂˣ) • φ b := Subtype.ext (hφ s b)
          rw [h, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul])
      continuous_toFun := Continuous.quotient_lift
        (continuous_quotient_mk'.comp
          ((φ.continuous.comp continuous_fst).prodMk continuous_snd)) _ }
    ⟨E.points.symm, E.points.symm.continuous⟩)



end

end HodgeAtoms
