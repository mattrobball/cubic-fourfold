module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Upto
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.List
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A finite Borel stage of an actual stable-map class uses the equivariant
stable-map obstruction theory and its descended Behrend–Fantechi cone over the
punctured-affine-space approximation. -/
@[blueprint "is_geometric_stable_map_borel_stage"]
def IsGeometricStableMapBorelStage
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit n s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
      (borelApproximation PUnit s)) : Prop :=
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let M := X.toStackOver
  let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
  let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
  let q := stackActionQuotientForget T X.stack X.action
  let D := absoluteEdidinGrahamMixedSpaces q
  let j := M.chowDimension + 1
  let a := mkStandardStablePair (k := ℂ) (r := 1) j M.chowDimension (s+1) (by dsimp [j]; omega)
  ∃ (actS : DmStackGroupAction (G := (T).X) base.X base.toBase)
    (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T).X base)
    (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat (T).X.hom))
    (r₁ r₀ : ℕ) (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀)
    (H : EdidinGrahamVirtualConeHypotheses A),
    IsNaturalStableMapObstructionTheory Y T hT (𝟙 T) n β E ∧
    E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
    IsAbsoluteMixedObstructionDescent X E A ∧ a.pair.dimension = s + 1 ∧
    ∃ (hB : SmoothAlgebraicStackOfDimension (a.mixed D.baseAction) (s : ℤ))
      (H' : BehrendFantechiConeWitness ((X.comparisons j).mixedDM a) hB (A.diagram.stage a)
        (A.stage a) r₁ r₀),
      HEq H' (H.stage a) ∧
      IsStableMapAssociatedBorelStage Y T hT (𝟙 T) n β a s stage ((X.comparisons j).mixedDM a)
        (a.mixed D.baseAction) hB (A.diagram.stage a) (A.stage a) r₁ r₀ H'

end HodgeAtoms
