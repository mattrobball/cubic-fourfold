module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.componentwise_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.stable_map_descendant_insertion
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_virtual_fundamental_class
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Category.ReflQuiv
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Presentable.«Type»
public import Mathlib.Computability.Primrec.List
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.Nat.Upto
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Category.Profinite.Nobeling.ZeroLimit
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.ContinuousMap.LocallyConvex
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StarOrdered
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.MetricSpace.Ultra.ContinuousMaps
public import Mathlib.Topology.Metrizable.ContinuousMap

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The stable-map specialization of the componentwise virtual localization formula
in split coordinates on a stabilizing rank-`r` complex torus: for every reparametrized
homotopy fixed datum whose identity stage stabilizes, a marked constant-rank equivariant
absolute obstruction theory exists, and for every constant-rank equivariant absolute
obstruction theory `E` a descended mixed presentation exists and every such presentation
satisfies `ComponentwiseVirtualLocalizationFormula` with the localized virtual class of
that presentation, the fixed-component contributions formed from the same `E` via
`CoherentFixedComponentContribution` using the action-product map and fixing cells
induced by `I.equivariant` and `degreeStableMapStrictSliceAction`, and the range of
`stableMapDescendantInsertion`.
Specialized to `ℂ` because `β ∈ H₂(Y(ℂ), ℤ)`. -/
@[blueprint "stable_map_virtual_localization_formula"]
def StableMapVirtualLocalizationFormula
    (r : ℕ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    Prop :=
  let S := Spec (CommRingCat.of ℂ)
  let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let hT : IsSplitTorusOver T := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let M := X.toStackOver
  let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
  let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
  let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
  let hGX := groupSchemeActionProduct_isDeligneMumford T M X.isDM.1
  let hGS := (groupSchemeActionProduct_isDeligneMumford T base (schemeStack_isDeligneMumford S)).isAlgebraicStack
  letI := (torusReparametrizations_isFiltered hT).1
  ∀ R : ReparametrizedHomotopyFixedData X.stack X.action,
  let s := TorusReparametrizations.ofIsogeny (𝟙 T) hT (TauCeti.GroupScheme.isIsogeny_id T)
  (∀ U : (Over S)ᵒᵖ, (((stackUnderlying (Scheme.fppfTopology.over S)).map
    (R.colimit.cocone.leg s)).app ⟨U⟩).toFunctor.IsEquivalence) →
  (∃ (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
    (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
    (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom))
    (r₁ r₀ : ℕ), IsStableMapAbsoluteObstructionArrow Y n β (M := M) X.isDM.1 hS E.underlying ∧ E.underlying.HasRanks r₁ r₀) ∧
  ∀ (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
    (_ : actS.smul = groupSchemeActionProjectionPseudofunctor T.X base)
    (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
    (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T.X.hom))
    (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
    let v := (r₀ : ℤ) - r₁
    let q := stackActionQuotientForget T X.stack X.action
    let D := absoluteEdidinGrahamMixedSpaces q
    (∃ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A) ∧
    ∀ (A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons v) 0 r₁ r₀)
      (H : EdidinGrahamVirtualConeHypotheses A), IsAbsoluteMixedObstructionDescent X E A →
      let virtualClass := localizedEquivariantVirtualFundamentalClass X
        (show v = 0 + (r₀ : ℤ) - r₁ by simp [v]) A H
      let C := ConnectedComponents (StackPoints R.stackOver.X)
      let term (c : C) (I : FixedComponentLocalizationInclusion X R.toOriginalOver c) (F : AffineEquivariantDMStack ℂ r) :=
        let U := I.stack
        let actStrict := degreeStableMapStrictSliceAction Y T hT n β
        fun x : LocalizedEquivariantChow F =>
          CoherentFixedComponentContribution r U I.isDM X.stack rfl X.isDM.1 hS
            X.action actStrict act hGX I.equivariant
            E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso F x
      ∃ (insertions : Set (equivariantOperationalChowRing X)) (cycle : LocalizedEquivariantChow X),
        HEq insertions (Set.range fun p : _ × _ × _ =>
          stableMapDescendantInsertion Y T hT n β (r := r) (𝟙 T) p.1 p.2.1 p.2.2) ∧
        HEq cycle virtualClass ∧ ComponentwiseVirtualLocalizationFormula X R.toOriginalOver term insertions cycle

end HodgeAtoms
