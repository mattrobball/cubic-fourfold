module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.stable_map_marked_cotangent_lines
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.first_chern_chow_operation
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.Topology.List

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack

/-- The descendant evaluation cycle obtained by inserting the marked cotangent classes in the
virtual class of the stable-map stack and pushing forward by evaluation. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_evaluation_cycle"]
def descendantEvaluationCycle
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (b : Fin n → ℕ) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
    let D : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + n - 3
    letI : IsLocallyNoetherian (schemePower Y.over n).left :=
      (schemePower_projective_integral Y n).2.1
    TensorProduct ℤ ℚ (Chow.ChowGroup (schemePower Y.over n).left (D - ∑ i, (b i : ℤ))) := by
  let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  letI : SmoothOfRelativeDimension hd.choose Y.structureMap := hd.choose_spec
  let D : ℤ := (hd.choose : ℤ) + (tangentFirstChernClass Y.over hd.choose).2.2 β + (n : ℤ) - 3
  let M := stableMapDMRealization Y n β
  let Yn := schemePower Y.over n
  have hYnProps := private_decl% (schemePower_projective_integral Y n)
  letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
  letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
  letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
  let YnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M := ⟨hMdm, hMsep, hMft⟩
  have hYn : IsDeligneMumford YnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack := schemeStackOver_dm_ft Yn
  let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n β
  have hEvProper : IsProperMorphismDMStacks hM hYn ev :=
    properDMStack_hom_isProper hM hYn hMprop ev
  choose U hU π σ iM jM iU eU hcomparison using stableMapMarkedCotangentLines Y n β hMdm
  obtain ⟨_, _, _, _, _, hmark⟩ := hcomparison
  let cap (i : Fin n) (m : ℤ) :
      rationalChowGroup M.X m →ₗ[ℚ] rationalChowGroup M.X (m - 1) := by
    let LComm := stackSectionCotangentModule hMdm hU π (σ i)
    letI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} LComm := (hmark i).2.2
    let comparison := (structureSheafComparison M.X).inv
    let L := (SheafOfModules.restrictScalars.{1} comparison).obj LComm
    letI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} L :=
      isInvertible_restrictScalars_of_isIso comparison LComm
    exact firstChernChowOperation M hM L m
  let markings := (List.finRange n).flatMap (fun i => List.replicate (b i) i)
  let classes := markings.foldl
    (fun (classes : ∀ m : ℤ, rationalChowGroup M.X m) i m => by
      simpa only [add_sub_cancel_right] using cap i (m + 1) (classes (m + 1)))
    (fun m => virtualFundamentalClass Y n β m)
  let degree := D - ∑ i, (b i : ℤ)
  let pushed := chowProperPushforward ℂ degree hM hYn ev hEvProper (classes degree)
  let eChow := (exists_addEquiv_chowGroup_schemeStack ℂ Yn.left degree).choose
  exact LinearMap.lTensor ℚ eChow.toAddMonoidHom.toIntLinearMap pushed

end HodgeAtoms
