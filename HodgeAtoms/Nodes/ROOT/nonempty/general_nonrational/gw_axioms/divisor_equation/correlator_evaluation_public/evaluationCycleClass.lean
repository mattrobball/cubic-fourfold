module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack




/-- The rational homology class on `Y(ℂ)ⁿ` of the evaluation pushforward of a rational Chow
class of dimension `d` on `M_{0,n}(Y, β)`. -/
def evaluationCycleClass (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (d : ℕ)
    (a : rationalChowGroup (stableMapDMRealization Y n β).X (d : ℤ)) :
    Homology ℚ (TopCat.of (ComplexPoint (schemePower Y.over n))) (2 * d) := by
  let Yn := schemePower Y.over n
  have hYnProps := private_decl% (schemePower_projective_integral Y n)
  letI : AlgebraicGeometry.IsIntegral Yn.left := hYnProps.1
  letI : IsLocallyNoetherian Yn.left := hYnProps.2.1
  letI : IsProjective Yn.hom := hYnProps.2.2.1
  letI : LocallyOfFiniteType Yn.hom := hYnProps.2.2.2.1
  letI : IsSeparated Yn.hom := hYnProps.2.2.2.2.1
  letI : QuasiCompact Yn.hom := hYnProps.2.2.2.2.2
  letI : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := hYnProps.2.2.2.1
  let M := stableMapDMRealization Y n β
  obtain ⟨_, _, hMft, hMdm, hMsep, hMprop⟩ := stableMapDMRealization_properties.{0} Y n β
  have hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M :=
    ⟨hMdm, hMsep, hMft⟩
  let YnStack : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
  have hYn : IsDeligneMumford YnStack.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack YnStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack YnStack :=
    schemeStackOver_dm_ft Yn
  let ev : StackOver.Hom M YnStack := evaluationProductMorphism Y n β
  have hEvProper : IsProperMorphismDMStacks hM hYn ev :=
    properDMStack_hom_isProper hM hYn hMprop ev
  exact projectiveCycleClass Yn (d : ℤ)
    (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn.left (d : ℤ)).toIntLinearMap
      (chowProperPushforward ℂ (d : ℤ) hM hYn ev hEvProper a))







end HodgeAtoms.Stack
