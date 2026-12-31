module
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
public import StacksFrontier.AlgebraicGeometry.Quot.PolarizedHilbertFunctionComparison
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.WeilRestriction
import StacksFrontier.AlgebraicGeometry.Flatness.RelativelyPure.ProperSupport
import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.PurityIffUniversalPurity
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- A closed subscheme of `ℙⁿ_T` which is flat and locally of finite presentation over `T` is a
member of `Quot_{𝒪/ℙⁿ/ℤ}(T)`. -/
theorem familyOfClosedImmersion_mem {n : ℕ} {T : Scheme.{u}}
    (J : (projectiveSpaceOver n T).IdealSheafData)
    [Flat (J.subschemeι ≫ (projectiveSpaceOver n T ↘ T))]
    [LocallyOfFinitePresentation (J.subschemeι ≫ (projectiveSpaceOver n T ↘ T))] :
    familyOfClosedImmersion J.subschemeι ∈ families n 1 T := by
  have hP : LocallyOfFinitePresentation (projectiveSpaceOver n T ↘ T) :=
    (finitePresentation_projectiveSpaceOver n T).1
  have hlfp : LocallyOfFinitePresentation J.subschemeι :=
    Stacks.AlgebraicGeometry.locallyOfFinitePresentation_of_comp J.subschemeι
      (projectiveSpaceOver n T ↘ T)
  have hfp : ((Scheme.Modules.pushforward J.subschemeι).obj
      (SheafOfModules.unit J.subscheme.ringCatSheaf)).IsFinitePresentation :=
    Stacks.Flatness.WeilRestriction.isFinitePresentation_pushforwardUnit J.subschemeι
      ⟨hlfp, inferInstance, inferInstance⟩
  exact ProjectiveQuotOverSpace.isFlatFamily_of_iso
    (quotientFamilyOfClosedImmersionIso J.subschemeι).symm
    ⟨hfp, Stacks.Chow.isFlatOver_pushforwardStructureSheaf J.subschemeι _⟩

end HodgeAtoms.BihomogeneousHilbert
