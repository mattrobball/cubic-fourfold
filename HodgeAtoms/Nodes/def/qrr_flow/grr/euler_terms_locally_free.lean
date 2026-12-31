module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible
import StacksFrontier.AlgebraicGeometry.WeilDeRham.ProjectiveSpacePointClass
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank

public noncomputable section

namespace HodgeAtoms

open Stack CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory
  MonoidalClosed
open AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjEulerSequence
open Stacks.AlgebraicGeometry.ProjPolyChart

/-- On projective `m`-space over the complex numbers, the relative differentials, the middle
term of the Euler sequence, and the structure sheaf are finite locally free. -/
theorem qrrEulerTermsLocallyFree (m : ℕ) :
    let X := projSpace ℂ m
    let V : X.Modules := twistMinusOneSum ℂ m
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (projDifferentials ℂ m) ∧
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf V ∧
    SheafOfModules.isFiniteLocallyFree X.ringCatSheaf (SheafOfModules.unit X.ringCatSheaf) := by
  haveI : AlgebraicGeometry.SmoothOfRelativeDimension m (projToSpecCoeff ℂ m) :=
    smoothOfRelativeDimension_projToSpecCoeff ℂ m
  have hdiff : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (projDifferentials ℂ m) m :=
    Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_relativeDifferentials m
      (projToSpecCoeff ℂ m)
  have htw : ∀ i : Fin (m + 1),
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        (twistMinusOneFamily ℂ m i) 1 := by
    intro i
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
        (projSpace ℂ m).sheaf.obj (projSpace ℂ m).ringCatSheaf.property
        (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
          (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ m) (-1)) :=
      Stacks.WeilDeRham.isInvertible_twistingSheaf_polyGrading ℂ m (-1)
    show Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (Stacks.AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading ℂ m) (-1)) 1
    exact Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible (X := projSpace ℂ m) _
  have hsum : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (twistMinusOneSum ℂ m) (∑ _i : Fin (m + 1), 1) :=
    Stacks.Chow.isFiniteLocallyFreeOfRank_biproduct (T := projSpace ℂ m) (m + 1)
      (Fintype.card_fin _)
      (twistMinusOneFamily ℂ m) (fun _ => 1) htw
  have hunit : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (SheafOfModules.unit (projSpace ℂ m).ringCatSheaf) 1 :=
    Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit _
  show SheafOfModules.isFiniteLocallyFree (projSpace ℂ m).ringCatSheaf
      (projDifferentials ℂ m) ∧
    SheafOfModules.isFiniteLocallyFree (projSpace ℂ m).ringCatSheaf
      (twistMinusOneSum ℂ m) ∧
    SheafOfModules.isFiniteLocallyFree (projSpace ℂ m).ringCatSheaf
      (SheafOfModules.unit (projSpace ℂ m).ringCatSheaf)
  refine ⟨?_, ?_, ?_⟩
  · exact Stack.isFiniteLocallyFree_of_stacks_of_rank _ _ hdiff
  · exact Stack.isFiniteLocallyFree_of_stacks_of_rank _ _ hsum
  · exact Stack.isFiniteLocallyFree_of_stacks_of_rank _ _ hunit

end HodgeAtoms
