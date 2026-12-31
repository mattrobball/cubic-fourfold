module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2.api
import StacksFrontier.AlgebraicGeometry.Perfect.VectorBundleComparison
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatPushforwardPerfect
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentSinglePushforwardSpelling
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- A finite locally free module on a scheme, placed in degree zero, is a perfect complex. -/
theorem schemeDerivedIsPerfect_single_of_isFiniteLocallyFree
    {C : Scheme.{0}} (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) :
    Nodes.Concepts.schemeDerivedIsPerfect
      ((DerivedCategory.singleFunctor C.Modules 0).obj N) := by
  have hFLF : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (R := C.ringCatSheaf) N :=
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.mk
      ((SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (R := C.sheaf) (M := N)).mp hN)
  exact (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mpr
    (Stacks.AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree C N hFLF)

/-- The derived direct image of a finite locally free module placed in degree zero along a
proper, flat morphism of finite presentation of schemes is a perfect complex. -/
theorem schemeDerivedIsPerfect_derivedPushforward_single
    {C T : Scheme.{0}} (q : C ⟶ T) [IsProper q] [Flat q] [LocallyOfFinitePresentation q]
    (N : C.Modules) (hN : Scheme.Modules.isFiniteLocallyFree C N) :
    Nodes.Concepts.schemeDerivedIsPerfect
      ((Stacks.Duality.derivedPushforward q).obj
        ((DerivedCategory.singleFunctor C.Modules 0).obj N)) := by
  have hperf : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := C.toRingedSpace)
      ((DerivedCategory.singleFunctor C.Modules 0).obj N) :=
    (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mp
      (schemeDerivedIsPerfect_single_of_isFiniteLocallyFree N hN)
  have hq := Stacks.AlgebraicGeometry.isPerfect_derivedPushforward_of_flat_of_isProper q
    ((DerivedCategory.singleFunctor C.Modules 0).obj N) hperf
  rw [Stacks.Duality.derivedPushforward_eq_derivedPushforwardModules q]
  exact (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mpr hq

end HodgeAtoms
