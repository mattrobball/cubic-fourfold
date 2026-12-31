module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import StacksFrontier.AlgebraicGeometry.Duality.C1590Private.RelativeDualizingSheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.native_derived_pullback_iso_stacks

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open Stacks.StacksDraft.DerivedModel Stacks.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- For `K` in the derived category of `Y`-modules with no homology above degree `d`,
the degree-`d` homology of the derived pullback `Lf^* K` is the ordinary module
pullback `f^* H^d(K)`: top homology commutes with derived pullback. -/
theorem schemeDerivedPullbackTopHomology {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory Y.Modules) (d : ℤ) (hK : K.IsLE d) :
    Nonempty ((DerivedCategory.homologyFunctor X.Modules d).obj (L[f].obj K) ≅
      (Scheme.Modules.pullback f).obj ((DerivedCategory.homologyFunctor Y.Modules d).obj K)) := by
  let eY := derivedModelEquiv Y
  let eX := derivedModelEquiv X
  let Kls := eY.functor.obj K
  have hKls : @DerivedCategory.IsLE Y.Modules _ _ (hasDerivedCategory Y) Kls d := by
    rw [@DerivedCategory.isLE_iff Y.Modules _ _ (hasDerivedCategory Y)]
    intro i hi
    have hstd : IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj K) :=
      (@DerivedCategory.isLE_iff Y.Modules _ _ (HasDerivedCategory.standard _) K d).mp hK i hi
    exact ((modelHomologyFunctorIso (HasDerivedCategory.standard _)
      (hasDerivedCategory Y) i).app K).isZero_iff.mpr hstd
  let step1 : (DerivedCategory.homologyFunctor X.Modules d).obj (L[f].obj K) ≅
      (@DerivedCategory.homologyFunctor X.Modules _ _
        (hasDerivedCategory X) d).obj
        (eX.functor.obj (L[f].obj K)) :=
    ((modelHomologyFunctorIso (HasDerivedCategory.standard _)
      (hasDerivedCategory X) d).app (L[f].obj K)).symm
  let natIso := HodgeAtoms.SchemeEtaleZariski.nativeDerivedPullbackIsoStacks f
  let compIsoX := schemeModulesComparisonFunctorIso X
  let compIsoY := schemeModulesComparisonFunctorIso Y
  let step2obj : eX.functor.obj (L[f].obj K) ≅
      (schemeModulesComparison X).functor.obj (L[f].obj K) :=
    compIsoX.symm.app _
  let step2 : eX.functor.obj (L[f].obj K) ≅
      (Stacks.Duality.derivedPullback f).obj Kls := by
    refine step2obj ≪≫ natIso.app K ≪≫ ?_
    exact (Stacks.Duality.derivedPullback f).mapIso (compIsoY.app K)
  let step3 := Stacks.AlgebraicGeometry.C1590Private.homologyDerivedPullbackTopDegreeIso
    f Kls d hKls
  let step4 : (Scheme.Modules.pullback f).obj
        ((@DerivedCategory.homologyFunctor Y.Modules _ _
          (hasDerivedCategory Y) d).obj Kls) ≅
      (Scheme.Modules.pullback f).obj ((DerivedCategory.homologyFunctor Y.Modules d).obj K) :=
    (Scheme.Modules.pullback f).mapIso
      ((modelHomologyFunctorIso (HasDerivedCategory.standard _)
        (hasDerivedCategory Y) d).app K)
  exact ⟨step1 ≪≫
    ((@DerivedCategory.homologyFunctor X.Modules _ _
      (hasDerivedCategory X) d).mapIso step2) ≪≫
    step3 ≪≫ step4⟩

end HodgeAtoms
