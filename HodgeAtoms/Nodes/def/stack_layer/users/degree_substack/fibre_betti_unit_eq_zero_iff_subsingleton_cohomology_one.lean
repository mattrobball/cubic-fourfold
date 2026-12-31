module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatDegreeZeroFibres
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import StacksFrontier.AlgebraicGeometry.Flatness.ExtendingFromOpen.OpenImmersion
import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.CohomologyComparison
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.GlobalSheafCohomologyComparison
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.CoherentAbelian.SchemeModules

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- For a proper flat finitely presented morphism, the first Betti number of the structure
sheaf at a field point vanishes exactly when the first cohomology of the structure sheaf of
the fibre over that field point vanishes. -/
@[blueprint "fibre_betti_unit_eq_zero_iff_subsingleton_cohomology_one"]
theorem fibreBetti_unit_eq_zero_iff_subsingleton_cohomology_one
    {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] (hfp : Stacks.AlgebraicGeometry.FinitePresentation f)
    (hflat : Flat f)
    (K : Type u) [Field K] {X' : Scheme.{u}} {p : X' ⟶ Spec (.of K)} {q : X' ⟶ X}
    {y : Spec (.of K) ⟶ S} (hsq : IsPullback q p f y) :
    Stacks.AlgebraicGeometry.FibreBetti.fibreBetti f (SheafOfModules.unit X.ringCatSheaf) 1 (y.base (IsLocalRing.closedPoint K)) = 0 ↔
      Subsingleton (Cohomology (SheafOfModules.unit X'.ringCatSheaf) 1) := by
  haveI : Flat f := hflat
  haveI : IsProper p := MorphismProperty.of_isPullback hsq inferInstance
  have hF : Stacks.AlgebraicGeometry.FibreBetti.IsFlatFamily f (SheafOfModules.unit X.ringCatSheaf) :=
    ⟨hfp, inferInstance, inferInstance, Stacks.AlgebraicGeometry.isFlatOver_unit_of_flat f⟩
  have hβ : Stacks.AlgebraicGeometry.FibreBetti.fibreBetti f (SheafOfModules.unit X.ringCatSheaf) 1 (y.base (IsLocalRing.closedPoint K)) =
      Module.finrank K
        (Stacks.AlgebraicGeometry.cohomologyOverField K p ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) := by
    have hpb := congrFun (Stacks.AlgebraicGeometry.FibreBetti.fibreBetti_pullback hsq hF (1 : ℤ))
      (IsLocalRing.closedPoint K)
    refine hpb.symm.trans ?_
    rw [Stacks.AlgebraicGeometry.FibreBetti.fibreBetti_eq_derivedFiberBetti
      (Stacks.AlgebraicGeometry.FibreBetti.isFlatFamily_pullback hsq hF)]
    exact Stacks.AlgebraicGeometry.DerivedFibreOverField.derivedFiberBetti_derivedPushforwardModule K p
      ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) _ 1 (IsLocalRing.closedPoint K)
  haveI : (Stacks.Root.SheafOfModules.IsCoherent ((Scheme.Modules.pullback q).obj
      (SheafOfModules.unit X.ringCatSheaf))) :=
    Stacks.AlgebraicGeometry.isCoherent_of_moduleIso (Scheme.Modules.pullbackObjUnitIso q).symm
      (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit K p)
  have hfin : FiniteDimensional K
      (Stacks.AlgebraicGeometry.cohomologyOverField K p ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) :=
    Stacks.AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper K p _ 1
  have h1 : (Module.finrank K
        (Stacks.AlgebraicGeometry.cohomologyOverField K p ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) = 0) ↔
      Subsingleton (Stacks.AlgebraicGeometry.cohomologyOverField K p
        ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) := by
    rw [Module.finrank_zero_iff]
  have h2 : Subsingleton (Stacks.AlgebraicGeometry.cohomologyOverField K p
        ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) ↔
      Subsingleton (Cohomology ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) := by
    have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup K p
      ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1
    rw [ModuleCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton] at hz
    refine hz.trans ?_
    exact (Stacks.Cohomology.ModuleComparison.schemeHgroupTopAddEquivSheafH X' 1
      ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf))).toEquiv.subsingleton_congr
  have h3 : Subsingleton (Cohomology ((Scheme.Modules.pullback q).obj (SheafOfModules.unit X.ringCatSheaf)) 1) ↔
      Subsingleton (Cohomology (SheafOfModules.unit X'.ringCatSheaf) 1) := by
    have e := (cohomologyFunctor X' 1).mapIso (Scheme.Modules.pullbackObjUnitIso q)
    exact e.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
  rw [hβ]
  exact h1.trans (h2.trans h3)

end HodgeAtoms.Stack
