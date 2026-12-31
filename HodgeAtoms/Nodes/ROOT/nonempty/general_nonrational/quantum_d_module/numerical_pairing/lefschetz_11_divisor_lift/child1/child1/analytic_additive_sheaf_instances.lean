module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
import Other.AlgebraicGeometry.Cohomology.HypercohomologyNaturality
import Other.AlgebraicGeometry.Cohomology.GlobalSections
import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

noncomputable local instance analyticAdditiveSheafHasDerivedCategory {X : Over (AlgebraicGeometry.Spec ↧ℂ)} :
    HasDerivedCategory (AnalyticAdditiveSheaf X) :=
  HasDerivedCategory.standard _

local instance analyticAdditiveSheafHasExt {X : Over (AlgebraicGeometry.Spec ↧ℂ)} :
    HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))) AddCommGrpCat.{0}) :=
  inferInstance

noncomputable local instance (priority := 1000) analyticAdditiveSheafSmallShiftedHom
    {X : Over (AlgebraicGeometry.Spec ↧ℂ)}
    (K L : CochainComplex (AnalyticAdditiveSheaf X) ℤ) :
    Localization.HasSmallLocalizedShiftedHom.{0}
      (analyticQuasiIsomorphisms X) ℤ K L := by
  intro a b
  rw [Localization.hasSmallLocalizedHom_iff _ DerivedCategory.Q]
  obtain ⟨I, i, hi, hI⟩ :=
    TauCeti.HasKInjectiveResolutions.exists_quasiIso_isKInjective (L⟦b⟧)
  let _ := hi
  let _ := hI
  let eA := (DerivedCategory.quotientCompQhIso (AnalyticAdditiveSheaf X)).app (K⟦a⟧)
  let eB := (DerivedCategory.quotientCompQhIso (AnalyticAdditiveSheaf X)).app I ≪≫
    (asIso (DerivedCategory.Q.map i)).symm
  let e := Equiv.ofBijective _
    (CochainComplex.IsKInjective.Qh_map_bijective
      ((HomotopyCategory.quotient (AnalyticAdditiveSheaf X)
        (ComplexShape.up ℤ)).obj (K⟦a⟧)) I)
  exact small_of_injective (e.trans (eA.homCongr eB)).symm.injective

end HodgeAtoms
