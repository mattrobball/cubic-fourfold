module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation

public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

/-- The presentation is obtained by identifying the termwise double and
inverting the cochain comparison on this bounded locally free complex. -/
theorem pullbackPresentationIso_hom
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (P : GlobalTwoTermPresentation X hX K) :
  let R_X := structureSheafCommRing X.toSchPseudofunctor
  let R_X' := structureSheafCommRing X'.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let T := Sheaf.modulePullback R_X R_X' φ
  letI : T.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R_X R_X' φ).choose
  let L := Sheaf.ringedToposTotalLeftPullback R_X R_X' φ
  let D : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R_X)) ℤ :=
    HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      P.differential (by decide)
  let eMap : DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (T.map P.differential) (by decide)) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj D) :=
    DerivedCategory.Q.mapIso
      ((HodgeAtoms.cochainDoubleFunctorMapComplexIso T (-1)).app (Arrow.mk P.differential))
  ∃ h : IsIso ((Sheaf.ringedToposPullbackCochainComparison R_X R_X' φ).app D),
    let cmp : L.obj (DerivedCategory.Q.obj D) ≅
        DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj D) :=
      asIso ((Sheaf.ringedToposPullbackCochainComparison R_X R_X' φ).app D)
    (pullbackPresentationIso g hX hX' P).hom =
      eMap.hom ≫ cmp.inv ≫ L.map P.iso.hom := by
  intro R_X R_X' φ T L D eMap
  have hCmp : IsIso ((Sheaf.ringedToposPullbackCochainComparison R_X R_X' φ).app D) := by
    refine HodgeAtoms.Stack.boundedFiniteLocallyFreeCochainComparisonIso R_X R_X' φ D (-1) 0 ?_ ?_
    · intro n hn
      exact HomologicalComplex.isZero_double_X P.differential (by decide) n
        (by omega) (by omega)
    · intro n h1 h2
      have hn : n = -1 ∨ n = 0 := by omega
      rcases hn with rfl | rfl
      · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_X)).prop_of_iso
          (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            P.differential (by decide)).symm P.neg_locallyFree
      · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R_X)).prop_of_iso
          (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
            P.differential (by decide) (by decide)).symm P.zero_locallyFree
  exact ⟨hCmp, rfl⟩

end HodgeAtoms.Stack
