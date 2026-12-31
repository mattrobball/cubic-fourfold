module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.derived_pullback_two_term
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.double_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.two_term_double

public section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A derived pullback of a double of finite locally free modules has a triangle
whose outer terms can be prescribed by ordinary pullback isomorphisms. -/
theorem double_pullback_triangle {X Y : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {A B : DifferentialStackModules X} (d : A ⟶ B)
    (hA : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) A)
    (hB : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B)
    {P₁ P₀ : DifferentialStackModules Y}
    (a : (dmModulePullback f hX hY).obj A ≅ P₁)
    (b : (dmModulePullback f hX hY).obj B ≅ P₀) :
    ∃ (K : DerivedCategory (DifferentialStackModules Y))
      (u : dmDegreeZero P₀ ⟶ K) (v : K ⟶ (dmDegreeZero P₁)⟦(1 : ℤ)⟧)
      (δ : (dmDegreeZero P₁)⟦(1 : ℤ)⟧ ⟶ (dmDegreeZero P₀)⟦(1 : ℤ)⟧)
      (_ : Triangle.mk u v δ ∈ distTriang _),
      Nonempty (K ≅ (dmStackDerivedPullback f hX hY).obj
        (DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := 0) d (by decide)))) := by
  let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let C := HomologicalComplex.double d step
  let M := inducedEtaleRingedToposMorphism f hX hY
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := structureSheafCommRing Y.toSchPseudofunctor
  let L := Sheaf.modulePullback R S M
  let : L.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S M).choose
  let U := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  have hs : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → Limits.IsZero (C.X j) := (twoTermDouble_properties d).1
  let ea : C.X (-1) ≅ A := HomologicalComplex.doubleXIso₀ d step
  let eb : C.X 0 ≅ B := HomologicalComplex.doubleXIso₁ d step (by decide)
  have hc : IsIso ((Sheaf.ringedToposPullbackCochainComparison R S M).app C) := by
    refine boundedFiniteLocallyFreeCochainComparisonIso R S M C (-1) 0
      (fun n hn => hs n (by omega) (by omega)) ?_
    intro n hn hn'
    rcases (show n = -1 ∨ n = 0 by omega) with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso ea.symm hA
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso eb.symm hB
  rw [dmModulePullback_def] at a b
  let i : P₁ ≅ U.X (-1) := a.symm ≪≫ L.mapIso ea.symm
  let j : P₀ ≅ U.X 0 := b.symm ≪≫ L.mapIso eb.symm
  let d' := i.hom ≫ U.d (-1) 0 ≫ j.inv
  obtain ⟨e⟩ := nonempty_iso_double_of_supported U
    (fun n h₁ h₀ => L.map_isZero (hs n h₁ h₀)) d' i j (by simp [d'])
  obtain ⟨u, v, δ, h⟩ := twoTermDouble_triangle d'
  exact ⟨_, u, v, δ, h, ⟨DerivedCategory.Q.mapIso e ≪≫
    (asIso ((Sheaf.ringedToposPullbackCochainComparison R S M).app C)).symm⟩⟩
end HodgeAtoms
