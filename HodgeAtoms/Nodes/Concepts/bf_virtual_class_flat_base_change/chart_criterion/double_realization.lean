module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import Mathlib.Algebra.Homology.Double
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_chart_transport

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- For a vector bundle arrow in degrees minus one and zero, the pulled
back signed dual realizes the derived dual of the derived pullback. -/
theorem pullbackDualRealization_double_isIso {C D : Type 1} [Category.{1} C] [Category.{1} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{1}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ Y : D, HasWeakSheafify (K.over Y) AddCommGrpCat.{1}]
    [∀ Y : D, (K.over Y).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasPullbacks C]
    {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S) [(modulePullback R S φ).Additive]
    {Y Z : SheafOfModules.{1} (ringCatSheaf R)} (d : Y ⟶ Z)
    (hY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Y)
    (hZ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Z) :
    IsIso (pullbackDualRealization R S φ
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide))) := by
  let P := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d (by decide)
  have hf : ∀ i, -1 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X i) := by
    intro i hi hi'
    rcases (show i = -1 ∨ i = 0 by omega) with rfl | rfl
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso
        (doubleXIso₀ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).symm hY
    · exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf R)).prop_of_iso
        (doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)).symm hZ
  refine pullbackDualRealization_isIso R S φ P (-1) 0 ?_ hf
    (fun i hi hi' => modulePullback_isFiniteLocallyFree φ _ (hf i hi hi'))
  intro i hi
  exact isZero_double_X d (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) i
    (by omega) (by omega)

end HodgeAtoms.Stack
