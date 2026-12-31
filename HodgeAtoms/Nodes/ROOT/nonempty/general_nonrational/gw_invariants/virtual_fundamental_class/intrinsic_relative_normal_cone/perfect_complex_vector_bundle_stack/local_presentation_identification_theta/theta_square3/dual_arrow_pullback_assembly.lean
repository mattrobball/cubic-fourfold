module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback_abstract

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

-- The same proof of finite limits as in the file defining `sheafCochainDualArrowIso`, so that
-- the kernel sees identical types.
attribute [local instance 100000] CategoryTheory.Limits.hasFiniteLimits_of_hasLimits

universe u

/-- The identification of the dual of a two-term complex with the two-term complex of the
dual arrow is compatible with the module pullback along a morphism of ringed topoi. -/
theorem sheafCochainDualArrowIso_pullback
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K_top : GrothendieckTopology D}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K_top AddCommGrpCat.{u}] [K_top.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R₀ : Sheaf J CommRingCat.{u}) (R₁ : Sheaf K_top CommRingCat.{u})
    (φ : Sheaf.RingedToposMorphism R₀ R₁)
    (a : Arrow (SheafOfModules.{u} (ringCatSheaf R₀)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₀)) (-1)).obj a).X i))
    (hP' : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₁)) (-1)).obj
        ((Sheaf.modulePullback R₀ R₁ φ).mapArrow.obj a)).X i)) :
    letI : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
    letI : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
    let dualCompArr : (Sheaf.modulePullback R₀ R₁ φ).mapArrow.obj
          (Arrow.mk ((MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R₀)))) ⟶
        Arrow.mk ((MonoidalClosed.pre ((Sheaf.modulePullback R₀ R₁ φ).map a.hom)).app
          (SheafOfModules.unit (ringCatSheaf R₁))) :=
      Arrow.homMk
        (monoidalInternalDualComparison (Sheaf.modulePullback R₀ R₁ φ) a.right)
        (monoidalInternalDualComparison (Sheaf.modulePullback R₀ R₁ φ) a.left)
        (HodgeAtoms.monoidalInternalDualComparison_naturality (Sheaf.modulePullback R₀ R₁ φ) a.hom)
    ((Sheaf.modulePullback R₀ R₁ φ).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (sheafCochainDualArrowIso R₀ a hP).hom ≫
      (cochainDoubleFunctorMapComplexIso (Sheaf.modulePullback R₀ R₁ φ) 0).inv.app _ ≫
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₁)) 0).map dualCompArr =
    pullbackCochainDualComparison R₀ R₁ φ
        ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₀)) (-1)).obj a) ≫
      (sheafCochainDual R₁).map
        ((cochainDoubleFunctorMapComplexIso (Sheaf.modulePullback R₀ R₁ φ) (-1)).hom.app a).op ≫
      (sheafCochainDualArrowIso R₁ ((Sheaf.modulePullback R₀ R₁ φ).mapArrow.obj a) hP').hom := by
  have hadd : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  let _ : (Sheaf.modulePullback R₀ R₁ φ).Monoidal := Sheaf.modulePullbackMonoidal R₀ R₁ φ
  exact dualArrow_pullback_abstract (Sheaf.modulePullback R₀ R₁ φ)
    (SheafOfModules.unit (ringCatSheaf R₀)) (SheafOfModules.unit (ringCatSheaf R₁))
    (monoidalInternalDualComparison (Sheaf.modulePullback R₀ R₁ φ))
    (HodgeAtoms.monoidalInternalDualComparison_naturality (Sheaf.modulePullback R₀ R₁ φ)) a
    (sheafCochainDual R₀) (sheafCochainDual R₁)
    (fun K => (CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 0).hom)
    (fun K => (CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 1).hom)
    (fun K => (CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 0).hom)
    (fun K => (CochainComplex.scaleDifferentialXIso _ (fun j => (j + 1).negOnePow) 1).hom)
    (fun q => sheafCochainDual_map_degree_zero R₁ q)
    (fun q => sheafCochainDual_map_degree_one R₁ q)
    (fun K => pullbackCochainDualComparison R₀ R₁ φ K)
    (fun K => pullbackCochainDualComparison_f R₀ R₁ φ K 0)
    (fun K => pullbackCochainDualComparison_f R₀ R₁ φ K 1)
    (sheafCochainDualArrowIso R₀ a hP).hom
    (sheafCochainDualArrowIso_hom_f_zero R₀ a hP) (sheafCochainDualArrowIso_hom_f_one R₀ a hP)
    (sheafCochainDualArrowIso R₁ ((Sheaf.modulePullback R₀ R₁ φ).mapArrow.obj a) hP').hom
    (sheafCochainDualArrowIso_hom_f_zero R₁ _ hP') (sheafCochainDualArrowIso_hom_f_one R₁ _ hP')

end HodgeAtoms.Stack
