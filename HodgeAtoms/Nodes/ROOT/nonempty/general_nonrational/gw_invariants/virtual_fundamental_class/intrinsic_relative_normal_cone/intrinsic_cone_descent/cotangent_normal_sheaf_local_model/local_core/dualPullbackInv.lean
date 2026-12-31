module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback_assembly

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance 100000] CategoryTheory.Limits.hasFiniteLimits_of_hasLimits

universe u
/-- Pullback of the inverse signed double comparison, expressed on complexes. -/
theorem sheafCochainDualArrowIso_pullback_inv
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
    let F := Sheaf.modulePullback R₀ R₁ φ
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let d := Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf R₀)))
    (cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫
      Fc.map (sheafCochainDualArrowIso R₀ a hP).inv ≫
        pullbackCochainDualComparison R₀ R₁ φ
          ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₀)) (-1)).obj a) =
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R₁)) 0).map dualCompArr ≫
        (sheafCochainDualArrowIso R₁ (F.mapArrow.obj a) hP').inv ≫
          (sheafCochainDual R₁).map ((cochainDoubleFunctorMapComplexIso F (-1)).inv.app a).op := by
  let _ : (Sheaf.modulePullback R₀ R₁ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₀ R₁ φ).choose
  intro dualCompArr F Fc d
  have paste : ∀ {A B C D E G : CochainComplex (SheafOfModules.{u} (ringCatSheaf R₁)) ℤ}
      (i : B ≅ C) (j : D ≅ C) (k : E ≅ A) (l : A ≅ G)
      {p : B ⟶ E} {r : D ⟶ G},
      i.hom ≫ j.inv ≫ r = p ≫ k.hom ≫ l.hom →
      j.hom ≫ i.inv ≫ p = r ≫ l.inv ≫ k.inv := by
    intro A B C D E G i j k l p r hp
    apply (cancel_mono (k.hom ≫ l.hom)).mp
    simp only [Category.assoc, ← hp, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  exact paste (Fc.mapIso (sheafCochainDualArrowIso R₀ a hP))
    ((cochainDoubleFunctorMapComplexIso F 0).app d)
    ((sheafCochainDual R₁).mapIso ((cochainDoubleFunctorMapComplexIso F (-1)).app a).op)
    (sheafCochainDualArrowIso R₁ (F.mapArrow.obj a) hP')
    (sheafCochainDualArrowIso_pullback R₀ R₁ φ a hP hP')

end HodgeAtoms.Stack
