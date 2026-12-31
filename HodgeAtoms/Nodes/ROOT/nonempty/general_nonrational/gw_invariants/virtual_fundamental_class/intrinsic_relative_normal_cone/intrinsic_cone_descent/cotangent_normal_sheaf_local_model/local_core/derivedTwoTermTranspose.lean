module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.evalTransposeExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.derivedTransposeFactors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.cochainTranspose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

open CategoryTheory.Sheaf

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
/-- Transposition on both vertices of a two-term presentation induces
the derived dual square against an exact model of pullback. -/
theorem derivedTwoTermTranspose
    (O : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
    (e : modulePullback R S f ≅ O)
    (a : Arrow (SheafOfModules.{w} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj a).X i))
    (b : Arrow (SheafOfModules.{w} (ringCatSheaf S)))
    (hZ : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj b).X i))
    (s : (Sheaf.modulePullback R S f).mapArrow.obj a ⟶ b)
    (t : Arrow.mk ((MonoidalClosed.pre b.hom).app (SheafOfModules.unit (ringCatSheaf S))) ⟶
      (Sheaf.modulePullback R S f).mapArrow.obj
        (Arrow.mk ((MonoidalClosed.pre a.hom).app (SheafOfModules.unit (ringCatSheaf R))))) :
    letI : (Sheaf.modulePullback R S f).Monoidal := Sheaf.modulePullbackMonoidal R S f
    let F := Sheaf.modulePullback R S f
    let D := cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0
    let P := cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)
    t.left ≫ monoidalInternalDualComparison F a.right = (pre s.right).app (𝟙_ _) →
    t.right ≫ monoidalInternalDualComparison F a.left = (pre s.left).app (𝟙_ _) →
    let A := Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf R)))
    let B := Arrow.mk ((pre b.hom).app (SheafOfModules.unit (ringCatSheaf S)))
    let X := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj a
    let _X₀ := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0).obj A
    let Z := P.obj b
    let _Z₀ := D.obj B
    let γ := (sheafCochainDualArrowIso R a hP).inv
    let γ' := (sheafCochainDualArrowIso S b hZ).inv
    let _w := D.map t ≫ (cochainDoubleFunctorMapComplexIso F 0).hom.app A
    let q := (cochainDoubleFunctorMapComplexIso F (-1)).inv.app a ≫ P.map s
    let E := totalLeftPullback_exactIso R S f O e
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed R).some
    letI := (derivedSheafMonoidalClosed S).some
    letI : (ringedToposTotalLeftPullback R S f).Monoidal :=
      (pullback_symmetric_monoidal R S f).toMonoidal
    let L := ringedToposTotalLeftPullback R S f
    let Q := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R))
    let Q' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S))
    let c := ringedToposPullbackCochainComparison R S f
    ∀ {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
      {Y' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
      (y : Y ⟶ Q.obj X) (y' : Y' ⟶ Q'.obj Z) (b : L.obj Y ⟶ Y'),
      L.map y ≫ c.app X ≫ Q'.map q = b ≫ y' →
      ∀ (t₀ : B ⟶ O.mapArrow.obj A),
        t.left ≫ e.hom.app A.left = t₀.left →
        t.right ≫ e.hom.app A.right = t₀.right →
      let u := Q'.map (D.map t₀) ≫
        (derivedTwoTermRestrictionIso O 0 (Iso.refl (O.mapArrow.obj A))).hom
      u ≫ O.mapDerivedCategory.map (Q.map γ ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)) ≫
        E.inv.app _ ≫ monoidalInternalDualComparison L Y =
          (Q'.map γ' ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)) ≫
            (pre b).app (𝟙_ _) := by
  intro F D P hl hr A B X X₀ Z Z₀ γ γ' w q E L Q Q' c Y Y' y y' k hk t₀ h₀ h₁ u
  have hw := cochainDualArrow_transpose R S f a hP b hZ s t hl hr
  have hu := derivedTransposeFactors F O e 0 t₀ t h₀ h₁
  exact isDerivedCochainDualEvaluation_transpose_exact R S f O e X X₀ Z Z₀ γ γ' w q hw y y' k hk u hu

end HodgeAtoms.Stack
