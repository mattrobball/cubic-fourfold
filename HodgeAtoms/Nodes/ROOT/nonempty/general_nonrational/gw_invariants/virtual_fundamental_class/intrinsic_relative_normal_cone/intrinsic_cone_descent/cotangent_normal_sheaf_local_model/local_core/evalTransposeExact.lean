module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.evalTranspose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (f : Sheaf.RingedToposMorphism R S) [(Sheaf.modulePullback R S f).Additive]


  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

open CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false in
/-- Transposition on cochain presentations induces
the derived dual square against an exact model of pullback. -/
theorem isDerivedCochainDualEvaluation_transpose_exact
    (O : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
    (e : modulePullback R S f ≅ O)
    (X X₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (Z Z₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (γ : X₀ ⟶ (sheafCochainDual R).obj (op X))
    (γ' : Z₀ ⟶ (sheafCochainDual S).obj (op Z)) :
    let Fc := (modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (w : Z₀ ⟶ Fc.obj X₀) (q : Fc.obj X ⟶ Z),
    w ≫ Fc.map γ ≫ pullbackCochainDualComparison R S f X =
      γ' ≫ (sheafCochainDual S).map q.op →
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
      ∀ (u : Q'.obj Z₀ ⟶ O.mapDerivedCategory.obj (Q.obj X₀)),
      u ≫ O.mapDerivedCategoryFactors.hom.app X₀ =
        Q'.map w ≫ Q'.map ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.app X₀) →
      u ≫ O.mapDerivedCategory.map (Q.map γ ≫ derivedDualEvaluation R X ≫ (pre y).app (𝟙_ _)) ≫
        E.inv.app _ ≫ monoidalInternalDualComparison L Y =
          (Q'.map γ' ≫ derivedDualEvaluation S Z ≫ (pre y').app (𝟙_ _)) ≫
            (pre b).app (𝟙_ _) := by
  intro Fc w q hw E L Q Q' c Y Y' y y' k hk u hu
  let _ := derived_monoidal_structure R
  let _ := derived_monoidal_structure S
  let _ := (derivedSheafMonoidalClosed R).some
  let _ := (derivedSheafMonoidalClosed S).some
  let _ : L.Monoidal := (pullback_symmetric_monoidal R S f).toMonoidal
  have huc : (u ≫ E.inv.app (Q.obj X₀)) ≫ c.app X₀ = Q'.map w := by
    apply (cancel_mono (Q'.map ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.app X₀))).mp
    have h := totalLeftPullback_exactIso_app_Q R S f O e X₀
    rw [Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_app_assoc]
    exact hu
  have hh := isDerivedCochainDualEvaluation_transpose R S f X X₀ Z Z₀ γ γ' w q hw y y' k hk _ huc
  rw [← Category.assoc _ (E.inv.app _), E.inv.naturality, Category.assoc, ← Category.assoc u]
  exact hh

end HodgeAtoms.Stack
