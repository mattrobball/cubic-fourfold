module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
public section

open CategoryTheory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


/-- The localized pullback lifting is given by the derived counit on complexes. -/
theorem totalLeftPullbackFlatKFlatLifting_app
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let AS := SheafOfModules.{w} (ringCatSheaf S)
    let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AR (ComplexShape.up ℤ)
    let PcR := PR.inverseImage qR
    let qpR : PcR.FullSubcategory ⥤ PR.FullSubcategory :=
      PR.lift (PcR.ι ⋙ qR) (fun X => X.property)
    let LhR := PR.ι ⋙ DerivedCategory.Qh
    let LR := qpR ⋙ LhR
    let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
    let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
    let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AS (ComplexShape.up ℤ)
    let PcS := PS.inverseImage qS
    let qpS : PcS.FullSubcategory ⥤ PS.FullSubcategory :=
      PS.lift (PcS.ι ⋙ qS) (fun X => X.property)
    let LhS := PS.ι ⋙ DerivedCategory.Qh
    let LS := qpS ⋙ LhS
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    letI : ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso AR (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
    letI : LR.IsLocalization WR := flatCochainLocalization R
    letI : Localization.Lifting LR WR (flatKFlatCochainPullback R S φ ⋙ LS)
      (ringedToposTotalLeftPullback R S φ) := totalLeftPullbackFlatKFlatLifting R S φ
    ∀ X : PcR.FullSubcategory,
      (Localization.Lifting.iso LR WR (flatKFlatCochainPullback R S φ ⋙ LS)
        (ringedToposTotalLeftPullback R S φ)).hom.app X =
        (((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh).totalLeftDerivedCounit DerivedCategory.Qh
          (HomotopyCategory.quasiIso AR (ComplexShape.up ℤ))).app (qR.obj X.obj) ≫
        DerivedCategory.Qh.map
          (((modulePullback R S φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X.obj) := by
  intro AR AS PR qR PcR qpR LhR LR WR PS qS PcS qpS LhS LS X
  change (totalLeftPullbackFlatKFlatComparison R S φ).app X = _
  exact totalLeftPullbackFlatKFlatComparison_app R S φ X
end CategoryTheory.Sheaf
