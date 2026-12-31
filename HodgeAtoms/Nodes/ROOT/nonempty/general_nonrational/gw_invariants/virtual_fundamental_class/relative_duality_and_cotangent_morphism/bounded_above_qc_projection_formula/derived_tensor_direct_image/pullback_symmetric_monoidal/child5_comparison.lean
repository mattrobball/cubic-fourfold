module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison_naturality

@[expose] public section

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

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the canonical comparison natural transformation from the composite of flat-term K-flat cochain localization with ringedToposTotalLeftPullback to the composite of flatKFlatCochainPullback with flat-term K-flat cochain localization, induced by totalLeftDerivedCounit and mapHomotopyCategoryFactors. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_comparison"]
noncomputable def totalLeftPullbackFlatKFlatComparison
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
    let PS : ObjectProperty (HomotopyCategory AS (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n)
    let qS : CochainComplex AS ℤ ⥤ HomotopyCategory AS (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AS (ComplexShape.up ℤ)
    let PcS := PS.inverseImage qS
    let qpS : PcS.FullSubcategory ⥤ PS.FullSubcategory :=
      PS.lift (PcS.ι ⋙ qS) (fun X => X.property)
    let LhS := PS.ι ⋙ DerivedCategory.Qh
    let LS := qpS ⋙ LhS
    (LR ⋙ ringedToposTotalLeftPullback R S φ) ⟶
      (flatKFlatCochainPullback R S φ ⋙ LS) :=
  let AR := SheafOfModules.{w} (ringCatSheaf R)
  let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
    HomotopyCategory.quotient AR (ComplexShape.up ℤ)
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let hAdd := Classical.choose (modulePullback_preserves_kflat_and_quasi_iso R S φ)
  let h := Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)
  letI : (modulePullback R S φ).Additive := hAdd
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso AR (ComplexShape.up ℤ)) := h.2
  { app X :=
      (((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalLeftDerivedCounit
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso AR (ComplexShape.up ℤ))).app (qR.obj X.obj) ≫
        DerivedCategory.Qh.map
          (((modulePullback R S φ).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app X.obj)
    naturality {_ _} f := private totalLeftPullbackFlatKFlatComparisonNaturality R S φ f }

end CategoryTheory.Sheaf
