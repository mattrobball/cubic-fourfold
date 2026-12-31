module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child8_cochain_braided
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R) and every pair
of flat-term K-flat cochain complexes over R, the localized tensor comparison morphism of
ringedToposTotalLeftPullback applied to their images in the derived category commutes with
the derived tensor symmetries. -/
theorem ringedToposTotalLeftPullbackBraidedImage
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
    let WS := (HomologicalComplex.quasiIso AS (ComplexShape.up ℤ)).inverseImage PcS.ι
    let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    let _ : WR.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
    let _ : LR.Monoidal :=
      inferInstanceAs (Localization.Monoidal.toMonoidalCategory LR WR (Iso.refl _)).Monoidal
    let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    let _ : WS.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal S
    let _ : LS.Monoidal :=
      inferInstanceAs (Localization.Monoidal.toMonoidalCategory LS WS (Iso.refl _)).Monoidal
    let _ : (ringedToposTotalLeftPullback R S φ).Monoidal :=
      Localization.Monoidal.functorMonoidalOfComp LR WR
        (ringedToposTotalLeftPullback R S φ)
        (flatKFlatCochainPullback R S φ ⋙ LS)
    ∀ x y : PcR.FullSubcategory,
      μ (ringedToposTotalLeftPullback R S φ) (LR.obj x) (LR.obj y) ≫
          (ringedToposTotalLeftPullback R S φ).map ((β_ (LR.obj x) (LR.obj y)).hom) =
        (β_ ((ringedToposTotalLeftPullback R S φ).obj (LR.obj x))
          ((ringedToposTotalLeftPullback R S φ).obj (LR.obj y))).hom ≫
          μ (ringedToposTotalLeftPullback R S φ) (LR.obj y) (LR.obj x) := by
  intro AR AS PR qR PcR qpR LhR LR WR PS qS PcS qpS LhS LS WS _ _ _ _ _ _ _ x y
  let F := ringedToposTotalLeftPullback R S φ
  let P := flatKFlatCochainPullback R S φ
  let e := Localization.Lifting.iso LR WR (P ⋙ LS) F
  have hP := flatKFlatCochainPullbackBraided R S φ x y
  have hμ := Localization.Monoidal.functorMonoidalOfComp_μ LR WR F (P ⋙ LS) x y
  have hμ' := Localization.Monoidal.functorMonoidalOfComp_μ LR WR F (P ⋙ LS) y x
  have hβ : (β_ (LR.obj x) (LR.obj y)).hom = μ LR x y ≫ LR.map (β_ x y).hom ≫ δ LR y x :=
    Localization.Monoidal.β_hom_app LR WR (Iso.refl _) x y
  have hβS : (β_ (LS.obj (P.obj x)) (LS.obj (P.obj y))).hom =
      μ LS (P.obj x) (P.obj y) ≫ LS.map (β_ (P.obj x) (P.obj y)).hom ≫
        δ LS (P.obj y) (P.obj x) :=
    Localization.Monoidal.β_hom_app LS WS (Iso.refl _) (P.obj x) (P.obj y)
  have hG : μ (P ⋙ LS) x y ≫ (P ⋙ LS).map (β_ x y).hom =
      (β_ ((P ⋙ LS).obj x) ((P ⋙ LS).obj y)).hom ≫ μ (P ⋙ LS) y x := by
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Functor.comp_obj, Category.assoc]
    rw [← LS.map_comp, hP, hβS, Category.assoc, Category.assoc,
      Functor.Monoidal.δ_μ_assoc, LS.map_comp]
  have hnat := (Localization.Lifting.iso LR WR (P ⋙ LS) F).inv.naturality (β_ x y).hom
  rw [hμ, hμ', hβ]
  simp only [Category.assoc, Functor.map_comp]
  rw [← F.map_comp_assoc (δ LR x y) (μ LR x y), Functor.Monoidal.δ_μ, F.map_id, Category.id_comp]
  simp only [Functor.comp_map] at hnat
  erw [← reassoc_of% hnat, reassoc_of% hG, BraidedCategory.braiding_naturality_assoc]
  rfl

end CategoryTheory.Sheaf
