module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child9_braided_image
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

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the localized tensor comparison morphism of ringedToposTotalLeftPullback commutes with the derived tensor symmetries of derived_symmetric_monoidal_tensor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child6_braided"]
theorem ringedToposTotalLeftPullback_braided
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
    ∀ X Y : DerivedCategory AR,
      Functor.LaxMonoidal.μ (ringedToposTotalLeftPullback R S φ) X Y ≫
        (ringedToposTotalLeftPullback R S φ).map (β_ X Y).hom =
      (β_ ((ringedToposTotalLeftPullback R S φ).obj X)
        ((ringedToposTotalLeftPullback R S φ).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (ringedToposTotalLeftPullback R S φ) Y X := by
  intro AR AS PR qR PcR qpR LhR LR WR PS qS PcS qpS LhS LS WS _ _ _ _ _ _ _ X Y
  haveI : LR.IsLocalization WR := flatCochainLocalization R
  have hIm : ∀ (x y : PcR.FullSubcategory),
      μ (ringedToposTotalLeftPullback R S φ) (LR.obj x) (LR.obj y) ≫
          (ringedToposTotalLeftPullback R S φ).map ((β_ (LR.obj x) (LR.obj y)).hom) =
        (β_ ((ringedToposTotalLeftPullback R S φ).obj (LR.obj x))
          ((ringedToposTotalLeftPullback R S φ).obj (LR.obj y))).hom ≫
          μ (ringedToposTotalLeftPullback R S φ) (LR.obj y) (LR.obj x) :=
    ringedToposTotalLeftPullbackBraidedImage R S φ
  have red1 : ∀ (Z : DerivedCategory AR)
      (m : ∀ (x : PcR.FullSubcategory),
        μ (ringedToposTotalLeftPullback R S φ) (LR.obj x) Z ≫
            (ringedToposTotalLeftPullback R S φ).map ((β_ (LR.obj x) Z).hom) =
          (β_ ((ringedToposTotalLeftPullback R S φ).obj (LR.obj x))
            ((ringedToposTotalLeftPullback R S φ).obj Z)).hom ≫
            μ (ringedToposTotalLeftPullback R S φ) Z (LR.obj x)),
      ∀ (X : DerivedCategory AR),
        μ (ringedToposTotalLeftPullback R S φ) X Z ≫
            (ringedToposTotalLeftPullback R S φ).map ((β_ X Z).hom) =
          (β_ ((ringedToposTotalLeftPullback R S φ).obj X)
            ((ringedToposTotalLeftPullback R S φ).obj Z)).hom ≫
            μ (ringedToposTotalLeftPullback R S φ) Z X := by
    intro Z m X
    let τ : ((ringedToposTotalLeftPullback R S φ) ⋙
        tensorRight ((ringedToposTotalLeftPullback R S φ).obj Z)) ⟶
      (tensorLeft Z ⋙ (ringedToposTotalLeftPullback R S φ)) :=
      { app := fun W => μ (ringedToposTotalLeftPullback R S φ) W Z ≫
          (ringedToposTotalLeftPullback R S φ).map ((β_ W Z).hom)
        naturality := by
          intro W W' f
          simp
          rw [← Functor.map_comp, BraidedCategory.braiding_naturality_left f Z,
            Functor.map_comp] }
    let τ' : ((ringedToposTotalLeftPullback R S φ) ⋙
        tensorRight ((ringedToposTotalLeftPullback R S φ).obj Z)) ⟶
      (tensorLeft Z ⋙ (ringedToposTotalLeftPullback R S φ)) :=
      { app := fun W => (β_ ((ringedToposTotalLeftPullback R S φ).obj W)
            ((ringedToposTotalLeftPullback R S φ).obj Z)).hom ≫
          μ (ringedToposTotalLeftPullback R S φ) Z W
        naturality := by
          intro W W' f
          simp }
    have h : τ = τ' := Localization.natTrans_ext LR WR (fun x => m x)
    exact NatTrans.congr_app h X
  have red2 : ∀ (W : DerivedCategory AR)
      (m : ∀ (y : PcR.FullSubcategory),
        μ (ringedToposTotalLeftPullback R S φ) W (LR.obj y) ≫
            (ringedToposTotalLeftPullback R S φ).map ((β_ W (LR.obj y)).hom) =
          (β_ ((ringedToposTotalLeftPullback R S φ).obj W)
            ((ringedToposTotalLeftPullback R S φ).obj (LR.obj y))).hom ≫
            μ (ringedToposTotalLeftPullback R S φ) (LR.obj y) W),
      ∀ (Y : DerivedCategory AR),
        μ (ringedToposTotalLeftPullback R S φ) W Y ≫
            (ringedToposTotalLeftPullback R S φ).map ((β_ W Y).hom) =
          (β_ ((ringedToposTotalLeftPullback R S φ).obj W)
            ((ringedToposTotalLeftPullback R S φ).obj Y)).hom ≫
            μ (ringedToposTotalLeftPullback R S φ) Y W := by
    intro W m Y
    let τ : ((ringedToposTotalLeftPullback R S φ) ⋙
        tensorLeft ((ringedToposTotalLeftPullback R S φ).obj W)) ⟶
      (tensorRight W ⋙ (ringedToposTotalLeftPullback R S φ)) :=
      { app := fun Y' => μ (ringedToposTotalLeftPullback R S φ) W Y' ≫
          (ringedToposTotalLeftPullback R S φ).map ((β_ W Y').hom)
        naturality := by
          intro Y' Y'' g
          simp
          rw [← Functor.map_comp, BraidedCategory.braiding_naturality_right W g,
            Functor.map_comp] }
    let τ' : ((ringedToposTotalLeftPullback R S φ) ⋙
        tensorLeft ((ringedToposTotalLeftPullback R S φ).obj W)) ⟶
      (tensorRight W ⋙ (ringedToposTotalLeftPullback R S φ)) :=
      { app := fun Y' => (β_ ((ringedToposTotalLeftPullback R S φ).obj W)
            ((ringedToposTotalLeftPullback R S φ).obj Y')).hom ≫
          μ (ringedToposTotalLeftPullback R S φ) Y' W
        naturality := by
          intro Y' Y'' g
          simp }
    have h : τ = τ' := Localization.natTrans_ext LR WR (fun y => m y)
    exact NatTrans.congr_app h Y
  have h1 : ∀ (x : PcR.FullSubcategory) (Y : DerivedCategory AR),
      μ (ringedToposTotalLeftPullback R S φ) (LR.obj x) Y ≫
          (ringedToposTotalLeftPullback R S φ).map ((β_ (LR.obj x) Y).hom) =
        (β_ ((ringedToposTotalLeftPullback R S φ).obj (LR.obj x))
          ((ringedToposTotalLeftPullback R S φ).obj Y)).hom ≫
          μ (ringedToposTotalLeftPullback R S φ) Y (LR.obj x) :=
    fun x Y => red2 (LR.obj x) (fun y => hIm x y) Y
  exact red1 Y (fun x => h1 x Y) X

end CategoryTheory.Sheaf
