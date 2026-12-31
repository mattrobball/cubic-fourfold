module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.module_direct_image_mu_braiding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu_bilinear_fun
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import Mathlib.Algebra.Category.Grp.FilteredColimits

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The underlying map of the braiding `β_ A B` sends the sectionwise tensor of two
direct-image sections to the swapped sectionwise tensor. -/
@[blueprint "module_direct_image_map_braiding_bilinear"]
theorem moduleDirectImageMapBraidingBilinear
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (A B : SheafOfModules.{w} (ringCatSheaf S)) (W : Cᵒᵖ)
    (x : ((moduleDirectImage φ).obj A).val.obj W)
    (y : ((moduleDirectImage φ).obj B).val.obj W) :
    (ModuleCat.Hom.hom
      (((SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
          ((moduleDirectImage φ).map (β_ A B).hom)).app W))
      (moduleDirectImageLaxMonoidalMuBilinearFun φ A B W x y) =
    moduleDirectImageLaxMonoidalMuBilinearFun φ B A W y x := by
  classical
  set under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w}) with hunder
  set ρ := φ.geometric.R with hρ
  set_option linter.style.haveILetI false in
  letI : CategoryTheory.Limits.PreservesLimitsOfSize.{0, 0} ρ :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  set_option linter.style.haveILetI false in
  letI : CategoryTheory.Limits.PreservesFiniteProducts ρ := inferInstance
  set_option linter.style.haveILetI false in
  letI : ρ.Monoidal := Functor.Monoidal.ofChosenFiniteProducts ρ
  set_option linter.style.haveILetI false in
  letI : ρ.Braided := Functor.Braided.ofChosenFiniteProducts ρ
  -- Step 1: the bilinear functions are the pushforward pairing composites.
  have hBL : moduleDirectImageLaxMonoidalMuBilinearFun φ A B W x y =
      (Functor.LaxMonoidal.μ ρ (under.obj A) (under.obj B) ≫
        ρ.map (moduleTensorBilinearSheafMap S A B)).hom.app W (x, y) := by
    rfl
  have hBR : moduleDirectImageLaxMonoidalMuBilinearFun φ B A W y x =
      (Functor.LaxMonoidal.μ ρ (under.obj B) (under.obj A) ≫
        ρ.map (moduleTensorBilinearSheafMap S B A)).hom.app W (y, x) := by
    rfl
  -- Step 2: the μ-swap of the direct image on underlying sheaves of abelian groups.
  have hmorph : (Functor.LaxMonoidal.μ ρ (under.obj A) (under.obj B) ≫
      ρ.map (moduleTensorBilinearSheafMap S A B ≫ under.map (β_ A B).hom)) =
    (β_ (ρ.obj (under.obj A)) (ρ.obj (under.obj B))).hom ≫
      (Functor.LaxMonoidal.μ ρ (under.obj B) (under.obj A) ≫
        ρ.map (moduleTensorBilinearSheafMap S B A)) :=
    moduleDirectImageMuBraiding φ A B
  -- Step 3: the cartesian braiding of the pushforwards swaps the pair of sections.
  have hswap : (β_ (ρ.obj (under.obj A)) (ρ.obj (under.obj B))).hom.hom.app W (x, y) =
      (y, x) := by
    apply Prod.ext
    · have h1 := congr_fun (congr_arg
        (fun ψ : (ρ.obj (under.obj A) ⊗ ρ.obj (under.obj B)) ⟶ (ρ.obj (under.obj B)) =>
          (ConcreteCategory.hom (ψ.hom.app W) : _ → _))
        (CartesianMonoidalCategory.braiding_hom_fst
          (C := Sheaf J (Type w)) (ρ.obj (under.obj A)) (ρ.obj (under.obj B)))) (x, y)
      exact h1
    · have h2 := congr_fun (congr_arg
        (fun ψ : (ρ.obj (under.obj A) ⊗ ρ.obj (under.obj B)) ⟶ (ρ.obj (under.obj A)) =>
          (ConcreteCategory.hom (ψ.hom.app W) : _ → _))
        (CartesianMonoidalCategory.braiding_hom_snd
          (C := Sheaf J (Type w)) (ρ.obj (under.obj A)) (ρ.obj (under.obj B)))) (x, y)
      exact h2
  -- Step 4: regroup the composites and evaluate.
  have hbeta : ∀ (z : ((moduleDirectImage φ).obj (A ⊗ B)).val.obj W),
      (ModuleCat.Hom.hom
        (((SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            ((moduleDirectImage φ).map (β_ A B).hom)).app W)) z =
      ((under ⋙ ρ).map (β_ A B).hom).hom.app W z := fun _ => rfl
  have hregroup : (ModuleCat.Hom.hom
      (((SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
          ((moduleDirectImage φ).map (β_ A B).hom)).app W))
      ((Functor.LaxMonoidal.μ ρ (under.obj A) (under.obj B) ≫
        ρ.map (moduleTensorBilinearSheafMap S A B)).hom.app W (x, y)) =
    (Functor.LaxMonoidal.μ ρ (under.obj A) (under.obj B) ≫
      ρ.map (moduleTensorBilinearSheafMap S A B) ≫
      ρ.map (under.map (β_ A B).hom)).hom.app W (x, y) := by
    rw [hbeta]
    rfl
  have hregroup2 : ((β_ (ρ.obj (under.obj A)) (ρ.obj (under.obj B))).hom ≫
      (Functor.LaxMonoidal.μ ρ (under.obj B) (under.obj A) ≫
        ρ.map (moduleTensorBilinearSheafMap S B A))).hom.app W (x, y) =
    (Functor.LaxMonoidal.μ ρ (under.obj B) (under.obj A) ≫
      ρ.map (moduleTensorBilinearSheafMap S B A)).hom.app W
      ((β_ (ρ.obj (under.obj A)) (ρ.obj (under.obj B))).hom.hom.app W (x, y)) := by
    rfl
  rw [hBL, hregroup, ← Functor.map_comp, hmorph, hregroup2, hswap, ← hBR]

end CategoryTheory.Sheaf
