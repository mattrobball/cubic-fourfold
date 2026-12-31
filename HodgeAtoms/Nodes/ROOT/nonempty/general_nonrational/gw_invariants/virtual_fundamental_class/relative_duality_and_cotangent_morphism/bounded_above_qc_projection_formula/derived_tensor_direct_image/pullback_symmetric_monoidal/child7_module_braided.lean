module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.module_direct_image_map_braiding_bilinear
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the
tensor comparison morphism of the module pullback modulePullback commutes with
the symmetries of the symmetric monoidal structures on the categories of sheaves
of modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child7_module_braided"]
theorem modulePullbackBraided
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    ∀ M N : SheafOfModules.{w} (ringCatSheaf R),
      Functor.LaxMonoidal.μ (modulePullback R S φ) M N ≫
        (modulePullback R S φ).map (β_ M N).hom =
      (β_ ((modulePullback R S φ).obj M)
        ((modulePullback R S φ).obj N)).hom ≫
        Functor.LaxMonoidal.μ (modulePullback R S φ) N M := by
  intro M N
  set_option linter.style.haveILetI false in
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  set_option linter.style.haveILetI false in
  letI : (moduleDirectImage φ).LaxMonoidal := moduleDirectImageLaxMonoidal R S φ
  -- Step 1: the direct image functor is lax braided (componentwise core).
  have hGB : ∀ (A B : SheafOfModules.{w} (ringCatSheaf S)),
      Functor.LaxMonoidal.μ (moduleDirectImage φ) A B ≫
        (moduleDirectImage φ).map (β_ A B).hom =
      (β_ ((moduleDirectImage φ).obj A) ((moduleDirectImage φ).obj B)).hom ≫
        Functor.LaxMonoidal.μ (moduleDirectImage φ) B A := by
    intro A B
    have hμAB : Functor.LaxMonoidal.μ (moduleDirectImage φ) A B =
        moduleDirectImageLaxMonoidalMu φ A B := rfl
    have hμBA : Functor.LaxMonoidal.μ (moduleDirectImage φ) B A =
        moduleDirectImageLaxMonoidalMu φ B A := rfl
    rw [hμAB, hμBA]
    simp only [moduleDirectImageLaxMonoidalMu]
    rw [_root_.SheafOfModules.braiding_hom_tensorUnderlyingIso_hom_assoc
      ((moduleDirectImage φ).obj A) ((moduleDirectImage φ).obj B)]
    simp only [Category.assoc]
    rw [cancel_epi (((moduleDirectImage φ).obj A).tensorUnderlyingIso
      ((moduleDirectImage φ).obj B)).hom]
    rw [← (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf R).obj)).homEquiv_naturality_left_symm]
    rw [← (PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringCatSheaf R).obj)).homEquiv_naturality_right_symm]
    rw [Equiv.apply_eq_iff_eq
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).homEquiv
        (((moduleDirectImage φ).obj A).val ⊗ ((moduleDirectImage φ).obj B).val)
        ((moduleDirectImage φ).obj (B ⊗ A))).symm]
    -- It remains to check the presheaf identity on pure tensors.
    apply PresheafOfModules.hom_ext
    intro W
    simp only [PresheafOfModules.comp_app]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have e1 : (ModuleCat.Hom.hom
        (moduleDirectImageLaxMonoidalMuPresheafApp φ A B W ≫
          ((SheafOfModules.forget (ringCatSheaf R) ⋙
            PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
              ((moduleDirectImage φ).map (β_ A B).hom)).app W))
        (x ⊗ₜ[↑(R.obj.obj W)] y) =
      (ModuleCat.Hom.hom
        (((SheafOfModules.forget (ringCatSheaf R) ⋙
          PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).map
            ((moduleDirectImage φ).map (β_ A B).hom)).app W))
        (moduleDirectImageLaxMonoidalMuBilinearFun φ A B W x y) := rfl
    have e2 : (ModuleCat.Hom.hom
        ((β_ ((moduleDirectImage φ).obj A).val
          ((moduleDirectImage φ).obj B).val).hom.app W ≫
        moduleDirectImageLaxMonoidalMuPresheafApp φ B A W))
        (x ⊗ₜ[↑(R.obj.obj W)] y) =
      moduleDirectImageLaxMonoidalMuBilinearFun φ B A W y x := rfl
    exact e1.trans
      ((moduleDirectImageMapBraidingBilinear φ A B W x y).trans e2.symm)
  set_option linter.style.haveILetI false in
  letI : (moduleDirectImage φ).LaxBraided :=
    { toLaxMonoidal := moduleDirectImageLaxMonoidal R S φ, braided := hGB }
  set_option linter.style.haveILetI false in
  letI : (modulePullback R S φ).OplaxMonoidal :=
    (modulePullbackDirectImageAdjunction R S φ).leftAdjointOplaxMonoidal
  haveI : ∀ A B : SheafOfModules.{w} (ringCatSheaf R),
      IsIso (Functor.OplaxMonoidal.δ (modulePullback R S φ) A B) :=
    (modulePullbackOplaxMonoidalIsIso R S φ).2
  -- Step 2: the oplax tensor comparison of the pullback commutes with the braidings,
  -- by the adjunction mate computation of TauCeti.
  have hδ := (modulePullbackDirectImageAdjunction R S φ).map_braiding_hom_comp_δ M N
  -- The monoidal structure on the pullback has tensor comparison the inverse of δ.
  have hμ : Functor.LaxMonoidal.μ (modulePullback R S φ) M N =
      inv (Functor.OplaxMonoidal.δ (modulePullback R S φ) M N) ∧
    Functor.LaxMonoidal.μ (modulePullback R S φ) N M =
      inv (Functor.OplaxMonoidal.δ (modulePullback R S φ) N M) := by
    constructor <;>
      simp [modulePullbackMonoidal, Functor.Monoidal.ofOplaxMonoidal,
        Functor.CoreMonoidal.ofOplaxMonoidal, Functor.CoreMonoidal.toLaxMonoidal]
  rw [hμ.1, hμ.2]
  rw [show (modulePullback R S φ).map (β_ M N).hom =
      Functor.OplaxMonoidal.δ (modulePullback R S φ) M N ≫
        ((β_ ((modulePullback R S φ).obj M) ((modulePullback R S φ).obj N)).hom ≫
          inv (Functor.OplaxMonoidal.δ (modulePullback R S φ) N M)) from by
    rw [← Category.assoc, ← hδ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
  rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

end CategoryTheory.Sheaf
