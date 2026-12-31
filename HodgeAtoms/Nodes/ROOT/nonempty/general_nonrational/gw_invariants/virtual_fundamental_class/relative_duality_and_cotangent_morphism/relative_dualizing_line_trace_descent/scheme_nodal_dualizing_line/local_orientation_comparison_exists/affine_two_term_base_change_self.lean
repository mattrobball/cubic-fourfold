module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Self base change of a two-term complex is canonically isomorphic to the
original complex. The forward map inserts `1` in each tensor product. -/
@[blueprint "affine_two_term_base_change_self"]
theorem affineTwoTermBaseChangeSelf
    {A : Type u} [CommRing A] (M N : ModuleCat.{u} A) (d : M →ₗ[A] N) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let C := HomologicalComplex.double (ModuleCat.ofHom d) hRel
    let B := HomologicalComplex.double (ModuleCat.ofHom (d.baseChange A)) hRel
    ∃ e : C ≅ B,
      (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom d) hRel).inv ≫
          e.hom.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (d.baseChange A)) hRel).hom =
        (TensorProduct.lid A M).symm.toModuleIso.hom ∧
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom d) hRel (by decide)).inv ≫
          e.hom.f 0 ≫
          (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (d.baseChange A)) hRel (by decide)).hom =
        (TensorProduct.lid A N).symm.toModuleIso.hom := by
  intro hRel C B
  let eM := (TensorProduct.lid A M).symm.toModuleIso
  let eN := (TensorProduct.lid A N).symm.toModuleIso
  have hcomm : eM.hom ≫ ModuleCat.ofHom (d.baseChange A) = ModuleCat.ofHom d ≫ eN.hom := by
    ext x
    simp [eM, eN]
  have hcomm' : eM.inv ≫ ModuleCat.ofHom d = ModuleCat.ofHom (d.baseChange A) ≫ eN.inv := by
    rw [← cancel_epi eM.hom]
    simp only [Iso.hom_inv_id_assoc]
    rw [← Category.assoc, hcomm]
    simp [Category.assoc]
  let a : C ⟶ B := HomologicalComplex.doubleMap hRel (by decide) eM.hom eN.hom hcomm
  let b : B ⟶ C := HomologicalComplex.doubleMap hRel (by decide) eM.inv eN.inv hcomm'
  have hab : a ≫ b = 𝟙 C := by
    apply HomologicalComplex.from_double_hom_ext <;>
      simp [a, b, C, B, HomologicalComplex.comp_f, HomologicalComplex.doubleMap_f₀,
        HomologicalComplex.doubleMap_f₁, Category.assoc]
  have hba : b ≫ a = 𝟙 B := by
    apply HomologicalComplex.from_double_hom_ext <;>
      simp [a, b, C, B, HomologicalComplex.comp_f, HomologicalComplex.doubleMap_f₀,
        HomologicalComplex.doubleMap_f₁, Category.assoc]
  refine ⟨⟨a, b, hab, hba⟩, ?_, ?_⟩ <;>
    simp [a, HomologicalComplex.doubleMap_f₀, HomologicalComplex.doubleMap_f₁,
      Category.assoc, eM, eN]

end HodgeAtoms
