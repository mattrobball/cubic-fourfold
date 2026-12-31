module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api

public section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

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

/-- The cochain inclusion into degree `n` composed with the degree-`n` component of the
pullback tensor comparison is the ordinary pullback tensor comparison followed by the
pullback of the cochain summand inclusion. -/
theorem flatKFlatCochainPullbackMu_ιTensorObj
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory)
    (p q n : ℤ) (hpq : p + q = n) :
    letI : (modulePullback R S φ).Additive := flatKFlatCochainPullbackMuCommAdditiveAux R S φ
    letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
    HomologicalComplex.ιTensorObj
        (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.obj)
        (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y.obj)
        p q n hpq ≫
      (flatKFlatCochainPullbackMu R S φ X Y).hom.f n =
    Functor.LaxMonoidal.μ (modulePullback R S φ) (X.obj.X p) (Y.obj.X q) ≫
      (modulePullback R S φ).map
        (HomologicalComplex.ιTensorObj X.obj Y.obj p q n hpq) := by
  rw [flatKFlatCochainPullbackMu_eq]
  simp only [ObjectProperty.homMk_hom]
  rw [flatKFlatCochainPullbackMuApp_eq]
  erw [HomologicalComplex.ι_mapBifunctorDesc]
  rfl


end CategoryTheory.Sheaf
