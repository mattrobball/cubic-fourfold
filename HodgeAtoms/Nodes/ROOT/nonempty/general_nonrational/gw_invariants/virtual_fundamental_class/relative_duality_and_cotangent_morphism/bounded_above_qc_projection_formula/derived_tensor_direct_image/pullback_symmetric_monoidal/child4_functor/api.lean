module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_functor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_comm

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
namespace CategoryTheory.Sheaf
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

instance (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) : (modulePullback R S φ).Additive :=
  flatKFlatCochainPullbackMuCommAdditiveAux R S φ

/-- The underlying complex of restricted flat K-flat pullback is degreewise pullback. -/
theorem flatKFlatCochainPullback_obj_obj (R : Sheaf J CommRingCat.{w})
    (S : Sheaf K CommRingCat.{w}) (φ : RingedToposMorphism R S)
    (X : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory) :
    ((flatKFlatCochainPullback R S φ).obj X).obj =
      ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.obj := by
  rfl
/-- Tensor summand inclusions commute with the underlying-complex identification. -/
theorem flatKFlatCochainPullback_ιTensorObj (R : Sheaf J CommRingCat.{w})
    (S : Sheaf K CommRingCat.{w}) (φ : RingedToposMorphism R S)
    [(modulePullback R S φ).Additive]
    (X Y : (ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ))).FullSubcategory) (p q n : ℤ) (h : p + q = n) :
    (((flatKFlatCochainPullback R S φ).obj X).obj).ιMapBifunctor
      (((flatKFlatCochainPullback R S φ).obj Y).obj)
      (MonoidalCategory.curriedTensor (SheafOfModules.{w} (ringCatSheaf S)))
      (ComplexShape.up ℤ) p q n h =
    (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.obj).ιTensorObj
      (((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y.obj) p q n h := by
  rfl
/-- The flat K-flat pullback is the lift of degreewise pullback. -/
theorem flatKFlatCochainPullback_eq_lift (R : Sheaf J CommRingCat.{w})
    (S : Sheaf K CommRingCat.{w}) (φ : RingedToposMorphism R S) :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    ∀ (h : ∀ X : PcR.FullSubcategory,
      PcS ((PcR.ι ⋙ (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)),
      flatKFlatCochainPullback R S φ =
        PcS.lift (PcR.ι ⋙ (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)) h := by
  intro PcR PcS h
  rfl
end CategoryTheory.Sheaf
