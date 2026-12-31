module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso
public import StacksFrontier.Homology.MapHomologicalComplexMonoidalTensorator
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_mu_app.api

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Sheaf

universe w

/-- The tensor comparison of flat-term K-flat cochain pullback is that of the termwise module
pullback. -/
theorem flatKFlatCochainPullback_δ_hom
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    let F := CategoryTheory.Sheaf.flatKFlatCochainPullback R S φ
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : F.Monoidal := CategoryTheory.Sheaf.flatKFlatCochainPullbackMonoidal R S φ
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S φ
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S φ
    letI : (CategoryTheory.Sheaf.modulePullback R S φ).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    letI : (CategoryTheory.Sheaf.modulePullback R S φ).IsLeftAdjoint :=
      (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S φ).isLeftAdjoint
    ∀ x y : PcR.FullSubcategory,
      (Functor.OplaxMonoidal.δ F x y).hom =
        Functor.OplaxMonoidal.δ
          ((CategoryTheory.Sheaf.modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ))
          x.obj y.obj := by
  intro PcR PcS F x y
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : F.Monoidal := flatKFlatCochainPullbackMonoidal R S φ
  let _ := moduleDirectImageLaxMonoidal R S φ
  let _ := modulePullbackMonoidal R S φ
  let _ : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let _ : (modulePullback R S φ).IsLeftAdjoint :=
    (modulePullbackDirectImageAdjunction R S φ).isLeftAdjoint
  have hμ : (Functor.LaxMonoidal.μ F x y).hom =
      Functor.LaxMonoidal.μ ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ))
        x.obj y.obj := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    refine HomologicalComplex.mapBifunctor.hom_ext fun p q h => ?_
    have hF : (Functor.LaxMonoidal.μ F x y).hom.f n =
        flatKFlatCochainPullbackMuApp R S φ x y n :=
      congrArg (fun m => m.hom.f n) ((flatKFlatCochainPullbackMonoidal_μ R S φ x y).trans
        (flatKFlatCochainPullbackMu_eq R S φ x y))
    refine ((congrArg (_ ≫ ·) (hF.trans (flatKFlatCochainPullbackMuApp_eq R S φ x y n))).trans
      (HomologicalComplex.ι_mapBifunctorDesc _ _ _ _)).trans ?_
    exact (Stacks.CategoryTheory.Functor.ι_mu_mapHomologicalComplex
      (modulePullback R S φ) (c := ComplexShape.up ℤ) x.obj y.obj p q n h).symm
  have hinv : (Functor.LaxMonoidal.μ F x y).hom ≫ (Functor.OplaxMonoidal.δ F x y).hom = 𝟙 _ :=
    congrArg (fun m => m.hom) (Functor.Monoidal.μ_δ F x y)
  rw [hμ] at hinv
  have : IsIso (Functor.LaxMonoidal.μ
      ((modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)) x.obj y.obj) :=
    (Functor.Monoidal.μIso _ x.obj y.obj).isIso_hom
  exact (IsIso.eq_inv_of_hom_inv_id hinv).trans
    (IsIso.eq_inv_of_hom_inv_id (Functor.Monoidal.μ_δ _ x.obj y.obj)).symm

/-- The same comparison after an exact additive functor on the derived categories. -/
theorem flatKFlatCochainPullback_mapDerived_δ
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (G : SheafOfModules.{w} (ringCatSheaf S) ⥤ A) [G.Additive]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G] :
    let PcR := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
    let PcS := ObjectProperty.inverseImage
      (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) =>
        CochainComplex.IsKFlat X.as ∧ ∀ n, Flat S (X.as.X n))
      (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
    let F := CategoryTheory.Sheaf.flatKFlatCochainPullback R S φ
    letI : PcR.IsMonoidal := flat_kflat_monoidal_closure R
    letI : PcS.IsMonoidal := flat_kflat_monoidal_closure S
    letI : F.Monoidal := CategoryTheory.Sheaf.flatKFlatCochainPullbackMonoidal R S φ
    letI := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidal R S φ
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S φ
    letI : (CategoryTheory.Sheaf.modulePullback R S φ).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    letI : (CategoryTheory.Sheaf.modulePullback R S φ).IsLeftAdjoint :=
      (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R S φ).isLeftAdjoint
    ∀ x y : PcR.FullSubcategory,
      G.mapDerivedCategoryFactors.inv.app (F.obj (x ⊗ y)).obj ≫
          G.mapDerivedCategory.map (DerivedCategory.Q.map (Functor.OplaxMonoidal.δ F x y).hom) =
        DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (Functor.OplaxMonoidal.δ
              ((CategoryTheory.Sheaf.modulePullback R S φ).mapHomologicalComplex
                (ComplexShape.up ℤ)) x.obj y.obj)) ≫
          G.mapDerivedCategoryFactors.inv.app (F.obj x ⊗ F.obj y).obj := by
  intro PcR PcS F x y
  let _ : PcR.IsMonoidal := flat_kflat_monoidal_closure R
  let _ : PcS.IsMonoidal := flat_kflat_monoidal_closure S
  let _ : F.Monoidal := flatKFlatCochainPullbackMonoidal R S φ
  let _ := moduleDirectImageLaxMonoidal R S φ
  let _ := modulePullbackMonoidal R S φ
  let _ : (modulePullback R S φ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let _ : (modulePullback R S φ).IsLeftAdjoint :=
    (modulePullbackDirectImageAdjunction R S φ).isLeftAdjoint
  exact (congrArg (fun k => G.mapDerivedCategoryFactors.inv.app (F.obj (x ⊗ y)).obj ≫
      G.mapDerivedCategory.map (DerivedCategory.Q.map k))
      (flatKFlatCochainPullback_δ_hom R S φ x y)).trans
    (G.mapDerivedCategoryFactors.inv.naturality _).symm

end CategoryTheory.Sheaf

end
