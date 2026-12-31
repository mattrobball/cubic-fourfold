module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import TauCeti.Algebra.Homology.Monoidal.Summand
public import TauCeti.Algebra.Homology.Monoidal.Preadditive
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Localization.Predicate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_braided.schemeDerivedPullbackBraidedHelix

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

set_option synthInstance.maxSize 512

universe u w

/-- The derived scheme-module pullback commutes with the total tensor symmetry of the
derived tensor products, in oplax form: applying derived pullback to the Koszul
braiding in the source agrees with the Koszul braiding in the target up to the
oplax tensorator of derived pullback. -/
theorem schemeDerivedPullbackBraided {S' S : Scheme.{u}} (g : S' ⟶ S) :
    let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback g
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
    letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory S'.Modules) :=
      derived_symmetric_monoidal_tensor S'.sheaf
    ∀ A B : DerivedCategory S.Modules,
      L.map (β_ A B).hom ≫ Functor.OplaxMonoidal.δ L B A =
        Functor.OplaxMonoidal.δ L A B ≫ (β_ (L.obj A) (L.obj B)).hom :=
  let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory AX) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory AY) := derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory AX) := derived_symmetric_monoidal_tensor S'.sheaf
  letI : (L).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory S'.Modules) :=
    derived_symmetric_monoidal_tensor S'.sheaf
  fun A B => by
    let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
    let QY : CY.FullSubcategory ⥤ DerivedCategory S.Modules :=
      (SchemeFlatCochain.localizationData S.sheaf).functor
    have h1 : ∀ (x : CY.FullSubcategory) (Y : DerivedCategory S.Modules),
        L.map (β_ (QY.obj x) Y).hom ≫ Functor.OplaxMonoidal.δ L Y (QY.obj x) =
          Functor.OplaxMonoidal.δ L (QY.obj x) Y ≫
            (β_ (L.obj (QY.obj x)) (L.obj Y)).hom :=
      fun x Y => schemeDerivedPullbackBraided_red2 g (QY.obj x)
        (fun y => schemeDerivedPullbackBraided_him g x y) Y
    exact schemeDerivedPullbackBraided_red1 g B (fun x => h1 x B) A

/-- When derived pullback is strong (its oplax tensor and unit maps are isomorphisms),
its oplax monoidal structure upgrades to a braided monoidal structure, because the
Koszul braiding is preserved by the oplax tensorator. -/
noncomputable def schemeDerivedPullbackBraidedInstance {S' S : Scheme.{u}} (g : S' ⟶ S)
    (hg : schemeDerivedPullbackIsStrong g) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : SymmetricCategory (DerivedCategory S'.Modules) :=
      derived_symmetric_monoidal_tensor S'.sheaf
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := hg.1
    letI : IsIso (Functor.OplaxMonoidal.η L[g]) := hg.2
    letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
    (L[g]).Braided := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : SymmetricCategory (DerivedCategory S'.Modules) :=
    derived_symmetric_monoidal_tensor S'.sheaf
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := hg.1
  letI : IsIso (Functor.OplaxMonoidal.η L[g]) := hg.2
  letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
  refine { toMonoidal := Functor.Monoidal.ofOplaxMonoidal L[g], braided := fun A B => ?_ }
  have h := schemeDerivedPullbackBraided g A B
  have hδμ : Functor.OplaxMonoidal.δ (L[g]) B A ≫
      Functor.LaxMonoidal.μ (L[g]) B A = 𝟙 _ :=
    Functor.Monoidal.δ_μ (L[g]) B A
  have hμδ : Functor.LaxMonoidal.μ (L[g]) A B ≫
      Functor.OplaxMonoidal.δ (L[g]) A B = 𝟙 _ :=
    Functor.Monoidal.μ_δ (L[g]) A B
  calc
    Functor.LaxMonoidal.μ (L[g]) A B ≫ (L[g]).map (β_ A B).hom
        = (Functor.LaxMonoidal.μ (L[g]) A B ≫ (L[g]).map (β_ A B).hom) ≫
            𝟙 _ := by rw [Category.comp_id]
    _ = (Functor.LaxMonoidal.μ (L[g]) A B ≫ (L[g]).map (β_ A B).hom) ≫
          (Functor.OplaxMonoidal.δ (L[g]) B A ≫ Functor.LaxMonoidal.μ (L[g]) B A) := by
            rw [hδμ]
    _ = Functor.LaxMonoidal.μ (L[g]) A B ≫
          ((L[g]).map (β_ A B).hom ≫ Functor.OplaxMonoidal.δ (L[g]) B A) ≫
          Functor.LaxMonoidal.μ (L[g]) B A := by simp only [Category.assoc]
    _ = Functor.LaxMonoidal.μ (L[g]) A B ≫
          (Functor.OplaxMonoidal.δ (L[g]) A B ≫
            (β_ ((L[g]).obj A) ((L[g]).obj B)).hom) ≫
          Functor.LaxMonoidal.μ (L[g]) B A := by
            rw [show (L[g]).map (β_ A B).hom ≫
                  Functor.OplaxMonoidal.δ (L[g]) B A =
                Functor.OplaxMonoidal.δ (L[g]) A B ≫
                  (β_ ((L[g]).obj A) ((L[g]).obj B)).hom from h]
    _ = (Functor.LaxMonoidal.μ (L[g]) A B ≫ Functor.OplaxMonoidal.δ (L[g]) A B) ≫
          (β_ ((L[g]).obj A) ((L[g]).obj B)).hom ≫
          Functor.LaxMonoidal.μ (L[g]) B A := by simp only [Category.assoc]
    _ = (β_ ((L[g]).obj A) ((L[g]).obj B)).hom ≫
          Functor.LaxMonoidal.μ (L[g]) B A := by
            rw [hμδ, Category.id_comp]
