module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.Algebra.Homology.Monoidal
public import HodgeAtoms.Nodes.def.SchemeModulePullbackDerivation
import HodgeAtoms.Nodes.def.SchemeModulePullbackFlatTerms
import HodgeAtoms.Nodes.def.SchemeModulePullbackKFlatTerms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_pullback_flat_resolution_oplax
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_oplax_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace SchemeFlatCochain






end SchemeFlatCochain

set_option cleanup.letToHave false in
/-- The oplax-monoidal structure on derived scheme-module pullback comes from
the ordinary structure maps on flat-term K-flat resolutions via the derived counit. -/
@[blueprint "scheme_derived_pullback_oplax_monoidal"]
theorem schemeDerivedPullbackOplaxMonoidal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
    let F : AY ⥤ AX := Scheme.Modules.pullback f
    let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
    let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
    letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
      (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
    let L := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
    let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
    letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
    letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
    letI : MonoidalCategory (CochainComplex AY ℤ) := (SchemeFlatCochain.sourceData Y.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) := (SchemeFlatCochain.sourceData X.sheaf).monoidal
    let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
    let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
    letI : CY.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
    letI : CX.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
    let QY : CY.FullSubcategory ⥤ DerivedCategory AY := (SchemeFlatCochain.localizationData Y.sheaf).functor
    let QX : CX.FullSubcategory ⥤ DerivedCategory AX := (SchemeFlatCochain.localizationData X.sheaf).functor
    letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
    letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
    ∃ (m : L.OplaxMonoidal) (h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj)),
      let G := CX.lift (CY.ι ⋙ P) h
      ∃ g : G.OplaxMonoidal,
        letI := g
        letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal f
        letI := m
        let c := fun K : CY.FullSubcategory =>
          L.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
            a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)
        (∀ (K M : CY.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
          F.map (ιTensorObj K.obj M.obj p q n hpq) ≫
              (Functor.OplaxMonoidal.δ G K M).hom.f n =
            Functor.OplaxMonoidal.δ F (K.obj.X p) (M.obj.X q) ≫
              ιTensorObj (G.obj K).obj (G.obj M).obj p q n hpq) ∧
        ((Functor.OplaxMonoidal.η G).hom.f 0 ≫
            (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom =
          F.map
              (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AY)).hom ≫
            Functor.OplaxMonoidal.η F) ∧
        (∀ K : CY.FullSubcategory, IsIso (c K)) ∧
        (∀ K M : CY.FullSubcategory,
          Functor.OplaxMonoidal.δ (QY ⋙ L) K M ≫ (c K ⊗ₘ c M) =
            c (K ⊗ M) ≫ Functor.OplaxMonoidal.δ (G ⋙ QX) K M) ∧
    (Functor.OplaxMonoidal.η (QY ⋙ L) =
      c (𝟙_ CY.FullSubcategory) ≫ Functor.OplaxMonoidal.η (G ⋙ QX)) := by
  classical
  let AY := SheafOfModules.{u} (ringCatSheaf Y.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf X.sheaf)
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure Y.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure X.sheaf
  let F : AY ⥤ AX := Scheme.Modules.pullback f
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData Y.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData X.sheaf).monoidal
  let CY := (SchemeFlatCochain.sourceData Y.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData X.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure Y.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure X.sheaf
  have h : ∀ K : CY.FullSubcategory, CX (P.obj K.obj) := by
    intro K
    rcases K.property with ⟨hK, hterms⟩
    constructor
    · exact AlgebraicGeometry.Scheme.Modules.schemeModulePullbackKFlatTerms
        f K.obj hterms hK
    · intro n
      exact AlgebraicGeometry.Scheme.Modules.schemeModulePullbackFlatTerms
        f (K.obj.X n) (hterms n)
  rcases schemePullbackFlatResolutionOplax f CY CX h with ⟨g, htensor, hunit⟩
  have hcomp := schemeDerivedPullbackCounitIso f CY (fun K => K.property)
  let QY : CY.FullSubcategory ⥤ DerivedCategory AY :=
    (SchemeFlatCochain.localizationData Y.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory AX :=
    (SchemeFlatCochain.localizationData X.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
  let QY₀ := CY.ι ⋙ HomotopyCategory.quotient AY (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh
  let QX₀ := CX.ι ⋙ HomotopyCategory.quotient AX (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh
  have eY : QY ≅ QY₀ := Iso.refl _
  have eX : QX ≅ QX₀ := Iso.refl _
  letI : QY₀.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal Y.sheaf
  letI : QX₀.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal X.sheaf
  letI : QY₀.IsLocalization
      ((HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)).inverseImage CY.ι) :=
    (SchemeFlatCochain.localizationData Y.sheaf).isLocalization
  obtain ⟨m, hmonTensor, hmonUnit⟩ :=
    schemeDerivedPullbackOplaxDescent f CY CX h g htensor hunit hcomp
  exact ⟨m, h, g, htensor, hunit, hcomp, hmonTensor, hmonUnit⟩

end HodgeAtoms
