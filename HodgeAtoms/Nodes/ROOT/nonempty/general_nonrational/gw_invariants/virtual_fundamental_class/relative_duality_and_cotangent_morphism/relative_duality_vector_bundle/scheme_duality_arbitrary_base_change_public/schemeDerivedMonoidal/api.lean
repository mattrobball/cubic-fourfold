module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.MorphismsOnASlice

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms


local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))



























/-- Component of the pullback tensor comparison for arbitrary cochain complexes:
if `d` agrees with the oplax pullback comparisons on every tensor summand,
then `d` is an isomorphism. -/
private theorem schemePullbackTensorComponentIso {S' S : Scheme.{u}} (g : S' ⟶ S)
    (K M : CochainComplex S.Modules ℤ) (n : ℤ)
    (d : (Scheme.Modules.pullback g).obj ((HomologicalComplex.tensorObj K M).X n) ⟶
      (HomologicalComplex.tensorObj
        (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((Scheme.Modules.pullback g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)).X n)
    (hd : ∀ (p q : ℤ) (hpq : p + q = n),
      (Scheme.Modules.pullback g).map (HomologicalComplex.ιTensorObj K M p q n hpq) ≫ d =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫
          HomologicalComplex.ιTensorObj
            (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj M) p q n hpq) :
    IsIso d := by
  classical
  let pp : ℤ × ℤ → ℤ := fun ij => ij.1 + ij.2
  let Z : GradedObject (ℤ × ℤ) S.Modules :=
    ((GradedObject.mapBifunctor (MonoidalCategory.curriedTensor S.Modules) ℤ ℤ).obj K.X).obj M.X
  let Z' : GradedObject (ℤ × ℤ) S'.Modules :=
    ((GradedObject.mapBifunctor (MonoidalCategory.curriedTensor S'.Modules) ℤ ℤ).obj
      (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X).obj
      (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).X
  haveI : Z.HasMap pp :=
    inferInstanceAs (HomologicalComplex.HasTensor K M)
  haveI : Z'.HasMap pp :=
    inferInstanceAs (HomologicalComplex.HasTensor
      (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
  haveI : (Scheme.Modules.pullback g).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  have hT : Limits.IsColimit (Z'.cofanMapObj pp n) :=
    Z'.isColimitCofanMapObj pp n
  have hS : Limits.IsColimit (Limits.Cofan.mk
      ((Scheme.Modules.pullback g).obj (Z.mapObj pp n))
      (fun i : pp ⁻¹' {n} => (Scheme.Modules.pullback g).map (Z.ιMapObj pp i.val n i.property))) :=
    Stacks.CategoryTheory.GradedObject.isColimitMapCofanMapObj (Scheme.Modules.pullback g) Z pp n
  let fam : ∀ i : pp ⁻¹' {n}, Z' i.val ⟶
      (Scheme.Modules.pullback g).obj ((HomologicalComplex.tensorObj K M).X n) :=
    fun i => inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X i.val.1) (M.X i.val.2)) ≫
      (Scheme.Modules.pullback g).map
        (HomologicalComplex.ιTensorObj K M i.val.1 i.val.2 n i.property)
  let e : (HomologicalComplex.tensorObj
        (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((Scheme.Modules.pullback g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)).X n ⟶
      (Scheme.Modules.pullback g).obj ((HomologicalComplex.tensorObj K M).X n) :=
    Limits.Cofan.IsColimit.desc hT fam
  have hefac : ∀ i : pp ⁻¹' {n},
      (Z'.cofanMapObj pp n).inj i ≫ e =
        inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X i.val.1) (M.X i.val.2)) ≫
          (Scheme.Modules.pullback g).map
            (HomologicalComplex.ιTensorObj K M i.val.1 i.val.2 n i.property) :=
    fun i => Limits.Cofan.IsColimit.fac hT fam i
  have hed : e ≫ d = 𝟙 ((HomologicalComplex.tensorObj
        (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (((Scheme.Modules.pullback g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)).X n) := by
    refine Limits.Cofan.IsColimit.hom_ext hT _ _ ?_
    rintro ⟨⟨p, q⟩, hpq⟩
    calc (Z'.cofanMapObj pp n).inj ⟨⟨p, q⟩, hpq⟩ ≫ (e ≫ d)
        = ((Z'.cofanMapObj pp n).inj ⟨⟨p, q⟩, hpq⟩ ≫ e) ≫ d :=
          (Category.assoc _ _ _).symm
      _ = (inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫
            (Scheme.Modules.pullback g).map
              (HomologicalComplex.ιTensorObj K M p q n hpq)) ≫ d :=
          congrArg (· ≫ d) (hefac ⟨⟨p, q⟩, hpq⟩)
      _ = inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫
            ((Scheme.Modules.pullback g).map
              (HomologicalComplex.ιTensorObj K M p q n hpq) ≫ d) :=
          Category.assoc _ _ _
      _ = inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫
              HomologicalComplex.ιTensorObj
                (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
                (((Scheme.Modules.pullback g).mapHomologicalComplex
                  (ComplexShape.up ℤ)).obj M) p q n hpq) :=
          congrArg (inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫ ·)
            (hd p q hpq)
      _ = (inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫
            HomologicalComplex.ιTensorObj
              (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (((Scheme.Modules.pullback g).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj M) p q n hpq :=
          (Category.assoc _ _ _).symm
      _ = HomologicalComplex.ιTensorObj
            (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (((Scheme.Modules.pullback g).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj M) p q n hpq := by
          rw [IsIso.inv_hom_id, Category.id_comp]
      _ = (Z'.cofanMapObj pp n).inj ⟨⟨p, q⟩, hpq⟩ ≫
            𝟙 ((HomologicalComplex.tensorObj
              (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (((Scheme.Modules.pullback g).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj M)).X n) :=
          (Category.comp_id ((Z'.cofanMapObj pp n).inj ⟨⟨p, q⟩, hpq⟩)).symm
  have hde : d ≫ e = 𝟙 ((Scheme.Modules.pullback g).obj
      ((HomologicalComplex.tensorObj K M).X n)) := by
    refine Limits.Cofan.IsColimit.hom_ext hS _ _ ?_
    rintro ⟨⟨p, q⟩, hpq⟩
    calc (Limits.Cofan.mk ((Scheme.Modules.pullback g).obj (Z.mapObj pp n))
          (fun i : pp ⁻¹' {n} =>
            (Scheme.Modules.pullback g).map (Z.ιMapObj pp i.val n i.property))).inj
          ⟨⟨p, q⟩, hpq⟩ ≫ (d ≫ e)
        = ((Limits.Cofan.mk ((Scheme.Modules.pullback g).obj (Z.mapObj pp n))
            (fun i : pp ⁻¹' {n} =>
              (Scheme.Modules.pullback g).map (Z.ιMapObj pp i.val n i.property))).inj
            ⟨⟨p, q⟩, hpq⟩ ≫ d) ≫ e :=
          (Category.assoc _ _ _).symm
      _ = (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫
            HomologicalComplex.ιTensorObj
              (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (((Scheme.Modules.pullback g).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj M) p q n hpq) ≫ e :=
          congrArg (· ≫ e) (hd p q hpq)
      _ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫
            (HomologicalComplex.ιTensorObj
              (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (((Scheme.Modules.pullback g).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj M) p q n hpq ≫ e) :=
          Category.assoc _ _ _
      _ = Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫
            (inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q)) ≫
              (Scheme.Modules.pullback g).map
                (HomologicalComplex.ιTensorObj K M p q n hpq)) :=
          congrArg (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫ ·)
            (hefac ⟨⟨p, q⟩, hpq⟩)
      _ = (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q) ≫
            inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.X p) (M.X q))) ≫
            (Scheme.Modules.pullback g).map
              (HomologicalComplex.ιTensorObj K M p q n hpq) :=
          (Category.assoc _ _ _).symm
      _ = (Scheme.Modules.pullback g).map
            (HomologicalComplex.ιTensorObj K M p q n hpq) := by
          rw [IsIso.hom_inv_id, Category.id_comp]
      _ = (Limits.Cofan.mk ((Scheme.Modules.pullback g).obj (Z.mapObj pp n))
            (fun i : pp ⁻¹' {n} =>
              (Scheme.Modules.pullback g).map (Z.ιMapObj pp i.val n i.property))).inj
            ⟨⟨p, q⟩, hpq⟩ ≫ 𝟙 _ :=
          (Category.comp_id _).symm
  exact ⟨e, hde, hed⟩

/- The tensor and unit comparisons are separate localization steps. -/
private theorem schemeDerivedPullbackTensorMapIsIso {S' S : Scheme.{u}} (g : S' ⟶ S) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := by
  classical
  let AY := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf S'.sheaf)
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let Ld := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure S.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure S'.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData S.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData S'.sheaf).monoidal
  let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory AY :=
    (SchemeFlatCochain.localizationData S.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory AX :=
    (SchemeFlatCochain.localizationData S'.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
  letI : Ld.OplaxMonoidal := (schemeDerivedPullbackOplaxMonoidal g).choose
  obtain ⟨h, g0, hδ, hη, hc, hcompat, hunit⟩ :=
    (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G : CY.FullSubcategory ⥤ CX.FullSubcategory := CX.lift (CY.ι ⋙ P) h
  letI : G.OplaxMonoidal := g0
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  have hδG : ∀ K M : CY.FullSubcategory, IsIso (Functor.OplaxMonoidal.δ G K M) := by
    intro K M
    haveI : ∀ n : ℤ, IsIso ((Functor.OplaxMonoidal.δ G K M).hom.f n) := by
      intro n
      exact schemePullbackTensorComponentIso g K.obj M.obj n
        ((Functor.OplaxMonoidal.δ G K M).hom.f n)
        (fun p q hpq => hδ K M p q n hpq)
    exact (ObjectProperty.isIso_hom_iff _).mp
      (HomologicalComplex.Hom.isIso_of_components _)
  have hδGQX : ∀ K M : CY.FullSubcategory, IsIso (Functor.OplaxMonoidal.δ (G ⋙ QX) K M) := by
    intro K M
    haveI := hδG K M
    rw [Functor.OplaxMonoidal.comp_δ]
    infer_instance
  have hδQYLd : ∀ K M : CY.FullSubcategory,
      IsIso (Functor.OplaxMonoidal.δ (QY ⋙ Ld) K M) := by
    intro K M
    haveI : IsIso (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)) := hc K
    haveI : IsIso (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj) ≫
        a.app M.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)) := hc M
    haveI : IsIso (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app (K ⊗ M).obj) ≫
        a.app (K ⊗ M).obj ≫
        (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj (K ⊗ M).obj)) := hc (K ⊗ M)
    haveI := hδGQX K M
    haveI : IsIso (Functor.OplaxMonoidal.δ (QY ⋙ Ld) K M ≫
        ((Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
          a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)) ⊗ₘ
        (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj) ≫
          a.app M.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)))) := by
      rw [hcompat K M]
      infer_instance
    exact IsIso.of_isIso_comp_right (Functor.OplaxMonoidal.δ (QY ⋙ Ld) K M)
      ((Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app K.obj) ≫
        a.app K.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj K.obj)) ⊗ₘ
      (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app M.obj) ≫
        a.app M.obj ≫ (DerivedCategory.quotientCompQhIso AX).inv.app (P.obj M.obj)))
  have hδLdQY : ∀ K M : CY.FullSubcategory,
      IsIso (Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M)) := by
    intro K M
    haveI := hδQYLd K M
    rw [Functor.OplaxMonoidal.comp_δ] at this
    exact IsIso.of_isIso_comp_left (Ld.map (Functor.OplaxMonoidal.δ QY K M))
      (Functor.OplaxMonoidal.δ Ld (QY.obj K) (QY.obj M))
  have key : ∀ A B : DerivedCategory AY, IsIso (Functor.OplaxMonoidal.δ Ld A B) := by
    intro A B
    haveI : QY.IsLocalization (SchemeFlatCochain.localizationData S.sheaf).weakEquivalences :=
      (SchemeFlatCochain.localizationData S.sheaf).isLocalization
    haveI : QY.EssSurj :=
      Localization.essSurj QY (SchemeFlatCochain.localizationData S.sheaf).weakEquivalences
    let eA := QY.objObjPreimageIso A
    let eB := QY.objObjPreimageIso B
    haveI := hδLdQY (QY.objPreimage A) (QY.objPreimage B)
    have hnat : Ld.map (eA.hom ⊗ₘ eB.hom) ≫ Functor.OplaxMonoidal.δ Ld A B =
        Functor.OplaxMonoidal.δ Ld (QY.obj (QY.objPreimage A)) (QY.obj (QY.objPreimage B)) ≫
          (Ld.map eA.hom ⊗ₘ Ld.map eB.hom) :=
      (Functor.OplaxMonoidal.δ_natural Ld eA.hom eB.hom).symm
    haveI : IsIso (Ld.map (eA.hom ⊗ₘ eB.hom) ≫ Functor.OplaxMonoidal.δ Ld A B) := by
      rw [hnat]
      infer_instance
    exact IsIso.of_isIso_comp_left (Ld.map (eA.hom ⊗ₘ eB.hom))
      (Functor.OplaxMonoidal.δ Ld A B)
  exact key

private theorem schemeDerivedPullbackUnitMapIsIso {S' S : Scheme.{u}} (g : S' ⟶ S) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    IsIso (Functor.OplaxMonoidal.η L[g]) := by
  classical
  let AY := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf S'.sheaf)
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let Ld := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure S.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure S'.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData S.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData S'.sheaf).monoidal
  let CY := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory AY :=
    (SchemeFlatCochain.localizationData S.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory AX :=
    (SchemeFlatCochain.localizationData S'.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal S'.sheaf
  letI : Ld.OplaxMonoidal := (schemeDerivedPullbackOplaxMonoidal g).choose
  obtain ⟨h, g0, hδ, hη, hc, hcompat, hunit⟩ :=
    (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G : CY.FullSubcategory ⥤ CX.FullSubcategory := CX.lift (CY.ι ⋙ P) h
  letI : G.OplaxMonoidal := g0
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  have hηG0 : IsIso ((Functor.OplaxMonoidal.η G).hom.f 0) := by
    have hcomp : IsIso ((Functor.OplaxMonoidal.η G).hom.f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom) := by
      rw [hη]
      have hηF : IsIso (Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)) :=
        inferInstance
      have hcomp' : IsIso ((Scheme.Modules.pullback g).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ S.Modules)).hom ≫
            Functor.OplaxMonoidal.η (Scheme.Modules.pullback g)) := by
        haveI := hηF
        infer_instance
      exact hcomp'
    haveI := hcomp
    exact IsIso.of_isIso_comp_right ((Functor.OplaxMonoidal.η G).hom.f 0)
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ AX)).hom
  have hzero : ∀ i : ℤ, i ≠ 0 → IsIso ((Functor.OplaxMonoidal.η G).hom.f i) := by
    intro i hi
    have hs : Limits.IsZero (((G.obj (𝟙_ CY.FullSubcategory)).obj).X i) := by
      have hz : Limits.IsZero ((HomologicalComplex.tensorUnit AY (ComplexShape.up ℤ)).X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ AY) i hi
      exact (Scheme.Modules.pullback g).map_isZero hz
    have ht : Limits.IsZero (((𝟙_ CX.FullSubcategory).obj).X i) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ AX) i hi
    have hfeq : (Functor.OplaxMonoidal.η G).hom.f i =
        (hs.isoZero.trans ht.isoZero.symm).hom :=
      hs.eq_of_src _ _
    rw [hfeq]
    infer_instance
  haveI : ∀ i : ℤ, IsIso ((Functor.OplaxMonoidal.η G).hom.f i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact hηG0
    · exact hzero i hi
  have hηG : IsIso (Functor.OplaxMonoidal.η G) :=
    (ObjectProperty.isIso_hom_iff _).mp
      (HomologicalComplex.Hom.isIso_of_components _)
  have hηGQX : IsIso (Functor.OplaxMonoidal.η (G ⋙ QX)) := by
    haveI := hηG
    rw [Functor.OplaxMonoidal.comp_η]
    infer_instance
  have hηQYL : IsIso (Functor.OplaxMonoidal.η (QY ⋙ Ld)) := by
    haveI := hc (𝟙_ CY.FullSubcategory)
    haveI := hηGQX
    rw [hunit]
    infer_instance
  have hηL : IsIso (Functor.OplaxMonoidal.η Ld) := by
    haveI := hηQYL
    rw [Functor.OplaxMonoidal.comp_η] at this
    exact IsIso.of_isIso_comp_left (Ld.map (Functor.OplaxMonoidal.η QY))
      (Functor.OplaxMonoidal.η Ld)
  exact hηL

/-- The induced oplax monoidal structure on derived scheme pullback is strong. -/
@[blueprint "HodgeAtoms.schemeDerivedPullbackIsStrong"]
theorem schemeDerivedPullback_isStrong {S' S : Scheme.{u}} (g : S' ⟶ S) :
    schemeDerivedPullbackIsStrong g := by
  unfold schemeDerivedPullbackIsStrong
  exact ⟨schemeDerivedPullbackTensorMapIsIso g, schemeDerivedPullbackUnitMapIsIso g⟩










/-- The comparison with the dual after base change is natural in isomorphic
vertical comparison maps forming a commutative square. -/
theorem schemeDualityBaseChangeRight_naturality {S' S : Scheme.{0}} (g : S' ⟶ S)
    {P Q : DerivedCategory S.Modules} {P' Q' : DerivedCategory S'.Modules}
    (u : P ⟶ Q) (u' : P' ⟶ Q')
    (bP : L[g].obj P ⟶ P') (bQ : L[g].obj Q ⟶ Q')
    (e : L[g].map u ≫ bQ = bP ≫ u')
    (hbP : IsIso bP) (hbQ : IsIso bQ) (hg : schemeDerivedPullbackIsStrong g) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    L[g].map ((MonoidalClosed.pre u).app (derivedStructureSheaf S)) ≫
        schemeDualityBaseChangeRight g bP hbP hg =
      schemeDualityBaseChangeRight g bQ hbQ hg ≫
        (MonoidalClosed.pre u').app (derivedStructureSheaf S') := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := hg.1
  letI : IsIso (Functor.OplaxMonoidal.η L[g]) := hg.2
  letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
  have einv : inv bP ≫ L[g].map u = u' ≫ inv bQ := by
    rw [← cancel_mono bQ, Category.assoc, e, IsIso.inv_hom_id_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hpre : (MonoidalClosed.pre (L[g].map u)).app (derivedStructureSheaf S') ≫
        (MonoidalClosed.internalHom.map (inv bP).op).app (derivedStructureSheaf S') =
      (MonoidalClosed.internalHom.map (inv bQ).op).app (derivedStructureSheaf S') ≫
        (MonoidalClosed.pre u').app (derivedStructureSheaf S') := by
    have k := congrArg (fun t : P' ⟶ L[g].obj Q =>
      (MonoidalClosed.internalHom.map t.op).app (derivedStructureSheaf S')) einv
    simp only [op_comp, Functor.map_comp, NatTrans.comp_app] at k
    exact k
  have hdual : L[g].map ((MonoidalClosed.pre u).app (derivedStructureSheaf S)) ≫
      schemeDerivedPullbackDualComparison g P hg.1 hg.2 =
        schemeDerivedPullbackDualComparison g Q hg.1 hg.2 ≫
          (MonoidalClosed.pre (L[g].map u)).app (derivedStructureSheaf S') := by
    unfold schemeDerivedPullbackDualComparison
    rw [monoidalInternalDualComparison_eq, monoidalInternalDualComparison_eq]
    simp only [Category.assoc]
    rw [← Category.assoc, ← Functor.map_comp,
      ← (MonoidalClosed.pre u).naturality (schemeDerivedTensorUnitIso S).inv,
      Functor.map_comp, Category.assoc,
      Functor.map_pre_app_comp_ihomComparison_app_assoc,
      (MonoidalClosed.pre (L[g].map u)).naturality (schemeDerivedTensorUnitIso S').hom,
      (MonoidalClosed.pre (L[g].map u)).naturality_assoc]
  let tP := (MonoidalClosed.internalHom.map (inv bP).op).app (derivedStructureSheaf S')
  let tQ := (MonoidalClosed.internalHom.map (inv bQ).op).app (derivedStructureSheaf S')
  let cQ := schemeDerivedPullbackDualComparison g Q hg.1 hg.2
  exact ((reassoc_of% hdual) tP).trans
    ((congrArg (fun k => cQ ≫ k) hpre).trans
      (Category.assoc cQ tQ ((MonoidalClosed.pre u').app (derivedStructureSheaf S'))).symm)

end HodgeAtoms
