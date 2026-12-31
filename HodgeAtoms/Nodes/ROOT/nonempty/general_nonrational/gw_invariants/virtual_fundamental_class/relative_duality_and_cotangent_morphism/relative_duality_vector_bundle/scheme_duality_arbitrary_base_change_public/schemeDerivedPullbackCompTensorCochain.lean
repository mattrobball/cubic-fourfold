module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.GradedObject.Bifunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
import StacksFrontier.CategoryTheory.Sites.Cohomology.TensorComplex.MorphismsOnASlice

public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 512

/-- At the cochain level, the tensorator of the lifted flat-term K-flat pullbacks is
compatible with the composition isomorphism for a composite of scheme morphisms. -/
theorem schemeDerivedPullbackComp_tensor_cochain {S'' S' S : Scheme.{u}}
    (h : S'' ⟶ S') (g : S' ⟶ S)
    (K M : (SchemeFlatCochain.sourceData S.sheaf).flatKFlat.FullSubcategory) :
    let CS := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
    let CS' := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
    let CS'' := (SchemeFlatCochain.sourceData S''.sheaf).flatKFlat
    let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
    let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
    let AZ := SheafOfModules.{u} (ringCatSheaf S''.sheaf)
    let Pg : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
      (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
    let Ph : CochainComplex AX ℤ ⥤ CochainComplex AZ ℤ :=
      (Scheme.Modules.pullback h).mapHomologicalComplex (ComplexShape.up ℤ)
    let Phg : CochainComplex AY ℤ ⥤ CochainComplex AZ ℤ :=
      (Scheme.Modules.pullback (h ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ)
    let compIso := Functor.mapHomologicalComplexCompIso
      (Scheme.Modules.pullbackComp h g) (ComplexShape.up ℤ)
    letI : MonoidalCategory (CochainComplex AY ℤ) :=
      (SchemeFlatCochain.sourceData S.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AX ℤ) :=
      (SchemeFlatCochain.sourceData S'.sheaf).monoidal
    letI : MonoidalCategory (CochainComplex AZ ℤ) :=
      (SchemeFlatCochain.sourceData S''.sheaf).monoidal
    letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive S.sheaf
    letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive S'.sheaf
    letI : MonoidalPreadditive AZ := TauCeti.SheafOfModules.monoidalPreadditive S''.sheaf
    letI : (MonoidalCategory.curriedTensor AY).Additive := inferInstance
    letI : (MonoidalCategory.curriedTensor AX).Additive := inferInstance
    letI : (MonoidalCategory.curriedTensor AZ).Additive := inferInstance
    letI : ∀ A : AY, ((MonoidalCategory.curriedTensor AY).obj A).Additive := fun _ => inferInstance
    letI : ∀ A : AX, ((MonoidalCategory.curriedTensor AX).obj A).Additive := fun _ => inferInstance
    letI : ∀ A : AZ, ((MonoidalCategory.curriedTensor AZ).obj A).Additive := fun _ => inferInstance
    letI : CS.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
    letI : CS'.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
    letI : CS''.IsMonoidal := flat_kflat_monoidal_closure S''.sheaf
    letI : (Scheme.Modules.pullback g).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
    letI : (Scheme.Modules.pullback h).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal h
    letI : (Scheme.Modules.pullback (h ≫ g)).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal (h ≫ g)
    ∀ (hg : ∀ A : CS.FullSubcategory, CS' (Pg.obj A.obj))
      (hh : ∀ A : CS'.FullSubcategory, CS'' (Ph.obj A.obj))
      (hhg : ∀ A : CS.FullSubcategory, CS'' (Phg.obj A.obj))
      (gg : (CS'.lift (CS.ι ⋙ Pg) hg).OplaxMonoidal)
      (gh : (CS''.lift (CS'.ι ⋙ Ph) hh).OplaxMonoidal)
      (ghg : (CS''.lift (CS.ι ⋙ Phg) hhg).OplaxMonoidal),
      let Gg := CS'.lift (CS.ι ⋙ Pg) hg
      let Gh := CS''.lift (CS'.ι ⋙ Ph) hh
      let Ghg := CS''.lift (CS.ι ⋙ Phg) hhg
      letI : Gg.OplaxMonoidal := gg
      letI : Gh.OplaxMonoidal := gh
      letI : Ghg.OplaxMonoidal := ghg
      (∀ (K M : CS.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        (Scheme.Modules.pullback g).map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ Gg K M).hom.f n =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) →
      (∀ (K M : CS'.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        (Scheme.Modules.pullback h).map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ Gh K M).hom.f n =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Gh.obj K).obj (Gh.obj M).obj p q n hpq) →
      (∀ (K M : CS.FullSubcategory) (p q n : ℤ) (hpq : p + q = n),
        (Scheme.Modules.pullback (h ≫ g)).map (HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq) ≫
            (Functor.OplaxMonoidal.δ Ghg K M).hom.f n =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (h ≫ g)) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Ghg.obj K).obj (Ghg.obj M).obj p q n hpq) →
      Ph.map (Functor.OplaxMonoidal.δ Gg K M).hom ≫
          (Functor.OplaxMonoidal.δ Gh (Gg.obj K) (Gg.obj M)).hom ≫
          HomologicalComplex.tensorHom (compIso.hom.app K.obj) (compIso.hom.app M.obj) =
        compIso.hom.app (HomologicalComplex.tensorObj K.obj M.obj) ≫
          (Functor.OplaxMonoidal.δ Ghg K M).hom := by
  classical
  dsimp only
  intro hg hh hhg gg gh ghg hδg hδh hδhg
  let CS := (SchemeFlatCochain.sourceData S.sheaf).flatKFlat
  let CS' := (SchemeFlatCochain.sourceData S'.sheaf).flatKFlat
  let CS'' := (SchemeFlatCochain.sourceData S''.sheaf).flatKFlat
  let AY := SheafOfModules.{u} (ringCatSheaf S.sheaf)
  let AX := SheafOfModules.{u} (ringCatSheaf S'.sheaf)
  let AZ := SheafOfModules.{u} (ringCatSheaf S''.sheaf)
  let Pg : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let Ph : CochainComplex AX ℤ ⥤ CochainComplex AZ ℤ :=
    (Scheme.Modules.pullback h).mapHomologicalComplex (ComplexShape.up ℤ)
  let Phg : CochainComplex AY ℤ ⥤ CochainComplex AZ ℤ :=
    (Scheme.Modules.pullback (h ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ)
  let compIso := Functor.mapHomologicalComplexCompIso
    (Scheme.Modules.pullbackComp h g) (ComplexShape.up ℤ)
  letI : MonoidalCategory (CochainComplex AY ℤ) :=
    (SchemeFlatCochain.sourceData S.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) :=
    (SchemeFlatCochain.sourceData S'.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AZ ℤ) :=
    (SchemeFlatCochain.sourceData S''.sheaf).monoidal
  letI : MonoidalPreadditive AY := TauCeti.SheafOfModules.monoidalPreadditive S.sheaf
  letI : MonoidalPreadditive AX := TauCeti.SheafOfModules.monoidalPreadditive S'.sheaf
  letI : MonoidalPreadditive AZ := TauCeti.SheafOfModules.monoidalPreadditive S''.sheaf
  letI : (MonoidalCategory.curriedTensor AY).Additive := inferInstance
  letI : (MonoidalCategory.curriedTensor AX).Additive := inferInstance
  letI : (MonoidalCategory.curriedTensor AZ).Additive := inferInstance
  letI : ∀ A : AY, ((MonoidalCategory.curriedTensor AY).obj A).Additive := fun _ => inferInstance
  letI : ∀ A : AX, ((MonoidalCategory.curriedTensor AX).obj A).Additive := fun _ => inferInstance
  letI : ∀ A : AZ, ((MonoidalCategory.curriedTensor AZ).obj A).Additive := fun _ => inferInstance
  letI : CS.IsMonoidal := flat_kflat_monoidal_closure S.sheaf
  letI : CS'.IsMonoidal := flat_kflat_monoidal_closure S'.sheaf
  letI : CS''.IsMonoidal := flat_kflat_monoidal_closure S''.sheaf
  letI : (Scheme.Modules.pullback g).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  letI : (Scheme.Modules.pullback h).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal h
  letI : (Scheme.Modules.pullback (h ≫ g)).OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal (h ≫ g)
  let Gg := CS'.lift (CS.ι ⋙ Pg) hg
  let Gh := CS''.lift (CS'.ι ⋙ Ph) hh
  let Ghg := CS''.lift (CS.ι ⋙ Phg) hhg
  letI : Gg.OplaxMonoidal := gg
  letI : Gh.OplaxMonoidal := gh
  letI : Ghg.OplaxMonoidal := ghg
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplexCompIso_hom_app_f]
  let pp : ℤ × ℤ → ℤ := fun ij => ij.1 + ij.2
  let Z : GradedObject (ℤ × ℤ) AY :=
    ((GradedObject.mapBifunctor (MonoidalCategory.curriedTensor AY) ℤ ℤ).obj
      K.obj.X).obj M.obj.X
  haveI : Z.HasMap pp :=
    inferInstanceAs (HomologicalComplex.HasTensor K.obj M.obj)
  haveI : (Scheme.Modules.pullback g).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction g).isLeftAdjoint
  haveI : (Scheme.Modules.pullback h).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction h).isLeftAdjoint
  haveI : ((Scheme.Modules.pullback g) ⋙ (Scheme.Modules.pullback h)).IsLeftAdjoint := inferInstance
  apply Stacks.CategoryTheory.GradedObject.mapObj_ext_of_preserves
    (G := (Scheme.Modules.pullback g) ⋙ (Scheme.Modules.pullback h)) (Z := Z) (p := pp) (j := n)
  rintro ⟨p, q⟩ hpq
  let iota := HomologicalComplex.ιTensorObj K.obj M.obj p q n hpq
  let c := Scheme.Modules.pullbackComp h g
  let δg := (Functor.OplaxMonoidal.δ Gg K M).hom
  let δh := (Functor.OplaxMonoidal.δ Gh (Gg.obj K) (Gg.obj M)).hom
  let δhg := (Functor.OplaxMonoidal.δ Ghg K M).hom
  let cK := compIso.hom.app K.obj
  let cM := compIso.hom.app M.obj
  let cT := compIso.hom.app (HomologicalComplex.tensorObj K.obj M.obj)
  have hιmap : ((Scheme.Modules.pullback g) ⋙ (Scheme.Modules.pullback h)).map (Z.ιMapObj pp (p, q) n hpq) =
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) := rfl
  have hδg' := hδg K M p q n hpq
  have hδh' := hδh (Gg.obj K) (Gg.obj M) p q n hpq
  have hδhg' := hδhg K M p q n hpq
  have hlhs :
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫ (Scheme.Modules.pullback h).map (δg.f n) ≫ δh.f n ≫
          (HomologicalComplex.tensorHom cK cM).f n =
      (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
        (c.hom.app (K.obj.X p) ⊗ₘ c.hom.app (M.obj.X q)) ≫
        HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := by
    have hstep1 :
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫ (Scheme.Modules.pullback h).map (δg.f n) =
          (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota ≫ δg.f n) := ((Scheme.Modules.pullback h).map_comp _ _).symm
    have hstep2 :
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota ≫ δg.f n) ≫ δh.f n ≫
            (HomologicalComplex.tensorHom cK cM).f n =
          (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q) ≫
              HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ≫
            δh.f n ≫ (HomologicalComplex.tensorHom cK cM).f n := by
      rw [hδg']
    have hstep3 :
        (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q) ≫
              HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ≫
            δh.f n ≫ (HomologicalComplex.tensorHom cK cM).f n =
          (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            (Scheme.Modules.pullback h).map (HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ≫
            δh.f n ≫ (HomologicalComplex.tensorHom cK cM).f n := by
      rw [(Scheme.Modules.pullback h).map_comp, Category.assoc]
    have hstep4 :
        (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            (Scheme.Modules.pullback h).map (HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ≫
            δh.f n ≫ (HomologicalComplex.tensorHom cK cM).f n =
          (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            HomologicalComplex.ιTensorObj ((Pg ⋙ Ph).obj K.obj) ((Pg ⋙ Ph).obj M.obj)
              p q n hpq ≫
            (HomologicalComplex.tensorHom cK cM).f n := by
      rw [← Category.assoc ((Scheme.Modules.pullback h).map
            (HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq))
            (δh.f n), hδh']
      rfl
    have hstep5 :
        (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            HomologicalComplex.ιTensorObj ((Pg ⋙ Ph).obj K.obj) ((Pg ⋙ Ph).obj M.obj)
              p q n hpq ≫
            (HomologicalComplex.tensorHom cK cM).f n =
          (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            (cK.f p ⊗ₘ cM.f q) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := by
      exact congrArg (fun φ =>
        (Scheme.Modules.pullback h).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h)
          (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫ φ)
        (HomologicalComplex.ι_tensorHom (K₁ := (Pg ⋙ Ph).obj K.obj)
          (K₂ := (Pg ⋙ Ph).obj M.obj) (L₁ := Phg.obj K.obj) (L₂ := Phg.obj M.obj)
          cK cM p q n hpq)
    have hstep6 :
        cK.f p = c.hom.app (K.obj.X p) :=
      Functor.mapHomologicalComplexCompIso_hom_app_f
        (Scheme.Modules.pullbackComp h g) (ComplexShape.up ℤ) K.obj p
    have hstep7 :
        cM.f q = c.hom.app (M.obj.X q) :=
      Functor.mapHomologicalComplexCompIso_hom_app_f
        (Scheme.Modules.pullbackComp h g) (ComplexShape.up ℤ) M.obj q
    calc
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫ (Scheme.Modules.pullback h).map (δg.f n) ≫ δh.f n ≫
          (HomologicalComplex.tensorHom cK cM).f n
        = (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota ≫ δg.f n) ≫ δh.f n ≫
            (HomologicalComplex.tensorHom cK cM).f n := by
          rw [← Category.assoc ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota))
            ((Scheme.Modules.pullback h).map (δg.f n)), hstep1]
      _ = (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q) ≫
              HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ≫
            δh.f n ≫ (HomologicalComplex.tensorHom cK cM).f n := hstep2
      _ = (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            (Scheme.Modules.pullback h).map (HomologicalComplex.ιTensorObj (Gg.obj K).obj (Gg.obj M).obj p q n hpq) ≫
            δh.f n ≫ (HomologicalComplex.tensorHom cK cM).f n := hstep3
      _ = (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            HomologicalComplex.ιTensorObj ((Pg ⋙ Ph).obj K.obj) ((Pg ⋙ Ph).obj M.obj)
              p q n hpq ≫
            (HomologicalComplex.tensorHom cK cM).f n := hstep4
      _ = (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            (cK.f p ⊗ₘ cM.f q) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := hstep5
      _ = (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            (c.hom.app (K.obj.X p) ⊗ₘ c.hom.app (M.obj.X q)) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := by
          rw [hstep6, hstep7]
  have hrhs :
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫
          c.hom.app ((HomologicalComplex.tensorObj K.obj M.obj).X n) ≫ δhg.f n =
      (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
        (c.hom.app (K.obj.X p) ⊗ₘ c.hom.app (M.obj.X q)) ≫
        HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := by
    have hnat := c.hom.naturality iota
    have hstep1 :
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫ c.hom.app ((HomologicalComplex.tensorObj K.obj M.obj).X n) =
          c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫ (Scheme.Modules.pullback (h ≫ g)).map iota := by
      rw [show (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) = ((Scheme.Modules.pullback g) ⋙ (Scheme.Modules.pullback h)).map iota from rfl]
      exact hnat
    have hstep2 :
        c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫ (Scheme.Modules.pullback (h ≫ g)).map iota ≫ δhg.f n =
          c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (h ≫ g)) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := by
      rw [hδhg']
      rfl
    have hpcd := Scheme.Modules.pullback_comp_δ h g (K.obj.X p) (M.obj.X q)
    have hstep3 :
        c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (h ≫ g)) (K.obj.X p) (M.obj.X q) =
          (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            (c.hom.app (K.obj.X p) ⊗ₘ c.hom.app (M.obj.X q)) := by
      rw [hpcd]
      simp only [Category.assoc]
      rw [← Category.assoc (c.hom.app (K.obj.X p ⊗ M.obj.X q))
        (c.inv.app (K.obj.X p ⊗ M.obj.X q)),
        Iso.hom_inv_id_app, Category.id_comp]
      rfl
    calc
      (Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫
          c.hom.app ((HomologicalComplex.tensorObj K.obj M.obj).X n) ≫ δhg.f n
        = ((Scheme.Modules.pullback h).map ((Scheme.Modules.pullback g).map iota) ≫
            c.hom.app ((HomologicalComplex.tensorObj K.obj M.obj).X n)) ≫ δhg.f n :=
          (Category.assoc _ _ _).symm
      _ = (c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫ (Scheme.Modules.pullback (h ≫ g)).map iota) ≫ δhg.f n := by rw [hstep1]
      _ = c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫ (Scheme.Modules.pullback (h ≫ g)).map iota ≫ δhg.f n :=
            Category.assoc _ _ _
      _ = c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (h ≫ g)) (K.obj.X p) (M.obj.X q) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq :=
            hstep2
      _ = (c.hom.app (K.obj.X p ⊗ M.obj.X q) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (h ≫ g)) (K.obj.X p) (M.obj.X q)) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq :=
            (Category.assoc _ _ _).symm
      _ = ((Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            (c.hom.app (K.obj.X p) ⊗ₘ c.hom.app (M.obj.X q))) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq := by
          rw [hstep3]
      _ = (Scheme.Modules.pullback h).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (K.obj.X p) (M.obj.X q)) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h) (((Gg.obj K).obj).X p) (((Gg.obj M).obj).X q) ≫
            (c.hom.app (K.obj.X p) ⊗ₘ c.hom.app (M.obj.X q)) ≫
            HomologicalComplex.ιTensorObj (Phg.obj K.obj) (Phg.obj M.obj) p q n hpq :=
          Category.assoc _ _ _
  rw [hιmap]
  exact hlhs.trans hrhs.symm

end HodgeAtoms
