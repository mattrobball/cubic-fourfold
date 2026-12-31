module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.nu
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_site_topology_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.section_comparison
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftInjective
public import Mathlib.CategoryTheory.Sites.Over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open MonoidalCategory

namespace HodgeAtoms.Stack

/-- The sheaf of sections of a quasi-coherent sheaf on the big fppf site of a scheme.
This is an abbreviation so that its underlying presheaf is definitionally the big presheaf of
sections. -/
noncomputable abbrev csaSec (W : Scheme.{0}) (G : QuasicoherentSheaf W) :
    Sheaf (Scheme.fppfTopology.over W) AddCommGrpCat.{0} :=
  letI := G.property
  ⟨(Scheme.Modules.bigPresheaf G.obj).presheaf,
    Scheme.Modules.isSheaf_bigPresheaf_of_le G.obj Scheme.fppfTopology_le_fpqcTopology⟩

/-- The morphism of sections sheaves induced by a morphism of quasi-coherent sheaves.
This is an abbreviation so that its underlying presheaf map is definitionally the big presheaf
map. -/
noncomputable abbrev csaSecMap (W : Scheme.{0}) {G₀ G₁ : QuasicoherentSheaf W} (d : G₀ ⟶ G₁) :
    csaSec W G₀ ⟶ csaSec W G₁ :=
  ObjectProperty.homMk
    ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf W).obj).map
      ((Scheme.bigPresheafFunctor W).map d.hom))

/-- The sections of the induced map are the sections of the big presheaf functor applied to
the morphism. -/
theorem csaSecMap_hom_app (W : Scheme.{0}) {G₀ G₁ : QuasicoherentSheaf W} (d : G₀ ⟶ G₁)
    (T : (Over W)ᵒᵖ) (s : (csaSec W G₀).obj.obj T) :
    (csaSecMap W d).hom.app T s =
      ((Scheme.bigPresheafFunctor W).map d.hom).app T s :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The section comparisons induced by the specified site isomorphism commute with the differential. -/
theorem csa_sections_bridge_canonical
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [hF : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (ν : θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)) ≅ 𝟭 _)
    (G₀ G₁ : QuasicoherentSheaf W)
    (d : G₀ ⟶ G₁) :
    let J := Scheme.fppfTopology.over W
    let U : AsSmall.{1} F.CoGrothendieck :=
      AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let R := ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over U)
    let a : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj (csaSec W G₀)).obj ≅
      θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₀)).obj :=
      Functor.isoWhiskerRight (NatIso.op ν) ((csaSec W G₀).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
        Functor.isoWhiskerLeft θ.op (r.comparison.app G₀).symm
    let b : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj (csaSec W G₁)).obj ≅
      θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₁)).obj :=
      Functor.isoWhiskerRight (NatIso.op ν) ((csaSec W G₁).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
        Functor.isoWhiskerLeft θ.op (r.comparison.app G₁).symm
    ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map (csaSecMap W d)).hom ≫ b.hom =
      a.hom ≫ Functor.whiskerLeft θ.op
        ((SheafOfModules.toSheaf R).map (r.functor.map d)).hom := by
  dsimp only
  let J := Scheme.fppfTopology.over W
  let U : AsSmall.{1} F.CoGrothendieck :=
    AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let R := ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over U)
  let A := csaSec W G₀
  let B := csaSec W G₁
  let a : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A).obj ≅
      θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₀)).obj :=
    Functor.isoWhiskerRight (NatIso.op ν) (A.obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      Functor.isoWhiskerLeft θ.op (r.comparison.app G₀).symm
  let b : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B).obj ≅
      θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₁)).obj :=
    Functor.isoWhiskerRight (NatIso.op ν) (B.obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      Functor.isoWhiskerLeft θ.op (r.comparison.app G₁).symm
  have hs : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map (csaSecMap W d)).hom ≫ b.hom =
      a.hom ≫ Functor.whiskerLeft θ.op
        ((SheafOfModules.toSheaf R).map (r.functor.map d)).hom := by
    let H_A := A.obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}
    let H_B := B.obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}
    let G := θ.op ⋙ (skelP F U).op
    let α : (𝟭 (Over W)ᵒᵖ) ⟶ G := (NatIso.op ν).hom
    let ulev : H_A ⟶ H_B :=
      ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map (csaSecMap W d)).hom
    let cinv0 : (θ.op ⋙ (skelP F U).op ⋙ A.obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ⟶
        θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₀)).obj :=
      Functor.whiskerLeft θ.op (r.comparison.inv.app G₀)
    let cinv1 : (θ.op ⋙ (skelP F U).op ⋙ B.obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ⟶
        θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₁)).obj :=
      Functor.whiskerLeft θ.op (r.comparison.inv.app G₁)
    have hcomm : Functor.whiskerRight α H_A ≫ Functor.whiskerLeft G ulev =
        ulev ≫ Functor.whiskerRight α H_B := by
      apply NatTrans.ext
      funext t
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
      exact ulev.naturality (α.app t)
    have ha : a.hom = Functor.whiskerRight α H_A ≫ cinv0 := by
      dsimp only [a, α, H_A, cinv0]
      rfl
    have hb : b.hom = Functor.whiskerRight α H_B ≫ cinv1 := by
      dsimp only [b, α, H_B, cinv1]
      rfl
    have hcmp : Functor.whiskerLeft G ulev ≫ cinv1 =
        cinv0 ≫ Functor.whiskerLeft θ.op
          ((SheafOfModules.toSheaf R).map (r.functor.map d)).hom := by
      have hF1 : ∀ {X Y : QuasicoherentSheaf W} (f : X ⟶ Y),
          (r.functor ⋙ SheafOfModules.toSheaf R ⋙
            sheafToPresheaf _ AddCommGrpCat).map f =
          ((SheafOfModules.toSheaf R).map (r.functor.map f)).hom := by
        intro X Y f
        rw [Functor.comp_map, Functor.comp_map]
        rfl
      have hF2 : ∀ {X Y : QuasicoherentSheaf W} (f : X ⟶ Y),
          ((SheafOfModules.isQuasicoherent
                ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj U).left.ringCatSheaf).ι ⋙
              Scheme.bigPresheafFunctor
                ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj U).left ⋙
              PresheafOfModules.toPresheaf
                (Scheme.bigRingCatSheaf
                  ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj U).left).obj ⋙
              (Functor.whiskeringLeft _ _ _).obj (skelP F U).op ⋙
              (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{1, 0}).map f =
            Functor.whiskerLeft (skelP F U).op
              (((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map
                (csaSecMap W f)).hom) := by
        intro X Y f
        have hulev : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map
              (csaSecMap W f)).hom =
            Functor.whiskerRight
              (((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf W).obj).map
                ((Scheme.bigPresheafFunctor W).map f.hom)))
              AddCommGrpCat.uliftFunctor.{1, 0} := by
          dsimp only [csaSecMap, ObjectProperty.homMk_hom,
            Stacks.Sheaves.UniverseLift.uliftSheafFunctor]
          rw [sheafCompose_map_hom]
          simp only [ObjectProperty.homMk_hom]
        rw [hulev]
        simp only [Functor.comp_map, Functor.whiskeringLeft_obj_map,
          Functor.whiskeringRight_obj_map, ObjectProperty.ι_map]
        apply NatTrans.ext
        funext Z
        rfl
      have hnat := congrArg (Functor.whiskerLeft θ.op) (r.comparison.inv.naturality d)
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at hnat
      rw [hF2 d, hF1 d] at hnat
      dsimp only [G, cinv0, cinv1]
      exact hnat
    change ulev ≫ b.hom = a.hom ≫ Functor.whiskerLeft θ.op
      ((SheafOfModules.toSheaf R).map (r.functor.map d)).hom
    rw [ha, hb, ← Category.assoc, ← hcomm, Category.assoc, hcmp]
    rw [Category.assoc]
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the sections sheaves with the chart realization, on the chart scheme. -/
theorem csa_sections_bridge
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [hF : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F)
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙
        AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ t : Over W,
      ∃ e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op
            (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (G₀ G₁ : QuasicoherentSheaf W)
    (d : G₀ ⟶ G₁) :
    let J := Scheme.fppfTopology.over W
    let U : AsSmall.{1} F.CoGrothendieck :=
      AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let R := ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over U)
    ∃ (a : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj (csaSec W G₀)).obj ≅
        θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₀)).obj)
      (b : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj (csaSec W G₁)).obj ≅
        θ.op ⋙ ((SheafOfModules.toSheaf R).obj (r.functor.obj G₁)).obj),
      ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map (csaSecMap W d)).hom ≫ b.hom =
        a.hom ≫ Functor.whiskerLeft θ.op
          ((SheafOfModules.toSheaf R).map (r.functor.map d)).hom := by
  let ν := skel_nu cW yW θ hθbase hθfiber hθmu
  exact ⟨_, _, csa_sections_bridge_canonical F site cW yW θ ν G₀ G₁ d⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pullback-sections identifications of the sections sheaves and their additive
properties, for finite locally free sheaves. -/
theorem csa_sections_pullback_data_finite
    (W : Scheme.{0}) (F₀ F₁ : FiniteLocallyFreeSheaf W) (d : F₀ ⟶ F₁) :
    ∃ (e₀ : ((Scheme.Modules.bigPresheaf F₀.obj).presheaf ⋙ forget AddCommGrpCat) ≅
          (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf W).obj F₀)
      (e₁ : ((Scheme.Modules.bigPresheaf F₁.obj).presheaf ⋙ forget AddCommGrpCat) ≅
          (TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf W).obj F₁),
      (Functor.whiskerRight
          (((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf W).obj).map
            ((Scheme.bigPresheafFunctor W).map d.hom))) (forget AddCommGrpCat) ≫ e₁.hom =
        e₀.hom ≫ ((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf W).map d)) ∧
      (∀ (U : Over W)
        (x y : ((Scheme.Modules.bigPresheaf F₀.obj).presheaf ⋙ forget AddCommGrpCat).obj (op U)),
        let s (a : ((Scheme.Modules.bigPresheaf F₀.obj).presheaf ⋙ forget AddCommGrpCat).obj (op U)) :
            𝟙_ (U.left).Modules ⟶ (Scheme.Modules.pullback U.hom).obj F₀.obj :=
          e₀.hom.app (op U) a
        s (x + y) = s x + s y) ∧
      (∀ (U : Over W)
        (x y : ((Scheme.Modules.bigPresheaf F₁.obj).presheaf ⋙ forget AddCommGrpCat).obj (op U)),
        let s (a : ((Scheme.Modules.bigPresheaf F₁.obj).presheaf ⋙ forget AddCommGrpCat).obj (op U)) :
            𝟙_ (U.left).Modules ⟶ (Scheme.Modules.pullback U.hom).obj F₁.obj :=
          e₁.hom.app (op U) a
        s (x + y) = s x + s y) := by
  obtain ⟨e₀, he₀⟩ := exists_bigPresheaf_iso_pullbackSectionsPresheaf F₀
  obtain ⟨e₁, he₁⟩ := exists_bigPresheaf_iso_pullbackSectionsPresheaf F₁
  refine ⟨e₀, e₁, ?_, ?_, ?_⟩
  · ext T s
    obtain ⟨T⟩ := T
    let s' : Γ((Scheme.Modules.pullback T.hom).obj F₀.obj, ⊤) := s
    have key : ((Scheme.Modules.pullback T.hom).obj F₁.obj).unitHomEquivTop.symm
        (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ s') =
        (((Scheme.Modules.pullback T.hom).obj F₀.obj).unitHomEquivTop.symm s') ≫
          (Scheme.Modules.pullback T.hom).map d.hom := by
      refine (Equiv.symm_apply_eq _).2 ?_
      rw [Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
    calc
      (ConcreteCategory.hom (e₁.hom.app (op T)))
          ((ConcreteCategory.hom
            (((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf W).obj).map
              ((Scheme.bigPresheafFunctor W).map d.hom)).app (op T))) s)
          = (ConcreteCategory.hom (e₁.hom.app (op T)))
              ((((Scheme.bigPresheafFunctor W).map d.hom).app (op T)) s') := by
            change (ConcreteCategory.hom (e₁.hom.app (op T)))
              ((((Scheme.bigPresheafFunctor W).map d.hom).app (op T)) s) = _
            rfl
      _ = (ConcreteCategory.hom (e₁.hom.app (op T)))
              (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ s') := by
            rw [AlgebraicGeometry.Scheme.bigPresheafFunctor_map_app_apply]
      _ = ((Scheme.Modules.pullback T.hom).obj F₁.obj).unitHomEquivTop.symm
              (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ s') := by
            exact he₁ (op T) _
      _ = (((Scheme.Modules.pullback T.hom).obj F₀.obj).unitHomEquivTop.symm s') ≫
              (Scheme.Modules.pullback T.hom).map d.hom := key
      _ = (ConcreteCategory.hom
            (((TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf W).map d).app (op T)))
              ((ConcreteCategory.hom (e₀.hom.app (op T))) s) := by
            rw [TauCeti.AlgebraicGeometry.pullbackSectionsPresheaf_map_app_apply]
            rw [he₀ (op T) s']
  · intro U x y
    dsimp only
    have h := he₀ (op U)
    rw [show e₀.hom.app (op U) (x + y) = _ from h (x + y),
      show e₀.hom.app (op U) x = _ from h x,
      show e₀.hom.app (op U) y = _ from h y]
    exact unitHomEquivTop_symm_add _ x y
  · intro U x y
    dsimp only
    have h := he₁ (op U)
    rw [show e₁.hom.app (op U) (x + y) = _ from h (x + y),
      show e₁.hom.app (op U) x = _ from h x,
      show e₁.hom.app (op U) y = _ from h y]
    exact unitHomEquivTop_symm_add _ x y

end HodgeAtoms.Stack
