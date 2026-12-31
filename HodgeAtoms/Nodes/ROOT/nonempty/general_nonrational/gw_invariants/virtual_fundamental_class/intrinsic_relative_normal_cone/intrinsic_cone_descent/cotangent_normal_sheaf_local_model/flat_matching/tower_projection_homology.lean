module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_projection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_shift_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_projection_ordinary
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u
open DerivedCategory
open Stacks.TopSingleProjection
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A shifted cochain projection with a prescribed composite computes the homology of the boundary after the two comparison isomorphisms. -/
theorem towerProjection_identify
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    {I J Y : DerivedCategory E} {X : CochainComplex E ℤ} {M G : E}
    (k : I ≅ J) (r : J ⟶ Y) [IsIso r] (d : I ⟶ (Q.obj X)⟦(1 : ℤ)⟧)
    (p : X ⟶ (CochainComplex.singleFunctor E 0).obj G)
    (y : Y ⟶ (DerivedCategory.singleFunctor E (-1)).obj M) (c : M ⟶ G)
    (h : d ≫ (QToSingle p)⟦(1 : ℤ)⟧' ≫
      ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app G =
      k.hom ≫ r ≫ y ≫ (DerivedCategory.singleFunctor E (-1)).map c) :
    let H := DerivedCategory.homologyFunctor E (-1)
    (H.map (inv r) ≫ (DerivedCategory.homologyFunctor E 0).shiftMap
      (k.inv ≫ d) (-1) 0 (by decide) ≫ (homologyFunctorFactors E 0).hom.app X) ≫
      homologyMap p 0 ≫ (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 G).hom =
    (H.map y ≫ (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M) ≫ c := by
  intro H
  rw [Category.assoc, Category.assoc, towerProjection_homology, ← Category.assoc,
    ← H.map_comp]
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc]
  rw [H.map_comp, Category.assoc]
  exact congrArg (fun a => H.map y ≫ a)
    ((singleFunctorCompHomologyFunctorIso E (-1)).hom.naturality c)

/-- A cochain quasi-isomorphism onto a single module reduces the tower boundary to the shifted composite and the kernel generator identity. -/
theorem towerBoundary_of_cochain
    {D C : Type (u+1)} [SmallCategory D] [SmallCategory C]
    {K : GrothendieckTopology D} {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A₀ B₀ : Sheaf K CommRingCat.{u+1}} {B : Sheaf J CommRingCat.{u+1}}
    (t : A₀ ⟶ B₀) (g : RingedToposMorphism B₀ B)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf
      ((ringedInverseImage g.geometric).obj B₀)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))] :
    let a := (ringedInverseImage g.geometric).map t
    let φ := g.structureMap
    ∀ {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (_he : isCotangentConormalTruncation φ e)
    (r : (cotangentTowerRow a φ).X₃ ⟶ cotangentCochainComplexOfSheafMap φ)
    (hr : IsCotangentTowerComparison a φ r)
    {I : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))}
    (k : I ≅ Q.obj (cotangentTowerRow a φ).X₃)
    (d : I ⟶ (Q.obj (cotangentTowerRow a φ).X₁)⟦(1 : ℤ)⟧),
    let S := cotangentTowerRow a φ
    let hS := cotangentTowerRow_shortExact a φ
    let Y := towerStages a.hom φ.hom
    let n := op (SimplexCategory.mk 0)
    let M := Y ⋙ towerLeftAug a.hom φ.hom ⋙ PresheafCotangent.augmentedDifferentials (a.hom ≫ φ.hom)
    let L := cotangentCochainComplexOfSheafMap φ
    let E := SheafOfModules.{u+1} (ringCatSheaf B)
    let H := DerivedCategory.homologyFunctor E (-1)
    ∀ (G : E) (p : S.X₁ ⟶ (CochainComplex.singleFunctor E 0).obj G) (_ : QuasiIso p)
      (c : cotangentKernelInQuotientRing φ ⟶ G),
      d ≫ (QToSingle p)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app G =
        k.hom ≫ Q.map r ≫ ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (Q.obj L) ≫ e.hom ≫
          (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).app
            (cotangentKernelInQuotientRing φ)).hom) ≫ (DerivedCategory.singleFunctor E (-1)).map c →
      let p₀ := p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
      (∀ l : (sheafDifferentialPair a).1 ⟶ (SheafOfModules.restrictScalars.{u+1}
        ((sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map φ)).obj G,
        (∀ (V : C) (y : (Y.obj n).left.left.right.obj (op V)),
          let gen := PresheafCotangent.generator ((towerLeftAug a.hom φ.hom).obj (Y.obj n)) (op V)
          let aug := (Y.obj n).hom.left.right.app (op V)
          (p₀.val.app (op V)).hom ((towerCochainSection B M 0).app (op V) (gen y)) =
            (l.val.app (op V)).hom ((sheafDifferentialPair a).2.d (aug y))) →
        ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
          (c.val.app (op V)).hom (cotangentKernelSectionClass φ s) =
            (l.val.app (op V)).hom ((sheafDifferentialPair a).2.d (cotangentKernelSectionValue φ s))) →
      H.map d = H.map (k.hom ≫ (triangleOfSES hS).mor₃) := by
  intro a φ e he r hr I k d S hS Y n M L E H G p hp c h p₀ hc
  have := towerThirdSheaf_isIso a φ r hr
  refine towerBoundary_of_projection t g he r hr k d G
    (homologyMap p 0 ≫ (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 G).hom)
    (by infer_instance) p₀ c ?_ ?_ hc
  · erw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
      singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
  · exact towerProjection_identify k (Q.map r) d p _ c h

end HodgeAtoms.Stack
