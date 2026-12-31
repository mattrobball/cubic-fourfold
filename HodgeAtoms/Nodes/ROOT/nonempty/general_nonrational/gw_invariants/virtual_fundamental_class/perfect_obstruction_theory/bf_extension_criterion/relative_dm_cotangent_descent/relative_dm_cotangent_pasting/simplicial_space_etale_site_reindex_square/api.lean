module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_exchange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import StacksFrontier.CategoryTheory.Sites.Localization.AndMorphismsTwoSquare
import StacksFrontier.AlgebraicGeometry.Spaces.SimplicialSmallEtaleDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_exchange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedComp_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq

/-! # The ringed square of base change and reindexing -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The two ways of taking the underlying map of sheaves of sets of a map of ring
sheaves agree on sections. -/
private theorem commRingObjForget_map_hom_app_apply
    {C : Type (u + 1)} [Category.{u + 1} C] (J : GrothendieckTopology C)
    {A B : Sheaf J CommRingCat.{u + 1}} (σ : A ⟶ B) (W : Cᵒᵖ) (x : A.obj.obj W) :
    let : @BraidedCategory (Sheaf J (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    (((Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} J).functor ⋙
        CommRingObjCat.forget _).map σ).hom.app W x =
      ((sheafCompose J (forget CommRingCat.{u + 1})).map σ).hom.app W x := by
  rfl

/-- The structure sheaf map of a diagram map, on the class of a function. -/
theorem simplicialStructureSheafMap_toSheafify
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (a : X ⟶ Y)
    (V : (SimplicialSpaceEtaleSite Y)ᵒᵖ)
    (t : (structurePresheaf Y ⋙ commRingUniverseLift.{0, u + 1}).obj V) :
    (HodgeAtoms.Stack.simplicialStructureSheafMap a).hom.app V
        ((toSheafify (topology Y) (structurePresheaf Y ⋙ commRingUniverseLift.{0, u + 1})).app V t) =
      (toSheafify (topology X) (structurePresheaf X ⋙ commRingUniverseLift.{0, u + 1})).app
        (op ((pullbackFunctor a).obj V.unop))
        ((Functor.whiskerRight (structurePresheafMap a)
          commRingUniverseLift.{0, u + 1}).app V t) := by
  let := (pullbackFunctor_isSiteMorphism a).1
  let := (pullbackFunctor_isSiteMorphism a).2
  let lift := commRingUniverseLift.{0, u + 1}
  let T := ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{u + 1}
    (topology Y) (topology X)).obj (structureSheaf X)
  let h0 : structurePresheaf Y ⋙ lift ⟶ T.obj :=
    Functor.whiskerRight (structurePresheafMap a) lift ≫
      Functor.whiskerLeft (pullbackFunctor a).op
        (toSheafify (topology X) (structurePresheaf X ⋙ lift))
  let adj := (sheafificationAdjunction (topology Y) CommRingCat.{u + 1}).homEquiv
    (structurePresheaf Y ⋙ lift) T
  have h' : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        (Ringed a).geometric).homEquiv (structureSheaf Y) (structureSheaf X)
          (Ringed a).structureMap =
      adj.symm h0 ≫ (ringedDirectImageIsoGeneral a (structureSheaf X)).1.hom :=
    ringedToposMorphism_structureMap_transpose a (pullbackFunctor_isSiteMorphism a)
  have hS : HodgeAtoms.Stack.simplicialStructureSheafMap a = adj.symm h0 := by
    rw [HodgeAtoms.Stack.simplicialStructureSheafMap_def]
    refine (congrArg (· ≫ (ringedDirectImageIsoGeneral a (structureSheaf X)).1.inv) h').trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (adj.symm h0 ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))
  have h2 := adj.apply_symm_apply h0
  have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Adjunction.homEquiv_unit _ _ _ _).symm.trans h2) V) t
  rw [hS]
  exact h3

/-- The comparison of direct images for base change and reindexing. -/
def reindexRingedSquareBeta (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E) :
    ((Ringed b).comp (simplicialSpaceEtaleSiteReindexRinged G D)).geometric.R ≅
      ((simplicialSpaceEtaleSiteReindexRinged G E).comp
        (Ringed (Functor.whiskerLeft G.op b))).geometric.R :=
  letI := (pullbackFunctor_isSiteMorphism b).1
  letI := (pullbackFunctor_isSiteMorphism (Functor.whiskerLeft G.op b)).1
  haveI := reindexPullbackSquare_guitartExact G b
  (Stacks.Sites.CocontinuousExchange.sheafIsoOfTwoSquareAndMorphismsTwoSquare (Type (u + 1))
    (topology (G.op ⋙ E)) (topology (G.op ⋙ D)) (topology E) (topology D)
    (reindexPullbackSquareIso G b).hom).symm

/-- Transposing under reindexing is, on presheaves, transposing under the right
Kan extension. -/
private theorem reindexGeometric_homEquiv_hom (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (F : Sheaf (topology D) (Type (u + 1)))
    (H : Sheaf (topology (G.op ⋙ D)) (Type (u + 1)))
    (f : (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj F ⟶ H) :
    ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.adj.homEquiv F H f).hom =
      ((reindexFunctor G D).op.ranAdjunction (Type (u + 1))).unit.app F.obj ≫
        (reindexFunctor G D).op.ran.map f.hom := by
  exact (Functor.sheafAdjunctionCocontinuous_homEquiv_apply_hom (reindexFunctor G D)
    (Type (u + 1)) (topology (G.op ⋙ D)) (topology D) f).trans (Adjunction.homEquiv_unit _ _ _ _)

/-- Base change of right Kan extensions turns a square of sheaf maps which agrees on
sections of charts into equality of the two transposes. -/
private theorem reindexRinged_transpose_of_sections
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (FD : Sheaf (topology D) (Type (u + 1))) (FE : Sheaf (topology E) (Type (u + 1)))
    (A : Sheaf (topology (G.op ⋙ D)) (Type (u + 1)))
    (B : Sheaf (topology (G.op ⋙ E)) (Type (u + 1)))
    (χD : (simplicialSpaceEtaleSiteReindexRinged G D).geometric.L.obj FD ⟶ A)
    (χE : (simplicialSpaceEtaleSiteReindexRinged G E).geometric.L.obj FE ⟶ B)
    (tb : FE ⟶ (Ringed b).geometric.R.obj FD)
    (tb' : B ⟶ (Ringed (Functor.whiskerLeft G.op b)).geometric.R.obj A)
    (H : ∀ (U : (SimplicialSpaceEtaleSite (G.op ⋙ E))ᵒᵖ)
      (s : FE.obj.obj (op ((reindexFunctor G E).obj U.unop))),
      χD.hom.app (op ((pullbackFunctor (Functor.whiskerLeft G.op b)).obj U.unop))
          (tb.hom.app (op ((reindexFunctor G E).obj U.unop)) s) =
        tb'.hom.app U (χE.hom.app U s)) :
    (simplicialSpaceEtaleSiteReindexRinged G E).geometric.adj.homEquiv FE B χE ≫
        (simplicialSpaceEtaleSiteReindexRinged G E).geometric.R.map tb' =
      (tb ≫ (Ringed b).geometric.R.map
        ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.adj.homEquiv FD A χD)) ≫
      (reindexRingedSquareBeta G b).hom.app A := by
  apply ObjectProperty.hom_ext
  let w : TwoSquare (pullbackFunctor (Functor.whiskerLeft G.op b)) (reindexFunctor G E)
      (reindexFunctor G D) (pullbackFunctor b) := (reindexPullbackSquareIso G b).hom
  change ((simplicialSpaceEtaleSiteReindexRinged G E).geometric.adj.homEquiv FE B χE).hom ≫
      (reindexFunctor G E).op.ran.map tb'.hom =
    (tb.hom ≫ Functor.whiskerLeft (pullbackFunctor b).op
      ((simplicialSpaceEtaleSiteReindexRinged G D).geometric.adj.homEquiv FD A χD).hom) ≫
      w.op.ranBaseChange.app A.obj
  rw [reindexGeometric_homEquiv_hom, reindexGeometric_homEquiv_hom]
  have H' : ∀ U : (SimplicialSpaceEtaleSite (G.op ⋙ E))ᵒᵖ,
      tb.hom.app ((reindexFunctor G E).op.obj U) ≫
        FD.obj.map ((reindexPullbackSquareIso G b).hom.app U.unop).op ≫
          (Functor.whiskerLeft (pullbackFunctor (Functor.whiskerLeft G.op b)).op χD.hom).app U =
        (χE.hom ≫ tb'.hom).app U := by
    intro U
    have hm : ∀ x, FD.obj.map ((reindexPullbackSquareIso G b).hom.app U.unop).op x = x :=
      fun x => ConcreteCategory.congr_hom (FD.obj.map_id _) x
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact (congrArg (χD.hom.app _) (hm _)).trans (H U s)
  have h := Stacks.AlgebraicGeometry.Space.SimplicialSpacesEtaleSite.ranBaseChange_unit_comp_eq
    w tb.hom
    (Functor.whiskerLeft (pullbackFunctor (Functor.whiskerLeft G.op b)).op χD.hom)
    (χE.hom ≫ tb'.hom) H'
  have hn := w.op.ranBaseChange.naturality χD.hom
  have hsplit := (reindexFunctor G E).op.ran.map_comp χE.hom tb'.hom
  have hsplit' := Functor.whiskerLeft_comp (pullbackFunctor b).op
    (((reindexFunctor G D).op.ranAdjunction (Type (u + 1))).unit.app FD.obj)
    ((reindexFunctor G D).op.ran.map χD.hom)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) hsplit.symm).trans ?_
  refine h.symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (tb.hom ≫ ·) ?_
  refine Eq.trans ?_ (congrArg (· ≫ w.op.ranBaseChange.app A.obj) hsplit').symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) hn.symm

/-- On sections, the underlying structure map of reindexing is the inverse of the
structure sheaf comparison. -/
private theorem reindexRinged_underlyingStructureMap_apply
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory) (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (W : SimplicialSpaceEtaleSite (G.op ⋙ D))
    (x : (structureSheaf D).obj.obj (op ((reindexFunctor G D).obj W))) :
    let : @BraidedCategory (Sheaf (topology D) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf (topology (G.op ⋙ D)) (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    (((Sheaf.RingedToposMorphism.underlyingInverseImageIdentification
        (simplicialSpaceEtaleSiteReindexRinged G D).geometric).hom.app (structureSheaf D) ≫
      ((Sheaf.sheafCommRingEquivCommRingObj.{u + 1, u + 1} (topology (G.op ⋙ D))).functor ⋙
        CommRingObjCat.forget _).map
          (simplicialSpaceEtaleSiteReindexRinged G D).structureMap).hom.app (op W)) x =
      (reindexStructureSheafIso G D).inv.hom.app (op W) x := by
  intro _ _
  refine (commRingObjForget_map_hom_app_apply _
    (simplicialSpaceEtaleSiteReindexRinged G D).structureMap _ _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
    (simplicialSpaceEtaleSiteReindexRinged_structureMap_underlying G D)) (op W)) x

/-- Base change of functions commutes with the structure sheaf comparisons of
reindexing. -/
private theorem reindexStructureSheafIso_inv_baseChange
    (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (U : (SimplicialSpaceEtaleSite (G.op ⋙ E))ᵒᵖ)
    (t : (structurePresheaf E ⋙ commRingUniverseLift.{0, u + 1}).obj
      (op ((reindexFunctor G E).obj U.unop))) :
    (reindexStructureSheafIso G D).inv.hom.app
        (op ((pullbackFunctor (Functor.whiskerLeft G.op b)).obj U.unop))
        ((HodgeAtoms.Stack.simplicialStructureSheafMap b).hom.app
          (op ((reindexFunctor G E).obj U.unop))
          ((toSheafify (topology E) (structurePresheaf E ⋙ commRingUniverseLift.{0, u + 1})).app
            (op ((reindexFunctor G E).obj U.unop)) t)) =
      (HodgeAtoms.Stack.simplicialStructureSheafMap (Functor.whiskerLeft G.op b)).hom.app U
        ((reindexStructureSheafIso G E).inv.hom.app U
          ((toSheafify (topology E) (structurePresheaf E ⋙ commRingUniverseLift.{0, u + 1})).app
            (op ((reindexFunctor G E).obj U.unop)) t)) := by
  refine (congrArg ((reindexStructureSheafIso G D).inv.hom.app _)
    (simplicialStructureSheafMap_toSheafify b _ t)).trans ?_
  refine (reindexStructureSheafIso_inv_app_toSheafify G D
    ((pullbackFunctor (Functor.whiskerLeft G.op b)).obj U.unop) _).trans ?_
  refine Eq.trans ?_ (congrArg ((HodgeAtoms.Stack.simplicialStructureSheafMap
    (Functor.whiskerLeft G.op b)).hom.app U)
    (reindexStructureSheafIso_inv_app_toSheafify G E U.unop t)).symm
  have hpb : (Functor.whiskerRight (structurePresheafMap b)
        commRingUniverseLift.{0, u + 1}).app (op ((reindexFunctor G E).obj U.unop)) t =
      (Functor.whiskerRight (structurePresheafMap (Functor.whiskerLeft G.op b))
        commRingUniverseLift.{0, u + 1}).app U t := by
    rw [Functor.whiskerRight_app, Functor.whiskerRight_app, structurePresheafMap_app,
      structurePresheafMap_app]
    rfl
  exact (congrArg ((toSheafify (topology (G.op ⋙ D)) (structurePresheaf (G.op ⋙ D) ⋙
      commRingUniverseLift.{0, u + 1})).app
        (op ((pullbackFunctor (Functor.whiskerLeft G.op b)).obj U.unop))) hpb).trans
    (simplicialStructureSheafMap_toSheafify (Functor.whiskerLeft G.op b) U t).symm

/-- Base change and reindexing commute as morphisms of ringed topoi. -/
theorem reindexRinged_square (G : SemiSimplexCategory ⥤ SemiSimplexCategory)
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E) :
    ∃ e : Sheaf.RingedToposMorphism.Iso
        ((Ringed b).comp (simplicialSpaceEtaleSiteReindexRinged G D))
        ((simplicialSpaceEtaleSiteReindexRinged G E).comp
          (Ringed (Functor.whiskerLeft G.op b))),
      e.toGeometricIso.beta = reindexRingedSquareBeta G b := by
  refine HodgeAtoms.Stack.ringedSquare_of_transpose_eq _ _ (reindexRingedSquareBeta G b) ?_
  let : @BraidedCategory (Sheaf (topology E) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (topology (G.op ⋙ D)) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (topology D) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf (topology (G.op ⋙ E)) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  refine (Iso.comp_inv_eq ((reindexRingedSquareBeta G b).app _)).2 ?_
  rw [HodgeAtoms.Stack.ringedComp_underlying_transpose (Ringed b)
      (simplicialSpaceEtaleSiteReindexRinged G D),
    HodgeAtoms.Stack.ringedComp_underlying_transpose (simplicialSpaceEtaleSiteReindexRinged G E)
      (Ringed (Functor.whiskerLeft G.op b))]
  refine reindexRinged_transpose_of_sections G b _ _ _ _ _ _ _ _ fun U z => ?_
  let hP := simplicialSpaceEtaleSite_structurePresheaf_isSheaf E
  obtain ⟨t, rfl⟩ : ∃ t, (toSheafify (topology E)
      (structurePresheaf E ⋙ commRingUniverseLift.{0, u + 1})).app
        (op ((reindexFunctor G E).obj U.unop)) t = z := by
    refine ⟨(isoSheafify (topology E) hP).inv.app (op ((reindexFunctor G E).obj U.unop)) z, ?_⟩
    rw [← isoSheafify_hom (topology E) hP]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (isoSheafify (topology E) hP).inv_hom_id _) z
  refine (reindexRinged_underlyingStructureMap_apply G D _ _).trans ?_
  refine (congrArg ((reindexStructureSheafIso G D).inv.hom.app _)
    (HodgeAtoms.Stack.simplicialRingedToposMorphism_underlying_transpose b _ _)).trans ?_
  refine (reindexStructureSheafIso_inv_baseChange G b U t).trans ?_
  refine (congrArg ((HodgeAtoms.Stack.simplicialStructureSheafMap
    (Functor.whiskerLeft G.op b)).hom.app U)
    (reindexRinged_underlyingStructureMap_apply G E U.unop _)).symm.trans ?_
  exact (HodgeAtoms.Stack.simplicialRingedToposMorphism_underlying_transpose
    (Functor.whiskerLeft G.op b) _ _).symm

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
