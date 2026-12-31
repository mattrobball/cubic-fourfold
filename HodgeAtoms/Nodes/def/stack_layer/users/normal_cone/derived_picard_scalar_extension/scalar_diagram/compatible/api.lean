module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_scalar_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

/-- Restrictions of a section along two slice morphisms with the same underlying morphism
agree. -/
private theorem presheaf_map_over_ext {T : Type*} [Category T] {U : T}
    (F : (Over U)ᵒᵖ ⥤ Type w) {W W' : Over U} (α β : W' ⟶ W) (h : α.left = β.left)
    (p : F.obj (op W)) : F.map α.op p = F.map β.op p := by
  rw [show α = β from Over.OverMorphism.ext h]

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) (d : Arrow (SheafOfModules.{w} O))

/-- The identity restriction comparison sends a section to its restriction. -/
private theorem pullbackIdIso_hom_sec (U : C) (y : Q J O d U) (W : Over U)
    (q : y.torsor.sheaf.obj.obj (op ((Over.map (𝟙 U)).obj W))) :
    ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).hom.app y).toIso.hom.hom.hom.app (op W) q =
      y.torsor.sheaf.obj.map ((Over.mapId U).inv.app W).op q := by
  rw [QuotientObject.pullbackIdIso_hom_app_sheaf]
  rfl

/-- The inverse identity restriction comparison sends a section to its restriction. -/
private theorem pullbackIdIso_inv_sec (U : C) (y : Q J O d U) (W : Over U)
    (p : y.torsor.sheaf.obj.obj (op W)) :
    ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app y).toIso.hom.hom.hom.app (op W) p =
      y.torsor.sheaf.obj.map ((Over.mapId U).hom.app W).op p := by
  have h2 : ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).hom.app y).toIso.hom.hom.hom.app (op W)
      (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app y).toIso.hom.hom.hom.app (op W) p) = p :=
    congrArg (fun φ : y ⟶ y => φ.toIso.hom.hom.hom.app (op W) p) ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv_hom_id_app y)
  have h3 := (pullbackIdIso_hom_sec J O d U y W
    (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app y).toIso.hom.hom.hom.app (op W) p)).symm.trans h2
  have h4 := congrArg (y.torsor.sheaf.obj.map ((Over.mapId U).hom.app W).op) h3
  refine Eq.trans ?_ h4
  refine Eq.symm (Eq.trans (Functor.map_comp_apply y.torsor.sheaf.obj
    ((Over.mapId U).inv.app W).op ((Over.mapId U).hom.app W).op _).symm ?_)
  refine Eq.trans (presheaf_map_over_ext y.torsor.sheaf.obj
    ((Over.mapId U).hom.app W ≫ (Over.mapId U).inv.app W) (𝟙 _) (by simp) _) ?_
  rw [op_id, y.torsor.sheaf.obj.map_id]
  rfl

/-- The composite restriction comparison sends a section to its restriction. -/
private theorem pullbackCompIso_hom_sec {U V T : C} (g : V ⟶ T) (f : T ⟶ U) (y : Q J O d U) (W : Over V)
    (q : y.torsor.sheaf.obj.obj (op ((Over.map (g ≫ f)).obj W))) :
    ((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) g f).hom.app y).toIso.hom.hom.hom.app (op W) q =
      y.torsor.sheaf.obj.map ((Over.mapComp g f).inv.app W).op q := by
  rw [QuotientObject.pullbackCompIso_hom_app_sheaf]
  rfl

/-- Scalar generator classes are compatible with restriction of sections. -/
private theorem moduleScalarGen_map (U : C) (s : O.obj.obj (op U)) (x : Q J O d U) {W W' : Over U}
    (h : W' ⟶ W) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((S J O d U s).obj x).torsor.sheaf.obj.map h.op (moduleScalarGen d.hom U s x W p) =
      moduleScalarGen d.hom U s x W' (x.torsor.sheaf.obj.map h.op p) :=
  (NatTrans.naturality_apply
    (x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
      (_root_.SheafOfModules.sliceSMul d.left U s))).hom h.op p).symm

/-- The inverse identity restriction comparison of a scalar object sends a generator class to
the generator class of the image of the section. -/
private theorem pullbackIdIso_inv_gen (U : C) (s : O.obj.obj (op U)) (x : Q J O d U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app ((S J O d U s).obj x)).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom U s x W p) =
      moduleScalarGen d.hom U s x ((Over.map (𝟙 U)).obj W)
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app x).toIso.hom.hom.hom.app (op W) p) := by
  refine Eq.trans (pullbackIdIso_inv_sec J O d U _ W _) ?_
  refine Eq.trans (moduleScalarGen_map J O d U s x _ p) ?_
  exact congrArg _ (pullbackIdIso_inv_sec J O d U x W p).symm

/-- An equality morphism between restriction followed by scalar pushforward sends a generator
class to the generator class. -/
private theorem scalarRestrict_eqToHom_gen {U V : C} {g g' : V ⟶ U} (hg : g = g')
    {z z' : O.obj.obj (op V)} (hz : z = z')
    (H : R J O d g ⋙ S J O d V z = R J O d g' ⋙ S J O d V z') (y : Q J O d U) (W : Over V)
    (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    ((eqToHom H).app y).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom V z ((R J O d g).obj y) W q) =
      moduleScalarGen d.hom V z' ((R J O d g').obj y) W
        (y.torsor.sheaf.obj.map
          (eqToHom (show (Over.map g').obj W = (Over.map g).obj W by rw [hg])).op q) := by
  subst hg hz
  rw [eqToHom_refl, eqToHom_refl, op_id, y.torsor.sheaf.obj.map_id]
  rfl

/-- `scalarRestrict_eqToHom_gen` followed by a further morphism. -/
private theorem scalarRestrict_eqToHom_comp_gen {U V : C} {g g' : V ⟶ U} (hg : g = g')
    {z z' : O.obj.obj (op V)} (hz : z = z')
    (H : R J O d g ⋙ S J O d V z = R J O d g' ⋙ S J O d V z') (y : Q J O d U) {t : Q J O d V}
    (ψ : (R J O d g' ⋙ S J O d V z').obj y ⟶ t) (W : Over V)
    (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    ((eqToHom H).app y ≫ ψ).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom V z ((R J O d g).obj y) W q) =
      ψ.toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom V z' ((R J O d g').obj y) W
          (y.torsor.sheaf.obj.map
            (eqToHom (show (Over.map g').obj W = (Over.map g).obj W by rw [hg])).op q)) :=
  congrArg (ψ.toIso.hom.hom.hom.app (op W))
    (scalarRestrict_eqToHom_gen J O d hg hz H y W q)

/-- The composition comparison of the scalar diagram on generator classes. -/
private theorem scalarDiagram_tcomp_gen {X Y Z : scalarActionGroth O.obj} (F : X ⟶ Y) (G : Y ⟶ Z)
    (x : Q J O d X.base.unop) (W : Over Z.base.unop)
    (q : x.torsor.sheaf.obj.obj (op ((Over.map (G.base.unop ≫ F.base.unop)).obj W))) :
    ((scalarActionTcomp O.obj _ (moduleScalarAction J O d) F G).hom.app x).toIso.hom.hom.hom.app
        (op W)
        (moduleScalarGen d.hom Z.base.unop (F ≫ G).fiber
          ((R J O d (G.base.unop ≫ F.base.unop)).obj x) W q) =
      moduleScalarGen d.hom Z.base.unop G.fiber
        ((R J O d G.base.unop).obj ((S J O d Y.base.unop F.fiber).obj
          ((R J O d F.base.unop).obj x))) W
        (moduleScalarGen d.hom Y.base.unop F.fiber ((R J O d F.base.unop).obj x)
          ((Over.map G.base.unop).obj W)
          (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x).toIso.hom.hom.hom.app (op W) q)) := by
  refine Eq.trans (congrArg
    (fun φ : (scalarActionT O.obj _ (moduleScalarAction J O d) (F ≫ G)).obj x ⟶
        (scalarActionT O.obj _ (moduleScalarAction J O d) F ⋙
          scalarActionT O.obj _ (moduleScalarAction J O d) G).obj x =>
      φ.toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom Z.base.unop (F ≫ G).fiber
          ((R J O d (G.base.unop ≫ F.base.unop)).obj x) W q))
    (scalarActionTcomp_hom_app O.obj _ (moduleScalarAction J O d) F G x)) ?_
  have hfib : (show O.obj.obj (op Z.base.unop) from (F ≫ G).fiber) =
      (show O.obj.obj (op Z.base.unop) from G.fiber) *
        (O.obj.map G.base) (show O.obj.obj (op Y.base.unop) from F.fiber) :=
    scalarAction_fiber_comp O.obj F G
  have H : R J O d (G.base.unop ≫ F.base.unop) ⋙ S J O d Z.base.unop (F ≫ G).fiber =
      R J O d (G.base.unop ≫ F.base.unop) ⋙ S J O d Z.base.unop
        ((show O.obj.obj (op Z.base.unop) from G.fiber) *
          (O.obj.map G.base) (show O.obj.obj (op Y.base.unop) from F.fiber)) :=
    congrArg (fun a => R J O d (G.base.unop ≫ F.base.unop) ⋙ S J O d Z.base.unop a) hfib
  have h1 := scalarRestrict_eqToHom_gen J O d (g := G.base.unop ≫ F.base.unop) rfl hfib H x W q
  rw [CategoryTheory.eqToHom_app, eqToHom_refl, op_id, x.torsor.sheaf.obj.map_id] at h1
  have h2 := moduleScalar_map_gen d.hom Z.base.unop
    ((show O.obj.obj (op Z.base.unop) from G.fiber) *
      (O.obj.map G.base) (show O.obj.obj (op Y.base.unop) from F.fiber))
    ((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x) W q
  have h3 := moduleScalarMul_hom_gen d.hom Z.base.unop G.fiber
    ((O.obj.map G.base) (show O.obj.obj (op Y.base.unop) from F.fiber))
    ((R J O d G.base.unop).obj ((R J O d F.base.unop).obj x)) W
    (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x).toIso.hom.hom.hom.app (op W) q)
  have hrho : ((scalarRestrictionIso d.hom G.base.unop F.fiber).inv.app
        ((R J O d F.base.unop).obj x)).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom Z.base.unop
        ((O.obj.map G.base) (show O.obj.obj (op Y.base.unop) from F.fiber))
        ((R J O d G.base.unop).obj ((R J O d F.base.unop).obj x)) W
        (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x).toIso.hom.hom.hom.app (op W) q)) =
      moduleScalarGen d.hom Y.base.unop F.fiber ((R J O d F.base.unop).obj x)
        ((Over.map G.base.unop).obj W)
        (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x).toIso.hom.hom.hom.app (op W) q) := by
    refine Eq.trans (congrArg _ (scalarRestrictionIso_gen d.hom G.base.unop F.fiber
      ((R J O d F.base.unop).obj x) W _).symm) ?_
    exact congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom Y.base.unop F.fiber ((R J O d F.base.unop).obj x)
        ((Over.map G.base.unop).obj W)
        (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x).toIso.hom.hom.hom.app (op W) q)))
      ((scalarRestrictionIso d.hom G.base.unop F.fiber).hom_inv_id_app
        ((R J O d F.base.unop).obj x))
  have h4 := moduleScalar_map_gen d.hom Z.base.unop G.fiber
    ((scalarRestrictionIso d.hom G.base.unop F.fiber).inv.app ((R J O d F.base.unop).obj x)) W
    (moduleScalarGen d.hom Z.base.unop
      ((O.obj.map G.base) (show O.obj.obj (op Y.base.unop) from F.fiber))
      ((R J O d G.base.unop).obj ((R J O d F.base.unop).obj x)) W
      (((QuotientObject.pullbackCompIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) G.base.unop F.base.unop).hom.app x).toIso.hom.hom.hom.app (op W) q))
  have h5 := h4.trans (congrArg (moduleScalarGen d.hom Z.base.unop G.fiber _ W) hrho)
  exact (congrArg _ ((congrArg _ ((congrArg _ h1).trans h2)).trans h3)).trans h5

/-- The inverse comparison of the scalar diagram with the quotient diagram along a restriction
sends a section to the generator class for the scalar one. -/
private theorem scalarDiagramEta_inv_gen {U V : C} (f : V ⟶ U) (y : Q J O d U) (W : Over V)
    (p : y.torsor.sheaf.obj.obj (op ((Over.map f).obj W))) :
    (((scalarDiagramEta J O d).toStrongTrans.naturality f.op.toLoc).inv.toNatTrans.app
        y).toIso.hom.hom.hom.app (op W) p =
      moduleScalarGen d.hom V 1 ((R J O d f).obj y) W p := by
  change ((moduleScalarOne d.hom V).inv.app ((R J O d f).obj y)).toIso.hom.hom.hom.app (op W) p = _
  refine Eq.trans (congrArg _ (moduleScalarOne_hom_gen d.hom V ((R J O d f).obj y) W p).symm) ?_
  exact congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom V 1 ((R J O d f).obj y) W p))
    ((moduleScalarOne d.hom V).hom_inv_id_app ((R J O d f).obj y))

/-- The fibre of the pure scalar arrow of `s` is `s`. -/
private theorem scalarPureArrow_fiber (U : C) (s : O.obj.obj (op U)) :
    (show O.obj.obj (op U) from ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber) = s := by
  change (eqToHom _ ≫ (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star _ from s)) = _
  rw [eqToHom_singleObj]
  exact mul_one s

/-- The comparison of the action of a pure scalar with the scalar pushforward. -/
private def scalarDiagramSigma (U : C) (s : O.obj.obj (op U)) :
    ((scalarDiagram J O d).diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).toLoc).toFunctor ⋙
        ((scalarDiagramEta J O d).toStrongTrans.app ⟨op U⟩).toFunctor ≅
      ((scalarDiagramEta J O d).toStrongTrans.app ⟨op U⟩).toFunctor ⋙ moduleScalar d.hom U s :=
  Functor.rightUnitor (R J O d (𝟙 U) ⋙ S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber) ≪≫
    eqToIso (congrArg (fun z => R J O d (𝟙 U) ⋙ S J O d U z) (scalarPureArrow_fiber J O U s)) ≪≫
    Functor.isoWhiskerRight (QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U) (S J O d U s)

/-- The inverse of the pure scalar comparison on generator classes. -/
private theorem scalarDiagramSigma_inv_gen (U : C) (s : O.obj.obj (op U)) (x : Q J O d U) (W : Over U)
    (p : x.torsor.sheaf.obj.obj (op W)) :
    ((scalarDiagramSigma J O d U s).inv.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom U s x W p) =
      moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber ((R J O d (𝟙 U)).obj x) W
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app x).toIso.hom.hom.hom.app (op W) p) := by
  have H : R J O d (𝟙 U) ⋙ S J O d U s = R J O d (𝟙 U) ⋙ S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show (SingleObj.star (O.obj.obj (op U))) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber :=
    congrArg (fun z => R J O d (𝟙 U) ⋙ S J O d U z) (scalarPureArrow_fiber J O U s).symm
  have h1 := moduleScalar_map_gen d.hom U s ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app x) W p
  have h2 := scalarRestrict_eqToHom_gen J O d (g := 𝟙 U) rfl
    (scalarPureArrow_fiber J O U s).symm H x W
    (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app x).toIso.hom.hom.hom.app (op W) p)
  rw [eqToHom_refl, op_id, x.torsor.sheaf.obj.map_id] at h2
  exact (congrArg _ h1).trans h2

/-- The contracted-product comparison of restriction followed by scalar pushforward on generator
classes. -/
private theorem scalarDiagram_contracted_gen (U : C) (z : O.obj.obj (op U)) :
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map d.hom)) c
    letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
      fun c => Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
    letI : ∀ {c e : C} (f : e ⟶ c), (R J O d f).Monoidal :=
      fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
        f.op.toLoc
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar d.hom c s).Braided :=
      scalarChosenBraided d.hom
    ∀ (x y : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
      (q : y.torsor.sheaf.obj.obj (op W))
      (a : ((moduleScalar d.hom U z).obj ((R J O d (𝟙 U)).obj x)).torsor.sheaf.obj.obj (op W))
      (b : ((moduleScalar d.hom U z).obj ((R J O d (𝟙 U)).obj y)).torsor.sheaf.obj.obj (op W))
      (c : ((moduleScalar d.hom U z).obj
        ((R J O d (𝟙 U)).obj (x ⊗ y))).torsor.sheaf.obj.obj (op W)),
      a = moduleScalarGen d.hom U z ((R J O d (𝟙 U)).obj x) W
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
          x).toIso.hom.hom.hom.app (op W) p) →
      b = moduleScalarGen d.hom U z ((R J O d (𝟙 U)).obj y) W
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
          y).toIso.hom.hom.hom.app (op W) q) →
      c = moduleScalarGen d.hom U z ((R J O d (𝟙 U)).obj (x ⊗ y)) W
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
          (x ⊗ y)).toIso.hom.hom.hom.app (op W)
            (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d.hom) U x y W p q)) →
      ((moduleScalar d.hom U z).map
          (Functor.LaxMonoidal.μ (R J O d (𝟙 U)) x y)).toIso.hom.hom.hom.app (op W)
        ((Functor.LaxMonoidal.μ (moduleScalar d.hom U z) ((R J O d (𝟙 U)).obj x)
            ((R J O d (𝟙 U)).obj y)).toIso.hom.hom.hom.app (op W)
          (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d.hom) U _ _ W a b)) =
        c := by
  letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
    fun c => Classical.choose (abelianQuotientStack_picardStructure J _ _
      ((SheafOfModules.toSheaf O).map d.hom)) c
  letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
    fun c => Classical.choose (Classical.choose_spec
      (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map d.hom))) c
  letI : ∀ {c e : C} (f : e ⟶ c), (R J O d f).Monoidal :=
    fun f => quotientPicardRestriction J (Arrow.mk ((SheafOfModules.toSheaf O).map d.hom))
      f.op.toLoc
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (moduleScalar d.hom c s).Braided :=
    scalarChosenBraided d.hom
  intro x y W p q a b c ha hb hc
  subst ha hb hc
  have h1 := scalarChosenBraided_zero d.hom U z ((R J O d (𝟙 U)).obj x)
    ((R J O d (𝟙 U)).obj y) W
    (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op W) p)
    (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      y).toIso.hom.hom.hom.app (op W) q)
  refine Eq.trans (congrArg _ h1) ?_
  refine Eq.trans (moduleScalar_map_gen d.hom U z
    (Functor.LaxMonoidal.μ (R J O d (𝟙 U)) x y) W _) ?_
  refine congrArg (moduleScalarGen d.hom U z ((R J O d (𝟙 U)).obj (x ⊗ y)) W) ?_
  refine Eq.trans (quotientPicardRestriction_section d.hom (𝟙 U) x y W _ _) ?_
  refine Eq.trans (congrArg₂
    (quotientPicardSection J _ _ ((SheafOfModules.toSheaf O).map d.hom) U x y
      ((Over.map (𝟙 U)).obj W))
    (pullbackIdIso_inv_sec J O d U x W p) (pullbackIdIso_inv_sec J O d U y W q)) ?_
  refine Eq.trans ?_ (pullbackIdIso_inv_sec J O d U (x ⊗ y) W _).symm
  exact (((quotientPicardSection_spec (J := J)
    (A := (SheafOfModules.toSheaf O).obj d.left) (B := (SheafOfModules.toSheaf O).obj d.right)
    (d := (SheafOfModules.toSheaf O).map d.hom)).1 U).1 x y ((Over.mapId U).hom.app W) p q).symm

/-- The scalar diagram with its comparison presents the arrow of sheaves of modules. -/
theorem scalarDiagram_isScalarPicardDiagram :
    IsScalarPicardDiagram d (scalarDiagram J O d) (scalarDiagramTransition J O d)
      (scalarDiagramEta J O d) :=
  ⟨scalarDiagram_monoidalCoherences J O d, scalarDiagramEta_isEquivalence J O d,
    fun U s => ⟨sliceSMul_comm d.hom U s,
      ⟨scalarDiagramSigma J O d U s ≪≫ Functor.isoWhiskerLeft _
        (eqToIso (moduleScalar_eq_pushforward d.hom U s))⟩⟩⟩

/-- Pure scalar arrows commute with pure restriction. -/
private theorem scalarPureArrow_restrict {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U)) :
    (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s) ≫
        (multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op =
      (multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op ≫
        (Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s)) := by
  let F1 : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶
      (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) :=
    (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)
  let G1 := (multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op
  let G2 : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) ⟶
      (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) :=
    (Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from
        O.obj.map f.op s)
  change F1 ≫ G1 = G1 ≫ G2
  refine Grothendieck.ext _ _ ?_ ?_
  · change 𝟙 (op U) ≫ f.op = f.op ≫ 𝟙 (op V)
    rw [Category.id_comp, Category.comp_id]
  · have h1 : (show O.obj.obj (op V) from (F1 ≫ G1).fiber) =
        (show O.obj.obj (op V) from (G1 ≫ G2).fiber) := by
      refine (scalarAction_fiber_comp O.obj F1 G1).trans
        (Eq.trans ?_ (scalarAction_fiber_comp O.obj G1 G2).symm)
      change (1 : O.obj.obj (op V)) *
          O.obj.map f.op (show O.obj.obj (op U) from F1.fiber) =
        (show O.obj.obj (op V) from G2.fiber) *
          O.obj.map (𝟙 (op V)) (1 : O.obj.obj (op V))
      rw [show (show O.obj.obj (op U) from F1.fiber) = s from scalarPureArrow_fiber J O U s,
        show (show O.obj.obj (op V) from G2.fiber) = O.obj.map f.op s from
          scalarPureArrow_fiber J O V _, map_one, one_mul, mul_one]
    refine (congrArg (fun z => z ≫ (F1 ≫ G1).fiber) (eqToHom_singleObj _)).trans ?_
    exact (mul_one (show O.obj.obj (op V) from (F1 ≫ G1).fiber)).trans h1

/-- The identity comparison of the scalar action on generator classes. -/
private theorem scalarDiagram_unit_core (U : C) {z : O.obj.obj (op U)} (hz : z = 1)
    (H : R J O d (𝟙 U) ⋙ S J O d U z = R J O d (𝟙 U) ⋙ S J O d U 1)
    (x : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((eqToHom H).app x ≫ (scalarActionTid O.obj _ (moduleScalarAction J O d)
        ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U))).hom.app x).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom U z ((R J O d (𝟙 U)).obj x) W
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op W) p)) = p := by
  refine Eq.trans (scalarRestrict_eqToHom_comp_gen J O d (g := 𝟙 U) (g' := 𝟙 U) rfl hz H x
    _ W _) ?_
  rw [eqToHom_refl, op_id, x.torsor.sheaf.obj.map_id]
  refine Eq.trans (congrArg
    (fun φ : (scalarActionT O.obj _ (moduleScalarAction J O d)
        (𝟙 ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U)))).obj x ⟶ x =>
      φ.toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom U 1 ((R J O d (𝟙 U)).obj x) W
          (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
            x).toIso.hom.hom.hom.app (op W) p)))
    (scalarActionTid_hom_app O.obj _ (moduleScalarAction J O d)
      ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U)) x)) ?_
  have h1 := moduleScalar_map_gen d.hom U 1
    ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).hom.app x) W
    (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op W) p)
  have h2 : ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom)
        U).hom.app x).toIso.hom.hom.hom.app (op W)
      (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
        x).toIso.hom.hom.hom.app (op W) p) = p :=
    congrArg (fun φ : x ⟶ x => φ.toIso.hom.hom.hom.app (op W) p)
      ((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom)
        U).inv_hom_id_app x)
  exact (congrArg (((moduleScalarOne d.hom U).hom.app x).toIso.hom.hom.hom.app (op W))
    (h1.trans (congrArg (moduleScalarGen d.hom U 1 x W) h2))).trans
    (moduleScalarOne_hom_gen d.hom U x W p)

/-- The identity constraint of the scalar diagram is the identity comparison of the scalar
action. -/
private theorem scalarDiagram_mapId_eq (X : Grothendieck (scalarMonoids O.obj)) :
    Cat.Hom.toNatIso ((scalarDiagram J O d).diagram.mapId ⟨X⟩) =
      scalarActionTid O.obj _ (moduleScalarAction J O d) X := by
  exact Cat.Hom.toNatIso_isoMk _

/-- The unit clause on generator classes. -/
private theorem scalarDiagram_unit_gen (U : C)
    (e : (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from (1 : O.obj.obj (op U))) = 𝟙 ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U)))
    (x : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((eqToIso (congrArg (fun z : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶
          (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) => ((scalarDiagram J O d).diagram.map z.toLoc).toFunctor) e) ≪≫
      Cat.Hom.toNatIso ((scalarDiagram J O d).diagram.mapId ⟨(multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U)⟩)).hom.app
        x).toIso.hom.hom.hom.app (op W)
      (((scalarDiagramSigma J O d U (1 : O.obj.obj (op U))).inv.app x).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom U (1 : O.obj.obj (op U)) x W p)) = p := by
  refine Eq.trans (congrArg _ (scalarDiagramSigma_inv_gen J O d U 1 x W p)) ?_
  have H : R J O d (𝟙 U) ⋙ S J O d U (show O.obj.obj (op U) from
    ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from
        (1 : O.obj.obj (op U)))).fiber) =
      scalarActionT O.obj _ (moduleScalarAction J O d)
        (𝟙 ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U))) :=
    congrArg (fun z : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) =>
      ((scalarDiagram J O d).diagram.map z.toLoc).toFunctor) e
  refine Eq.trans (congrArg
    (fun i : scalarActionT O.obj _ (moduleScalarAction J O d) (𝟙 ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U))) ≅
        𝟭 (Q J O d U) =>
      ((eqToIso H ≪≫ i).hom.app x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom U (show O.obj.obj (op U) from
    ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from
        (1 : O.obj.obj (op U)))).fiber)
          ((R J O d (𝟙 U)).obj x) W
          (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
            x).toIso.hom.hom.hom.app (op W) p)))
    (scalarDiagram_mapId_eq J O d ((multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U)))) ?_
  exact scalarDiagram_unit_core J O d U (scalarPureArrow_fiber J O U 1) H x W p

/-- The composition comparison of the scalar action on the generator classes of a product. -/
private theorem scalarDiagram_prod_core (U : C) (s t : O.obj.obj (op U))
    {z : O.obj.obj (op U)}
    (hz : z = (show O.obj.obj (op U) from
      (((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)) ≫
        ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))).fiber))
    (H : R J O d (𝟙 U) ⋙ S J O d U z =
      R J O d (𝟙 U ≫ 𝟙 U) ⋙ S J O d U (show O.obj.obj (op U) from
        (((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)) ≫
          ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))).fiber))
    (x : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((eqToHom H).app x ≫ (scalarActionTcomp O.obj _ (moduleScalarAction J O d)
        ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t))
        ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))).hom.app x).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom U z ((R J O d (𝟙 U)).obj x) W
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op W) p)) =
    moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber
      ((R J O d (𝟙 U)).obj ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber).obj
        ((R J O d (𝟙 U)).obj x))) W
      (moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber
        ((R J O d (𝟙 U)).obj x) ((Over.map (𝟙 U)).obj W)
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      ((R J O d (𝟙 U)).obj x)).toIso.hom.hom.hom.app (op W) (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op W) p))) := by
  refine Eq.trans (scalarRestrict_eqToHom_comp_gen J O d (g := 𝟙 U) (g' := 𝟙 U ≫ 𝟙 U)
    (show 𝟙 U = 𝟙 U ≫ 𝟙 U from (Category.id_comp _).symm) hz H x _ W _) ?_
  refine Eq.trans (scalarDiagram_tcomp_gen J O d
    ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t))
    ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)) x W _) ?_
  refine congrArg (moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber
    ((R J O d (𝟙 U)).obj ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber).obj
      ((R J O d (𝟙 U)).obj x))) W) ?_
  refine congrArg (moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber
    ((R J O d (𝟙 U)).obj x) ((Over.map (𝟙 U)).obj W)) ?_
  refine Eq.trans ?_ (pullbackIdIso_inv_sec J O d U ((R J O d (𝟙 U)).obj x) W _).symm
  refine Eq.trans (pullbackCompIso_hom_sec J O d (𝟙 U) (𝟙 U) x W _) ?_
  refine Eq.symm ?_
  rw [pullbackIdIso_inv_sec J O d U x W p]
  change x.torsor.sheaf.obj.map ((Over.map (𝟙 U)).map ((Over.mapId U).hom.app W)).op
      (x.torsor.sheaf.obj.map ((Over.mapId U).hom.app W).op p) =
    x.torsor.sheaf.obj.map ((Over.mapComp (𝟙 U) (𝟙 U)).inv.app W).op
      (x.torsor.sheaf.obj.map (eqToHom (show (Over.map (𝟙 U ≫ 𝟙 U)).obj W =
          (Over.map (𝟙 U)).obj W by rw [Category.id_comp])).op
        (x.torsor.sheaf.obj.map ((Over.mapId U).hom.app W).op p))
  simp only [← Functor.map_comp_apply, ← op_comp]
  refine presheaf_map_over_ext _ _ _ ?_ p
  simp

/-- The product clause on generator classes. -/
private theorem scalarDiagram_prod_gen (U : C) (s t : O.obj.obj (op U))
    (e : (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from (s * t)) =
      (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t) ≫
        (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))
    (x : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((eqToIso (congrArg (fun z : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶
          (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) => ((scalarDiagram J O d).diagram.map z.toLoc).toFunctor) e) ≪≫
      Cat.Hom.toNatIso ((scalarDiagram J O d).diagram.mapComp
        ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).toLoc
        ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).toLoc)).hom.app x).toIso.hom.hom.hom.app (op W)
      (((scalarDiagramSigma J O d U (s * t)).inv.app x).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom U (s * t) x W p)) =
    (((scalarDiagramSigma J O d U s).inv.app ((((scalarDiagram J O d).diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).toLoc).toFunctor).obj x)).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom U s ((((scalarDiagram J O d).diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).toLoc).toFunctor).obj x) W (((scalarDiagramSigma J O d U t).inv.app x).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom U t x W p)))) := by
  refine Eq.trans (congrArg _ (scalarDiagramSigma_inv_gen J O d U (s * t) x W p)) ?_
  refine Eq.trans (scalarDiagram_prod_core J O d U s t
    (congrArg (fun m : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) =>
      (show O.obj.obj (op U) from m.fiber)) e)
    (congrArg (fun z : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) =>
        ((scalarDiagram J O d).diagram.map z.toLoc).toFunctor) e) x W p) ?_
  refine Eq.symm (Eq.trans (congrArg (fun r =>
      ((scalarDiagramSigma J O d U s).inv.app
        ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber).obj ((R J O d (𝟙 U)).obj x))).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom U s
          ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber).obj ((R J O d (𝟙 U)).obj x)) W r))
    (scalarDiagramSigma_inv_gen J O d U t x W p)) ?_)
  refine Eq.trans (scalarDiagramSigma_inv_gen J O d U s _ W _) ?_
  refine congrArg (moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber
    ((R J O d (𝟙 U)).obj ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber).obj
      ((R J O d (𝟙 U)).obj x))) W) ?_
  exact pullbackIdIso_inv_gen J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)).fiber
    ((R J O d (𝟙 U)).obj x) W _

/-- Commuting a pure scalar past a restriction on generator classes. -/
private theorem scalarDiagram_res_core {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U))
    (hfib : (show O.obj.obj (op V) from
        (((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)) ≫
          ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op)).fiber) =
      (show O.obj.obj (op V) from
        (((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op) ≫
          ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s)))).fiber))
    (H : R J O d (f ≫ 𝟙 U) ⋙ S J O d V (show O.obj.obj (op V) from
        (((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)) ≫
          ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op)).fiber) =
      R J O d (𝟙 V ≫ f) ⋙ S J O d V (show O.obj.obj (op V) from
        (((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op) ≫
          ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s)))).fiber))
    (x : Q J O d U) (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))) :
    ((scalarActionTcomp O.obj _ (moduleScalarAction J O d)
          ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))
          ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op)).inv.app x ≫
        (eqToHom H).app x ≫
          (scalarActionTcomp O.obj _ (moduleScalarAction J O d) ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op)
            ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s)))).hom.app x).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom V 1
        ((R J O d f).obj ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber).obj ((R J O d (𝟙 U)).obj x))) W
        (moduleScalarGen d.hom U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber ((R J O d (𝟙 U)).obj x)
          ((Over.map f).obj W) (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op ((Over.map f).obj W)) p))) =
    moduleScalarGen d.hom V ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s))).fiber
      ((R J O d (𝟙 V)).obj ((S J O d V 1).obj ((R J O d f).obj x))) W
      (moduleScalarGen d.hom V 1 ((R J O d f).obj x) ((Over.map (𝟙 V)).obj W)
        (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) V).inv.app
      ((R J O d f).obj x)).toIso.hom.hom.hom.app (op W) p)) := by
  let F1 : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) :=
    ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))
  let G1 := ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op)
  let G2 : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) :=
    ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s)))
  have hbase : G1.base.unop ≫ F1.base.unop = G2.base.unop ≫ G1.base.unop := by
    change f ≫ 𝟙 U = 𝟙 V ≫ f
    rw [Category.id_comp, Category.comp_id]
  let q : x.torsor.sheaf.obj.obj (op ((Over.map (G1.base.unop ≫ F1.base.unop)).obj W)) :=
    x.torsor.sheaf.obj.map (eqToHom (show (Over.map (f ≫ 𝟙 U)).obj W = (Over.map f).obj W by
      rw [Category.comp_id])).op p
  have hin : moduleScalarGen d.hom V 1
        ((R J O d f).obj ((S J O d U F1.fiber).obj ((R J O d (𝟙 U)).obj x))) W
        (moduleScalarGen d.hom U F1.fiber ((R J O d (𝟙 U)).obj x)
          ((Over.map f).obj W) (((QuotientObject.pullbackIdIso J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).inv.app
      x).toIso.hom.hom.hom.app (op ((Over.map f).obj W)) p)) =
      ((scalarActionTcomp O.obj _ (moduleScalarAction J O d) F1 G1).hom.app
          x).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom V (F1 ≫ G1).fiber
          ((R J O d (G1.base.unop ≫ F1.base.unop)).obj x) W q) := by
    refine Eq.symm (Eq.trans (scalarDiagram_tcomp_gen J O d F1 G1 x W q) ?_)
    refine congrArg (moduleScalarGen d.hom V 1
      ((R J O d f).obj ((S J O d U F1.fiber).obj ((R J O d (𝟙 U)).obj x))) W) ?_
    refine congrArg (moduleScalarGen d.hom U F1.fiber ((R J O d (𝟙 U)).obj x)
      ((Over.map f).obj W)) ?_
    refine Eq.trans (pullbackCompIso_hom_sec J O d f (𝟙 U) x W q) ?_
    refine Eq.trans ?_ (pullbackIdIso_inv_sec J O d U x ((Over.map f).obj W) p).symm
    change x.torsor.sheaf.obj.map ((Over.mapComp f (𝟙 U)).inv.app W).op
        (x.torsor.sheaf.obj.map (eqToHom (show (Over.map (f ≫ 𝟙 U)).obj W =
          (Over.map f).obj W by rw [Category.comp_id])).op p) =
      x.torsor.sheaf.obj.map ((Over.mapId U).hom.app ((Over.map f).obj W)).op p
    simp only [← Functor.map_comp_apply, ← op_comp]
    refine presheaf_map_over_ext _ _ _ ?_ p
    simp
  refine Eq.trans (congrArg _ hin) ?_
  refine Eq.trans (congrArg (fun φ => φ.toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom V (F1 ≫ G1).fiber
        ((R J O d (G1.base.unop ≫ F1.base.unop)).obj x) W q))
    ((scalarActionTcomp O.obj _ (moduleScalarAction J O d) F1 G1).hom_inv_id_app_assoc x
      ((eqToHom H).app x ≫
        (scalarActionTcomp O.obj _ (moduleScalarAction J O d) G1 G2).hom.app x))) ?_
  refine Eq.trans (scalarRestrict_eqToHom_comp_gen J O d
    (g := G1.base.unop ≫ F1.base.unop) (g' := G2.base.unop ≫ G1.base.unop) hbase hfib H x
    ((scalarActionTcomp O.obj _ (moduleScalarAction J O d) G1 G2).hom.app x) W q) ?_
  refine Eq.trans (scalarDiagram_tcomp_gen J O d G1 G2 x W _) ?_
  refine congrArg (moduleScalarGen d.hom V G2.fiber
    ((R J O d (𝟙 V)).obj ((S J O d V 1).obj ((R J O d f).obj x))) W) ?_
  refine congrArg (moduleScalarGen d.hom V 1 ((R J O d f).obj x)
    ((Over.map (𝟙 V)).obj W)) ?_
  refine Eq.trans ?_ (pullbackIdIso_inv_sec J O d V ((R J O d f).obj x) W p).symm
  refine Eq.trans (pullbackCompIso_hom_sec J O d (𝟙 V) f x W _) ?_
  refine Eq.symm ?_
  change x.torsor.sheaf.obj.map ((Over.map f).map ((Over.mapId V).hom.app W)).op p =
    x.torsor.sheaf.obj.map ((Over.mapComp (𝟙 V) f).inv.app W).op
      (x.torsor.sheaf.obj.map (eqToHom (show (Over.map (𝟙 V ≫ f)).obj W =
          (Over.map (f ≫ 𝟙 U)).obj W by rw [Category.comp_id, Category.id_comp])).op
        (x.torsor.sheaf.obj.map (eqToHom (show (Over.map (f ≫ 𝟙 U)).obj W =
          (Over.map f).obj W by rw [Category.comp_id])).op p))
  simp only [← Functor.map_comp_apply, ← op_comp]
  refine presheaf_map_over_ext _ _ _ ?_ p
  simp

/-- The restriction clause on generator classes. -/
private theorem scalarDiagram_res_gen {U V : C} (f : V ⟶ U) (s : O.obj.obj (op U))
    (e : (Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s) ≫
        (multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op =
      (multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op ≫
        (Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s)))
    (x : Q J O d U) (W : Over V) (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W))) :
    (((Cat.Hom.toNatIso ((scalarDiagram J O d).diagram.mapComp
          ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).toLoc ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op).toLoc)).symm ≪≫
      eqToIso (congrArg (fun z : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶
          (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) => ((scalarDiagram J O d).diagram.map z.toLoc).toFunctor) e) ≪≫
      Cat.Hom.toNatIso ((scalarDiagram J O d).diagram.mapComp ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op).toLoc
        ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s))).toLoc)).hom.app x).toIso.hom.hom.hom.app (op W)
      (((((scalarDiagramEta J O d).toStrongTrans.naturality f.op.toLoc).inv.toNatTrans.app ((((scalarDiagram J O d).diagram.map ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).toLoc).toFunctor).obj x))).toIso.hom.hom.hom.app (op W)
        (((scalarDiagramSigma J O d U s).inv.app x).toIso.hom.hom.hom.app (op ((Over.map f).obj W))
      (moduleScalarGen d.hom U s x ((Over.map f).obj W) p))) =
    (((scalarDiagramSigma J O d V (O.obj.map f.op s)).inv.app ((((scalarDiagram J O d).diagram.map ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op).toLoc).toFunctor).obj x)).toIso.hom.hom.hom.app (op W)
      (moduleScalarGen d.hom V (O.obj.map f.op s) ((((scalarDiagram J O d).diagram.map ((multiplicativeScalarRestrictionSection O.obj).toFunctor.map f.op).toLoc).toFunctor).obj x) W (((((scalarDiagramEta J O d).toStrongTrans.naturality f.op.toLoc).inv.toNatTrans.app x)).toIso.hom.hom.hom.app (op W) p))) := by
  refine Eq.trans (congrArg _ (Eq.trans (scalarDiagramEta_inv_gen J O d f _ W _)
    (congrArg (moduleScalarGen d.hom V 1
      ((R J O d f).obj ((S J O d U ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber).obj ((R J O d (𝟙 U)).obj x))) W)
      (scalarDiagramSigma_inv_gen J O d U s x ((Over.map f).obj W) p)))) ?_
  refine Eq.trans (scalarDiagram_res_core J O d f s
    (congrArg (fun m : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) =>
      (show O.obj.obj (op V) from m.fiber)) e)
    (congrArg (fun z : (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op U) ⟶ (multiplicativeScalarRestrictionSection O.obj).toFunctor.obj (op V) =>
        ((scalarDiagram J O d).diagram.map z.toLoc).toFunctor) e) x W p) ?_
  refine Eq.symm (Eq.trans (congrArg (fun r =>
      ((scalarDiagramSigma J O d V (O.obj.map f.op s)).inv.app
        ((S J O d V 1).obj ((R J O d f).obj x))).toIso.hom.hom.hom.app (op W)
        (moduleScalarGen d.hom V (O.obj.map f.op s)
          ((S J O d V 1).obj ((R J O d f).obj x)) W r))
    (scalarDiagramEta_inv_gen J O d f x W p)) ?_)
  refine Eq.trans (scalarDiagramSigma_inv_gen J O d V (O.obj.map f.op s) _ W _) ?_
  refine congrArg (moduleScalarGen d.hom V ((Grothendieck.ι (scalarMonoids O.obj) (op V)).map
      (show SingleObj.star (O.obj.obj (op V)) ⟶ SingleObj.star (O.obj.obj (op V)) from (O.obj.map f.op s))).fiber
    ((R J O d (𝟙 V)).obj ((S J O d V 1).obj ((R J O d f).obj x))) W) ?_
  exact pullbackIdIso_inv_gen J O d V 1 ((R J O d f).obj x) W p

/-- The scalar diagram is a coherent scalar presentation of the arrow of sheaves of modules. -/
theorem scalarDiagram_coherentPresentation :
    CoherentScalarPicardPresentation d (scalarDiagram J O d) (scalarDiagramTransition J O d)
      (scalarDiagramEta J O d) := by
  refine ⟨scalarDiagram_isScalarPicardDiagram J O d,
    ⟨scalarDiagramSigma J O d, ?unit, ?prod, ?res, ?contr⟩⟩
  case unit =>
    refine fun U => ⟨(Grothendieck.ι (scalarMonoids O.obj) (op U)).map_id
      (SingleObj.star (O.obj.obj (op U))), ?_⟩
    refine fun (x : Q J O d U) W p => ?_
    exact scalarDiagram_unit_gen J O d U
      ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map_id
        (SingleObj.star (O.obj.obj (op U)))) x W p
  case prod =>
    refine fun U s t => ⟨(Grothendieck.ι (scalarMonoids O.obj) (op U)).map_comp
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)
      (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s), ?_⟩
    refine fun (x : Q J O d U) W p => ?_
    exact scalarDiagram_prod_gen J O d U s t
      ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map_comp
        (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from t)
        (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s))
      x W p
  case res =>
    refine fun {U V} f s => ⟨scalarPureArrow_restrict J O f s, ?_⟩
    refine fun (x : Q J O d U) W p => ?_
    exact scalarDiagram_res_gen J O d f s (scalarPureArrow_restrict J O f s) x W p
  case contr =>
    refine fun U s => ?_
    refine fun x y W p q => ?_
    exact scalarDiagram_contracted_gen J O d U
      ((Grothendieck.ι (scalarMonoids O.obj) (op U)).map
        (show SingleObj.star (O.obj.obj (op U)) ⟶ SingleObj.star (O.obj.obj (op U)) from s)).fiber
      x y W p q _ _ _ (scalarDiagramSigma_inv_gen J O d U s x W p)
      (scalarDiagramSigma_inv_gen J O d U s y W q)
      (scalarDiagramSigma_inv_gen J O d U s _ W _)

end HodgeAtoms.Stack
