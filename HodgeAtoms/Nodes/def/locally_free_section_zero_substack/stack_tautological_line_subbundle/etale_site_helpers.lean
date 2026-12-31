module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

lemma etaleSiteHomToCoGroth_naturality
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (f : W ⟶ U) {j j' : W.V.obj.Elements} (g : j ⟶ j') :
    etaleElemHomToCoGroth W g ≫ etaleSiteHomToCoGroth f j =
      etaleSiteHomToCoGroth f j' ≫
        etaleElemHomToCoGroth U ((NatTrans.mapElements f.φ.hom).map g) := by
  cases j with | @mk T x =>
  cases j' with | @mk T' x' =>
  cases g with | mk u' hu' =>
  change T ⟶ T' at u'
  change W.V.obj.map u' x = x' at hu'
  subst hu'
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  have hnat := EtaleSiteHom.α_naturality f u' x
  let F := Y.toSchPseudofunctor
  let zT : F.obj ⟨T⟩ := (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (f.φ.hom.app T x)))
  -- The unit constraints, read off from the category laws of the CoGrothendieck construction.
  have hL0 := Pseudofunctor.CoGrothendieck.Hom.congr (Category.comp_id
    (show (⟨unop T', (F.map u'.toLoc).toFunctor.obj zT⟩ : F.CoGrothendieck) ⟶ ⟨unop T, zT⟩ from
      ⟨u'.unop, 𝟙 _⟩))
  have hL : (F.map u'.toLoc).toFunctor.map ((F.mapId ⟨T⟩).inv.toNatTrans.app zT) ≫
      (F.mapComp (𝟙 T).toLoc u'.toLoc).inv.toNatTrans.app zT = eqToHom (by simp) :=
    (Category.id_comp _).symm.trans (hL0.trans (Category.id_comp _))
  let zT' : F.obj ⟨T'⟩ := (U.v.app ⟨T'⟩).toFunctor.obj
    (ULift.up (Discrete.mk (f.φ.hom.app T' (W.V.obj.map u' x))))
  let B : zT' ⟶ (F.map u'.toLoc).toFunctor.obj zT :=
    (etaleElemHomToCoGroth U ((NatTrans.mapElements f.φ.hom).map
      (⟨u', rfl⟩ : (⟨x⟩ : W.V.obj.Elements) ⟶ ⟨W.V.obj.map u' x⟩))).fiber
  have hR0 := Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp
    (show (⟨unop T', zT'⟩ : F.CoGrothendieck) ⟶ ⟨unop T, zT⟩ from ⟨u'.unop, B⟩))
  have hR : (F.mapId ⟨T'⟩).inv.toNatTrans.app zT' ≫
      (F.map (𝟙 T').toLoc).toFunctor.map B ≫
        (F.mapComp u'.toLoc (𝟙 T').toLoc).inv.toNatTrans.app zT = B ≫ eqToHom (by simp) :=
    hR0
  let A := (etaleElemHomToCoGroth W
    (⟨u', rfl⟩ : (⟨x⟩ : W.V.obj.Elements) ⟶ ⟨W.V.obj.map u' x⟩)).fiber
  have hA : A = (W.v.naturality u'.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) :=
    (congrArg (· ≫ (W.v.naturality u'.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
      (CategoryTheory.Functor.map_id (W.v.app ⟨T'⟩).toFunctor _)).trans (Category.id_comp _)
  change A ≫
      (F.map u'.toLoc).toFunctor.map ((f.α T x).hom ≫ (F.mapId ⟨T⟩).inv.toNatTrans.app zT) ≫
        (F.mapComp (𝟙 T).toLoc u'.toLoc).inv.toNatTrans.app zT =
    (((f.α T' (W.V.obj.map u' x)).hom ≫ (F.mapId ⟨T'⟩).inv.toNatTrans.app zT') ≫
      (F.map (𝟙 T').toLoc).toFunctor.map B ≫
        (F.mapComp u'.toLoc (𝟙 T').toLoc).inv.toNatTrans.app zT) ≫ eqToHom _
  have hRHS : ((f.α T' (W.V.obj.map u' x)).hom ≫ (F.mapId ⟨T'⟩).inv.toNatTrans.app zT') ≫
      (F.map (𝟙 T').toLoc).toFunctor.map B ≫
        (F.mapComp u'.toLoc (𝟙 T').toLoc).inv.toNatTrans.app zT =
      (f.α T' (W.V.obj.map u' x)).hom ≫ B ≫ eqToHom (by simp) :=
    (Category.assoc _ _ _).trans (congrArg ((f.α T' (W.V.obj.map u' x)).hom ≫ ·) hR)
  have hnat' : (W.v.naturality u'.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      (F.map u'.toLoc).toFunctor.map (f.α T x).hom = (f.α T' (W.V.obj.map u' x)).hom ≫ B := hnat
  have hmap : (F.map u'.toLoc).toFunctor.map
        ((f.α T x).hom ≫ (F.mapId ⟨T⟩).inv.toNatTrans.app zT) =
      (F.map u'.toLoc).toFunctor.map (f.α T x).hom ≫
        (F.map u'.toLoc).toFunctor.map ((F.mapId ⟨T⟩).inv.toNatTrans.app zT) :=
    CategoryTheory.Functor.map_comp _ _ _
  have hLHS : A ≫
      (F.map u'.toLoc).toFunctor.map ((f.α T x).hom ≫ (F.mapId ⟨T⟩).inv.toNatTrans.app zT) ≫
        (F.mapComp (𝟙 T).toLoc u'.toLoc).inv.toNatTrans.app zT =
      ((f.α T' (W.V.obj.map u' x)).hom ≫ B) ≫ eqToHom (by simp) := by
    refine (congrArg (A ≫ ·) ((congrArg (· ≫ _) hmap).trans ((Category.assoc _ _ _).trans
      (congrArg ((F.map u'.toLoc).toFunctor.map (f.α T x).hom ≫ ·) hL)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ eqToHom _) ((congrArg (· ≫ _) hA).trans hnat')
  refine hLHS.trans (Eq.trans ?_ (congrArg (· ≫ eqToHom _) hRHS).symm)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg ((f.α T' (W.V.obj.map u' x)).hom ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (B ≫ ·) (eqToHom_trans _ _).symm

end EtaleRestriction

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

lemma etaleSiteHomToCoGroth_id
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements) :
    etaleSiteHomToCoGroth (𝟙 U) j = 𝟙 (etaleElemToCoGroth U j) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have hid : (EtaleSiteHom.α (𝟙 U) j.1 j.2).hom = 𝟙 _ :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk j.2)))
      (Pseudofunctor.StrongTrans.isoApp_hom (EtaleSiteHom.iso (𝟙 U)) ⟨j.1⟩)
  change (EtaleSiteHom.α (𝟙 U) j.1 j.2).hom ≫
      (Y.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ =
    (Y.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ ≫ eqToHom rfl
  rw [hid, eqToHom_refl, Category.comp_id]
  exact Category.id_comp _

end EtaleRestriction

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

lemma etaleSiteHomToCoGroth_comp
    {W V U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (f : W ⟶ V) (h : V ⟶ U) (j : W.V.obj.Elements) :
    etaleSiteHomToCoGroth (f ≫ h) j =
      etaleSiteHomToCoGroth f j ≫
        etaleSiteHomToCoGroth h ((NatTrans.mapElements f.φ.hom).obj j) := by
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  have hα : (EtaleSiteHom.α (f ≫ h) j.1 j.2).hom =
      (EtaleSiteHom.α f j.1 j.2).hom ≫
        (EtaleSiteHom.α h ((NatTrans.mapElements f.φ.hom).obj j).1
          ((NatTrans.mapElements f.φ.hom).obj j).2).hom := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (EtaleSiteHom.ofComponents (EtaleSiteHom.φ f ≫ EtaleSiteHom.φ h)
        (fun T x => EtaleSiteHom.α f T x ≪≫ EtaleSiteHom.α h T ((EtaleSiteHom.φ f).hom.app T x))
        _).iso ⟨j.1⟩)).hom.app (ULift.up (Discrete.mk j.2)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  let F := Y.toSchPseudofunctor
  let y := etaleElemToCoGroth V ((NatTrans.mapElements f.φ.hom).obj j)
  let x := etaleElemToCoGroth U ((NatTrans.mapElements h.φ.hom).obj
    ((NatTrans.mapElements f.φ.hom).obj j))
  let M := (F.map (𝟙 (⟨j.1⟩ : LocallyDiscrete Schemeᵒᵖ))).toFunctor
  let η := (F.mapId (⟨j.1⟩ : LocallyDiscrete Schemeᵒᵖ)).inv.toNatTrans
  let c := (F.mapComp (𝟙 (⟨j.1⟩ : LocallyDiscrete Schemeᵒᵖ))
    (𝟙 (⟨j.1⟩ : LocallyDiscrete Schemeᵒᵖ))).inv.toNatTrans.app x.fiber
  let p := (EtaleSiteHom.α f j.1 j.2).hom
  let q := (EtaleSiteHom.α h ((NatTrans.mapElements f.φ.hom).obj j).1
    ((NatTrans.mapElements f.φ.hom).obj j).2).hom
  have hcomp : η.app x.fiber ≫ M.map (η.app x.fiber) ≫ c =
      η.app x.fiber ≫ eqToHom (by simp) :=
    Pseudofunctor.CoGrothendieck.Hom.congr (Category.id_comp (𝟙 x))
  have hnat : q ≫ η.app x.fiber = η.app y.fiber ≫ M.map q := η.naturality q
  have hmap : M.map (q ≫ η.app x.fiber) = M.map q ≫ M.map (η.app x.fiber) :=
    M.map_comp q (η.app x.fiber)
  change (EtaleSiteHom.α (f ≫ h) j.1 j.2).hom ≫ η.app x.fiber =
    ((p ≫ η.app y.fiber) ≫ M.map (q ≫ η.app x.fiber) ≫ c) ≫ eqToHom _
  have hRHS : (p ≫ η.app y.fiber) ≫ M.map (q ≫ η.app x.fiber) ≫ c =
      (p ≫ q) ≫ η.app x.fiber ≫ eqToHom (by simp) :=
    (congrArg (fun m => (p ≫ η.app y.fiber) ≫ m ≫ c) hmap).trans <|
      (Category.assoc _ _ _).trans <|
      (congrArg (p ≫ ·) ((congrArg (η.app y.fiber ≫ ·) (Category.assoc _ _ _)).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ M.map (η.app x.fiber) ≫ c) hnat.symm).trans <|
        Category.assoc _ _ _)).trans <|
      (Category.assoc _ _ _).symm.trans <|
      congrArg ((p ≫ q) ≫ ·) hcomp
  refine (congrArg (· ≫ η.app x.fiber) hα).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) hRHS).symm
  refine Eq.trans ?_ (Category.assoc (p ≫ q) (η.app x.fiber ≫ eqToHom _) (eqToHom _)).symm
  refine congrArg ((p ≫ q) ≫ ·) ?_
  refine (Category.comp_id _).symm.trans <|
    (congrArg (η.app x.fiber ≫ ·) (eqToHom_refl _ rfl).symm).trans <|
    (congrArg (η.app x.fiber ≫ ·) (eqToHom_trans _ _).symm).trans <|
    (Category.assoc _ _ _).symm

end EtaleRestriction

end HodgeAtoms.Stack
