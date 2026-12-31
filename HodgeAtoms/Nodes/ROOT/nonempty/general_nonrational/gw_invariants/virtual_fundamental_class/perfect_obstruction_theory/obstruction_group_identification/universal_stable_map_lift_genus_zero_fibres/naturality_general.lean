module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The point of the stack of a scheme `V` over `b` determined by a morphism `u : b ⟶ V`. -/
abbrev schemeStackPoint {V b : Scheme.{0}} (u : b ⟶ V) :
    ↑((schemeStack V).toSchPseudofunctor.obj ⟨op b⟩) :=
  ULift.up (Discrete.mk u)

/-- The point `schemeStackPoint u` is the image of the identity point under the map of the
scheme stack along `u`. -/
theorem schemeStackPoint_map {V b : Scheme.{0}} (u : b ⟶ V) :
    ((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
      (schemeStackPoint (𝟙 V)) = schemeStackPoint u := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison isomorphism attached to a chart curve point pulled along `u`, for general
pseudofunctors and a general chart point isomorphism: naturality of the slice inclusion, the
chart point isomorphism pushed by the target pseudofunctor, and the inverse naturality of the
chart base transformation. -/
def compIso
    (S : Scheme.{0})
    (M : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (H : SchPseudofunctor.{0})
    (iM : M ⟶ (((Over.forget S).op.toPseudofunctor).comp H))
    (V : Scheme.{0})
    (tau : (schemeStack V).toSchPseudofunctor.StrongTrans H)
    (g : V ⟶ S) (xi : M.obj ⟨op (Over.mk g)⟩)
    (e0 : ((iM.app ⟨op (Over.mk g)⟩).toFunctor).obj xi ≅
      ((tau.app ⟨op V⟩).toFunctor).obj (schemeStackPoint (𝟙 V)))
    (b : Scheme.{0}) (u : b ⟶ V) :
    ((iM.app ⟨op (Over.mk (u ≫ g))⟩).toFunctor).obj
        (((M.map (Over.homMk u rfl : Over.mk (u ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor).obj xi) ≅
      ((tau.app ⟨op b⟩).toFunctor).obj (schemeStackPoint u) :=
  (Cat.Hom.toNatIso (iM.naturality
      (Over.homMk u rfl : Over.mk (u ≫ g) ⟶ Over.mk g).op.toLoc)).app xi ≪≫
    (H.map u.op.toLoc).toFunctor.mapIso e0 ≪≫
    ((Cat.Hom.toNatIso (tau.naturality u.op.toLoc)).app
      (schemeStackPoint (𝟙 V))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Component form of `compIso`. -/
theorem compIso_hom
    (S : Scheme.{0})
    (M : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (H : SchPseudofunctor.{0})
    (iM : M ⟶ (((Over.forget S).op.toPseudofunctor).comp H))
    (V : Scheme.{0})
    (tau : (schemeStack V).toSchPseudofunctor.StrongTrans H)
    (g : V ⟶ S) (xi : M.obj ⟨op (Over.mk g)⟩)
    (e0 : ((iM.app ⟨op (Over.mk g)⟩).toFunctor).obj xi ≅
      ((tau.app ⟨op V⟩).toFunctor).obj (schemeStackPoint (𝟙 V)))
    (b : Scheme.{0}) (u : b ⟶ V) :
    (compIso S M H iM V tau g xi e0 b u).hom =
      ((Cat.Hom.toNatIso (iM.naturality
        (Over.homMk u rfl : Over.mk (u ≫ g) ⟶ Over.mk g).op.toLoc)).app xi).hom ≫
      (H.map u.op.toLoc).toFunctor.map e0.hom ≫
      ((Cat.Hom.toNatIso (tau.naturality u.op.toLoc)).app
        (schemeStackPoint (𝟙 V))).inv := by
  simp only [compIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality up to comparison of `compIso` under restriction along a map of test schemes. -/
theorem compIso_nat
    (S : Scheme.{0})
    (M : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (H : SchPseudofunctor.{0})
    (iM : M ⟶ (((Over.forget S).op.toPseudofunctor).comp H))
    (V : Scheme.{0})
    (tau : (schemeStack V).toSchPseudofunctor.StrongTrans H)
    (g : V ⟶ S) (xi : M.obj ⟨op (Over.mk g)⟩)
    (e0 : ((iM.app ⟨op (Over.mk g)⟩).toFunctor).obj xi ≅
      ((tau.app ⟨op V⟩).toFunctor).obj (schemeStackPoint (𝟙 V)))
    (b b' : Scheme.{0}) (s : b' ⟶ b) (u : b ⟶ V) :
    let a : Over.mk (u ≫ g) ⟶ Over.mk g := Over.homMk u rfl
    let t : Over.mk ((s ≫ u) ≫ g) ⟶ Over.mk (u ≫ g) :=
      Over.homMk s (Category.assoc s u g).symm
    let C := (Cat.Hom.toNatIso (M.mapComp a.op.toLoc t.op.toLoc)).app xi
    ((iM.app ⟨op (Over.mk ((s ≫ u) ≫ g))⟩).toFunctor.map C.hom) ≫
      ((Cat.Hom.toNatIso (iM.naturality t.op.toLoc)).app
        (((M.map a.op.toLoc).toFunctor).obj xi)).hom ≫
      ((H.map s.op.toLoc).toFunctor.map
        (compIso S M H iM V tau g xi e0 b u).hom) ≫
      ((Cat.Hom.toNatIso (tau.naturality s.op.toLoc)).app
        (schemeStackPoint u)).inv
    = (compIso S M H iM V tau g xi e0 b' (s ≫ u)).hom := by
  dsimp only
  let T : Over S := Over.mk (u ≫ g)
  let T' : Over S := Over.mk ((s ≫ u) ≫ g)
  let a : T ⟶ Over.mk g := Over.homMk u rfl
  let t : T' ⟶ T := Over.homMk s (Category.assoc s u g).symm
  let a' : T' ⟶ Over.mk g := Over.homMk (s ≫ u) rfl
  have hMcomp :
      M.mapComp' a.op.toLoc t.op.toLoc a'.op.toLoc
          (rfl : a.op.toLoc ≫ t.op.toLoc = a'.op.toLoc) =
        M.mapComp a.op.toLoc t.op.toLoc := by
    simp only [CategoryTheory.Pseudofunctor.mapComp']
    rw [CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
    simp
  have hAcomp' :
      ((Over.forget S).op.toPseudofunctor.comp H).mapComp'
          a.op.toLoc t.op.toLoc a'.op.toLoc
          (rfl : a.op.toLoc ≫ t.op.toLoc = a'.op.toLoc) =
        ((Over.forget S).op.toPseudofunctor.comp H).mapComp
          a.op.toLoc t.op.toLoc := by
    simp only [CategoryTheory.Pseudofunctor.mapComp']
    rw [CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
    simp
  have hI := CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom_comp'
    iM a.op.toLoc t.op.toLoc a'.op.toLoc
    (rfl : a.op.toLoc ≫ t.op.toLoc = a'.op.toLoc) xi
  simp only [hMcomp, hAcomp',
    CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hI
  let Nested := ((tau.app ⟨op b'⟩).toFunctor).obj
    (((schemeStack V).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
      (((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        (schemeStackPoint (𝟙 V))))
  have hlast :
      ((tau.app ⟨op b'⟩).toFunctor).map
        (((schemeStack V).toSchPseudofunctor.mapComp
          u.op.toLoc s.op.toLoc).inv.toNatTrans.app
          (schemeStackPoint (𝟙 V))) = 𝟙 Nested := by
    haveI : IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨op b'⟩) :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
    have hzero := Subsingleton.elim
      (((schemeStack V).toSchPseudofunctor.mapComp
        u.op.toLoc s.op.toLoc).inv.toNatTrans.app
        (schemeStackPoint (𝟙 V))) (𝟙 _)
    rw [hzero, CategoryTheory.Functor.map_id]
    rfl
  have hcomp :
      (tau.naturality s.op.toLoc).inv.toNatTrans.app
          (((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
            (schemeStackPoint (𝟙 V))) ≫ 𝟙 Nested =
        (tau.naturality s.op.toLoc).inv.toNatTrans.app
          (((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
            (schemeStackPoint (𝟙 V))) :=
    Category.comp_id _
  have hB :
      (tau.naturality (u.op.toLoc ≫ s.op.toLoc)).inv.toNatTrans.app
          (schemeStackPoint (𝟙 V)) =
        (H.mapComp u.op.toLoc s.op.toLoc).hom.toNatTrans.app
            (((tau.app ⟨op V⟩).toFunctor).obj (schemeStackPoint (𝟙 V))) ≫
          (H.map s.op.toLoc).toFunctor.map
            ((tau.naturality u.op.toLoc).inv.toNatTrans.app
              (schemeStackPoint (𝟙 V))) ≫
          (tau.naturality s.op.toLoc).inv.toNatTrans.app
            (((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
              (schemeStackPoint (𝟙 V))) := by
    have hraw := CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp_inv_app
      tau u.op.toLoc s.op.toLoc (schemeStackPoint (𝟙 V))
    have h1 := congrArg (fun z =>
      (H.mapComp u.op.toLoc s.op.toLoc).hom.toNatTrans.app
          (((tau.app ⟨op V⟩).toFunctor).obj (schemeStackPoint (𝟙 V))) ≫
        (H.map s.op.toLoc).toFunctor.map
          ((tau.naturality u.op.toLoc).inv.toNatTrans.app
            (schemeStackPoint (𝟙 V))) ≫
          (tau.naturality s.op.toLoc).inv.toNatTrans.app
            (((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
              (schemeStackPoint (𝟙 V))) ≫ z) hlast
    have h2 := congrArg (fun z =>
      (H.mapComp u.op.toLoc s.op.toLoc).hom.toNatTrans.app
          (((tau.app ⟨op V⟩).toFunctor).obj (schemeStackPoint (𝟙 V))) ≫
        (H.map s.op.toLoc).toFunctor.map
          ((tau.naturality u.op.toLoc).inv.toNatTrans.app
            (schemeStackPoint (𝟙 V))) ≫ z) hcomp
    exact hraw.trans (h1.trans h2)
  have hPa : ((Over.forget S).op.toPseudofunctor).map a.op.toLoc = u.op.toLoc := rfl
  have hPt : ((Over.forget S).op.toPseudofunctor).map t.op.toLoc = s.op.toLoc := rfl
  have hAcomp :
      ((Over.forget S).op.toPseudofunctor.comp H).mapComp a.op.toLoc t.op.toLoc =
        H.mapComp u.op.toLoc s.op.toLoc := by
    rw [CategoryTheory.Pseudofunctor.comp_mapComp]
    have hmap2 : H.map₂Iso
        (((Over.forget S).op.toPseudofunctor).mapComp a.op.toLoc t.op.toLoc) =
          Iso.refl _ := by
      have hP : ((Over.forget S).op.toPseudofunctor).mapComp
          a.op.toLoc t.op.toLoc = eqToIso rfl := by
        apply Iso.ext
        apply Subsingleton.elim
      rw [hP]
      rw [CategoryTheory.PrelaxFunctor.map₂Iso_eqToIso]
      rfl
    rw [hmap2]
    exact Iso.refl_trans _
  have hkey :
      (H.map s.op.toLoc).toFunctor.map
          ((H.map u.op.toLoc).toFunctor.map e0.hom) =
        (((Over.forget S).op.toPseudofunctor.comp H).mapComp
            a.op.toLoc t.op.toLoc).inv.toNatTrans.app
            ((iM.app ⟨op (Over.mk g)⟩).toFunctor.obj xi) ≫
          (H.map (u.op.toLoc ≫ s.op.toLoc)).toFunctor.map e0.hom ≫
          (H.mapComp u.op.toLoc s.op.toLoc).hom.toNatTrans.app
            (((tau.app ⟨op V⟩).toFunctor).obj
              (schemeStackPoint (𝟙 V))) := by
    rw [hAcomp]
    have hnat := CategoryTheory.NatIso.naturality_1
      (CategoryTheory.Cat.Hom.toNatIso (H.mapComp u.op.toLoc s.op.toLoc))
      e0.hom
    rw [← CategoryTheory.Cat.Hom.comp_map (H.map u.op.toLoc) (H.map s.op.toLoc)]
    exact hnat.symm
  rw [compIso_hom, compIso_hom]
  simp only [CategoryTheory.Cat.Hom.toNatIso_hom,
    CategoryTheory.Cat.Hom.toNatIso_inv, CategoryTheory.Iso.app_hom,
    CategoryTheory.Iso.app_inv, CategoryTheory.Cat.Hom.toNatIso]
  simp only [CategoryTheory.op_comp, Quiver.Hom.comp_toLoc]
  rw [hI, hB]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  have hbody :
      (H.map s.op.toLoc).toFunctor.map
          ((H.map u.op.toLoc).toFunctor.map e0.hom) ≫
        ((H.map s.op.toLoc).toFunctor.map
            ((tau.naturality u.op.toLoc).inv.toNatTrans.app
              (schemeStackPoint (𝟙 V))) ≫
          (tau.naturality s.op.toLoc).inv.toNatTrans.app (schemeStackPoint u)) =
      (((Over.forget S).op.toPseudofunctor.comp H).mapComp
          a.op.toLoc t.op.toLoc).inv.toNatTrans.app
          ((iM.app ⟨op (Over.mk g)⟩).toFunctor.obj xi) ≫
        ((H.map (u.op.toLoc ≫ s.op.toLoc)).toFunctor.map e0.hom ≫
          ((H.mapComp u.op.toLoc s.op.toLoc).hom.toNatTrans.app
              (((tau.app ⟨op V⟩).toFunctor).obj
                (schemeStackPoint (𝟙 V))) ≫
            ((H.map s.op.toLoc).toFunctor.map
                ((tau.naturality u.op.toLoc).inv.toNatTrans.app
                  (schemeStackPoint (𝟙 V))) ≫
              (tau.naturality s.op.toLoc).inv.toNatTrans.app
                (((schemeStack V).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
                  (schemeStackPoint (𝟙 V)))))) := by
    rw [hkey]
    simp only [Category.assoc]
    rfl
  rw [hbody]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Lowering the image of a morphism under the composition of the slice forgetful functor with
the further universe-lifted target pseudofunctor agrees with the image under the resulting
base change. -/
theorem down_map_comp_map
    (S : Scheme.{0}) (H : SchPseudofunctor.{0})
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (t : a ⟶ b)
    {X Y : ULiftHom (H.obj ((Over.forget S).op.toPseudofunctor.obj a))}
    (f : X ⟶ Y)
    (f' : (ULiftHom.objDown X) ⟶ (ULiftHom.objDown Y))
    (hf : f.down = f') :
    (ULiftHom.down (C := H.obj ((Over.forget S).op.toPseudofunctor.obj b))).map
      (((((Over.forget S).op.toPseudofunctor.comp
        (H.comp catULift.{1})).map t).toFunctor).map f) =
      (H.map ((Over.forget S).op.toPseudofunctor.map t)).toFunctor.map f' := by
  subst hf
  have hP1 :
      ((((Over.forget S).op.toPseudofunctor.comp
        (H.comp catULift.{1})).map t).toFunctor.map f) =
        ((((H.comp catULift.{1}).map
          ((Over.forget S).op.toPseudofunctor.map t)).toFunctor).map f) := by
    rfl
  have hP2 :
      (((H.comp catULift.{1}).map
          ((Over.forget S).op.toPseudofunctor.map t)).toFunctor.map f) =
        (((catULift.{1}.map
          (H.map ((Over.forget S).op.toPseudofunctor.map t))).toFunctor).map f) := by
    rfl
  rw [hP1, hP2, catULift_map_map, ULiftHom.down_map]

set_option backward.isDefEq.respectTransparency false in
/-- Heterogeneous form of `down_map_comp_map` for an explicitly given target morphism
and functor. -/
theorem down_map_comp_map_heq
    (S : Scheme.{0}) (H : SchPseudofunctor.{0})
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (t : a ⟶ b)
    {X' Y' : H.obj ((Over.forget S).op.toPseudofunctor.obj a)}
    (f' : X' ⟶ Y')
    (f : (ULiftHom.objUp X') ⟶ (ULiftHom.objUp Y'))
    (hf : f.down = f')
    (t' : ((Over.forget S).op.toPseudofunctor.obj a) ⟶
      ((Over.forget S).op.toPseudofunctor.obj b))
    (ht : ((Over.forget S).op.toPseudofunctor.map t) = t') :
    HEq ((ULiftHom.down (C := H.obj ((Over.forget S).op.toPseudofunctor.obj b))).map
      (((((Over.forget S).op.toPseudofunctor.comp
        (H.comp catULift.{1})).map t).toFunctor).map f))
      ((H.map t').toFunctor.map f') := by
  subst ht
  subst hf
  exact heq_of_eq (down_map_comp_map S H t f f.down rfl)

end HodgeAtoms.Stack
