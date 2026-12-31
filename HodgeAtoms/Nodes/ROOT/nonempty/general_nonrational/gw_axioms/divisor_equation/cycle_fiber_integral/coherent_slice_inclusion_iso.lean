module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
private lemma isSliceInclusion_naturality_homMk {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hF : IsSliceInclusion.{1, 0, w, 1} F iF)
    {R R' : Scheme.{0}} (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    (iF.naturality fOver.op.toLoc).hom.toNatTrans.app x =
      eqToHom (congrArg (fun E => E.obj ((F.map fOver.op.toLoc).toFunctor.obj x))
        (hF.choose (Over.mk (f ≫ g)))) ≫
        ((sliceExtension F).map f.op.toLoc).toFunctor.map
          (eqToHom (congrArg (fun E => E.obj x) (hF.choose (Over.mk g)).symm)) := by
  intro fOver
  have h1 := hF.choose_spec (c := g) (c' := f ≫ g) fOver x
  dsimp only at h1
  rw [isoP_homMk_hom (F := F) f x] at h1
  exact h1.trans (congrArg (_ ≫ ·) (Category.id_comp _))

set_option backward.isDefEq.respectTransparency false in
private lemma coherent_qCoh_nat_hom {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {q : F ⟶ G} {Q : sliceExtension F ⟶ sliceExtension G}
    (qCoh : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hq : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    {R R' : Scheme.{0}} (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) := by
  intro fOver
  have hq' : ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x) := by
    have h1 := hq R R' f g x
    dsimp only [eqToIso.hom, eqToHom_refl] at h1
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at h1
    exact h1
  have hQid : (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app ((inclFibre (F := F) R g).obj x))
      (Q.naturality f.op.toLoc).hom_inv_id
  have hqid : (q.naturality fOver.op.toLoc).inv.toNatTrans.app x ≫
      (q.naturality fOver.op.toLoc).hom.toNatTrans.app x = 𝟙 _ :=
    congrArg (fun τ => τ.toNatTrans.app x) (q.naturality fOver.op.toLoc).inv_hom_id
  have h1 := congrArg (fun k =>
    (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫ k ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x)) hq'
  dsimp only at h1
  simp only [Category.assoc] at h1
  have hqMap : (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) ≫
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).hom.toNatTrans.app x) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hqid, CategoryTheory.Functor.map_id]
  erw [hqMap, Category.comp_id, ← Category.assoc, hQid, Category.id_comp] at h1
  exact h1.symm

set_option backward.isDefEq.respectTransparency false in
private lemma coherent_sliceInclusion_nat_app {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, w, 1} F iF) (hG : IsSliceInclusion.{1, 0, w, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (qCoh : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hq : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    {R R' : Scheme.{0}} (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
    let uLoc : (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶ ⟨op (Over.mk (f ≫ g))⟩ :=
      fOver.op.toLoc
    let eF_a := eqToHom (congrArg (fun E => E.obj x) (hF.choose (Over.mk g)))
    let eF_b := eqToHom (congrArg (fun E => E.obj ((F.map uLoc).toFunctor.obj x))
      (hF.choose (Over.mk (f ≫ g))))
    let eG_a_inv := eqToHom (congrArg (fun E => E.obj ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
      (hG.choose (Over.mk g)).symm)
    let eG_b_inv := eqToHom (congrArg (fun E => E.obj
      ((q.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj ((F.map uLoc).toFunctor.obj x)))
      (hG.choose (Over.mk (f ≫ g))).symm)
    ((Q.app ⟨op R'⟩).toFunctor.map eF_b ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map uLoc).toFunctor.obj x) ≫ eG_b_inv) ≫
      ((iG.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x) ≫
        (iG.naturality uLoc).hom.toNatTrans.app ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) =
      ((Q.app ⟨op R'⟩).toFunctor.map ((iF.naturality uLoc).hom.toNatTrans.app x) ≫
        (Q.naturality f.op.toLoc).hom.toNatTrans.app ((iF.app ⟨op (Over.mk g)⟩).toFunctor.obj x)) ≫
      ((sliceExtension G).map f.op.toLoc).toFunctor.map
        ((Q.app ⟨op R⟩).toFunctor.map eF_a ≫ (qCoh R g).hom.app x ≫ eG_a_inv) := by
  intro fOver uLoc eF_a eF_b eG_a_inv eG_b_inv
  have heq_nat : ∀ {A B : Type 1} [Category.{w} A] [Category.{w} B] {E₁ E₂ : A ⥤ B}
      (he : E₁ = E₂) {z₁ z₂ : A} (v : z₁ ⟶ z₂),
      E₁.map v ≫ eqToHom (congrArg (fun E => E.obj z₂) he) =
        eqToHom (congrArg (fun E => E.obj z₁) he) ≫ E₂.map v := by
    rintro _ _ _ _ _ _ rfl _ _ _; simp
  let eF_a_inv := eqToHom (congrArg (fun E => E.obj x) (hF.choose (Over.mk g)).symm)
  let eG_b' := eqToHom (congrArg (fun E => E.obj
    ((G.map uLoc).toFunctor.obj ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)))
    (hG.choose (Over.mk (f ≫ g))))
  have hspecF := isSliceInclusion_naturality_homMk hF f g x
  have hspecG := isSliceInclusion_naturality_homMk hG f g ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
  have hqMain := coherent_qCoh_nat_hom qCoh hq f g x
  have hGcancel :
      eG_b_inv ≫
        (iG.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x) ≫
        eG_b' =
      (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality uLoc).hom.toNatTrans.app x) := by
    rw [← Category.assoc]
    have hnat : (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality uLoc).hom.toNatTrans.app x) ≫
        eqToHom (congrArg (fun E => E.obj ((G.map uLoc).toFunctor.obj
          ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x))) (hG.choose (Over.mk (f ≫ g))).symm) =
        eG_b_inv ≫
        (iG.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.map ((q.naturality uLoc).hom.toNatTrans.app x) :=
      heq_nat (hG.choose (Over.mk (f ≫ g))).symm ((q.naturality uLoc).hom.toNatTrans.app x)
    rw [← hnat, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hFcancel :
      (Q.app ⟨op R'⟩).toFunctor.map (((sliceExtension F).map f.op.toLoc).toFunctor.map eF_a_inv) ≫
        (Q.naturality f.op.toLoc).hom.toNatTrans.app ((iF.app ⟨op (Over.mk g)⟩).toFunctor.obj x) ≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.map ((Q.app ⟨op R⟩).toFunctor.map eF_a) =
      (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) := by
    have hQnat : (Q.app ⟨op R'⟩).toFunctor.map
          (((sliceExtension F).map f.op.toLoc).toFunctor.map eF_a_inv) ≫
        (Q.naturality f.op.toLoc).hom.toNatTrans.app ((iF.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
        (Q.naturality f.op.toLoc).hom.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        ((sliceExtension G).map f.op.toLoc).toFunctor.map ((Q.app ⟨op R⟩).toFunctor.map eF_a_inv) :=
      (Q.naturality f.op.toLoc).hom.toNatTrans.naturality eF_a_inv
    rw [← Category.assoc, hQnat, Category.assoc, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hspecF, hspecG]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← Category.assoc eG_b_inv, ← Category.assoc (eG_b_inv ≫ _), Category.assoc eG_b_inv,
    hGcancel]
  rw [← Category.assoc ((qCoh R' (f ≫ g)).hom.app ((F.map uLoc).toFunctor.obj x)),
    hqMain]
  rw [← hFcancel]
  simp only [Category.assoc]
  rfl

private def coherent_sliceInclusion_compIso {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, w, 1} F iF) (hG : IsSliceInclusion.{1, 0, w, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (qCoh : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (t : LocallyDiscrete (Over S)ᵒᵖ) :
    ((iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q).app t).toFunctor ≅
      ((q ≫ iG).app t).toFunctor :=
  Functor.isoWhiskerRight (eqToIso (hF.choose t.as.unop))
      ((Q.app ⟨op t.as.unop.left⟩).toFunctor) ≪≫
    qCoh t.as.unop.left t.as.unop.hom ≪≫
    Functor.isoWhiskerLeft ((q.app t).toFunctor) (eqToIso (hG.choose t.as.unop).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma coherent_sliceInclusion_nat_mk {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, w, 1} F iF) (hG : IsSliceInclusion.{1, 0, w, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (qCoh : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hq : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x))
    {R R' : Scheme.{0}} (g : R ⟶ S) (f : R' ⟶ R) :
    let abs := (Over.forget S).op.toPseudofunctor
    let uLoc : (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ) ⟶
        ⟨op (Over.mk (f ≫ g))⟩ := (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc
    F.map uLoc ◁
      (Cat.Hom.isoMk (coherent_sliceInclusion_compIso hF hG q Q qCoh ⟨op (Over.mk (f ≫ g))⟩)).hom ≫
      ((q ≫ iG).naturality uLoc).hom =
    ((iF ≫ abs.whiskerLeft Q).naturality uLoc).hom ≫
      (Cat.Hom.isoMk (coherent_sliceInclusion_compIso hF hG q Q qCoh ⟨op (Over.mk g)⟩)).hom ▷
      ((abs.comp (sliceExtension G)).map uLoc) := by
  intro abs uLoc
  have heq : ∀ {A B : Type 1} [Category.{w} A] [Category.{w} B] {E₁ E₂ : A ⥤ B}
      (he : E₁ = E₂) (z : A),
      (eqToIso he).hom.app z = eqToHom (congrArg (fun E => E.obj z) he) := by
    rintro _ _ _ _ _ _ rfl _; rfl
  have hcomp_mk : ∀ (T : Scheme.{0}) (hT : T ⟶ S) (z : F.obj ⟨op (Over.mk hT)⟩),
      (coherent_sliceInclusion_compIso hF hG q Q qCoh ⟨op (Over.mk hT)⟩).hom.app z =
        (Q.app ⟨op T⟩).toFunctor.map
            (eqToHom (congrArg (fun E => E.obj z) (hF.choose (Over.mk hT)))) ≫
          (qCoh T hT).hom.app z ≫
          eqToHom (congrArg (fun E => E.obj ((q.app ⟨op (Over.mk hT)⟩).toFunctor.obj z))
            (hG.choose (Over.mk hT)).symm) := by
    intro T hT z
    change (Q.app ⟨op T⟩).toFunctor.map ((eqToIso (hF.choose (Over.mk hT))).hom.app z) ≫
        (qCoh T hT).hom.app z ≫
        (eqToIso (hG.choose (Over.mk hT)).symm).hom.app
          ((q.app ⟨op (Over.mk hT)⟩).toFunctor.obj z) = _
    rw [heq (hF.choose (Over.mk hT)) z,
      heq (hG.choose (Over.mk hT)).symm ((q.app ⟨op (Over.mk hT)⟩).toFunctor.obj z)]
  apply Cat.Hom₂.ext
  ext x
  have hW : ((abs.whiskerLeft Q).naturality uLoc).hom.toNatTrans.app
        ((iF.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
      (Q.naturality f.op.toLoc).hom.toNatTrans.app
        ((iF.app ⟨op (Over.mk g)⟩).toFunctor.obj x) := by
    rw [Pseudofunctor.whiskerLeft_naturality]
    rfl
  change (coherent_sliceInclusion_compIso hF hG q Q qCoh ⟨op (Over.mk (f ≫ g))⟩).hom.app
        ((F.map uLoc).toFunctor.obj x) ≫
      ((q ≫ iG).naturality uLoc).hom.toNatTrans.app x =
    ((iF ≫ abs.whiskerLeft Q).naturality uLoc).hom.toNatTrans.app x ≫
      ((sliceExtension G).map f.op.toLoc).toFunctor.map
        ((coherent_sliceInclusion_compIso hF hG q Q qCoh ⟨op (Over.mk g)⟩).hom.app x)
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    hW, hcomp_mk R' (f ≫ g), hcomp_mk R g]
  exact coherent_sliceInclusion_nat_app hF hG q Q qCoh hq f g x

/-- A family of summand comparisons compatible with inverse naturality maps
gives an isomorphism of slice restrictions in any morphism universe. -/
theorem nonempty_sliceInclusion_iso_of_coherent {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, w, 1} F iF) (hG : IsSliceInclusion.{1, 0, w, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (qCoh : ∀ (R : Scheme.{0}) (g : R ⟶ S),
      inclFibre (F := F) R g ⋙ (Q.app ⟨op R⟩).toFunctor ≅
        (q.app ⟨op (Over.mk g)⟩).toFunctor ⋙ inclFibre (F := G) R g)
    (hq : ∀ (R R' : Scheme.{0}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
      ((sliceExtension G).map f.op.toLoc).toFunctor.map ((qCoh R g).hom.app x) ≫
        (eqToIso (pullObj_mk (F := G) fOver ((q.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
        (inclFibre (F := G) R' (f ≫ g)).map ((q.naturality fOver.op.toLoc).inv.toNatTrans.app x) =
      (Q.naturality f.op.toLoc).inv.toNatTrans.app ((inclFibre (F := F) R g).obj x) ≫
        (Q.app ⟨op R'⟩).toFunctor.map (eqToIso (pullObj_mk (F := F) fOver x).symm).hom ≫
        (qCoh R' (f ≫ g)).hom.app ((F.map fOver.op.toLoc).toFunctor.obj x)) :
    Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q ≅ q ≫ iG) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun t => Cat.Hom.isoMk (coherent_sliceInclusion_compIso hF hG q Q qCoh t)) ?_⟩
  intro a b u
  rcases a with ⟨⟨U⟩⟩
  rcases b with ⟨⟨V⟩⟩
  rcases u with ⟨⟨m⟩⟩
  have hOver : ∀ X : Over S, ∃ (R : Scheme.{0}) (g : R ⟶ S), X = Over.mk g :=
    fun X => ⟨X.left, X.hom, rfl⟩
  obtain ⟨R, g, rfl⟩ := hOver U
  obtain ⟨R', g', rfl⟩ := hOver V
  obtain ⟨f, hf⟩ : ∃ f : R' ⟶ R, m.left = f := ⟨m.left, rfl⟩
  have hg' : g' = f ≫ g := by rw [← hf]; exact (Over.w m).symm
  subst hg'
  have hm : m = Over.homMk f rfl := Over.OverMorphism.ext hf
  subst hm
  exact coherent_sliceInclusion_nat_mk hF hG q Q qCoh hq g f

/-- A coherent slice comparison intertwines any slice inclusions of the source and target
slice pseudofunctors. -/
theorem IsCoherentSliceComparison.nonempty_sliceInclusion_iso {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hF : IsSliceInclusion.{1, 0, 0, 1} F iF) (hG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (q : F ⟶ G) (Q : sliceExtension F ⟶ sliceExtension G)
    (h : IsCoherentSliceComparison rfl rfl q Q) :
    Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q ≅ q ≫ iG) := by
  dsimp only [IsCoherentSliceComparison] at h
  obtain ⟨qCoh, hq⟩ := h
  exact nonempty_sliceInclusion_iso_of_coherent hF hG q Q qCoh hq

end HodgeAtoms.Stack
