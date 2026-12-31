module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_refinement_components.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w₁ v₁ u₁

/-- The unlifted component at `(Over.mk g)` of the cone transformation
`(eFirst ≫ iU ≫ abs.whiskerLeft eAbs) ≫ eqToHom assoc⁻¹` is the composite of the
universe lift of `eFirst`, the slice inclusion `iU`, `eAbs`, the association cast, and
`ULiftHom.down`. -/
lemma unlift_cone_app_functor
    {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (eFirst : F.comp catULift.{1} ⟶ U)
    (iU : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U))
    (eAbs : sliceExtension U ⟶ V.comp catULift.{1})
    {W : Scheme.{0}} (g : W ⟶ S) :
    let abs := (Over.forget S).op.toPseudofunctor
    let rightA : F.comp catULift.{1} ⟶ (abs.comp V).comp catULift.{1} :=
      (eFirst ≫ iU ≫ abs.whiskerLeft eAbs) ≫
        eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}).symm
    let T := (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
    (unliftStrongTrans.{1} rightA).app T =
      ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
        (eFirst.app T).toFunctor ⋙
        (iU.app T).toFunctor ⋙
        (eAbs.app (abs.obj T)).toFunctor ⋙
        ((eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}).symm).app T).toFunctor ⋙
        (ULiftHom.down : ULiftHom.{1} (V.obj (abs.obj T)) ⥤
          V.obj (abs.obj T))).toCatHom := by
  dsimp only
  simp only [unliftStrongTrans, unliftStrongTransAppFunctor, unliftCatFunctor,
    Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.whiskerLeft_app,
    Cat.Hom.comp_toFunctor]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The extension across the slice inclusion produced by
`exists_sliceExtension_cone_comparison` is a fibrewise equivalence on schemes. -/
theorem cone_extension_fibrewise_equiv
    {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F))
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (iU : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U))
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U iU)
    (eFirst : F.comp catULift.{1} ⟶ U)
    (heFirst : ∀ T : LocallyDiscrete (Over S)ᵒᵖ,
      (eFirst.app T).toFunctor.IsEquivalence)
    (eAbs : sliceExtension U ⟶ V.comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0},
      (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (k : sliceExtension F ⟶ V)
    (hL : Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft k ≅
      unliftStrongTrans.{1}
        (((eFirst ≫ iU ≫
            (Over.forget S).op.toPseudofunctor.whiskerLeft eAbs) ≫
          eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V
            catULift.{1}).symm)))) :
    ∀ W : Scheme.{0}, (k.app ⟨op W⟩).toFunctor.IsEquivalence := by
  classical
  let abs := (Over.forget S).op.toPseudofunctor
  let assocV := pseudofunctor_comp_assoc abs V catULift.{1}
  let rightA : F.comp catULift.{1} ⟶ (abs.comp V).comp catULift.{1} :=
    (eFirst ≫ iU ≫ abs.whiskerLeft eAbs) ≫ eqToHom assocV.symm
  let t := unliftStrongTrans.{1} rightA
  have hLt : Nonempty (iF ≫ abs.whiskerLeft k ≅ t) := by
    simpa [abs, assocV, rightA, t] using hL
  have hcast (T : LocallyDiscrete (Over S)ᵒᵖ) :
      ((eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V
          catULift.{1}).symm).app T).toFunctor =
        (𝟭 ((((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1}).obj T :
          Cat.{1, 1})) := by
    obtain ⟨h', hh'⟩ := HodgeAtoms.Stack.eqToHom_app
      (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}).symm T
    rw [hh']
    have hdef : ((Over.forget S).op.toPseudofunctor.comp (V.comp catULift.{1})).obj T =
        (((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1}).obj T := rfl
    rw [Subsingleton.elim h' hdef]
    cases hdef
    rfl
  obtain ⟨eL⟩ := hLt
  intro W
  let T0 : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op W⟩
  let K : (sliceExtension F).obj T0 ⥤ V.obj T0 := (k.app T0).toFunctor
  let eAbsW : (sliceExtension U).obj T0 ⥤ (V.comp catULift.{1}).obj T0 :=
    (eAbs.app T0).toFunctor
  let downW : ULiftHom.{1} (V.obj T0) ⥤ V.obj T0 :=
    (ULiftHom.down : ULiftHom.{1} (V.obj T0) ⥤ V.obj T0)
  let Tail : (sliceExtension U).obj T0 ⥤ V.obj T0 := eAbsW ⋙ downW
  haveI heAbsW : eAbsW.IsEquivalence := heAbs W
  haveI hdownW : downW.IsEquivalence :=
    (ULiftHom.equiv (C := V.obj T0)).isEquivalence_inverse
  haveI hTail : Tail.IsEquivalence := by
    change (eAbsW ⋙ downW).IsEquivalence
    exact (eAbsW.asEquivalence.trans downW.asEquivalence).isEquivalence_functor
  have hgincl (g : W ⟶ S) (q : U.obj ⟨op (Over.mk g)⟩) :
      SliceExtension.g ((inclFibre (F := U) W g).obj q) = g := rfl
  have hexF (x : (sliceExtension F).obj T0) :
      ∃ (g : W ⟶ S) (q : F.obj ⟨op (Over.mk g)⟩),
        (inclFibre (F := F) W g).obj q = x :=
    ⟨SliceExtension.g x, _, SliceExtension.mk_eta x⟩
  have hsummand_iso (g : W ⟶ S) :
      let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
      Nonempty ((inclFibre (F := F) W g ⋙ K) ≅
        ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
          (eFirst.app T).toFunctor ⋙
          inclFibre (F := U) W g ⋙ Tail)) := by
    let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
    refine ⟨?_⟩
    let eApp := Pseudofunctor.StrongTrans.isoApp eL T
    have hη : ((iF ≫ abs.whiskerLeft k).app T).toFunctor ≅
        (t.app T).toFunctor :=
      Cat.Hom.toNatIso eApp
    have hLHS : ((iF ≫ abs.whiskerLeft k).app T).toFunctor =
        inclFibre (F := F) W g ⋙ K := by
      dsimp only [T, K]
      rw [Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.whiskerLeft_app]
      rw [Cat.Hom.comp_toFunctor]
      rw [hiF.choose (Over.mk g)]
      rfl
    have ht : (t.app T).toFunctor =
        ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
          (eFirst.app T).toFunctor ⋙
          inclFibre (F := U) W g ⋙ Tail) := by
      have hraw := congrArg CategoryTheory.Cat.Hom.toFunctor
        (unlift_cone_app_functor eFirst iU eAbs g)
      have hraw' : (t.app T).toFunctor =
          ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
            (eFirst.app T).toFunctor ⋙
            (iU.app T).toFunctor ⋙
            (eAbs.app (abs.obj T)).toFunctor ⋙
            ((eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}).symm).app T).toFunctor ⋙
            (ULiftHom.down : ULiftHom.{1} (V.obj (abs.obj T)) ⥤
              V.obj (abs.obj T))) := by
        simpa [t, rightA, abs, assocV, T] using hraw
      rw [hraw']
      rw [hiU.choose (Over.mk g)]
      rw [hcast T]
      rfl
    rw [hLHS, ht] at hη
    exact hη
  have hsummand_ff (g : W ⟶ S) :
      (inclFibre (F := F) W g ⋙ K).Faithful ∧
      (inclFibre (F := F) W g ⋙ K).Full := by
    let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
    let RHS : (F.obj T) ⥤ V.obj T0 :=
      (ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
        (eFirst.app T).toFunctor ⋙
        inclFibre (F := U) W g ⋙ Tail
    haveI hup : (ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)).IsEquivalence :=
      (ULiftHom.equiv (C := F.obj T)).isEquivalence_functor
    haveI heF : (eFirst.app T).toFunctor.IsEquivalence := heFirst T
    haveI : (inclFibre (F := U) W g).Faithful := inferInstance
    haveI : (inclFibre (F := U) W g).Full := inferInstance
    have hRHSf : RHS.Faithful := by
      change ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
        (eFirst.app T).toFunctor ⋙ inclFibre (F := U) W g ⋙ Tail).Faithful
      infer_instance
    have hRHSF : RHS.Full := by
      change ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
        (eFirst.app T).toFunctor ⋙ inclFibre (F := U) W g ⋙ Tail).Full
      infer_instance
    obtain ⟨e⟩ := hsummand_iso g
    exact ⟨Functor.Faithful.of_iso e.symm, Functor.Full.of_iso e.symm⟩
  have hKfaith : K.Faithful := by
    refine ⟨fun {x y} {φ ψ} hxy => ?_⟩
    obtain ⟨g, qx, rfl⟩ := hexF x
    obtain ⟨g', qy, rfl⟩ := hexF y
    have hgg : g = g' := SliceExtension.g_eq_of_hom φ
    subst g'
    obtain ⟨φ0, rfl⟩ := (inclFibre_full (F := F) W g).map_surjective φ
    obtain ⟨ψ0, rfl⟩ := (inclFibre_full (F := F) W g).map_surjective ψ
    have h0 : φ0 = ψ0 := (hsummand_ff g).1.map_injective hxy
    rw [h0]
  have hKfull : K.Full := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨g, qx, rfl⟩ := hexF x
    obtain ⟨g', qy, rfl⟩ := hexF y
    have hgg : g = g' := by
      let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
      let T' : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g')⟩
      let upT : (F.obj T) ⥤ ULiftHom.{1} (F.obj T) := ULiftHom.up
      let upT' : (F.obj T') ⥤ ULiftHom.{1} (F.obj T') := ULiftHom.up
      let Rx : (F.obj T) ⥤ V.obj T0 :=
        upT ⋙ (eFirst.app T).toFunctor ⋙ inclFibre (F := U) W g ⋙ Tail
      let Ry : (F.obj T') ⥤ V.obj T0 :=
        upT' ⋙ (eFirst.app T').toFunctor ⋙ inclFibre (F := U) W g' ⋙ Tail
      obtain ⟨ex⟩ := hsummand_iso g
      obtain ⟨ey⟩ := hsummand_iso g'
      have xiso : K.obj ((inclFibre (F := F) W g).obj qx) ≅ Rx.obj qx :=
        ex.app qx
      have yiso : K.obj ((inclFibre (F := F) W g').obj qy) ≅ Ry.obj qy :=
        ey.app qy
      let a : (sliceExtension U).obj T0 :=
        (inclFibre (F := U) W g).obj
          ((eFirst.app T).toFunctor.obj (upT.obj qx))
      let b : (sliceExtension U).obj T0 :=
        (inclFibre (F := U) W g').obj
          ((eFirst.app T').toFunctor.obj (upT'.obj qy))
      let m : Rx.obj qx ⟶ Ry.obj qy := xiso.inv ≫ hxy ≫ yiso.hom
      let hmEx := (inferInstance : Tail.Full).map_surjective (by
        change Tail.obj a ⟶ Tail.obj b
        exact m)
      let m0 : a ⟶ b := Classical.choose hmEx
      have hgs : SliceExtension.g a = SliceExtension.g b := SliceExtension.g_eq_of_hom m0
      have hga : SliceExtension.g a = g :=
        hgincl g ((eFirst.app T).toFunctor.obj (upT.obj qx))
      have hgb : SliceExtension.g b = g' :=
        hgincl g' ((eFirst.app T').toFunctor.obj (upT'.obj qy))
      exact hga.symm.trans (hgs.trans hgb)
    subst g'
    obtain ⟨φ0, hφ0⟩ := (hsummand_ff g).2.map_surjective hxy
    exact ⟨(inclFibre (F := F) W g).map φ0, hφ0⟩
  have hKess : K.EssSurj := by
    refine ⟨fun y => ?_⟩
    obtain ⟨z, ⟨ez⟩⟩ := Functor.EssSurj.mem_essImage (F := Tail) y
    obtain ⟨g, q, rfl⟩ : ∃ (g : W ⟶ S) (q : U.obj ⟨op (Over.mk g)⟩),
        (inclFibre (F := U) W g).obj q = z :=
      ⟨SliceExtension.g z, _, SliceExtension.mk_eta z⟩
    let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
    let upT : (F.obj T) ⥤ ULiftHom.{1} (F.obj T) := ULiftHom.up
    haveI heF : (eFirst.app T).toFunctor.IsEquivalence := heFirst T
    obtain ⟨x0, ⟨ex⟩⟩ := Functor.EssSurj.mem_essImage
      (F := (eFirst.app T).toFunctor) q
    obtain ⟨exiso⟩ := hsummand_iso g
    let eKx : K.obj ((inclFibre (F := F) W g).obj x0) ≅
        ((upT ⋙ (eFirst.app T).toFunctor ⋙
          inclFibre (F := U) W g ⋙ Tail).obj x0) :=
      exiso.app x0
    let iz : ((upT ⋙ (eFirst.app T).toFunctor ⋙
        inclFibre (F := U) W g ⋙ Tail).obj x0) ≅ y :=
      Tail.mapIso ((inclFibre (F := U) W g).mapIso ex) ≪≫ ez
    refine ⟨(inclFibre (F := F) W g).obj x0, ⟨?_⟩⟩
    exact eKx ≪≫ iz
  exact ⟨hKfaith, hKfull, hKess⟩

end HodgeAtoms.Stack
