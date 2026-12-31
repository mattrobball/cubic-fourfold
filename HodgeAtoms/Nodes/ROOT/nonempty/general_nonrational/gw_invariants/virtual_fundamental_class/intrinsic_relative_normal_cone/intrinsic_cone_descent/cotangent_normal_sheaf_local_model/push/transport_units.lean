module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.both

import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.from_units

public section
open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem normalQuotientPushforward_postcomp {U' U : Scheme.{0}}
    {A' C' : Over U'} {A C : Over U} [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
    {D : Type*} [Category* D]
    {h : U' ⟶ U} {a : A'.left ⟶ A.left} {c : C'.left ⟶ C.left}
    {P : D ⥤ (quotientSlice A' C').CoGrothendieck}
    {Q R : D ⥤ (quotientSlice A C).CoGrothendieck}
    (p : NormalQuotientPushforward h a c P Q) (e : Q ⟶ R)
    (b : ∀ x, (R.obj x).base.left = (P.obj x).base.left)
    (hb : ∀ x, (e.app x).base.left = eqToHom ((p.overTest x).trans (b x).symm)) :
    Nonempty (NormalQuotientPushforward h a c P R) := by
  refine ⟨{ unit := fun x => p.unit x ≫ (normalQuotientCarrierMap (e.app x)).left
            overTest := b
            overChart := ?_
            overProjection := ?_
            overCone := ?_
            equivariant := ?_
            naturality := ?_ }⟩
  · intro x
    have w := Over.w (e.app x).base
    rw [hb, p.overChart] at w
    apply (cancel_epi (eqToHom ((p.overTest x).trans (b x).symm))).mp
    rw [w, eqToHom_trans_assoc]
  · intro x
    have w := congrArg Over.Hom.left (normalQuotientCarrierMap_laws (e.app x)).1
    change (normalQuotientCarrierMap (e.app x)).left ≫ (R.obj x).fiber.π.left = (Q.obj x).fiber.π.left ≫ (e.app x).base.left at w
    rw [Category.assoc, w, ← Category.assoc, p.overProjection, hb,
      Category.assoc, eqToHom_trans]
  · intro x
    have w := congrArg Over.Hom.left (normalQuotientCarrierMap_laws (e.app x)).2
    rw [Category.assoc]
    exact (congrArg (p.unit x ≫ ·) w).trans (p.overCone x)
  · intro x T v u
    obtain ⟨v₀, u₀, hv, hu, hw⟩ := p.equivariant x T v u
    refine ⟨v₀, u₀ ≫ normalQuotientCarrierMap (e.app x), hv, ?_, ?_⟩
    · exact (congrArg (· ≫ (normalQuotientCarrierMap (e.app x)).left) hu).trans (Category.assoc _ _ _)
    · rw [← Category.assoc, hw]
      exact congrArg Over.Hom.left (quotientSlice_carrier_smul (e.app x) v₀ u₀)
  · intro x y f
    have nat := congrArg normalQuotientCarrierMap (e.naturality f)
    rw [normalQuotientCarrierMap_comp, normalQuotientCarrierMap_comp] at nat
    rw [← Category.assoc, p.naturality, Category.assoc, Category.assoc]
    exact congrArg (p.unit x ≫ ·) (congrArg Over.Hom.left nat)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem conormalQuotientTransitionModel_of_iso {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (p : conormalQuotientTransitionModel d d' h a c g) (i : g ≅ g') :
    Nonempty (conormalQuotientTransitionModel d d' h a c g') := by
  let _ := conormalTranslationGrpObjAdapter H'
  let _ := conormalTranslationAction d'
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d
  let totalIso := coGrothendieckMapIso i
  refine normalQuotientPushforward_postcomp p
    (Functor.whiskerRight totalIso.hom (conormalQuotientTotal d))
    (fun x => ((Pseudofunctor.CoGrothendieck.map g').obj x).fiber.2.trans x.fiber.2.symm) ?_
  intro x
  let f := totalIso.hom.app x
  have e : eqToHom ((Pseudofunctor.CoGrothendieck.map g).obj x).fiber.2.symm ≫
      ((conormalQuotientTotal d).map f).base.left ≫
        eqToHom ((Pseudofunctor.CoGrothendieck.map g').obj x).fiber.2 = 𝟙 x.base := by
    have hf : f.base = 𝟙 x.base := by
      dsimp only [f, totalIso]
      rw [coGrothendieckMapIso_hom_app]
      rfl
    exact (HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f).trans hf
  change ((conormalQuotientTotal d).map f).base.left = _
  apply (cancel_epi (eqToHom ((Pseudofunctor.CoGrothendieck.map g).obj x).fiber.2.symm)).mp
  apply (cancel_mono (eqToHom ((Pseudofunctor.CoGrothendieck.map g').obj x).fiber.2)).mp
  rw [Category.assoc, e, eqToHom_trans, eqToHom_trans, eqToHom_refl]

  rfl

open Bicategory in
set_option backward.isDefEq.respectTransparency false in
theorem conormalAtlasMarks_of_square {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (p : conormalQuotientTransitionModel d d' h a c g)
    {Y : SchPseudofunctor.{0}}
    (e : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor Y)
    (δ : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶ Y)
    (i : g ≫ e.hom ≅ δ) :
    ConormalAtlasMarks d d' h a c (δ ≫ e.inv) hH' := by
  let j : g ≅ δ ≫ e.inv := (ρ_ g).symm ≪≫ whiskerLeftIso g e.unit ≪≫
    (α_ g e.hom e.inv).symm ≪≫ whiskerRightIso i e.inv
  obtain ⟨r⟩ := conormalQuotientTransitionModel_of_iso d d' h a c g _ p j
  exact conormalAtlasMarks_of_push d d' h a c _ hH' r

end HodgeAtoms.Stack
