module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.space_rep_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_ambient_chart
import HodgeAtoms.Nodes.Concepts.etale_chart_cube_cells
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

open Bicategory
open TauCeti.Stack (twoFiberProduct)

set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

/-- A representable pair of scheme charts has a scheme atlas that retains the prescribed
isomorphism of the two points after an étale cover of the test scheme. -/
theorem coneSpecialization_pairAtlas {G : SchPseudofunctor.{0}} {C D : Scheme.{0}}
    (L : (schemeStack C).toSchPseudofunctor ⟶ G)
    (A : (schemeStack D).toSchPseudofunctor ⟶ G)
    (P : MorphismProperty Scheme.{0})
    (hL : IsRepresentableWith (HoldsViaSome P) L) :
    ∃ (V : Scheme.{0}) (h : V ⟶ D) (_ : P h) (s : V ⟶ C)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) A → Etale s)
      (c : sm(s) ≫ L ≅ sm(h) ≫ A),
      ∀ {T : Scheme.{0}} (z : (twoFiberProduct.{1, 0} L A).obj ⟨op T⟩),
        ∃ (Y : Scheme.{0}) (q : Y ⟶ T) (w : Y ⟶ V), Etale q ∧ Surjective q ∧
          Nonempty ((twoFiberProduct.map.{1, 0} L A q.op).obj z ≅
            ((twoFiberProduct.lift.{1, 0} L A (sm(s))
              (sm(h)) c).app ⟨op Y⟩).toFunctor.obj (schemePt w)) := by
  obtain ⟨R, hR⟩ := hL.2.2 D A
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := P) R.toBase).mp hR
  let h : π.U ⟶ D := yoneda.preimage (π.a ≫ R.toBase)
  let s : π.U ⟶ C := yoneda.preimage (π.a ≫ R.toSource)
  let a : (schemeStack π.U).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{1} R.space :=
    ofPresheafHom π.a
  let v : (schemeStack π.U).toSchPseudofunctor ⟶ twoFiberProduct.{1, 0} L A :=
    a ≫ R.bicategoricalEquivalence.hom
  let b : v ≫ twoFiberProduct.snd.{1, 0} L A ≅ sm(h) :=
    α_ a R.bicategoricalEquivalence.hom _ ≪≫
      whiskerLeftIso a R.bicategoricalEquivalenceToBase ≪≫
      (Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
      eqToIso (congrArg ofPresheafHom (yoneda.map_preimage (π.a ≫ R.toBase)).symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def h).symm
  let l : v ≫ twoFiberProduct.fst.{1, 0} L A ≅ sm(s) :=
    α_ a R.bicategoricalEquivalence.hom _ ≪≫
      whiskerLeftIso a R.bicategoricalEquivalenceToSource ≪≫
      (Pseudofunctor.ofPresheafMapComp π.a R.toSource).symm ≪≫
      eqToIso (congrArg ofPresheafHom (yoneda.map_preimage (π.a ≫ R.toSource)).symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def s).symm
  let c := whiskerRightIso l.symm L ≪≫ chartSquareIso L A v ≪≫ whiskerRightIso b A
  refine ⟨π.U, h, hπ, s, fun hA => etale_of_atlas_toSource R hA π, c, ?_⟩
  intro T z
  obtain ⟨Y, q, w, hq, hsur, ⟨d⟩⟩ := exists_cover_lift_spaceRep R π z
  refine ⟨Y, q, w, hq, hsur, ⟨d ≪≫ ?_⟩⟩
  let t := schemePt (d := op Y) w
  let B := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp b ⟨op Y⟩)).app t
  let F := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l ⟨op Y⟩)).app t
  refine CategoricalPullback.mkIso F B ?_
  change (L.app ⟨op Y⟩).toFunctor.map F.hom ≫
    ((c.hom.as.app ⟨op Y⟩).toNatTrans.app t) =
    ((v.app ⟨op Y⟩).toFunctor.obj t).iso.hom ≫ (A.app ⟨op Y⟩).toFunctor.map B.hom
  have hc : (c.hom.as.app ⟨op Y⟩).toNatTrans.app t =
      (L.app ⟨op Y⟩).toFunctor.map F.inv ≫
      ((chartSquareIso L A v).hom.as.app ⟨op Y⟩).toNatTrans.app t ≫
      (A.app ⟨op Y⟩).toFunctor.map B.hom := by
        change ((l.inv.as.app ⟨op Y⟩ ▷ L.app ⟨op Y⟩) ≫
          ((chartSquareIso L A v).hom.as.app ⟨op Y⟩ ≫ b.hom.as.app ⟨op Y⟩ ▷ A.app ⟨op Y⟩)).toNatTrans.app t = _
        erw [Cat.Hom.toNatTrans_comp, Cat.Hom.toNatTrans_comp, NatTrans.comp_app,
          NatTrans.comp_app, Cat.whiskerRight_app, Cat.whiskerRight_app]
        have eF : (l.inv.as.app ⟨op Y⟩).toNatTrans.app t = F.inv := by
          simp only [F, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
        have eB : (b.hom.as.app ⟨op Y⟩).toNatTrans.app t = B.hom := by
          simp only [B, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        erw [eF, eB]
        rfl'
  erw [hc, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, chartSquareIso_hom_app]
  rfl'

end HodgeAtoms.Stack
