module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardCostructured
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_vector_bundle_projection_base_change
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem chartPullbackTotalEquivalence {N X : StackInGroupoids.{0}} {U : Scheme.{0}}
    (p : StackInGroupoids.Hom N X) (u : StackInGroupoids.Hom (schemeStack U) X) :
    let z : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{1,0} p u)
    let R := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} p u)
    ∃ E : (twoFibreProductStack p u).toSchPseudofunctor.CoGrothendieck ⥤
        CostructuredArrow (map p) ((map u).obj z),
      E.IsEquivalence ∧ E ⋙ CostructuredArrow.proj _ _ = L ∧
      ∀ x (f : R.obj x ⟶ z), E.obj x = CostructuredArrow.mk
        ((ι X.toSchPseudofunctor x.base).map x.fiber.iso.hom ≫ (map u).map f :
          (map p).obj (L.obj x) ⟶ (map u).obj z) := by
  intro z L R
  have hX : ∀ t, IsGroupoid (X.toSchPseudofunctor.obj t) := fun t => X.isGroupoid t.as.unop
  obtain ⟨γ, cell, inj, full, ess⟩ := coGrothendieck_twoFiberProduct_withCell.{0,1,0,1}
    (F := N.toSchPseudofunctor) (G := (schemeStack U).toSchPseudofunctor)
    (H := X.toSchPseudofunctor) p u
  obtain ⟨hz⟩ := nonempty_isTerminal_schemeStack_id U
  let W := (map u).obj z
  let H := Over.post (X := W) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
  have hH : H.IsEquivalence := totalCategory_overPost_isEquivalence X W
  let T := Over.post (X := z) (map u)
  have hTH : (T ⋙ H).IsEquivalence := totalCategory_overPost_isEquivalence (schemeStack U) z
  have hT : T.IsEquivalence := Functor.isEquivalence_of_comp_right T H
  let J := (Over.equivalenceOfIsTerminal hz).inverse ⋙ T
  have hJ : J.IsEquivalence := inferInstance
  let w := fun t => (map u).map (hz.from t)
  obtain ⟨E, he, hl, ho⟩ := chartCostructuredEquivalence L R (map p) (map u) γ inj full ess W w
    (fun {t s} f => Over.w (J.map f))
    (fun {t s} f g e => J.map_injective ((Over.forget W).map_injective e))
    (fun t s g e => by
      let m : J.obj t ⟶ J.obj s := Over.homMk g e
      exact ⟨J.preimage m, congrArg (fun a => a.left) (J.map_preimage m)⟩)
    (fun x g => by
      let a := J.objPreimage (Over.mk g)
      let e := J.objObjPreimageIso (Over.mk g)
      exact ⟨a, (Over.forget W).mapIso e, Over.w e.hom⟩)
  refine ⟨E, he, hl, fun x f => ?_⟩
  rw [ho x, cell x, hz.hom_ext f (hz.from (R.obj x))]

end HodgeAtoms.Stack.CotangentLocal
