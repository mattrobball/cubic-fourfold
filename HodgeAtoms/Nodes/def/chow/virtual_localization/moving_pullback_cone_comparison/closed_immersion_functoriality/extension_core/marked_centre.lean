module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_vector_bundle_projection_base_change
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.marked_cell
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pair_atlas
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack (twoFiberProduct)
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

set_option backward.isDefEq.respectTransparency false in
/-- Two pointed étale charts admit a common étale chart with a lift of the marked
pair after a covering. The two composites on the cover are the prescribed arrows. -/
theorem coneSpecialization_markedCentre {X : StackInGroupoids.{0}} {C D T : Scheme.{0}}
    (L : StackInGroupoids.Hom (schemeStack C) X) (A : StackInGroupoids.Hom (schemeStack D) X)
    (hL : IsRepresentableWith (HoldsViaSome @Etale) L)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) A)
    (o : X.toSchPseudofunctor.obj ⟨op T⟩)
    (f : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject L)
    (g : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject A) :
    ∃ (V : Scheme.{0}) (h : V ⟶ D) (_ : Etale h) (s : V ⟶ C) (_ : Etale s)
      (c : sm(s) ≫ L ≅ sm(h) ≫ A) (Y : Scheme.{0}) (q : Y ⟶ T) (w : Y ⟶ V),
      Etale q ∧ Surjective q ∧
      let z : (schemeStack V).toSchPseudofunctor.CoGrothendieck := ⟨Y, ⟨⟨w⟩⟩⟩
      ∃ (a : (map sm(s)).obj z ⟶ ⟨C, ⟨⟨𝟙 C⟩⟩⟩)
        (b : (map sm(h)).obj z ⟶ ⟨D, ⟨⟨𝟙 D⟩⟩⟩)
        (δ : (map A).obj ((map sm(h)).obj z) ⟶ ⟨T, o⟩),
        δ.base = q ∧ a.base = q ≫ f.base ∧ b.base = q ≫ g.base ∧
        δ ≫ f = (ι X.toSchPseudofunctor Y).map
          ((c.inv.as.app ⟨op Y⟩).toNatTrans.app z.fiber) ≫ (map L).map a ∧
        δ ≫ g = (map A).map b := by
  obtain ⟨e, he⟩ := coneSpecialization_markedCell L A o f g
  obtain ⟨V, h, eh, s, es, c, cover⟩ := coneSpecialization_pairAtlas L A (@Etale) hL
  let z : (twoFiberProduct.{1,0} L A).CoGrothendieck := ⟨T, ⟨⟨⟨f.base⟩⟩, ⟨⟨g.base⟩⟩, e⟩⟩
  obtain ⟨Y, q, w, eq, sur, ⟨k⟩⟩ := cover z.fiber
  rw [schemePt_eq_mk] at k
  let t : (schemeStack V).toSchPseudofunctor.CoGrothendieck := ⟨Y, ⟨⟨w⟩⟩⟩
  let B := twoFiberProduct.lift.{1,0} L A sm(s) sm(h) c
  let m : (map B).obj t ⟶ z := ⟨q, k.inv⟩
  obtain ⟨δ, hδ, hf, hg⟩ := he m
  refine ⟨V, h, eh, s, es hA, c, Y, q, w, eq, sur,
    (map (twoFiberProduct.fst L A)).map m ≫ schemeStackHomT T f.base,
    (map (twoFiberProduct.snd L A)).map m ≫ schemeStackHomT T g.base, δ, hδ,
    congrArg (q ≫ ·) (schemeStackHomT_base T f.base),
    congrArg (q ≫ ·) (schemeStackHomT_base T g.base), hf, hg⟩

end HodgeAtoms.Stack
