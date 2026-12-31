module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.geometric_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.coordinate_over
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

/-- The action-domain comparison preserves test schemes and the affine coordinate strictly. -/
theorem actionDomain_equivalence_over {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}} (π : StackInGroupoids.Hom N X) (p : StackInGroupoids.Hom X (schemeStack Base))
    {F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}} (q : G ⟶ F)
    (E : N.toSchPseudofunctor.CoGrothendieck ⥤ G.CoGrothendieck) [E.IsEquivalence]
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget G ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor) :
    let P := map (TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) π)
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1} (scalarProdSnd (RingOnSchemes(Base)) F) q)
    ∃ S : (HodgeAtoms.Cones.actionDomain X N π p).CoGrothendieck ≌
        (TauCeti.Stack.twoFiberProduct.{2,1,0,1} (scalarProdSnd (RingOnSchemes(Base)) F) q).CoGrothendieck,
      S.functor ⋙ Q = P ⋙ E ∧
      ∃ h : S.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (TauCeti.Stack.twoFiberProduct.{2,1,0,1} (scalarProdSnd (RingOnSchemes(Base)) F) q) ⋙ Over.forget Base =
          Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.actionDomain X N π p),
        ∀ a, let he : (S.functor.obj a).base.left = a.base := congrArg (fun G => G.obj a) h
             he ▸ (S.functor.obj a).fiber.fst.1.as.down =
          a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) := by
  intro P Q
  obtain ⟨hp, hm, ho⟩ := actionDomain_coordinates π p
  obtain ⟨hq, hn, ht⟩ := nativeActionDomain_coordinates q
  obtain ⟨S,h,hs⟩ := equivalence_of_section_coordinates_over P Q
    (Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor)
    (Pseudofunctor.CoGrothendieck.forget G ⋙ Over.forget Base) E hE
    (fun a => a.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit))
    (fun b => b.fiber.fst.1.as.down) hm hn ho ht
  refine ⟨S, h, ?_⟩
  have he := (congrArg (fun H => H ⋙ Pseudofunctor.CoGrothendieck.forget G ⋙ Over.forget Base) h).trans
    (congrArg (fun G => P ⋙ G) hE)
  refine ⟨he, fun a => ?_⟩
  exact (hs a).choose_spec

end HodgeAtoms.Stack
