module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_native
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_geometric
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

/-- The scalar-line comparison preserves test schemes and the affine coordinate strictly. -/
theorem scalarLine_equivalence_over {Base : Scheme.{0}}
    {X : StackInGroupoids.{0}} (p : StackInGroupoids.Hom X (schemeStack Base))
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2})
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck) [E.IsEquivalence]
    (hE : E ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) :
    let P := map (TauCeti.Stack.twoFiberProduct.snd.{1,0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p)
    let Q := map (scalarProdSnd (RingOnSchemes(Base)) F)
    ∃ S : (HodgeAtoms.Cones.a1OfX X p).CoGrothendieck ≌
        (scalarProdPseudofunctor (RingOnSchemes(Base)) F).CoGrothendieck,
      S.functor ⋙ Q = P ⋙ E ∧
      ∃ h : S.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (scalarProdPseudofunctor (RingOnSchemes(Base)) F) ⋙ Over.forget Base =
          Pseudofunctor.CoGrothendieck.forget (HodgeAtoms.Cones.a1OfX X p),
        ∀ a, let he : (S.functor.obj a).base.left = a.base := congrArg (fun G => G.obj a) h
             he ▸ (S.functor.obj a).fiber.1.as.down =
          a.fiber.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) := by
  intro P Q
  obtain ⟨hp, hm, ho⟩ := a1OfX_coordinates p
  obtain ⟨hq, hn, ht⟩ := scalarProdSnd_coordinates F
  obtain ⟨S,h,hs⟩ := equivalence_of_section_coordinates_over P Q
    (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base) E hE
    (fun a => a.fiber.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit))
    (fun b => b.fiber.1.as.down) hm hn ho ht
  refine ⟨S, h, ?_⟩
  have he := (congrArg (fun G => G ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base) h).trans
    (congrArg (fun G => P ⋙ G) hE)
  refine ⟨he, fun a => ?_⟩
  exact (hs a).choose_spec

end HodgeAtoms.Stack
