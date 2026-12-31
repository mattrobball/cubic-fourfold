module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_scalar
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.restriction_ring
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.module_restriction.api
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

set_option backward.isDefEq.respectTransparency false in
theorem markedRestrictionAdjunction (F : D ⥤ C) [F.IsContinuous K J]
    (a : F.op ⋙ R.obj ≅ S.obj) (f : RingedToposMorphism R S)
    (e : f.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) K J) :
    let H := SheafOfModules.pushforward.{u+1} (F := F) (R := ringCatSheaf R) (S := ringCatSheaf S)
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    ∀ β : modulePullback R S f ≅ H,
      (∀ (adj : modulePullback R S f ⊣ moduleDirectImage f),
        adj = modulePullbackDirectImageAdjunction R S f → ∀ M,
        HEq (U.map (adj.homEquiv M (H.obj M) (β.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying f)).hom.app (H.obj M))
          (f.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
      ∀ M, HEq (modulePullbackMateOnTypes f M (H.obj M) (β.hom.app M))
        (f.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M))) := by
  intro H U β hb M
  rw [modulePullbackMateOnTypes_apply]
  exact hb _ rfl M

end HodgeAtoms.Stack
