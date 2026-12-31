module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.underlying.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointRange
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- In a ringed square, a geometric identification between two normalized
composites determines the corresponding module square. -/
theorem markedModuleSquareOfUnderlying
    (M : SheafOfModules.{u+1} (ringCatSheaf R))
    (N : SheafOfModules.{u+1} (ringCatSheaf S))
    (P : SheafOfModules.{u+1} (ringCatSheaf R'))
    (A B : SheafOfModules.{u+1} (ringCatSheaf S'))
    (a : (modulePullback R S f).obj M ⟶ N)
    (b : (modulePullback S S' g).obj N ⟶ A)
    (c : (modulePullback R R' h).obj M ⟶ P)
    (d : (modulePullback R' S' f').obj P ⟶ B)
    (i : A ⟶ B) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let V := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let W := SheafOfModules.toSheaf (ringCatSheaf R') ⋙ sheafCompose J' (forget AddCommGrpCat.{u+1})
    let T := SheafOfModules.toSheaf (ringCatSheaf S') ⋙ sheafCompose K' (forget AddCommGrpCat.{u+1})
    ∀ (x : f.geometric.L.obj (U.obj M) ⟶ V.obj N)
      (y : g.geometric.L.obj (V.obj N) ⟶ T.obj A)
      (z : h.geometric.L.obj (U.obj M) ⟶ W.obj P)
      (t : f'.geometric.L.obj (W.obj P) ⟶ T.obj B),
      modulePullbackMateOnTypes f M N a = f.geometric.adj.homEquiv _ _ x →
      modulePullbackMateOnTypes g N A b = g.geometric.adj.homEquiv _ _ y →
      modulePullbackMateOnTypes h M P c = h.geometric.adj.homEquiv _ _ z →
      modulePullbackMateOnTypes f' P B d = f'.geometric.adj.homEquiv _ _ t →
      e.toGeometricIso.alpha.hom.app (U.obj M) ≫ f'.geometric.L.map z ≫ t =
        g.geometric.L.map x ≫ y ≫ T.map i →
      (modulePullbackTwoIso e).hom.app M ≫ (modulePullbackCompIso h f').hom.app M ≫
          (modulePullback R' S' f').map c ≫ d =
        (modulePullbackCompIso f g).hom.app M ≫ (modulePullback S S' g).map a ≫ b ≫ i := by
  intro U V W T x y z t ha hb hc hd hi
  have hl := markedNormalizedComposite f g M N A a b x y ha hb
  have hr := markedNormalizedComposite h f' M P B c d z t hc hd
  apply modulePullbackMateOnTypes_injective (f.comp g) M B
  rw [modulePullbackMateOnTypes_unit, modulePullbackMateOnTypes_unit,
    modulePullbackUnitOnTypes_geometricMate, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_right]
  apply congrArg
  rw [← Category.assoc _ b i, ← Category.assoc _ _ i,
    T.map_comp, ← Category.assoc, modulePullbackTwoIso_underlyingUnit, Category.assoc, hr,
    T.map_comp, ← Category.assoc _ _ (T.map i), hl, Category.assoc, hi]

end HodgeAtoms.Stack
