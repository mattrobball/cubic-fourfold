module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.underlying_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.transport_unit
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

section Modules

variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify H AddCommGrpCat.{u + 1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
  {T : Sheaf H CommRingCat.{u + 1}}


set_option backward.isDefEq.respectTransparency false

/-- Comparing a module mate with a geometric mate identifies the underlying
scalar-extension map before transposing. -/
theorem markedUnderlyingComparison (f : RingedToposMorphism R S)
    (M : SheafOfModules.{u+1} (ringCatSheaf R))
    (N : SheafOfModules.{u+1} (ringCatSheaf S))
    (a : (modulePullback R S f).obj M ⟶ N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let V := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    ∀ b : f.geometric.L.obj (U.obj M) ⟶ V.obj N,
      modulePullbackMateOnTypes f M N a = f.geometric.adj.homEquiv _ _ b →
      modulePullbackUnitUnderlyingMap f M ≫ V.map a = b := by
  intro U V b hb
  apply (f.geometric.adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, ← modulePullbackUnitOnTypes_geometricMate,
    ← modulePullbackMateOnTypes_unit, hb]

/-- The underlying map of a composite of two normalized module comparisons
is the corresponding composite of geometric comparisons. -/
theorem markedNormalizedComposite (f : RingedToposMorphism R S)
    (g : RingedToposMorphism S T)
    (M : SheafOfModules.{u+1} (ringCatSheaf R))
    (N : SheafOfModules.{u+1} (ringCatSheaf S))
    (P : SheafOfModules.{u+1} (ringCatSheaf T))
    (a : (modulePullback R S f).obj M ⟶ N) (b : (modulePullback S T g).obj N ⟶ P) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    let V := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let W := SheafOfModules.toSheaf (ringCatSheaf T) ⋙ sheafCompose H (forget AddCommGrpCat.{u+1})
    ∀ (x : f.geometric.L.obj (U.obj M) ⟶ V.obj N)
      (y : g.geometric.L.obj (V.obj N) ⟶ W.obj P),
      modulePullbackMateOnTypes f M N a = f.geometric.adj.homEquiv _ _ x →
      modulePullbackMateOnTypes g N P b = g.geometric.adj.homEquiv _ _ y →
      modulePullbackUnitUnderlyingMap (f.comp g) M ≫ W.map
        ((modulePullbackCompIso f g).hom.app M ≫ (modulePullback S T g).map a ≫ b) =
        g.geometric.L.map x ≫ y := by
  intro U V W x y hx hy
  have hn : modulePullbackUnitUnderlyingMap g ((modulePullback R S f).obj M) ≫
      W.map ((modulePullback S T g).map a) =
      g.geometric.L.map (V.map a) ≫ modulePullbackUnitUnderlyingMap g N := by
    apply (g.geometric.adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
      ← modulePullbackUnitOnTypes_geometricMate, ← modulePullbackUnitOnTypes_geometricMate]
    exact (modulePullbackUnitOnTypes_naturality_mor g a).symm
  rw [W.map_comp, W.map_comp, ← Category.assoc, modulePullbackCompIso_underlyingUnit,
    Category.assoc, ← Category.assoc _ (W.map _), hn, Category.assoc,
    markedUnderlyingComparison g N P b y hy, ← Category.assoc, ← Functor.map_comp,
    markedUnderlyingComparison f M N a x hx]

end Modules
end HodgeAtoms.Stack
