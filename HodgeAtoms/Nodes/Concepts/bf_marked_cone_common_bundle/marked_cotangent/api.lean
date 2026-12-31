module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

variable {k : Type} [Field k] {X : StackOver (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- The ambient Picard representability predicate, written out: a section in degree
one is represented by an actual object of the derived Picard stack over the test,
up to an isomorphism of its base. -/
theorem isMarkedAmbientClass_iff :
    ∀ (Z : MarkedConeSlice X)
      [∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩)]
      (Y : DerivedCategory (mods(Z)))
      (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))),
      let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology
        Z.site.siteTopology
      let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
      let Pic := picardStackOfDerivedComplex J (U.mapDerivedCategory.obj Y)
      IsMarkedAmbientClass Z Y x m ↔ ∃ (z : Pic.CoGrothendieck) (ρ : z.base ≅ (pt(Z)).obj x),
        picardPointClass _ (isPicardStackOf_of_eq _ (Pic := Pic) rfl) z =
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj
              (U.mapDerivedCategory.obj Y)).obj.map ρ.hom.op
            ((((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y).hom.app
              (op ((pt(Z)).obj x))) m) := by
  intro Z _ Y x m J U Pic
  exact Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local cone-image predicate, written out: on an fppf covering sieve, the section
restricts to pullbacks of sections in the specified subset. -/
theorem markedLocally_iff (Z : MarkedConeSlice X)
    (Y : DerivedCategory (mods(Z)))
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x)) → Prop)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))) :
    markedLocally Z Y R x m ↔
      ∃ U : Sieve x.base, U ∈ Scheme.fppfTopology x.base ∧
        ∀ (y : X.X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x), U f.base →
          ∃ (z : X.X.toSchPseudofunctor.CoGrothendieck) (g : y ⟶ z)
            (n : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj z))),
            R z n ∧ ((hOne(Z)).obj Y).val.presheaf.map ((pt(Z)).map g).op n =
              ((hOne(Z)).obj Y).val.presheaf.map ((pt(Z)).map f).op m :=
  Iff.rfl

end HodgeAtoms.Stack
