module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

local notation "sec(" Z "," W "," L "," t "," Y "," i "," x "," m ")" =>
  (((CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso L 1).inv.app Y ≫
    (hOne(W)).map (Iso.hom i)).val.app (op ((pt(W)).obj x))
    (((t) ((hOne(Z)).obj Y)).hom.app (op x) m))


theorem markedImageSquare {A B C D : Type*} (P : A → Prop) (Q : B → Prop)
    (u : A → C) (v : B → D) (a : A → B) (b : C → D)
    (ha : Function.Surjective a) (hb : Function.Injective b)
    (hp : ∀ x, P x ↔ Q (a x)) (hs : ∀ x, b (u x) = v (a x)) (z : C) :
    (∃ x, P x ∧ u x = z) ↔ ∃ y, Q y ∧ v y = b z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨a x, (hp x).mp hx, (hs x).symm⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, rfl⟩ := ha y
    exact ⟨x, (hp x).mpr hy, hb ((hs x).trans h)⟩

variable {S : Scheme.{0}} {X : StackOver S}

set_option backward.isDefEq.respectTransparency false in
theorem markedSectionIso
    (Z W : MarkedConeSlice X)
    (L : mods(Z) ⥤ mods(W)) [L.IsEquivalence] [L.Additive]
    (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf)
    {Y : DerivedCategory (mods(Z))} {T : DerivedCategory (mods(W))}
    (i : L.mapDerivedCategory.obj Y ≅ T) (x : X.X.toSchPseudofunctor.CoGrothendieck) :
    Function.Bijective (fun m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x)) =>
      sec(Z,W,L,t,Y,i,x,m)) := by
  let e := ((L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y) ≪≫
    (hOne(W)).mapIso i
  let U := SheafOfModules.forget.{1} (ringCatSheaf ringF(W)) ⋙
    PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj
  exact (ConcreteCategory.bijective_of_isIso ((U.mapIso e).hom.app (op ((pt(W)).obj x)))).comp
    (ConcreteCategory.bijective_of_isIso ((t ((hOne(Z)).obj Y)).hom.app (op x)))

set_option backward.isDefEq.respectTransparency false in
theorem markedDualSectionNaturality
    (Z W : MarkedConeSlice X)
    (L : mods(Z) ⥤ mods(W)) [L.IsEquivalence] [L.Additive]
    (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf)
    (nat : ∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m))
    {A B : DerivedCategory (mods(Z))} {C D : DerivedCategory (mods(W))}
    (i : L.mapDerivedCategory.obj A ≅ C) (j : L.mapDerivedCategory.obj B ≅ D)
    (f : A ⟶ B) (g : C ⟶ D) (h : L.mapDerivedCategory.map f ≫ j.hom = i.hom ≫ g)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj A).val.obj (op ((pt(Z)).obj x))) :
    sec(Z,W,L,t,B,j,x,(((hOne(Z)).map f).val.app (op ((pt(Z)).obj x)) m)) =
      ((hOne(W)).map g).val.app (op ((pt(W)).obj x)) (sec(Z,W,L,t,A,i,x,m)) := by
  let η := (L.mapDerivedCategoryCompHomologyFunctorIso 1).inv
  have hη : L.map ((hOne(Z)).map f) ≫ η.app B =
      η.app A ≫ (hOne(W)).map (L.mapDerivedCategory.map f) := η.naturality f
  have eq : L.map ((hOne(Z)).map f) ≫ η.app B ≫ (hOne(W)).map j.hom =
      (η.app A ≫ (hOne(W)).map i.hom) ≫ (hOne(W)).map g := by
    rw [← Category.assoc, hη, Category.assoc, Category.assoc,
      ← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_comp]
  let w := op ((pt(W)).obj x)
  let v := (t ((hOne(Z)).obj A)).hom.app (op x) m
  exact (congrArg (fun y : (L.obj ((hOne(Z)).obj B)).val.obj w =>
    (η.app B ≫ (hOne(W)).map j.hom).val.app w y)
      (nat _ _ ((hOne(Z)).map f) x m).symm).trans
    (congrArg (fun q => q.val.app w v) eq)

end HodgeAtoms.Stack
