module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_local_transport

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Pretriangulated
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
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1
local notation "sec(" Z "," W "," L "," t "," Y "," i "," x "," m ")" =>
  (((CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso L 1).inv.app Y ≫
    (hOne(W)).map (Iso.hom i)).val.app (op ((pt(W)).obj x))
    (((t) ((hOne(Z)).obj Y)).hom.app (op x) m))

variable {k : Type} [Field k] {X : StackOver (Spec (CommRingCat.of k))}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison between two slices of the first cohomology of the duals of complexes on `X` commutes with maps of
complexes. -/
theorem markedSection_transport_naturality (hX : IsSeparatedDMFiniteType X) (Z W : MarkedConeSlice X)
    (L : mods(Z) ⥤ mods(W)) [L.IsEquivalence] [L.Additive]
    (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf)
    (nat : ∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m))
    (i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX))
    {K C : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))} (φ : K ⟶ C)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (n : ((hOne(Z)).obj ((dx(Z,hX)).obj (op C))).val.obj (op ((pt(Z)).obj x))) :
    sec(Z,W,L,t,((dx(Z,hX)).obj (op K)),(i.app (op K)),x,(((hOne(Z)).map ((dx(Z,hX)).map φ.op)).val.app (op ((pt(Z)).obj x)) n)) =
      ((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((dx(Z,hX)).obj (op C)) ≫
        (hOne(W)).map (i.app (op C)).hom ≫ (hOne(W)).map ((dx(W,hX)).map φ.op)).val.app (op ((pt(W)).obj x))
        ((t ((hOne(Z)).obj ((dx(Z,hX)).obj (op C)))).hom.app (op x) n) := by
  have e : L.map ((hOne(Z)).map ((dx(Z,hX)).map φ.op)) ≫
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((dx(Z,hX)).obj (op K)) ≫ (hOne(W)).map (i.app (op K)).hom =
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((dx(Z,hX)).obj (op C)) ≫
        (hOne(W)).map (i.app (op C)).hom ≫ (hOne(W)).map ((dx(W,hX)).map φ.op) := by
    have e₁ := (L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.naturality ((dx(Z,hX)).map φ.op)
    have e₂ := i.hom.naturality φ.op
    rw [← Category.assoc]
    refine (congrArg (· ≫ (hOne(W)).map (i.app (op K)).hom) e₁).trans ?_
    rw [Category.assoc]
    refine congrArg _ ?_
    refine ((hOne(W)).map_comp _ _).symm.trans ((congrArg (hOne(W)).map e₂).trans ((hOne(W)).map_comp _ _))
  rw [← e, ← nat]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Suppose that the comparison between two slices matches the sections lying locally in `R` with those lying locally in `S`,
for the dual of a complex `C` on `X`. For a map `K ⟶ C` it then matches the sections lying locally in the images of `R` and
`S` in the dual of `K`. -/
theorem markedLocally_image_transport (hX : IsSeparatedDMFiniteType X) (Z W : MarkedConeSlice X)
    (L : mods(Z) ⥤ mods(W)) [L.IsEquivalence] [L.Additive]
    (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf)
    (nat : ∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m))
    (i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX))
    {K C : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))} (φ : K ⟶ C)
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(Z)).obj ((dx(Z,hX)).obj (op C))).val.obj (op ((pt(Z)).obj x)) → Prop)
    (S : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(W)).obj ((dx(W,hX)).obj (op C))).val.obj (op ((pt(W)).obj x)) → Prop)
    (loc : ∀ x m, markedLocally Z ((dx(Z,hX)).obj (op C)) R x m ↔
      markedLocally W ((dx(W,hX)).obj (op C)) S x (sec(Z,W,L,t,((dx(Z,hX)).obj (op C)),(i.app (op C)),x,m)))
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (n : ((hOne(Z)).obj ((dx(Z,hX)).obj (op K))).val.obj (op ((pt(Z)).obj x))) :
    markedLocally Z ((dx(Z,hX)).obj (op K)) (fun y n => ∃ l, R y l ∧
        ((hOne(Z)).map ((dx(Z,hX)).map φ.op)).val.app (op ((pt(Z)).obj y)) l = n) x n ↔
      markedLocally W ((dx(W,hX)).obj (op K)) (fun y n => ∃ l, S y l ∧
        ((hOne(W)).map ((dx(W,hX)).map φ.op)).val.app (op ((pt(W)).obj y)) l = n) x
          (sec(Z,W,L,t,((dx(Z,hX)).obj (op K)),(i.app (op K)),x,n)) := by
  let j : ∀ T, L.obj ((hOne(Z)).obj ((dx(Z,hX)).obj (op T))) ≅ (hOne(W)).obj ((dx(W,hX)).obj (op T)) := fun T =>
    (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app ((dx(Z,hX)).obj (op T)) ≪≫ (hOne(W)).mapIso (i.app (op T))
  let VZ := SheafOfModules.forget.{1} (ringCatSheaf ringF(Z)) ⋙ PresheafOfModules.toPresheaf (ringCatSheaf ringF(Z)).obj
  let VW := SheafOfModules.forget.{1} (ringCatSheaf ringF(W)) ⋙ PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj
  let a : ∀ T, (pt(Z)).op ⋙ ((hOne(Z)).obj ((dx(Z,hX)).obj (op T))).val.presheaf ≅
      (pt(W)).op ⋙ ((hOne(W)).obj ((dx(W,hX)).obj (op T))).val.presheaf := fun T =>
    t _ ≪≫ CategoryTheory.Functor.isoWhiskerLeft (pt(W)).op (VW.mapIso (j T))
  have h := markedLocalImage_transport Scheme.fppfTopology X.X.toSchPseudofunctor (a C) (a K)
    (CategoryTheory.Functor.whiskerLeft (pt(Z)).op (VZ.map ((hOne(Z)).map ((dx(Z,hX)).map φ.op))))
    (CategoryTheory.Functor.whiskerLeft (pt(W)).op (VW.map ((hOne(W)).map ((dx(W,hX)).map φ.op)))) ?_ R S
    (fun y m => (markedLocally_iff Z _ R y m).symm.trans ((loc y m).trans (markedLocally_iff W _ S y _))) x n
  · exact (markedLocally_iff Z _ _ x n).trans (h.trans (markedLocally_iff W _ _ x _).symm)
  · ext y m
    exact (markedSection_transport_naturality hX Z W L t nat i φ y.unop m).symm

end HodgeAtoms.Stack
