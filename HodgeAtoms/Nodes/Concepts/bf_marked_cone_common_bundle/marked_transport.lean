module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self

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

local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)
local notation "pic(" Z "," K ")" => (dmStackDualPicard (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) K)
local notation "sec(" Z "," W "," L "," t "," Y "," i "," x "," m ")" =>
  (((CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso L 1).inv.app Y ≫
    (hOne(W)).map (Iso.hom i)).val.app (op ((pt(W)).obj x))
    (((t) ((hOne(Z)).obj Y)).hom.app (op x) m))


variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)

set_option backward.isDefEq.respectTransparency false in
theorem markedCone_classTransport (F : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (j : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution)
    (square : j.hom ≫ F.morphism = E.morphism ≫
      (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation F.presentation).hom)
    (Z W : MarkedConeSlice X) (P Q)
    (hP : IsMarkedImage hX hB p E Z P) (hQ : IsMarkedImage hX hB p F W Q) :
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ i : L.mapDerivedCategory.obj dualF(Z,hX,E) ≅ dualF(W,hX,F),
        ∀ x m, P x m ↔ Q x (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E) ≫
          (hOne(W)).map i.hom).val.app (op ((pt(W)).obj x))
          ((t ((hOne(Z)).obj dualF(Z,hX,E))).hom.app (op x) m)) := by
  let g := j.hom ≫ F.morphism
  obtain ⟨R, hR, r⟩ := markedConeFactor hX hB p E F.presentation Z P hP
  obtain ⟨S, hS, s⟩ := markedConeFactor hX hB p F F.presentation W Q hQ
  rw [← square] at r
  rw [dmCotangentIdentitySquareIso_self, Category.comp_id] at s
  obtain ⟨L, hL, hA, t, nat, lin, i, hi⟩ := markedCotangentTransport hX hB p F.presentation Z W R S hR hS
  let J := (dx(W,hX)).mapIso j.symm.op
  let I := i.app (op (DerivedCategory.Q.obj E.resolution)) ≪≫ J
  let K := i.app (op cot(F.presentation,hX,hB))
  have eq : L.mapDerivedCategory.map ((dx(Z,hX)).map g.op) ≫ I.hom =
      K.hom ≫ (dx(W,hX)).map F.morphism.op := by
    have h : L.mapDerivedCategory.map ((dx(Z,hX)).map g.op) ≫
        i.hom.app (op (DerivedCategory.Q.obj E.resolution)) =
        i.hom.app (op cot(F.presentation,hX,hB)) ≫ (dx(W,hX)).map g.op :=
      i.hom.naturality g.op
    change L.mapDerivedCategory.map _ ≫ i.hom.app _ ≫ (dx(W,hX)).map j.inv.op = _
    rw [← Category.assoc, h, Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hj : g.op ≫ j.inv.op = F.morphism.op := by
      rw [← op_comp]
      dsimp only [g]
      rw [Iso.inv_hom_id_assoc]
    rw [hj] <;> rfl
  refine ⟨L, hL, hA, t, nat, lin, I, ?_⟩
  intro x m
  exact (r x m).trans ((markedImageSquare (R x) (S x)
    (fun y => ((hOne(Z)).map ((dx(Z,hX)).map g.op)).val.app (op ((pt(Z)).obj x)) y)
    (fun y => ((hOne(W)).map ((dx(W,hX)).map F.morphism.op)).val.app (op ((pt(W)).obj x)) y)
    _ _ (markedSectionIso Z W L t K x).surjective (markedSectionIso Z W L t I x).injective
    (hi x) (markedDualSectionNaturality Z W L t nat K I _ _ eq x) m).trans (s x _).symm)

end HodgeAtoms.Stack
