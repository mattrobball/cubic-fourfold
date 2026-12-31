module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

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

structure MarkedDoubleChart {S : Scheme.{0}} {X : StackOver S} (Z : MarkedConeSlice X)
    (M : StackFiniteLocallyFreeModule X.X) (r : ℕ) (Y : DerivedCategory (mods(Z))) where
  C : CochainComplex (mods(Z)) ℤ
  ge : C.IsStrictlyGE 0
  le : C.IsStrictlyLE 1
  i : DerivedCategory.Q.obj C ≅ Y
  N : StackFiniteLocallyFreeModule X.X
  rank : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale N) r
  s₀ : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ (C.X 0).val.presheaf
  lin₀ : IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N (C.X 0) s₀
  s₁ : M.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ (C.X 1).val.presheaf
  lin₁ : IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e M (C.X 1) s₁

noncomputable def markedClassOfSection {S : Scheme.{0}} {X : StackOver S} {Z : MarkedConeSlice X}
    {M : StackFiniteLocallyFreeModule X.X} {r : ℕ} {Y : DerivedCategory (mods(Z))}
    (d : MarkedDoubleChart Z M r Y) (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : M.carrier.val.obj (op x)) :
    ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x)) :=
  letI := d.le
  (derivedCycleClass d.C (𝟙 (d.C.X 1))
    ((d.C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
      (hOne(Z)).map d.i.hom).val.app (op ((pt(Z)).obj x)) (d.s₁.hom.app (op x) (ULift.up s))

theorem markedClassOfSection_eq {S : Scheme.{0}} {X : StackOver S} {Z : MarkedConeSlice X}
    {M : StackFiniteLocallyFreeModule X.X} {r : ℕ} {Y : DerivedCategory (mods(Z))}
    (d : MarkedDoubleChart Z M r Y) (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (s : M.carrier.val.obj (op x)) :
    markedClassOfSection d x s =
  letI := d.le
  (derivedCycleClass d.C (𝟙 (d.C.X 1))
    ((d.C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _) ≫
      (hOne(Z)).map d.i.hom).val.app (op ((pt(Z)).obj x)) (d.s₁.hom.app (op x) (ULift.up s)) := by rfl

variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

structure IsMarkedImage (Z : MarkedConeSlice X)
    (P : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(Z)).obj dualF(Z,hX,E)).val.obj (op ((pt(Z)).obj x)) → Prop) : Prop where
  realizes : ∃ (a : SmoothAtlas B.X.toSchPseudofunctor)
      (A : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ p.left)),
    RealizesObstructionTheoryConeEmbedding.{0,0} hB.1 Z.F Z.hF Z.hStk Z.site (Z.e.hom ≫ p.left)
      Z.hM.1 a A ob(Z,hX,E)
      ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left (Z.e.hom ≫ p.left) Z.e.hom
          (𝟙 B.X.toSchPseudofunctor)
          (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
            (b := B.X.toSchPseudofunctor) (Z.e.hom ≫ p.left)).symm E.presentation A).val)
      (fun Ecal image model =>
        letI : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
        let U : (mods(Z)) ⥤ Sheaf ((AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology) AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
        let D := U.mapDerivedCategory.obj dualF(Z,hX,E)
        ∃ hP : IsPicardStackOf D (dmStackDualPicard Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E)),
          ∀ x m, P x m ↔ ∃ y : Ecal.toSchPseudofunctor.CoGrothendieck,
            image.subcone.objects.prop ⟨op y.base⟩ y.fiber ∧
            ∃ ρ : (model.functor.obj y).base ≅ (pt(Z)).obj x,
              picardPointClass D hP (model.functor.obj y) =
                ((DerivedCategory.homologyFunctor _ 1).obj D).obj.map ρ.hom.op
                  (((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E)).hom.app
                    (op ((pt(Z)).obj x)) m))

end HodgeAtoms.Stack
