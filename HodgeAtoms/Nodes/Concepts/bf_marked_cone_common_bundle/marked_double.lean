module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image


public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.two_term_class
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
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

variable {S : Scheme.{0}} {X : StackOver S} (Z : MarkedConeSlice X)

theorem IsLinearFlatMarking.mapIso (N : StackFiniteLocallyFreeModule X.X)
    {A B : mods(Z)} (i : A ≅ B)
    (s : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ A.val.presheaf)
    (hs : IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N A s) :
    ∃ t : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ B.val.presheaf,
      IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N B t ∧
      ∀ x (m : N.carrier.val.obj (op x)),
        t.hom.app (op x) (ULift.up m) =
          i.hom.val.app (op ((pt(Z)).obj x)) (s.hom.app (op x) (ULift.up m)) := by
  let U : (mods(Z)) ⥤ _ := SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _
  refine ⟨s ≪≫ Functor.isoWhiskerLeft (pt(Z)).op (U.mapIso i), ?_, fun x m => rfl⟩
  apply (IsLinearFlatMarking.iff Z.F Z.hF Z.hStk Z.site Z.e N B _).mpr
  intro b x
  obtain ⟨h, hsm⟩ := (IsLinearFlatMarking.iff Z.F Z.hF Z.hStk Z.site Z.e N A s).mp hs x
  refine ⟨h, fun a m => ?_⟩
  exact (congrArg (fun u : A.val.obj (op ((pt(Z)).obj x)) =>
    i.hom.val.app (op ((pt(Z)).obj x)) u) (hsm a m)).trans
    (map_smul (i.hom.val.app (op ((pt(Z)).obj x))).hom _ _)

theorem markedDoubleChartOfArrow (a : Arrow (mods(Z))) {Y : DerivedCategory (mods(Z))}
    (i : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj a) ≅ Y)
    (N M : StackFiniteLocallyFreeModule X.X) {r : ℕ}
    (rank : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale N) r)
    (s₀ : N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ a.left.val.presheaf)
    (h₀ : IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N a.left s₀)
    (s₁ : M.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ a.right.val.presheaf)
    (h₁ : IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e M a.right s₁) :
    ∃ d : MarkedDoubleChart Z M r Y, ∀ x m,
      markedClassOfSection d x m =
        (derivedCycleClass _ (doubleInclusion a) (doubleInclusion_d a) ≫ (hOne(Z)).map i.hom).val.app
          (op ((pt(Z)).obj x)) (s₁.hom.app (op x) (ULift.up m)) := by
  let C := (cochainDoubleFunctor (mods(Z)) 0).obj a
  have lo : C.IsStrictlyGE 0 :=
    (C.isStrictlyGE_iff 0).mpr fun j hj =>
      HomologicalComplex.isZero_double_X a.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
        (by decide) j (by omega) (by omega)
  have up : C.IsStrictlyLE 1 :=
    (C.isStrictlyLE_iff 1).mpr fun j hj =>
      HomologicalComplex.isZero_double_X a.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
        (by decide) j (by omega) (by omega)
  let l : C.X 0 ≅ a.left :=
    HomologicalComplex.doubleXIso₀ a.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) (by decide)
  let u : C.X 1 ≅ a.right :=
    HomologicalComplex.doubleXIso₁ a.hom (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) (by decide) (by decide)
  obtain ⟨t, ht, -⟩ := IsLinearFlatMarking.mapIso Z N l.symm s₀ h₀
  obtain ⟨s, hs, he⟩ := IsLinearFlatMarking.mapIso Z M u.symm s₁ h₁
  let d : MarkedDoubleChart Z M r Y := ⟨C, lo, up, i, N, rank, t, ht, s, hs⟩
  refine ⟨d, fun x m => (markedClassOfSection_eq d x m).trans ?_⟩
  let f := derivedCycleClass C (𝟙 (C.X 1)) ((C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _)
  have eq : u.inv ≫ (f ≫ (hOne(Z)).map i.hom) =
      derivedCycleClass _ (doubleInclusion a) (doubleInclusion_d a) ≫ (hOne(Z)).map i.hom := by
    rw [← Category.assoc]
    dsimp only [f]
    simp only [comp_derivedCycleClass, Category.comp_id, doubleInclusion_eq, u]
    rfl
  exact (congrArg (fun b : (C.X 1).val.obj (op ((pt(Z)).obj x)) =>
    (f ≫ (hOne(Z)).map i.hom).val.app (op ((pt(Z)).obj x)) b) (he x m)).trans
      (congrArg (fun g : a.right ⟶ (hOne(Z)).obj Y =>
        g.val.app (op ((pt(Z)).obj x)) (s₁.hom.app (op x) (ULift.up m))) eq)

end HodgeAtoms.Stack
