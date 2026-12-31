module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_class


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

theorem markedDoubleChart_reindex {S : Scheme.{0}} {X : StackOver S} (Z W : MarkedConeSlice X)
    (L : mods(Z) ⥤ mods(W)) [L.IsEquivalence] [L.Additive]
    (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf)
    (nat : ∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m))
    (lin : ∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M))
    {Y : DerivedCategory (mods(Z))} {T : DerivedCategory (mods(W))}
    (i : L.mapDerivedCategory.obj Y ≅ T)
    {M : StackFiniteLocallyFreeModule X.X} {r : ℕ} (d : MarkedDoubleChart Z M r Y) :
    ∃ d' : MarkedDoubleChart W M r T, ∀ x s,
      let m := markedClassOfSection d x s
      markedClassOfSection d' x s = (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y ≫
          (hOne(W)).map i.hom).val.app (op ((pt(W)).obj x))
          ((t ((hOne(Z)).obj Y)).hom.app (op x) m)) := by
  let C' : CochainComplex (mods(W)) ℤ :=
    (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj d.C
  have hge : C'.IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    letI : d.C.IsStrictlyGE 0 := d.ge
    exact L.map_isZero (d.C.isZero_of_isStrictlyGE 0 i hi)
  have hle : C'.IsStrictlyLE 1 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    letI : d.C.IsStrictlyLE 1 := d.le
    exact L.map_isZero (d.C.isZero_of_isStrictlyLE 1 i hi)
  let i' : DerivedCategory.Q.obj C' ≅ T :=
    (L.mapDerivedCategoryFactors.app d.C).symm ≪≫
      L.mapDerivedCategory.mapIso d.i ≪≫ i
  let s₀ : d.N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
      (pt(W)).op ⋙ (C'.X 0).val.presheaf :=
    d.s₀ ≪≫ t (d.C.X 0)
  let s₁ : M.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
      (pt(W)).op ⋙ (C'.X 1).val.presheaf :=
    d.s₁ ≪≫ t (d.C.X 1)
  have lin₀ : IsLinearFlatMarking W.F W.hF W.hStk W.site W.e d.N (C'.X 0) s₀ :=
    lin d.N (d.C.X 0) d.s₀ d.lin₀
  have lin₁ : IsLinearFlatMarking W.F W.hF W.hStk W.site W.e M (C'.X 1) s₁ :=
    lin M (d.C.X 1) d.s₁ d.lin₁
  let d' : MarkedDoubleChart W M r T :=
    { C := C', ge := hge, le := hle, i := i', N := d.N, rank := d.rank,
      s₀ := s₀, lin₀ := lin₀, s₁ := s₁, lin₁ := lin₁ }
  refine ⟨d', ?_⟩
  intro x s
  change markedClassOfSection d' x s =
    (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y ≫
      (hOne(W)).map i.hom).val.app (op ((pt(W)).obj x))
      ((t ((hOne(Z)).obj Y)).hom.app (op x) (markedClassOfSection d x s)))
  let hx : (𝟙 (d.C.X 1)) ≫ d.C.d 1 2 = 0 := by
    letI : d.C.IsStrictlyLE 1 := d.le
    exact (d.C.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _
  let hx' : (𝟙 (C'.X 1)) ≫ C'.d 1 2 = 0 := by
    letI : C'.IsStrictlyLE 1 := hle
    exact (C'.isZero_of_isStrictlyLE 1 2 (by decide)).eq_of_tgt _ _
  let cyc : d.C.X 1 ⟶ (hOne(Z)).obj (DerivedCategory.Q.obj d.C) :=
    derivedCycleClass d.C (𝟙 (d.C.X 1)) hx
  let ι := L.mapDerivedCategoryCompHomologyFunctorIso 1
  have hcyc : derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫
      (hOne(W)).map (L.mapDerivedCategoryFactors.inv.app d.C) ≫
        ι.hom.app (DerivedCategory.Q.obj d.C) = L.map cyc := by
    simpa only [CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.mapHomologicalComplex_obj_X, C', ι, cyc] using
      HodgeAtoms.derivedCycleClass_functor L d.C (𝟙 (d.C.X 1)) hx
  have hcyc' : derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫
      (hOne(W)).map (L.mapDerivedCategoryFactors.inv.app d.C) =
      L.map cyc ≫ ι.inv.app (DerivedCategory.Q.obj d.C) := by
    have h := congrArg (fun z => z ≫ ι.inv.app (DerivedCategory.Q.obj d.C)) hcyc
    simpa [Category.assoc, CategoryTheory.Iso.hom_inv_id_app] using h
  have hnat : ι.inv.app (DerivedCategory.Q.obj d.C) ≫
      (hOne(W)).map (L.mapDerivedCategory.map d.i.hom) =
      L.map ((hOne(Z)).map d.i.hom) ≫ ι.inv.app Y := by
    simpa only [CategoryTheory.Functor.comp_map] using (ι.inv.naturality d.i.hom).symm
  have hcomp : derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫
      (hOne(W)).map i'.hom =
      L.map (cyc ≫ (hOne(Z)).map d.i.hom) ≫
        ι.inv.app Y ≫ (hOne(W)).map i.hom := by
    have hi' : i'.hom = (L.mapDerivedCategoryFactors.app d.C).inv ≫
        L.mapDerivedCategory.map d.i.hom ≫ i.hom := rfl
    calc
      derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫ (hOne(W)).map i'.hom
          = derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫
              ((hOne(W)).map (L.mapDerivedCategoryFactors.inv.app d.C) ≫
                (hOne(W)).map (L.mapDerivedCategory.map d.i.hom) ≫
                  (hOne(W)).map i.hom) := by
              rw [hi', CategoryTheory.Iso.app_inv]
              simp only [CategoryTheory.Functor.map_comp]
          _ = (derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫
                (hOne(W)).map (L.mapDerivedCategoryFactors.inv.app d.C)) ≫
                ((hOne(W)).map (L.mapDerivedCategory.map d.i.hom) ≫
                  (hOne(W)).map i.hom) := by
              rw [Category.assoc]
          _ = (L.map cyc ≫ ι.inv.app (DerivedCategory.Q.obj d.C)) ≫
                ((hOne(W)).map (L.mapDerivedCategory.map d.i.hom) ≫
                  (hOne(W)).map i.hom) := by
              rw [hcyc']
          _ = L.map cyc ≫
                ((ι.inv.app (DerivedCategory.Q.obj d.C) ≫
                  (hOne(W)).map (L.mapDerivedCategory.map d.i.hom)) ≫
                  (hOne(W)).map i.hom) := by
              simp only [Category.assoc]
          _ = L.map cyc ≫
                ((L.map ((hOne(Z)).map d.i.hom) ≫ ι.inv.app Y) ≫
                  (hOne(W)).map i.hom) := by
              rw [hnat]
          _ = (L.map cyc ≫ L.map ((hOne(Z)).map d.i.hom)) ≫
                (ι.inv.app Y ≫ (hOne(W)).map i.hom) := by
              simp only [Category.assoc]
          _ = L.map (cyc ≫ (hOne(Z)).map d.i.hom) ≫
                ι.inv.app Y ≫ (hOne(W)).map i.hom := by
              rw [← CategoryTheory.Functor.map_comp]
  let sval := d.s₁.hom.app (op x) (ULift.up s)
  have hd' : markedClassOfSection d' x s =
      ((derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫ (hOne(W)).map i'.hom).val.app
        (op ((pt(W)).obj x))) ((t (d.C.X 1)).hom.app (op x) sval) := by
    simp only [markedClassOfSection_eq d' x s, d', s₁, sval, Iso.trans_hom,
      CategoryTheory.NatTrans.comp_app]
    have hcomp_s₁ : (d.s₁.hom.app (op x) ≫ (t (d.C.X 1)).hom.app (op x)) (ULift.up s) =
        (t (d.C.X 1)).hom.app (op x) (d.s₁.hom.app (op x) (ULift.up s)) :=
      CategoryTheory.comp_apply (d.s₁.hom.app (op x))
        ((t (d.C.X 1)).hom.app (op x)) (ULift.up s)
    rw [hcomp_s₁]
  have hm : markedClassOfSection d x s =
      ((cyc ≫ (hOne(Z)).map d.i.hom).val.app (op ((pt(Z)).obj x))) sval := by
    simp only [markedClassOfSection_eq d x s, cyc, sval]
  have hnat_elem : ((L.map (cyc ≫ (hOne(Z)).map d.i.hom)).val.app
        (op ((pt(W)).obj x))) ((t (d.C.X 1)).hom.app (op x) sval) =
      (t ((hOne(Z)).obj Y)).hom.app (op x) (markedClassOfSection d x s) := by
    rw [hm]
    exact nat (d.C.X 1) ((hOne(Z)).obj Y) (cyc ≫ (hOne(Z)).map d.i.hom) x sval
  calc
    markedClassOfSection d' x s
        = ((derivedCycleClass C' (𝟙 (C'.X 1)) hx' ≫
            (hOne(W)).map i'.hom).val.app (op ((pt(W)).obj x)))
            ((t (d.C.X 1)).hom.app (op x) sval) := hd'
    _ = ((L.map (cyc ≫ (hOne(Z)).map d.i.hom) ≫ ι.inv.app Y ≫
            (hOne(W)).map i.hom).val.app (op ((pt(W)).obj x)))
            ((t (d.C.X 1)).hom.app (op x) sval) := by
          exact congrArg (fun φ => φ.val.app (op ((pt(W)).obj x))
            ((t (d.C.X 1)).hom.app (op x) sval)) hcomp
    _ = ((ι.inv.app Y ≫ (hOne(W)).map i.hom).val.app
            (op ((pt(W)).obj x)))
            (((L.map (cyc ≫ (hOne(Z)).map d.i.hom)).val.app
              (op ((pt(W)).obj x)))
              ((t (d.C.X 1)).hom.app (op x) sval)) := by
          simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app]
          have h₁ := CategoryTheory.comp_apply
            ((L.map (cyc ≫ (hOne(Z)).map d.i.hom)).val.app (op ((pt(W)).obj x)))
            ((ι.inv.app Y).val.app (op ((pt(W)).obj x)) ≫
              ((hOne(W)).map i.hom).val.app (op ((pt(W)).obj x)))
            ((t (d.C.X 1)).hom.app (op x) sval)
          have h₂ := CategoryTheory.comp_apply
            ((ι.inv.app Y).val.app (op ((pt(W)).obj x)))
            (((hOne(W)).map i.hom).val.app (op ((pt(W)).obj x)))
            (((L.map (cyc ≫ (hOne(Z)).map d.i.hom)).val.app (op ((pt(W)).obj x)))
              ((t (d.C.X 1)).hom.app (op x) sval))
          exact h₁.trans h₂
    _ = ((ι.inv.app Y ≫ (hOne(W)).map i.hom).val.app
            (op ((pt(W)).obj x)))
            ((t ((hOne(Z)).obj Y)).hom.app (op x)
              (markedClassOfSection d x s)) := by
          rw [hnat_elem]
    _ = (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y ≫
            (hOne(W)).map i.hom).val.app (op ((pt(W)).obj x)))
            ((t ((hOne(Z)).obj Y)).hom.app (op x)
              (markedClassOfSection d x s)) := by
          rfl

end HodgeAtoms.Stack
