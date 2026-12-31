module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.derived_counit.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_component
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- After projection the counit in the signed presentation acts on the
intrinsic cotangent arrow by the ordinary counit in degree minus one. -/
theorem markedIntrinsicCounit
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {v : Sheaf.RingedToposMorphism R S}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(Sheaf.modulePullback R S v).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf S)} {d : M ⟶ G} (Ξ : TwoTermDualData R S v d)
    (hz : IsZero G) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    let F := Sheaf.modulePullback R S v
    let L := Sheaf.ringedToposTotalLeftPullback R S v
    let α := Sheaf.ringedToposPullbackCochainComparison R S v
    let dr := Sheaf.moduleDirectImage v
    letI : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ v).right_adjoint_additive
    let π := (markedDoubleProjection (dr.map d) (dr.map_isZero hz)).choose
    let ρ := (markedDoubleProjection d hz).choose
    let e := DerivedCategory.Q.mapIso π ≪≫
      (DerivedCategory.singleFunctorIsoCompQ A (-1)).symm.app (dr.obj M) ≪≫
      ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by simp)).symm.app (dr.obj M)
    ∀ {X Y Z : DerivedCategory.{w} A} (j : X ⟶ Y) (b : Y ⟶ Z)
      (k : (DerivedCategory.TStructure.t.truncGE (-1)).obj Z ≅
        ((DerivedCategory.singleFunctor A 0).obj (dr.obj M))⟦(1 : ℤ)⟧),
    L.map ((j ≫ b ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app Z ≫ k.hom) ≫ e.inv) ≫
      α.app ((cochainDoubleFunctor A (-1)).obj (Arrow.mk (dr.map d))) ≫
        DerivedCategory.Q.map Ξ.counitChain ≫ DerivedCategory.Q.map ρ.hom =
    L.map (j ≫ b ≫ conormalTruncationMap k) ≫
      derivedSingleCochainComparison F L α (-1) (dr.obj M) ≫
        (DerivedCategory.singleFunctor B (-1)).map ((Sheaf.modulePullbackDirectImageCounit R S v).app M) := by
  intro A B F L α dr π ρ e X Y Z j b k
  letI : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ v).right_adjoint_additive
  let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  have hc : Ξ.counitChain.f (-1) ≫ (doubleXIso₀ d h).hom =
      F.map (doubleXIso₀ (dr.map d) h).hom ≫ (Sheaf.modulePullbackDirectImageCounit R S v).app M := by
    rw [← Ξ.counitChain_neg_one, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
  have he := markedDerivedCounitProjection F L α (dr.map d) d (dr.map_isZero hz) hz _
    Ξ.counitChain hc
  erw [he, ← L.map_comp_assoc, Category.assoc]
  have hi : e.inv ≫ DerivedCategory.Q.map π.hom =
      (((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by simp)).app (dr.obj M)).hom := by
    change (_ ≫ DerivedCategory.Q.map π.inv) ≫ DerivedCategory.Q.map π.hom = _
    rw [Category.assoc, ← DerivedCategory.Q.map_comp, π.inv_hom_id, DerivedCategory.Q.map_id, Category.comp_id]
    exact Category.comp_id _
  rw [hi, conormalTruncationMap_def]
  simp only [Category.assoc]
  rfl

end HodgeAtoms.Stack
