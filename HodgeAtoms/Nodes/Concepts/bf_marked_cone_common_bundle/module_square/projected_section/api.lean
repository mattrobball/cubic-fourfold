module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.intrinsic_counit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.signed_map.api
public section
set_option autoImplicit false
set_option synthInstance.maxSize 512
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

/-- A degree-one class evaluated on a presentation with zero ambient
term of the given arrow to a module in degree minus one. -/
def MarkedProjectedSection
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} (v : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(Sheaf.modulePullback R S v).Additive]
    {N : SheafOfModules.{w} (ringCatSheaf S)}
    {Y : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))}
    (z : Y ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N) :
    letI := derived_monoidal_structure S
    letI := (derivedSheafMonoidalClosed S).some
    (SheafOfModules.dual N ⟶ (DerivedCategory.homologyFunctor _ 1).obj
      ((ihom Y).obj (𝟙_ _))) → Prop := by
  intro a
  letI := derived_monoidal_structure S
  letI := (derivedSheafMonoidalClosed S).some
  exact (
    let B := SheafOfModules.{w} (ringCatSheaf S)
    let H := DerivedCategory.homologyFunctor B 1
    ∃ (P : B) (d : N ⟶ P) (hp : IsZero P) (Ξ : TwoTermDualData R S v d),
      let X := (cochainDoubleFunctor B (-1)).obj (Arrow.mk d)
      let l := Arrow.mk ((internalHom.flip.obj (𝟙_ B)).map d.op)
      ∃ y : Y ⟶ DerivedCategory.Q.obj X,
        y ≫ DerivedCategory.Q.map (markedDoubleProjection d hp).choose.hom = z ∧
        a = derivedCycleClass ((cochainDoubleFunctor B 0).obj l)
              (doubleInclusion l) (doubleInclusion_d l) ≫ H.map
                (DerivedCategory.Q.map Ξ.dualIso.inv ≫ derivedDualEvaluation S X ≫
                  (pre y).app (𝟙_ _)))

set_option backward.isDefEq.respectTransparency true in
/-- The signed section of a zero-ambient presentation realizes the
intrinsic conormal arrow after applying the counit. -/
theorem markedSectionOfSigned
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [(Sheaf.modulePullback (R.over U) (T.over V) v).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (d : M ⟶ G) (hz : IsZero G) :
    let A := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let B := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let F := Sheaf.modulePullback (R.over U) (T.over V) v
    let L := Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) v
    let α := Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) v
    let dr := Sheaf.moduleDirectImage v
    letI : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ v).right_adjoint_additive
    let π := (markedDoubleProjection (dr.map d) (dr.map_isZero hz)).choose
    let e := DerivedCategory.Q.mapIso π ≪≫
      (DerivedCategory.singleFunctorIsoCompQ A (-1)).symm.app (dr.obj M) ≪≫
      ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by simp)).symm.app (dr.obj M)
    let P := (cochainDoubleFunctor A (-1)).obj (Arrow.mk (dr.map d))
    let l := Arrow.mk ((internalHom.flip.obj (𝟙_ B)).map d.op)
    let Q := (cochainDoubleFunctor B 0).obj l
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let D₀ := internalHom.flip.obj (𝟙_ (DerivedCategory.{w} B))
    ∀ {X Y Z : DerivedCategory.{w} A} (j : X ⟶ Y) (b : Y ⟶ Z)
      (k : (DerivedCategory.TStructure.t.truncGE (-1)).obj Z ≅
        ((DerivedCategory.singleFunctor A 0).obj (dr.obj M))⟦(1 : ℤ)⟧)
      (θ : DerivedCategory.Q.obj Q ⟶ D₀.obj (op (L.obj (DerivedCategory.Q.obj P)))),
      isSignedTwoTermDualMap U V R T v d θ →
      let χ := (j ≫ b ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app Z ≫ k.hom) ≫ e.inv
      MarkedProjectedSection v (L.map (j ≫ b ≫ conormalTruncationMap k) ≫
        derivedSingleCochainComparison F L α (-1) (dr.obj M) ≫
        (DerivedCategory.singleFunctor B (-1)).map
          ((Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) v).app M))
        (derivedCycleClass Q (doubleInclusion l) (doubleInclusion_d l) ≫
          (DerivedCategory.homologyFunctor B 1).map (θ ≫ D₀.map (L.map χ).op)) := by
  intro A B F L α dr π e P l Q D₀ X Y Z j b k θ hθ χ
  obtain ⟨Ξ,he⟩ := isSignedTwoTermDualMap_exists_data U V R T v d θ hθ
  let y := L.map χ ≫ α.app P ≫ DerivedCategory.Q.map Ξ.counitChain
  have hy := markedIntrinsicCounit Ξ hz j b k
  unfold MarkedProjectedSection
  refine ⟨G,d,hz,Ξ,y,?_,?_⟩
  · dsimp only [y]
    rw [Category.assoc, Category.assoc]
    exact hy
  · erw [he, Category.assoc, Category.assoc, ← D₀.map_comp, ← op_comp]
    rfl

end HodgeAtoms.Stack
