module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.transitivity_projection
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_projection
public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

open scoped ZeroObject
namespace HodgeAtoms.Stack

universe w


variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

set_option backward.isDefEq.respectTransparency false in
/-- The signed class on the chart depends on its transitivity comparison
only through the intrinsic map to the shifted conormal module. -/
theorem markedConormalClass (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]
    (M : SheafOfModules.{w} (ringCatSheaf (T.over V))) :
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    let A := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let B := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let D₀ := MonoidalClosed.internalHom.flip.obj (𝟙_ B)
    let dr := Sheaf.moduleDirectImage.{w} vU
    let d' : M ⟶ (0 : B) := 0
    let b := Arrow.mk (D₀.map d'.op)
    let H := DerivedCategory.homologyFunctor B 1
    letI : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ vU).right_adjoint_additive
    let e := DerivedCategory.Q.mapIso (markedDoubleProjection (dr.map d') (dr.map_isZero (isZero_zero B))).choose ≪≫
    (DerivedCategory.singleFunctorIsoCompQ A (-1)).symm.app (dr.obj M) ≪≫
    ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by simp)).symm.app (dr.obj M)
    ∀ {G : B} (d : M ⟶ G),
    let a := Arrow.mk (D₀.map d.op)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj a) ⟶ Dslice.obj (op
        (DerivedCategory.Q.obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk ((Sheaf.moduleDirectImage vU).map d)))))),
      isSignedTwoTermDualMap U V R T vU d θ →
      ∃ θ' : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj b) ⟶ Dslice.obj (op
          (DerivedCategory.Q.obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk ((Sheaf.moduleDirectImage vU).map d'))))),
        isSignedTwoTermDualMap U V R T vU d' θ' ∧
        ∀ (L : DerivedCategory.{w} A) (c : NormalChartTransitivityData (dr.map d) L),
          derivedCycleClass ((cochainDoubleFunctor B 0).obj a)
            (doubleInclusion a) (doubleInclusion_d a) ≫ H.map (θ ≫ Dslice.map c.conormalMap.op) =
          derivedCycleClass ((cochainDoubleFunctor B 0).obj b)
            (doubleInclusion b) (doubleInclusion_d b) ≫ H.map (θ' ≫ Dslice.map
              ((c.etaleIso.hom ≫ c.immersionMap ≫
                (DerivedCategory.TStructure.t.truncGEπ (-1)).app c.LUP ≫ c.conormalTruncIso.hom) ≫ e.inv).op) := by
  intro RHom Dslice A B D₀ dr d' b H
  let : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ vU).right_adjoint_additive
  have hz := dr.map_isZero (isZero_zero B)
  intro e
  intro G d a θ hθ
  let s : Arrow.mk d ⟶ Arrow.mk d' := Arrow.homMk (𝟙 M) 0 (by
    change 𝟙 M ≫ d' = d ≫ 0
    simp only [comp_zero, d'])
  let sEt : Arrow.mk (dr.map d) ⟶ Arrow.mk (dr.map d') :=
    Arrow.homMk (dr.map (𝟙 M)) (dr.map (0 : G ⟶ (0 : B))) (hz.eq_of_tgt _ _)
  obtain ⟨θ', hθ', hp⟩ := markedSignedProjection U V R T vU s sEt rfl rfl θ hθ
  refine ⟨θ', hθ', fun L c => ?_⟩
  have hc := markedTransitivityProjection (dr.map d') hz sEt (dr.map_id M) c.transitivityComparison
  have hi : D₀.map s.left.op = 𝟙 (D₀.obj (op M)) := D₀.map_id (op M)
  have hh := hp L c.conormalMap
  rw [hi, hc] at hh
  exact (Category.id_comp _).symm.trans hh

end HodgeAtoms.Stack
