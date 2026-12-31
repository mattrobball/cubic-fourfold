module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.change_of_map
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.good_truncation_arrow.roof_homology
public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w


variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

set_option backward.isDefEq.respectTransparency false in
/-- Projecting the two-term presentation transports the signed class by
the dual of the map on the conormal module. -/
theorem markedSignedProjection (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    [(Sheaf.modulePullback (R.over U) (T.over V) vU).Additive]
    {M G M' G' : SheafOfModules.{w} (ringCatSheaf (T.over V))} {d : M ⟶ G} {d' : M' ⟶ G'}
    (s : Arrow.mk d ⟶ Arrow.mk d')
    (sEt : Arrow.mk ((Sheaf.moduleDirectImage vU).map d) ⟶ Arrow.mk ((Sheaf.moduleDirectImage vU).map d'))
    (hl : sEt.left = (Sheaf.moduleDirectImage vU).map s.left)
    (hr : sEt.right = (Sheaf.moduleDirectImage vU).map s.right) :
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
    let a := Arrow.mk (D₀.map d.op)
    let b := Arrow.mk (D₀.map d'.op)
    let H := DerivedCategory.homologyFunctor B 1
    let π := DerivedCategory.Q.map ((cochainDoubleFunctor A (-1)).map sEt)
    ∀ (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj a) ⟶ Dslice.obj (op
        (DerivedCategory.Q.obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk ((Sheaf.moduleDirectImage vU).map d)))))),
      isSignedTwoTermDualMap U V R T vU d θ →
      ∃ θ' : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj b) ⟶ Dslice.obj (op
          (DerivedCategory.Q.obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk ((Sheaf.moduleDirectImage vU).map d'))))),
        isSignedTwoTermDualMap U V R T vU d' θ' ∧
        ∀ (L : DerivedCategory.{w} A)
          (χ : L ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor A (-1)).obj (Arrow.mk ((Sheaf.moduleDirectImage vU).map d)))),
          D₀.map s.left.op ≫ derivedCycleClass ((cochainDoubleFunctor B 0).obj a)
            (doubleInclusion a) (doubleInclusion_d a) ≫ H.map (θ ≫ Dslice.map χ.op) =
          derivedCycleClass ((cochainDoubleFunctor B 0).obj b)
            (doubleInclusion b) (doubleInclusion_d b) ≫ H.map (θ' ≫ Dslice.map (χ ≫ π).op) := by
  intro RHom Dslice A B D₀ a b H π θ hθ
  obtain ⟨θ', hθ', h⟩ := isSignedTwoTermDualMap_change U V R T vU s sEt hl hr θ hθ
  refine ⟨θ', hθ', fun L χ => ?_⟩
  have he := doubleInclusion_class_map (dualArrowMap (T.over V) s)
  rw [dualArrowMap_right] at he
  rw [← Category.assoc, ← he, Category.assoc, ← H.map_comp, ← Category.assoc, h,
    Category.assoc, ← Dslice.map_comp, ← op_comp]

end HodgeAtoms.Stack
