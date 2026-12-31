module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.roof_section
public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
def markedSignedSectionMap
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {P : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))}
    {Q : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))}
    (descent : P ⟶ Q)
    (z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) 1).obj Q)) :
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let dualArrow : Arrow FlU := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    NormalChartTransitivityData dEt LU → Prop := by
  intro FlU EtU dualArrow restrictEt dEt LU chart
  exact (
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let sliceModules : SheafOfModules.{w} (ringCatSheaf T) ⥤ FlU :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let restrictFl := sliceModules.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T)) (C₂ := FlU)
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    let pulledL := (Sheaf.ringedToposTotalLeftPullback R T v).obj L
    let chosenDual : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (@ihom _ _ _ pulledL ((derivedSheafMonoidalClosedData T).closed pulledL)).obj (𝟙_ _)
    let dualComparison : chosenDual ≅ Dglobal.obj (op L) := by
      exact ((@ihom.adjunction _ _ _ pulledL
        ((derivedSheafMonoidalClosedData T).closed pulledL)).rightAdjointUniq
          (@ihom.adjunction _ _ _ pulledL
            ((derivedSheafMonoidalClosed T).some.closed pulledL))).app (𝟙_ _)
    ∃ (restriction : Dslice.obj (op LU) ≅ restrictFl.obj (Dglobal.obj (op L)))
      (θ : dual ⟶ Dslice.obj (op conormal)),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L
        restriction ∧
      isSignedTwoTermDualMap U V R T vSlice dFl θ ∧
      ∃ d : chosenDual ⟶ Q,
      z = (derivedCycleClass ((cochainDoubleFunctor FlU 0).obj dualArrow)
            (doubleInclusion dualArrow) (doubleInclusion_d dualArrow) ≫
          (DerivedCategory.homologyFunctor FlU 1).map
            (θ ≫ Dslice.map chart.conormalMap.op ≫ restriction.hom)) ≫
          (DerivedCategory.homologyFunctor FlU 1).map
            (restrictFl.map (dualComparison.inv ≫ d)) ≫
          (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q ∧ HEq d descent)

end HodgeAtoms.Stack
