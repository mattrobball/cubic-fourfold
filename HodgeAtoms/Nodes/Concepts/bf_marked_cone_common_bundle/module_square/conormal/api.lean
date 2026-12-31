module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_section_map
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.signed_section_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.conormal_class
public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The section formula can be evaluated with zero ambient term on every chart. -/
theorem markedConormalSection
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
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {P : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))}
    {Q : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))}
    (descent : P ⟶ Q)
    (z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) 1).obj Q)) :
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    ∀ chart : NormalChartTransitivityData dEt LU,
    markedSignedSectionMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L dFl descent z chart →
    let D₀ := MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)
    let dr := Sheaf.moduleDirectImage.{w} vSlice
    let d' : M ⟶ (0 : FlU) := 0
    let dualArrow := Arrow.mk (D₀.map d'.op)
    let H := DerivedCategory.homologyFunctor FlU 1
    letI : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ vSlice).right_adjoint_additive
    let e := DerivedCategory.Q.mapIso (markedDoubleProjection (dr.map d') (dr.map_isZero (isZero_zero FlU))).choose ≪≫
    (DerivedCategory.singleFunctorIsoCompQ EtU (-1)).symm.app (dr.obj M) ≪≫
    ((DerivedCategory.singleFunctors EtU).shiftIso 1 (-1) 0 (by simp)).symm.app (dr.obj M)
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk (dr.map d')))
    let χ := (chart.etaleIso.hom ≫ chart.immersionMap ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app chart.LUP ≫ chart.conormalTruncIso.hom) ≫ e.inv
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
      isSignedTwoTermDualMap U V R T vSlice d' θ ∧
      ∃ d : chosenDual ⟶ Q,
      z = (derivedCycleClass ((cochainDoubleFunctor FlU 0).obj dualArrow)
            (doubleInclusion dualArrow) (doubleInclusion_d dualArrow) ≫
          (DerivedCategory.homologyFunctor FlU 1).map
            (θ ≫ Dslice.map χ.op ≫ restriction.hom)) ≫
          (DerivedCategory.homologyFunctor FlU 1).map
            (restrictFl.map (dualComparison.inv ≫ d)) ≫
          (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q ∧ HEq d descent := by
  intro FlU EtU restrictEt dEt LU chart h D₀ dr d' dualArrow H e conormal χ
  unfold markedSignedSectionMap at h
  obtain ⟨r, θ, hr, hθ, d, hz, hd⟩ := h
  obtain ⟨θ', hθ', he⟩ := markedConormalClass U V R T vSlice M dFl θ hθ
  refine ⟨r, θ', hr, hθ', d, ?_, hd⟩
  have hc := he LU chart
  rw [hz, ← Category.assoc θ, ← Category.assoc θ',
    H.map_comp _ r.hom, H.map_comp _ r.hom,
    ← Category.assoc (derivedCycleClass _ _ _) _ (H.map r.hom),
    ← Category.assoc (derivedCycleClass _ _ _) _ (H.map r.hom)]
  exact congrArg (fun f => (f ≫ H.map r.hom) ≫ _) hc

end HodgeAtoms.Stack
