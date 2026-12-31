module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart.change_of_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.obstruction

/-! # The dual of an obstruction map on a chart, after a map of arrows -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

/-- Rearrangement for `isSignedTwoTermDualMap_obstruction_change`. -/
private theorem change_glue {A B : Type*} [Category* A] [Category* B] (G : Aᵒᵖ ⥤ B) {N N' YY ZZ : B} {X X' Y : A}
    {t : N' ⟶ N} {θ : N ⟶ G.obj (op X)} {θ' : N' ⟶ G.obj (op X')} {q : X ⟶ X'} (h : t ≫ θ = θ' ≫ G.map q.op)
    {χ : Y ⟶ X} {r : G.obj (op Y) ⟶ YY} {d : YY ⟶ ZZ} {u : N' ⟶ ZZ}
    (h' : θ' ≫ G.map (χ ≫ q).op ≫ r ≫ d = u) : (t ≫ θ ≫ G.map χ.op ≫ r) ≫ d = u := by
  rw [← h', op_comp, G.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h]

/-- Let `s` be a map from the arrow `dFl` of a chart to an arrow `d'` with direct image `sEt`, `θ` a signed dual map
of `dFl` and `φ : P ⟶ L` a map from a complex. There are two-term dual data of `d'` such that the following holds. Let
`χ` be a map from the restriction of `L` to the two-term complex of the direct image of `dFl`, and `f` a map of
complexes which represents the restriction of `φ` followed by `χ` and by `sEt`. If `β` lifts the signed dual of `f`
followed by the counit, then the map given by `s` between the complexes of the dual maps, followed by `θ`, the derived
dual of `χ`, the restriction isomorphism and the restriction of the derived dual of `φ`, is the map given by `β`. -/
theorem isSignedTwoTermDualMap_obstruction_change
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
    [(Sheaf.modulePullback R T v).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(Sheaf.modulePullback R (R.over U) rEt).Additive]
    [(Sheaf.modulePullback T (T.over V) rFl).Additive]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {M' G' : SheafOfModules.{w} (ringCatSheaf (T.over V))} {d' : M' ⟶ G'} (s : Arrow.mk dFl ⟶ Arrow.mk d')
    (sEt : Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl) ⟶ Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    (hl : sEt.left = (Sheaf.moduleDirectImage vSlice).map s.left)
    (hr : sEt.right = (Sheaf.moduleDirectImage vSlice).map s.right)
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    {L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (φ : DerivedCategory.Q.obj P ⟶ L) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl := SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let QFl := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := overEt.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := overFl.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let cochainEt := NatIso.mapHomologicalComplex restrictionEt (ComplexShape.up ℤ)
    let cochainFl := NatIso.mapHomologicalComplex restrictionFl (ComplexShape.up ℤ)
    let σ := (Sheaf.modulePullbackCompIso v rFl).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{w} (R := R) (S := T.over V) (f := rEt.comp vSlice)
        (f' := v.comp rFl) square).symm ≪≫ Sheaf.modulePullbackCompIso rEt vSlice
    let Fv := (Sheaf.modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fs := (Sheaf.modulePullback (R.over U) (T.over V) vSlice).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let PU := (overEt.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    let ψ : (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Fv.obj ((sheafCochainDual R).obj (op P))) ⟶ Fs.obj ((sheafCochainDual (R.over U)).obj (op PU)) :=
      cochainFl.inv.app (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
        (mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
          Fs.map (pullbackCochainDualComparison R (R.over U) rEt P) ≫
            Fs.map ((sheafCochainDual (R.over U)).map (cochainEt.app P).inv.op)
    let Pet := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    let Pet₀ := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj
      (Arrow.mk d')
    let dualComplex := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
      (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op))
    ∀ (restriction : Dslice.obj (op (restrictEt.obj L)) ≅ restrictFl.obj (Dglobal.obj (op L)))
      (_ : isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L restriction)
      (θ : QFl.obj dualComplex ⟶ Dslice.obj (op (DerivedCategory.Q.obj Pet₀)))
      (_ : isSignedTwoTermDualMap U V R T vSlice dFl θ),
      ∃ Ξ : TwoTermDualData (R.over U) (T.over V) vSlice d',
        ∀ (χ : restrictEt.obj L ⟶ DerivedCategory.Q.obj Pet₀) (f : PU ⟶ Pet)
          (_ : (overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).hom.app P ≫
                DerivedCategory.Q.map f = restrictEt.map φ ≫ χ ≫ DerivedCategory.Q.map
                  ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (R.over U))) (-1)).map sEt))
          (β : (sheafCochainDual (T.over V)).obj (op Pfl) ⟶
            (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (Fv.obj ((sheafCochainDual R).obj (op P)))),
          β ≫ ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU =
              (sheafCochainDual (T.over V)).map (Fs.map f ≫ Ξ.counitChain).op →
            (QFl.map ((cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).map
                (dualArrowMap (T.over V) s)) ≫ θ ≫ Dslice.map χ.op ≫ restriction.hom) ≫
              restrictFl.map (Dglobal.map φ.op) =
              QFl.map (Ξ.dualIso.inv ≫ β) ≫
                (overFl.mapDerivedCategoryFactors
                  (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))).inv.app
                    (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
                  restrictFl.map (pullbackDualRealization R T v P) := by
  intro overEt overFl QFl Dglobal Dslice restrictEt restrictFl cochainEt cochainFl σ Fv Fs PU ψ
    Pet Pet₀ Pfl dualComplex restriction hres θ hθ
  obtain ⟨θ', hθ', hs⟩ := isSignedTwoTermDualMap_change U V R T vSlice s sEt hl hr θ hθ
  obtain ⟨Ξ, h⟩ := isSignedTwoTermDualMap_obstruction U V R T v rEt rFl vSlice square restrictionEt
    restrictionFl d' P φ restriction hres θ' hθ'
  exact ⟨Ξ, fun χ f hf β hβ => change_glue Dslice hs (h _ f hf β hβ)⟩

end HodgeAtoms.Stack
