module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isSignedTwoTermDualMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.base_change_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.base_change_natural.exists_iso.api

/-! # The dual of an obstruction map on a chart -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

/-- Rearrangement for `isSignedTwoTermDualMap_obstruction`. -/
private theorem obstruction_glue {A B : Type*} [Category* A] [Category* B] (G : Aᵒᵖ ⥤ B) {N : B}
    {X Y Z W : A} {θ : N ⟶ G.obj (op X)} {χ : Y ⟶ X} {f : W ⟶ X} {φ : Z ⟶ Y} {m : Z ⟶ W}
    (hf : m ≫ f = φ ≫ χ) {YY ZZ : B} {r : G.obj (op Y) ⟶ YY} {r' : G.obj (op Z) ⟶ ZZ} {d : YY ⟶ ZZ}
    (hr : G.map φ.op ≫ r' = r ≫ d) {t : N ⟶ ZZ} (ht : θ ≫ G.map (m ≫ f).op ≫ r' = t) :
    θ ≫ G.map χ.op ≫ r ≫ d = t := by
  rw [← ht, hf, op_comp, G.map_comp, Category.assoc, hr]

/-- Let `φ` be a map from a complex `P` to an object `L` of the derived category, let `χ` be a map from
the restriction of `L` to a chart to the two-term complex of the direct image of `d`, and let the
map of complexes `f` represent `φ` followed by `χ` on the chart. Then the signed dual map of the chart
followed by the derived dual of `χ`, by the canonical restriction isomorphism and by the restriction of
the derived dual of `φ` is computed by the realization of the derived dual for `P`, precomposed with
the dual of the map corresponding to `f` by adjunction. -/
theorem isSignedTwoTermDualMap_obstruction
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
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl))
    let Pfl := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) (-1)).obj
      (Arrow.mk dFl)
    let dualComplex := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 0).obj
      (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op))
    ∀ (restriction : Dslice.obj (op (restrictEt.obj L)) ≅ restrictFl.obj (Dglobal.obj (op L)))
      (_ : isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl
        L restriction)
      (θ : QFl.obj dualComplex ⟶ Dslice.obj (op (DerivedCategory.Q.obj Pet)))
      (_ : isSignedTwoTermDualMap U V R T vSlice dFl θ),
      ∃ Ξ : TwoTermDualData (R.over U) (T.over V) vSlice dFl,
        ∀ (χ : restrictEt.obj L ⟶ DerivedCategory.Q.obj Pet) (f : PU ⟶ Pet)
          (_ : (overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))).hom.app P ≫
                DerivedCategory.Q.map f = restrictEt.map φ ≫ χ)
          (β : (sheafCochainDual (T.over V)).obj (op Pfl) ⟶
            (overFl.mapHomologicalComplex (ComplexShape.up ℤ)).obj
              (Fv.obj ((sheafCochainDual R).obj (op P)))),
          β ≫ ψ ≫ pullbackCochainDualComparison (R.over U) (T.over V) vSlice PU =
              (sheafCochainDual (T.over V)).map (Fs.map f ≫ Ξ.counitChain).op →
            θ ≫ Dslice.map χ.op ≫ restriction.hom ≫ restrictFl.map (Dglobal.map φ.op) =
              QFl.map (Ξ.dualIso.inv ≫ β) ≫
                (overFl.mapDerivedCategoryFactors
                  (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))).inv.app
                    (Fv.obj ((sheafCochainDual R).obj (op P))) ≫
                  restrictFl.map (pullbackDualRealization R T v P) := by
  intro overEt overFl QFl Dglobal Dslice restrictEt restrictFl cochainEt cochainFl σ Fv Fs PU ψ
    Pet Pfl dualComplex restriction hres θ hθ
  obtain ⟨r', hr'⟩ := isDerivedDualBaseChangeIso_exists U V R T v rEt rFl vSlice square restrictionEt
    restrictionFl (DerivedCategory.Q.obj P) restriction hres
  obtain ⟨Ξ, h⟩ := isSignedTwoTermDualMap_slice U V R T v rEt rFl vSlice square restrictionEt
    restrictionFl dFl P r' hr' θ hθ
  exact ⟨Ξ, fun χ f hf β hβ => obstruction_glue Dslice hf
    (isDerivedDualBaseChangeIso_naturality U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      φ restriction hres r' hr') (h f β hβ)⟩

end HodgeAtoms.Stack
