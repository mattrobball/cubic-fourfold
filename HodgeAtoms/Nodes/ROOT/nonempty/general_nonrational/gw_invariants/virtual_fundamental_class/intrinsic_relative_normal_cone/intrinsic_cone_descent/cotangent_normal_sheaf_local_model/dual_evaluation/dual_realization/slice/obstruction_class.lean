module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.obstruction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.chart_class

/-!
# The class of a point of a chart in the dual of a complex
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- Regrouping of a composite of four maps. -/
private theorem regroup {A : Type*} [Category* A] {a b c d e : A} {t : a ⟶ b} {u : b ⟶ c}
    {r : c ⟶ d} {m : d ⟶ e} {s : a ⟶ e} (h : t ≫ u ≫ r ≫ m = s) : (t ≫ u ≫ r) ≫ m = s := by
  rw [← h, Category.assoc, Category.assoc]

/-- Values of a map of sheaves on a slice, followed by a map which is defined globally. -/
theorem slice_value_comp {D : Type w} [SmallCategory D] {K : GrothendieckTopology D} {V : D}
    {F F' : Sheaf K AddCommGrpCat.{w}} {A : Sheaf (K.over V) AddCommGrpCat.{w}}
    (Θ : A ⟶ (K.overPullback AddCommGrpCat.{w} V).obj F) (m : F ⟶ F')
    (Θ' : A ⟶ (K.overPullback AddCommGrpCat.{w} V).obj F')
    (h : Θ ≫ (K.overPullback AddCommGrpCat.{w} V).map m = Θ') (W : Over V) (c : A.obj.obj (op W))
    (v : F.obj.obj (op W.left)) (hv : v = Θ.hom.app (op W) c) :
    m.hom.app (op W.left) v = Θ'.hom.app (op W) c := by
  subst h hv
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Let `φ` be a map from a complex `P` to `L`, represented on the chart, after a map `χ` to the
two-term complex of the direct image of `d`, by a map `f` of complexes, and let `β` be the map from the
signed dual of the chart to the pullback of the signed dual of `P` which corresponds to `f`. The map
from the cokernel of the dual of `d` to the homology of the derived dual of `L` given by the signed
dual map of the chart, followed by the derived dual of `φ`, is the map given by `β` through the
canonical realization of the derived dual of `P`. -/
theorem isSignedTwoTermDualMap_obstruction_class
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
    [HasDerivedCategory.{w} (Sheaf K AddCommGrpCat.{w})]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    {L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (φ : DerivedCategory.Q.obj P ⟶ L) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let overEt := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let overFl : SheafOfModules.{w} (ringCatSheaf T) ⥤ SheafOfModules.{w} (ringCatSheaf (T.over V)) :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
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
    let dualArrow : Arrow (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf (T.over V))))).map dFl.op)
    let forget : SheafOfModules.{w} (ringCatSheaf (T.over V)) ⥤ Sheaf (K.over V) AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let forgetGlobal : SheafOfModules.{w} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{w} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let R₁ := K.overPullback AddCommGrpCat.{w} V
    let PD := Fv.obj ((sheafCochainDual R).obj (op P))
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
            ∀ (Z : SheafOfModules.{w} (ringCatSheaf T)) (x : Z ⟶ PD.X 1) (hx : x ≫ PD.d 1 2 = 0)
              (β₁ : dualArrow.right ⟶ overFl.obj Z)
              (_ : β₁ ≫ overFl.map x = doubleInclusion dualArrow ≫ (Ξ.dualIso.inv ≫ β).f 1)
              (sg : overFl ⋙ forget ≅ forgetGlobal ⋙ R₁),
              ∃ Θ : cokernel (forget.map dualArrow.hom) ⟶ R₁.obj
                  ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
                    (forgetGlobal.mapDerivedCategory.obj (Dglobal.obj (op L)))),
                cokernel.π (forget.map dualArrow.hom) ≫ Θ =
                  forget.map (derivedCycleClass dualComplex (doubleInclusion dualArrow)
                      (doubleInclusion_d dualArrow) ≫
                    (DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf (T.over V))) 1).map
                      (θ ≫ Dslice.map χ.op ≫ restriction.hom)) ≫
                    homologySquare overFl forget forgetGlobal R₁ sg (Dglobal.obj (op L)) ∧
                ∀ Θ' : cokernel (forget.map dualArrow.hom) ⟶ R₁.obj
                    ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).obj
                      (forgetGlobal.mapDerivedCategory.obj
                        (Dglobal.obj (op (DerivedCategory.Q.obj P))))),
                  cokernel.π (forget.map dualArrow.hom) ≫ Θ' =
                    forget.map β₁ ≫ sg.hom.app Z ≫
                      R₁.map (derivedCycleClass
                          ((forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj PD)
                          (forgetGlobal.map x) (map_cycle_d forgetGlobal PD x hx) ≫
                        (DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                          (forgetGlobal.mapDerivedCategoryFactors.inv.app PD ≫
                            forgetGlobal.mapDerivedCategory.map (pullbackDualRealization R T v P))) →
                  Θ ≫ R₁.map ((DerivedCategory.homologyFunctor (Sheaf K AddCommGrpCat.{w}) 1).map
                    (forgetGlobal.mapDerivedCategory.map (Dglobal.map φ.op))) = Θ' := by
  intro overEt overFl QFl Dglobal Dslice restrictEt restrictFl cochainEt cochainFl σ Fv Fs PU ψ
    Pet Pfl dualArrow forget forgetGlobal R₁ PD dualComplex restriction hres θ hθ
  obtain ⟨Ξ, h⟩ := isSignedTwoTermDualMap_obstruction U V R T v rEt rFl vSlice square restrictionEt
    restrictionFl dFl P φ restriction hres θ hθ
  refine ⟨Ξ, fun χ f hf β hβ Z x hx β₁ hβ₁ sg => ?_⟩
  exact exists_chart_class_desc overFl forget forgetGlobal R₁ sg PD (Dglobal.map φ.op)
    (pullbackDualRealization R T v P) dualArrow (θ ≫ Dslice.map χ.op ≫ restriction.hom)
    (Ξ.dualIso.inv ≫ β) (regroup (h χ f hf β hβ)) x hx β₁ hβ₁

end HodgeAtoms.Stack
