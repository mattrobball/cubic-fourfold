module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public import Oka.Topology.Sheaves.Cohomology.Pullback
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_prefix
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_factor_cancel
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_cocycle_transport_core
/-! Source-side normalization for `ext_pullback_derived_step`, split out of that file for compile time. -/
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

local infixr:80 " ⊗c " => CategoryStruct.comp

/-- For the pullback `F` along `g`, a degree-`k` cocycle `zZ`, the augmentation
`εZ`, and the coefficient maps `e` and `ιZ` are fixed in the statement. The
left-hand composite starts with `e.inv`, uses the inverse derived
single-functor comparison for `F`, and then applies `F` through its shifted-hom
action to the shifted cocycle arrow followed by the inverse derived
augmentation. It then applies the derived single-functor comparison for `F` and
`e.hom` in degree `k`. With `P`, `I` and `rTarget` defined in the statement,
this equals `P ≫ I ≫ rTarget`, in the hom-set from the degree-zero derived
single-functor object of `const_Y (ULift ℤ)` to the degree-`k` shift of that
of `const_Y ℤ`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_step.0.HodgeAtoms.SheafSingular.ext_pullback_derived_source_normalization"]
theorem ext_pullback_derived_source_normalization {Y' Z' : TopCat.{0}}
    (g : Y' ⟶ Z') (k : ℕ)
    [(Opens.map g).IsContinuous (Opens.grothendieckTopology Z')
      (Opens.grothendieckTopology Y')]
    [RepresentablyFlat (Opens.map g)]
    [PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} g)]
    [PreservesFiniteColimits (TopCat.Sheaf.pullback AddCommGrpCat.{0} g)]
    [(TopCat.Sheaf.pullback AddCommGrpCat.{0} g).Additive] :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{0} g
    let CY := TopCat.Sheaf AddCommGrpCat.{0} Y'
    let CZ := TopCat.Sheaf AddCommGrpCat.{0} Z'
    letI : HasDerivedCategory CY := HasDerivedCategory.standard _
    letI : HasDerivedCategory CZ := HasDerivedCategory.standard _
    let SY := (singularCochainSheafComplex ℤ Y').extend ComplexShape.embeddingUpNat
    let SZ := (singularCochainSheafComplex ℤ Z').extend ComplexShape.embeddingUpNat
    let AY := (CochainComplex.singleFunctor CY 0).obj
      (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj
      (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let εZ : AZ ⟶ SZ :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Z')
          ComplexShape.embeddingUpNat
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    let SY_iso := DerivedCategory.singleFunctorIsoCompQ CY 0
    let SZ_iso := DerivedCategory.singleFunctorIsoCompQ CZ 0
    let ιZ : TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Z').map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    ∀ [IsIso (DerivedCategory.Q.map εZ)]
      (zZ : CochainComplex.HomComplex.Cocycle AZ SZ (k : ℤ)),
      (DerivedCategory.singleFunctor CY 0).map
          (e.inv.app (AddCommGrpCat.of (ULift ℤ))) ≫
        (F.mapDerivedCategorySingleFunctor 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ))) ≫
        ShiftedHom.map
          ((DerivedCategory.singleFunctor CZ 0).map ιZ ≫
            (SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))).hom ≫
            ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
              DerivedCategory.Q ≫
            (inv (DerivedCategory.Q.map εZ) ≫
              (SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧')
          F.mapDerivedCategory ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor CY 0).map
          (e.hom.app (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' =
      let P :=
        (DerivedCategory.singleFunctor CY 0).map
            (e.inv.app (AddCommGrpCat.of (ULift ℤ))) ≫
          SY_iso.hom.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ≫
          DerivedCategory.Q.map
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ≫
          F.mapDerivedCategoryFactors.inv.app
            ((CochainComplex.singleFunctor CZ 0).obj
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ))))
      let I := F.mapDerivedCategory.map (DerivedCategory.Q.map
        ((CochainComplex.singleFunctor CZ 0).map ιZ))
      let rBase :=
        ShiftedHom.map
            (ShiftedHom.map
                (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
                DerivedCategory.Q ≫ (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
          F.mapDerivedCategory ≫
        F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧'
      let rTarget := rBase ≫
        (DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ≫
        (SY_iso.inv.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor CY 0).map
          (e.hom.app (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧'
      P ≫ I ≫ rTarget := by
  intro F CY CZ SY SZ AY AZ εZ e SY_iso SZ_iso ιZ qZ zZ
  let instCY : HasDerivedCategory CY := HasDerivedCategory.standard CY
  let instCZ : HasDerivedCategory CZ := HasDerivedCategory.standard CZ
  letI : HasDerivedCategory CY := instCY
  letI : HasDerivedCategory CZ := instCZ
  have hcoef :
      (SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))).inv ≫
        (DerivedCategory.singleFunctor CZ 0).map ιZ ≫
        (SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))).hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor CZ 0).map ιZ) := by
    have hnat := SZ_iso.hom.naturality ιZ
    calc
      _ = (SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))).inv ≫
          (SZ_iso.hom.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ))) ≫
            DerivedCategory.Q.map ((CochainComplex.singleFunctor CZ 0).map ιZ)) := by
        exact congrArg
          (fun f => (SZ_iso.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))).inv ≫ f) hnat
      _ = _ := by simp
  have hFcoef :
      F.mapDerivedCategory.map
          ((SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))).inv) ≫
        F.mapDerivedCategory.map ((DerivedCategory.singleFunctor CZ 0).map ιZ) ≫
        F.mapDerivedCategory.map
          ((SZ_iso.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))).hom) =
      F.mapDerivedCategory.map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor CZ 0).map ιZ)) := by
    simpa only [Functor.map_comp] using
      congrArg F.mapDerivedCategory.map hcoef
  have hFcoef' :
      F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctorIsoCompQ
            (TopCat.Sheaf AddCommGrpCat Z') 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ≫
        F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctor
            (TopCat.Sheaf AddCommGrpCat Z') 0).map ιZ) ≫
        F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctorIsoCompQ
            (TopCat.Sheaf AddCommGrpCat Z') 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) =
      F.mapDerivedCategory.map
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor
          (TopCat.Sheaf AddCommGrpCat Z') 0).map ιZ)) := by
    simpa only [SZ_iso, CZ, Iso.app_inv, Iso.app_hom] using hFcoef
  have hShift :=
    Functor.commShiftIso_hom_naturality
      (F := F.mapDerivedCategory)
      (f := inv (DerivedCategory.Q.map εZ)) (a := (k : ℤ))
  have hShift' :
      F.mapDerivedCategory.map (inv (DerivedCategory.Q.map εZ)⟦(k : ℤ)⟧') ≫
        (Functor.commShiftIso F.mapDerivedCategory (k : ℤ)).hom.app
          (DerivedCategory.Q.obj
            ((CochainComplex.singleFunctor
              (TopCat.Sheaf AddCommGrpCat Z') 0).obj
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))) =
      (Functor.commShiftIso F.mapDerivedCategory (k : ℤ)).hom.app
          (DerivedCategory.Q.obj SZ) ≫
        F.mapDerivedCategory.map (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧' := by
    simpa only [AZ] using hShift
  have hShiftIsoInv :=
    Functor.commShiftIso_hom_naturality
      (F := F.mapDerivedCategory)
      (f := (DerivedCategory.singleFunctorIsoCompQ
        (TopCat.Sheaf AddCommGrpCat Z') 0).inv.app
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) (a := (k : ℤ))
  have hIsoShift :
      F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctorIsoCompQ
            (TopCat.Sheaf AddCommGrpCat Z') 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' ≫
        F.mapDerivedCategory.map
          ((DerivedCategory.singleFunctorIsoCompQ
            (TopCat.Sheaf AddCommGrpCat Z') 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' =
      𝟙 _ := by
    simp only [← (shiftFunctor (DerivedCategory CY) (k : ℤ)).map_comp,
      ← Functor.map_comp, Iso.inv_hom_id_app]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  dsimp only
  rw [Functor.mapDerivedCategorySingleFunctor_inv_app,
    Functor.mapDerivedCategorySingleFunctor_hom_app]
  simp only [ShiftedHom.map, Functor.map_comp, Functor.commShiftIso_hom_naturality,
    SZ_iso, CZ, Iso.app_hom, Iso.app_inv, Iso.inv_hom_id_app]
  simp only [Category.assoc, AZ]
  rw [reassoc_of% hFcoef', reassoc_of% hShift', reassoc_of% hShiftIsoInv,
    reassoc_of% hIsoShift]
  conv_lhs =>
    rw [reassoc_of% hShift']

end HodgeAtoms.SheafSingular
