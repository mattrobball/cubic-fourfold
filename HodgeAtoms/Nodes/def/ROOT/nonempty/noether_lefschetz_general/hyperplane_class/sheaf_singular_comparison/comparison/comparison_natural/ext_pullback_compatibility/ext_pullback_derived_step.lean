module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public import Oka.Topology.Sheaves.Cohomology.Pullback
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_prefix
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_factor_cancel
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_cocycle_transport_core
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_source_normalization
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_target_transport
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

local infixr:80 " ⊗c " => CategoryStruct.comp

/-- Pure derived-category compatibility step: `AY`, `AZ` single-term constant-sheaf complexes,
`SY`, `SZ` singular-cochain complexes, `εY`, `εZ` canonical augmentations via
`constantsToSingularCochainSheafComplex`, `φA` via `e : g^* ℤ_{Z'} ≅ ℤ_{Y'}`, `p =`
`singularCochainSheafPullbackMap g`. Given the augmentation square
`φA ≫ F εZ ≫ p = εY` and the intertwining `symm zY = φA ≫ F (symm zZ) ≫
commShiftIso hom ≫ p[[k]]'`, the derived pullback of the `zZ`-class (via `Q` and
`inv (Q εZ)`) equals the derived `zY`-class (via `Q` and `inv (Q εY)`). -/
@[blueprint "ext_pullback_derived_step"]
theorem ext_pullback_derived_step {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    (k : ℕ)
    [(Opens.map g).IsContinuous (Opens.grothendieckTopology Z') (Opens.grothendieckTopology Y')]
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
    let AY := (CochainComplex.singleFunctor CY 0).obj (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let εY : AY ⟶ SY :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Y')
          ComplexShape.embeddingUpNat
    let εZ : AZ ⟶ SZ :=
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) 0 0 rfl).inv ≫
        HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℤ Z')
          ComplexShape.embeddingUpNat
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    let φA : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
      (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ≫
        (F.mapCochainComplexSingleFunctor 0).inv.app (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let SY_iso := DerivedCategory.singleFunctorIsoCompQ CY 0
    let SZ_iso := DerivedCategory.singleFunctorIsoCompQ CZ 0
    let ιY : TopCat.Sheaf.const Y' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Y').map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let ιZ : TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Z').map (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    ∀ [QuasiIso εY] [QuasiIso εZ] [IsIso (DerivedCategory.Q.map εY)] [IsIso (DerivedCategory.Q.map εZ)]
      (zZ : CochainComplex.HomComplex.Cocycle AZ SZ (k : ℤ))
      (zY : CochainComplex.HomComplex.Cocycle AY SY (k : ℤ))
      (hAug : φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map εZ ≫
        singularCochainSheafPullbackMap ℤ g = εY),
      CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY =
        φA ≫ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (k : ℤ)).hom.app SZ ≫
          (singularCochainSheafPullbackMap ℤ g)⟦(k : ℤ)⟧' →
      (DerivedCategory.singleFunctor CY 0).map (e.app (AddCommGrpCat.of (ULift ℤ))).inv ≫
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
        ((DerivedCategory.singleFunctor CY 0).map (e.app (AddCommGrpCat.of ℤ)).hom)⟦(k : ℤ)⟧' =
      (DerivedCategory.singleFunctor CY 0).map ιY ≫
        (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).hom ≫
        ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
        DerivedCategory.Q ≫
        (inv (DerivedCategory.Q.map εY) ≫
          (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' := by
  intro F CY CZ
  intro SY SZ AY AZ εY εZ e φA SY_iso SZ_iso ιY ιZ
  intro qY qZ qYiso qZiso
  intro zZ zY hAug hInter
  let instCY : HasDerivedCategory CY := HasDerivedCategory.standard CY
  let instCZ : HasDerivedCategory CZ := HasDerivedCategory.standard CZ
  letI : HasDerivedCategory CY := instCY
  letI : HasDerivedCategory CZ := instCZ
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
        (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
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
  have hsource := ext_pullback_derived_source_normalization g k zZ
  have htarget := ext_pullback_derived_target_transport g k zZ zY hAug hInter
  calc
    _ = P ≫ I ≫ rTarget := by
      exact hsource
    _ = _ := htarget
end HodgeAtoms.SheafSingular
