module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_cochain_pullback_map
public import Oka.Topology.Sheaves.Cohomology.Pullback
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_prefix
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_factor_cancel
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_cocycle_transport_core
/-! Target-side transport for `ext_pullback_derived_step`, split out of that file for compile time. -/
public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular
namespace HodgeAtoms.SheafSingular

local infixr:80 " ⊗c " => CategoryStruct.comp

/-- Let `F` be pullback of abelian sheaves along `g`, and let `e` be the natural
isomorphism from constant sheaves on `Z'` followed by `F` to constant sheaves on
`Y'`. Let `ρ` be the forward comparison from `F` of the degree-zero complex of the
integral constant sheaf on `Z'` to the degree-zero complex of its pullback, and let
`ψ` be `ρ` followed by the degree-zero complex map of `e.hom` at `ℤ`. Let
`comparisonY` be the natural isomorphism from the derived degree-zero functor to
`Q` of the degree-zero complex functor. After shifting by `k`, `Q ψ` followed by
`comparisonY.inv` at the constant sheaf on `Y'` equals `Q ρ` followed by
`comparisonY.inv` at the pulled-back constant sheaf and then the derived
degree-zero functor applied to `e.hom` at `ℤ`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_step.0.HodgeAtoms.SheafSingular.ext_pullback_derived_tail_naturality"]
theorem ext_pullback_derived_tail_naturality {Y' Z' : TopCat.{0}}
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
    let AY := (CochainComplex.singleFunctor CY 0).obj
      (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))
    let AZ := (CochainComplex.singleFunctor CZ 0).obj
      (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    let comparisonY := DerivedCategory.singleFunctorIsoCompQ CY 0
    let ρ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ ⟶
        (CochainComplex.singleFunctor CY 0).obj
          (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) :=
      (F.mapCochainComplexSingleFunctor 0).hom.app
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))
    let ψ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ ⟶ AY :=
      ρ ≫ (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))
    (DerivedCategory.Q.map ψ)⟦(k : ℤ)⟧' ≫
        (comparisonY.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' =
      (DerivedCategory.Q.map ρ)⟦(k : ℤ)⟧' ≫
        (comparisonY.inv.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctor CY 0).map
          (e.hom.app (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' := by
  intro F CY CZ AY AZ e comparisonY ρ ψ
  let instCY : HasDerivedCategory CY := HasDerivedCategory.standard CY
  have hψ : DerivedCategory.Q.map ψ = DerivedCategory.Q.map ρ ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor CY 0).map
        (e.hom.app (AddCommGrpCat.of ℤ))) := DerivedCategory.Q.map_comp _ _
  have hnat := comparisonY.inv.naturality (e.hom.app (AddCommGrpCat.of ℤ))
  have key : DerivedCategory.Q.map ψ ≫
        comparisonY.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) =
      DerivedCategory.Q.map ρ ≫
        comparisonY.inv.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ≫
        (DerivedCategory.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ)) := by
    rw [hψ, Category.assoc]
    exact congrArg (fun t => DerivedCategory.Q.map ρ ≫ t) hnat
  refine ((shiftFunctor (DerivedCategory CY) (k : ℤ)).map_comp _ _).symm.trans
    ((congrArg (shiftFunctor (DerivedCategory CY) (k : ℤ)).map key).trans ?_)
  exact ((shiftFunctor (DerivedCategory CY) (k : ℤ)).map_comp _ _).trans
    (congrArg _ ((shiftFunctor (DerivedCategory CY) (k : ℤ)).map_comp _ _))

/-- Assume the two augmentations are quasi-isomorphisms whose images under `Q` are
isomorphisms, the augmentation square commutes, and the degree-`k` cocycles `zZ` and
`zY` are intertwined by the shifted cochain pullback map. With the prefix `P`, the
coefficient map `I` (the derived functor of `F` applied to `Q` of the degree-zero
complex map of `ιZ`), and the tail `rTarget` defined in the statement, the full
composite `P ≫ I ≫ rTarget` equals the derived single-functor map of `ιY` and the
comparison `SY_iso.hom`, followed by the derived cocycle arrow of `zY`, the shifted
inverse derived augmentation and the shifted `SY_iso.inv`. Both sides are morphisms
from the derived single-functor object of `const_Y (ULift ℤ)` to the shift by `k` of
the derived single-functor object of `const_Y ℤ`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.ext_pullback_derived_step.0.HodgeAtoms.SheafSingular.ext_pullback_derived_target_transport"]
theorem ext_pullback_derived_target_transport {Y' Z' : TopCat.{0}} (g : Y' ⟶ Z')
    (k : ℕ)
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
    let SY_iso := DerivedCategory.singleFunctorIsoCompQ CY 0
    let SZ_iso := DerivedCategory.singleFunctorIsoCompQ CZ 0
    let ιY : TopCat.Sheaf.const Y' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Y').map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    let ιZ : TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)) ⟶
        TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ) :=
      (TopCat.Sheaf.constantFunctor Z').map
        (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso.hom
    ∀ [QuasiIso εY] [QuasiIso εZ]
      [IsIso (DerivedCategory.Q.map εY)] [IsIso (DerivedCategory.Q.map εZ)]
      (zZ : CochainComplex.HomComplex.Cocycle AZ SZ (k : ℤ))
      (zY : CochainComplex.HomComplex.Cocycle AY SY (k : ℤ))
      (hAug :
        ((CochainComplex.singleFunctor CY 0).map
            (e.inv.app (AddCommGrpCat.of ℤ)) ≫
          (F.mapCochainComplexSingleFunctor 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ≫
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).map εZ ≫
            singularCochainSheafPullbackMap ℤ g = εY)
      (hInter : CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY =
        ((CochainComplex.singleFunctor CY 0).map
            (e.inv.app (AddCommGrpCat.of ℤ)) ≫
          (F.mapCochainComplexSingleFunctor 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ≫
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ) ≫
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (k : ℤ)).hom.app SZ ≫
          (singularCochainSheafPullbackMap ℤ g)⟦(k : ℤ)⟧'),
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
      P ≫ I ≫ rTarget =
        (DerivedCategory.singleFunctor CY 0).map ιY ≫
          SY_iso.hom.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)) ≫
          ShiftedHom.map
            (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
            DerivedCategory.Q ≫
          (inv (DerivedCategory.Q.map εY) ≫
            (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' := by
  intro F CY CZ SY SZ AY AZ εY εZ e SY_iso SZ_iso ιY ιZ qY qZ qYiso qZiso zZ zY hAug hInter P I rBase rTarget
  let instCY : HasDerivedCategory CY := HasDerivedCategory.standard CY
  let instCZ : HasDerivedCategory CZ := HasDerivedCategory.standard CZ
  letI : HasDerivedCategory CY := instCY
  letI : HasDerivedCategory CZ := instCZ
  set φAc : AY ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ :=
    (CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ⊗c
      (F.mapCochainComplexSingleFunctor 0).inv.app
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) with hφAc
  set ρ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ ⟶
      (CochainComplex.singleFunctor CY 0).obj
        (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) :=
    (F.mapCochainComplexSingleFunctor 0).hom.app
      (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) with hρ
  set vinv : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ ⟶ AY :=
    ρ ⊗c (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ)) with hvinv
  have huv : φAc ⊗c vinv = 𝟙 AY := by
    have h1 : (F.mapCochainComplexSingleFunctor 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
        (F.mapCochainComplexSingleFunctor 0).hom.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) = 𝟙 _ :=
      (F.mapCochainComplexSingleFunctor 0).inv_hom_id_app _
    have h2 : e.inv.app (AddCommGrpCat.of ℤ) ⊗c e.hom.app (AddCommGrpCat.of ℤ) = 𝟙 _ :=
      e.inv_hom_id_app _
    rw [hφAc, hvinv, hρ]
    calc
      ((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ⊗c
          (F.mapCochainComplexSingleFunctor 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ⊗c
        ((F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
          (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ)))
        = ((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ))) ⊗c
          ((((F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) ⊗c
            ((F.mapCochainComplexSingleFunctor 0).hom.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))) ⊗c
              (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))) := by
        simp only [Category.assoc]
      _ = ((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ))) ⊗c
          (𝟙 _ ⊗c (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))) :=
        congrArg
          (fun x => (((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ))) ⊗c
            (x ⊗c (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))))) h1
      _ = ((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ))) ⊗c
          ((CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))) :=
        congrArg (fun x => (((CochainComplex.singleFunctor CY 0).map
          (e.inv.app (AddCommGrpCat.of ℤ))) ⊗c x))
          (CategoryTheory.Category.id_comp
            ((CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))))
      _ = (CochainComplex.singleFunctor CY 0).map
          (e.inv.app (AddCommGrpCat.of ℤ) ⊗c e.hom.app (AddCommGrpCat.of ℤ)) :=
        (CategoryTheory.Functor.map_comp _ _ _).symm
      _ = (CochainComplex.singleFunctor CY 0).map (𝟙 _) :=
        congrArg (CochainComplex.singleFunctor CY 0).map h2
      _ = 𝟙 AY := CategoryTheory.Functor.map_id _ _
  have hvu : vinv ⊗c φAc = 𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ) := by
    have h1v : (F.mapCochainComplexSingleFunctor 0).hom.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
        (F.mapCochainComplexSingleFunctor 0).inv.app
          (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) = 𝟙 _ :=
      (F.mapCochainComplexSingleFunctor 0).hom_inv_id_app _
    rw [hφAc, hvinv, hρ]
    calc
      ((F.mapCochainComplexSingleFunctor 0).hom.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
            (CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))) ⊗c
        ((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)) ⊗c
          (F.mapCochainComplexSingleFunctor 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))
        = (F.mapCochainComplexSingleFunctor 0).hom.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
          ((((CochainComplex.singleFunctor CY 0).map (e.hom.app (AddCommGrpCat.of ℤ))) ⊗c
            ((CochainComplex.singleFunctor CY 0).map (e.inv.app (AddCommGrpCat.of ℤ)))) ⊗c
            (F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) := by
        simp only [Category.assoc]
      _ = (F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
          ((CochainComplex.singleFunctor CY 0).map
              (e.hom.app (AddCommGrpCat.of ℤ) ⊗c e.inv.app (AddCommGrpCat.of ℤ)) ⊗c
            (F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) :=
        congrArg
          (fun x => ((F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
            (x ⊗c (F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))))
          (CategoryTheory.Functor.map_comp _ _ _).symm
      _ = (F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
          ((CochainComplex.singleFunctor CY 0).map (𝟙 _) ⊗c
            (F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) :=
        congrArg
          (fun x => ((F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c (x ⊗c
              (F.mapCochainComplexSingleFunctor 0).inv.app
                (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))))
          (congrArg (CochainComplex.singleFunctor CY 0).map
            (e.hom_inv_id_app (AddCommGrpCat.of ℤ)))
      _ = (F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
          (𝟙 _ ⊗c (F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) :=
        congrArg
          (fun x => ((F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c (x ⊗c
              (F.mapCochainComplexSingleFunctor 0).inv.app
                (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)))))
          (CategoryTheory.Functor.map_id _ _)
      _ = (F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c
          ((F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))) :=
        congrArg
          (fun x => ((F.mapCochainComplexSingleFunctor 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ)) ⊗c x))
          (CategoryTheory.Category.id_comp
            ((F.mapCochainComplexSingleFunctor 0).inv.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))
      _ = 𝟙 ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj AZ) := h1v
  have hSYhom : ∀ X, SY_iso.hom.app X = 𝟙 _ := fun X => rfl
  have hSYinv : ∀ X, SY_iso.inv.app X = 𝟙 _ := fun X => rfl
  have hSYappinv : ∀ X, (SY_iso.app X).inv = 𝟙 _ := fun X => rfl
  have hPrefix : ((DerivedCategory.singleFunctor CY 0).map
        (e.inv.app (AddCommGrpCat.of (ULift ℤ))) ⊗c
        SY_iso.hom.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ⊗c
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ)))) ⊗c
        F.mapDerivedCategoryFactors.inv.app
          ((CochainComplex.singleFunctor CZ 0).obj
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of (ULift ℤ))))) ⊗c
      (F.mapDerivedCategory.map (DerivedCategory.Q.map
        ((CochainComplex.singleFunctor CZ 0).map ιZ))) ⊗c
      F.mapDerivedCategoryFactors.hom.app AZ =
      ((DerivedCategory.singleFunctor CY 0).map ιY ⊗c
        SY_iso.hom.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))) ⊗c
        DerivedCategory.Q.map φAc := by
    have hp := ext_pullback_derived_prefix (Y' := Y') (Z' := Z') g
    simp only [hSYhom, DerivedCategory.singleFunctorIsoCompQ_hom_app,
      Category.id_comp, Category.comp_id, Category.assoc] at hp ⊢
    rw [show (DerivedCategory.singleFunctor CY 0).map ιY =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor CY 0).map ιY) from rfl]
    exact hp
  have hCancel : F.mapDerivedCategoryFactors.hom.app AZ ⊗c
      F.mapDerivedCategoryFactors.inv.app AZ = 𝟙 _ :=
    F.mapDerivedCategoryFactors.hom_inv_id_app AZ
  have hCore : DerivedCategory.Q.map φAc ⊗c F.mapDerivedCategoryFactors.inv.app AZ ⊗c
      ((ShiftedHom.map
          (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
            DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
          F.mapDerivedCategory ⊗c
        F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧') ⊗c
        (DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ⊗c
        (SY_iso.inv.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ⊗c
        ((DerivedCategory.singleFunctor CY 0).map
          (e.hom.app (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧') =
      ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
        DerivedCategory.Q ⊗c
      (inv (DerivedCategory.Q.map εY) ⊗c
        (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' := by
    have hCore0 := ext_pullback_derived_cocycle_transport_core F φAc vinv huv hvu εY εZ
      (singularCochainSheafPullbackMap ℤ g) k zZ zY hAug hInter
    have hTail : (DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app
            (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ⊗c
        (SY_iso.inv.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ⊗c
        ((DerivedCategory.singleFunctor CY 0).map
          (e.hom.app (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' =
      (DerivedCategory.Q.map vinv)⟦(k : ℤ)⟧' ⊗c
        (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' := by
      have hnat := ext_pullback_derived_tail_naturality (Y' := Y') (Z' := Z') g k
      exact hnat.symm
    have hStepB : DerivedCategory.Q.map φAc ⊗c
        F.mapDerivedCategoryFactors.inv.app AZ ⊗c
        ShiftedHom.map
          (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
            DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
          F.mapDerivedCategory ⊗c
        F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧' ⊗c
        (DerivedCategory.Q.map vinv)⟦(k : ℤ)⟧' ⊗c
        (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' =
      ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
        DerivedCategory.Q ⊗c
        (inv (DerivedCategory.Q.map εY) ⊗c
          (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' := by
      calc
        DerivedCategory.Q.map φAc ⊗c
            F.mapDerivedCategoryFactors.inv.app AZ ⊗c
            ShiftedHom.map
              (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
                DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
              F.mapDerivedCategory ⊗c
            F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧' ⊗c
            (DerivedCategory.Q.map vinv)⟦(k : ℤ)⟧' ⊗c
            (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧'
          = (DerivedCategory.Q.map φAc ⊗c
              F.mapDerivedCategoryFactors.inv.app AZ ⊗c
              ShiftedHom.map
                (ShiftedHom.map
                  (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
                  DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
                F.mapDerivedCategory ⊗c
              F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧' ⊗c
              (DerivedCategory.Q.map vinv)⟦(k : ℤ)⟧') ⊗c
            (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' := by
          simp only [Category.assoc]
        _ = (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
              DerivedCategory.Q ⊗c
            (inv (DerivedCategory.Q.map εY))⟦(k : ℤ)⟧') ⊗c
            (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' := by
          rw [hCore0]
        _ = ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
              DerivedCategory.Q ⊗c
            ((inv (DerivedCategory.Q.map εY))⟦(k : ℤ)⟧' ⊗c
              (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧') := by
          simp only [Category.assoc]
        _ = ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
              DerivedCategory.Q ⊗c
            (inv (DerivedCategory.Q.map εY) ⊗c
              (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' := by
          simp only [Functor.map_comp, hSYinv, hSYappinv, Functor.map_id,
            Category.comp_id, Category.id_comp]
    calc
      DerivedCategory.Q.map φAc ⊗c F.mapDerivedCategoryFactors.inv.app AZ ⊗c
        ((ShiftedHom.map
            (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
              DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
            F.mapDerivedCategory ⊗c
          F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧') ⊗c
          (DerivedCategory.Q.map
            ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app
              (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ⊗c
          (SY_iso.inv.app (F.obj (TopCat.Sheaf.const Z' (AddCommGrpCat.of ℤ))))⟦(k : ℤ)⟧' ⊗c
          ((DerivedCategory.singleFunctor CY 0).map
            (e.hom.app (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧')
        = DerivedCategory.Q.map φAc ⊗c F.mapDerivedCategoryFactors.inv.app AZ ⊗c
          (((ShiftedHom.map
              (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
                DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
              F.mapDerivedCategory) ⊗c
            (F.mapDerivedCategoryFactors.hom.app AZ)⟦(k : ℤ)⟧') ⊗c
            ((DerivedCategory.Q.map vinv)⟦(k : ℤ)⟧' ⊗c
              (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧')) := by
        rw [hTail]
      _ = DerivedCategory.Q.map φAc ⊗c F.mapDerivedCategoryFactors.inv.app AZ ⊗c
          ShiftedHom.map
            (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zZ)
              DerivedCategory.Q ⊗c (inv (DerivedCategory.Q.map εZ))⟦(k : ℤ)⟧')
            F.mapDerivedCategory ⊗c
          F.mapDerivedCategoryFactors.hom.app AZ⟦(k : ℤ)⟧' ⊗c
          (DerivedCategory.Q.map vinv)⟦(k : ℤ)⟧' ⊗c
          (SY_iso.inv.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))⟦(k : ℤ)⟧' :=
        congrArg
          (fun x => (DerivedCategory.Q.map φAc ⊗c
            F.mapDerivedCategoryFactors.inv.app AZ ⊗c x))
          (CategoryTheory.Category.assoc _ _ _)
      _ = ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
          DerivedCategory.Q ⊗c
          (inv (DerivedCategory.Q.map εY) ⊗c
            (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧' :=
        hStepB
  have hFinal := ext_pullback_derived_factor_cancel P I
    (F.mapDerivedCategoryFactors.hom.app AZ) (F.mapDerivedCategoryFactors.inv.app AZ)
    rTarget
    ((DerivedCategory.singleFunctor CY 0).map ιY ⊗c
      SY_iso.hom.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ)))
    (DerivedCategory.Q.map φAc)
    (ShiftedHom.map (CochainComplex.HomComplex.Cocycle.equivHomShift.symm zY)
        DerivedCategory.Q ⊗c
      (inv (DerivedCategory.Q.map εY) ⊗c
        (SY_iso.app (TopCat.Sheaf.const Y' (AddCommGrpCat.of ℤ))).inv)⟦(k : ℤ)⟧')
    hPrefix hCancel hCore
  simpa only [Category.assoc, hSYhom, hSYinv, hSYappinv, Category.comp_id,
    Category.id_comp] using hFinal

end HodgeAtoms.SheafSingular
