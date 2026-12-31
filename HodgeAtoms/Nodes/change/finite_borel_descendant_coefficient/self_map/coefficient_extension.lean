module

public import Other.AlgebraicTopology.Singular.CoefficientBaseChange
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Extension of rational homology classes to complex coefficients is natural
-/

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Extending the coefficients of rational singular chains to `ℂ` commutes with the maps induced
by a continuous map. -/
theorem qToCChainMap_naturality {X Z : TopCat.{0}} (f : X ⟶ Z) :
    SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℚ ℚ) ≫ qToCChainMap Z =
      qToCChainMap X ≫
        ((ModuleCat.restrictScalars (algebraMap ℚ ℂ)).mapHomologicalComplex
          (ComplexShape.down ℕ)).map
          (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℂ ℂ)) := by
  ext n : 1
  apply SSet.chainComplex_hom_ext (X := TopCat.toSSet.obj X)
  intro x
  ext
  have hQ' : (TopCat.toSSet.obj X).ιChainComplex x ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℚ ℚ)).f n =
        (TopCat.toSSet.obj Z).ιChainComplex ((TopCat.toSSet.map f).app _ x) := by
    rw [SSet.ι_chainComplexMap_f]
  have hQ := congrArg (fun φ => φ.hom (1 : ℚ)) hQ'
  have hC' : (TopCat.toSSet.obj X).ιChainComplex x ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℂ ℂ)).f n =
        (TopCat.toSSet.obj Z).ιChainComplex ((TopCat.toSSet.map f).app _ x) := by
    rw [SSet.ι_chainComplexMap_f]
  have hC := congrArg (fun φ => φ.hom (1 : ℂ)) hC'
  have h1 : qToCChainGroup Z n (((SSet.chainComplexMap (TopCat.toSSet.map f)
        (ModuleCat.of ℚ ℚ)).f n).hom ((SSet.ιChainComplex (C := ModuleCat ℚ)
          (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj X) x).hom 1)) =
      ((SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of ℂ ℂ)).f n).hom
        (qToCChainGroup X n ((SSet.ιChainComplex (C := ModuleCat ℚ)
          (R := ModuleCat.of ℚ ℚ) (TopCat.toSSet.obj X) x).hom 1)) := by
    refine (congrArg (qToCChainGroup Z n) hQ).trans ?_
    refine (qToCChainGroup_iota Z n _ 1).trans ?_
    rw [qToCChainGroup_iota, map_one]
    exact hC.symm
  exact h1

/-- Extending the coefficients of a rational singular homology class to `ℂ` commutes with
pushforward along a continuous map. -/
theorem qToCHomology_homologyMap {X Z : TopCat.{0}} (f : X ⟶ Z) (n : ℕ) (z : Homology ℚ X n) :
    qToCHomology Z n (homologyMap ℚ n f z) = homologyMap ℂ n f (qToCHomology X n z) := by
  let F := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let g := TopCat.toSSet.map f
  let gQ := SSet.chainComplexMap g (ModuleCat.of ℚ ℚ)
  let gK := SSet.chainComplexMap g (ModuleCat.of ℂ ℂ)
  have hChainHomology :
      HomologicalComplex.homologyMap gQ n ≫ HomologicalComplex.homologyMap (qToCChainMap Z) n =
        HomologicalComplex.homologyMap (qToCChainMap X) n ≫
          HomologicalComplex.homologyMap
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map gK) n :=
    (HomologicalComplex.homologyMap_comp gQ (qToCChainMap Z) n).symm.trans
      ((congrArg (HomologicalComplex.homologyMap · n) (qToCChainMap_naturality f)).trans
        (HomologicalComplex.homologyMap_comp (qToCChainMap X) _ n))
  have hComparison : HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map gK) n ≫
          (restrictedCChainsHomologyIso Z n).hom =
      (restrictedCChainsHomologyIso X n).hom ≫ F.map (HomologicalComplex.homologyMap gK n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.down ℕ) n).map gK) F
  have h : HomologicalComplex.homologyMap gQ n ≫
        (HomologicalComplex.homologyMap (qToCChainMap Z) n ≫
          (restrictedCChainsHomologyIso Z n).hom) =
      (HomologicalComplex.homologyMap (qToCChainMap X) n ≫
        (restrictedCChainsHomologyIso X n).hom) ≫
          F.map (HomologicalComplex.homologyMap gK n) := by
    rw [← Category.assoc, hChainHomology, Category.assoc, hComparison, Category.assoc]
  exact congrArg (fun φ => φ.hom z) h

end HodgeAtoms
