module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.AlexanderWhitney
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import TauCeti.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Projective

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

instance : CategoryTheory.Projective (ModuleCat.of ℂ ℂ) :=
  ModuleCat.projective_of_free (Module.Basis.singleton Unit ℂ)

/-- Step 1 of assessment #184: restriction to smooth singular cochains preserves the
singular cup product, where the smooth cup is taken along coefficient change by the
inverse left unitor, then the diagonal of the smooth singular simplicial set, then
the Alexander--Whitney map. -/
theorem singularCup_restrict_smooth
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (p q : ℕ)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p)
    (β : (TopCat.of M).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    (TauCeti.smoothSingularCohomologyIso I M (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (p + q)).hom
        (((TopCat.of M).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl) α β) =
      TauCeti.ChainComplex.cup
        (A := ((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)))
        (B := ((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)))
        (E := ((TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex
          (ModuleCat.of ℂ ℂ)))
        (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ) ℂ
        ((((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet) ≫
          SSet.chainComplexMap
            (CategoryTheory.CartesianMonoidalCategory.lift
              (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
              (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          SSet.alexanderWhitney (TauCeti.smoothSingularSubcomplex I M : SSet)
            (TauCeti.smoothSingularSubcomplex I M : SSet)
            (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)))
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
        ((TauCeti.smoothSingularCohomologyIso I M (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) p).hom α)
        ((TauCeti.smoothSingularCohomologyIso I M (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) q).hom β) := by
  have hdiagS : (TauCeti.smoothSingularSubcomplex I M).ι ≫
        TopCat.toSSet.map
          (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (TopCat.of M))
            (𝟙 (TopCat.of M))) ≫
        CategoryTheory.CartesianMonoidalCategory.prodComparison TopCat.toSSet
          (TopCat.of M) (TopCat.of M) =
      CategoryTheory.CartesianMonoidalCategory.lift
          (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
          (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)) ≫
        ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
          (TauCeti.smoothSingularSubcomplex I M).ι) := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp [CategoryTheory.CartesianMonoidalCategory.prodComparison_fst]
      rw [← Functor.map_comp, CategoryTheory.CartesianMonoidalCategory.lift_fst,
        CategoryTheory.Functor.map_id, Category.comp_id]
    · simp [CategoryTheory.CartesianMonoidalCategory.prodComparison_snd]
      rw [← Functor.map_comp, CategoryTheory.CartesianMonoidalCategory.lift_snd,
        CategoryTheory.Functor.map_id, Category.comp_id]
  have hcoeff : SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
        (ModuleCat.of ℂ ℂ) ≫
        ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
          (λ_ (ModuleCat.of ℂ ℂ)).inv).app (TopCat.toSSet.obj (TopCat.of M)) =
      ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
          (λ_ (ModuleCat.of ℂ ℂ)).inv).app
        (TauCeti.smoothSingularSubcomplex I M : SSet) ≫
        SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) :=
    ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
      (λ_ (ModuleCat.of ℂ ℂ)).inv).naturality (TauCeti.smoothSingularSubcomplex I M).ι
  have hchain : SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
        ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
        SSet.chainComplexMap
          (TopCat.toSSet.map
            (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (TopCat.of M))
              (𝟙 (TopCat.of M))))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
        SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.prodComparison TopCat.toSSet
            (TopCat.of M) (TopCat.of M))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) =
      SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.lift
            (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
            (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
        SSet.chainComplexMap
          ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
            (TauCeti.smoothSingularSubcomplex I M).ι)
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) := by
    simp only [← Functor.map_comp]
    rw [hdiagS]
  have haw := SSet.alexanderWhitney_naturality (R := ModuleCat.of ℂ ℂ)
    (S := ModuleCat.of ℂ ℂ) (TauCeti.smoothSingularSubcomplex I M).ι
    (TauCeti.smoothSingularSubcomplex I M).ι
  have hD : SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
        (ModuleCat.of ℂ ℂ) ≫
        (TopCat.of M).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℂ ℂ)).inv =
      ((((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            (λ_ (ModuleCat.of ℂ ℂ)).inv).app
          (TauCeti.smoothSingularSubcomplex I M : SSet) ≫
        SSet.chainComplexMap
          (CategoryTheory.CartesianMonoidalCategory.lift
            (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
            (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
        SSet.alexanderWhitney (TauCeti.smoothSingularSubcomplex I M : SSet)
          (TauCeti.smoothSingularSubcomplex I M : SSet)
          (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ))) ≫
        HomologicalComplex.tensorHom
          (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
            (ModuleCat.of ℂ ℂ))
          (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
            (ModuleCat.of ℂ ℂ)) := by
    calc SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
          (ModuleCat.of ℂ ℂ) ≫
          (TopCat.of M).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℂ ℂ)).inv =
        SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
            (ModuleCat.of ℂ ℂ) ≫
          (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app (TopCat.toSSet.obj (TopCat.of M)) ≫
            SSet.chainComplexMap
              (TopCat.toSSet.map
                (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (TopCat.of M))
                  (𝟙 (TopCat.of M))))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            (SSet.chainComplexMap
                (CategoryTheory.CartesianMonoidalCategory.prodComparison TopCat.toSSet
                  (TopCat.of M) (TopCat.of M))
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.alexanderWhitney (TopCat.toSSet.obj (TopCat.of M))
                (TopCat.toSSet.obj (TopCat.of M)) (ModuleCat.of ℂ ℂ)
                (ModuleCat.of ℂ ℂ))) := by
          rw [TauCeti.alexanderWhitneyDiagonal_def, TopCat.alexanderWhitney_def]
          exact Eq.refl _
      _ = SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
            (ModuleCat.of ℂ ℂ) ≫
            ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app (TopCat.toSSet.obj (TopCat.of M)) ≫
            SSet.chainComplexMap
              (TopCat.toSSet.map
                (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (TopCat.of M))
                  (𝟙 (TopCat.of M))))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.chainComplexMap
              (CategoryTheory.CartesianMonoidalCategory.prodComparison TopCat.toSSet
                (TopCat.of M) (TopCat.of M))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney (TopCat.toSSet.obj (TopCat.of M))
              (TopCat.toSSet.obj (TopCat.of M)) (ModuleCat.of ℂ ℂ)
              (ModuleCat.of ℂ ℂ) := by
          exact Eq.refl _
      _ = (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet) ≫
            SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) ≫
            SSet.chainComplexMap
              (TopCat.toSSet.map
                (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (TopCat.of M))
                  (𝟙 (TopCat.of M))))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.chainComplexMap
              (CategoryTheory.CartesianMonoidalCategory.prodComparison TopCat.toSSet
                (TopCat.of M) (TopCat.of M))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney (TopCat.toSSet.obj (TopCat.of M))
              (TopCat.toSSet.obj (TopCat.of M)) (ModuleCat.of ℂ ℂ)
              (ModuleCat.of ℂ ℂ) := by
          rw [← Category.assoc, hcoeff]
      _ = (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet)) ≫
            (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.chainComplexMap
                (TopCat.toSSet.map
                  (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 (TopCat.of M))
                    (𝟙 (TopCat.of M))))
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.chainComplexMap
                (CategoryTheory.CartesianMonoidalCategory.prodComparison TopCat.toSSet
                  (TopCat.of M) (TopCat.of M))
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) ≫
            SSet.alexanderWhitney (TopCat.toSSet.obj (TopCat.of M))
              (TopCat.toSSet.obj (TopCat.of M)) (ModuleCat.of ℂ ℂ)
              (ModuleCat.of ℂ ℂ) := by
          simp only [Category.assoc]
      _ = (((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet)) ≫
            (SSet.chainComplexMap
                (CategoryTheory.CartesianMonoidalCategory.lift
                  (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
                  (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.chainComplexMap
                ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
                  (TauCeti.smoothSingularSubcomplex I M).ι)
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) ≫
            SSet.alexanderWhitney (TopCat.toSSet.obj (TopCat.of M))
              (TopCat.toSSet.obj (TopCat.of M)) (ModuleCat.of ℂ ℂ)
              (ModuleCat.of ℂ ℂ) := by
          rw [hchain]
      _ = ((((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet)) ≫
            SSet.chainComplexMap
              (CategoryTheory.CartesianMonoidalCategory.lift
                (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
                (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) ≫
            (SSet.chainComplexMap
                ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
                  (TauCeti.smoothSingularSubcomplex I M).ι)
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.alexanderWhitney (TopCat.toSSet.obj (TopCat.of M))
                (TopCat.toSSet.obj (TopCat.of M)) (ModuleCat.of ℂ ℂ)
                (ModuleCat.of ℂ ℂ)) := by
          simp only [Category.assoc]
      _ = ((((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet)) ≫
            SSet.chainComplexMap
              (CategoryTheory.CartesianMonoidalCategory.lift
                (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
                (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))) ≫
            (SSet.alexanderWhitney (TauCeti.smoothSingularSubcomplex I M : SSet)
                (TauCeti.smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℂ ℂ)
                (ModuleCat.of ℂ ℂ) ≫
              HomologicalComplex.tensorHom
                (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
                  (ModuleCat.of ℂ ℂ))
                (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
                  (ModuleCat.of ℂ ℂ))) := by
          rw [haw]
          exact Eq.refl _
      _ = ((((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).inv).app
            (TauCeti.smoothSingularSubcomplex I M : SSet) ≫
            SSet.chainComplexMap
              (CategoryTheory.CartesianMonoidalCategory.lift
                (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
                (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney (TauCeti.smoothSingularSubcomplex I M : SSet)
              (TauCeti.smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℂ ℂ)
              (ModuleCat.of ℂ ℂ))) ≫
          HomologicalComplex.tensorHom
            (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
              (ModuleCat.of ℂ ℂ))
            (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι
              (ModuleCat.of ℂ ℂ)) := by
          simp only [Category.assoc]
  have hnat := TauCeti.ChainComplex.cup_naturality
    ((TopCat.of M).alexanderWhitneyDiagonal (λ_ (ModuleCat.of ℂ ℂ)).inv)
    (λ_ (ModuleCat.of ℂ ℂ)).hom
    ((((SSet.chainComplexFunctor (ModuleCat ℂ)).map
          (λ_ (ModuleCat.of ℂ ℂ)).inv).app
        (TauCeti.smoothSingularSubcomplex I M : SSet) ≫
      SSet.chainComplexMap
        (CategoryTheory.CartesianMonoidalCategory.lift
          (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet))
          (𝟙 (TauCeti.smoothSingularSubcomplex I M : SSet)))
        ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
      SSet.alexanderWhitney (TauCeti.smoothSingularSubcomplex I M : SSet)
        (TauCeti.smoothSingularSubcomplex I M : SSet) (ModuleCat.of ℂ ℂ)
        (ModuleCat.of ℂ ℂ)))
    (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι (ModuleCat.of ℂ ℂ))
    (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι (ModuleCat.of ℂ ℂ))
    (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplex I M).ι (ModuleCat.of ℂ ℂ))
    hD p q (p + q) rfl α β
  rw [TauCeti.singularCup_def]
  simp only [TauCeti.smoothSingularCohomologyIso_hom]
  exact hnat.symm

end HodgeAtoms
