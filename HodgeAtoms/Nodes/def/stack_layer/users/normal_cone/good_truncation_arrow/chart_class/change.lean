module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.chart_class
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.roof_homology

/-!
# The class of the target of an arrow computed on another arrow
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] (G₁ : A ⥤ B) (G₂ : B ⥤ B') (G₃ : A ⥤ A') (G₄ : A' ⥤ B')
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₃.Additive] [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃]

/-- Let `θ` be a map from the two-term complex of an arrow `d` to the image of `Z`, and `t : d₀ ⟶ d` a map of
arrows, such that `t` followed by `θ` and by the image of `φ : Z ⟶ Z'` is represented by a map of complexes `b`
to the image of `K` followed by `ρ`. The map from the cokernel of the image of `d` which `θ` induces exists, and
on the target of `d₀` this map followed by the effect of `φ` is the map in degree one of `b` followed by the class
of cycles of `K`. -/
theorem exists_chart_class_desc_change [HasZeroMorphisms B'] [HasCokernels B'] [G₂.PreservesZeroMorphisms]
    (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (K : CochainComplex A ℤ)
    {Z Z' : DerivedCategory A} (φ : Z ⟶ Z') (ρ : DerivedCategory.Q.obj K ⟶ Z') {d₀ d : Arrow B} (t : d₀ ⟶ d)
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z)
    (b : (cochainDoubleFunctor B 0).obj d₀ ⟶ (G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hθ : (DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map t) ≫ θ) ≫ G₁.mapDerivedCategory.map φ =
      DerivedCategory.Q.map b ≫ G₁.mapDerivedCategoryFactors.inv.app K ≫ G₁.mapDerivedCategory.map ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : d₀.right ⟶ G₁.obj T)
    (hβ : β ≫ G₁.map x = doubleInclusion d₀ ≫ b.f 1) :
    ∃ Θ : cokernel (G₂.map d.hom) ⟶
        G₄.obj ((DerivedCategory.homologyFunctor A' 1).obj (G₃.mapDerivedCategory.obj Z)),
      cokernel.π (G₂.map d.hom) ≫ Θ =
        G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d) (doubleInclusion d)
          (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
          homologySquare G₁ G₂ G₃ G₄ σ Z ∧
      G₂.map t.right ≫ (cokernel.π (G₂.map d.hom) ≫ Θ) ≫
          G₄.map ((DerivedCategory.homologyFunctor A' 1).map (G₃.mapDerivedCategory.map φ)) =
        G₂.map β ≫ σ.hom.app T ≫
          G₄.map (derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (G₃.map x) (map_cycle_d G₃ K x hx) ≫
            (DerivedCategory.homologyFunctor A' 1).map
              (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map ρ)) := by
  have hz : G₂.map d.hom ≫ G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d)
      (doubleInclusion d) (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
      homologySquare G₁ G₂ G₃ G₄ σ Z = 0 := by
    rw [← Category.assoc, ← G₂.map_comp, ← Category.assoc, comp_derivedCycleClass_doubleInclusion,
      zero_comp, G₂.map_zero, zero_comp]
  refine ⟨cokernel.desc _ _ hz, cokernel.π_desc _ _ hz, ?_⟩
  refine Eq.trans ?_ (homologySquare_chart_class G₁ G₂ G₃ G₄ σ K φ ρ d₀
    (DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map t) ≫ θ) b hθ x hx β hβ)
  rw [cokernel.π_desc, Functor.map_comp (DerivedCategory.homologyFunctor B 1),
    reassoc_of% (doubleInclusion_class_map t), G₂.map_comp t.right, Category.assoc, Category.assoc,
    Category.assoc]

end HodgeAtoms.Stack
