module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.double_cokernel

/-!
# Classes on a chart computed by a complex

A map from the cokernel of an arrow to homology in degree one, given on a chart by a map in the
derived category, is computed by a map of complexes when the map in the derived category is
represented by it.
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

/-- The class of the target of an arrow `d` under a map `θ` from its two-term complex, followed by the
image of a map `φ`, is computed by a complex `K` when `θ` followed by `φ` is represented by a map `b`
of complexes followed by a map `ρ` from `K`. -/
private theorem doubleInclusion_cycleClass_map (K : CochainComplex A ℤ) {Z Z' : DerivedCategory A}
    (φ : Z ⟶ Z') (ρ : DerivedCategory.Q.obj K ⟶ Z') (d : Arrow B)
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z)
    (b : (cochainDoubleFunctor B 0).obj d ⟶ (G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hθ : θ ≫ G₁.mapDerivedCategory.map φ = DerivedCategory.Q.map b ≫
      G₁.mapDerivedCategoryFactors.inv.app K ≫ G₁.mapDerivedCategory.map ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : d.right ⟶ G₁.obj T)
    (hβ : β ≫ G₁.map x = doubleInclusion d ≫ b.f 1) :
    (derivedCycleClass ((cochainDoubleFunctor B 0).obj d) (doubleInclusion d) (doubleInclusion_d d) ≫
        (DerivedCategory.homologyFunctor B 1).map θ) ≫
        (DerivedCategory.homologyFunctor B 1).map (G₁.mapDerivedCategory.map φ) =
      β ≫ derivedCycleClass ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (G₁.map x)
          (map_cycle_d G₁ K x hx) ≫
        (DerivedCategory.homologyFunctor B 1).map
          (G₁.mapDerivedCategoryFactors.inv.app K ≫ G₁.mapDerivedCategory.map ρ) := by
  have hy : (β ≫ G₁.map x) ≫ ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2 = 0 := by
    rw [Category.assoc, map_cycle_d G₁ K x hx, comp_zero]
  have h := derivedCycleClass_map b (doubleInclusion d) (doubleInclusion_d d) hy hβ.symm
  rw [Category.assoc, ← Functor.map_comp, hθ, Functor.map_comp, reassoc_of% h,
    ← comp_derivedCycleClass, Category.assoc]

/-- Let `Θ` be the map from the cokernel of the image of an arrow `d` to the image of the homology in
degree one of `Z` which a map `θ` from the two-term complex of `d` induces. If `θ` followed by the image
of `φ : Z ⟶ Z'` is represented by a map of complexes `b` to the image of `K` followed by `ρ`, then `Θ`
followed by the effect of `φ` on homology is the map in degree one of `b` followed by the class of
cycles of `K` in the homology of `Z'`. -/
theorem homologySquare_chart_class (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (K : CochainComplex A ℤ)
    {Z Z' : DerivedCategory A} (φ : Z ⟶ Z') (ρ : DerivedCategory.Q.obj K ⟶ Z') (d : Arrow B)
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z)
    (b : (cochainDoubleFunctor B 0).obj d ⟶ (G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hθ : θ ≫ G₁.mapDerivedCategory.map φ = DerivedCategory.Q.map b ≫
      G₁.mapDerivedCategoryFactors.inv.app K ≫ G₁.mapDerivedCategory.map ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : d.right ⟶ G₁.obj T)
    (hβ : β ≫ G₁.map x = doubleInclusion d ≫ b.f 1) :
    (G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d) (doubleInclusion d)
          (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
        homologySquare G₁ G₂ G₃ G₄ σ Z) ≫
        G₄.map ((DerivedCategory.homologyFunctor A' 1).map (G₃.mapDerivedCategory.map φ)) =
      G₂.map β ≫ σ.hom.app T ≫
        G₄.map (derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (G₃.map x) (map_cycle_d G₃ K x hx) ≫
          (DerivedCategory.homologyFunctor A' 1).map
            (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map ρ)) := by
  rw [Category.assoc, ← homologySquare_naturality, ← Category.assoc, ← G₂.map_comp,
    doubleInclusion_cycleClass_map G₁ K φ ρ d θ b hθ x hx β hβ, G₂.map_comp, Category.assoc,
    homologySquare_cycleClass G₁ G₂ G₃ G₄ σ K ρ x hx]

/-- The map from the cokernel of the image of an arrow `d` to the image of the homology in degree one of
`Z` induced by a map `θ` from the two-term complex of `d` exists; if `θ` followed by the image of
`φ : Z ⟶ Z'` is represented by a map of complexes to the image of `K`, then this map followed by the
effect of `φ` is the map given by the map of complexes. -/
theorem exists_chart_class_desc [HasZeroMorphisms B'] [HasCokernels B'] [G₂.PreservesZeroMorphisms]
    (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (K : CochainComplex A ℤ)
    {Z Z' : DerivedCategory A} (φ : Z ⟶ Z') (ρ : DerivedCategory.Q.obj K ⟶ Z') (d : Arrow B)
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z)
    (b : (cochainDoubleFunctor B 0).obj d ⟶ (G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (hθ : θ ≫ G₁.mapDerivedCategory.map φ = DerivedCategory.Q.map b ≫
      G₁.mapDerivedCategoryFactors.inv.app K ≫ G₁.mapDerivedCategory.map ρ)
    {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) (β : d.right ⟶ G₁.obj T)
    (hβ : β ≫ G₁.map x = doubleInclusion d ≫ b.f 1) :
    ∃ Θ : cokernel (G₂.map d.hom) ⟶
        G₄.obj ((DerivedCategory.homologyFunctor A' 1).obj (G₃.mapDerivedCategory.obj Z)),
      cokernel.π (G₂.map d.hom) ≫ Θ =
        G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d) (doubleInclusion d)
          (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
          homologySquare G₁ G₂ G₃ G₄ σ Z ∧
      ∀ Θ' : cokernel (G₂.map d.hom) ⟶
          G₄.obj ((DerivedCategory.homologyFunctor A' 1).obj (G₃.mapDerivedCategory.obj Z')),
        cokernel.π (G₂.map d.hom) ≫ Θ' = G₂.map β ≫ σ.hom.app T ≫
          G₄.map (derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (G₃.map x) (map_cycle_d G₃ K x hx) ≫
            (DerivedCategory.homologyFunctor A' 1).map
              (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map ρ)) →
        Θ ≫ G₄.map ((DerivedCategory.homologyFunctor A' 1).map (G₃.mapDerivedCategory.map φ)) =
          Θ' := by
  have hz : G₂.map d.hom ≫ G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d)
      (doubleInclusion d) (doubleInclusion_d d) ≫ (DerivedCategory.homologyFunctor B 1).map θ) ≫
      homologySquare G₁ G₂ G₃ G₄ σ Z = 0 := by
    rw [← Category.assoc, ← G₂.map_comp, ← Category.assoc, comp_derivedCycleClass_doubleInclusion,
      zero_comp, G₂.map_zero, zero_comp]
  refine ⟨cokernel.desc _ _ hz, cokernel.π_desc _ _ hz, fun Θ' hΘ' => ?_⟩
  rw [← cancel_epi (cokernel.π (G₂.map d.hom)), ← Category.assoc, cokernel.π_desc, hΘ']
  exact homologySquare_chart_class G₁ G₂ G₃ G₄ σ K φ ρ d θ b hθ x hx β hβ

end HodgeAtoms.Stack
