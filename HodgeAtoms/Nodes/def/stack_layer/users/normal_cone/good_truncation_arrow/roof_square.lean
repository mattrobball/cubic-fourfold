module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.roof_homology

/-!
# Classes along a roof in a square of exact functors

A roof which represents a map to the truncation of the image of a complex under an exact functor is
transported through a square of exact functors.
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Equal cycles give equal maps to homology in the derived category. -/
private theorem derivedCycleClass_congr {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory A] (K : CochainComplex A ℤ) {T : A} {x y : T ⟶ K.X 1}
    (hx : x ≫ K.d 1 2 = 0) (hy : y ≫ K.d 1 2 = 0) (h : x = y) :
    derivedCycleClass K x hx = derivedCycleClass K y hy := by
  subst h
  rfl

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] (G₁ : A ⥤ B) (G₂ : B ⥤ B') (G₃ : A ⥤ A') (G₄ : A' ⥤ B')
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₃.Additive] [PreservesFiniteLimits G₃] [PreservesFiniteColimits G₃]

/-- Let `K` be a complex representing `Z`, let `l : r ⟶ d` and `m` be a roof from an arrow `d` to
the image of the good truncation of `K` under an exact functor `G₁`, and let `θ` be a map from the
two-term complex of `d` to the image of `Z` whose truncation is represented by the roof. In a square
of functors, `θ` takes the image of the target of `r` under `l` to the class, in the homology of the
other image of `Z`, of its image under `m`. -/
theorem roof_square_class (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (K : CochainComplex A ℤ)
    {Z : DerivedCategory A} (eK : DerivedCategory.Q.obj K ≅ Z) {r d : Arrow B} (l : r ⟶ d)
    (m : r ⟶ G₁.mapArrow.obj ((goodTruncationArrow A).obj K))
    {iso : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj
        (G₁.mapArrow.obj ((goodTruncationArrow A).obj K))) ≅
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj
        (G₁.mapDerivedCategory.obj Z)}
    (h : isGoodTruncationComparison ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (G₁.mapDerivedCategory.obj Z)
      (G₁.mapDerivedCategoryFactors.symm.app K ≪≫ G₁.mapDerivedCategory.mapIso eK)
      (G₁.mapArrow.obj ((goodTruncationArrow A).obj K)) (goodTruncationArrowMapIso G₁ K) iso)
    (δ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶
      (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d)))
    (hδ : δ ≫ (DerivedCategory.TStructure.t.truncLEι 1).app
        ((DerivedCategory.TStructure.t.truncGE 0).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d))) =
      (DerivedCategory.TStructure.t.truncGEπ 0).app
        (DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d)))
    (θ : DerivedCategory.Q.obj ((cochainDoubleFunctor B 0).obj d) ⟶ G₁.mapDerivedCategory.obj Z)
    (hθ : DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map l) ≫ δ ≫
        (DerivedCategory.TStructure.t.truncGE 0 ⋙ DerivedCategory.TStructure.t.truncLE 1).map θ =
      DerivedCategory.Q.map ((cochainDoubleFunctor B 0).map m) ≫ iso.hom) :
    G₂.map l.right ≫ G₂.map (derivedCycleClass ((cochainDoubleFunctor B 0).obj d)
          (doubleInclusion d) (doubleInclusion_d d) ≫
        (DerivedCategory.homologyFunctor B 1).map θ) ≫ homologySquare G₁ G₂ G₃ G₄ σ Z =
      G₂.map m.right ≫ σ.hom.app (kernel (K.d 1 2)) ≫
        G₄.map ((goodTruncationArrowMapIso G₃ K).hom.right) ≫
          G₄.map (derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
              (kernel.ι (((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2))
              (kernel.condition _) ≫
            (DerivedCategory.homologyFunctor A' 1).map
              (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map eK.hom)) := by
  have h₁ := roof_homology_class l m h δ hδ θ hθ
  rw [derivedCycleClass_congr _ _ (map_cycle_d G₁ K _ (kernel.condition (K.d 1 2)))
    (goodTruncationArrowMapIso_right_ι G₁ K)] at h₁
  have h₂ := congrArg (fun q => G₂.map q ≫ homologySquare G₁ G₂ G₃ G₄ σ Z) h₁
  have h₃ := homologySquare_cycleClass G₁ G₂ G₃ G₄ σ K eK.hom (kernel.ι (K.d 1 2))
    (kernel.condition (K.d 1 2))
  have h₄ : (goodTruncationArrowMapIso G₃ K).hom.right ≫
      derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (kernel.ι (((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2))
        (kernel.condition _) =
      derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (G₃.map (kernel.ι (K.d 1 2))) (map_cycle_d G₃ K _ (kernel.condition (K.d 1 2))) :=
    (comp_derivedCycleClass _ _ _ _).trans
      (derivedCycleClass_congr _ _ _ (goodTruncationArrowMapIso_right_ι G₃ K))
  refine ((G₂.map_comp_assoc _ _ _).symm.trans h₂).trans ?_
  refine (G₂.map_comp_assoc _ _ _).trans (congrArg (G₂.map m.right ≫ ·) ?_)
  refine h₃.trans (congrArg (σ.hom.app (kernel (K.d 1 2)) ≫ ·) ?_)
  exact (congrArg G₄.map ((congrArg (· ≫ _) h₄.symm).trans (Category.assoc _ _ _))).trans
    (G₄.map_comp _ _)

end HodgeAtoms.Stack
