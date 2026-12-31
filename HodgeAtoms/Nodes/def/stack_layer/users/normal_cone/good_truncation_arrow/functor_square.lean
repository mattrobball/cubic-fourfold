module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.functor_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

/-!
# Classes of cycles in a square of exact functors

Homology in degree one commutes with the exact functors of a square which commutes up to
isomorphism, and the resulting comparison is compatible with the classes of cycles.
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

/-- For a square of functors which commutes up to isomorphism, with exact functors from the first
category, the comparison of the homology in degree one of the two images of an object of the derived
category. -/
noncomputable def homologySquare (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (Z : DerivedCategory A) :
    G₂.obj ((DerivedCategory.homologyFunctor B 1).obj (G₁.mapDerivedCategory.obj Z)) ⟶
      G₄.obj ((DerivedCategory.homologyFunctor A' 1).obj (G₃.mapDerivedCategory.obj Z)) :=
  G₂.map ((G₁.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Z) ≫
    σ.hom.app ((DerivedCategory.homologyFunctor A 1).obj Z) ≫
      G₄.map ((G₃.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Z)

/-- The comparison of homology in a square of functors is natural. -/
theorem homologySquare_naturality (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) {Z Z' : DerivedCategory A}
    (f : Z ⟶ Z') :
    G₂.map ((DerivedCategory.homologyFunctor B 1).map (G₁.mapDerivedCategory.map f)) ≫
        homologySquare G₁ G₂ G₃ G₄ σ Z' =
      homologySquare G₁ G₂ G₃ G₄ σ Z ≫
        G₄.map ((DerivedCategory.homologyFunctor A' 1).map (G₃.mapDerivedCategory.map f)) := by
  have h₁ := (G₁.mapDerivedCategoryCompHomologyFunctorIso 1).hom.naturality f
  have h₂ := σ.hom.naturality ((DerivedCategory.homologyFunctor A 1).map f)
  have h₃ := (G₃.mapDerivedCategoryCompHomologyFunctorIso 1).inv.naturality f
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃
  delta homologySquare
  rw [← Category.assoc, ← G₂.map_comp, h₁, G₂.map_comp, Category.assoc, reassoc_of% h₂,
    ← G₄.map_comp, h₃, G₄.map_comp, Category.assoc, Category.assoc]

/-- The comparison of homology in a square of functors is an isomorphism. -/
theorem homologySquare_isIso (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (Z : DerivedCategory A) :
    IsIso (homologySquare G₁ G₂ G₃ G₄ σ Z) := by
  delta homologySquare
  infer_instance

/-- The comparison of the good truncation before and after an exact functor is compatible with the
inclusions of the cycles. -/
theorem goodTruncationArrowMapIso_right_ι {A₁ B₁ : Type*} [Category* A₁] [Category* B₁]
    [HasZeroMorphisms A₁] [HasZeroMorphisms B₁] [HasKernels A₁] [HasCokernels A₁]
    [HasKernels B₁] [HasCokernels B₁] (G : A₁ ⥤ B₁)
    [G.PreservesZeroMorphisms] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (K : CochainComplex A₁ ℤ) :
    (goodTruncationArrowMapIso G K).hom.right ≫
        kernel.ι (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 1 2) =
      G.map (kernel.ι (K.d 1 2)) :=
  (congrArg (· ≫ kernel.ι (G.map (K.d 1 2))) (PreservesKernel.iso_hom G (K.d 1 2))).trans
    (kernelComparison_comp_ι (K.d 1 2) G)

/-- In a square of functors, the comparison of homology takes the class of a cycle of a complex `K`
in the homology of the image of `K` under the first functor to its class in the homology of the
image under the other one. -/
theorem homologySquare_cycleClass (σ : G₁ ⋙ G₂ ≅ G₃ ⋙ G₄) (K : CochainComplex A ℤ)
    {Z : DerivedCategory A} (e : DerivedCategory.Q.obj K ⟶ Z) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    G₂.map (derivedCycleClass ((G₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (G₁.map x)
          (map_cycle_d G₁ K x hx) ≫
        (DerivedCategory.homologyFunctor B 1).map
          (G₁.mapDerivedCategoryFactors.inv.app K ≫ G₁.mapDerivedCategory.map e)) ≫
        homologySquare G₁ G₂ G₃ G₄ σ Z =
      σ.hom.app T ≫
        G₄.map (derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
            (G₃.map x) (map_cycle_d G₃ K x hx) ≫
          (DerivedCategory.homologyFunctor A' 1).map
            (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map e)) := by
  have h₁ := derivedCycleClass_functor_rep G₁ K e x hx
  have h₃ := derivedCycleClass_functor_rep G₃ K e x hx
  have h₂ := σ.hom.naturality
    (derivedCycleClass K x hx ≫ (DerivedCategory.homologyFunctor A 1).map e)
  have h₄ : derivedCycleClass ((G₃.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (G₃.map x) (map_cycle_d G₃ K x hx) ≫
      (DerivedCategory.homologyFunctor A' 1).map
        (G₃.mapDerivedCategoryFactors.inv.app K ≫ G₃.mapDerivedCategory.map e) =
      G₃.map (derivedCycleClass K x hx ≫ (DerivedCategory.homologyFunctor A 1).map e) ≫
        (G₃.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Z := by
    rw [← h₃, Category.assoc, Category.assoc, Iso.hom_inv_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₂
  rw [h₄, G₄.map_comp]
  delta homologySquare
  rw [← Category.assoc, ← G₂.map_comp, Category.assoc, h₁, reassoc_of% h₂]

end HodgeAtoms.Stack
