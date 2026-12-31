module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_homology_comparison

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v

/-- Test a comparison whose formula on complexes uses the exact functor
factorizations and a cochain isomorphism, allowing a larger source localization. -/
theorem isIso_of_cochain_factorization
    {𝒜 ℬ 𝒞 : Type (u + 2)} [Category.{u + 1} 𝒜] [Category.{u + 1} ℬ] [Category.{u + 1} 𝒞]
    [Abelian 𝒜] [Abelian ℬ] [Abelian 𝒞]
    [HasDerivedCategory.{v} 𝒜] [HasDerivedCategory.{u + 1} ℬ] [HasDerivedCategory.{u + 1} 𝒞]
    (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (H : 𝒜 ⥤ 𝒞) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (L : ℬ ⥤ 𝒞) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (Ld : DerivedCategory ℬ ⥤ DerivedCategory 𝒞)
    (d : DerivedCategory.Q ⋙ Ld ⟶
      L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) [IsIso d]
    (η : F ⋙ L ⟶ H)
    (lift : F.mapDerivedCategory ⋙ Ld ⟶ H.mapDerivedCategory)
    (hα : ∀ K : CochainComplex 𝒜 ℤ,
      lift.app (DerivedCategory.Q.obj K) =
        Ld.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        d.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map
          (((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ L)) (ComplexShape.up ℤ)).hom ≫
            η.mapHomologicalComplex (ComplexShape.up ℤ)).app K) ≫
        H.mapDerivedCategoryFactors.inv.app K)
    (E : DerivedCategory 𝒜)
    (hE : ∀ n : ℤ, IsIso (η.app ((DerivedCategory.homologyFunctor 𝒜 n).obj E))) :
    IsIso (lift.app E) := by
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  have hi := isIso_localized_comparison_of_homology η K e hE
  refine (lift.isIso_app_iff_of_iso e).mp ?_
  rw [hα K, NatTrans.comp_app, Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
