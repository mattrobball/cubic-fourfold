module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v w

/-- A comparison between exact functors induces an isomorphism after localization
of a complex if it is invertible on the homology of an isomorphic derived object. -/
theorem isIso_localized_comparison_of_homology
    {A B : Type (u + 2)} [Category.{u + 1} A] [Category.{u + 1} B]
    [Abelian A] [Abelian B] [HasDerivedCategory.{v} A] [HasDerivedCategory.{w} B]
    {F H : A ⥤ B} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (η : F ⟶ H) (K : CochainComplex A ℤ) {E : DerivedCategory A}
    (e : DerivedCategory.Q.obj K ≅ E)
    (h : ∀ i, IsIso (η.app ((DerivedCategory.homologyFunctor A i).obj E))) :
    IsIso (DerivedCategory.Q.map ((η.mapHomologicalComplex (ComplexShape.up ℤ)).app K)) := by
  rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ i).2 ?_⟩
  let a := (DerivedCategory.homologyFunctor A i).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors A i).app K
  have hi : IsIso (η.app (K.sc i).homology) := (η.isIso_app_iff_of_iso a).mp (h i)
  rw [show HomologicalComplex.homologyMap
        ((η.mapHomologicalComplex (ComplexShape.up ℤ)).app K) i =
      ShortComplex.homologyMap ((K.sc i).mapNatTrans η) from rfl,
    ShortComplex.homologyMap_mapNatTrans]
  infer_instance

end HodgeAtoms.Stack
