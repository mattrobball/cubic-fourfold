module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Homology commutes with the derived functor of an exact functor
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v u' v'

attribute [local instance] HasDerivedCategory.standard

/-- An additive exact functor commutes with homology on derived categories. -/
@[blueprint "def.stack_layer.users.relative_duality.child2.homology_commute"]
theorem homology_mapDerivedCategory
    {C : Type u} [Category.{v, u} C] [Abelian C] [HasDerivedCategory C]
    {D : Type u'} [Category.{v', u'} D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] (n : ℤ) :
    ∃ e : F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ≅
        DerivedCategory.homologyFunctor C n ⋙ F,
      ∀ K : CochainComplex C ℤ, e.hom.app (DerivedCategory.Q.obj K) =
        (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryFactors.hom.app K) ≫
          (DerivedCategory.homologyFunctorFactors D n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
          ((K.sc n).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app K) := by
  refine ⟨(Functor.mapDerivedCategoryCompHomologyFunctorIso F) n, ?_⟩
  intro K
  exact F.mapDerivedCategoryCompHomologyFunctorIso_hom_app_Q_obj n K

end HodgeAtoms.Stack
