module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "single[" X "," n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n


/-- The coefficient comparison is the shifted tensor comparison followed by the transposed
evaluation of the single complexes. -/
theorem schemeTraceCoefficientComparison_eq_curry {C : Scheme.{0}} (V ω : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) (hω : Scheme.Modules.isFiniteLocallyFree C ω)
    (hD : _root_.Flat C.sheaf (SheafOfModules.dual V)) :
    letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
    letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
    schemeTraceCoefficientComparison V ω hV hω =
      (((DerivedCategory.singleFunctors C.Modules).shiftIso (1 : ℤ) (-1) 0
          (by decide)).hom.app (SheafOfModules.dual V ⊗ ω) ≫
        (schemeDerivedSingleTensorIso C (SheafOfModules.dual V) ω (-1) hD
          (schemeFiniteLocallyFree_flat C ω hω)).inv) ≫
        (curry ((schemeDerivedSingleTensorIso C V (SheafOfModules.dual V) 0
            (schemeFiniteLocallyFree_flat C V hV) hD).hom ≫
          (single[C, 0]).map ((ihom.ev V).app (𝟙_ C.Modules)) ≫
            (schemeDerivedTensorUnitIso C).inv) ⊗ₘ 𝟙 ((single[C, -1]).obj ω)) := by
  rw [Category.assoc]
  rfl

end HodgeAtoms
