module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Uncurrying the pullback-of-dual comparison over the pulled-back perfect object gives the
lax tensor comparison, the pullback of the internal-Hom evaluation, and the structure-sheaf
comparison. -/
theorem schemeDerivedPullbackDualComparison_uncurry
    {S S' : Scheme.{0}} (g : S' ⟶ S) (P : DerivedCategory S.Modules) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    ∀ (h1 : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B))
      (h2 : IsIso (Functor.OplaxMonoidal.η L[g])),
    letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
    MonoidalClosed.uncurry (schemeDerivedPullbackDualComparison g P h1 h2) =
      Functor.LaxMonoidal.μ L[g] P ((ihom P).obj (derivedStructureSheaf S)) ≫
        L[g].map ((ihom.ev P).app (derivedStructureSheaf S)) ≫
        (L[g].map (schemeDerivedTensorUnitIso S).inv ≫ Functor.OplaxMonoidal.η L[g] ≫
          (schemeDerivedTensorUnitIso S').hom) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  intro h1 h2
  letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
  have hdc : schemeDerivedPullbackDualComparison g P h1 h2 =
      L[g].map ((ihom P).map (schemeDerivedTensorUnitIso S).inv) ≫
        monoidalInternalDualComparison L[g] P ≫
          (ihom (L[g].obj P)).map (schemeDerivedTensorUnitIso S').hom := rfl
  rw [hdc]
  rw [monoidalInternalDualComparison_eq]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [MonoidalClosed.uncurry_natural_left]
  rw [MonoidalClosed.uncurry_natural_left]
  rw [MonoidalClosed.uncurry_ihom_map]
  rw [Functor.ihomComparison_ev_assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc]
  slice_lhs 2 3 => rw [← Functor.map_comp]
  slice_lhs 2 3 => rw [ihom.ev_naturality]
  rw [Functor.map_comp]
  simp only [Category.assoc]

end HodgeAtoms
