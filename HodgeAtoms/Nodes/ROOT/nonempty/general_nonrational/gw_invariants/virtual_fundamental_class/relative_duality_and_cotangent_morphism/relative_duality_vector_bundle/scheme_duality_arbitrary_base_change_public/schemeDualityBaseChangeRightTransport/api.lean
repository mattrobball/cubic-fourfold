module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedPullbackDualComparisonUncurry.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.native_etale_structure_sheaf_pullback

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


/-- The right side of the scheme duality base-change square is the transported dual comparison
of the derived pullback, for the canonical comparison of structure sheaves. -/
theorem schemeDualityBaseChangeRight_eq_dualityTargetTransport
    {S' S : Scheme.{0}} (g : S' ⟶ S)
    {P : DerivedCategory S.Modules} {P' : DerivedCategory S'.Modules}
    (b : L[g].obj P ⟶ P') (hb : IsIso b) (h : schemeDerivedPullbackIsStrong g) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := h.1
    letI : IsIso (Functor.OplaxMonoidal.η L[g]) := h.2
    letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
    schemeDualityBaseChangeRight g b hb h =
      dualityTargetTransport L[g] (@asIso _ _ _ _ b hb)
        (derivedPullbackStructureSheafIso g).hom := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  letI : (L[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ L[g] A B) := h.1
  letI : IsIso (Functor.OplaxMonoidal.η L[g]) := h.2
  letI : (L[g]).Monoidal := Functor.Monoidal.ofOplaxMonoidal L[g]
  letI : IsIso b := hb
  have h1 : schemeDerivedPullbackDualComparison g P h.1 h.2 =
      (L[g].ihomComparison P).app (derivedStructureSheaf S) ≫
        (ihom (L[g].obj P)).map (derivedPullbackStructureSheafIso g).hom := by
    apply uncurry_injective
    rw [schemeDerivedPullbackDualComparison_uncurry g P h.1 h.2, uncurry_natural_right,
      Functor.uncurry_ihomComparison, Category.assoc,
      schemeDerivedPullbackOplax_η_eq_derivedPullbackStructureSheafIso g]
  have h2 : schemeDualityBaseChangeRight g b hb h =
      schemeDerivedPullbackDualComparison g P h.1 h.2 ≫
        (pre (inv b)).app (derivedStructureSheaf S') := rfl
  rw [h2, h1, dualityTargetTransport_def, Category.assoc]
  rfl

end HodgeAtoms
