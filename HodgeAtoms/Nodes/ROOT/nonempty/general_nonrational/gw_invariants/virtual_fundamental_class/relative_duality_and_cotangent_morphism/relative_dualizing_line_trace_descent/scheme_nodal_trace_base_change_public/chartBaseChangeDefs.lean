module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

/-- For a commutative square `k' ≫ g' = q ≫ k` and an isomorphism `ν : g'^* M ≅ M'`, the pullback
of `M'` along `k'` is the pullback of `M` along `q ≫ k`. -/
noncomputable def pullbackSquareTransport {V' V C' C : Scheme.{u}} {k' : V' ⟶ C'} {g' : C' ⟶ C}
    {q : V' ⟶ V} {k : V ⟶ C} (e : k' ≫ g' = q ≫ k) {M : C.Modules} {M' : C'.Modules}
    (ν : (pullback g').obj M ≅ M') :
    (pullback k').obj M' ≅ (pullback (q ≫ k)).obj M :=
  (pullback k').mapIso ν.symm ≪≫ (Scheme.Modules.pullbackComp k' g').app M ≪≫
    (Scheme.Modules.pullbackCongr e).app M

/-- An isomorphism from the pullback of the conormal sheaf of a closed immersion `i` to the conormal
sheaf of its base change `i'` is the base change comparison if it is the restriction to the curve
of the comparison of the ideal sheaves. -/
def IsConormalBaseChange {C P C' P' : Scheme.{u}} {i : C ⟶ P} [IsClosedImmersion i]
    {i' : C' ⟶ P'} [IsClosedImmersion i'] {h : P' ⟶ P} {g' : C' ⟶ C} (w : g' ≫ i = i' ≫ h)
    (N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj) : Prop :=
  ∃ μ : (pullback h).obj i.ker.sheaf ⟶ i'.ker.sheaf,
    μ ≫ i'.ker.sheafι = (pullback h).map i.ker.sheafι ≫
      (Scheme.Modules.pullbackObjUnitIso h).hom ∧
    (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
        (Scheme.Modules.pullbackComp g' i).hom.app _ ≫ (Scheme.Modules.pullbackCongr w).hom.app _ ≫
          (Scheme.Modules.pullbackComp i' h).inv.app _ ≫ (pullback i').map μ =
      N.hom ≫ i'.conormalObjIsoPullbackKer.hom

/-- An `IsConormalBaseChange` is given by its two clauses: the ideal-sheaf comparison whose
inclusion is the pulled-back inclusion, and the composite formula for the conormal comparison. -/
theorem IsConormalBaseChange.of_clauses {C P C' P' : Scheme.{u}} {i : C ⟶ P} [IsClosedImmersion i]
    {i' : C' ⟶ P'} [IsClosedImmersion i'] {h : P' ⟶ P} {g' : C' ⟶ C} {w : g' ≫ i = i' ≫ h}
    {N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj}
    (μ : (pullback h).obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (h1 : μ ≫ i'.ker.sheafι = (pullback h).map i.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso h).hom)
    (h2 : (pullback g').map i.conormalObjIsoPullbackKer.hom ≫
        (Scheme.Modules.pullbackComp g' i).hom.app _ ≫ (Scheme.Modules.pullbackCongr w).hom.app _ ≫
          (Scheme.Modules.pullbackComp i' h).inv.app _ ≫ (pullback i').map μ =
      N.hom ≫ i'.conormalObjIsoPullbackKer.hom) :
    IsConormalBaseChange w N :=
  ⟨μ, h1, h2⟩

end HodgeAtoms
