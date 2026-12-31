module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The projective-trace clause of `IsNormalizedSchemeTraceFamily`: for every closed immersion
of a prestable curve over `Spec R` into `Proj (Sym M)`, a trace map is the projective nodal
trace if and only if it equals `tr.trace q`. -/
theorem IsNormalizedSchemeTraceFamily_projective (tr : SchemeNodalTraceFamily.{u})
    (h : IsNormalizedSchemeTraceFamily tr)
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (q : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily q]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = q)
    (τ : (Stacks.Duality.derivedPushforward q).obj
        ((DerivedCategory.singleFunctor C.Modules (-1)).obj
          (schemeNodalDualizingLine (𝟙 _) q q (Category.comp_id q))) ⟶
      Scheme.Modules.derivedStructureSheaf _) :
    IsProjectiveNodalTrace c basis q i hi τ ↔ τ = tr.trace q :=
  h.2.1 c basis q i hi τ

end HodgeAtoms
