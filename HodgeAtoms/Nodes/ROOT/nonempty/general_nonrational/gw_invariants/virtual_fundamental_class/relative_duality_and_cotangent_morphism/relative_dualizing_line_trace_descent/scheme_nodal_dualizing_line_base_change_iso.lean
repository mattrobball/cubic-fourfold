module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (PrestableFamily)

namespace HodgeAtoms

universe u

/-- The isomorphism at a Cartesian square in the unique normalized system
of scheme nodal dualizing line base-change isomorphisms. -/
@[blueprint "scheme_nodal_dualizing_line_base_change_iso"]
noncomputable def schemeNodalDualizingLineBaseChangeIso
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'}
    {g : S' ⟶ S} {k : C' ⟶ C}
    (hf : PrestableFamily f) (sq : IsPullback k f' f g) :
    (Scheme.Modules.pullback k).obj
        (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
      @schemeNodalDualizingLine S' S' C' (𝟙 S') f' f' (Category.comp_id f')
        (PrestableFamily.of_isPullback sq) :=
  (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose hf sq

end HodgeAtoms
