module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact.finite_scheme_base_change_quasi_compact
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of groupoid-valued stack pseudofunctors whose scheme base changes are finite is
quasi-compact as a representable morphism. -/
@[blueprint "normalization_morphism_proper.finite_quasi_compact.finite_base_changes_quasi_compact"]
theorem isRepresentable_finite_isQuasiCompactStackHom {F G : SchPseudofunctor.{u}}
    (f : F.StrongTrans G)
    (hf : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      f) :
    dmFiniteTypeProperStacks.IsQuasiCompactStackHom f := by
  change IsRepresentableWith IsQuasiCompactHom f
  rcases hf with ⟨hF, hG, hbase⟩
  refine ⟨hF, hG, ?_⟩
  intro T t
  rcases hbase T t with ⟨R, hR⟩
  refine ⟨R, ?_⟩
  intro V hV s
  have hqc := finiteSchemeBaseChange_quasiCompact R.toBase hR
  exact hqc V hV s

end HodgeAtoms.Stack
