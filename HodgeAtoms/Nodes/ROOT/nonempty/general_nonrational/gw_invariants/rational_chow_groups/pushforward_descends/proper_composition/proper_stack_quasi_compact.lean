module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A proper strong transformation is representable by algebraic spaces with quasi-compact
projections. -/
@[blueprint "proper_stack_quasi_compact"]
theorem properStack_quasiCompact {A B : SchPseudofunctor.{u}} (f : A.StrongTrans B)
    (hf : IsProperStack f) : IsRepresentableWith IsQuasiCompactHom f := by
  have hf' : IsRepresentableWith IsProperHom f := hf
  refine ⟨hf'.1, hf'.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hf'.2.2 T t
  exact ⟨R, hR.2.1.1⟩

end HodgeAtoms.Stack
