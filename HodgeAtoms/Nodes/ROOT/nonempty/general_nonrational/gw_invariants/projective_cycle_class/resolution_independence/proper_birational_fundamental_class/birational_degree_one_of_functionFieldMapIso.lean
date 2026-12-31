module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- For a dominant morphism, an isomorphism of the function field map has extension degree one. -/
@[blueprint "HodgeAtoms.birational_degree_one_of_functionFieldMapIso"]
theorem birational_degree_one_of_functionFieldMapIso
    (C : Type u) [CommRing C] {A B : Scheme.{u}}
    [A.Over (Spec (.of C))] [B.Over (Spec (.of C))]
    [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B)
    [g.IsOver (Spec (.of C))] [IsDominant g]
    (hmap : IsIso (Scheme.Hom.functionFieldMap g)) :
    finiteFunctionFieldExtensionAlongMorphism C g = some 1 := by
  classical
  let al : Algebra B.functionField A.functionField :=
    (g.functionFieldAlgHom C).toRingHom.toAlgebra
  -- rank one, using the ring equivalence
  have hrank : Module.finrank B.functionField A.functionField = 1 := by
    rw [finrank_eq_one_iff_of_ne_zero' (K := B.functionField) (V := A.functionField)
      (1 : A.functionField) one_ne_zero]
    intro w
    refine ⟨g.functionFieldEquiv.symm w, ?_⟩
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    have h1 : (g.functionFieldAlgHom C).toRingHom = (g.functionFieldEquiv : B.functionField →+* A.functionField) := by
      ext a
      show (g.functionFieldAlgHom C) a = (g.functionFieldEquiv : B.functionField → A.functionField) a
      rw [Scheme.Hom.functionFieldAlgHom_apply, Scheme.Hom.functionFieldEquiv_apply]
    rw [h1, mul_one]
    exact g.functionFieldEquiv.apply_symm_apply w
  have hfin : Module.Finite B.functionField A.functionField :=
    Module.finite_of_finrank_pos (hrank ▸ Nat.one_pos)
  rw [finiteFunctionFieldExtensionAlongMorphism]
  split
  · rw [hrank]
  · exact absurd hfin ‹_›

end HodgeAtoms
