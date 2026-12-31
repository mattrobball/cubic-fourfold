/-
Copyright (c) 2026 The Hodge-atoms contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField

@[expose] public section

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension.open_dimension_invariance"]
theorem open_dimension_invariance
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))]
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    ∃ d : ℕ, topologicalKrullDim X = d ∧ topologicalKrullDim U = d := by
  have hUdim : topologicalKrullDim U = topologicalKrullDim X := by
    have hdim := TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
      (X ↘ Spec (.of k)) (IrreducibleSpace.isIrreducible_univ X) isClosed_univ U.isOpen
      ⟨hU.choose, Set.mem_univ _, hU.choose_spec⟩
    rw [Set.univ_inter] at hdim
    exact hdim.trans ((Homeomorph.Set.univ X).symm.isHomeomorph.topologicalKrullDim_eq).symm
  refine ⟨(Algebra.trdeg k X.functionField).toNat, ?_, ?_⟩
  · exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k
  · exact hUdim.trans
      (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k)
