module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable
@[expose] public section
open CategoryTheory AlgebraicGeometry

universe u

/-- The scheme over the base representing flat, locally finitely presented closed subschemes with the specified geometric fiber bihomogeneous Hilbert polynomial, when the tensor product of the two invertible sheaves is relatively ample. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme"]
noncomputable def bihomogeneousHilbertScheme
    {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ) : Over S := by
  letI := private_decl% (bihomogeneousHilbertRepresentable W w L₁ L₂ hA poly)
  exact (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.reprX
