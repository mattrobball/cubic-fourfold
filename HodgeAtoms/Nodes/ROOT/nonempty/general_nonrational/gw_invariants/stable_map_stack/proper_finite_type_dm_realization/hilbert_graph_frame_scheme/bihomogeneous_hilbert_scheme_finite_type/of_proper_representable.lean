module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.proper_transport

public section
open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The finiteness statement for the bihomogeneous Hilbert scheme is a consequence of a
proper representative: if the bihomogeneous Hilbert functor is represented by a scheme
proper over the base, then the chosen representing object `bihomogeneousHilbertScheme` is
proper, hence locally of finite type and quasi-compact, over the base. -/
theorem bihomogeneousHilbertScheme_finite_of_proper_representable
    {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ)
    (h : ∃ H : Over S, IsProper H.hom ∧
      Nonempty ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.RepresentableBy H)) :
    LocallyOfFiniteType (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom ∧
      QuasiCompact (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom := by
  obtain ⟨H, hH, ⟨e⟩⟩ := h
  have h1 : IsProper (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom := by
    letI : ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor).IsRepresentable :=
      bihomogeneousHilbertRepresentable W w L₁ L₂ hA poly
    change IsProper ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.reprX).hom
    exact isProper_reprX_of_isProper_representableBy _ e hH
  exact locallyOfFiniteType_and_quasiCompact_of_isProper h1

end HodgeAtoms.BihomogeneousHilbert
