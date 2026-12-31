module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.local_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.of_proper_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.ample_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.sheaf
@[expose] public section
open CategoryTheory AlgebraicGeometry
open HodgeAtoms.BihomogeneousHilbert

universe u

/-- The bihomogeneous Hilbert scheme is locally of finite type and quasi-compact over
the base: it is a projective parameter scheme for closed subschemes of fixed
bihomogeneous Hilbert polynomial. -/
@[blueprint "bihomogeneous_hilbert_scheme_finite_type"]
theorem bihomogeneousHilbertScheme_locallyOfFiniteType_and_quasiCompact
    {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ) :
    LocallyOfFiniteType (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom ∧
      QuasiCompact (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom := by
  classical
  let F := (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
  have hsheaf : CategoryTheory.Presheaf.IsSheaf (Scheme.zariskiTopology.over S) F :=
    isSheaf_bihomogeneousHilbertSubfunctor W w L₁ L₂ poly
  have hlocal : ∀ s : S, ∃ (V : S.Opens) (H : Over V.toScheme), s ∈ V ∧
      IsProper H.hom ∧ Nonempty (((Over.map V.ι).op ⋙ F).RepresentableBy H) := by
    intro s
    obtain ⟨V, -, hsV, hAmp⟩ := exists_isAmple_opens W w L₁ L₂ hA s
    obtain ⟨H', hproper', ⟨r'⟩⟩ :=
      bihomogeneousHilbertScheme_local_representable W w L₁ L₂ hA poly V hAmp
    refine ⟨V, H', hsV, hproper', ?_⟩
    exact ⟨r'⟩
  obtain ⟨H, hH, ⟨eH⟩⟩ := exists_isProper_representableBy_of_local F hsheaf hlocal
  exact bihomogeneousHilbertScheme_finite_of_proper_representable W w L₁ L₂ hA poly
    ⟨H, hH, ⟨eH⟩⟩
