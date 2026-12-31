module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.embedded_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.proper_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.ample_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.relativelyAmple_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.NormalizedBlowUpRationalSingularity
import Hironaka.Scheme.ProjectiveBundle.Proper

public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Over an affine base in universe zero the chosen bihomogeneous Hilbert scheme of a locally finitely presented Grothendieck-projective morphism with relatively ample product polarization is projective over the base. -/
theorem projectiveBihomogeneousHilbertScheme {S : Scheme.{0}} [IsAffine S] (W : Scheme.{0})
    (w : W ⟶ S) [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : InvertibleSheaf W) (hA : IsSheafRelativelyAmple w (L₁.tensorProduct L₂))
    (poly : MvPolynomial (Fin 2) ℚ) :
    IsProjectiveMorphism (bihomogeneousHilbertScheme W w L₁ L₂ hA poly).hom := by
  have hw : IsProper w := IsGrothendieckProjective.isProper w
  let L := L₁.tensorProduct L₂
  have : Stacks.Ample.IsInvertibleModule W L.obj :=
    BlowupCoefficientRings.invertibleSheafStacksIsInvertible L
  have hL := (LineBundleClass.isRelativelyAmple_iff_isAmple w _).mp
    (isRelativelyAmple_of_isSheafRelativelyAmple w hw L hA)
  obtain ⟨n, d, -, i, hi, he, ⟨e⟩⟩ :=
    exists_closedImmersion_projectiveSpaceOver_of_isAmple' w L (stacksIsAmple_of_tauCetiIsAmple' L hL)
  let F := (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
  letI : F.IsRepresentable := bihomogeneousHilbertRepresentable W w L₁ L₂ hA poly
  obtain ⟨H, hH, ⟨R⟩⟩ := bihomogeneousHilbert_exists_isProper_representableBy W w L₁ L₂ hA poly
  have : IsProper F.reprX.hom := BihomogeneousHilbert.isProper_reprX_of_isProper_representableBy F R hH
  exact projectiveBihomogeneousHilbert w i he L₁ L₂ d e poly F.reprX F.representableBy

/-- Over an affine base in universe zero the chosen bihomogeneous Hilbert scheme of a locally finitely presented Grothendieck-projective morphism with relatively ample product polarization carries an ample invertible module. -/
theorem ampleBihomogeneousHilbertScheme {S : Scheme.{0}} [IsAffine S] (W : Scheme.{0})
    (w : W ⟶ S) [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : InvertibleSheaf W) (hA : IsSheafRelativelyAmple w (L₁.tensorProduct L₂))
    (poly : MvPolynomial (Fin 2) ℚ) :
    let H := bihomogeneousHilbertScheme W w L₁ L₂ hA poly
    ∃ (L : H.left.Modules) (hL : Stacks.Ample.IsInvertibleModule H.left L),
      letI := hL; Stacks.Ample.IsAmple H.left L :=
  exists_isAmple_of_isProjectiveMorphism _ _ (Stacks.Ample.isAmple_unitModule_of_isAffine S)
    (projectiveBihomogeneousHilbertScheme W w L₁ L₂ hA poly)

end HodgeAtoms
