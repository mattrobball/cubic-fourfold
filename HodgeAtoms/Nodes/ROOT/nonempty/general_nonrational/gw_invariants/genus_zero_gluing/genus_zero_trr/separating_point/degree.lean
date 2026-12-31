module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_degree_locus_cover

public section
open CategoryTheory Opposite AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- **Every stable map over a point has a class.** A stable map to `Y` over an affine scheme with one point has
some class `δ`. -/
theorem exists_degree_of_stable (Y : SmoothProjectiveComplexVariety) (n : ℕ) (T : Over (Spec (.of ℂ)))
    [Subsingleton T.left] [Nonempty T.left] [IsAffine T.left]
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op T⟩)
    (h : (stableMapObjectProperty Y.structureMap n).prop ⟨op T⟩ ξ) :
    ∃ δ, (degreeStableMapProperty Y n δ).prop ⟨op T⟩ ξ := by
  have : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨p⟩ := ‹Nonempty T.left›
  let W : T.left.Opens := ⊤
  have hW : IsAffineOpen W := isAffineOpen_top _
  let U := Over.mk (W.ι ≫ T.hom)
  let i : U ⟶ T := Over.homMk W.ι rfl
  obtain ⟨m⟩ := (arbitraryBaseDescent Y.scheme Y.structureMap n T ξ 0 U i).1 hW
  have := m.finiteType.1
  have := m.finiteType.2
  obtain ⟨γ, hγ⟩ := finiteTypeHomologicalDegreeOpen_cover Y.scheme Y.structureMap n m.T m.eta
    (m.phi.left ⟨p, trivial⟩)
  refine ⟨γ, degreeStableMapProperty_intro ?_ h⟩
  change markedMapDescendedDegreeOpen Y.structureMap n T ξ γ = ⊤
  rw [markedMapDescendedDegreeOpen_def]
  refine top_le_iff.1 fun x _ => ?_
  obtain rfl := Subsingleton.elim x p
  refine TopologicalSpace.Opens.mem_iSup.mpr ⟨W, TopologicalSpace.Opens.mem_iSup.mpr ⟨hW,
    TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩⟩⟩
  exact ⟨⟨x, trivial⟩, hγ, rfl⟩

end HodgeAtoms
