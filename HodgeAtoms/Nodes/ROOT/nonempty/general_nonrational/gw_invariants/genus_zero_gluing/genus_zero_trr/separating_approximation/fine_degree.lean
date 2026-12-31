module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.polar_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.exists_fineModuli_iso_hilbertGraphFrameScheme
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

open Pseudofunctor.CoGrothendieck

/-- The degree substack on the slice site carries a positive rank bundle with a universal framed object. -/
theorem stableMap_fineFrames (Y : SmoothProjectiveComplexVariety) (k : ℕ) (β : H₂(Y)) :
    letI := degreeStableMapProperty_isClosed Y k β
    ∃ r : ℕ, 0 < r ∧ HasFineFrames
      (forget (degreeStableMapProperty Y k β).fullsubcategory ⋙ Over.forget S₀) r := by
  obtain ⟨P⟩ := Y.projective.nonempty_presentation
  let N := P.ambientDimension
  let j : Y.over ⟶ (standardProjectiveO1 N).1 :=
    Over.homMk (P.immersion ≫ (standardProjectiveComparison N).inv) (by
      rw [Category.assoc, standardProjectiveComparison_inv_toBase]
      exact P.immersion_toBase)
  have : AlgebraicGeometry.IsClosedImmersion P.immersion := P.isClosedImmersion
  have : AlgebraicGeometry.IsClosedImmersion j.left := inferInstanceAs
    (AlgebraicGeometry.IsClosedImmersion (P.immersion ≫ (standardProjectiveComparison N).inv))
  obtain ⟨d,hd,num⟩ := stableMap_commonPolarizationDegree Y k β N j
  obtain ⟨hH,pol,D,hpol,-⟩ :=
    HilbertGraph.exists_fineModuli_iso_hilbertGraphFrameScheme Y N j k d hd
  obtain ⟨V,-,hV⟩ := stableMap_polarizedFrames Y N j k d hd pol hpol D β num
  exact ⟨3 * d + k - 1, by omega, (hasFineFrames_iff _ _).mpr
    ⟨V, (qrrFrames_iff _ _ _).mp hV⟩⟩

end HodgeAtoms.Stack
