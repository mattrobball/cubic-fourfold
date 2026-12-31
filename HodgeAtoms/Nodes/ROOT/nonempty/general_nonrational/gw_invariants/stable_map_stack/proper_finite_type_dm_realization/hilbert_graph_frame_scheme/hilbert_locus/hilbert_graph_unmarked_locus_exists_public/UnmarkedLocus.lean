module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.CategoryTheory.Comma.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph






/-- A locally closed representative of the graph, nodality, genus-zero and frame conditions
over an arbitrary base. For every test scheme over `S`, factorization through `inclusion`
is equivalent to the pulled-back graph being closed, the family being at worst nodal of
relative dimension one and having genus zero, and the canonical twist comparison for `L`
being an isomorphism. -/
structure UnmarkedLocus {B Q X S : Scheme.{0}} (π : X ⟶ S) (p : X ⟶ Q)
    (qB : Q ⟶ B) (L : InvertibleSheaf Q) (s : S ⟶ B) (hp : p ≫ qB = π ≫ s) where
  space : Scheme.{0}
  inclusion : space ⟶ S
  isImmersion : IsImmersion inclusion
  locallyOfFinitePresentation : LocallyOfFinitePresentation (pullback.snd π inclusion)
  factors_iff (T : Scheme.{0}) (a : T ⟶ S) :
    (∃ b : T ⟶ space, b ≫ inclusion = a) ↔
      isFramedNodalPullback qB L π p s hp a



end HodgeAtoms.HilbertGraph
