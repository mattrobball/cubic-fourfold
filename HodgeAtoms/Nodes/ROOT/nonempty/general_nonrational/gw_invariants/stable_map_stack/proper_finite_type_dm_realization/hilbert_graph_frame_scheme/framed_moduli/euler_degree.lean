module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberDegree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- On a proper scheme of Krull dimension at most one over a field, the Euler-characteristic
degree of a tensor product of invertible sheaves is the sum of the degrees. -/
theorem eulerDegree_tensorProduct_of_dim_le_one {K : Type 0} [Field K] {X : Scheme.{0}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (L M : InvertibleSheaf X) :
    InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct L M) =
      InvertibleSheaf.eulerDegree K L + InvertibleSheaf.eulerDegree K M := by
  have h := @eulerCharBelow_tensor_add_of_dim_le_one K inferInstance X inferInstance
    inferInstance inferInstance hdim L M
  rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def,
    InvertibleSheaf.eulerDegree_def]
  omega

/-- On a proper scheme of Krull dimension at most one over a field, the Euler-characteristic
degree of the dual of an invertible sheaf is minus its degree. -/
theorem eulerDegree_dual_of_dim_le_one {K : Type 0} [Field K] {X : Scheme.{0}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X) :
    InvertibleSheaf.eulerDegree K (InvertibleSheaf.dual L) =
      - InvertibleSheaf.eulerDegree K L := by
  have h1 := @eulerCharBelow_tensor_add_of_dim_le_one K inferInstance X inferInstance
    inferInstance inferInstance hdim L (InvertibleSheaf.dual L)
  have h3 : Scheme.Modules.eulerCharBelow K X
      (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual L)).obj 2 =
      Scheme.Modules.eulerCharBelow K X (InvertibleSheaf.trivial X).obj 2 :=
    Scheme.Modules.eulerCharBelow_congr K
      ((ObjectProperty.ι _).mapIso (InvertibleSheaf.tensorDualIso L)) 2
  rw [h3] at h1
  rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def]
  omega

end HodgeAtoms.HilbertGraph
