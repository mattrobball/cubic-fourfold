module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A bicategorical equivalence transports representability of the atlas map. -/
@[blueprint "smooth_atlas_equiv_transport"]
theorem smoothAtlas_equiv_transport {F G : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence F G) (A : SmoothAtlas F) :
    IsRepresentableWith (HoldsViaSome @Smooth) (A.map ≫ e.hom) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (A.map ≫ e.hom) := by
  have hTransport := representability_for_artin_clauses_transport e A.U A.map
  exact ⟨hTransport.2.1.1 A.isSmooth, hTransport.2.2.1 A.isSurjective⟩

end HodgeAtoms.Stack
