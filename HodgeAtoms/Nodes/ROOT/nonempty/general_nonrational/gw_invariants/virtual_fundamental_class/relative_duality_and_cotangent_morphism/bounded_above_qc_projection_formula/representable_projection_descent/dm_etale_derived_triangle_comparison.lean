module
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w

namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false


/-- The derived comparison for a specified invertible 2-cell from a composite
of stack maps to a third map. -/
@[blueprint "dm_etale_derived_triangle_comparison"]
def dmEtaleDerivedTriangleComparison
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T X)
    (k : StackInGroupoids.Hom T S)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := T.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (g.vcomp f) k)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :=
  let comp := dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose
  (comp hS hX hT f g).symm ≪≫ dmEtaleDerivedTwoMorphism hS hT a

end HodgeAtoms.Stack
