module

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

attribute [local irreducible] RelativeDmCotangentDescent dmStackDerivedPullback

/-- An action is determined by its two cotangent comparisons, even
if the product morphism and the base action are presented differently. -/
theorem bigJFixed_linearization_calculation {X Y U V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsAlgebraicStack Y)
    (hU : IsDeligneMumford U) (hV : IsAlgebraicStack V)
    (f : StackInGroupoids.Hom X Y) (p a : StackInGroupoids.Hom U X)
    (q b b' : StackInGroupoids.Hom V Y) (g g' : StackInGroupoids.Hom U V)
    (hb : b = b') (hg : g = g')
    (ep : g.vcomp q = p.vcomp f) (ea : a.vcomp f = g.vcomp b)
    (ep' : g'.vcomp q = p.vcomp f) (ea' : a.vcomp f = g'.vcomp b')
    (A : RelativeDmCotangentPresentation f)
    (B : RelativeDmCotangentPresentation g) (B' : RelativeDmCotangentPresentation g')
    (L L' : (dmStackDerivedPullback p hX hU).obj (A.cotangentObject hX hY) ⟶
      (dmStackDerivedPullback a hX hU).obj (A.cotangentObject hX hY))
    (hl : L ≫ (RelativeDmCotangentDescent hX hU hY hV f g a b (eqToIso ea) A B).val =
      (RelativeDmCotangentDescent hX hU hY hV f g p q (eqToIso ep.symm) A B).val)
    (hl' : L' ≫ (RelativeDmCotangentDescent hX hU hY hV f g' a b' (eqToIso ea') A B').val =
      (RelativeDmCotangentDescent hX hU hY hV f g' p q (eqToIso ep'.symm) A B').val)
    (hi : IsIso (RelativeDmCotangentDescent hX hU hY hV f g' a b' (eqToIso ea') A B').val) :
    L = L' := by
  subst b' g'
  have hp := dmCotangentComparisonChangeTarget hX hU hY hV p q (eqToIso ep.symm) A B B'
  have ha := dmCotangentComparisonChangeTarget hX hU hY hV a b (eqToIso ea) A B B'
  apply (cancel_mono (RelativeDmCotangentDescent hX hU hY hV f g a b (eqToIso ea) A B').val).mp
  rw [hl', ← hp, ← ha, ← Category.assoc, hl]

end HodgeAtoms.Stack
