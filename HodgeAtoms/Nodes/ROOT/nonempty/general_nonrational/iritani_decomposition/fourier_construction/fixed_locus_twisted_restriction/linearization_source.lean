module

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

attribute [local irreducible] dmCotangentTorusLinearization RelativeDmCotangentDescent dmStackDerivedPullback
set_option cleanup.letToHave false in
/-- The action on the cotangent object is intertwined by the canonical
comparison of source presentations. Both squares use the same product atlas. -/
theorem bigJFixed_linearization_source (A' : RelativeDmCotangentPresentation f)
    (hFlat : Flat G.hom) :
    let j := dmCotangentIdentitySquareIso hX hY f A A'
    let P := dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX
    let D := dmStackDerivedPullback actX.smul hX hGX
    (dmCotangentTorusLinearization (X := X) (Y := Y) m hX hY hGX hGY A B hFlat).hom ≫ D.map j.hom =
      P.map j.hom ≫ (dmCotangentTorusLinearization (X := X) (Y := Y) m hX hY hGX hGY A' B hFlat).hom := by
  intro j P D
  let c := (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
    actX.smul actY.smul (eqToIso m.smul_hom) A' B).val
  have hc : IsIso c := (dmCotangentActionSquareIsos (X := X) (Y := Y) m hX hY hGX hGY A' B hFlat).2
  have hp := dmCotangentComparisonChangeSource hX hGX hY hGY
    (groupSchemeActionProjectionPseudofunctor G X) (groupSchemeActionProjectionPseudofunctor G Y)
    (eqToIso m.onProduct_snd.symm) A A' B
  have hd := dmCotangentComparisonChangeSource hX hGX hY hGY
    actX.smul actY.smul (eqToIso m.smul_hom) A A' B
  apply (cancel_mono c).mp
  rw [Category.assoc, Category.assoc, hd,
    dmCotangentTorusLinearization_hom_comp, dmCotangentTorusLinearization_hom_comp, hp]

end HodgeAtoms.Stack
