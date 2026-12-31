module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.general_laws
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.triple_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# The cocycle and unit equations of the linearization of the relative cotangent complex
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

/-- Pasting a commutative square with two factorisations of its horizontal maps. -/
private theorem outer_eq {P Q R P' Q' R' : StackInGroupoids.{u}}
    {d : StackInGroupoids.Hom P Q} {g : StackInGroupoids.Hom Q R} {s : StackInGroupoids.Hom P R}
    {d' : StackInGroupoids.Hom P' Q'} {g' : StackInGroupoids.Hom Q' R'}
    {s' : StackInGroupoids.Hom P' R'} {k : StackInGroupoids.Hom P P'}
    {n : StackInGroupoids.Hom Q Q'} {f : StackInGroupoids.Hom R R'}
    (h : Pseudofunctor.StrongTrans.vcomp d g = s) (h' : Pseudofunctor.StrongTrans.vcomp d' g' = s')
    (e : Pseudofunctor.StrongTrans.vcomp d n = Pseudofunctor.StrongTrans.vcomp k d')
    (e' : Pseudofunctor.StrongTrans.vcomp n g' = Pseudofunctor.StrongTrans.vcomp g f) :
    Pseudofunctor.StrongTrans.vcomp s f = Pseudofunctor.StrongTrans.vcomp k s' := by
  subst h h'
  have a (T U V W : StackInGroupoids.{u}) (x : StackInGroupoids.Hom T U)
      (y : StackInGroupoids.Hom U V) (z : StackInGroupoids.Hom V W) :
      Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp x y) z =
        Pseudofunctor.StrongTrans.vcomp x (Pseudofunctor.StrongTrans.vcomp y z) :=
    Category.assoc (obj := StackInGroupoids.{u}) x y z
  exact (a _ _ _ _ d g f).trans ((congrArg (Pseudofunctor.StrongTrans.vcomp d) e'.symm).trans
    ((a _ _ _ _ d n g').symm.trans
      ((congrArg (fun q : StackInGroupoids.Hom P Q' => Pseudofunctor.StrongTrans.vcomp q g')
        e).trans (a _ _ _ _ k d' g'))))

/-- The linearization of the relative cotangent complex satisfies the cocycle equation. -/
@[blueprint "dm_cotangent_torus_linearization_cocycle"]
theorem dmCotangentTorusLinearization_cocycle (hFlat : Flat G.hom)
    (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase)) :
    (dmStackDerivedPullback actX.mulWhisker hGX hTriple).mapIso
        (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat) =
      dmDerivedCocycleIso hX hGX hTriple (smallEtaleHasDerivedCategory _)
        (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
        (actX.mulWhisker_snd.trans actX.faceDrop_snd.symm)
        (equivariantLinearization_hbq S G actX).symm actX.mul_smul.symm
        (A.cotangentObject hX hY) (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat) := by
  have hTY : IsAlgebraicStack (tripDom (G := G) Y.toBase) := tripDom_isAlgebraicStack Y hY
  refine m.exists_tripleMap.elim fun k hk => ?_
  refine hTY.nonempty_smoothAtlas.elim fun a => ?_
  have E := outer_eq actX.mulWhisker_snd actY.mulWhisker_snd hk.1 m.onProduct_snd
  exact relativeDmCotangentDescent_cocycle hX hGX hTriple hY hGY hTY
    m.onProduct_snd.symm m.smul_hom hk.2.2.1 hk.1 hk.2.1
    (actX.mulWhisker_snd.trans actX.faceDrop_snd.symm)
    (actY.mulWhisker_snd.trans actY.faceDrop_snd.symm)
    (equivariantLinearization_hbq S G actX).symm (equivariantLinearization_hbq S G actY).symm
    actX.mul_smul.symm actY.mul_smul.symm A B
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := k) hTriple hTY a)
    (isIso_relativeDmCotangentDescent_comp hX hGX hTriple hY hGY hTY m.onProduct_snd.symm hk.1 E
      actX.mulWhisker_snd actY.mulWhisker_snd A B _
      (isIso_cotangentDescent_tripleProjection m.overBase hFlat hX hY hTriple hTY hk.2.2.2.2 E
        A _))
    (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat)
    (dmCotangentTorusLinearization_hom_comp m hX hY hGX hGY A B hFlat)

/-- The linearization of the relative cotangent complex satisfies the unit equation. -/
@[blueprint "dm_cotangent_torus_linearization_unit"]
theorem dmCotangentTorusLinearization_unit (hFlat : Flat G.hom) :
    (dmStackDerivedPullback actX.unitMap hGX hX).mapIso
        (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat) =
      dmDerivedUnitIso hX hGX (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)
        actX.unitMap_snd actX.one_smul (A.cotangentObject hX hY) :=
  relativeDmCotangentDescent_unit hX hGX hY hGY m.onProduct_snd.symm m.smul_hom
    m.unitMap_onProduct actX.unitMap_snd actY.unitMap_snd actX.one_smul actY.one_smul
    ((Category.id_comp (obj := StackInGroupoids.{u}) f).trans
      (Category.comp_id (obj := StackInGroupoids.{u}) f).symm) A B
    (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat)
    (dmCotangentTorusLinearization_hom_comp m hX hY hGX hGY A B hFlat)

end HodgeAtoms
