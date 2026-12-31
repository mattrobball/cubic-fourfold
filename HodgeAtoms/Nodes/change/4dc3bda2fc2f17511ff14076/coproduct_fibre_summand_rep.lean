module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The representative over the coproduct obtained from a summand representative:
postcompose the first morphism with the coproduct inclusion, and transport the isomorphism
along the compatibility isomorphism between the glued transformation restricted to the
summand and the summand transformation. -/
@[blueprint "coproduct_fibre_summand_rep"]
noncomputable def coproductFibreSummandRep {X : StackInGroupoids.{u}} {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u})
    {i : I} (qᵢ : (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (η : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) qᵢ)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep qᵢ t b) :
    coproductFibreRep qσ t b :=
  ⟨r.1 ≫ Limits.Sigma.ι U i, r.2.1,
    (eqToIso (congrArg ((qσ.app ⟨b⟩).toFunctor.obj)
      (schemeStackMap_app_obj_point (Limits.Sigma.ι U i) r.1))).symm ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app _ ≪≫ r.2.2⟩

end HodgeAtoms.Stack
