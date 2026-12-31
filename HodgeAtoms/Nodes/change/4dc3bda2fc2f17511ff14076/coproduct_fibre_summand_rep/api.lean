module

public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import all HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The transported representative uses the composite with the coproduct inclusion on
its first leg and the original second leg, with its isomorphism transported along `η`. -/
theorem coproductFibreSummandRep_def {X : StackInGroupoids.{u}} {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u})
    {i : I} (qᵢ : (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (η : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) qᵢ)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    {b : Scheme.{u}ᵒᵖ} (r : coproductFibreRep qᵢ t b) :
    coproductFibreSummandRep U qᵢ qσ η t r =
  ⟨r.1 ≫ Limits.Sigma.ι U i, r.2.1,
    (eqToIso (congrArg ((qσ.app ⟨b⟩).toFunctor.obj)
      (schemeStackMap_app_obj_point (Limits.Sigma.ι U i) r.1))).symm ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app _ ≪≫ r.2.2⟩ := by
  rfl

end HodgeAtoms.Stack
