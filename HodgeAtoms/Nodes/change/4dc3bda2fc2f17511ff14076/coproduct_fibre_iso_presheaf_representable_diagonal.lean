module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_is_sheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_exists_etale_atlas
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».representable_diagonal_of_etale_family

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- The iso-class presheaf of the fibre over the coproduct has diagonal representable by schemes: its
diagonal is the coproduct of the diagonals of the representing algebraic spaces of the
summands (the off-diagonal summand pairs contribute the empty scheme). -/
@[blueprint "coproduct_fibre_iso_presheaf_representable_diagonal"]
theorem coproductFibreIsoPresheaf_representableDiagonal (X : StackInGroupoids.{u}) {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hRi : ∀ i, SpaceRep (q i) t) :
    RepresentableDiagonal (coproductFibreIsoPresheaf qσ t) := by
  obtain ⟨A, a, haA⟩ :=
    coproductFibreIsoPresheaf_exists_etaleAtlas X U q qσ hcompat t hRi
  have hP : Presieve.IsSheaf Scheme.fppfTopology (coproductFibreIsoPresheaf qσ t) :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 (coproductFibreIsoPresheaf_isSheaf qσ t)
  refine representableDiagonal_of_etale_family hP (I := PUnit.{u + 1}) (V := fun _ => A)
    (fun _ => a) (fun _ => haA.etale) ?_
  intro T' g x
  obtain ⟨y, hy⟩ := (haA.surjective_snd g).surj x
  exact ⟨PUnit.unit, y, hy⟩

end HodgeAtoms.Stack
