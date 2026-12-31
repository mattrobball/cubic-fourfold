module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open Bicategory
open scoped Bicategory

/-- The inverse-image isomorphism induced by a section-pair isomorphism. -/
@[blueprint "etale_two_cell_inverse_image_iso"]
theorem etaleTwoCellInverseImageIso :
    ∀ {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
      {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
      (β : sectionPairFunctor f hX hY ≅ sectionPairFunctor g hX hY),
      ∃ a : (inducedEtaleRingedToposMorphism f hX hY).geometric.L ≅
          (inducedEtaleRingedToposMorphism g hX hY).geometric.L,
        a = Functor.isoWhiskerLeft
          (sheafToPresheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)))
          (uliftYoneda.{u + 1}.lan.mapIso β) := by
  intro X Y hX hY f g β
  exact ⟨_, rfl⟩

end HodgeAtoms.Stack
