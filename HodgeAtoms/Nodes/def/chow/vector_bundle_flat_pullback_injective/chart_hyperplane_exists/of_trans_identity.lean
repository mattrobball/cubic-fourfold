module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- At the identity test point, the canonical slice comparison for a module assembled
from transitions sends a top section back to the same section. -/
theorem stackFiniteLocallyFree_ofTrans_identity_slice {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ (y : Z.toSchPseudofunctor.CoGrothendieck),
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    ((Scheme.Modules.pullbackId y.base).inv.app (obj y).obj).val.app (op ⊤) ≫
      ((stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp).pullbackIso y).inv.app
        (op (Over.mk (𝟙 y))) = 𝟙 _ := by
  have heq : ((Scheme.Modules.pullbackId y.base).inv.app (obj y).obj) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base) (obj y)).symm ≫
      (trans (𝟙 y)).hom.hom = 𝟙 _ := by
    rw [trans_id]
    change _ ≫ _ ≫ ((FiniteLocallyFreeSheaf.pullbackId y.base).hom.app (obj y)).hom = _
    rw [FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Iso.inv_hom_id_app]
  change ((Scheme.Modules.pullbackId y.base).inv.app (obj y).obj).val.app (op ⊤) ≫
    ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base) (obj y)).symm).val.app (op ⊤) ≫
      (trans (𝟙 y)).hom.hom.val.app (op ⊤)) = 𝟙 _
  apply ModuleCat.hom_ext
  ext x
  have happ := congrArg (fun m => m.val.app (op ⊤) x) heq
  exact happ

end HodgeAtoms.Stack
