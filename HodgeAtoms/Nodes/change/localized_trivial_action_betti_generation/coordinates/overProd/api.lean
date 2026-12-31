module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.scheme_stack_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack
attribute [local instance] Over.ConstructProducts.over_binaryProduct_of_pullback

theorem overProd_coordinates_iso {S : Scheme.{0}} (P : Over S) (r : ℕ) :
    let Q := ∏ᶜ fun _ : ULift.{0} (Fin r) => P
    let F := fun _ : ULift.{0} (Fin (r+1)) => P
    ∃ e : (∏ᶜ F) ≅ Over.mk (pullback.fst P.hom Q.hom ≫ P.hom),
      e.hom.left ≫ pullback.fst P.hom Q.hom = (Pi.π F (ULift.up 0)).left ∧
      ∀ i : Fin r, e.hom.left ≫ pullback.snd P.hom Q.hom ≫
        (Pi.π (fun _ : ULift.{0} (Fin r) => P) (ULift.up i)).left =
          (Pi.π F (ULift.up i.succ)).left := by
  intro Q F
  let e : (∏ᶜ F) ≅ P ⨯ Q :=
    piCongrIso (Equiv.ulift : ULift.{0} (Fin (r+1)) ≃ Fin (r+1)) P ≪≫
    finSuccProdIso P r ≪≫ prod.mapIso (Iso.refl P)
      (piCongrIso (Equiv.ulift : ULift.{0} (Fin r) ≃ Fin r) P).symm
  refine ⟨e ≪≫ (overProdIsoProd P Q).symm, ?_, ?_⟩
  · have h : e.hom ≫ prod.fst = Pi.π F (ULift.up 0) := by
      simp [e, F, Q, piCongrIso_hom_π, finSuccProdIso_hom_fst, prod.mapIso_hom, prod.map_fst]
    change (e.hom.left ≫ (Over.prodLeftIsoPullback P Q).hom) ≫ _ = _
    rw [Category.assoc, Over.prodLeftIsoPullback_hom_fst, ← Over.comp_left, h]
  · intro i
    have h : e.hom ≫ prod.snd ≫ (Pi.π (fun _ : ULift.{0} (Fin r) => P) (ULift.up i)) =
        Pi.π F (ULift.up i.succ) := by
      simp [e, F, Q, piCongrIso_hom_π, piCongrIso_inv_π,
        finSuccProdIso_hom_snd_π, prod.mapIso_hom, prod.map_snd, Pi.lift_comp_π]
    change (e.hom.left ≫ (Over.prodLeftIsoPullback P Q).hom) ≫ _ ≫ _ = _
    rw [Category.assoc, Over.prodLeftIsoPullback_hom_snd_assoc, ← Over.comp_left,
      ← Over.comp_left, h]

end HodgeAtoms.Stack
