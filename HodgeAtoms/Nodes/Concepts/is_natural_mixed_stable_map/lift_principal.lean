module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.Stack.twoFiberProduct

namespace HodgeAtoms.Stack

universe u

/-- Lift a change of the mixed space over the base to its principal cover, keeping
the parameter fixed. The explicit gluing also computes both projections on objects. -/
theorem mixedLiftPrincipal {X B U : SchPseudofunctor.{u}} (m : X ⟶ B) (b : U ⟶ B)
    (τ : X ⟶ X) (hτ : τ ≫ m = m) :
    let z := fst.{u + 1, u} m b
    let r := snd.{u + 1, u} m b
    ∃ e : ((z ≫ τ) ≫ m) ≅ (r ≫ b),
      let L := lift.{u + 1, u} m b (z ≫ τ) r e
      L ≫ z = z ≫ τ ∧ L ≫ r = r := by
  intro z r
  let e : ((z ≫ τ) ≫ m) ≅ (r ≫ b) :=
    (α_ z τ m) ≪≫ eqToIso (congrArg (fun f => z ≫ f) hτ) ≪≫ iso.{u + 1, u} m b
  exact ⟨e, twoFiberProductLift_fst _ _ _ _ _, twoFiberProductLift_snd _ _ _ _ _⟩

end HodgeAtoms.Stack
