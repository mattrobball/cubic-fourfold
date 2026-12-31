module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms

/-- Lift a map over the base to a principal cover, keeping its torsor coordinate. -/
theorem mixedSwap_lift {M B U : SchPseudofunctor.{0}} (b : M ⟶ B) (π : U ⟶ B)
    (r : M ⟶ M) (hb : r.vcomp b = b) :
    let z := TauCeti.Stack.twoFiberProduct.fst b π
    let u := TauCeti.Stack.twoFiberProduct.snd b π
    ∃ l : TauCeti.Stack.twoFiberProduct b π ⟶ TauCeti.Stack.twoFiberProduct b π,
      l.vcomp z = z.vcomp r ∧ l.vcomp u = u := by
  intro z u
  have e : (z ≫ r) ≫ b ≅ u ≫ π :=
    eqToIso ((strongTrans_vcomp_assoc z r b).trans (congrArg z.vcomp hb)) ≪≫
      TauCeti.Stack.twoFiberProduct.iso b π
  exact ⟨_, twoFiberProductLift_fst b π (z ≫ r) u e, twoFiberProductLift_snd b π (z ≫ r) u e⟩

end HodgeAtoms
