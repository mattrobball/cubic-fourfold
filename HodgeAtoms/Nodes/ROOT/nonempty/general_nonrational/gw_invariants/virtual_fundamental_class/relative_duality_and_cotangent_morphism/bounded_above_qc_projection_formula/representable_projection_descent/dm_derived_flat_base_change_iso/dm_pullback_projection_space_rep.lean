module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_fibre_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep_transport

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme test of the second projection has the same representing space over the test
scheme as the corresponding composite test of the original map. -/
@[blueprint "dm_pullback_projection_space_rep"]
theorem dmPullbackProjectionSpaceRep
    {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : H ⟶ G)
    {V : Scheme.{u}}
    (v : (schemeStack V).toSchPseudofunctor ⟶ H)
    (R : SpaceRep f (v.vcomp g)) :
    ∃ R' : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v,
      (⟨R'.space, R'.toBase⟩ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V) =
        ⟨R.space, R.toBase⟩ := by
  obtain ⟨E, ⟨hNat, hSnd⟩⟩ := dmPullbackProjectionFiberEquiv.{u + 1, u, u + 1, u} f g v
  exact dmPullbackProjectionSpaceRepTransport f g v E hNat hSnd R

end HodgeAtoms.Stack
