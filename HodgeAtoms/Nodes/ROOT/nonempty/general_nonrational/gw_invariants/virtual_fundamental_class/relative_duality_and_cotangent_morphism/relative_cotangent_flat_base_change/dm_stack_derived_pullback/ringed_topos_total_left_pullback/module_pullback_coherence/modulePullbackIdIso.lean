module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

/-- The identity comparison for ordinary module pullback: the isomorphism from the module
pullback along the identity ringed-topos morphism to the identity functor, the left-adjoint mate
(through `modulePullbackDirectImageAdjunction`) of the inverse of the identity comparison
`moduleDirectImageIdIso` of module direct image (this is `Adjunction.leftAdjointIdIso`). -/
noncomputable irreducible_def modulePullbackIdIso {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    modulePullback R R (RingedToposMorphism.id R) ≅ 𝟭 _ :=
  (modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R)).leftAdjointIdIso
    (moduleDirectImageIdIso R)

end CategoryTheory.Sheaf

end
