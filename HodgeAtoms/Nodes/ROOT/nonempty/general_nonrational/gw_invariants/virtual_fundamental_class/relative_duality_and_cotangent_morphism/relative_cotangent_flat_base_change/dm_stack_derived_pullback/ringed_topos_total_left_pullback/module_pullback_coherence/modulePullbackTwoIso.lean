module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

/-- The 2-morphism comparison for ordinary module pullback: for an invertible ring-compatible
2-morphism `e : f ≅ f'`, the isomorphism `f^* ≅ f'^*` that is the conjugate (through
`modulePullbackDirectImageAdjunction`) of the direct-image comparison `moduleDirectImageTwoIso e`. -/
noncomputable irreducible_def modulePullbackTwoIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (e : RingedToposMorphism.Iso f f') :
    modulePullback R S f ≅ modulePullback R S f' :=
  (conjugateIsoEquiv (modulePullbackDirectImageAdjunction R S f')
    (modulePullbackDirectImageAdjunction R S f)).symm (moduleDirectImageTwoIso e)

end CategoryTheory.Sheaf

end
