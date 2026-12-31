module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace CategoryTheory.Sheaf

/-- The composition comparison for ordinary module pullback: the isomorphism from the module
pullback along `f.comp g` to the pullback along `f` followed by the pullback along `g`.
It is the left-adjoint mate, through `modulePullbackDirectImageAdjunction`, of
`moduleDirectImageCompIso`. Mathlib's `Adjunction.leftAdjointCompIso` is induced by the
inverse direct-image comparison, so the mate in this direction is that isomorphism's symmetric. -/
noncomputable irreducible_def modulePullbackCompIso
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    modulePullback R T (RingedToposMorphism.comp f g) ≅
      modulePullback R S f ⋙ modulePullback S T g :=
  (Adjunction.leftAdjointCompIso
    (modulePullbackDirectImageAdjunction R S f) (modulePullbackDirectImageAdjunction S T g)
    (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g))
    (moduleDirectImageCompIso f g)).symm

end CategoryTheory.Sheaf

end
