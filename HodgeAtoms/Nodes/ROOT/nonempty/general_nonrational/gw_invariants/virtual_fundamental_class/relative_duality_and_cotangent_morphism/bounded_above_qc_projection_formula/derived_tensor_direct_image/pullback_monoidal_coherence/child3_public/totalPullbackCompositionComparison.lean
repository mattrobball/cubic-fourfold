module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- For every composable pair of small ringed-topos morphisms, the composition comparison isomorphism selected from the same existential family in `ringedToposTotalLeftPullback_coherence`.
It is the unique isomorphism compatible with the counits and the ordinary composition comparison
(`totalPullbackCompositionComparison_counit`, `totalPullbackCompositionComparison_unique`), so it
does not depend on the chosen witness. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3"]
noncomputable def totalPullbackCompositionComparison
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [(modulePullback R S f).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback S T g).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :=
  Classical.choose ((ringedToposTotalLeftPullback_coherence.{w}.2.2).choose_spec) f g



end CategoryTheory.Sheaf
