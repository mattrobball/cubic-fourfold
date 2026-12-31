module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_coherence_public.ringedToposTotalLeftPullback_coherence

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- For each small ringed topos, the identity comparison isomorphism selected from the existential
family in `ringedToposTotalLeftPullback_coherence`. It is the unique natural isomorphism
`L(id_R)^* ≅ 𝟭 _` compatible with the counit and the ordinary identity comparison of
`modulePullback_coherence` (`totalPullbackIdentityComparison_counit`,
`totalPullbackIdentityComparison_unique`), so it does not depend on the chosen witness. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child1"]
noncomputable def totalPullbackIdentityComparison
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [(modulePullback R R (RingedToposMorphism.id R)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R (RingedToposMorphism.id R)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :=
  Classical.choose (ringedToposTotalLeftPullback_coherence.{w}.2.2) (C := C) (J := J) R



end CategoryTheory.Sheaf
